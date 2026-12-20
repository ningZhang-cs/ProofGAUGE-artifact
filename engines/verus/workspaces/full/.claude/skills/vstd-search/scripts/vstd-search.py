#!/usr/bin/env python3
import argparse
import json
import os
import sys
from pathlib import Path


KIND_LABELS = {
    "broadcast_proof": "broadcast_proof (auto-fires when trigger appears, do NOT call directly)",
    "broadcast_axiom": "broadcast_axiom (auto-available, do NOT call directly)",
    "proof": "lemma (must call explicitly in proof block)",
    "axiom": "axiom (auto-available, do NOT call directly)",
    "exec": "exec function",
    "closed_spec": "closed spec function",
    "uninterp_spec": "uninterpreted spec function",
    "open_spec": "open spec function (body visible to solver)",
}


def find_index_path() -> str:
    env_path = os.environ.get("VSTD_INDEX_PATH", "")
    if env_path and Path(env_path).is_file():
        return env_path

    script_dir = Path(__file__).parent
    candidates = [
        script_dir / "../../../../data/vstd_index.json",
        script_dir / "../../../../data/vstd_index.json",
        script_dir / "../../../data/vstd_index.json",
        Path("data/vstd_index.json"),
        Path("./data/vstd_index.json"),
    ]
    for p in candidates:
        resolved = p.resolve()
        if resolved.is_file():
            return str(resolved)
    return None


def load_index(index_path: str) -> dict:
    with open(index_path, encoding="utf-8") as f:
        data = json.load(f)
    return data["index"]


def format_result(func: dict, result_type: str = "function") -> dict:
    kind = func.get("type", "unknown")
    return {
        "name": func.get("name", ""),
        "kind": KIND_LABELS.get(kind, kind),
        "signature": func.get("signature", ""),
        "ensures": func.get("ensures", []),
        "requires": func.get("requires", []),
        "triggers": func.get("triggers", []),
        "module": func.get("module", ""),
    }


def search_by_query(index: dict, query: str, top_k: int = 10) -> list:
    stop_words = {"a", "an", "the", "is", "are", "be", "of", "in", "to", "for", "and", "or"}
    terms = [t.lower().strip() for t in query.split() if t.lower().strip() not in stop_words]

    if not terms:
        return []

    results = []

    for name, func in index.get("functions", {}).items():
        searchable = " ".join([
            func.get("name", ""),
            func.get("signature", ""),
            " ".join(func.get("ensures", [])),
            " ".join(func.get("requires", [])),
            func.get("doc_comment", "") or "",
            " ".join(func.get("keywords", [])),
        ]).lower()

        matched = [t for t in terms if t in searchable]
        if not matched:
            continue

        score = len(matched) / len(terms)
        name_lower = name.lower()
        name_matches = sum(1 for t in matched if t in name_lower)
        if name_matches > 0:
            score *= 1.5 ** name_matches

        results.append((score, func, "function"))

    for name, spec in index.get("open_specs", {}).items():
        searchable = " ".join([
            spec.get("name", ""),
            spec.get("signature", ""),
            spec.get("body", "") or "",
        ]).lower()

        matched = [t for t in terms if t in searchable]
        if not matched:
            continue

        score = len(matched) / len(terms)
        name_lower = name.lower()
        if any(t in name_lower for t in matched):
            score *= 1.5

        results.append((score, spec, "open_spec"))

    results.sort(key=lambda x: x[0], reverse=True)
    return [(r[1], r[2]) for r in results[:top_k]]


def search_by_type(index: dict, data_type: str, operation: str = None, top_k: int = 20) -> list:
    results = []

    by_type = index.get("by_type", {})
    if data_type not in by_type:
        for key in by_type:
            if key.lower() == data_type.lower():
                data_type = key
                break

    if data_type in by_type:
        for func_name in by_type[data_type].get("functions", []):
            if func_name in index["functions"]:
                func = index["functions"][func_name]
                if operation:
                    searchable = f"{func.get('name', '')} {func.get('signature', '')} {' '.join(func.get('ensures', []))}".lower()
                    if operation.lower() not in searchable:
                        continue
                results.append((func, "function"))

        for spec_name in by_type[data_type].get("open_specs", []):
            if spec_name in index["open_specs"]:
                spec = index["open_specs"][spec_name]
                if operation:
                    searchable = f"{spec.get('name', '')} {spec.get('signature', '')}".lower()
                    if operation.lower() not in searchable:
                        continue
                results.append((spec, "open_spec"))

    return results[:top_k]


def search_by_keyword(index: dict, keyword: str, kind: str = None, top_k: int = 20) -> list:
    results = []

    by_keyword = index.get("by_keyword", {})
    keyword_lower = keyword.lower()

    matching_funcs = set()
    for kw, func_names in by_keyword.items():
        if keyword_lower in kw.lower():
            matching_funcs.update(func_names)

    for func_name in matching_funcs:
        if func_name in index["functions"]:
            func = index["functions"][func_name]
            if kind:
                func_type = func.get("type", "")
                if kind == "lemma" and func_type not in ("proof", "broadcast_proof"):
                    continue
                elif kind == "axiom" and "axiom" not in func_type:
                    continue
            results.append((func, "function"))

    return results[:top_k]


def search_by_name(index: dict, name: str) -> list:
    results = []

    if name in index.get("functions", {}):
        results.append((index["functions"][name], "function"))

    if name in index.get("open_specs", {}):
        results.append((index["open_specs"][name], "open_spec"))

    if not results:
        name_lower = name.lower()
        for fname, func in index.get("functions", {}).items():
            if name_lower in fname.lower():
                results.append((func, "function"))
                if len(results) >= 10:
                    break
        for sname, spec in index.get("open_specs", {}).items():
            if name_lower in sname.lower():
                results.append((spec, "open_spec"))
                if len(results) >= 20:
                    break

    return results


def main():
    parser = argparse.ArgumentParser(description="Search Verus vstd standard library")
    parser.add_argument("--query", "-q", help="Free-text search query")
    parser.add_argument("--type", "-t", dest="data_type", help="Data structure type (Seq, Set, Map)")
    parser.add_argument("--operation", "-o", help="Operation name (push, len, contains, etc.)")
    parser.add_argument("--keyword", "-k", help="Keyword to search in keyword index")
    parser.add_argument("--kind", choices=["lemma", "axiom", "any"], default="any",
                        help="Filter by function kind")
    parser.add_argument("--name", "-n", help="Look up function by exact name")
    parser.add_argument("--index-path", help="Path to vstd_index.json")
    parser.add_argument("--top-k", type=int, default=10, help="Max results (default: 10)")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON")

    args = parser.parse_args()

    index_path = args.index_path or find_index_path()
    if not index_path:
        print(json.dumps({"error": "vstd_index.json not found. Set VSTD_INDEX_PATH or use --index-path"}),
              file=sys.stderr)
        sys.exit(1)

    try:
        index = load_index(index_path)
    except Exception as e:
        print(json.dumps({"error": f"Failed to load index: {e}"}), file=sys.stderr)
        sys.exit(1)

    raw_results = []

    if args.name:
        raw_results = search_by_name(index, args.name)
    elif args.data_type:
        raw_results = search_by_type(index, args.data_type, args.operation, args.top_k)
    elif args.keyword:
        raw_results = search_by_keyword(index, args.keyword, args.kind if args.kind != "any" else None, args.top_k)
    elif args.query:
        raw_results = search_by_query(index, args.query, args.top_k)
    else:
        print(json.dumps({"error": "Must specify --query, --type, --keyword, or --name"}), file=sys.stderr)
        sys.exit(1)

    formatted = []
    for item, item_type in raw_results:
        formatted.append(format_result(item, item_type))

    output = {
        "results": formatted,
        "total_found": len(formatted),
    }

    indent = 2 if args.pretty else None
    print(json.dumps(output, indent=indent))


if __name__ == "__main__":
    main()
