/* ProofGAUGE interactive modules:
 * 1. Real Case Explorer (Verus CommitMask::set, Verus empty_filter, Rocq Bertrand::power_div_inv)
 * 2. Interactive Table 2 / RQ2 leaderboard (Verus/Rocq x PLE/Tokens/Seconds + sorting)
 * 3. Results tabs, figure lightbox, and copy button
 */

const CASES = {
  commit_mask: {
    id: "commit_mask",
    title: "Verus · CommitMask::set (Figure 1)",
    subtitle: "Memory-allocator 512-bit bitmap (pair-cc216b5ab0825b0b · event_04)",
    eventType: "Representation Refactoring",
    costBadgeWin: "Variant A: 0 PLE (7 raw)",
    costBadgeLose: "Variant B: 20 PLE (28 raw)",
    eventDesc: "Simplifies CommitMask::view() from a mapped (word, bit) tuple set (word * 64 + bit) to direct flat bit indices 0 <= index < 512 (7 shared spec lines: 4 removed, 3 added).",
    eventDiff: [
      { t: "ctx", s: "  pub closed spec fn view(&self) -> Set<int> {" },
      { t: "del", s: "-     Set::new(|t: (int, usize)|" },
      { t: "del", s: "-              0 <= t.0 < 8 && t.1 < 64" },
      { t: "del", s: "-              && is_bit_set(self.mask[t.0], t.1)" },
      { t: "del", s: "-     ).map(|t: (int, usize)| t.0 * 64 + t.1)" },
      { t: "add", s: "+     Set::new(|index: int|" },
      { t: "add", s: "+         0 <= index < 512" },
      { t: "add", s: "+         && is_bit_set(self.mask[index / 64], (index % 64) as usize))" },
      { t: "ctx", s: "  }" }
    ],
    left: {
      letter: "A",
      role: "cheaper",
      heading: "Survives unchanged · 0 PLE (0 raw proof lines)",
      note: "Leaves the target equality to Verus/Z3 without unpacking view()'s internal tuple representation. Under the simpler flat-index spec, reveal + assert(self@ =~= ...) verifies directly, while the earlier helper lines remain valid (unused) assertions — 0 edits needed (0 tokens, 0.0 s).",
      lines: [
        { t: "meta", s: "  // Verifies unchanged after applying the view() refactor (0 proof lines edited):" },
        { t: "ctx", s: "  proof {" },
        { t: "ctx", s: "      lemma_is_bit_set();" },
        { t: "ctx", s: "      reveal(CommitMask::view);" },
        { t: "ctx", s: "      let current = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));" },
        { t: "ctx", s: "      let previous = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(old(self).mask[t.0], t.1));" },
        { t: "ctx", s: "      let added = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));" },
        { t: "ctx", s: "      assert(current =~= previous.union(added));" },
        { t: "ctx", s: "      previous.lemma_map_union_commute(added, |t: (int, usize)| t.0 * 64 + t.1);" },
        { t: "ctx", s: "      assert(self@ =~= old(self)@.union(other@));" },
        { t: "ctx", s: "  }" }
      ]
    },
    right: {
      letter: "B",
      role: "costlier",
      heading: "Witnesses break · 20 PLE (21 raw proof lines)",
      note: "Unpacks view()'s internal (word, bit) representation via explicit choose witnesses inverting x == t.0 * 64 + t.1. Once view() drops that mapping, these intermediate steps fail verification; the agent deletes 17 broken lines (16 nontrivial + 1 brace) and writes 4 flat-index lines (61.1K tokens, 22.4 s).",
      lines: [
        { t: "ctx", s: "  proof {" },
        { t: "ctx", s: "      lemma_is_bit_set();" },
        { t: "del", s: "-     let s = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));" },
        { t: "del", s: "-     let a = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(old(self).mask[t.0], t.1));" },
        { t: "del", s: "-     let b = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));" },
        { t: "del", s: "-     assert(s =~= a.union(b));" },
        { t: "ctx", s: "      reveal(CommitMask::view);" },
        { t: "del", s: "-     assert forall|x: int| self@.contains(x) implies old(self)@.union(other@).contains(x) by {" },
        { t: "del", s: "-         let t = choose|t: (int, usize)| s.contains(t) && x == t.0 * 64 + t.1;" },
        { t: "del", s: "-         assert(a.contains(t) || b.contains(t));" },
        { t: "del", s: "-         if a.contains(t) { assert(old(self)@.contains(x)); }" },
        { t: "del", s: "-         else { assert(other@.contains(x)); }" },
        { t: "del", s: "-     }" },
        { t: "del", s: "-     assert forall|x: int| old(self)@.union(other@).contains(x) implies self@.contains(x) by {" },
        { t: "del", s: "-         if old(self)@.contains(x) {" },
        { t: "del", s: "-             let t = choose|t: (int, usize)| a.contains(t) && x == t.0 * 64 + t.1;" },
        { t: "del", s: "-             assert(s.contains(t));" },
        { t: "del", s: "-         } else {" },
        { t: "del", s: "-             let t = choose|t: (int, usize)| b.contains(t) && x == t.0 * 64 + t.1;" },
        { t: "del", s: "-             assert(s.contains(t));" },
        { t: "add", s: "+     assert forall|x: int| self@.contains(x) <==> old(self)@.union(other@).contains(x) by {" },
        { t: "add", s: "+         if 0 <= x < 512 {" },
        { t: "add", s: "+             assert(0 <= x / 64 < 8);" },
        { t: "add", s: "+             assert(self.mask[x / 64] == (old(self).mask[x / 64] | other.mask[x / 64]));" },
        { t: "ctx", s: "          }" },
        { t: "ctx", s: "      }" },
        { t: "ctx", s: "      assert(self@ =~= old(self)@.union(other@));" },
        { t: "ctx", s: "  }" }
      ]
    }
  },

  empty_filter: {
    id: "empty_filter",
    title: "Verus · seq_pred_false_on_all_elements_implies_empty_filter",
    subtitle: "Anvil distributed-systems lemma · Both variants break (event_04)",
    eventType: "Representation Refactoring",
    costBadgeWin: "Variant B: 3 PLE (3 raw)",
    costBadgeLose: "Variant A: 15 PLE (16 raw)",
    eventDesc: "Replaces the precondition forall |e| s.contains(e) ==> !pred(e) with an explicit boolean mask flags: Seq<bool> governed by predicate_flags_match(s, pred, flags) and !flags[i].",
    eventDiff: [
      { t: "add", s: "+ spec fn predicate_flags_match<A>(s: Seq<A>, pred: spec_fn(A) -> bool, flags: Seq<bool>) -> bool {" },
      { t: "add", s: "+     flags.len() == s.len() && forall |i: int| 0 <= i < s.len() ==> #[trigger] flags[i] == pred(s[i])" },
      { t: "add", s: "+ }" },
      { t: "del", s: "- proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)" },
      { t: "del", s: "-     requires forall |e: A| #![auto] s.contains(e) ==> !pred(e)," },
      { t: "add", s: "+ proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool, flags: Seq<bool>)" },
      { t: "add", s: "+     requires predicate_flags_match(s, pred, flags)," },
      { t: "add", s: "+              forall |i: int| 0 <= i < flags.len() ==> !#[trigger] flags[i]," }
    ],
    left: {
      letter: "B",
      role: "cheaper",
      heading: "Localized lemma delegation · 3 PLE",
      note: "Delegates filtering to vstd's s.lemma_filter_pred; repair only bridges element e to its index i in flags (3 added proof lines).",
      lines: [
        { t: "ctx", s: "      assert(s.filter(pred).contains(e));" },
        { t: "ctx", s: "      s.lemma_filter_contains_rev(pred, e);" },
        { t: "ctx", s: "      s.lemma_filter_pred(pred, 0);" },
        { t: "add", s: "+     let i = choose |i: int| 0 <= i < s.len() && s[i] == e;" },
        { t: "add", s: "+     assert(flags[i] == pred(s[i]));" },
        { t: "add", s: "+     assert(!flags[i]);" },
        { t: "ctx", s: "      assert(!pred(e));" },
        { t: "ctx", s: "      assert(pred(e));" }
      ]
    },
    right: {
      letter: "A",
      role: "costlier",
      heading: "Manual drop_last() induction · 15 PLE",
      note: "Hand-rolled induction must slice rest_flags = flags.drop_last(), re-prove both quantified preconditions for the prefix, update the recursive call, and discharge s.last().",
      lines: [
        { t: "ctx", s: "      let rest = s.drop_last();" },
        { t: "del", s: "-     assert forall |e: A| rest.contains(e) implies !pred(e) by {" },
        { t: "del", s: "-         let i = choose |i: int| 0 <= i < rest.len() && rest[i] == e;" },
        { t: "del", s: "-         assert(s[i] == e);" },
        { t: "del", s: "-         assert(s.contains(e));" },
        { t: "add", s: "+     let rest_flags = flags.drop_last();" },
        { t: "add", s: "+     assert forall |i: int| 0 <= i < rest.len() implies #[trigger] rest_flags[i] == pred(rest[i]) by {" },
        { t: "add", s: "+         assert(rest_flags[i] == flags[i]);" },
        { t: "add", s: "+         assert(rest[i] == s[i]);" },
        { t: "ctx", s: "      }" },
        { t: "del", s: "-     seq_pred_false_on_all_elements_implies_empty_filter(rest, pred);" },
        { t: "del", s: "-     assert(s.contains(s.last()));" },
        { t: "add", s: "+     assert forall |i: int| 0 <= i < rest_flags.len() implies !#[trigger] rest_flags[i] by {" },
        { t: "add", s: "+         assert(rest_flags[i] == flags[i]);" },
        { t: "add", s: "+     }" },
        { t: "add", s: "+     seq_pred_false_on_all_elements_implies_empty_filter(rest, pred, rest_flags);" },
        { t: "add", s: "+     assert(s.last() == s[(s.len() - 1) as int]);" },
        { t: "add", s: "+     assert(!flags[(s.len() - 1) as int]);" },
        { t: "ctx", s: "      assert(!pred(s.last()));" }
      ]
    }
  },

  power_div_inv: {
    id: "power_div_inv",
    title: "Rocq · Bertrand::power_div_inv (Section 6.3)",
    subtitle: "CoqStoq Bertrand number-theory library · Both variants break (event_04)",
    eventType: "Representation Refactoring",
    costBadgeWin: "Variant B: 2 PLE",
    costBadgeLose: "Variant A: 17 PLE",
    eventDesc: "Wraps power_div p q inside Record power_div_result via power_div_view, turning the theorem goal from power_div p q = r into a record equality.",
    eventDiff: [
      { t: "add", s: "+ Record power_div_result := { valuation_exponent : nat; valuation_next_power : nat }." },
      { t: "add", s: "+ Definition power_div_view (p q : nat) : power_div_result := ..." },
      { t: "ctx", s: "  Theorem power_div_inv : forall p q r, ..." },
      { t: "del", s: "-   power_div p q = r." },
      { t: "add", s: "+   power_div_view p q = {| valuation_exponent := r; valuation_next_power := power q (1 + r) |}." }
    ],
    left: {
      letter: "B",
      role: "cheaper",
      heading: "Upfront Nat.lt_trichotomy split · 2 PLE",
      note: "17-line proof isolates hypothesis Heq : power_div p q = r upfront; only the single branch closing Heq changes to unfold power_div_view (1 line replaced = 2 PLE).",
      lines: [
        { t: "ctx", s: "  - exfalso; apply Hnot." },
        { t: "ctx", s: "    eapply divides_trans with (b := power q (power_div p q))." },
        { t: "ctx", s: "    + apply divides_power; auto with arith." },
        { t: "ctx", s: "    + apply power_div_divides; assumption." },
        { t: "del", s: "- - exact Heq." },
        { t: "add", s: "+ - unfold power_div_view; rewrite <- Heq; reflexivity." },
        { t: "ctx", s: "  - exfalso; apply (power_div_not_divides p q Hp Hq)." },
        { t: "ctx", s: "    eapply divides_trans with (b := power q r)." }
      ]
    },
    right: {
      letter: "A",
      role: "costlier",
      heading: "Top-level Nat.le_antisymm · 17 PLE",
      note: "Shorter 16-line proof applies Nat.le_antisymm directly to the goal; once the goal becomes a record equality, both branches must be re-wrapped and rewritten (17 PLE).",
      lines: [
        { t: "ctx", s: "  intros p q r Hp Hq Hdiv Hnot." },
        { t: "add", s: "+ assert (Heq : power_div p q = r)." },
        { t: "add", s: "+ {" },
        { t: "ctx", s: "    apply Nat.le_antisymm." },
        { t: "ctx", s: "    - apply Nat.nlt_ge; intro Hlt." },
        { t: "add", s: "+     apply Hnot." },
        { t: "add", s: "+     eapply divides_trans with (b := power q (power_div p q));" },
        { t: "add", s: "+       [apply divides_power | apply power_div_divides; eassumption]." },
        { t: "add", s: "+     simpl; lia." },
        { t: "add", s: "+   - apply Nat.nlt_ge; intro Hlt." },
        { t: "ctx", s: "      apply (power_div_not_divides p q Hp Hq)." },
        { t: "del", s: "-     eapply divides_trans; [apply divides_power | exact Hdiv]." },
        { t: "del", s: "-     simpl; auto with arith." },
        { t: "del", s: "-   - apply Nat.nlt_ge; intro Hlt." },
        { t: "del", s: "-     apply Hnot." },
        { t: "del", s: "-     eapply divides_trans; [apply divides_power | apply power_div_divides; eassumption]." },
        { t: "del", s: "-     simpl; auto with arith." },
        { t: "add", s: "+     eapply divides_trans with (b := power q r); [apply divides_power | exact Hdiv]." },
        { t: "add", s: "+     simpl; lia." },
        { t: "add", s: "+ }" },
        { t: "add", s: "+ unfold power_div_view; rewrite Heq; reflexivity." },
        { t: "ctx", s: "  Qed." }
      ]
    }
  }
};

const ENDPOINT_META = {
  proof_local_edits: {
    label: "PLE Cost",
    unit: "lines",
    fmt: (v) => v.toFixed(2),
    takeaways: {
      verus: "Verus (n = 485, 207 tasks): Random forest clf. achieves the lowest PLE cost at 11.46 vs. Random 12.74 (p < 0.001, 41.4% regret recovery), slightly edging Greedy (11.48, p = 0.802) without Greedy's operational penalty.",
      rocq: "Rocq (n = 678, 234 tasks): Random forest reg. (10.38) and Random forest clf. (10.40, AUC 0.710) both beat Random (11.07, p = 0.007) and significantly outperform Greedy (10.68, paired p = 0.0005), whereas Greedy does not significantly beat Random (p = 0.298)."
    }
  },
  agent_tokens: {
    label: "Agent Tokens",
    unit: "K tokens",
    fmt: (v) => (v / 1000).toFixed(2) + "K",
    takeaways: {
      verus: "Verus Tokens: Greedy degrades token usage relative to Random (109.98K vs. 106.13K; -18.4% recovery) because sparser proofs can trigger longer SMT search. ExtraTrees clf. achieves the lowest usage at 103.12K (+14.3% recovery).",
      rocq: "Rocq Tokens: Learned classifiers reduce token usage below both Random (108.31K) and Greedy (107.91K), led by ExtraTrees clf. (107.20K, +6.3% recovery) and Random forest clf. (107.39K, AUC 0.566)."
    }
  },
  elapsed_seconds: {
    label: "Repair Time",
    unit: "seconds",
    fmt: (v) => v.toFixed(1) + " s",
    takeaways: {
      verus: "Verus Repair Time: Greedy is again slower than Random (32.0 s vs. 31.6 s; -8.3% recovery). Learned classifiers consistently reduce elapsed repair time, led by HGB clf. (31.0 s, +13.1% recovery).",
      rocq: "Rocq Repair Time: Elapsed time is noisier across reruns and serves as an auxiliary diagnostic; HGB reg., Ridge reg., and ExtraTrees clf. tie for the lowest mean repair time at 35.7 s vs. Random 35.9 s."
    }
  }
};

function escapeHtml(str) {
  return str.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

// Each source line is "<marker><space><indented code>". The marker goes in its
// own gutter column and the indentation becomes a hanging indent, so long
// lines wrap under their own code instead of being clipped.
function renderLines(lines) {
  return lines
    .map((ln) => {
      const marker = ln.s.charAt(0).trim();
      const rest = ln.s.slice(2);
      const code = rest.trimStart();
      const indent = rest.length - code.length;
      return (
        `<span class="diff-line ${ln.t}" style="--indent:${indent}">` +
        `<span class="diff-mark">${marker}</span>` +
        `<span class="diff-code">${escapeHtml(code)}</span></span>`
      );
    })
    .join("");
}

// Mark one tab in a group as selected (ARIA state + roving tabindex).
function selectTab(buttons, isSelected) {
  buttons.forEach((btn) => {
    const on = isSelected(btn);
    btn.classList.toggle("active", on);
    btn.setAttribute("aria-selected", on ? "true" : "false");
    btn.tabIndex = on ? 0 : -1;
  });
}

// Arrow / Home / End keys move between tabs and activate the focused one.
function enableTabKeys(tablist) {
  tablist.addEventListener("keydown", (e) => {
    const tabs = Array.from(tablist.querySelectorAll('[role="tab"]'));
    const i = tabs.indexOf(document.activeElement);
    if (i < 0) return;
    let next = null;
    if (e.key === "ArrowRight" || e.key === "ArrowDown") next = tabs[(i + 1) % tabs.length];
    else if (e.key === "ArrowLeft" || e.key === "ArrowUp") next = tabs[(i - 1 + tabs.length) % tabs.length];
    else if (e.key === "Home") next = tabs[0];
    else if (e.key === "End") next = tabs[tabs.length - 1];
    if (!next) return;
    e.preventDefault();
    next.focus();
    next.click();
  });
}

function renderCase(caseId) {
  const c = CASES[caseId];
  if (!c) return;
  document.getElementById("case-title").textContent = c.title;
  document.getElementById("case-subtitle").textContent = c.subtitle;
  document.getElementById("case-event-badge").textContent = c.eventType;
  document.getElementById("case-win-badge").textContent = c.costBadgeWin;
  document.getElementById("case-lose-badge").textContent = c.costBadgeLose;
  document.getElementById("case-event-desc").textContent = c.eventDesc;
  document.getElementById("case-event-diff").innerHTML = renderLines(c.eventDiff);

  const leftHead = document.getElementById("case-left-head");
  const rightHead = document.getElementById("case-right-head");
  leftHead.className = `diff-pane-head ${c.left.role}`;
  rightHead.className = `diff-pane-head ${c.right.role}`;

  document.getElementById("case-left-letter").textContent = c.left.letter;
  document.getElementById("case-left-letter").className = `variant-letter ${c.left.role}`;
  document.getElementById("case-left-heading").textContent = c.left.heading;
  document.getElementById("case-left-note").textContent = c.left.note;
  document.getElementById("case-left-diff").innerHTML = renderLines(c.left.lines);

  document.getElementById("case-right-letter").textContent = c.right.letter;
  document.getElementById("case-right-letter").className = `variant-letter ${c.right.role}`;
  document.getElementById("case-right-heading").textContent = c.right.heading;
  document.getElementById("case-right-note").textContent = c.right.note;
  document.getElementById("case-right-diff").innerHTML = renderLines(c.right.lines);

  selectTab(document.querySelectorAll("[data-case]"), (btn) => btn.dataset.case === caseId);
  document.getElementById("case-panel").setAttribute("aria-labelledby", `case-tab-${caseId}`);
}

// ------------------------------------------------------------ Leaderboard
let leaderboardData = null;
const lbState = {
  arm: "verus",
  endpoint: "proof_local_edits",
  sortKey: "cost",
  sortDir: "asc"
};

function renderLeaderboard() {
  if (!leaderboardData) return;
  const block = leaderboardData[lbState.arm][lbState.endpoint];
  const meta = ENDPOINT_META[lbState.endpoint];
  const rows = block.rows.slice();
  const oracle = block.oracle;
  const random = block.random;

  rows.sort((a, b) => {
    const dir = lbState.sortDir === "asc" ? 1 : -1;
    return (a[lbState.sortKey] - b[lbState.sortKey]) * dir;
  });

  // Update header label, sort arrows and aria-sort
  document.getElementById("lb-cost-label").textContent = `Selected ${meta.label}`;
  document.querySelectorAll("#lb-table th.sortable").forEach((th) => {
    const sorted = th.dataset.sort === lbState.sortKey;
    th.classList.toggle("sorted", sorted);
    if (sorted) th.setAttribute("aria-sort", lbState.sortDir === "asc" ? "ascending" : "descending");
    else th.removeAttribute("aria-sort");
    const arrow = th.querySelector(".sort-arrow");
    if (arrow) arrow.textContent = sorted ? (lbState.sortDir === "asc" ? "▲" : "▼") : "↕";
  });

  const tbody = document.getElementById("lb-body");
  const isRocq = lbState.arm === "rocq";

  // Bar axis: share of the Random -> Oracle gap recovered (0% = Random,
  // 100% = Oracle). The axis is trimmed to the range present in this view,
  // rounded outward to 10% steps, so differences between strategies stay
  // visible; the range is printed in the table footer.
  const recs = rows.map((r) => r.recovery);
  const axisLo = Math.min(0, Math.floor(Math.min(...recs) * 10 + 1e-9) / 10);
  const axisHi = Math.max(0.1, Math.ceil(Math.max(...recs) * 10 - 1e-9) / 10);
  const axisSpan = axisHi - axisLo;
  const zeroPct = ((0 - axisLo) / axisSpan) * 100;
  const signedPct = (v) => `${v > 0 ? "+" : v < 0 ? "−" : ""}${Math.abs(Math.round(v * 100))}%`;

  tbody.innerHTML = rows
    .map((r) => {
      const isRandom = r.key === "random_expected";
      const rowClass = isRandom ? "row-random" : "";

      const worseThanRandom = r.recovery < 0;
      const fillClass = worseThanRandom ? "worse" : isRocq ? "rocq" : "";
      const barLeft = ((Math.min(r.recovery, 0) - axisLo) / axisSpan) * 100;
      const barWidth = (Math.abs(r.recovery) / axisSpan) * 100;

      const recPct = (r.recovery * 100).toFixed(1) + "%";
      const recClass = r.recovery < -0.0005 ? "val-neg" : r.recovery > 0.0005 ? "val-pos" : "";

      return `
        <tr class="${rowClass}">
          <td>${escapeHtml(r.method)}</td>
          <td class="col-family">${r.family}</td>
          <td class="num"><span class="mono-strong">${meta.fmt(r.cost)}</span></td>
          <td class="num ${recClass}">${r.recovery > 0 ? "+" : ""}${recPct}</td>
          <td class="bar-cell col-bar" aria-hidden="true">
            <div class="bar-track">
              <div class="bar-fill ${fillClass}" style="left:${barLeft.toFixed(1)}%;width:${barWidth.toFixed(1)}%"></div>
              ${axisLo < 0 ? `<span class="bar-zero" style="left:${zeroPct.toFixed(1)}%"></span>` : ""}
            </div>
          </td>
          <td class="num">${r.auc.toFixed(3)}</td>
          <td class="num">${(r.accuracy * 100).toFixed(1)}%</td>
        </tr>`;
    })
    .join("");

  document.getElementById("lb-refs").innerHTML =
    `<span>References (${lbState.arm === "verus" ? "Verus" : "Rocq"} · ${meta.label}): ` +
    `<span class="mono-strong">Oracle ${meta.fmt(oracle)}</span> · ` +
    `<span class="mono-strong">Random ${meta.fmt(random)}</span></span>` +
    `<span>Bar axis: ${signedPct(axisLo)} to ${signedPct(axisHi)} of the Random → Oracle gap` +
    `${axisLo < 0 ? " (tick = Random)" : ""}</span>` +
    `<span>10×5 repeated theorem-task held-out CV · lower selected cost is better</span>`;

  const noteBox = document.getElementById("lb-takeaway");
  noteBox.className = "finding-box lb-takeaway";
  noteBox.innerHTML = `${escapeHtml(meta.takeaways[lbState.arm])}`;
}

// ------------------------------------------------------------ Init
document.addEventListener("DOMContentLoaded", () => {
  // 1. Case tabs
  document.querySelectorAll("[data-case]").forEach((btn) => {
    btn.addEventListener("click", () => renderCase(btn.dataset.case));
  });
  renderCase("commit_mask");

  // 2. Results section tabs
  document.querySelectorAll("[data-result-tab]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const target = btn.dataset.resultTab;
      selectTab(document.querySelectorAll("[data-result-tab]"), (b) => b.dataset.resultTab === target);
      document.querySelectorAll("[data-result-panel]").forEach((p) =>
        p.classList.toggle("active", p.dataset.resultPanel === target)
      );
    });
  });

  document.querySelectorAll('[role="tablist"]').forEach(enableTabKeys);

  // 3. Leaderboard controls
  const pressSeg = (buttons, isOn) =>
    buttons.forEach((b) => {
      const on = isOn(b);
      b.classList.toggle("active", on);
      b.setAttribute("aria-pressed", on ? "true" : "false");
    });

  document.querySelectorAll("[data-lb-arm]").forEach((btn) => {
    btn.addEventListener("click", () => {
      lbState.arm = btn.dataset.lbArm;
      pressSeg(document.querySelectorAll("[data-lb-arm]"), (b) => b.dataset.lbArm === lbState.arm);
      renderLeaderboard();
    });
  });

  document.querySelectorAll("[data-lb-ep]").forEach((btn) => {
    btn.addEventListener("click", () => {
      lbState.endpoint = btn.dataset.lbEp;
      lbState.sortKey = "cost";
      lbState.sortDir = "asc";
      pressSeg(document.querySelectorAll("[data-lb-ep]"), (b) => b.dataset.lbEp === lbState.endpoint);
      renderLeaderboard();
    });
  });

  document.querySelectorAll("#lb-table th.sortable").forEach((th) => {
    th.querySelector(".th-sort").addEventListener("click", () => {
      const k = th.dataset.sort;
      if (lbState.sortKey === k) {
        lbState.sortDir = lbState.sortDir === "asc" ? "desc" : "asc";
      } else {
        lbState.sortKey = k;
        lbState.sortDir = k === "cost" ? "asc" : "desc";
      }
      renderLeaderboard();
    });
  });

  fetch("assets/leaderboard-data.json")
    .then((res) => res.json())
    .then((data) => {
      leaderboardData = data;
      renderLeaderboard();
    })
    .catch((err) => {
      document.getElementById("lb-body").innerHTML =
        `<tr><td colspan="7">Failed to load leaderboard data: ${escapeHtml(String(err))}</td></tr>`;
    });

  // 4. Figure Lightbox zoom
  const lightbox = document.getElementById("lightbox");
  const lbImg = document.getElementById("lightbox-img");
  const lbCap = document.getElementById("lightbox-cap");

  const lbClose = document.getElementById("lightbox-close");
  let lbOpener = null;

  document.querySelectorAll(".fig-stage").forEach((stage) => {
    stage.addEventListener("click", () => {
      const img = stage.querySelector("img");
      const cap = stage.parentElement.querySelector(".fig-caption");
      if (!img) return;
      lbImg.src = img.src;
      lbImg.alt = img.alt;
      lbCap.textContent = cap ? cap.textContent.trim().replace(/\s+/g, " ") : img.alt;
      lbOpener = stage;
      lightbox.hidden = false;
      document.body.classList.add("no-scroll");
      lbClose.focus();
    });
  });

  const closeLb = () => {
    if (lightbox.hidden) return;
    lightbox.hidden = true;
    document.body.classList.remove("no-scroll");
    if (lbOpener) lbOpener.focus();
    lbOpener = null;
  };
  lbClose.addEventListener("click", closeLb);
  lightbox.addEventListener("click", (e) => {
    if (e.target === lightbox) closeLb();
  });
  document.addEventListener("keydown", (e) => {
    if (lightbox.hidden) return;
    if (e.key === "Escape") closeLb();
    // The close button is the dialog's only control: keep focus on it.
    if (e.key === "Tab") {
      e.preventDefault();
      lbClose.focus();
    }
  });

  // 5. Copy button (BibTeX)
  document.querySelectorAll("[data-copy-target]").forEach((btn) => {
    btn.addEventListener("click", async () => {
      const el = document.getElementById(btn.dataset.copyTarget);
      if (!el) return;
      const text = el.textContent.trim();
      const orig = btn.textContent;
      try {
        await navigator.clipboard.writeText(text);
        btn.textContent = "Copied!";
      } catch {
        const ta = document.createElement("textarea");
        ta.value = text;
        document.body.appendChild(ta);
        ta.select();
        document.execCommand("copy");
        document.body.removeChild(ta);
        btn.textContent = "Copied!";
      }
      setTimeout(() => {
        btn.textContent = orig;
      }, 1600);
    });
  });
});
