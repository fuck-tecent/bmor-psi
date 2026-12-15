import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstDefs

namespace BuchstabSwitching.SieveInst

def checkPrimeLeafEntry (e : PrimeLeafEntry) : Bool :=
  decide (3 ≤ e.p) &&
  decide (e.gLb64 * (e.p - 1) ≤ q64Scale) && decide (q64Scale ≤ e.gUb64 * (e.p - 1)) &&
  decide (q64Scale ≤ e.mulUb64 * (e.p * (e.p - 1))) &&
  decide (q64Scale ≤ e.sqUb64 * ((e.p - 1) ^ 2)) &&
  decide (e.vLb64 * (e.p - 1) ≤ (e.p - 2) * q64Scale) &&
  decide ((e.p - 2) * q64Scale ≤ e.vUb64 * (e.p - 1)) &&
  decide (e.p * q64Scale ≤ e.phiUb64 * (e.p - 1))

def isStrictIncList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictIncList (b :: rest)

lemma isStrictIncList_pairwise :
    ∀ {xs : List ℕ}, isStrictIncList xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictIncList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictIncList_pairwise h.2
    exact List.pairwise_cons.mpr ⟨fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 y hmem), ih⟩

lemma isStrictIncList_of_pairwise :
    ∀ {values : List ℕ}, values.Pairwise (· < ·) → isStrictIncList values = true
  | [], _ => rfl
  | [_], _ => rfl
  | first :: second :: rest, hpair => by
    change (decide (first < second) && isStrictIncList (second :: rest)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, isStrictIncList_of_pairwise (List.pairwise_cons.mp hpair).2⟩
    exact (List.pairwise_cons.mp hpair).1 second (by simp)

lemma isStrictIncList_append_of_cross {left right : List ℕ}
    (hleft : isStrictIncList left = true)
    (hright : isStrictIncList right = true)
    (hcross : ∀ leftValue ∈ left, ∀ rightValue ∈ right, leftValue < rightValue) :
    isStrictIncList (left ++ right) = true :=
  isStrictIncList_of_pairwise
    (List.pairwise_append.mpr
      ⟨isStrictIncList_pairwise hleft, isStrictIncList_pairwise hright, hcross⟩)

lemma forall_lt_append_right_of_trans {left middle right : List ℕ}
    (hleftLtMiddle : ∀ leftValue ∈ left, ∀ middleValue ∈ middle, leftValue < middleValue)
    (hmiddleLtRight : ∀ middleValue ∈ middle, ∀ rightValue ∈ right, middleValue < rightValue)
    (hmiddleNe : middle ≠ []) :
    ∀ leftValue ∈ left, ∀ rightValue ∈ middle ++ right, leftValue < rightValue := by
  have hmiddleExists : ∃ value, value ∈ middle := by
    cases middle with
    | nil => exact False.elim (hmiddleNe rfl)
    | cons value tail => exact ⟨value, by simp⟩
  obtain ⟨middleValue, hmiddleValue⟩ := hmiddleExists
  intro leftValue hleft rightValue hmem
  have hsplit : rightValue ∈ middle ∨ rightValue ∈ right := List.mem_append.mp hmem
  rcases hsplit with hmemMiddle | hmemRight
  · exact hleftLtMiddle leftValue hleft rightValue hmemMiddle
  · exact lt_trans (hleftLtMiddle leftValue hleft middleValue hmiddleValue)
      (hmiddleLtRight middleValue hmiddleValue rightValue hmemRight)

lemma primeTreeAppendNeNilOfLeft {α : Type _} {left right : List α}
    (hleft : left ≠ []) : left ++ right ≠ [] := by
  cases left with
  | nil => exact False.elim (hleft rfl)
  | cons head tail => simp

def addEntrySummary (s : TreeSummary) (x : PrimeLeafEntry) : TreeSummary :=
  ⟨s.lo, x.p, s.cnt + 1,
   s.s1Ub.add (Dyadic.ofQ64 x.gUb64),
   s.sMulUb.add (Dyadic.ofQ64 x.mulUb64),
   s.sSqUb.add (Dyadic.ofQ64 x.sqUb64),
   s.vLb.mulLb (Dyadic.ofQ64 x.vLb64),
   s.vUb.mulUb (Dyadic.ofQ64 x.vUb64)⟩

def leafSummary (es : List PrimeLeafEntry) : TreeSummary :=
  match es with
  | [] => ⟨0, 0, 0, Dyadic.zero, Dyadic.zero, Dyadic.zero, Dyadic.one, Dyadic.one⟩
  | e :: _ =>
    es.foldl addEntrySummary
      ⟨e.p, e.p, 0, Dyadic.zero, Dyadic.zero, Dyadic.zero, Dyadic.one, Dyadic.one⟩

def mergeSummary (sl sr : TreeSummary) : TreeSummary :=
  ⟨sl.lo, sr.hi, sl.cnt + sr.cnt,
   sl.s1Ub.add sr.s1Ub, sl.sMulUb.add sr.sMulUb, sl.sSqUb.add sr.sSqUb,
   sl.vLb.mulLb sr.vLb, sl.vUb.mulUb sr.vUb⟩

def OddPrimeTree.summary : OddPrimeTree → TreeSummary
  | .leaf s _ => s
  | .node s _ _ => s

def checkOddPrimeTree : OddPrimeTree → Bool
  | .leaf s es =>
    decide (es ≠ []) && (s == leafSummary es) &&
    es.all checkPrimeLeafEntry && isStrictIncList (es.map (·.p))
  | .node s l r =>
    decide (l.summary.hi < r.summary.lo) && (s == mergeSummary l.summary r.summary) &&
    checkOddPrimeTree l && checkOddPrimeTree r

def treeFlatten : OddPrimeTree → List PrimeLeafEntry
  | .leaf _ es => es
  | .node _ l r => treeFlatten l ++ treeFlatten r

lemma checkOddPrimeTree_leaf_ok (s : TreeSummary) (es : List PrimeLeafEntry)
    (hne : es ≠ []) (hs : leafSummary es = s) (hall : es.all checkPrimeLeafEntry = true)
    (hinc : isStrictIncList (es.map (·.p)) = true) :
    checkOddPrimeTree (.leaf s es) = true := by
  simp only [checkOddPrimeTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨hne, hs.symm⟩, hall⟩, hinc⟩

lemma checkOddPrimeTree_node_ok (s : TreeSummary) (l r : OddPrimeTree)
    (hlr : l.summary.hi < r.summary.lo) (hs : mergeSummary l.summary r.summary = s)
    (hl : checkOddPrimeTree l = true) (hr : checkOddPrimeTree r = true) :
    checkOddPrimeTree (.node s l r) = true := by
  simp only [checkOddPrimeTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨hlr, hs.symm⟩, hl⟩, hr⟩

lemma treeFlatten_map_node (s : TreeSummary) (l r : OddPrimeTree) (ps qs : List (List ℕ))
    (hl : (treeFlatten l).map (·.p) = ps.flatten)
    (hr : (treeFlatten r).map (·.p) = qs.flatten) :
    (treeFlatten (.node s l r)).map (·.p) = (ps ++ qs).flatten := by
  rw [treeFlatten, List.map_append, List.flatten_append, hl, hr]

end BuchstabSwitching.SieveInst
