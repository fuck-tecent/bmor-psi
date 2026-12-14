import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Engine

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

abbrev SmallLookup := ℕ → Option (Fin 4 → ℤ)

def SmallSound (rb rc k : ℕ) (lookup : SmallLookup) : Prop :=
  ∀ n : Fin (cleanD rb rc k * 16),
    match lookup n.val with
    | some v => childPoly rb rc k (v 0) (v 1) (v 2) (v 3) = (n.val : ℤ)
    | none => True

def SmallComplete (rb rc k : ℕ) (lookup : SmallLookup) : Prop :=
  ∀ n : Fin (cleanD rb rc k * 16),
    0 < n.val → (Nat.mod n.val 4) ≠ 0 → (Nat.mod n.val 25) ≠ 0 →
    n.val < cleanD rb rc k * (routeS rb rc k (Nat.mod n.val 100)) ^ 2 →
    (lookup n.val).isSome

def SmallCompleteExcept15 (rb rc k : ℕ) (lookup : SmallLookup) : Prop :=
  ∀ n : Fin (cleanD rb rc k * 16),
    0 < n.val → n.val ≠ 15 → (Nat.mod n.val 4) ≠ 0 → (Nat.mod n.val 25) ≠ 0 →
    n.val < cleanD rb rc k * (routeS rb rc k (Nat.mod n.val 100)) ^ 2 →
    (lookup n.val).isSome

def routeValidCheck (rb rc k : ℕ) : Bool :=
  (List.range 100).all fun r =>
    if decide ((Nat.mod r 4) = 0 ∨ (Nat.mod r 25) = 0) then true
    else
      decide (routeS rb rc k r ≤ 4) &&
        goodResidueB
          (residueAfter r (cleanD rb rc k) (routeS rb rc k r))

def smallSoundCheck (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (List.range (cleanD rb rc k * 16)).all fun n =>
    match lookup n with
    | some v => decide
        (childPoly rb rc k (v 0) (v 1) (v 2) (v 3) = (n : ℤ))
    | none => true

def smallCompleteCheck (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (List.range (cleanD rb rc k * 16)).all fun n =>
    if decide
        (0 < n ∧ (Nat.mod n 4) ≠ 0 ∧ (Nat.mod n 25) ≠ 0 ∧
          n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2)
    then (lookup n).isSome
    else true

def smallCompleteExcept15Check (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (List.range (cleanD rb rc k * 16)).all fun n =>
    if decide
        (0 < n ∧ n ≠ 15 ∧ (Nat.mod n 4) ≠ 0 ∧ (Nat.mod n 25) ≠ 0 ∧
          n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2)
    then (lookup n).isSome
    else true

/- The only admissible residues for which the route does not stop at `s = 0`.
   Guarding a table by the resulting sparse candidate list lets the kernel check
   the actual certificate entries instead of scanning the whole interval. -/
def smallCandidateResidues : List ℕ := [10, 15, 35, 65, 85, 90]

def smallCandidates (rb rc k : ℕ) : List ℕ :=
  smallCandidateResidues.flatMap fun r =>
    (List.range (cleanD rb rc k * 16 / 100 + 1)).map fun q => 100 * q + r

def guardedSmallLookup (rb rc k : ℕ) (lookup : SmallLookup) : SmallLookup :=
  fun n => if n ∈ smallCandidates rb rc k then lookup n else none

def smallSparseSoundCheck (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (smallCandidates rb rc k).all fun n =>
    match lookup n with
    | some v => decide
        (childPoly rb rc k (v 0) (v 1) (v 2) (v 3) = (n : ℤ))
    | none => true

def smallSparseCompleteCheck (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (smallCandidates rb rc k).all fun n =>
    if decide
        (0 < n ∧ (Nat.mod n 4) ≠ 0 ∧ (Nat.mod n 25) ≠ 0 ∧
          n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2)
    then (lookup n).isSome
    else true

def smallSparseCompleteExcept15Check (rb rc k : ℕ) (lookup : SmallLookup) : Bool :=
  (smallCandidates rb rc k).all fun n =>
    if decide
        (0 < n ∧ n ≠ 15 ∧ (Nat.mod n 4) ≠ 0 ∧ (Nat.mod n 25) ≠ 0 ∧
          n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2)
    then (lookup n).isSome
    else true

theorem routeValid_of_check {rb rc k : ℕ}
    (h : routeValidCheck rb rc k = true) : RouteValid rb rc k := by
  intro r hr4 hr25
  rw [routeValidCheck, List.all_eq_true] at h
  have hr := h r.val (List.mem_range.mpr r.isLt)
  simp [natRemainder_eq, hr4, hr25] at hr
  exact ⟨hr.1, (goodResidueB_iff _).mp hr.2⟩

theorem smallSound_of_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallSoundCheck rb rc k lookup = true) :
    SmallSound rb rc k lookup := by
  intro n
  rw [smallSoundCheck, List.all_eq_true] at h
  have hn := h n.val (List.mem_range.mpr n.isLt)
  generalize heq : lookup n.val = o at hn ⊢
  cases o with
  | none => trivial
  | some v =>
      simp at hn
      exact hn

theorem smallComplete_of_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallCompleteCheck rb rc k lookup = true) :
    SmallComplete rb rc k lookup := by
  intro n hn hn4 hn25 hlt
  rw [smallCompleteCheck, List.all_eq_true] at h
  have hc := h n.val (List.mem_range.mpr n.isLt)
  simp [hn, hn4, hn25, hlt] at hc
  exact hc

theorem smallCompleteExcept15_of_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallCompleteExcept15Check rb rc k lookup = true) :
    SmallCompleteExcept15 rb rc k lookup := by
  intro n hn hn15 hn4 hn25 hlt
  rw [smallCompleteExcept15Check, List.all_eq_true] at h
  have hc := h n.val (List.mem_range.mpr n.isLt)
  simp [hn, hn15, hn4, hn25, hlt] at hc
  exact hc

private theorem candidate_residue {rb rc k n : ℕ}
    (hn : 0 < n) (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0)
    (hlt : n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2) :
    (Nat.mod n 100) ∈ smallCandidateResidues := by
  simp only [natRemainder_eq] at *
  have hspos : 0 < routeS rb rc k (HMod.hMod n 100) := by
    by_contra hs
    have hs0 : routeS rb rc k (HMod.hMod n 100) = 0 := by omega
    simp [hs0] at hlt
  have hbad : goodResidueB (HMod.hMod n 100) = false := by
    by_contra hg
    have hg' : goodResidueB (HMod.hMod n 100) = true := by
      cases h : goodResidueB (HMod.hMod n 100) <;> simp_all
    have hs0 : routeS rb rc k (HMod.hMod n 100) = 0 := by
      simp [routeS, residueAfter, hg']
    omega
  have hrlt : (HMod.hMod n 100) < 100 := Nat.mod_lt _ (by omega)
  simp [smallCandidateResidues, goodResidueB] at hbad ⊢
  omega

private theorem mem_smallCandidates {rb rc k n : ℕ}
    (hn : 0 < n) (hnBound : n < cleanD rb rc k * 16)
    (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0)
    (hlt : n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2) :
    n ∈ smallCandidates rb rc k := by
  simp only [natRemainder_eq] at *
  have hrmem := candidate_residue hn hn4 hn25 hlt
  have hqle : n / 100 ≤ (cleanD rb rc k * 16) / 100 :=
    Nat.div_le_div_right (Nat.le_of_lt hnBound)
  have hqmem : n / 100 ∈ List.range (cleanD rb rc k * 16 / 100 + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hqle)
  rw [smallCandidates, List.mem_flatMap]
  refine ⟨(HMod.hMod n 100), hrmem, ?_⟩
  rw [List.mem_map]
  refine ⟨n / 100, hqmem, ?_⟩
  omega

theorem smallSound_of_sparse_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallSparseSoundCheck rb rc k lookup = true) :
    SmallSound rb rc k (guardedSmallLookup rb rc k lookup) := by
  intro n
  rw [smallSparseSoundCheck, List.all_eq_true] at h
  by_cases hnmem : n.val ∈ smallCandidates rb rc k
  · rw [guardedSmallLookup, if_pos hnmem]
    have hn := h n.val hnmem
    generalize heq : lookup n.val = o at hn ⊢
    cases o with
    | none => trivial
    | some v =>
        simp at hn
        exact hn
  · simp [guardedSmallLookup, hnmem]

theorem smallComplete_of_sparse_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallSparseCompleteCheck rb rc k lookup = true) :
    SmallComplete rb rc k (guardedSmallLookup rb rc k lookup) := by
  intro n hn hn4 hn25 hlt
  have hnmem : n.val ∈ smallCandidates rb rc k :=
    mem_smallCandidates hn n.isLt hn4 hn25 hlt
  rw [smallSparseCompleteCheck, List.all_eq_true] at h
  have hc := h n.val hnmem
  simp [hn, hn4, hn25, hlt] at hc
  simpa [guardedSmallLookup, hnmem] using hc

theorem smallCompleteExcept15_of_sparse_check {rb rc k : ℕ} {lookup : SmallLookup}
    (h : smallSparseCompleteExcept15Check rb rc k lookup = true) :
    SmallCompleteExcept15 rb rc k (guardedSmallLookup rb rc k lookup) := by
  intro n hn hn15 hn4 hn25 hlt
  have hnmem : n.val ∈ smallCandidates rb rc k :=
    mem_smallCandidates hn n.isLt hn4 hn25 hlt
  rw [smallSparseCompleteExcept15Check, List.all_eq_true] at h
  have hc := h n.val hnmem
  simp [hn, hn15, hn4, hn25, hlt] at hc
  simpa [guardedSmallLookup, hnmem] using hc

private theorem table_bound {rb rc k n : ℕ}
    (hroute : RouteValid rb rc k)
    (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0)
    (hlt : n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2) :
    n < cleanD rb rc k * 16 := by
  simp only [natRemainder_eq] at *
  have hs := (routeS_spec hroute hn4 hn25).1
  have hp := Nat.pow_le_pow_left hs 2
  have hm := Nat.mul_le_mul_left (cleanD rb rc k) hp
  exact hlt.trans_le (by simpa [natRemainder_eq] using hm)

theorem small_rep_of_table {rb rc k n : ℕ} {lookup : SmallLookup}
    (hroute : RouteValid rb rc k)
    (hsound : SmallSound rb rc k lookup)
    (hcomplete : SmallComplete rb rc k lookup)
    (hn : 0 < n) (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0)
    (hlt : n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2) :
    ChildRep rb rc k n := by
  simp only [natRemainder_eq] at *
  let nf : Fin (cleanD rb rc k * 16) :=
    ⟨n, table_bound hroute hn4 hn25 hlt⟩
  have hc := hcomplete nf (by simpa [nf]) (by simpa [nf]) (by simpa [nf])
    (by simpa [nf, natRemainder_eq] using hlt)
  have hs := hsound nf
  generalize heq : lookup n = o at hc hs
  cases o with
  | none => simp at hc
  | some v =>
      refine ⟨v 0, v 1, v 2, v 3, ?_⟩
      simpa [nf, heq] using hs

theorem small_rep_except15_of_table {rb rc k n : ℕ} {lookup : SmallLookup}
    (hroute : RouteValid rb rc k)
    (hsound : SmallSound rb rc k lookup)
    (hcomplete : SmallCompleteExcept15 rb rc k lookup)
    (hn : 0 < n) (hn15 : n ≠ 15) (hn4 : (Nat.mod n 4) ≠ 0) (hn25 : (Nat.mod n 25) ≠ 0)
    (hlt : n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2) :
    ChildRep rb rc k n := by
  simp only [natRemainder_eq] at *
  let nf : Fin (cleanD rb rc k * 16) :=
    ⟨n, table_bound hroute hn4 hn25 hlt⟩
  have hc := hcomplete nf (by simpa [nf]) (by simpa [nf]) (by simpa [nf])
    (by simpa [nf]) (by simpa [nf, natRemainder_eq] using hlt)
  have hs := hsound nf
  generalize heq : lookup n = o at hc hs
  cases o with
  | none => simp at hc
  | some v =>
      refine ⟨v 0, v 1, v 2, v 3, ?_⟩
      simpa [nf, heq] using hs

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
