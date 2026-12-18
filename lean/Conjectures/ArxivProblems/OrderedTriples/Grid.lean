import Mathlib
import Conjectures.ArxivProblems.OrderedTriples.Entropy
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

-- ===== M2JointGrid =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- Earliest start of `i` in the tiling of `R` with lengths `w`: the largest `w`-sum of an `R`-chain of
strict `R`-predecessors of `i` (the empty chain gives `0`). -/
def chainStart (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  sSup ((fun s => ∑ j ∈ s, w j) '' {s | IsQChain R s ∧ ∀ j ∈ s, R j i})

/-- **Specification of the joint grid** (§3, 'The joint grid'). Rectangle `i` (for `p_i > 0`) is the
product of the `Ā`-interval of tile `i` in the `A`-tiling (length `p_i/u_i`) and the `B̄`-interval in the
`B`-tiling (length `p_i/v_i`), with density `u_i v_i / p_i`. The grid is the common subdivision at all
endpoints. Processing is by label in chronological order, then by row, then by column, inside a
rectangle. -/
structure JointGrid (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ) where
  G : Grid
  /-- which rectangle a cell lies in (`none`: empty cell) -/
  lab : Fin G.R → Fin G.C → Option (Fin N)
  rowLo : Fin N → ℕ
  rowHi : Fin N → ℕ
  colLo : Fin N → ℕ
  colHi : Fin N → ℕ
  lab_spec : ∀ r c i, lab r c = some i ↔
    (0 < p i ∧ rowLo i ≤ r.val ∧ r.val < rowHi i ∧ colLo i ≤ c.val ∧ c.val < colHi i)
  mass_spec : ∀ r c, G.a r c =
    match lab r c with
    | some i => u i * v i / p i * G.dx r * G.dy c
    | none => 0
  row_start : ∀ i, 0 < p i → G.X (rowLo i) = chainStart (compl A.rel) (fun j => p j / u j) i
  row_len : ∀ i, 0 < p i → G.X (rowHi i) - G.X (rowLo i) = p i / u i
  col_start : ∀ i, 0 < p i → G.Y (colLo i) = chainStart (compl B.rel) (fun j => p j / v j) i
  col_len : ∀ i, 0 < p i → G.Y (colHi i) - G.Y (colLo i) = p i / v i
  side_one : G.side = 1
  side_one' : ∑ j, G.dy j = 1
  π : Processing G
  /-- label first, then row, then column -/
  rank_spec : ∀ c c' i i', lab c.1 c.2 = some i → lab c'.1 c'.2 = some i' →
    (π.rank c < π.rank c' ↔ (i < i' ∨ (i = i' ∧ (c.1 < c'.1 ∨ (c.1 = c'.1 ∧ c.2 < c'.2)))))

section hypotheses
variable (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ)

/-- Standing hypotheses of §3, for normalised masses. -/
structure Setting : Prop where
  disj : Disjoint2 A B
  hA : HasOrderCompl A
  hB : HasOrderCompl B
  hp : ∀ i, 0 ≤ p i
  htot : total p = 1
  hu : IsOptimizer A.rel p u
  hv : IsOptimizer B.rel p v
end hypotheses

/-- Extending an `R`-chain of predecessors of `j` by `j` gives a chain of predecessors of `i`, so the
earliest start of `i` is at least the end of `j`. -/
lemma chainStart_step (R : FwdOrder N) (w : Fin N → ℝ) {j i : Fin N} (hji : R.rel j i) :
    chainStart R.rel w j + w j ≤ chainStart R.rel w i := by
  have hfin : ∀ k, BddAbove ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l k}) :=
    fun k => (Set.toFinite _).bddAbove
  have hne : ({s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l j} : Set (Finset (Fin N))).Nonempty :=
    ⟨∅, fun a ha => by simp at ha, fun l hl => by simp at hl⟩
  unfold chainStart
  rw [← le_sub_iff_add_le]
  apply csSup_le (hne.image _)
  rintro _ ⟨s, ⟨hs, hsj⟩, rfl⟩
  show (∑ l ∈ s, w l) ≤ _
  rw [le_sub_iff_add_le]
  have hjs : j ∉ s := fun hj => lt_irrefl _ (R.fwd _ _ (hsj j hj))
  have hmem : insert j s ∈ {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l i} := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · subst ha hb
        exact absurd hab (lt_irrefl _)
      · subst ha
        exact absurd (R.fwd _ _ (hsj b hb)) (not_lt.mpr hab.le)
      · subst hb
        exact hsj a ha
      · exact hs a ha b hb hab
    · intro l hl
      rw [Finset.mem_insert] at hl
      rcases hl with hl | hl
      · subst hl
        exact hji
      · exact R.trans _ _ _ (hsj l hl) hji
  have h2 : (∑ l ∈ insert j s, w l) ≤
      sSup ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l i}) :=
    le_csSup (hfin i) ⟨insert j s, hmem, rfl⟩
  rw [Finset.sum_insert hjs] at h2
  linarith

/-- Crossing past row `r` raises the `x`-coordinate by at least its width. -/
lemma jg_X_gap (G : Grid) (r : Fin G.R) (i' : ℕ) (h : r.val < i') : G.dx r ≤ G.X i' - G.X r.val := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.R => (if q.val < i' then G.dx q else 0) - (if q.val < r.val then G.dx q else 0))
    (fun q _ => by
      have := G.dx_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ r)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- Crossing past column `c` raises the `y`-coordinate by at least its width. -/
lemma jg_Y_gap (G : Grid) (c : Fin G.C) (j' : ℕ) (h : c.val < j') : G.dy c ≤ G.Y j' - G.Y c.val := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.C => (if q.val < j' then G.dy q else 0) - (if q.val < c.val then G.dy q else 0))
    (fun q _ => by
      have := G.dy_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ c)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- An occupied cell of the joint grid carries a label. -/
lemma JointGrid.lab_of_occ {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (c : Fin J.G.R × Fin J.G.C) (hc : J.G.Occ c) : ∃ i, J.lab c.1 c.2 = some i := by
  rcases hl : J.lab c.1 c.2 with _ | i
  · have hm := J.mass_spec c.1 c.2
    rw [hl] at hm
    exact absurd hc (by unfold Grid.Occ; rw [hm]; exact lt_irrefl 0)
  · exact ⟨i, rfl⟩

/-- An `Ā`-comparison puts the whole row interval of the earlier label before that of the later one. -/
lemma JointGrid.rowHi_le_rowLo {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {j i : Fin N} (hji : compl A.rel j i)
    (hpj : 0 < p j) (hpi : 0 < p i) (hRi : J.rowLo i < J.G.R) : J.rowHi j ≤ J.rowLo i := by
  by_contra hlt
  push Not at hlt
  have hstep : chainStart (compl A.rel) (fun l => p l / u l) j + p j / u j ≤
      chainStart (compl A.rel) (fun l => p l / u l) i := chainStart_step (complOrder A h.hA) _ hji
  have e1 := J.row_start j hpj
  have e2 := J.row_len j hpj
  have e3 := J.row_start i hpi
  have hgap : J.G.dx ⟨J.rowLo i, hRi⟩ ≤ J.G.X (J.rowHi j) - J.G.X (J.rowLo i) :=
    jg_X_gap J.G ⟨J.rowLo i, hRi⟩ (J.rowHi j) hlt
  have hdx := J.G.dx_pos ⟨J.rowLo i, hRi⟩
  linarith

/-- A `B̄`-comparison puts the whole column interval of the earlier label before that of the later one. -/
lemma JointGrid.colHi_le_colLo {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {j i : Fin N} (hji : compl B.rel j i)
    (hpj : 0 < p j) (hpi : 0 < p i) (hCi : J.colLo i < J.G.C) : J.colHi j ≤ J.colLo i := by
  by_contra hlt
  push Not at hlt
  have hstep : chainStart (compl B.rel) (fun l => p l / v l) j + p j / v j ≤
      chainStart (compl B.rel) (fun l => p l / v l) i := chainStart_step (complOrder B h.hB) _ hji
  have e1 := J.col_start j hpj
  have e2 := J.col_len j hpj
  have e3 := J.col_start i hpi
  have hgap : J.G.dy ⟨J.colLo i, hCi⟩ ≤ J.G.Y (J.colHi j) - J.G.Y (J.colLo i) :=
    jg_Y_gap J.G ⟨J.colLo i, hCi⟩ (J.colHi j) hlt
  have hdy := J.G.dy_pos ⟨J.colLo i, hCi⟩
  linarith

lemma jg_X_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.X m ≤ G.X n := by
  unfold Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dx_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma jg_Y_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.Y m ≤ G.Y n := by
  unfold Grid.Y
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dy_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma jg_X_sat (G : Grid) {n : ℕ} (h : G.R ≤ n) : G.X n = G.X G.R := by
  unfold Grid.X
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_pos (lt_of_lt_of_le r.isLt h), if_pos r.isLt]

lemma jg_Y_sat (G : Grid) {n : ℕ} (h : G.C ≤ n) : G.Y n = G.Y G.C := by
  unfold Grid.Y
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_pos (lt_of_lt_of_le r.isLt h), if_pos r.isLt]

lemma jg_X_sub (G : Grid) {lo hi : ℕ} (h : lo ≤ hi) :
    G.X hi - G.X lo = ∑ r : Fin G.R, if lo ≤ r.val ∧ r.val < hi then G.dx r else 0 := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

lemma jg_Y_sub (G : Grid) {lo hi : ℕ} (h : lo ≤ hi) :
    G.Y hi - G.Y lo = ∑ r : Fin G.C, if lo ≤ r.val ∧ r.val < hi then G.dy r else 0 := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

/-- A labelled cell has positive mass. -/
lemma JointGrid.occ_of_lab {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {r : Fin J.G.R} {c : Fin J.G.C} {k : Fin N}
    (hl : J.lab r c = some k) : J.G.Occ (r, c) := by
  have hpk := ((J.lab_spec r c k).1 hl).1
  show 0 < J.G.a r c
  rw [J.mass_spec r c, hl]
  show 0 < u k * v k / p k * J.G.dx r * J.G.dy c
  exact mul_pos (mul_pos (div_pos (mul_pos (h.hu.1.2.1 k hpk) (h.hv.1.2.1 k hpk)) hpk) (J.G.dx_pos r))
    (J.G.dy_pos c)

/-- A rectangle with positive mass has a nonempty row range inside the grid. -/
lemma JointGrid.row_pos {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (hk : 0 < p k) :
    J.rowLo k < J.rowHi k ∧ J.rowLo k < J.G.R := by
  have hl := J.row_len k hk
  have hq : 0 < p k / u k := div_pos hk (h.hu.1.2.1 k hk)
  have h1 : J.rowLo k < J.rowHi k := by
    by_contra hc
    push Not at hc
    have := jg_X_mono J.G hc
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  have e1 := jg_X_sat J.G hc
  have e2 := jg_X_sat J.G (hc.trans h1.le)
  linarith

/-- A rectangle with positive mass has a nonempty column range inside the grid. -/
lemma JointGrid.col_pos {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (hk : 0 < p k) :
    J.colLo k < J.colHi k ∧ J.colLo k < J.G.C := by
  have hl := J.col_len k hk
  have hq : 0 < p k / v k := div_pos hk (h.hv.1.2.1 k hk)
  have h1 : J.colLo k < J.colHi k := by
    by_contra hc
    push Not at hc
    have := jg_Y_mono J.G hc
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  have e1 := jg_Y_sat J.G hc
  have e2 := jg_Y_sat J.G (hc.trans h1.le)
  linarith

/-- The labels whose rectangles meet a common row form an `A`-chain. -/
lemma JointGrid.rowCover_chain {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (r : Fin J.G.R) :
    IsQChain A.rel (univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)) := by
  intro a ha b hb hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hA
  have := J.rowHi_le_rowLo h ⟨hab, hA⟩ ha.1 hb.1 (lt_of_le_of_lt hb.2.1 r.isLt)
  omega

/-- The labels whose rectangles meet a common column form a `B`-chain. -/
lemma JointGrid.colCover_chain {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (c : Fin J.G.C) :
    IsQChain B.rel (univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)) := by
  intro a ha b hb hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hB
  have := J.colHi_le_colLo h ⟨hab, hB⟩ ha.1 hb.1 (lt_of_le_of_lt hb.2.1 c.isLt)
  omega

/-- **Filling, row form**: the `u`-durations of the labels over any row sum to one (the `A`-tiling fills
the unit square). Each row sum is at most one (an `A`-chain), and their `dx`-weighted total is
`Σ u_k · p_k/u_k = 1 = Σ dx`. -/
lemma JointGrid.rowSum_eq_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (r : Fin J.G.R) :
    ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k = 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Fin J.G.R → ℝ, ∀ r, S r =
      ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ r, S r ≤ 1 := fun r => by
    rw [hS]
    exact h.hu.1.2.2 _ (J.rowCover_chain h r)
  have inner : ∀ k, (∑ r : Fin J.G.R,
      if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) = p k := by
    intro k
    by_cases hk : 0 < p k
    · have e := jg_X_sub J.G (J.row_pos h hk).1.le
      rw [J.row_len k hk] at e
      have e2 : (∑ r : Fin J.G.R,
          if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) =
          (∑ r : Fin J.G.R, if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r else 0) * u k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
        · rw [if_pos ⟨hk, hr⟩, if_pos hr]
        · rw [if_neg (fun hh => hr hh.2), if_neg hr, zero_mul]
      rw [e2, ← e, div_mul_cancel₀ _ (h.hu.1.2.1 k hk).ne']
    · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (h.hp k)
      rw [Finset.sum_eq_zero (fun r _ => if_neg (fun hh => hk hh.1)), hk0]
  have htot : ∑ r, J.G.dx r * S r = 1 := by
    calc ∑ r, J.G.dx r * S r = ∑ r : Fin J.G.R, ∑ k : Fin N,
          (if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hS, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ k : Fin N, ∑ r : Fin J.G.R,
          (if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin N, p k := Finset.sum_congr rfl fun k _ => inner k
      _ = 1 := h.htot
  have hside : ∑ r, J.G.dx r = 1 := J.side_one
  have hz : ∑ r, J.G.dx r * (1 - S r) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [htot, hside, sub_self]
  have hnn : ∀ r, 0 ≤ J.G.dx r * (1 - S r) := fun r =>
    mul_nonneg (J.G.dx_pos r).le (sub_nonneg.mpr (hle r))
  have h1 : J.G.dx r * (1 - S r) ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r)
  have h2 : 1 - S r ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (J.G.dx_pos r) hc
    linarith
  rw [← hS r]
  linarith [hle r]

/-- **Filling, column form**: the `v`-durations of the labels over any column sum to one. -/
lemma JointGrid.colSum_eq_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (c : Fin J.G.C) :
    ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k = 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Fin J.G.C → ℝ, ∀ c, S c =
      ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ c, S c ≤ 1 := fun c => by
    rw [hS]
    exact h.hv.1.2.2 _ (J.colCover_chain h c)
  have inner : ∀ k, (∑ c : Fin J.G.C,
      if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) = p k := by
    intro k
    by_cases hk : 0 < p k
    · have e := jg_Y_sub J.G (J.col_pos h hk).1.le
      rw [J.col_len k hk] at e
      have e2 : (∑ c : Fin J.G.C,
          if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) =
          (∑ c : Fin J.G.C, if (J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c else 0) * v k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : J.colLo k ≤ c.val ∧ c.val < J.colHi k
        · rw [if_pos ⟨hk, hc⟩, if_pos hc]
        · rw [if_neg (fun hh => hc hh.2), if_neg hc, zero_mul]
      rw [e2, ← e, div_mul_cancel₀ _ (h.hv.1.2.1 k hk).ne']
    · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (h.hp k)
      rw [Finset.sum_eq_zero (fun c _ => if_neg (fun hh => hk hh.1)), hk0]
  have htot : ∑ c, J.G.dy c * S c = 1 := by
    calc ∑ c, J.G.dy c * S c = ∑ c : Fin J.G.C, ∑ k : Fin N,
          (if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hS, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ k : Fin N, ∑ c : Fin J.G.C,
          (if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin N, p k := Finset.sum_congr rfl fun k _ => inner k
      _ = 1 := h.htot
  have hside : ∑ c, J.G.dy c = 1 := J.side_one'
  have hz : ∑ c, J.G.dy c * (1 - S c) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [htot, hside, sub_self]
  have hnn : ∀ c, 0 ≤ J.G.dy c * (1 - S c) := fun c =>
    mul_nonneg (J.G.dy_pos c).le (sub_nonneg.mpr (hle c))
  have h1 : J.G.dy c * (1 - S c) ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_univ c)
  have h2 : 1 - S c ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (J.G.dy_pos c) hc
    linarith
  rw [← hS c]
  linarith [hle c]

lemma chainStart_nonneg (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) :
    0 ≤ chainStart R w i := by
  unfold chainStart
  have h := le_csSup (Set.toFinite ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i})).bddAbove
    (⟨∅, ⟨fun a ha => by simp at ha, fun l hl => by simp at hl⟩, rfl⟩ :
      (∑ l ∈ (∅ : Finset (Fin N)), w l) ∈ (fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i})
  simpa using h

lemma chainStart_attained (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) :
    ∃ s, IsQChain R s ∧ (∀ l ∈ s, R l i) ∧ ∑ l ∈ s, w l = chainStart R w i := by
  have hne : ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i}).Nonempty :=
    ⟨_, ∅, ⟨fun a ha => by simp at ha, fun l hl => by simp at hl⟩, rfl⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hne.csSup_mem (Set.toFinite _)
  exact ⟨s, hs1, hs2, hs⟩

/-- A birth cell's label has no positive-mass `A`-predecessor: otherwise its `A`-start is positive, and
by filling an earlier label already occupies the birth's row. -/
lemma JointGrid.no_birth_of_predA {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) {j : Fin N} (hpj : 0 < p j) (hji : A.rel j i) : False := by
  obtain ⟨hpi, hlo, hhi, -, -⟩ := (J.lab_spec _ _ _).1 hi
  have hs_pos : 0 < chainStart A.rel u i := by
    have h1 := chainStart_step A u hji
    have h2 := chainStart_nonneg A.rel u j
    have h3 := h.hu.1.2.1 j hpj
    linarith
  obtain ⟨C, hC, hCi, hCsum⟩ := chainStart_attained A.rel u i
  by_cases hex : ∃ k, 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k ∧ k < i
  · obtain ⟨k, hpk, hk1, hk2, hki⟩ := hex
    have hcp := J.col_pos h hpk
    have hlq : J.lab c.1 ⟨J.colLo k, hcp.2⟩ = some k :=
      (J.lab_spec _ _ _).2 ⟨hpk, hk1, hk2, le_refl _, hcp.1⟩
    have h1 := hc.2.1 ⟨J.colLo k, hcp.2⟩ (J.occ_of_lab h hlq)
    have h2 := (J.rank_spec (c.1, ⟨J.colLo k, hcp.2⟩) c k i hlq hi).2 (Or.inl hki)
    omega
  · push Not at hex
    have hcov := J.rowSum_eq_one h c.1
    have hich := J.rowCover_chain h c.1
    have hiin : i ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, hlo, hhi⟩
    have hchain : IsQChain A.rel
        (C ∪ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · have hb' := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        rcases eq_or_lt_of_le (hex b hb'.1 hb'.2.1 hb'.2.2) with hib | hib
        · rw [← hib]
          exact hCi a ha
        · exact A.trans _ _ _ (hCi a ha) (hich i hiin b hb hib)
      · have ha' := ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        have h1 := hex a ha'.1 ha'.2.1 ha'.2.2
        have h2 := A.fwd _ _ (hCi b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · exact hich a ha b hb hab
    have hdisj : Disjoint C (univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 := hex a hb.1 hb.2.1 hb.2.2
      have h2 := A.fwd _ _ (hCi a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hb := h.hu.1.2.2 _ hchain
    rw [Finset.sum_union hdisj, hCsum, hcov] at hb
    linarith

/-- The same for `B`: a birth cell's label has no positive-mass `B`-predecessor. -/
lemma JointGrid.no_birth_of_predB {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) {j : Fin N} (hpj : 0 < p j) (hji : B.rel j i) : False := by
  obtain ⟨hpi, -, -, hlo, hhi⟩ := (J.lab_spec _ _ _).1 hi
  have hs_pos : 0 < chainStart B.rel v i := by
    have h1 := chainStart_step B v hji
    have h2 := chainStart_nonneg B.rel v j
    have h3 := h.hv.1.2.1 j hpj
    linarith
  obtain ⟨C, hC, hCi, hCsum⟩ := chainStart_attained B.rel v i
  by_cases hex : ∃ k, 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k ∧ k < i
  · obtain ⟨k, hpk, hk1, hk2, hki⟩ := hex
    have hrp := J.row_pos h hpk
    have hlq : J.lab ⟨J.rowLo k, hrp.2⟩ c.2 = some k :=
      (J.lab_spec _ _ _).2 ⟨hpk, le_refl _, hrp.1, hk1, hk2⟩
    have h1 := hc.2.2 ⟨J.rowLo k, hrp.2⟩ (J.occ_of_lab h hlq)
    have h2 := (J.rank_spec (⟨J.rowLo k, hrp.2⟩, c.2) c k i hlq hi).2 (Or.inl hki)
    omega
  · push Not at hex
    have hcov := J.colSum_eq_one h c.2
    have hich := J.colCover_chain h c.2
    have hiin : i ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, hlo, hhi⟩
    have hchain : IsQChain B.rel
        (C ∪ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · have hb' := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        rcases eq_or_lt_of_le (hex b hb'.1 hb'.2.1 hb'.2.2) with hib | hib
        · rw [← hib]
          exact hCi a ha
        · exact B.trans _ _ _ (hCi a ha) (hich i hiin b hb hib)
      · have ha' := ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        have h1 := hex a ha'.1 ha'.2.1 ha'.2.2
        have h2 := B.fwd _ _ (hCi b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · exact hich a ha b hb hab
    have hdisj : Disjoint C (univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 := hex a hb.1 hb.2.1 hb.2.2
      have h2 := B.fwd _ _ (hCi a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hb := h.hv.1.2.2 _ hchain
    rw [Finset.sum_union hdisj, hCsum, hcov] at hb
    linarith

/-- A birth is the first cell (lowest row, then lowest column) of its rectangle. -/
lemma JointGrid.birth_is_first {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) : c.1.val = J.rowLo i ∧ c.2.val = J.colLo i := by
  obtain ⟨hpi, hlo, hhi, hclo, hchi⟩ := (J.lab_spec _ _ _).1 hi
  have hrp := J.row_pos h hpi
  have hcp := J.col_pos h hpi
  constructor
  · by_contra hne
    have hlt : J.rowLo i < c.1.val := lt_of_le_of_ne hlo (Ne.symm hne)
    have hl : J.lab ⟨J.rowLo i, hrp.2⟩ c.2 = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, le_refl _, hrp.1, hclo, hchi⟩
    have h1 := hc.2.2 ⟨J.rowLo i, hrp.2⟩ (J.occ_of_lab h hl)
    have h2 := (J.rank_spec (⟨J.rowLo i, hrp.2⟩, c.2) c i i hl hi).2 (Or.inr ⟨rfl, Or.inl hlt⟩)
    omega
  · by_contra hne
    have hlt : J.colLo i < c.2.val := lt_of_le_of_ne hclo (Ne.symm hne)
    have hl : J.lab c.1 ⟨J.colLo i, hcp.2⟩ = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, hlo, hhi, le_refl _, hcp.1⟩
    have h1 := hc.2.1 ⟨J.colLo i, hcp.2⟩ (J.occ_of_lab h hl)
    have h2 := (J.rank_spec (c.1, ⟨J.colLo i, hcp.2⟩) c i i hl hi).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
    omega

/-- The first cell of the rectangle of a common minimum is a birth. -/
lemma JointGrid.first_is_birth {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {i : Fin N} (hcm : IsCommonMin A.rel B.rel p i)
    (c : Fin J.G.R × Fin J.G.C) (hc1 : c.1.val = J.rowLo i) (hc2 : c.2.val = J.colLo i) :
    J.π.IsBirth c := by
  have hpi := hcm.1
  have hrp := J.row_pos h hpi
  have hcp := J.col_pos h hpi
  have hl : J.lab c.1 c.2 = some i :=
    (J.lab_spec _ _ _).2 ⟨hpi, hc1.ge, by rw [hc1]; exact hrp.1, hc2.ge, by rw [hc2]; exact hcp.1⟩
  refine ⟨J.occ_of_lab h hl, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk⟩ := J.lab_of_occ (c.1, q) hq
    replace hk : J.lab c.1 q = some k := hk
    obtain ⟨hpk, hk1, hk2, hk3, -⟩ := (J.lab_spec _ _ _).1 hk
    rcases lt_trichotomy k i with hki | hki | hki
    · exfalso
      have hA : A.rel k i := by
        by_contra hA
        have := J.rowHi_le_rowLo h ⟨hki, hA⟩ hpk hpi hrp.2
        have hk2' : c.1.val < J.rowHi k := hk2
        omega
      exact (hcm.2 k hpk).1 hA
    · rw [hki] at hk hk3
      rcases eq_or_lt_of_le hk3 with heq | hlt
      · have hq : q = c.2 := Fin.ext (by rw [← heq, hc2])
        exact le_of_eq (congrArg J.π.rank (Prod.ext rfl hq.symm))
      · exact ((J.rank_spec c (c.1, q) i i hl hk).2
          (Or.inr ⟨rfl, Or.inr ⟨rfl, by show c.2.val < q.val; omega⟩⟩)).le
    · exact ((J.rank_spec c (c.1, q) i k hl hk).2 (Or.inl hki)).le
  · intro q hq
    obtain ⟨k, hk⟩ := J.lab_of_occ (q, c.2) hq
    replace hk : J.lab q c.2 = some k := hk
    obtain ⟨hpk, hk1, -, hk3, hk4⟩ := (J.lab_spec _ _ _).1 hk
    rcases lt_trichotomy k i with hki | hki | hki
    · exfalso
      have hB : B.rel k i := by
        by_contra hB
        have := J.colHi_le_colLo h ⟨hki, hB⟩ hpk hpi hcp.2
        have hk4' : c.2.val < J.colHi k := hk4
        omega
      exact (hcm.2 k hpk).2 hB
    · rw [hki] at hk hk1
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · have hq : q = c.1 := Fin.ext (by rw [← heq, hc1])
        exact le_of_eq (congrArg J.π.rank (Prod.ext hq.symm rfl))
      · exact ((J.rank_spec c (q, c.2) i i hl hk).2
          (Or.inr ⟨rfl, Or.inl (by show c.1.val < q.val; omega)⟩)).le
    · exact ((J.rank_spec c (q, c.2) i k hl hk).2 (Or.inl hki)).le

/-- Completed `A`-height over row `r` after all labels with index `< m`. -/
def JointGrid.preRow {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (m : ℕ)
    (r : Fin J.G.R) : ℝ :=
  ∑ k ∈ univ.filter (fun k => (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ k.val < m), u k

/-- Completed `B`-height over column `c` after all labels with index `< m`. -/
def JointGrid.preCol {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (m : ℕ)
    (c : Fin J.G.C) : ℝ :=
  ∑ k ∈ univ.filter (fun k => (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) ∧ k.val < m), v k

lemma isQChain_mono {R : Fin N → Fin N → Prop} {s t : Finset (Fin N)} (ht : IsQChain R t) (hst : s ⊆ t) :
    IsQChain R s := fun a ha b hb hab => ht a (hst ha) b (hst hb) hab

lemma chainSum_le_start (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (k : Fin N) (s : Finset (Fin N))
    (hs : IsQChain R s) (hsk : ∀ j ∈ s, R j k) : ∑ j ∈ s, w j ≤ chainStart R w k := by
  unfold chainStart
  exact le_csSup (Set.toFinite _).bddAbove ⟨s, ⟨hs, hsk⟩, rfl⟩

/-- **Completed height across an active row** (§3 'Tilings'): over a row of rectangle `k`, the labels
before `k` fill exactly `[0, chainStart A u k)`. -/
lemma JointGrid.preRow_eq_start {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (r : Fin J.G.R)
    (hk : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) :
    J.preRow k.val r = chainStart A.rel u k := by
  have hch := J.rowCover_chain h r
  have hpred : ∀ j ∈ univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ j.val < k.val),
      A.rel j k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hA
    have := J.rowHi_le_rowLo h ⟨hj.2, hA⟩ hj.1.1 hk.1 (lt_of_le_of_lt hk.2.1 r.isLt)
    omega
  apply le_antisymm
  · exact chainSum_le_start A.rel u k _ (isQChain_mono hch (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) hpred
  · obtain ⟨C, hC, hCk, hCsum⟩ := chainStart_attained A.rel u k
    have hkin : k ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    have hD : IsQChain A.rel
        (C ∪ univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ ¬ j.val < k.val)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hkb : k ≤ b := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
        rcases eq_or_lt_of_le hkb with hkb | hkb
        · rw [← hkb]
          exact hCk a ha
        · have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hb.1
          exact A.trans _ _ _ (hCk a ha) (hch k hkin b hbin hkb)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp ha.2)
        have h2 := A.fwd _ _ (hCk b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hain : a ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha.1
        have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb.1
        exact hch a hain b hbin hab
    have hdisj : Disjoint C
        (univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ ¬ j.val < k.val)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
      have h2 := A.fwd _ _ (hCk a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hle := h.hu.1.2.2 _ hD
    rw [Finset.sum_union hdisj, hCsum] at hle
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j)) (fun j => j.val < k.val) u
    rw [Finset.filter_filter, Finset.filter_filter, J.rowSum_eq_one h r] at hsplit
    unfold JointGrid.preRow
    linarith

/-- **Completed height across an active column**: the `B` version. -/
lemma JointGrid.preCol_eq_start {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (c : Fin J.G.C)
    (hk : 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) :
    J.preCol k.val c = chainStart B.rel v k := by
  have hch := J.colCover_chain h c
  have hpred : ∀ j ∈ univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ j.val < k.val),
      B.rel j k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hB
    have := J.colHi_le_colLo h ⟨hj.2, hB⟩ hj.1.1 hk.1 (lt_of_le_of_lt hk.2.1 c.isLt)
    omega
  apply le_antisymm
  · exact chainSum_le_start B.rel v k _ (isQChain_mono hch (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) hpred
  · obtain ⟨C, hC, hCk, hCsum⟩ := chainStart_attained B.rel v k
    have hkin : k ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    have hD : IsQChain B.rel
        (C ∪ univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ ¬ j.val < k.val)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hkb : k ≤ b := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
        rcases eq_or_lt_of_le hkb with hkb | hkb
        · rw [← hkb]
          exact hCk a ha
        · have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hb.1
          exact B.trans _ _ _ (hCk a ha) (hch k hkin b hbin hkb)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp ha.2)
        have h2 := B.fwd _ _ (hCk b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hain : a ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha.1
        have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb.1
        exact hch a hain b hbin hab
    have hdisj : Disjoint C
        (univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ ¬ j.val < k.val)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
      have h2 := B.fwd _ _ (hCk a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hle := h.hv.1.2.2 _ hD
    rw [Finset.sum_union hdisj, hCsum] at hle
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j)) (fun j => j.val < k.val) v
    rw [Finset.filter_filter, Finset.filter_filter, J.colSum_eq_one h c] at hsplit
    unfold JointGrid.preCol
    linarith

/-- Completed heights are at most one. -/
lemma JointGrid.preRow_le_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (r : Fin J.G.R) : J.preRow m r ≤ 1 := by
  rw [← J.rowSum_eq_one h r]
  unfold JointGrid.preRow
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => h.hu.1.1 j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

lemma JointGrid.preCol_le_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (c : Fin J.G.C) : J.preCol m c ≤ 1 := by
  rw [← J.colSum_eq_one h c]
  unfold JointGrid.preCol
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => h.hv.1.1 j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

/-- **Completed heights are nonincreasing** along rows (chronological prefixes are down-sets). -/
lemma JointGrid.preRow_anti {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (r r' : Fin J.G.R) (hrr : r ≤ r') :
    J.preRow m r' ≤ J.preRow m r := by
  by_cases hex : (univ.filter (fun k => (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ m ≤ k.val)).Nonempty
  · obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image _ id hex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
    have hrr' : r.val ≤ r'.val := hrr
    have e : J.preRow m r = J.preRow k.val r := by
      unfold JointGrid.preRow
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨hj, hjm⟩
        exact ⟨hj, lt_of_lt_of_le hjm hkmem.2⟩
      · rintro ⟨hj, hjk⟩
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        have := hkmin j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩)
        have : k.val ≤ j.val := this
        omega
    rw [e, J.preRow_eq_start h r hkmem.1]
    unfold JointGrid.preRow
    refine chainSum_le_start A.rel u k _ (isQChain_mono (J.rowCover_chain h r') (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hkmem.2)
    by_contra hA
    have := J.rowHi_le_rowLo h ⟨hjk, hA⟩ hj.1.1 hkmem.1.1 (lt_of_le_of_lt hkmem.1.2.1 r.isLt)
    omega
  · have e : J.preRow m r = 1 := by
      rw [← J.rowSum_eq_one h r]
      unfold JointGrid.preRow
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · exact fun hj => hj.1
      · intro hj
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        exact hex ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩⟩
    rw [e]
    exact J.preRow_le_one h m r'

/-- **Completed heights are nonincreasing** along columns. -/
lemma JointGrid.preCol_anti {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (c c' : Fin J.G.C) (hcc : c ≤ c') :
    J.preCol m c' ≤ J.preCol m c := by
  by_cases hex : (univ.filter (fun k => (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) ∧ m ≤ k.val)).Nonempty
  · obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image _ id hex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
    have hcc' : c.val ≤ c'.val := hcc
    have e : J.preCol m c = J.preCol k.val c := by
      unfold JointGrid.preCol
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨hj, hjm⟩
        exact ⟨hj, lt_of_lt_of_le hjm hkmem.2⟩
      · rintro ⟨hj, hjk⟩
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        have := hkmin j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩)
        have : k.val ≤ j.val := this
        omega
    rw [e, J.preCol_eq_start h c hkmem.1]
    unfold JointGrid.preCol
    refine chainSum_le_start B.rel v k _ (isQChain_mono (J.colCover_chain h c') (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hkmem.2)
    by_contra hB
    have := J.colHi_le_colLo h ⟨hjk, hB⟩ hj.1.1 hkmem.1.1 (lt_of_le_of_lt hkmem.1.2.1 c.isLt)
    omega
  · have e : J.preCol m c = 1 := by
      rw [← J.colSum_eq_one h c]
      unfold JointGrid.preCol
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · exact fun hj => hj.1
      · intro hj
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        exact hex ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩⟩
    rw [e]
    exact J.preCol_le_one h m c'

/-- Processed fraction of row `r` inside rectangle `k` at time `t`. -/
def JointGrid.rowFrac {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (t : ℕ)
    (k : Fin N) (r : Fin J.G.R) : ℝ :=
  v k / p k * ∑ q : Fin J.G.C,
    if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0

/-- Processed fraction of column `q` inside rectangle `k` at time `t`. -/
def JointGrid.colFrac {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (t : ℕ)
    (k : Fin N) (q : Fin J.G.C) : ℝ :=
  u k / p k * ∑ r : Fin J.G.R,
    if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0

/-- The mass of a cell as a sum over labels. -/
lemma JointGrid.mass_eq_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (r : Fin J.G.R) (q : Fin J.G.C) :
    J.G.a r q = ∑ k : Fin N, if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
      (J.colLo k ≤ q.val ∧ q.val < J.colHi k) then u k * v k / p k * J.G.dx r * J.G.dy q else 0 := by
  rcases hl : J.lab r q with _ | i
  · rw [J.mass_spec, hl]
    dsimp only
    symm
    refine Finset.sum_eq_zero fun k _ => if_neg fun hk => ?_
    have := (J.lab_spec r q k).2 ⟨hk.1.1, hk.1.2.1, hk.1.2.2, hk.2.1, hk.2.2⟩
    rw [hl] at this
    simp at this
  · rw [J.mass_spec, hl]
    dsimp only
    rw [Finset.sum_eq_single i]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := (J.lab_spec r q i).1 hl
      rw [if_pos ⟨⟨a1, a2, a3⟩, a4, a5⟩]
    · intro k _ hki
      refine if_neg fun hk => hki ?_
      have := (J.lab_spec r q k).2 ⟨hk.1.1, hk.1.2.1, hk.1.2.2, hk.2.1, hk.2.2⟩
      rw [hl] at this
      exact (Option.some_injective _ this).symm
    · intro hi
      exact absurd (Finset.mem_univ _) hi

lemma JointGrid.rowDone_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (t : ℕ) (r : Fin J.G.R) :
    J.π.rowDone t r = J.G.dx r * ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
      u k * J.rowFrac t k r := by
  unfold Processing.rowDone JointGrid.rowFrac
  have e1 : ∀ q : Fin J.G.C, (if J.π.rank (r, q) < t then J.G.a r q else 0) =
      ∑ k : Fin N, if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then
        (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then
          u k * v k / p k * J.G.dx r * J.G.dy q else 0) else 0 := by
    intro q
    rw [J.mass_eq_sum]
    by_cases h3 : J.π.rank (r, q) < t
    · rw [if_pos h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k <;>
        by_cases h2 : J.colLo k ≤ q.val ∧ q.val < J.colHi k <;> simp [h1, h2, h3]
    · rw [if_neg h3]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k <;> simp [h1, h3]
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
  · simp only [if_pos hc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma JointGrid.colDone_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (t : ℕ) (q : Fin J.G.C) :
    J.π.colDone t q = J.G.dy q * ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k),
      v k * J.colFrac t k q := by
  unfold Processing.colDone JointGrid.colFrac
  have e1 : ∀ r : Fin J.G.R, (if J.π.rank (r, q) < t then J.G.a r q else 0) =
      ∑ k : Fin N, if (0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k) then
        (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then
          u k * v k / p k * J.G.dx r * J.G.dy q else 0) else 0 := by
    intro r
    rw [J.mass_eq_sum]
    by_cases h3 : J.π.rank (r, q) < t
    · rw [if_pos h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k <;>
        by_cases h2 : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
      · have c1 : (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k) := ⟨⟨h1.1, h2.1, h2.2⟩, h1.2.1, h1.2.2⟩
        have c2 : (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t := ⟨h2, h3⟩
        rw [if_pos c1, if_pos h1, if_pos c2]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h2 ⟨hh.1.2.1, hh.1.2.2⟩
        have c2 : ¬ ((J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t) := fun hh => h2 hh.1
        rw [if_neg c1, if_pos h1, if_neg c2]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h1 ⟨hh.1.1, hh.2.1, hh.2.2⟩
        rw [if_neg c1, if_neg h1]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h1 ⟨hh.1.1, hh.2.1, hh.2.2⟩
        rw [if_neg c1, if_neg h1]
    · rw [if_neg h3]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k <;> simp [h1, h3]
  rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k
  · simp only [if_pos hc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma JointGrid.rowFrac_bounds {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) {k : Fin N} (hk : 0 < p k) (r : Fin J.G.R) :
    0 ≤ J.rowFrac t k r ∧ J.rowFrac t k r ≤ 1 ∧
    ((∀ q : Fin J.G.C, J.colLo k ≤ q.val ∧ q.val < J.colHi k → J.π.rank (r, q) < t) → J.rowFrac t k r = 1) ∧
    ((∀ q : Fin J.G.C, J.colLo k ≤ q.val ∧ q.val < J.colHi k → ¬ J.π.rank (r, q) < t) →
      J.rowFrac t k r = 0) := by
  have hv := h.hv.1.2.1 k hk
  have hcp := J.col_pos h hk
  have hY := jg_Y_sub J.G hcp.1.le
  rw [J.col_len k hk] at hY
  have hcoef : 0 ≤ v k / p k := (div_pos hv hk).le
  have hsum_nn : 0 ≤ ∑ q : Fin J.G.C,
      (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0) :=
    Finset.sum_nonneg fun q _ => by split_ifs <;> first | exact (J.G.dy_pos q).le | exact le_refl 0
  have hsum_le : (∑ q : Fin J.G.C,
      (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0)) ≤ p k / v k := by
    rw [hY]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases h1 : (J.colLo k ≤ q.val ∧ q.val < J.colHi k)
    · rw [if_pos h1]
      by_cases h2 : J.π.rank (r, q) < t
      · rw [if_pos ⟨h1, h2⟩]
      · rw [if_neg (fun hh => h2 hh.2)]
        exact (J.G.dy_pos q).le
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  have hone : v k / p k * (p k / v k) = 1 := by
    rw [div_mul_div_comm, mul_comm (v k), div_self (mul_pos hk hv).ne']
  unfold JointGrid.rowFrac
  refine ⟨mul_nonneg hcoef hsum_nn, ?_, fun hall => ?_, fun hnone => ?_⟩
  · calc v k / p k * _ ≤ v k / p k * (p k / v k) := mul_le_mul_of_nonneg_left hsum_le hcoef
      _ = 1 := hone
  · rw [← hone, hY]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : J.colLo k ≤ q.val ∧ q.val < J.colHi k
    · rw [if_pos ⟨h1, hall q h1⟩, if_pos h1]
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  · rw [Finset.sum_eq_zero fun q _ => if_neg fun hh => hnone q hh.1 hh.2, mul_zero]

lemma JointGrid.colFrac_bounds {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) {k : Fin N} (hk : 0 < p k) (q : Fin J.G.C) :
    0 ≤ J.colFrac t k q ∧ J.colFrac t k q ≤ 1 ∧
    ((∀ r : Fin J.G.R, J.rowLo k ≤ r.val ∧ r.val < J.rowHi k → J.π.rank (r, q) < t) → J.colFrac t k q = 1) ∧
    ((∀ r : Fin J.G.R, J.rowLo k ≤ r.val ∧ r.val < J.rowHi k → ¬ J.π.rank (r, q) < t) →
      J.colFrac t k q = 0) := by
  have hu := h.hu.1.2.1 k hk
  have hrp := J.row_pos h hk
  have hX := jg_X_sub J.G hrp.1.le
  rw [J.row_len k hk] at hX
  have hcoef : 0 ≤ u k / p k := (div_pos hu hk).le
  have hsum_nn : 0 ≤ ∑ r : Fin J.G.R,
      (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0) :=
    Finset.sum_nonneg fun r _ => by split_ifs <;> first | exact (J.G.dx_pos r).le | exact le_refl 0
  have hsum_le : (∑ r : Fin J.G.R,
      (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0)) ≤ p k / u k := by
    rw [hX]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases h1 : (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
    · rw [if_pos h1]
      by_cases h2 : J.π.rank (r, q) < t
      · rw [if_pos ⟨h1, h2⟩]
      · rw [if_neg (fun hh => h2 hh.2)]
        exact (J.G.dx_pos r).le
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  have hone : u k / p k * (p k / u k) = 1 := by
    rw [div_mul_div_comm, mul_comm (u k), div_self (mul_pos hk hu).ne']
  unfold JointGrid.colFrac
  refine ⟨mul_nonneg hcoef hsum_nn, ?_, fun hall => ?_, fun hnone => ?_⟩
  · calc u k / p k * _ ≤ u k / p k * (p k / u k) := mul_le_mul_of_nonneg_left hsum_le hcoef
      _ = 1 := hone
  · rw [← hone, hX]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
    · rw [if_pos ⟨h1, hall r h1⟩, if_pos h1]
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  · rw [Finset.sum_eq_zero fun r _ => if_neg fun hh => hnone r hh.1 hh.2, mul_zero]

lemma JointGrid.preRow_as_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (m : ℕ) (r : Fin J.G.R) :
    J.preRow m r = ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
      (if k.val < m then u k else 0) := by
  unfold JointGrid.preRow
  rw [← Finset.sum_filter, Finset.filter_filter]

lemma JointGrid.preCol_as_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (m : ℕ) (c : Fin J.G.C) :
    J.preCol m c = ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
      (if k.val < m then v k else 0) := by
  unfold JointGrid.preCol
  rw [← Finset.sum_filter, Finset.filter_filter]

/-- Rows of the joint grid: monotone conditional progress. -/
lemma JointGrid.row_progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) (r r' : Fin J.G.R) (hrr : r ≤ r') :
    J.π.rowDone t r' / J.G.dx r' ≤ J.π.rowDone t r / J.G.dx r := by
  rw [J.rowDone_eq, J.rowDone_eq, mul_div_cancel_left₀ _ (J.G.dx_pos r').ne',
    mul_div_cancel_left₀ _ (J.G.dx_pos r).ne']
  by_cases hND : (univ.filter (fun k => 0 < p k ∧
      ∃ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k ∧ t ≤ J.π.rank c)).Nonempty
  · obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ id hND
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0
    obtain ⟨hk0p, c0, hc0, hc0t⟩ := hk0
    have hdone : ∀ k, 0 < p k → k < k0 → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k →
        J.π.rank c < t := by
      intro k hk hlt c hc
      by_contra hcon
      push Not at hcon
      have := hmin k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, c, hc, hcon⟩)
      exact absurd hlt (not_lt.mpr this)
    have hnone : ∀ k, k0 < k → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k → ¬ J.π.rank c < t := by
      intro k hlt c hc hct
      have := (J.rank_spec c0 c k0 k hc0 hc).2 (Or.inl hlt)
      omega
    have hb := fun r => J.rowFrac_bounds h t hk0p r
    have hu0 := h.hu.1.1 k0
    have hsplit : ∀ r : Fin J.G.R,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k * J.rowFrac t k r) =
        J.preRow k0.val r + (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
          then u k0 * J.rowFrac t k0 r else 0) := by
      intro r
      have hpt : ∀ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
          u k * J.rowFrac t k r =
          (if k.val < k0.val then u k else 0) + (if k = k0 then u k0 * J.rowFrac t k0 r else 0) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have h1 := (J.rowFrac_bounds h t hk.1 r).2.2.1 (fun q hq => hdone k hk.1 hlt (r, q)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩))
          rw [h1, if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
          ring
        · rw [heq, if_neg (lt_irrefl _), if_pos rfl]
          ring
        · have h0 := (J.rowFrac_bounds h t hk.1 r).2.2.2 (fun q hq => hnone k hgt (r, q)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩))
          rw [h0, if_neg (show ¬ k.val < k0.val from fun hh => lt_asymm hgt hh), if_neg (ne_of_gt hgt)]
          ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', J.preRow_as_sum]
    have hpost : ∀ r : Fin J.G.R, J.preRow (k0.val + 1) r = J.preRow k0.val r +
        (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then u k0 else 0) := by
      intro r
      rw [J.preRow_as_sum, J.preRow_as_sum, ← Finset.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy k k0 with hlt | heq | hgt
      · rw [if_pos (show k.val < k0.val + 1 by have : k.val < k0.val := hlt; omega),
          if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
        ring
      · rw [heq, if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl]
        ring
      · have : k0.val < k.val := hgt
        rw [if_neg (show ¬ k.val < k0.val + 1 by omega), if_neg (show ¬ k.val < k0.val by omega),
          if_neg (ne_of_gt hgt)]
        ring
    rw [hsplit r, hsplit r']
    have hpre := J.preRow_anti h k0.val r r' hrr
    have hpost' := J.preRow_anti h (k0.val + 1) r r' hrr
    rw [hpost r, hpost r'] at hpost'
    by_cases h1 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r'.val ∧ r'.val < J.rowHi k)
    · by_cases h0 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
      · rw [if_pos h1, if_pos h0]
        have h1' := h1
        have h0' := h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h0'
        have e0 := J.preRow_eq_start h r h0'
        have e1 := J.preRow_eq_start h r' h1'
        have hφ : J.rowFrac t k0 r' ≤ J.rowFrac t k0 r := by
          by_cases hex : ∃ q : Fin J.G.C, (J.colLo k0 ≤ q.val ∧ q.val < J.colHi k0) ∧ J.π.rank (r', q) < t
          · rcases eq_or_lt_of_le hrr with heq | hlt
            · rw [heq]
            · obtain ⟨q, hq, hqt⟩ := hex
              have hlq : J.lab r' q = some k0 :=
                (J.lab_spec _ _ _).2 ⟨hk0p, h1'.2.1, h1'.2.2, hq.1, hq.2⟩
              have hall : ∀ q'' : Fin J.G.C, J.colLo k0 ≤ q''.val ∧ q''.val < J.colHi k0 →
                  J.π.rank (r, q'') < t := by
                intro q'' hq''
                have hl'' : J.lab r q'' = some k0 :=
                  (J.lab_spec _ _ _).2 ⟨hk0p, h0'.2.1, h0'.2.2, hq''.1, hq''.2⟩
                have := (J.rank_spec (r, q'') (r', q) k0 k0 hl'' hlq).2 (Or.inr ⟨rfl, Or.inl hlt⟩)
                omega
              rw [(hb r).2.2.1 hall]
              exact (hb r').2.1
          · have hn : ∀ q : Fin J.G.C, J.colLo k0 ≤ q.val ∧ q.val < J.colHi k0 → ¬ J.π.rank (r', q) < t :=
              fun q hq hqt => hex ⟨q, hq, hqt⟩
            rw [(hb r').2.2.2 hn]
            exact (hb r).1
        have := mul_le_mul_of_nonneg_left hφ hu0
        linarith
      · rw [if_pos h1, if_neg h0]
        rw [if_pos h1, if_neg h0] at hpost'
        have := mul_le_mul_of_nonneg_left (hb r').2.1 hu0
        linarith
    · rw [if_neg h1]
      have : 0 ≤ (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
          then u k0 * J.rowFrac t k0 r else 0) := by
        split_ifs
        · exact mul_nonneg hu0 (hb r).1
        · exact le_refl 0
      linarith
  · have hall : ∀ k, 0 < p k → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k → J.π.rank c < t := by
      intro k hk c hc
      by_contra hcon
      push Not at hcon
      exact hND ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, c, hc, hcon⟩⟩
    have hone : ∀ r : Fin J.G.R,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k * J.rowFrac t k r) = 1 := by
      intro r
      rw [← J.rowSum_eq_one h r]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.rowFrac_bounds h t hk.1 r).2.2.1 (fun q hq => hall k hk.1 (r, q)
        ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩)), mul_one]
    rw [hone r, hone r']

/-- Columns of the joint grid: monotone conditional progress. -/
lemma JointGrid.col_progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) (c c' : Fin J.G.C) (hcc : c ≤ c') :
    J.π.colDone t c' / J.G.dy c' ≤ J.π.colDone t c / J.G.dy c := by
  rw [J.colDone_eq, J.colDone_eq, mul_div_cancel_left₀ _ (J.G.dy_pos c').ne',
    mul_div_cancel_left₀ _ (J.G.dy_pos c).ne']
  by_cases hND : (univ.filter (fun k => 0 < p k ∧
      ∃ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k ∧ t ≤ J.π.rank x)).Nonempty
  · obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ id hND
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0
    obtain ⟨hk0p, c0, hc0, hc0t⟩ := hk0
    have hdone : ∀ k, 0 < p k → k < k0 → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k →
        J.π.rank x < t := by
      intro k hk hlt x hx
      by_contra hcon
      push Not at hcon
      have := hmin k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, x, hx, hcon⟩)
      exact absurd hlt (not_lt.mpr this)
    have hnone : ∀ k, k0 < k → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k → ¬ J.π.rank x < t := by
      intro k hlt x hx hxt
      have := (J.rank_spec c0 x k0 k hc0 hx).2 (Or.inl hlt)
      omega
    have hb := fun c => J.colFrac_bounds h t hk0p c
    have hv0 := h.hv.1.1 k0
    have hsplit : ∀ c : Fin J.G.C,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k * J.colFrac t k c) =
        J.preCol k0.val c + (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
          then v k0 * J.colFrac t k0 c else 0) := by
      intro c
      have hpt : ∀ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
          v k * J.colFrac t k c =
          (if k.val < k0.val then v k else 0) + (if k = k0 then v k0 * J.colFrac t k0 c else 0) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have h1 := (J.colFrac_bounds h t hk.1 c).2.2.1 (fun r hr => hdone k hk.1 hlt (r, c)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩))
          rw [h1, if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
          ring
        · rw [heq, if_neg (lt_irrefl _), if_pos rfl]
          ring
        · have h0 := (J.colFrac_bounds h t hk.1 c).2.2.2 (fun r hr => hnone k hgt (r, c)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩))
          rw [h0, if_neg (show ¬ k.val < k0.val from fun hh => lt_asymm hgt hh), if_neg (ne_of_gt hgt)]
          ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', J.preCol_as_sum]
    have hpost : ∀ c : Fin J.G.C, J.preCol (k0.val + 1) c = J.preCol k0.val c +
        (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then v k0 else 0) := by
      intro c
      rw [J.preCol_as_sum, J.preCol_as_sum, ← Finset.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy k k0 with hlt | heq | hgt
      · rw [if_pos (show k.val < k0.val + 1 by have : k.val < k0.val := hlt; omega),
          if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
        ring
      · rw [heq, if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl]
        ring
      · have : k0.val < k.val := hgt
        rw [if_neg (show ¬ k.val < k0.val + 1 by omega), if_neg (show ¬ k.val < k0.val by omega),
          if_neg (ne_of_gt hgt)]
        ring
    rw [hsplit c, hsplit c']
    have hpre := J.preCol_anti h k0.val c c' hcc
    have hpost' := J.preCol_anti h (k0.val + 1) c c' hcc
    rw [hpost c, hpost c'] at hpost'
    by_cases h1 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c'.val ∧ c'.val < J.colHi k)
    · by_cases h0 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
      · rw [if_pos h1, if_pos h0]
        have h1' := h1
        have h0' := h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h0'
        have e0 := J.preCol_eq_start h c h0'
        have e1 := J.preCol_eq_start h c' h1'
        have hφ : J.colFrac t k0 c' ≤ J.colFrac t k0 c := by
          unfold JointGrid.colFrac
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
            (div_pos (h.hu.1.2.1 k0 hk0p) hk0p).le
          by_cases hr : J.rowLo k0 ≤ r.val ∧ r.val < J.rowHi k0
          · by_cases h2 : J.π.rank (r, c') < t
            · have h3 : J.π.rank (r, c) < t := by
                rcases eq_or_lt_of_le hcc with heq | hlt
                · rw [heq]
                  exact h2
                · have hl : J.lab r c = some k0 := (J.lab_spec _ _ _).2 ⟨hk0p, hr.1, hr.2, h0'.2.1, h0'.2.2⟩
                  have hl' : J.lab r c' = some k0 :=
                    (J.lab_spec _ _ _).2 ⟨hk0p, hr.1, hr.2, h1'.2.1, h1'.2.2⟩
                  have := (J.rank_spec (r, c) (r, c') k0 k0 hl hl').2 (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
                  omega
              rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h3⟩]
            · rw [if_neg (fun hh => h2 hh.2)]
              split_ifs
              · exact (J.G.dx_pos r).le
              · exact le_refl 0
          · rw [if_neg (fun hh => hr hh.1), if_neg (fun hh => hr hh.1)]
        have := mul_le_mul_of_nonneg_left hφ hv0
        linarith
      · rw [if_pos h1, if_neg h0]
        rw [if_pos h1, if_neg h0] at hpost'
        have := mul_le_mul_of_nonneg_left (hb c').2.1 hv0
        linarith
    · rw [if_neg h1]
      have : 0 ≤ (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
          then v k0 * J.colFrac t k0 c else 0) := by
        split_ifs
        · exact mul_nonneg hv0 (hb c).1
        · exact le_refl 0
      linarith
  · have hall : ∀ k, 0 < p k → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k → J.π.rank x < t := by
      intro k hk x hx
      by_contra hcon
      push Not at hcon
      exact hND ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, x, hx, hcon⟩⟩
    have hone : ∀ c : Fin J.G.C,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k * J.colFrac t k c) = 1 := by
      intro c
      rw [← J.colSum_eq_one h c]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.colFrac_bounds h t hk.1 c).2.2.1 (fun r hr => hall k hk.1 (r, c)
        ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩)), mul_one]
    rw [hone c, hone c']

/-- Cutting `[0,1]` at a finite set of points: positive widths summing to one, every point a vertex. -/
lemma subdivision (E : Finset ℝ) (h0 : (0 : ℝ) ∈ E) (h1 : (1 : ℝ) ∈ E) (hE : ∀ z ∈ E, 0 ≤ z ∧ z ≤ 1) :
    ∃ (n : ℕ) (d : Fin n → ℝ) (idx : ℝ → ℕ), (∀ r, 0 < d r) ∧ (∑ r, d r = 1) ∧
      ∀ z ∈ E, idx z ≤ n ∧ (∑ r : Fin n, if r.val < idx z then d r else 0) = z := by
  obtain ⟨K, hK⟩ : ∃ K, E.card = K := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ E := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact h0
      · rw [hz]; exact h1
    have h2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    have := Finset.card_le_card hsub
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin K ↪o ℝ, e = E.orderEmbOfFin hK := ⟨_, rfl⟩
  have e0 : e ⟨0, by omega⟩ = 0 := by
    rw [he, Finset.orderEmbOfFin_zero hK (by omega)]
    exact le_antisymm (Finset.min'_le E 0 h0) (Finset.le_min' E _ 0 fun z hz => (hE z hz).1)
  have elast : e ⟨K - 1, by omega⟩ = 1 := by
    rw [he, Finset.orderEmbOfFin_last hK (by omega)]
    exact le_antisymm (Finset.max'_le E _ 1 fun z hz => (hE z hz).2) (Finset.le_max' E 1 h1)
  obtain ⟨d, hd⟩ : ∃ d : Fin (K - 1) → ℝ, ∀ r : Fin (K - 1),
      d r = e ⟨r.val + 1, by have := r.isLt; omega⟩ - e ⟨r.val, by have := r.isLt; omega⟩ :=
    ⟨_, fun _ => rfl⟩
  have hdpos : ∀ r, 0 < d r := fun r => by
    rw [hd]
    exact sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  have tele : ∀ k, (hk : k ≤ K - 1) →
      (∑ r : Fin (K - 1), if r.val < k then d r else 0) = e ⟨k, by omega⟩ - e ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hsplit : ∀ r : Fin (K - 1), (if r.val < k + 1 then d r else 0) =
          (if r.val < k then d r else 0) + (if r = ⟨k, by omega⟩ then d r else 0) := by
        intro r
        by_cases h1 : r.val < k
        · have : r ≠ ⟨k, by omega⟩ := fun hh => by rw [hh] at h1; exact lt_irrefl _ h1
          rw [if_pos (show r.val < k + 1 by omega), if_pos h1, if_neg this, add_zero]
        · by_cases h2 : r.val = k
          · have : r = ⟨k, by omega⟩ := Fin.ext h2
            rw [if_pos (show r.val < k + 1 by omega), if_neg h1, if_pos this, zero_add]
          · have : r ≠ ⟨k, by omega⟩ := fun hh => h2 (by rw [hh])
            rw [if_neg (show ¬ r.val < k + 1 by omega), if_neg h1, if_neg this, add_zero]
      rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib, ih (by omega),
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [hd]
      ring
  refine ⟨K - 1, d, fun z => if hz : z ∈ E then ((E.orderIsoOfFin hK).symm ⟨z, hz⟩).val else 0,
    hdpos, ?_, ?_⟩
  · have h := tele (K - 1) le_rfl
    rw [elast, e0, sub_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => (if_pos r.isLt).symm
  · intro z hz
    have hk := ((E.orderIsoOfFin hK).symm ⟨z, hz⟩).isLt
    have hez : e ((E.orderIsoOfFin hK).symm ⟨z, hz⟩) = z := by
      rw [he, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    simp only [dif_pos hz]
    refine ⟨by omega, ?_⟩
    rw [tele _ (by omega), e0, sub_zero]
    exact hez

lemma sum_gap {n : ℕ} (d : Fin n → ℝ) (hd : ∀ r, 0 < d r) {b a : ℕ} (hba : b < a) (hb : b < n) :
    d ⟨b, hb⟩ ≤ (∑ r : Fin n, if r.val < a then d r else 0) - ∑ r : Fin n, if r.val < b then d r else 0 := by
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun r : Fin n => (if r.val < a then d r else 0) - (if r.val < b then d r else 0))
    (fun r _ => by
      have := hd r
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ ⟨b, hb⟩)
  simp only [if_pos hba, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

lemma mix_lt {M a b a' b' : ℕ} (hb : b < M) (hb' : b' < M) :
    a * M + b < a' * M + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  have key : ∀ x y, x < y → ∀ c c', c < M → x * M + c < y * M + c' := by
    intro x y hxy c c' hc
    calc x * M + c < x * M + M := by omega
      _ = (x + 1) * M := by ring
      _ ≤ y * M := Nat.mul_le_mul_right M hxy
      _ ≤ y * M + c' := Nat.le_add_right _ _
  constructor
  · intro hlt
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      exact Or.inr ⟨rfl, by omega⟩
    · have := key a' a h1 b' b hb'
      omega
  · rintro (h1 | ⟨h1, h2⟩)
    · exact key a a' h1 b b' hb
    · subst h1
      omega

lemma mix_eq {M a b a' b' : ℕ} (hb : b < M) (hb' : b' < M) :
    a * M + b = a' * M + b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro he
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · have := (mix_lt hb hb').2 (Or.inl h1)
      omega
    · subst h1
      exact ⟨rfl, by omega⟩
    · have := (mix_lt hb' hb).2 (Or.inl h1)
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

lemma chainStart_add_le (R : FwdOrder N) (w : Fin N → ℝ) (hw : ∀ s, IsQChain R.rel s → ∑ j ∈ s, w j ≤ 1)
    (i : Fin N) : chainStart R.rel w i + w i ≤ 1 := by
  obtain ⟨C, hC, hCi, hCs⟩ := chainStart_attained R.rel w i
  have hiC : i ∉ C := fun hi => lt_irrefl _ (R.fwd _ _ (hCi i hi))
  have hch : IsQChain R.rel (insert i C) := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · subst ha hb
      exact absurd hab (lt_irrefl _)
    · subst ha
      exact absurd (R.fwd _ _ (hCi b hb)) (not_lt.mpr hab.le)
    · subst hb
      exact hCi a ha
    · exact hC a ha b hb hab
  have := hw _ hch
  rw [Finset.sum_insert hiC, hCs] at this
  linarith

/-- **Both conditional margins are one** for every joint grid (filling). -/
lemma JointGrid.margins {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.G.Margins1 := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ x : Fin J.G.R × Fin J.G.C, J.π.rank x < T :=
    ⟨Finset.univ.sup J.π.rank + 1, fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))⟩
  constructor
  · intro r
    have e1 := J.rowDone_eq T r
    have e2 : J.π.rowDone T r = ∑ j, J.G.a r j := by
      unfold Processing.rowDone
      exact Finset.sum_congr rfl fun j _ => if_pos (hT (r, j))
    have e3 : (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
        u k * J.rowFrac T k r) = 1 := by
      rw [← J.rowSum_eq_one h r]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.rowFrac_bounds h T hk.1 r).2.2.1 (fun q _ => hT (r, q)), mul_one]
    rw [← e2, e1, e3, mul_one]
  · intro c
    have e1 := J.colDone_eq T c
    have e2 : J.π.colDone T c = ∑ i, J.G.a i c := by
      unfold Processing.colDone
      exact Finset.sum_congr rfl fun i _ => if_pos (hT (i, c))
    have e3 : (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
        v k * J.colFrac T k c) = 1 := by
      rw [← J.colSum_eq_one h c]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.colFrac_bounds h T hk.1 c).2.2.1 (fun r _ => hT (r, c)), mul_one]
    rw [← e2, e1, e3, mul_one]

/-- **M2-construct.** The joint grid exists.
Informal (§3 'Tilings', 'The joint grid'):
* by `optimizer_compl`, `p/u` is optimal for `Ā` and `p/v` for `B̄`;
* tile `i` of the `A`-tiling is `[chainStart A u i, +u_i) × [chainStart Ā (p/u) i, +p_i/u_i)`;
* chronological pairs are separated in one axis (they lie in `A` or `Ā`), and the areas sum to one, so the
  tiles fill the unit square;
* the joint rectangles are disjoint because every chronological pair lies in `Ā` or `B̄` (`A ∩ B = ∅`);
* row margin: the rectangles over a point `x` contribute `u_i` each, summing to the height of the
  `A`-tiling fibre over `x`, which is 1.
Subdivide at all endpoints. -/
theorem jointGrid_exists (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ)
    (h : Setting A B p u v) : ∃ J : JointGrid A B p u v, J.G.Margins1 := by
  have htot : 0 < total p := by rw [h.htot]; exact one_pos
  have hfA : ∀ s, IsQChain (compl A.rel) s → ∑ j ∈ s, p j / u j ≤ 1 := by
    intro s hs
    have h2 : ∑ j ∈ s, (if 0 < p j then p j / (total p * u j) else 0) ≤ 1 :=
      (optimizer_compl A h.hA p h.hp htot u h.hu).1.2.2 s hs
    calc ∑ j ∈ s, p j / u j = ∑ j ∈ s, (if 0 < p j then p j / (total p * u j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hp
          · rw [h.htot, one_mul]
          · rw [le_antisymm (not_lt.mp hp) (h.hp j), zero_div]
      _ ≤ 1 := h2
  have hfB : ∀ s, IsQChain (compl B.rel) s → ∑ j ∈ s, p j / v j ≤ 1 := by
    intro s hs
    have h2 : ∑ j ∈ s, (if 0 < p j then p j / (total p * v j) else 0) ≤ 1 :=
      (optimizer_compl B h.hB p h.hp htot v h.hv).1.2.2 s hs
    calc ∑ j ∈ s, p j / v j = ∑ j ∈ s, (if 0 < p j then p j / (total p * v j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hp
          · rw [h.htot, one_mul]
          · rw [le_antisymm (not_lt.mp hp) (h.hp j), zero_div]
      _ ≤ 1 := h2
  obtain ⟨x0, hx0⟩ : ∃ f : Fin N → ℝ, ∀ i, f i = chainStart (compl A.rel) (fun j => p j / u j) i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ f : Fin N → ℝ, ∀ i, f i = chainStart (compl B.rel) (fun j => p j / v j) i :=
    ⟨_, fun _ => rfl⟩
  have hx0nn : ∀ i, 0 ≤ x0 i := fun i => by rw [hx0]; exact chainStart_nonneg _ _ i
  have hy0nn : ∀ i, 0 ≤ y0 i := fun i => by rw [hy0]; exact chainStart_nonneg _ _ i
  have hx1le : ∀ i, x0 i + p i / u i ≤ 1 := fun i => by
    rw [hx0]; exact chainStart_add_le (complOrder A h.hA) (fun j => p j / u j) hfA i
  have hy1le : ∀ i, y0 i + p i / v i ≤ 1 := fun i => by
    rw [hy0]; exact chainStart_add_le (complOrder B h.hB) (fun j => p j / v j) hfB i
  have hwA : ∀ i, 0 ≤ p i / u i := fun i => div_nonneg (h.hp i) (h.hu.1.1 i)
  have hwB : ∀ i, 0 ≤ p i / v i := fun i => div_nonneg (h.hp i) (h.hv.1.1 i)
  obtain ⟨EX, hEXd⟩ : ∃ E : Finset ℝ, E = insert 0 (insert 1
      ((univ.filter (fun i => 0 < p i)).image x0 ∪
       (univ.filter (fun i => 0 < p i)).image (fun i => x0 i + p i / u i))) := ⟨_, rfl⟩
  obtain ⟨EY, hEYd⟩ : ∃ E : Finset ℝ, E = insert 0 (insert 1
      ((univ.filter (fun i => 0 < p i)).image y0 ∪
       (univ.filter (fun i => 0 < p i)).image (fun i => y0 i + p i / v i))) := ⟨_, rfl⟩
  have hEX : ∀ z ∈ EX, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rw [hEXd] at hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz
    rcases hz with hz | hz | ⟨i, -, hz⟩ | ⟨i, -, hz⟩ <;> subst hz
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩
    · exact ⟨hx0nn i, by linarith [hx1le i, hwA i]⟩
    · exact ⟨by linarith [hx0nn i, hwA i], hx1le i⟩
  have hEY : ∀ z ∈ EY, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rw [hEYd] at hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz
    rcases hz with hz | hz | ⟨i, -, hz⟩ | ⟨i, -, hz⟩ <;> subst hz
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩
    · exact ⟨hy0nn i, by linarith [hy1le i, hwB i]⟩
    · exact ⟨by linarith [hy0nn i, hwB i], hy1le i⟩
  have hmx0 : ∀ i, 0 < p i → x0 i ∈ EX := fun i hi => by
    rw [hEXd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hmx1 : ∀ i, 0 < p i → x0 i + p i / u i ∈ EX := fun i hi => by
    rw [hEXd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hmy0 : ∀ i, 0 < p i → y0 i ∈ EY := fun i hi => by
    rw [hEYd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hmy1 : ∀ i, 0 < p i → y0 i + p i / v i ∈ EY := fun i hi => by
    rw [hEYd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have h0X : (0 : ℝ) ∈ EX := by rw [hEXd]; exact Finset.mem_insert_self _ _
  have h1X : (1 : ℝ) ∈ EX := by rw [hEXd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0Y : (0 : ℝ) ∈ EY := by rw [hEYd]; exact Finset.mem_insert_self _ _
  have h1Y : (1 : ℝ) ∈ EY := by rw [hEYd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨nX, dX, idxX, hdX, hsX, hidxX⟩ := subdivision EX h0X h1X hEX
  obtain ⟨nY, dY, idxY, hdY, hsY, hidxY⟩ := subdivision EY h0Y h1Y hEY
  have monoX : ∀ z ∈ EX, ∀ z' ∈ EX, z ≤ z' → idxX z ≤ idxX z' := by
    intro z hz z' hz' hzz
    by_contra hc
    push Not at hc
    have hlt : idxX z' < nX := lt_of_lt_of_le hc (hidxX z hz).1
    have g := sum_gap dX hdX hc hlt
    rw [(hidxX z hz).2, (hidxX z' hz').2] at g
    linarith [hdX ⟨idxX z', hlt⟩]
  have monoY : ∀ z ∈ EY, ∀ z' ∈ EY, z ≤ z' → idxY z ≤ idxY z' := by
    intro z hz z' hz' hzz
    by_contra hc
    push Not at hc
    have hlt : idxY z' < nY := lt_of_lt_of_le hc (hidxY z hz).1
    have g := sum_gap dY hdY hc hlt
    rw [(hidxY z hz).2, (hidxY z' hz').2] at g
    linarith [hdY ⟨idxY z', hlt⟩]
  obtain ⟨P, hP⟩ : ∃ P : Fin N → ℕ → ℕ → Prop, ∀ i r c, P i r c ↔
      (0 < p i ∧ idxX (x0 i) ≤ r ∧ r < idxX (x0 i + p i / u i) ∧
        idxY (y0 i) ≤ c ∧ c < idxY (y0 i + p i / v i)) := ⟨_, fun _ _ _ => Iff.rfl⟩
  have no2 : ∀ i j r c, P i r c → P j r c → i < j → False := by
    intro i j r c hi hj hlt
    rw [hP] at hi hj
    by_cases hA : A.rel i j
    · have hB : ¬ B.rel i j := fun hB => h.disj i j ⟨hA, hB⟩
      have hs : chainStart (compl B.rel) (fun l => p l / v l) i + p i / v i ≤
          chainStart (compl B.rel) (fun l => p l / v l) j := chainStart_step (complOrder B h.hB) _ ⟨hlt, hB⟩
      rw [← hy0, ← hy0] at hs
      have := monoY _ (hmy1 i hi.1) _ (hmy0 j hj.1) hs
      omega
    · have hs : chainStart (compl A.rel) (fun l => p l / u l) i + p i / u i ≤
          chainStart (compl A.rel) (fun l => p l / u l) j := chainStart_step (complOrder A h.hA) _ ⟨hlt, hA⟩
      rw [← hx0, ← hx0] at hs
      have := monoX _ (hmx1 i hi.1) _ (hmx0 j hj.1) hs
      omega
  have uniq : ∀ i j r c, P i r c → P j r c → i = j := by
    intro i j r c hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact no2 i j r c hi hj hlt
    · exact no2 j i r c hj hi hlt
  obtain ⟨lab0, hlab0⟩ : ∃ lab0 : Fin nX → Fin nY → Option (Fin N),
      ∀ r c i, lab0 r c = some i ↔ P i r.val c.val := by
    refine ⟨fun r c => if hex : ∃ i, P i r.val c.val then some hex.choose else none, fun r c i => ?_⟩
    constructor
    · intro hl
      dsimp only at hl
      split_ifs at hl with hex
      have := Option.some_injective _ hl
      rw [← this]
      exact hex.choose_spec
    · intro hi
      dsimp only
      rw [dif_pos ⟨i, hi⟩]
      exact congrArg some (uniq _ _ _ _ (Exists.choose_spec (⟨i, hi⟩ : ∃ i, P i r.val c.val)) hi)
  obtain ⟨lev, hlev⟩ : ∃ lev : Fin nX × Fin nY → ℕ, ∀ x i, lab0 x.1 x.2 = some i → lev x = i.val :=
    ⟨fun x => match lab0 x.1 x.2 with
      | some i => i.val
      | none => N, fun x i hx => by simp only [hx]⟩
  have hinj : Function.Injective (fun x : Fin nX × Fin nY => (lev x * nX + x.1.val) * nY + x.2.val) := by
    intro x y hxy
    have h1 := (mix_eq x.2.isLt y.2.isLt).1 hxy
    have h2 := (mix_eq x.1.isLt y.1.isLt).1 h1.1
    exact Prod.ext (Fin.ext h2.2) (Fin.ext h1.2)
  let G : Grid :=
    { R := nX, C := nY, dx := dX, dy := dY,
      a := fun r c => match lab0 r c with
        | some i => u i * v i / p i * dX r * dY c
        | none => 0,
      dx_pos := hdX, dy_pos := hdY,
      a_nonneg := fun r c => by
        rcases lab0 r c with _ | i
        · exact le_refl 0
        · exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (h.hu.1.1 i) (h.hv.1.1 i)) (h.hp i))
            (hdX r).le) (hdY c).le }
  let J : JointGrid A B p u v :=
    { G := G, lab := lab0,
      rowLo := fun i => idxX (x0 i), rowHi := fun i => idxX (x0 i + p i / u i),
      colLo := fun i => idxY (y0 i), colHi := fun i => idxY (y0 i + p i / v i),
      lab_spec := fun r c i => (hlab0 r c i).trans (hP i r.val c.val),
      mass_spec := fun r c => rfl,
      row_start := fun i hi => by
        rw [← hx0]
        exact (hidxX (x0 i) (hmx0 i hi)).2,
      row_len := fun i hi => by
        change (∑ r : Fin nX, if r.val < idxX (x0 i + p i / u i) then dX r else 0) -
          (∑ r : Fin nX, if r.val < idxX (x0 i) then dX r else 0) = p i / u i
        rw [(hidxX _ (hmx1 i hi)).2, (hidxX _ (hmx0 i hi)).2]
        ring,
      col_start := fun i hi => by
        rw [← hy0]
        exact (hidxY (y0 i) (hmy0 i hi)).2,
      col_len := fun i hi => by
        change (∑ c : Fin nY, if c.val < idxY (y0 i + p i / v i) then dY c else 0) -
          (∑ c : Fin nY, if c.val < idxY (y0 i) then dY c else 0) = p i / v i
        rw [(hidxY _ (hmy1 i hi)).2, (hidxY _ (hmy0 i hi)).2]
        ring,
      side_one := hsX,
      side_one' := hsY,
      π := ⟨fun x => (lev x * nX + x.1.val) * nY + x.2.val, hinj⟩,
      rank_spec := fun c c' i i' hc hc' => by
        change (lev c * nX + c.1.val) * nY + c.2.val < (lev c' * nX + c'.1.val) * nY + c'.2.val ↔ _
        rw [hlev c i hc, hlev c' i' hc', mix_lt (show c.2.val < nY from c.2.isLt)
          (show c'.2.val < nY from c'.2.isLt), mix_lt (show c.1.val < nX from c.1.isLt)
          (show c'.1.val < nX from c'.1.isLt), mix_eq (show c.1.val < nX from c.1.isLt)
          (show c'.1.val < nX from c'.1.isLt)]
        simp only [Fin.lt_def, Fin.ext_iff]
        tauto }
  exact ⟨J, JointGrid.margins h J⟩

/-- **M2a. Coordinatewise precedence.**
Informal: if a cell of label `i` is weakly before a cell of a different label `i' < i` in both indices,
then neither `Ā` nor `B̄` can order `i' , i` (a complement comparison puts the whole earlier interval
strictly before the later one in that axis), so `i' < i` is in both `A` and `B`, contradicting
disjointness. Inside one rectangle it holds by the row-then-column order. -/
theorem JointGrid.precedence {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.π.Precedence := by
  intro c c' hc hc' hne h1 h2
  obtain ⟨i, hi⟩ := J.lab_of_occ c hc
  obtain ⟨i', hi'⟩ := J.lab_of_occ c' hc'
  rw [J.rank_spec c c' i i' hi hi']
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    refine Or.inr ⟨rfl, ?_⟩
    rcases h1.lt_or_eq with h1' | h1'
    · exact Or.inl h1'
    · refine Or.inr ⟨h1', lt_of_le_of_ne h2 ?_⟩
      intro h2'
      exact hne (Prod.ext h1' h2')
  · exfalso
    obtain ⟨hpi, hlo, -, hclo, -⟩ := (J.lab_spec _ _ _).1 hi
    obtain ⟨hpi', -, hhi', -, hchi'⟩ := (J.lab_spec _ _ _).1 hi'
    have h1v : c.1.val ≤ c'.1.val := h1
    have h2v : c.2.val ≤ c'.2.val := h2
    by_cases hA : A.rel i' i
    · have hB : ¬ B.rel i' i := fun hB => h.disj i' i ⟨hA, hB⟩
      have hle := J.colHi_le_colLo h ⟨hgt, hB⟩ hpi' hpi (lt_of_le_of_lt hclo c.2.isLt)
      omega
    · have hle := J.rowHi_le_rowLo h ⟨hgt, hA⟩ hpi' hpi (lt_of_le_of_lt hlo c.1.isLt)
      omega

/-- **M2b. Monotone conditional progress.**
Informal: before and after each label the processed conditional masses equal the completed-height
profiles of the two tilings, which are nonincreasing (chronological prefixes are down-sets). Before a
label its active interval has constant height; inside the label, filled rows precede the coordinate row,
which adds mass to a initial segment of columns. At the exterior boundary the progress lies between the ordered
pre- and post-profiles. -/
theorem JointGrid.progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.π.Progress := by
  intro t
  exact ⟨fun r r' hrr => J.row_progress h t r r' hrr, fun c c' hcc => J.col_progress h t c c' hcc⟩

/-- **M2c. Births are exactly the first cells of common minima.** Consequently the birth sum is the left
side of (3).
Informal (Appendix A.4): a common minimum has vertical start 0 in both tilings, so its first cell is a
birth. The rectangle's other cells share a visited row or column. A label with a predecessor in `A` (or
`B`) has positive start in that tiling, so every active lane on that axis already has progress. -/
theorem JointGrid.birthSum_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) :
    J.π.birthSum = ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) := by
  unfold Processing.birthSum
  symm
  refine Finset.sum_bij (fun i hi => ((⟨J.rowLo i, (J.row_pos h (Finset.mem_filter.1 hi).2.1).2⟩ : Fin J.G.R),
      (⟨J.colLo i, (J.col_pos h (Finset.mem_filter.1 hi).2.1).2⟩ : Fin J.G.C))) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, J.first_is_birth h (Finset.mem_filter.1 hi).2 _ rfl rfl⟩
  · intro i₁ h₁ i₂ h₂ heq
    have hp1 := (Finset.mem_filter.1 h₁).2.1
    have hp2 := (Finset.mem_filter.1 h₂).2.1
    have e1 : J.lab ⟨J.rowLo i₁, (J.row_pos h hp1).2⟩ ⟨J.colLo i₁, (J.col_pos h hp1).2⟩ = some i₁ :=
      (J.lab_spec _ _ _).2 ⟨hp1, le_refl _, (J.row_pos h hp1).1, le_refl _, (J.col_pos h hp1).1⟩
    have e2 : J.lab ⟨J.rowLo i₂, (J.row_pos h hp2).2⟩ ⟨J.colLo i₂, (J.col_pos h hp2).2⟩ = some i₂ :=
      (J.lab_spec _ _ _).2 ⟨hp2, le_refl _, (J.row_pos h hp2).1, le_refl _, (J.col_pos h hp2).1⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj heq
    rw [ha, hb, e2] at e1
    exact (Option.some_injective _ e1).symm
  · intro c hc
    have hb := (Finset.mem_filter.1 hc).2
    obtain ⟨i, hi⟩ := J.lab_of_occ c hb.1
    obtain ⟨h1, h2⟩ := J.birth_is_first h hb hi
    have hpi := ((J.lab_spec _ _ _).1 hi).1
    have hcm : IsCommonMin A.rel B.rel p i :=
      ⟨hpi, fun j hpj => ⟨fun hA => J.no_birth_of_predA h hb hi hpj hA,
        fun hB => J.no_birth_of_predB h hb hi hpj hB⟩⟩
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcm⟩, ?_⟩
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · intro i hi
    have hpi := (Finset.mem_filter.1 hi).2.1
    have hl : J.lab ⟨J.rowLo i, (J.row_pos h hpi).2⟩ ⟨J.colLo i, (J.col_pos h hpi).2⟩ = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, le_refl _, (J.row_pos h hpi).1, le_refl _, (J.col_pos h hpi).1⟩
    have hu := (h.hu.1.2.1 i hpi).ne'
    have hv := (h.hv.1.2.1 i hpi).ne'
    have hp := hpi.ne'
    have hdx := (J.G.dx_pos ⟨J.rowLo i, (J.row_pos h hpi).2⟩).ne'
    have hdy := (J.G.dy_pos ⟨J.colLo i, (J.col_pos h hpi).2⟩).ne'
    unfold Grid.invDensity
    rw [J.mass_spec, hl]
    dsimp only
    field_simp

end LohBlueprint

-- ===== M3Comparison =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

namespace Grid
variable (G : Grid)

/-- Conditional initial segment mass of row `i` through column `j` (inclusive): `R_i(j)`. -/
def rowPrefix (i : Fin G.R) (j : ℕ) : ℝ := (∑ c : Fin G.C, if c.val ≤ j then G.a i c else 0) / G.dx i
/-- Conditional initial segment mass of column `j` through row `i` (inclusive): `S_j(i)`. -/
def colPrefix (j : Fin G.C) (i : ℕ) : ℝ := (∑ r : Fin G.R, if r.val ≤ i then G.a r j else 0) / G.dy j
end Grid

lemma rowPrefix_nonneg (G : Grid) (i : Fin G.R) (j : ℕ) : 0 ≤ G.rowPrefix i j :=
  div_nonneg (Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact G.a_nonneg i c
    · exact le_refl 0) (G.dx_pos i).le

lemma colPrefix_nonneg (G : Grid) (j : Fin G.C) (i : ℕ) : 0 ≤ G.colPrefix j i :=
  div_nonneg (Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact G.a_nonneg r j
    · exact le_refl 0) (G.dy_pos j).le

/-- Row half of the cut lemma: if `R_i(j) < R_{i'}(j)` with `i < i'`, the last processed occupied cell `e` of
row `i'` in columns `≤ j` comes after some occupied cell `e'` of row `i` in a column `> j`. -/
lemma row_step (G : Grid) (π : Processing G) (hM : π.Progress) (i i' : Fin G.R) (hii : i ≤ i')
    (hne : i ≠ i') (j : Fin G.C) (hlt : G.rowPrefix i j.val < G.rowPrefix i' j.val) :
    ∃ e e' : Fin G.R × Fin G.C, e.1 = i' ∧ e.2.val ≤ j.val ∧ G.Occ e ∧
      e'.1 = i ∧ j.val < e'.2.val ∧ G.Occ e' ∧ π.rank e' < π.rank e := by
  set Sx := univ.filter (fun c : Fin G.C => c.val ≤ j.val ∧ G.Occ (i', c)) with hSx
  have hSne : Sx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : G.rowPrefix i' j.val = 0 := by
      unfold Grid.rowPrefix
      rw [Finset.sum_eq_zero, zero_div]
      intro c _
      split_ifs with hc
      · have hnot : ¬ G.Occ (i', c) := fun hocc => by
          have hmem : c ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hocc⟩
          rw [hemp] at hmem
          simp at hmem
        exact le_antisymm (not_lt.mp hnot) (G.a_nonneg i' c)
      · rfl
    have := rowPrefix_nonneg G i j.val
    linarith
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image Sx (fun c => π.rank (i', c)) hSne
  have hc₀' := (Finset.mem_filter.mp hc₀).2
  set t := π.rank (i', c₀) + 1 with ht
  have hdone : ∑ c, (if c.val ≤ j.val then G.a i' c else 0) ≤ π.rowDone t i' := by
    unfold Processing.rowDone
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : c.val ≤ j.val
    · rw [if_pos hc]
      by_cases hocc : G.Occ (i', c)
      · have hr : π.rank (i', c) ≤ π.rank (i', c₀) :=
          hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hocc⟩)
        simp only [if_pos (show π.rank (i', c) < t by omega), le_refl]
      · have h0 : G.a i' c = 0 := le_antisymm (not_lt.mp hocc) (G.a_nonneg i' c)
        rw [h0]
        split_ifs <;> exact le_refl 0
    · rw [if_neg hc]
      split_ifs
      · exact G.a_nonneg i' c
      · exact le_refl 0
  have hprog := (hM t).1 i i' hii
  have h1 : G.rowPrefix i' j.val ≤ π.rowDone t i' / G.dx i' :=
    div_le_div_of_nonneg_right hdone (G.dx_pos i').le
  have hgt : (∑ c, (if c.val ≤ j.val then G.a i c else 0)) / G.dx i < π.rowDone t i / G.dx i := by
    show G.rowPrefix i j.val < π.rowDone t i / G.dx i
    linarith
  have hgt' := (div_lt_div_iff_of_pos_right (G.dx_pos i)).mp hgt
  have hex : ∃ c : Fin G.C, j.val < c.val ∧ π.rank (i, c) < t ∧ 0 < G.a i c := by
    by_contra hno
    push Not at hno
    have hle : π.rowDone t i ≤ ∑ c, (if c.val ≤ j.val then G.a i c else 0) := by
      unfold Processing.rowDone
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : c.val ≤ j.val
      · rw [if_pos hc]
        split_ifs
        · exact le_refl _
        · exact G.a_nonneg i c
      · rw [if_neg hc]
        split_ifs with hr
        · exact hno c (by omega) hr
        · exact le_refl 0
    linarith
  obtain ⟨c₁, hc₁j, hc₁t, hc₁a⟩ := hex
  refine ⟨(i', c₀), (i, c₁), rfl, hc₀'.1, hc₀'.2, rfl, hc₁j, hc₁a, ?_⟩
  have hle : π.rank (i, c₁) ≤ π.rank (i', c₀) := by omega
  have hneq : π.rank (i, c₁) ≠ π.rank (i', c₀) := fun h => hne (congrArg Prod.fst (π.inj h))
  omega

/-- Column half of the cut lemma (the row half with the axes exchanged). -/
lemma col_step (G : Grid) (π : Processing G) (hM : π.Progress) (j j' : Fin G.C) (hjj : j ≤ j')
    (hne : j ≠ j') (i : Fin G.R) (hlt : G.colPrefix j i.val < G.colPrefix j' i.val) :
    ∃ f f' : Fin G.R × Fin G.C, f.2 = j' ∧ f.1.val ≤ i.val ∧ G.Occ f ∧
      f'.2 = j ∧ i.val < f'.1.val ∧ G.Occ f' ∧ π.rank f' < π.rank f := by
  set Sy := univ.filter (fun r : Fin G.R => r.val ≤ i.val ∧ G.Occ (r, j')) with hSy
  have hSne : Sy.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : G.colPrefix j' i.val = 0 := by
      unfold Grid.colPrefix
      rw [Finset.sum_eq_zero, zero_div]
      intro r _
      split_ifs with hr
      · have hnot : ¬ G.Occ (r, j') := fun hocc => by
          have hmem : r ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hocc⟩
          rw [hemp] at hmem
          simp at hmem
        exact le_antisymm (not_lt.mp hnot) (G.a_nonneg r j')
      · rfl
    have := colPrefix_nonneg G j i.val
    linarith
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image Sy (fun r => π.rank (r, j')) hSne
  have hr₀' := (Finset.mem_filter.mp hr₀).2
  set t := π.rank (r₀, j') + 1 with ht
  have hdone : ∑ r, (if r.val ≤ i.val then G.a r j' else 0) ≤ π.colDone t j' := by
    unfold Processing.colDone
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : r.val ≤ i.val
    · rw [if_pos hr]
      by_cases hocc : G.Occ (r, j')
      · have hrk : π.rank (r, j') ≤ π.rank (r₀, j') :=
          hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hocc⟩)
        simp only [if_pos (show π.rank (r, j') < t by omega), le_refl]
      · have h0 : G.a r j' = 0 := le_antisymm (not_lt.mp hocc) (G.a_nonneg r j')
        rw [h0]
        split_ifs <;> exact le_refl 0
    · rw [if_neg hr]
      split_ifs
      · exact G.a_nonneg r j'
      · exact le_refl 0
  have hprog := (hM t).2 j j' hjj
  have h1 : G.colPrefix j' i.val ≤ π.colDone t j' / G.dy j' :=
    div_le_div_of_nonneg_right hdone (G.dy_pos j').le
  have hgt : (∑ r, (if r.val ≤ i.val then G.a r j else 0)) / G.dy j < π.colDone t j / G.dy j := by
    show G.colPrefix j i.val < π.colDone t j / G.dy j
    linarith
  have hgt' := (div_lt_div_iff_of_pos_right (G.dy_pos j)).mp hgt
  have hex : ∃ r : Fin G.R, i.val < r.val ∧ π.rank (r, j) < t ∧ 0 < G.a r j := by
    by_contra hno
    push Not at hno
    have hle : π.colDone t j ≤ ∑ r, (if r.val ≤ i.val then G.a r j else 0) := by
      unfold Processing.colDone
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r.val ≤ i.val
      · rw [if_pos hr]
        split_ifs
        · exact le_refl _
        · exact G.a_nonneg r j
      · rw [if_neg hr]
        split_ifs with hrk
        · exact hno r (by omega) hrk
        · exact le_refl 0
    linarith
  obtain ⟨r₁, hr₁i, hr₁t, hr₁a⟩ := hex
  refine ⟨(r₀, j'), (r₁, j), rfl, hr₀'.1, hr₀'.2, rfl, hr₁i, hr₁a, ?_⟩
  have hle : π.rank (r₁, j) ≤ π.rank (r₀, j') := by omega
  have hneq : π.rank (r₁, j) ≠ π.rank (r₀, j') := fun h => hne (congrArg Prod.snd (π.inj h))
  omega

/-- **Lemma 4 (cut lemma).** In a grid processed with precedence and monotone progress, at each adjacent
cut `(i, j)` one has `R_{i+1}(j) ≤ R_i(j)` or `S_{j+1}(i) ≤ S_j(i)`.
Informal (§4): otherwise let `e` be the last processed cell of row `i+1` in columns `≤ j`, and `f` the last
processed cell of column `j+1` in rows `≤ i`. Row monotonicity after `e` forces a processed `e'` in row
`i`, column `≥ j+1`; precedence gives `f ≤ e' < e`. Symmetrically `e ≤ f' < f`. Contradiction. -/
theorem cut_lemma (G : Grid) (π : Processing G) (_hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (i : Fin G.R) (i' : Fin G.R) (hi : i'.val = i.val + 1)
    (j : Fin G.C) (j' : Fin G.C) (hj : j'.val = j.val + 1) :
    G.rowPrefix i' j.val ≤ G.rowPrefix i j.val ∨ G.colPrefix j' i.val ≤ G.colPrefix j i.val := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hr, hc⟩ := hcon
  have hii : i ≤ i' := Fin.le_iff_val_le_val.mpr (by omega)
  have hne : i ≠ i' := fun h => by rw [h] at hi; omega
  have hjj : j ≤ j' := Fin.le_iff_val_le_val.mpr (by omega)
  have hjne : j ≠ j' := fun h => by rw [h] at hj; omega
  obtain ⟨e, e', he1, he2, heo, he'1, he'2, he'o, hee⟩ := row_step G π hM i i' hii hne j hr
  obtain ⟨f, f', hf2, hf1, hfo, hf'2, hf'1, hf'o, hff⟩ := col_step G π hM j j' hjj hjne i hc
  have h1 : π.rank f ≤ π.rank e' := by
    by_cases hfe : f = e'
    · subst hfe
      exact le_refl _
    · exact le_of_lt (hP f e' hfo he'o hfe (by rw [he'1]; exact Fin.le_iff_val_le_val.mpr hf1)
        (by rw [hf2]; exact Fin.le_iff_val_le_val.mpr (by omega)))
  have h2 : π.rank e ≤ π.rank f' := by
    by_cases hef : e = f'
    · subst hef
      exact le_refl _
    · exact le_of_lt (hP e f' heo hf'o hef (by rw [he1]; exact Fin.le_iff_val_le_val.mpr (by omega))
        (by rw [hf'2]; exact Fin.le_iff_val_le_val.mpr he2))
  omega

/-- Second divided difference of a vertex function along the first axis, spacings `h`. -/
def d2 (f : ℕ → ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ := (f (i + 1) - f i) / h i - (f i - f (i - 1)) / h (i - 1)

/-- Crossing row `i` adds that row's mass in the columns `< j`. -/
lemma cum_row_diff (G : Grid) (i : Fin G.R) (j : ℕ) :
    G.cum (i.val + 1) j - G.cum i.val j = ∑ c : Fin G.C, if c.val < j then G.a i c else 0 := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> first | (exfalso; omega) | ring
  · intro r _ hr
    have hr' : r.val ≠ i.val := fun h => hr (Fin.ext h)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Crossing column `j` adds that column's mass in the rows `< i`. -/
lemma cum_col_diff (G : Grid) (i : ℕ) (j : Fin G.C) :
    G.cum i (j.val + 1) - G.cum i j.val = ∑ r : Fin G.R, if r.val < i then G.a r j else 0 := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · split_ifs <;> first | (exfalso; omega) | ring
  · intro c _ hc
    have hc' : c.val ≠ j.val := fun h => hc (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **Second differences of the cumulative mass** (§4, paragraph after Lemma 4). At an interior vertex,
`d2` of `F` in `x` is `S_j(i)−S_j(i−1)` summed appropriately; in particular, under the cut lemma one of the
two second differences of `F` (or of any translate of `F` minus a constant) is ≤ 0.
Informal: `F` is bilinear on each cell; the slope across a vertex jumps by the conditional initial segment
difference. -/
theorem cum_second_diff_sign (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (i j : ℕ) (hi : 0 < i) (hi' : i < G.R) (hj : 0 < j) (hj' : j < G.C) :
    d2 (fun k => G.cum k j) (fun k => if h : k < G.R then G.dx ⟨k, h⟩ else 1) i ≤ 0 ∨
    d2 (fun k => G.cum i k) (fun k => if h : k < G.C then G.dy ⟨k, h⟩ else 1) j ≤ 0 := by
  have hi1 : i - 1 < G.R := by omega
  have hj1 : j - 1 < G.C := by omega
  have hrow : ∀ r : Fin G.R, (∑ c : Fin G.C, if c.val ≤ j - 1 then G.a r c else 0) =
      ∑ c : Fin G.C, if c.val < j then G.a r c else 0 := fun r =>
    Finset.sum_congr rfl fun c _ => by
      by_cases h : c.val < j
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  have hcol : ∀ c : Fin G.C, (∑ r : Fin G.R, if r.val ≤ i - 1 then G.a r c else 0) =
      ∑ r : Fin G.R, if r.val < i then G.a r c else 0 := fun c =>
    Finset.sum_congr rfl fun r _ => by
      by_cases h : r.val < i
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  rcases cut_lemma G π hm hP hM ⟨i - 1, hi1⟩ ⟨i, hi'⟩ (by show i = i - 1 + 1; omega)
      ⟨j - 1, hj1⟩ ⟨j, hj'⟩ (by show j = j - 1 + 1; omega) with h | h
  · left
    have e1 : G.cum (i + 1) j - G.cum i j = ∑ c : Fin G.C, if c.val < j then G.a ⟨i, hi'⟩ c else 0 :=
      cum_row_diff G ⟨i, hi'⟩ j
    have e0 : G.cum i j - G.cum (i - 1) j =
        ∑ c : Fin G.C, if c.val < j then G.a ⟨i - 1, hi1⟩ c else 0 := by
      have h5 := cum_row_diff G ⟨i - 1, hi1⟩ j
      rwa [show i - 1 + 1 = i by omega] at h5
    unfold d2
    simp only [dif_pos hi', dif_pos hi1]
    rw [e1, e0]
    unfold Grid.rowPrefix at h
    rw [hrow, hrow] at h
    linarith
  · right
    have e1 : G.cum i (j + 1) - G.cum i j = ∑ r : Fin G.R, if r.val < i then G.a r ⟨j, hj'⟩ else 0 :=
      cum_col_diff G i ⟨j, hj'⟩
    have e0 : G.cum i j - G.cum i (j - 1) =
        ∑ r : Fin G.R, if r.val < i then G.a r ⟨j - 1, hj1⟩ else 0 := by
      have h5 := cum_col_diff G i ⟨j - 1, hj1⟩
      rwa [show j - 1 + 1 = j by omega] at h5
    unfold d2
    simp only [dif_pos hj', dif_pos hj1]
    rw [e1, e0]
    unfold Grid.colPrefix at h
    rw [hcol, hcol] at h
    linarith

/-- **Lemma 5, vertex part (discrete minimum principle).** If `L ≤ G` on the boundary of
`{0..m} × {0..n}`, `G` has a nonpositive second difference along at least one axis at every interior
vertex, and `L` has nonnegative second differences along both, then `L ≤ G` everywhere.
Informal: take a vertex minimising `G − L` with the largest index sum; along the axis where `G` is
'concave' both neighbours attain the minimum, contradicting maximality. (Ported from the author's
kernel-checked `rectangular_comparison`.) -/
theorem vertex_comparison (m n : ℕ) (Gf L : ℕ → ℕ → ℝ) (hx hy : ℕ → ℝ)
    (hxpos : ∀ i, 0 < hx i) (hypos : ∀ j, 0 < hy j)
    (hbd : ∀ i j, i ≤ m → j ≤ n → (i = 0 ∨ i = m ∨ j = 0 ∨ j = n) → L i j ≤ Gf i j)
    (hG : ∀ i j, 0 < i → i < m → 0 < j → j < n →
      d2 (fun k => Gf k j) hx i ≤ 0 ∨ d2 (fun k => Gf i k) hy j ≤ 0)
    (hL : ∀ i j, 0 < i → i < m → 0 < j → j < n →
      0 ≤ d2 (fun k => L k j) hx i ∧ 0 ≤ d2 (fun k => L i k) hy j) :
    ∀ i j, i ≤ m → j ≤ n → L i j ≤ Gf i j := by
  set V := (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1)) with hV
  have memV : ∀ a b, a ≤ m → b ≤ n → (a, b) ∈ V := fun a b ha hb =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have ofV : ∀ v ∈ V, v.1 ≤ m ∧ v.2 ≤ n := fun v hv => by
    have h := Finset.mem_product.mp hv
    have h1 := Finset.mem_range.mp h.1
    have h2 := Finset.mem_range.mp h.2
    exact ⟨by omega, by omega⟩
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image V (fun v => Gf v.1 v.2 - L v.1 v.2)
    ⟨(0, 0), memV 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  intro i j hi hj
  by_contra hcon
  push Not at hcon
  have hneg : Gf v0.1 v0.2 - L v0.1 v0.2 < 0 := by
    have h1 : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf i j - L i j := hmin (i, j) (memV i j hi hj)
    linarith
  set W := V.filter (fun v => Gf v.1 v.2 - L v.1 v.2 = Gf v0.1 v0.2 - L v0.1 v0.2) with hW
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image W (fun v => v.1 + v.2)
    ⟨v0, Finset.mem_filter.mpr ⟨hv0, rfl⟩⟩
  have hwV := (Finset.mem_filter.mp hw).1
  have hweq : Gf w.1 w.2 - L w.1 w.2 = Gf v0.1 v0.2 - L v0.1 v0.2 := (Finset.mem_filter.mp hw).2
  obtain ⟨hwm, hwn⟩ := ofV w hwV
  have hint : 0 < w.1 ∧ w.1 < m ∧ 0 < w.2 ∧ w.2 < n := by
    by_contra hb
    have hb' : w.1 = 0 ∨ w.1 = m ∨ w.2 = 0 ∨ w.2 = n := by omega
    have h7 := hbd w.1 w.2 hwm hwn hb'
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := hint
  have hLw := hL w.1 w.2 h1 h2 h3 h4
  rcases hG w.1 w.2 h1 h2 h3 h4 with hGd | hGd
  · have hLd := hLw.1
    have hup : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2 :=
      hmin (w.1 + 1, w.2) (memV _ _ (by omega) hwn)
    have hdn : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2 :=
      hmin (w.1 - 1, w.2) (memV _ _ (by omega) hwn)
    simp only [d2] at hGd hLd
    have ha : 0 ≤ ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) := by linarith
    have hb : ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) ≤ 0 := by linarith
    have hkey : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) / hx (w.1) ≤ ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) := by
      have e : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) / hx (w.1) - ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) =
          ((Gf (w.1 + 1) w.2 - Gf (w.1) w.2) / hx (w.1) - (Gf (w.1) w.2 - Gf (w.1 - 1) w.2) / hx (w.1 - 1)) -
          ((L (w.1 + 1) w.2 - L (w.1) w.2) / hx (w.1) - (L (w.1) w.2 - L (w.1 - 1) w.2) / hx (w.1 - 1)) := by
        ring
      linarith
    have hB0 : ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := mul_pos hc (hxpos (w.1 - 1))
      rw [div_mul_cancel₀ _ (hxpos (w.1 - 1)).ne'] at h5
      linarith
    have hA0 : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := div_pos hc (hxpos (w.1))
      linarith
    have hmem : (w.1 + 1, w.2) ∈ W := Finset.mem_filter.mpr ⟨memV _ _ (by omega) hwn, by
      show Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2 = Gf v0.1 v0.2 - L v0.1 v0.2
      exact le_antisymm (by linarith) (by linarith)⟩
    have h6 : (w.1 + 1) + w.2 ≤ w.1 + w.2 := hmax (w.1 + 1, w.2) hmem
    omega
  · have hLd := hLw.2
    have hup : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1) :=
      hmin (w.1, w.2 + 1) (memV _ _ hwm (by omega))
    have hdn : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1) :=
      hmin (w.1, w.2 - 1) (memV _ _ hwm (by omega))
    simp only [d2] at hGd hLd
    have ha : 0 ≤ ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) := by linarith
    have hb : ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) ≤ 0 := by linarith
    have hkey : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) / hy (w.2) ≤ ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) := by
      have e : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) / hy (w.2) - ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) =
          ((Gf w.1 (w.2 + 1) - Gf w.1 (w.2)) / hy (w.2) - (Gf w.1 (w.2) - Gf w.1 (w.2 - 1)) / hy (w.2 - 1)) -
          ((L w.1 (w.2 + 1) - L w.1 (w.2)) / hy (w.2) - (L w.1 (w.2) - L w.1 (w.2 - 1)) / hy (w.2 - 1)) := by
        ring
      linarith
    have hB0 : ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := mul_pos hc (hypos (w.2 - 1))
      rw [div_mul_cancel₀ _ (hypos (w.2 - 1)).ne'] at h5
      linarith
    have hA0 : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := div_pos hc (hypos (w.2))
      linarith
    have hmem : (w.1, w.2 + 1) ∈ W := Finset.mem_filter.mpr ⟨memV _ _ hwm (by omega), by
      show Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1) = Gf v0.1 v0.2 - L v0.1 v0.2
      exact le_antisymm (by linarith) (by linarith)⟩
    have h6 : w.1 + (w.2 + 1) ≤ w.1 + w.2 := hmax (w.1, w.2 + 1) hmem
    omega

/-- A convex function on `[x₀, x₁]` lies below its chord. -/
lemma convex_interp {g : ℝ → ℝ} {x₀ x₁ : ℝ} (hx : x₀ < x₁) (hg : ConvexOn ℝ (Set.Icc x₀ x₁) g) {x : ℝ}
    (hxm : x ∈ Set.Icc x₀ x₁) :
    g x ≤ ((x₁ - x) * g x₀ + (x - x₀) * g x₁) / (x₁ - x₀) := by
  have hd : 0 < x₁ - x₀ := sub_pos.mpr hx
  have ha : 0 ≤ (x₁ - x) / (x₁ - x₀) := div_nonneg (by linarith [hxm.2]) hd.le
  have hb : 0 ≤ (x - x₀) / (x₁ - x₀) := div_nonneg (by linarith [hxm.1]) hd.le
  have hab : (x₁ - x) / (x₁ - x₀) + (x - x₀) / (x₁ - x₀) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']
    ring
  have h := hg.2 (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) ha hb hab
  have hpt : ((x₁ - x) / (x₁ - x₀)) • x₀ + ((x - x₀) / (x₁ - x₀)) • x₁ = x := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at h
  calc g x ≤ (x₁ - x) / (x₁ - x₀) * g x₀ + (x - x₀) / (x₁ - x₀) * g x₁ := h
    _ = ((x₁ - x) * g x₀ + (x - x₀) * g x₁) / (x₁ - x₀) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]

/-- **Lemma 5, cell part.** A separately convex function lies below its bilinear interpolation on a cell.
Informal: successive convex interpolation in each axis. (Ported from the author's kernel-checked
`separately_convex_le_cornerInterpolation` and `cell_comparison`.) -/
theorem cell_comparison (f : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hcx : ∀ y, ConvexOn ℝ (Set.Icc x₀ x₁) (fun x => f x y))
    (hcy : ∀ x, ConvexOn ℝ (Set.Icc y₀ y₁) (fun y => f x y))
    (x y : ℝ) (hxm : x ∈ Set.Icc x₀ x₁) (hym : y ∈ Set.Icc y₀ y₁) :
    f x y ≤ ((x₁ - x) * (y₁ - y) * f x₀ y₀ + (x - x₀) * (y₁ - y) * f x₁ y₀ +
             (x₁ - x) * (y - y₀) * f x₀ y₁ + (x - x₀) * (y - y₀) * f x₁ y₁) /
            ((x₁ - x₀) * (y₁ - y₀)) := by
  have h1 := convex_interp hx (hcx y) hxm
  have h2 := convex_interp hy (hcy x₀) hym
  have h3 := convex_interp hy (hcy x₁) hym
  have hDx : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hDy : 0 < y₁ - y₀ := sub_pos.mpr hy
  have ha : 0 ≤ x₁ - x := by linarith [hxm.2]
  have hb : 0 ≤ x - x₀ := by linarith [hxm.1]
  calc f x y ≤ ((x₁ - x) * f x₀ y + (x - x₀) * f x₁ y) / (x₁ - x₀) := h1
    _ ≤ ((x₁ - x) * (((y₁ - y) * f x₀ y₀ + (y - y₀) * f x₀ y₁) / (y₁ - y₀)) +
          (x - x₀) * (((y₁ - y) * f x₁ y₀ + (y - y₀) * f x₁ y₁) / (y₁ - y₀))) / (x₁ - x₀) :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h3 hb)) hDx.le
    _ = ((x₁ - x) * (y₁ - y) * f x₀ y₀ + (x - x₀) * (y₁ - y) * f x₁ y₀ +
             (x₁ - x) * (y - y₀) * f x₀ y₁ + (x - x₀) * (y - y₀) * f x₁ y₁) /
            ((x₁ - x₀) * (y₁ - y₀)) := by
        have hDx0 := hDx.ne'
        have hDy0 := hDy.ne'
        field_simp
        ring

end LohBlueprint
