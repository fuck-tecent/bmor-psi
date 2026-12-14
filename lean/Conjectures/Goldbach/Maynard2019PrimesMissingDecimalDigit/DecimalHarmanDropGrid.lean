import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBoundCore

/-!
# Grid, Interval-Cover, Symmetry, and Uniform Prime-Sum Infrastructure

Bridges `DropCert` fixed-point functions and grid partitions (`gridPt`, `u6Pt`, `subIvs`,
`trim1`) to uniform asymptotic bounds (`DropEnv X η`) over `primeIoc (natPowX X a0) (natPowX X a1)`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section GridAndIntervalCovers

/-- Integer power-grid point `floor (X ^ (a / C))`. -/
noncomputable def natPowX (X a : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ))⌋₊

/-- Primes in the half-open interval `(a, b] = [a + 1, b + 1)`. -/
def primeIoc (a b : ℕ) : Finset ℕ :=
  primeIco (a + 1) (b + 1)

lemma mem_primeIoc {a b p : ℕ} :
    p ∈ primeIoc a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primeIoc, primeIco, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩

lemma primeIoc_empty_of_ge {a b : ℕ} (h : b ≤ a) : primeIoc a b = ∅ := by
  ext p; simp only [mem_primeIoc, Finset.notMem_empty, iff_false]; omega

lemma natPowX_le_rpow (X a : ℕ) :
    (natPowX X a : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) :=
  Nat.floor_le (by positivity)

lemma rpow_lt_natPowX_succ (X a : ℕ) :
    (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) < (natPowX X a : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma rpow_lt_of_natPowX_lt {X a p : ℕ} (h : natPowX X a < p) :
    (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) := by
  have h1 := rpow_lt_natPowX_succ X a
  have h2 : (natPowX X a : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
  linarith

lemma le_rpow_of_le_natPowX {X a p : ℕ} (h : p ≤ natPowX X a) :
    (p : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) :=
  le_trans (by exact_mod_cast h) (natPowX_le_rpow X a)

lemma mem_primeIoc_natPowX_bounds {X a0 a1 p : ℕ}
    (hp : p ∈ primeIoc (natPowX X a0) (natPowX X a1)) :
    (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) := by
  rcases mem_primeIoc.mp hp with ⟨hlo, hhi, _⟩
  exact ⟨rpow_lt_of_natPowX_lt hlo, le_rpow_of_le_natPowX hhi⟩

lemma natPowX_mono {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) :
    natPowX X a ≤ natPowX X b := by
  unfold natPowX
  refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by unfold DropCert.C; positivity)

lemma natPowX_strictMono_of_rpow_ge_two {X : ℕ} (hX : 1 ≤ X)
    (h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (DropCert.C : ℝ))) {a b : ℕ} (hab : a < b) :
    natPowX X a < natPowX X b := by
  have hstep : natPowX X a < natPowX X (a + 1) := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hX) (by positivity)
    have hadd : (X : ℝ) ^ (((a + 1 : ℕ) : ℝ) / (DropCert.C : ℝ)) =
        (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / (DropCert.C : ℝ)) := by
      rw [← Real.rpow_add hX_pos]; congr 1; push_cast; ring
    have hge : (natPowX X a : ℝ) + 1 ≤ (X : ℝ) ^ (((a + 1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hfl := natPowX_le_rpow X a
      nlinarith only [hfl, h1, h2, hadd]
    have hnat : natPowX X a + 1 ≤ natPowX X (a + 1) := by
      have hfl2 : natPowX X a + 1 ≤ ⌊(X : ℝ) ^ (((a + 1 : ℕ) : ℝ) / (DropCert.C : ℝ))⌋₊ :=
        Nat.le_floor (by exact_mod_cast hge)
      exact hfl2
    omega
  exact lt_of_lt_of_le hstep (natPowX_mono hX hab)

/-- `gridPt lo hi n` starts at `lo`, ends at `hi`, and is monotone in `i`. -/
lemma gridPt_zero {lo hi n : ℕ} (hn : 0 < n) :
    DropCert.gridPt lo hi n 0 = lo := by
  unfold DropCert.gridPt
  have hnot : ¬ n ≤ 0 := by omega
  simp [hnot]

lemma gridPt_self (lo hi n : ℕ) : DropCert.gridPt lo hi n n = hi := by
  unfold DropCert.gridPt; simp

lemma gridPt_mono {lo hi n i j : ℕ} (hle : lo ≤ hi) (hij : i ≤ j) :
    DropCert.gridPt lo hi n i ≤ DropCert.gridPt lo hi n j := by
  unfold DropCert.gridPt
  split_ifs with h1 h2 h3
  · exact le_refl hi
  · omega
  · have hdiv : ((hi - lo) * i) / n ≤ hi - lo := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
    omega
  · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) lo

lemma gridPt_ge_lo {lo hi n i : ℕ} (hle : lo ≤ hi) :
    lo ≤ DropCert.gridPt lo hi n i := by
  unfold DropCert.gridPt
  split_ifs
  · exact hle
  · exact Nat.le_add_right _ _

lemma gridPt_le_hi {lo hi n i : ℕ} (hle : lo ≤ hi) :
    DropCert.gridPt lo hi n i ≤ hi := by
  unfold DropCert.gridPt
  split_ifs with h
  · exact le_refl hi
  · by_cases hn0 : n = 0
    · subst hn0; omega
    · have hdiv : ((hi - lo) * i) / n ≤ hi - lo :=
        (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
      omega

/-- `u6Pt` starts at `GAP`, ends at `TH1 - GAP`, and is monotone. -/
lemma u6Pt_zero : DropCert.u6Pt 0 = DropCert.GAP := by decide

lemma u6Pt_end : DropCert.u6Pt DropCert.u6M = DropCert.TH1 - DropCert.GAP := by decide

lemma u6Pt_mono {i j : ℕ} (hij : i ≤ j) : DropCert.u6Pt i ≤ DropCert.u6Pt j := by
  unfold DropCert.u6Pt DropCert.u6M1 DropCert.u6M2 DropCert.u6M DropCert.u6Mid
    DropCert.GAP DropCert.TH1
  split_ifs <;> omega

/-- General partition of a monotone sequence `pt 0, ..., pt n` on `primeIoc (natPowX X (pt 0)) (natPowX X (pt n))`. -/
lemma sum_primeIoc_partition {X n : ℕ} (pt : ℕ → ℕ)
    (hmono : ∀ i < n, pt i ≤ pt (i + 1)) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ primeIoc (natPowX X (pt 0)) (natPowX X (pt n)), f p ≤
      ∑ i ∈ Finset.range n, ∑ p ∈ primeIoc (natPowX X (pt i)) (natPowX X (pt (i + 1))), f p := by
  induction n with
  | zero =>
    rw [primeIoc_empty_of_ge (le_refl _), Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    have h0k : pt 0 ≤ pt k := by
      clear ih
      induction k with
      | zero => exact le_refl _
      | succ m ihm => exact le_trans (ihm fun i hi => hmono i (by omega)) (hmono m (by omega))
    have hks : pt k ≤ pt (k + 1) := hmono k (Nat.lt_succ_self k)
    have hsub : primeIoc (natPowX X (pt 0)) (natPowX X (pt (k + 1))) ⊆
        primeIoc (natPowX X (pt 0)) (natPowX X (pt k)) ∪
        primeIoc (natPowX X (pt k)) (natPowX X (pt (k + 1))) := by
      intro p hp
      rcases mem_primeIoc.mp hp with ⟨hlo, hhi, hpr⟩
      rw [Finset.mem_union]
      by_cases hpk : p ≤ natPowX X (pt k)
      · exact Or.inl (mem_primeIoc.mpr ⟨hlo, hpk, hpr⟩)
      · exact Or.inr (mem_primeIoc.mpr ⟨by omega, hhi, hpr⟩)
    have hdisj : Disjoint (primeIoc (natPowX X (pt 0)) (natPowX X (pt k)))
        (primeIoc (natPowX X (pt k)) (natPowX X (pt (k + 1)))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases mem_primeIoc.mp h1 with ⟨_, hle, _⟩
      rcases mem_primeIoc.mp h2 with ⟨hgt, _, _⟩
      omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p)
    rw [Finset.sum_union hdisj] at h1
    have h3 := ih (fun i hi => hmono i (by omega))
    rw [Finset.sum_range_succ]
    linarith

/-- Covering property of `subOneIv`: if `x` is in some interval of `ivs` and NOT strictly inside
`(elo, ehi)`, then `x` is in some interval of `subOneIv elo ehi ivs`. -/
lemma subOneIv_cover {elo ehi x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : ∃ iv ∈ ivs, iv.1 < x ∧ x ≤ iv.2)
    (hnot : ¬ (elo < x ∧ x ≤ ehi)) :
    ∃ iv ∈ DropCert.subOneIv elo ehi ivs, iv.1 < x ∧ x ≤ iv.2 := by
  induction ivs with
  | nil => rcases hx with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    rcases hx with ⟨iv, hmem, h1, h2⟩
    simp only [List.mem_cons] at hmem
    unfold DropCert.subOneIv
    dsimp only
    rcases hmem with rfl | htl
    · by_cases hdisj : ehi ≤ lo ∨ hi ≤ elo
      · simp only [hdisj, ↓reduceIte]
        exact ⟨(lo, hi), List.mem_cons_self, h1, h2⟩
      · simp only [hdisj, ↓reduceIte]
        by_cases hx1 : x ≤ elo
        · have hlo_lt : lo < elo := by omega
          exact ⟨(lo, elo), by simp [hlo_lt], h1, hx1⟩
        · have hgt : ehi < x := by omega
          have hehi_lt : ehi < hi := by omega
          refine ⟨(ehi, hi), ?_, hgt, h2⟩
          by_cases hlo_lt : lo < elo <;> simp [hehi_lt, hlo_lt]
    · rcases ih ⟨iv, htl, h1, h2⟩ with ⟨iv', hiv', h1', h2'⟩
      refine ⟨iv', ?_, h1', h2'⟩
      by_cases hdisj : ehi ≤ lo ∨ hi ≤ elo
      · simp only [hdisj, ↓reduceIte]; exact List.mem_cons_of_mem _ hiv'
      · simp only [hdisj, ↓reduceIte]
        by_cases hlo_lt : lo < elo <;> by_cases hehi_lt : ehi < hi <;> simp [hlo_lt, hehi_lt, hiv']

lemma subIvs_cover {x : ℕ} {ivs es : List (ℕ × ℕ)}
    (hx : ∃ iv ∈ ivs, iv.1 < x ∧ x ≤ iv.2)
    (hnot : ∀ e ∈ es, e.1 < e.2 → ¬ (e.1 < x ∧ x ≤ e.2)) :
    ∃ iv ∈ DropCert.subIvs ivs es, iv.1 < x ∧ x ≤ iv.2 := by
  induction es generalizing ivs with
  | nil => exact hx
  | cons e rest ih =>
    rcases e with ⟨elo, ehi⟩
    unfold DropCert.subIvs
    split_ifs with hlt
    · exact ih (subOneIv_cover hx (hnot (elo, ehi) List.mem_cons_self hlt))
        (fun e' he' => hnot e' (List.mem_cons_of_mem _ he'))
    · exact ih hx (fun e' he' => hnot e' (List.mem_cons_of_mem _ he'))

lemma subOneIv_bounds {elo ehi lo_min hi_max : ℕ} {ivs : List (ℕ × ℕ)}
    (h : ∀ iv ∈ ivs, lo_min ≤ iv.1 ∧ iv.2 ≤ hi_max) :
    ∀ iv ∈ DropCert.subOneIv elo ehi ivs, lo_min ≤ iv.1 ∧ iv.2 ≤ hi_max := by
  induction ivs with
  | nil => intro iv hiv; cases hiv
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    have hhd := h (lo, hi) List.mem_cons_self
    have htl := ih (fun iv hiv => h iv (List.mem_cons_of_mem _ hiv))
    intro iv hiv
    unfold DropCert.subOneIv at hiv
    dsimp only at hiv
    by_cases hdisj : ehi ≤ lo ∨ hi ≤ elo
    · simp only [hdisj, ↓reduceIte, List.mem_cons] at hiv
      rcases hiv with rfl | h'
      · exact hhd
      · exact htl iv h'
    · simp only [hdisj, ↓reduceIte] at hiv
      by_cases hlo_lt : lo < elo <;> by_cases hehi_lt : ehi < hi <;>
        simp only [hlo_lt, hehi_lt, ↓reduceIte, List.mem_cons] at hiv
      · rcases hiv with rfl | rfl | h'
        · exact ⟨hhd.1, by omega⟩
        · exact ⟨by omega, hhd.2⟩
        · exact htl iv h'
      · rcases hiv with rfl | h'
        · exact ⟨hhd.1, by omega⟩
        · exact htl iv h'
      · rcases hiv with rfl | h'
        · exact ⟨by omega, hhd.2⟩
        · exact htl iv h'
      · exact htl iv hiv

lemma subIvs_bounds {lo_min hi_max : ℕ} {ivs es : List (ℕ × ℕ)}
    (h : ∀ iv ∈ ivs, lo_min ≤ iv.1 ∧ iv.2 ≤ hi_max) :
    ∀ iv ∈ DropCert.subIvs ivs es, lo_min ≤ iv.1 ∧ iv.2 ≤ hi_max := by
  induction es generalizing ivs with
  | nil => exact h
  | cons e rest ih =>
    rcases e with ⟨elo, ehi⟩
    unfold DropCert.subIvs
    split_ifs
    · exact ih (subOneIv_bounds h)
    · exact ih h

lemma trim1_cover {lo hi elo ehi x : ℕ} (h1 : lo < x) (h2 : x ≤ hi)
    (hnot : elo < ehi → ¬ (elo < x ∧ x ≤ ehi)) :
    (DropCert.trim1 lo hi elo ehi).1 < x ∧ x ≤ (DropCert.trim1 lo hi elo ehi).2 := by
  by_cases hlt : elo < ehi
  · have hnx := hnot hlt
    unfold DropCert.trim1
    split_ifs <;> simp_all <;> omega
  · unfold DropCert.trim1
    split_ifs <;> simp_all <;> omega

lemma trim1_bounds {lo hi elo ehi : ℕ} :
    lo ≤ (DropCert.trim1 lo hi elo ehi).1 ∧ (DropCert.trim1 lo hi elo ehi).2 ≤ hi := by
  unfold DropCert.trim1
  split_ifs <;> simp_all <;> omega

/-- Summing a nonnegative function over a union of intervals covered by `ivs`. -/
lemma sum_le_sumList_cover {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x)
    {ivs : List (ℕ × ℕ)} {g : ℕ × ℕ → ℝ}
    (hcov : ∀ x ∈ S, ∃ iv ∈ ivs, iv.1 < x ∧ x ≤ iv.2)
    (hbound : ∀ iv ∈ ivs, ∑ x ∈ S.filter (fun x => iv.1 < x ∧ x ≤ iv.2), f x ≤ g iv)
    (hg : ∀ iv ∈ ivs, 0 ≤ g iv) :
    ∑ x ∈ S, f x ≤ (ivs.map g).sum := by
  induction ivs generalizing S with
  | nil =>
    have hemp : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; rcases hcov x hx with ⟨_, h, _⟩; cases h
    rw [hemp, Finset.sum_empty]; simp
  | cons hd tl ih =>
    let S1 := S.filter (fun x => hd.1 < x ∧ x ≤ hd.2)
    let S2 := S.filter (fun x => ¬ (hd.1 < x ∧ x ≤ hd.2))
    have hsp : ∑ x ∈ S, f x = ∑ x ∈ S1, f x + ∑ x ∈ S2, f x :=
      (Finset.sum_filter_add_sum_filter_not S (fun x => hd.1 < x ∧ x ≤ hd.2) f).symm
    have h1 : ∑ x ∈ S1, f x ≤ g hd := hbound hd List.mem_cons_self
    have h2 : ∑ x ∈ S2, f x ≤ (tl.map g).sum := by
      apply ih (S := S2)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        rcases hcov x hx'.1 with ⟨iv, hiv, hlt, hle⟩
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | htl
        · exact absurd ⟨hlt, hle⟩ hx'.2
        · exact ⟨iv, htl, hlt, hle⟩
      · intro iv hiv
        have hsub : S2.filter (fun x => iv.1 < x ∧ x ≤ iv.2) ⊆
            S.filter (fun x => iv.1 < x ∧ x ≤ iv.2) := by
          intro x hx
          simp only [Finset.mem_filter, S2] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x)
          (hbound iv (List.mem_cons_of_mem _ hiv))
      · intro iv hiv; exact hg iv (List.mem_cons_of_mem _ hiv)
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma sumList_cast_div (f : ℕ × ℕ → ℕ) (ivs : List (ℕ × ℕ)) :
    (ivs.map (fun iv => (f iv : ℝ) / (DropCert.V : ℝ))).sum =
      (DropCert.sumList f ivs : ℝ) / (DropCert.V : ℝ) := by
  induction ivs with
  | nil => simp [DropCert.sumList]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, DropCert.sumList, Nat.cast_add, add_div, ih]

end GridAndIntervalCovers

section SymmetryLemmas

/-- 2-variable strict-order symmetry: `2 * ∑_{q < p in S} f p * f q ≤ (∑_{p in S} f p)^2`. -/
lemma two_mul_sum_strict2_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    2 * ∑ p ∈ S, ∑ q ∈ S.filter (· < p), f p * f q ≤ (∑ p ∈ S, f p) ^ 2 := by
  have hsq : (∑ p ∈ S, f p) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, f p * f q := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hswap : ∑ p ∈ S, ∑ q ∈ S.filter (· < p), f p * f q =
      ∑ p ∈ S, ∑ q ∈ S.filter (p < ·), f p * f q := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have hsum : ∑ p ∈ S, ∑ q ∈ S.filter (· < p), f p * f q +
      ∑ p ∈ S, ∑ q ∈ S.filter (p < ·), f p * f q ≤
      ∑ p ∈ S, ∑ q ∈ S, f p * f q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hdisj : Disjoint (S.filter (· < p)) (S.filter (p < ·)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q hq _ => mul_nonneg (hf p hp) (hf q hq))
    intro q hq
    rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).1
  linarith

/-- 3-variable strict-order symmetry: `6 * ∑_{r < q < p in S} f p * f q * f r ≤ (∑_{p in S} f p)^3`. -/
lemma six_mul_sum_strict3_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    6 * ∑ p ∈ S, ∑ q ∈ S.filter (· < p), ∑ r ∈ S.filter (· < q), f p * f q * f r ≤
      (∑ p ∈ S, f p) ^ 3 := by
  let T : Finset (ℕ × ℕ × ℕ) :=
    (S ×ˢ S ×ˢ S).filter (fun t => t.2.2 < t.2.1 ∧ t.2.1 < t.1)
  have hT_eq : ∑ t ∈ T, f t.1 * f t.2.1 * f t.2.2 =
      ∑ p ∈ S, ∑ q ∈ S.filter (· < p), ∑ r ∈ S.filter (· < q), f p * f q * f r := by
    dsimp [T]
    simp_rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hqp : q < p
    · simp only [hqp, and_true, ↓reduceIte]
    · simp only [hqp, and_false, ↓reduceIte, Finset.sum_const_zero]
  let w : ℕ × ℕ × ℕ → ℝ := fun t => f t.1 * f t.2.1 * f t.2.2
  have hw_nn : ∀ t ∈ S ×ˢ S ×ˢ S, 0 ≤ w t := fun t ht => by
    rcases Finset.mem_product.mp ht with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    exact mul_nonneg (mul_nonneg (hf t.1 h1) (hf t.2.1 h2)) (hf t.2.2 h3)
  let σ : Fin 6 → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := fun k t =>
    match k.1 with
    | 0 => (t.1, t.2.1, t.2.2)
    | 1 => (t.1, t.2.2, t.2.1)
    | 2 => (t.2.1, t.1, t.2.2)
    | 3 => (t.2.1, t.2.2, t.1)
    | 4 => (t.2.2, t.1, t.2.1)
    | _ => (t.2.2, t.2.1, t.1)
  have hbi : ∀ k : Fin 6, ∑ t ∈ T.image (σ k), w t = ∑ t ∈ T, w t := by
    intro k
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun t _ => ?_
      fin_cases k <;> simp only [σ, w] <;> ring
    · intro a _ b _ h
      fin_cases k <;> simp [σ] at h <;>
        (rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; simp_all)
  have hsub : ∀ k : Fin 6, T.image (σ k) ⊆ S ×ˢ S ×ˢ S := by
    intro k x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    have ht2 := Finset.mem_product.mp ht'.2
    fin_cases k <;> simp [σ, Finset.mem_product, ht'.1, ht2.1, ht2.2]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)) (fun k => T.image (σ k)) := by
    intro i _ j _ hij
    change Disjoint (T.image (σ i)) (T.image (σ j))
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨b, hb, heq⟩
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only at ha' hb'
    fin_cases i <;> fin_cases j <;> simp [σ] at hij heq <;> omega
  have hunion : ∑ k : Fin 6, ∑ t ∈ T.image (σ k), w t ≤ ∑ t ∈ S ×ˢ S ×ˢ S, w t := by
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t ht _ => hw_nn t ht)
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
    exact hsub k hxk
  have hcube : (∑ p ∈ S, f p) ^ 3 = ∑ t ∈ S ×ˢ S ×ˢ S, w t := by
    rw [show (∑ p ∈ S, f p) ^ 3 = (∑ p ∈ S, f p) * ((∑ q ∈ S, f q) * (∑ r ∈ S, f r)) by ring]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_product, w]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h6 : ∑ k : Fin 6, ∑ t ∈ T.image (σ k), w t = 6 * ∑ t ∈ T, w t := by
    simp [hbi]
  rw [← hT_eq, hcube]
  change 6 * ∑ t ∈ T, w t ≤ ∑ t ∈ S ×ˢ S ×ˢ S, w t
  linarith

/-- 4-variable strict-order symmetry:
`24 * ∑_{s < r < q < p in S} f p * f q * f r * f s ≤ (∑_{p in S} f p)^4`. -/
lemma twentyfour_mul_sum_strict4_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    24 * ∑ p ∈ S, ∑ q ∈ S.filter (· < p), ∑ r ∈ S.filter (· < q),
        ∑ s ∈ S.filter (· < r), f p * f q * f r * f s ≤
      (∑ p ∈ S, f p) ^ 4 := by
  let T : Finset (Fin 4 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 4 => S)).filter
      (fun g => g 3 < g 2 ∧ g 2 < g 1 ∧ g 1 < g 0)
  let w : (Fin 4 → ℕ) → ℝ := fun g => f (g 0) * f (g 1) * f (g 2) * f (g 3)
  have hw_nn : ∀ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), 0 ≤ w g := fun g hg => by
    have h0 := hf (g 0) (Fintype.mem_piFinset.mp hg 0)
    have h1 := hf (g 1) (Fintype.mem_piFinset.mp hg 1)
    have h2 := hf (g 2) (Fintype.mem_piFinset.mp hg 2)
    have h3 := hf (g 3) (Fintype.mem_piFinset.mp hg 3)
    positivity
  have hT_eq : ∑ g ∈ T, w g =
      ∑ p ∈ S, ∑ q ∈ S.filter (· < p), ∑ r ∈ S.filter (· < q),
        ∑ s ∈ S.filter (· < r), f p * f q * f r * f s := by
    let φ : (((ℕ × ℕ) × ℕ) × ℕ) → (Fin 4 → ℕ) := fun x i =>
      match i.1 with
      | 0 => x.1.1.1
      | 1 => x.1.1.2
      | 2 => x.1.2
      | _ => x.2
    let Q : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
      (((S ×ˢ S) ×ˢ S) ×ˢ S).filter (fun x => x.2 < x.1.2 ∧ x.1.2 < x.1.1.2 ∧ x.1.1.2 < x.1.1.1)
    have hQ_eq : ∑ x ∈ Q, f x.1.1.1 * f x.1.1.2 * f x.1.2 * f x.2 =
        ∑ p ∈ S, ∑ q ∈ S.filter (· < p), ∑ r ∈ S.filter (· < q),
          ∑ s ∈ S.filter (· < r), f p * f q * f r * f s := by
      dsimp [Q]
      simp_rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : q < p
      · simp only [hqp, and_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrq : r < q
        · simp only [hrq, and_true, ↓reduceIte]
        · simp only [hrq, and_false, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hqp, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [← hQ_eq]
    symm
    refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hord⟩
      rcases Finset.mem_product.mp hmem with ⟨h123, h4⟩
      rcases Finset.mem_product.mp h123 with ⟨h12, h3⟩
      rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hord⟩
      fin_cases i <;> assumption
    · intro a _ b _ h
      have h0 : φ a 0 = φ b 0 := congrFun h 0
      have h1 : φ a 1 = φ b 1 := congrFun h 1
      have h2 : φ a 2 = φ b 2 := congrFun h 2
      have h3 : φ a 3 = φ b 3 := congrFun h 3
      rcases a with ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩
      rcases b with ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩
      simp [φ] at h0 h1 h2 h3
      simp [h0, h1, h2, h3]
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hmem, hord⟩
      refine ⟨(((g 0, g 1), g 2), g 3), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hord⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hmem 0, Fintype.mem_piFinset.mp hmem 1⟩,
          Fintype.mem_piFinset.mp hmem 2⟩, Fintype.mem_piFinset.mp hmem 3⟩
      · funext i; fin_cases i <;> rfl
    · intro x _; rfl
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      ∑ g ∈ T.image (fun g : Fin 4 → ℕ => fun i : Fin 4 => g (σ i)), w g = ∑ g ∈ T, w g := by
    intro σ
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have hprod : ∀ h : Fin 4 → ℕ, w h = ∏ i : Fin 4, f (h i) := fun h => by
        simp [w, Fin.prod_univ_four, mul_assoc]
      rw [hprod (fun i => g (σ i)), hprod g]
      exact Equiv.prod_comp σ (fun i => f (g i))
    · intro a _ b _ hab
      funext i
      have := congrFun hab (σ.symm i)
      simpa using this
  have hsub : ∀ σ : Equiv.Perm (Fin 4),
      T.image (fun g : Fin 4 → ℕ => fun i : Fin 4 => g (σ i)) ⊆ Fintype.piFinset (fun _ : Fin 4 => S) := by
    intro σ h hh
    rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 (σ i)
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))
      (fun σ => T.image (fun g : Fin 4 → ℕ => fun i : Fin 4 => g (σ i))) := by
    intro σ₁ _ σ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro h h1 h2
    rcases Finset.mem_image.mp h1 with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨g₂, hg₂, heq⟩
    have hord₁ := (Finset.mem_filter.mp hg₁).2
    have hord₂ := (Finset.mem_filter.mp hg₂).2
    have hstrict₁ : StrictAnti g₁ := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    have hstrict₂ : StrictAnti g₂ := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    have hσ_eq : σ₁ = σ₂ := by
      ext i
      have hlt_iff : ∀ j : Fin 4, σ₁ j < σ₁ i ↔ σ₂ j < σ₂ i := fun j => by
        have hi : g₂ (σ₂ i) = g₁ (σ₁ i) := congrFun heq i
        have hj : g₂ (σ₂ j) = g₁ (σ₁ j) := congrFun heq j
        constructor <;> intro hlt
        · have hgt : g₁ (σ₁ i) < g₁ (σ₁ j) := hstrict₁ hlt
          have hgt2 : g₂ (σ₂ i) < g₂ (σ₂ j) := by omega
          exact hstrict₂.lt_iff_gt.mp hgt2
        · have hgt2 : g₂ (σ₂ i) < g₂ (σ₂ j) := hstrict₂ hlt
          have hgt : g₁ (σ₁ i) < g₁ (σ₁ j) := by omega
          exact hstrict₁.lt_iff_gt.mp hgt
      have hcard : (Finset.univ.filter (fun j : Fin 4 => σ₁ j < σ₁ i)).card = (σ₁ i).1 := by
        have hbij : (Finset.univ.filter (fun j : Fin 4 => σ₁ j < σ₁ i)).card =
            (Finset.univ.filter (fun k : Fin 4 => k < σ₁ i)).card :=
          Finset.card_bij (fun j _ => σ₁ j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => σ₁.injective h)
            (fun k hk => ⟨σ₁.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
        rw [hbij]
        have hfin : (Finset.univ.filter (fun k : Fin 4 => k < σ₁ i)).card = (σ₁ i).1 := by
          generalize σ₁ i = x; fin_cases x <;> decide
        exact hfin
      have hcard2 : (Finset.univ.filter (fun j : Fin 4 => σ₂ j < σ₂ i)).card = (σ₂ i).1 := by
        have hbij : (Finset.univ.filter (fun j : Fin 4 => σ₂ j < σ₂ i)).card =
            (Finset.univ.filter (fun k : Fin 4 => k < σ₂ i)).card :=
          Finset.card_bij (fun j _ => σ₂ j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => σ₂.injective h)
            (fun k hk => ⟨σ₂.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
        rw [hbij]
        have hfin : (Finset.univ.filter (fun k : Fin 4 => k < σ₂ i)).card = (σ₂ i).1 := by
          generalize σ₂ i = x; fin_cases x <;> decide
        exact hfin
      have hfeq : Finset.univ.filter (fun j : Fin 4 => σ₁ j < σ₁ i) =
          Finset.univ.filter (fun j : Fin 4 => σ₂ j < σ₂ i) := by
        ext j; simp [hlt_iff j]
      rw [← hcard, hfeq, hcard2]
    exact hne hσ_eq
  have hunion : ∑ σ : Equiv.Perm (Fin 4), ∑ g ∈ T.image (fun g : Fin 4 → ℕ => fun i : Fin 4 => g (σ i)), w g ≤
      ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), w g := by
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g hg _ => hw_nn g hg)
    intro h hh
    rcases Finset.mem_biUnion.mp hh with ⟨σ, _, hσ⟩
    exact hsub σ hσ
  have hpow4 : (∑ p ∈ S, f p) ^ 4 = ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), w g := by
    let φ : (((ℕ × ℕ) × ℕ) × ℕ) → (Fin 4 → ℕ) := fun x i =>
      match i.1 with
      | 0 => x.1.1.1
      | 1 => x.1.1.2
      | 2 => x.1.2
      | _ => x.2
    have h4 : (∑ p ∈ S, f p) ^ 4 =
        ∑ x ∈ ((S ×ˢ S) ×ˢ S) ×ˢ S, f x.1.1.1 * f x.1.1.2 * f x.1.2 * f x.2 := by
      have h4' : (∑ p ∈ S, f p) ^ 4 =
          ∑ p ∈ S, ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, f p * f q * f r * f s := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [h4']
      simp_rw [Finset.sum_product]
    rw [h4]
    refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨h123, h4'⟩
      rcases Finset.mem_product.mp h123 with ⟨h12, h3⟩
      rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      fin_cases i <;> assumption
    · intro a _ b _ h
      have h0 : φ a 0 = φ b 0 := congrFun h 0
      have h1 : φ a 1 = φ b 1 := congrFun h 1
      have h2 : φ a 2 = φ b 2 := congrFun h 2
      have h3 : φ a 3 = φ b 3 := congrFun h 3
      rcases a with ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩
      rcases b with ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩
      simp [φ] at h0 h1 h2 h3
      simp [h0, h1, h2, h3]
    · intro g hg
      refine ⟨(((g 0, g 1), g 2), g 3), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hg 0, Fintype.mem_piFinset.mp hg 1⟩,
          Fintype.mem_piFinset.mp hg 2⟩, Fintype.mem_piFinset.mp hg 3⟩
      · funext i; fin_cases i <;> rfl
    · intro x _; rfl
  have h24 : ∑ σ : Equiv.Perm (Fin 4), ∑ g ∈ T.image (fun g : Fin 4 → ℕ => fun i : Fin 4 => g (σ i)), w g =
      24 * ∑ g ∈ T, w g := by
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
  rw [← hT_eq, hpow4]
  linarith

end SymmetryLemmas

section UniformDropEnv

/-- Uniform asymptotic bounds on prime sums and sifted counts at scale `X` with tolerance `η`. -/
structure DropEnv (X : ℕ) (η : ℝ) : Prop where
  hX : 10000 ≤ X
  hη : 0 < η
  hη_small : η ≤ 1 / 1000
  hlogX : 10000 / η ≤ Real.log (X : ℝ)
  hmono : ∀ a b : ℕ, a < b → b ≤ 2 * DropCert.C → natPowX X a < natPowX X b
  hprime_inv : ∀ a0 a1 : ℕ, DropCert.GAP ≤ a0 → a0 < a1 → a1 ≤ DropCert.C →
    ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / (p : ℝ) ≤
      (1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))
  hprime_invLog : ∀ a0 a1 : ℕ, DropCert.GAP ≤ a0 → a0 < a1 → a1 ≤ DropCert.C →
    ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      (1 + η) * ((DropCert.invDiffN a0 a1 : ℝ) / (DropCert.V : ℝ)) / Real.log (X : ℝ)
  hlastFac : ∀ d d0 d1 b0 b1 : ℕ,
    DropCert.GAP ≤ b0 → b0 < b1 → b1 ≤ DropCert.C →
    (X : ℝ) ^ ((d0 : ℝ) / (DropCert.C : ℝ)) < (d : ℝ) →
    (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)) →
    ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        ((DropCert.lastFacN b0 b1 (d0 + b0) (d1 + b1) : ℝ) / (DropCert.V : ℝ))
  hsift_sq : ∀ d d1 b0 b1 : ℕ,
    0 < d →
    DropCert.GAP ≤ b0 → b0 < b1 → b1 ≤ DropCert.C →
    (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)) →
    ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) (Nat.sqrt (X / (d * p)) + 1) ≤
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        ((DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
          (max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)) : ℝ) /
          (DropCert.V : ℝ))
  hlastFac_sym2 : ∀ d d1 p0 p1 : ℕ,
    0 < d →
    DropCert.GAP ≤ p0 → p0 < p1 → p1 ≤ DropCert.C →
    (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)) →
    ∀ s ∈ primeIoc (natPowX X p0) (natPowX X p1), d * s * s < X →
      siftSum oneWeight X (d * s) s ≤
        (1 + η) * ((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) *
          (((let remLo := max p0 (if d1 + p1 < DropCert.C then DropCert.C - d1 - p1 else 0)
             let om := if 2 * p1 ≤ remLo then DropCert.WMAX
               else max (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX
             om : ℝ) / (p0 : ℝ)))
  hz1_tail : ((X : ℝ) / (natPowX X DropCert.GAP : ℝ)) * (2 * Real.log (X : ℝ)) ^ 3 ≤
    η * (X : ℝ) / Real.log (X : ℝ)


end UniformDropEnv

end Maynard2019PrimesMissingDecimalDigit
