import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseAutocorr
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeightExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseLocalAutocorr

/-!
# PeluseLocalWeightExit: Wave 2 Arbitrary-Weight Elimination (`→ PeluseLocalU2Hyp`)

Deletes Teräväinen Thm 4.1, dummy-degree insertion, and real polynomial phase absorption from
Wave 2 (`PROB-L1 + PROB-L2 = +1,215 pts`):
1. `exists_distinctDeg_base_ne_any`: for ANY slot `j : Fin (k + 1)` and `DistinctDegCond P`,
   selects `b ≠ j` with pairwise distinct positive degrees `(P i - P b).natDegree` (`i ≠ b`),
   `1 ≤ (P j - P b).natDegree`, and `PolyDeg (P - P b) = PolyDeg P`.
2. `UnweightedAnySlotBoxAvgHyp`: unweighted box-average inverse contract at arbitrary slot `j ≠ b`
   with window scale `L_j = Y ^ (Q j).natDegree`.
3. `peluseLocalU2_of_unweightedAnySlotBoxAvg : UnweightedAnySlotBoxAvgHyp → PeluseLocalU2Hyp`:
   Step-1 CS/reindex (`PeluseWeightExit.good_shifts_card_lower`) + exact rebasing
   (`PeluseWeightExit.unweighted_diff_rebase_eq`) + pigeonholing `q₀` before reblocking
   (`PeluseAutocorr.boxAvg_reblock_l2_le`) to `H₀ = H / (2 q₀)` + Toeplitz autocorrelation
   Parseval (`PeluseLocalAutocorr.sum_boxAvg_diff_l2_le_of_local_u2`).
-/

namespace Conjectures.Goldbach.Ogp07.PeluseLocal

open Finset
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.PeluseExt
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Basic Real & Polynomial Helpers -/

private lemma prod_norm_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have ha1 : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a t)
    have ht1 : ‖∏ i ∈ t, g i‖ ≤ 1 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul ha1 ht1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma log_ge_one_of_ge_three {M : ℕ} (hM : 3 ≤ M) : 1 ≤ Real.log (M : ℝ) := by
  have hExp3 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h3M : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 := Real.log_le_log (Real.exp_pos 1) (hExp3.trans h3M)
  rwa [Real.log_exp] at h1

private lemma rpow_add_le_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (a + b) ^ p ≤ 2 * (a ^ p + b ^ p) := by
  have hMax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have h2p : (2 : ℝ) ^ p ≤ 2 := by
    calc
      (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  have hPowMax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hMax hp0.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))
    _ ≤ 2 * (a ^ p + b ^ p) :=
      mul_le_mul h2p hPowMax (Real.rpow_nonneg (le_trans ha (le_max_left a b)) p) (by norm_num)

/-! ### 2. Arbitrary-Slot Distinct-Degree Base Selection -/

/-- For ANY slot `j : Fin (k + 1)` and any distinct-degree tuple `P` (`P 0 = 0`, injective,
`eval 0 = 0`), there exists a base `b ≠ j` such that `Q i := P i - P b` has pairwise distinct
positive degrees off `b`, `1 ≤ (Q j).natDegree`, and `PolyDeg Q = PolyDeg P`. -/
lemma exists_distinctDeg_base_ne_any {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P) (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hG : DistinctDegCond P) (j : Fin (k + 1)) :
    ∃ b : Fin (k + 1), b ≠ j ∧
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (P i₁ - P b).natDegree ≠ (P i₂ - P b).natDegree) ∧
      1 ≤ (P j - P b).natDegree ∧
      PolyDeg (fun i => P i - P b) = PolyDeg P := by
  have hD1 : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  have hDegLe (i b : Fin (k + 1)) : (P i - P b).natDegree ≤ PolyDeg P := by
    have h1 : (P i - P b).natDegree ≤ max (P i).natDegree (P b).natDegree :=
      Polynomial.natDegree_sub_le _ _
    have h2 : (P i).natDegree ≤ PolyDeg P :=
      Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ i)
    have h3 : (P b).natDegree ≤ PolyDeg P :=
      Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ b)
    exact h1.trans (max_le h2 h3)
  have hChoose : ∃ b : Fin (k + 1), b ≠ j ∧
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (P i₁ - P b).natDegree ≠ (P i₂ - P b).natDegree) := by
    rcases hG with ⟨b₀, hb₀⟩
    by_cases hbj : b₀ ≠ j
    · exact ⟨b₀, hbj, hb₀⟩
    · have hb₀Eq : b₀ = j := not_ne_iff.mp hbj
      subst hb₀Eq
      let S : Finset (Fin (k + 1)) := Finset.univ.erase b₀
      have hSne : S.Nonempty := by
        let a : Fin (k + 1) := if b₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hab : a ≠ b₀ := by
          intro hEq
          have hv := congrArg Fin.val hEq
          by_cases h0 : b₀.val = 0
          · simp [a, h0] at hv
          · simp [a, h0] at hv; omega
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩
      obtain ⟨b, hbMem, hbMin⟩ :=
        Finset.exists_min_image S (fun i => (P i - P b₀).natDegree) hSne
      have hbb₀ : b ≠ b₀ := (Finset.mem_erase.mp hbMem).1
      refine ⟨b, hbb₀, ?_⟩
      have hDegOther (i : Fin (k + 1)) (hib₀ : i ≠ b₀) (hib : i ≠ b) :
          (P i - P b).natDegree = (P i - P b₀).natDegree ∧
          (P b - P b₀).natDegree < (P i - P b₀).natDegree := by
        have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hib₀, Finset.mem_univ i⟩
        have hLe : (P b - P b₀).natDegree ≤ (P i - P b₀).natDegree := hbMin i hiS
        have hNe : (P b - P b₀).natDegree ≠ (P i - P b₀).natDegree := hb₀ b i hbb₀ hib₀ hib.symm
        have hLt : (P b - P b₀).natDegree < (P i - P b₀).natDegree := lt_of_le_of_ne hLe hNe
        have hEqSub : P i - P b = (P i - P b₀) - (P b - P b₀) := by ring
        rw [hEqSub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hLt]
        exact ⟨rfl, hLt⟩
      have hDegB₀ : (P b₀ - P b).natDegree = (P b - P b₀).natDegree := by
        rw [show P b₀ - P b = -(P b - P b₀) by ring, Polynomial.natDegree_neg]
      intro i₁ i₂ hi₁b hi₂b h12
      by_cases h1 : i₁ = b₀
      · rcases h1 with rfl
        have hi₂b₀ : i₂ ≠ i₁ := h12.symm
        obtain ⟨hEq2, hLt2⟩ := hDegOther i₂ hi₂b₀ hi₂b
        rw [hDegB₀, hEq2]; omega
      · by_cases h2 : i₂ = b₀
        · rcases h2 with rfl
          obtain ⟨hEq1, hLt1⟩ := hDegOther i₁ h1 hi₁b
          rw [hDegB₀, hEq1]; omega
        · obtain ⟨hEq1, _⟩ := hDegOther i₁ h1 hi₁b
          obtain ⟨hEq2, _⟩ := hDegOther i₂ h2 hi₂b
          rw [hEq1, hEq2]
          exact hb₀ i₁ i₂ h1 h2 h12
  rcases hChoose with ⟨b, hbj, hbDist⟩
  have hjDegPos : 1 ≤ (P j - P b).natDegree := by
    have hNe : P j - P b ≠ 0 := sub_ne_zero.mpr fun h => hbj (hInj h.symm)
    by_contra h0
    have hd : (P j - P b).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : (P j - P b).coeff 0 = 0 := by
      have hev : (P j - P b).eval 0 = 0 := by rw [Polynomial.eval_sub, hEval0 j, hEval0 b, sub_self]
      rw [hC, Polynomial.eval_C] at hev
      exact hev
    rw [hc0, map_zero] at hC
    exact hNe hC
  have hPolyDegEq : PolyDeg (fun i => P i - P b) = PolyDeg P := by
    apply le_antisymm
    · unfold PolyDeg
      exact Finset.sup_le fun i _ => hDegLe i b
    · have hPbLe : (P b).natDegree ≤ PolyDeg P :=
        Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ b)
      by_cases hEq : (P b).natDegree = PolyDeg P
      · have h0Deg : (P 0 - P b).natDegree = PolyDeg P := by
          rw [hP0, zero_sub, Polynomial.natDegree_neg, hEq]
        rw [← h0Deg]
        exact Finset.le_sup (f := fun i => (P i - P b).natDegree) (Finset.mem_univ (0 : Fin (k + 1)))
      · have hPbLt : (P b).natDegree < PolyDeg P := lt_of_le_of_ne hPbLe hEq
        have hUne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
        obtain ⟨iMax, _, hiMax⟩ :=
          Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (k + 1))) hUne
            (fun i => (P i).natDegree)
        have hMaxEq : (P iMax).natDegree = PolyDeg P := hiMax.symm
        have hSubEq : (P iMax - P b).natDegree = PolyDeg P := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hMaxEq]
        rw [← hSubEq]
        exact Finset.le_sup (f := fun i => (P i - P b).natDegree) (Finset.mem_univ iMax)
  exact ⟨b, hbj, hbDist, hjDegPos, hPolyDegEq⟩

/-! ### 3. Unweighted Any-Slot Box-Average Contract -/

/-- Wave 2 unweighted any-slot box-average inverse contract: for any rebased distinct-degree tuple
`Q` (`Q b = 0`, arbitrary target slot `j ≠ b`) and scale ratio `K ≥ 1` (`Z = K * N`,
`Y = ⌊N^(1/D)⌋₊`, `L_j = Y ^ (Q j).natDegree`), an unweighted correlation `≥ γ Z Y` implies either
`γ ≤ Z^(-c₀)` or a `q`-step box-average `L²` lower bound on `F j` with window length
`H_j ≥ c₁ γ^B L_j`. -/
def UnweightedAnySlotBoxAvgHyp : Prop :=
  ∀ (k : ℕ) (Q : Fin (k + 1) → Polynomial ℤ) (b j : Fin (k + 1)) (K : ℕ),
    1 ≤ k → 1 ≤ K → b ≠ j → Q b = 0 → Function.Injective Q → (∀ i, (Q i).eval 0 = 0) →
    (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) →
    ∃ C₁ B c₁ c₀ : ℝ, 0 < C₁ ∧ 0 < B ∧ 0 < c₁ ∧ 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let Z : ℕ := K * N
      let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg Q : ℝ))⌋₊
      let L_j : ℕ := Y ^ (Q j).natDegree
      ∀ (F : Fin (k + 1) → ℤ → ℂ) (γ : ℝ),
        0 < γ → γ ≤ 1 →
        (∀ i n, ‖F i n‖ ≤ 1) →
        (∀ i n, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F i n = 0) →
        γ * ((Z : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
            ∏ i, F i (x + (Q i).eval (y : ℤ))‖ →
        γ ≤ (Z : ℝ) ^ (-c₀) ∨
        ∃ q H_j : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
          1 ≤ H_j ∧ c₁ * γ ^ B * (L_j : ℝ) ≤ (H_j : ℝ) ∧
          c₁ * γ ^ B * (Z : ℝ) ≤
            ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_j : ℤ)) (Z : ℤ), ‖boxAvg q H_j (F j) x‖ ^ 2

/-! ### 4. Extension, Reblocking, and Quantitative Closing Helpers -/

/-- Zero-extended `ℤ`-array matching `f 0` on `[1, N]` and `f i` (`i ≠ 0`) on `[1, M]`. -/
private def extSlotL {k : ℕ} (N M : ℕ) (f : Fin (k + 1) → ℕ → ℂ) (i : Fin (k + 1)) (n : ℤ) : ℂ :=
  if i = 0 then
    if n ∈ Finset.Icc (1 : ℤ) (N : ℤ) then f 0 n.toNat else 0
  else
    if n ∈ Finset.Icc (1 : ℤ) (M : ℤ) then f i n.toNat else 0

private lemma extSlotL_supp_M {k N M : ℕ} (hNleM : N ≤ M) (f : Fin (k + 1) → ℕ → ℂ)
    (i : Fin (k + 1)) (n : ℤ) (hn : n ∉ Finset.Icc (1 : ℤ) (M : ℤ)) :
    extSlotL N M f i n = 0 := by
  unfold extSlotL
  by_cases hi0 : i = 0
  · simp only [eq_true hi0, ↓reduceIte]
    have hnN : n ∉ Finset.Icc (1 : ℤ) (N : ℤ) := fun hMem => by
      rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
      exact hn (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    simp only [eq_false hnN, ↓reduceIte]
  · simp only [eq_false hi0, eq_false hn, ↓reduceIte]

private lemma extSlotL_zero_supp {k N M : ℕ} (f : Fin (k + 1) → ℕ → ℂ)
    (n : ℤ) (hn : n ∉ Finset.Icc (1 : ℤ) (N : ℤ)) :
    extSlotL N M f 0 n = 0 := by
  unfold extSlotL
  simp only [↓reduceIte, eq_false hn]

private lemma norm_extSlotL_le_one {k N M : ℕ} (hNleM : N ≤ M) {f : Fin (k + 1) → ℕ → ℂ}
    (hf1 : ∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) (i : Fin (k + 1)) (n : ℤ) :
    ‖extSlotL N M f i n‖ ≤ 1 := by
  unfold extSlotL
  by_cases hi0 : i = 0
  · simp only [eq_true hi0, ↓reduceIte]
    by_cases hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)
    · simp only [eq_true hn, ↓reduceIte]
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 0 n.toNat (by omega) (by omega)
    · simp only [eq_false hn, ↓reduceIte, norm_zero]; exact zero_le_one
  · simp only [eq_false hi0, ↓reduceIte]
    by_cases hn : n ∈ Finset.Icc (1 : ℤ) (M : ℤ)
    · simp only [eq_true hn, ↓reduceIte]
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 i n.toNat (by omega) (by omega)
    · simp only [eq_false hn, ↓reduceIte, norm_zero]; exact zero_le_one

private lemma valid_sum_eq_extSlotL_sum {k N : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hD1 : 1 ≤ PolyDeg P) (hP0 : P 0 = 0) (hNleM : N ≤ (polyScale P * N) / 2)
    (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) :
    let M : ℕ := (polyScale P * N) / 2
    let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊
    ∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat =
      ∑ y ∈ Finset.Icc 1 Y, w y *
        ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, extSlotL N M f i (x + (P i).eval (y : ℤ)) := by
  intro M Y
  unfold polyValid
  rw [Finset.sum_filter, polyBox, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  have hIccImg : Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [hIccImg, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hPos : ∀ i, 0 < polyVal P (x, y) i
  · simp only [eq_true hPos, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hMemV : (x, y) ∈ polyValid P N :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hPos⟩
    have hValM := polyVal_mem_Icc_halfX hD1 hMemV i
    rcases Finset.mem_Icc.mp hValM with ⟨_, h2⟩
    have hValPos : 0 < (x : ℤ) + (P i).eval (y : ℤ) := hPos i
    unfold extSlotL
    by_cases hi0 : i = 0
    · subst hi0
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxN⟩
      have hxI : (x : ℤ) + (P 0).eval (y : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
        rw [hP0, Polynomial.eval_zero, add_zero]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [↓reduceIte, eq_true hxI]
      rfl
    · have hxM : (x : ℤ) + (P i).eval (y : ℤ) ∈ Finset.Icc (1 : ℤ) (M : ℤ) := by
        have hToNat : ((x : ℤ) + (P i).eval (y : ℤ)).toNat ≤ M := h2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [eq_false hi0, ↓reduceIte, eq_true hxM]
      rfl
  · simp only [eq_false hPos, ↓reduceIte]
    have hEx : ∃ i, ¬ (0 < polyVal P (x, y) i) := not_forall.mp hPos
    rcases hEx with ⟨i₀, hi₀⟩
    have hProd0 : ∏ i, extSlotL N M f i ((x : ℤ) + (P i).eval (y : ℤ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hNotM : (x : ℤ) + (P i₀).eval (y : ℤ) ∉ Finset.Icc (1 : ℤ) (M : ℤ) := by
        rw [Finset.mem_Icc]; intro h; dsimp [polyVal] at hi₀; omega
      exact extSlotL_supp_M hNleM f i₀ _ hNotM
    rw [hProd0, mul_zero]

/-- Reblocks a variable-window `H_h ≥ c' γ^B L_j` energy lower bound `≥ c' γ^B M` down to
`H₀ ≤ (c' √c' / 2) γ^(3B/2) L_j` losing at most a factor of `1/4`. -/
private lemma reblock_boxAvg_local_energy {M L_j q H₀ H_h : ℕ} {B c' γ : ℝ}
    (hH₀1 : 1 ≤ H₀) (hB : 0 < B) (hc'Pos : 0 < c') (hc'Le1 : c' ≤ 1)
    (hγPos : 0 < γ) (hγLe1 : γ ≤ 1) (hLjPos : (0 : ℝ) < (L_j : ℝ))
    (hH₀Le : (H₀ : ℝ) ≤ (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (L_j : ℝ))
    (hHLo : c' * γ ^ B * (L_j : ℝ) ≤ (H_h : ℝ))
    {F : ℤ → ℂ} (hFSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → F n = 0)
    (hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖F n‖ ≤ 1)
    (hELo : c' * γ ^ B * (M : ℝ) ≤
      ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_h : ℤ)) (M : ℤ), ‖boxAvg q H_h F x‖ ^ 2) :
    (c' / 4) * γ ^ B * (M : ℝ) ≤
      ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ), ‖boxAvg q H₀ F x‖ ^ 2 := by
  have hγB2 : γ ^ (3 * B / 2) ≤ γ ^ B :=
    Real.rpow_le_rpow_of_exponent_ge hγPos hγLe1 (by linarith)
  have hSqrtLe : Real.sqrt c' ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc'Le1
  have hα₀Le : c' * Real.sqrt c' / 2 ≤ c' := by nlinarith
  have hH₀LeH : H₀ ≤ H_h := by
    have hR : (H₀ : ℝ) ≤ (H_h : ℝ) := by
      calc
        (H₀ : ℝ) ≤ (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (L_j : ℝ) := hH₀Le
        _ ≤ c' * γ ^ B * (L_j : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hα₀Le hγB2 (by positivity) hc'Pos.le) hLjPos.le
        _ ≤ (H_h : ℝ) := hHLo
    exact_mod_cast hR
  have hReb := boxAvg_reblock_l2_le (q := q) hH₀1 hH₀LeH hFSupp hF1
  have hTailHalf : ((H₀ : ℝ) / (H_h : ℝ)) * Real.sqrt (M : ℝ) ≤
      (1 / 2) * Real.sqrt (c' * γ ^ B * (M : ℝ)) := by
    have hRatio : (H₀ : ℝ) / (H_h : ℝ) ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) := by
      have hNum : (H₀ : ℝ) ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) * (c' * γ ^ B * (L_j : ℝ)) := by
        have hPow : γ ^ (B / 2) * γ ^ B = γ ^ (3 * B / 2) := by
          rw [← Real.rpow_add hγPos]; congr 1; ring
        have hEq : (Real.sqrt c' / 2) * γ ^ (B / 2) * (c' * γ ^ B * (L_j : ℝ)) =
            (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (L_j : ℝ) := by
          rw [← hPow]; ring
        rw [hEq]; exact hH₀Le
      have hDenPos : 0 < c' * γ ^ B * (L_j : ℝ) := by positivity
      calc
        (H₀ : ℝ) / (H_h : ℝ) ≤ (H₀ : ℝ) / (c' * γ ^ B * (L_j : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg H₀) hDenPos hHLo
        _ ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) := (div_le_iff₀ hDenPos).mpr hNum
    have hSqrtProd : Real.sqrt (c' * γ ^ B * (M : ℝ)) =
        Real.sqrt c' * γ ^ (B / 2) * Real.sqrt (M : ℝ) := by
      have hB2 : B * (1 / 2 : ℝ) = B / 2 := by ring
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc'Pos.le,
        Real.sqrt_eq_rpow (γ ^ B), ← Real.rpow_mul hγPos.le, hB2]
    rw [hSqrtProd]
    have h1 := mul_le_mul_of_nonneg_right hRatio (Real.sqrt_nonneg (M : ℝ))
    linarith
  have hSqrtLo : (1 / 2) * Real.sqrt (c' * γ ^ B * (M : ℝ)) ≤
      Real.sqrt (∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ), ‖boxAvg q H₀ F x‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hELo
    linarith
  have hSq := pow_le_pow_left₀ (by positivity) hSqrtLo 2
  rw [mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hSq
  linarith

/-- Quantitative closing step (pigeonhole `q₀` → reblock to `H₀ = H / (2 q₀)` → Toeplitz Parseval):
derives the power bound on `ρ` from the local `U²` autocorrelation inequality. -/
private lemma rho_bound_of_local_u2_energy
    {N M K D H q₀ : ℕ} {B C' c' δ ρ cFinal : ℝ}
    (hM3 : 3 ≤ M) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D) (hMeq : M = K * N)
    (hH1 : 1 ≤ H) (hHleSqM : (H : ℝ) ^ 2 ≤ (M : ℝ))
    (hInvHLe : (H : ℝ)⁻¹ ≤ 2 * (K : ℝ) ^ (1 / (2 * (D : ℝ))) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))))
    (hB : 0 < B) (hC'1 : 1 ≤ C') (hc'Pos : 0 < c')
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρPos : 0 < ρ) (hρLe1 : ρ ≤ 1)
    (hq₀1 : 1 ≤ q₀)
    (hq₀Le : (q₀ : ℝ) ≤ C' * (ρ ^ 2 / (4 * (K : ℝ))) ^ (-B))
    (hcFinalPos : 0 < cFinal)
    (hcFinalLe : cFinal ≤ (1 / (2 * (4 * B + 1))) / (2 * (D : ℝ)))
    (hEnergyIneq :
      (c' / (2 * C')) * (ρ ^ 2 / (4 * (K : ℝ))) ^ (2 * B + 1) * (M : ℝ) ^ 2 ≤
        16 * (q₀ : ℝ) * (M : ℝ) ^ 2 * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ))) :
    let expDen : ℝ := 4 * B + 1
    let p : ℝ := 1 / (2 * expDen)
    let A_loc : ℝ := 224 * C' ^ 3 / c'
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
      (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
  intro expDen p A_loc
  have hM1 : 1 ≤ M := by omega
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hq₀Pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have hexpDenPos : 0 < expDen := by dsimp [expDen]; linarith
  have hpPos : 0 < p := by dsimp [p]; positivity
  have hpLe1 : p ≤ 1 := by dsimp [p, expDen]; rw [div_le_one (by linarith)]; linarith
  have hALocPos : 0 < A_loc := by dsimp [A_loc]; positivity
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    have hKGe1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hρSq : ρ ^ 2 ≤ 1 := by nlinarith only [hρPos, hρLe1]
    rw [div_le_one (by positivity)]; nlinarith only [hKGe1, hρSq]
  have hγBLe1 : γ ^ B ≤ 1 := Real.rpow_le_one hγPos.le hγLe1 hB.le
  have hγNegBPos : 0 < γ ^ (-B) := Real.rpow_pos_of_pos hγPos (-B)
  have hHDivM : (H : ℝ) / (M : ℝ) ≤ (H : ℝ)⁻¹ := by
    rw [div_le_iff₀ hMPos, inv_mul_eq_div, le_div_iff₀ hHPos]
    linarith [sq (H : ℝ)]
  -- Cancel M^2 from hEnergyIneq
  have hNoM2 :
      (c' / (2 * C')) * γ ^ (2 * B + 1) ≤
        16 * (q₀ : ℝ) * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) := by
    have h1 : (c' / (2 * C')) * γ ^ (2 * B + 1) * (M : ℝ) ^ 2 ≤
        (16 * (q₀ : ℝ) * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ))) * (M : ℝ) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hMPos)
  -- Replace q₀ by C' γ^(-B) and multiply by γ^(2 B)
  have hMul2B :
      (c' / (2 * C')) * γ ^ expDen ≤ 112 * C' ^ 2 * (δ + (H : ℝ)⁻¹) := by
    have hSub :
        16 * (q₀ : ℝ) * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) ≤
          16 * (C' * γ ^ (-B)) * (δ + 3 * (H : ℝ)⁻¹ + 4 * (C' * γ ^ (-B)) * (H : ℝ)⁻¹) := by
      have hInner :
          δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ) ≤
            δ + 3 * (H : ℝ)⁻¹ + 4 * (C' * γ ^ (-B)) * (H : ℝ)⁻¹ := by
        have h1 : 3 * (H : ℝ) / (M : ℝ) ≤ 3 * (H : ℝ)⁻¹ := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hHDivM (by norm_num)
        have h2 : 4 * (q₀ : ℝ) / (H : ℝ) ≤ 4 * (C' * γ ^ (-B)) * (H : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq₀Le (by norm_num))
            (inv_nonneg.mpr hHPos.le)
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq₀Le (by norm_num)) hInner
        (by positivity) (by positivity)
    have hComb := hNoM2.trans hSub
    have hMul := mul_le_mul_of_nonneg_left hComb (Real.rpow_nonneg hγPos.le (2 * B))
    have hLHS :
        γ ^ (2 * B) * ((c' / (2 * C')) * γ ^ (2 * B + 1)) = (c' / (2 * C')) * γ ^ expDen := by
      have hPow : γ ^ (2 * B) * γ ^ (2 * B + 1) = γ ^ expDen := by
        rw [← Real.rpow_add hγPos]; congr 1; dsimp [expDen]; ring
      rw [← hPow]; ring
    have hPow1 : γ ^ (2 * B) * γ ^ (-B) = γ ^ B := by
      rw [← Real.rpow_add hγPos]; congr 1; ring
    have hPow2 : γ ^ (2 * B) * (γ ^ (-B) * γ ^ (-B)) = 1 := by
      rw [← Real.rpow_add hγPos, ← Real.rpow_add hγPos]
      have h0 : 2 * B + (-B + -B) = 0 := by ring
      rw [h0, Real.rpow_zero]
    have hRHS :
        γ ^ (2 * B) * (16 * (C' * γ ^ (-B)) * (δ + 3 * (H : ℝ)⁻¹ + 4 * (C' * γ ^ (-B)) * (H : ℝ)⁻¹)) ≤
          112 * C' ^ 2 * (δ + (H : ℝ)⁻¹) := by
      have hExp :
          γ ^ (2 * B) * (16 * (C' * γ ^ (-B)) * (δ + 3 * (H : ℝ)⁻¹ + 4 * (C' * γ ^ (-B)) * (H : ℝ)⁻¹)) =
            16 * C' * (γ ^ (2 * B) * γ ^ (-B)) * (δ + 3 * (H : ℝ)⁻¹) +
              64 * C' ^ 2 * (γ ^ (2 * B) * (γ ^ (-B) * γ ^ (-B))) * (H : ℝ)⁻¹ := by ring
      rw [hExp, hPow1, hPow2, mul_one]
      have hC'Sq : C' ≤ C' ^ 2 := by nlinarith only [hC'1]
      have hT1 : 16 * C' * γ ^ B * (δ + 3 * (H : ℝ)⁻¹) ≤ 48 * C' ^ 2 * (δ + (H : ℝ)⁻¹) := by
        have h1 : 16 * C' * γ ^ B ≤ 16 * C' ^ 2 := by nlinarith only [hC'1, hC'Sq, hγBLe1]
        have h2 : δ + 3 * (H : ℝ)⁻¹ ≤ 3 * (δ + (H : ℝ)⁻¹) := by linarith only [hδ0]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith only [h3]
      have hT2 : 64 * C' ^ 2 * (H : ℝ)⁻¹ ≤ 64 * C' ^ 2 * (δ + (H : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (by linarith only [hδ0]) (by positivity)
      linarith only [hT1, hT2]
    linarith only [hLHS, hRHS, hMul]
  have hγPow : γ ^ expDen ≤ A_loc * (δ + (H : ℝ)⁻¹) := by
    have hPos : 0 < 2 * C' / c' := by positivity
    have h1 := mul_le_mul_of_nonneg_left hMul2B hPos.le
    have hCancel : (2 * C' / c') * ((c' / (2 * C')) * γ ^ expDen) = γ ^ expDen := by
      field_simp [hc'Pos.ne', (show C' ≠ 0 by linarith)]
    have hRHS : (2 * C' / c') * (112 * C' ^ 2 * (δ + (H : ℝ)⁻¹)) = A_loc * (δ + (H : ℝ)⁻¹) := by
      dsimp [A_loc]; field_simp [hc'Pos.ne']; ring
    linarith
  have hγBd : γ ≤ A_loc ^ (2 * p) * (δ + (H : ℝ)⁻¹) ^ (2 * p) := by
    have h2p : 0 ≤ 2 * p := by positivity
    have h1 := Real.rpow_le_rpow (by positivity) hγPow h2p
    rw [← Real.rpow_mul hγPos.le, Real.mul_rpow hALocPos.le (by positivity)] at h1
    have hE1 : expDen * (2 * p) = 1 := by dsimp [p]; field_simp [hexpDenPos.ne']
    rwa [hE1, Real.rpow_one] at h1
  have hρSq : ρ ^ 2 ≤ (4 * (K : ℝ) * A_loc ^ (2 * p)) * (δ + (H : ℝ)⁻¹) ^ (2 * p) := by
    have h1 := mul_le_mul_of_nonneg_left hγBd (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
    dsimp [γ] at h1
    have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
    linarith
  have hρRaw : ρ ≤ Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (δ + (H : ℝ)⁻¹) ^ p := by
    have hRoot := Real.sqrt_le_sqrt hρSq
    rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hRoot
    have hS1 : Real.sqrt (A_loc ^ (2 * p)) = A_loc ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hALocPos.le]; congr 1; ring
    have hS2 : Real.sqrt ((δ + (H : ℝ)⁻¹) ^ (2 * p)) = (δ + (H : ℝ)⁻¹) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rwa [hS1, hS2] at hRoot
  -- Bound (δ + H⁻¹)^p
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith)
  have hcFinalLeP : cFinal ≤ p := by
    have h2D : (1 : ℝ) ≤ 2 * (D : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      linarith
    exact hcFinalLe.trans (div_le_self hpPos.le h2D)
  have hInvHP : ((H : ℝ)⁻¹) ^ p ≤
      (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p * (Real.log (M : ℝ)) ^ (-cFinal) := by
    have h1 := Real.rpow_le_rpow (inv_nonneg.mpr hHPos.le) hInvHLe hpPos.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMPos.le] at h1
    have hExp : -(1 / (2 * (D : ℝ))) * p = -(p / (2 * (D : ℝ))) := by ring
    rw [hExp] at h1
    have hPowToLog : (M : ℝ) ^ (-(p / (2 * (D : ℝ)))) ≤ (Real.log (M : ℝ)) ^ (-cFinal) := by
      calc
        (M : ℝ) ^ (-(p / (2 * (D : ℝ)))) ≤ (M : ℝ) ^ (-cFinal) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hcFinalLe)
        _ ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hLogLeM (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hPowToLog (by positivity))
  have hδP : δ ^ p ≤ δ ^ cFinal := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hcFinalLeP
  have hSumP :
      (δ + (H : ℝ)⁻¹) ^ p ≤
        (2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
          (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
    have hSub := rpow_add_le_two_mul hδ0.le (inv_nonneg.mpr hHPos.le) hpPos hpLe1
    have hC1 : (0 : ℝ) ≤ (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p := by positivity
    have h1 : δ ^ p + ((H : ℝ)⁻¹) ^ p ≤
        (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p) * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
      have hA : δ ^ p ≤ (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p) * δ ^ cFinal := by
        calc
          δ ^ p ≤ 1 * δ ^ cFinal := by linarith
          _ ≤ (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p) * δ ^ cFinal :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ0.le _)
      have hB' : ((H : ℝ)⁻¹) ^ p ≤
          (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p) * (Real.log (M : ℝ)) ^ (-cFinal) := by
        exact hInvHP.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      linarith
    calc
      (δ + (H : ℝ)⁻¹) ^ p ≤ 2 * (δ ^ p + ((H : ℝ)⁻¹) ^ p) := hSub
      _ ≤ 2 * ((1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p) *
            (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
            (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by ring
  calc
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (δ + (H : ℝ)⁻¹) ^ p := hρRaw
    _ ≤ Real.sqrt (4 * (K : ℝ)) * A_loc ^ p *
          ((2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
            (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal))) :=
        mul_le_mul_of_nonneg_left hSumP (by positivity)
    _ = Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
          (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by ring

private lemma rho_bound_branch2 {M K D H : ℕ} {B C' ρ δ cFinal : ℝ}
    (hM3 : 3 ≤ M) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D) (hH1 : 1 ≤ H)
    (hB : 0 < B) (hC'1 : 1 ≤ C') (hδ0 : 0 < δ) (hρPos : 0 < ρ)
    (hcFinalPos : 0 < cFinal) (hcFinalLe : cFinal ≤ 1 / (6 * B * (D : ℝ)))
    (hInvHLe : (H : ℝ)⁻¹ ≤ 2 * (K : ℝ) ^ (1 / (2 * (D : ℝ))) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))))
    (hBranch2 : (H : ℝ) < 2 * C' * (ρ ^ 2 / (4 * (K : ℝ))) ^ (-B)) :
    let K_pow : ℝ := (K : ℝ) ^ (1 / (2 * (D : ℝ)))
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * (4 * C' * K_pow) ^ (1 / (2 * B)) *
      (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
  intro K_pow
  have hM1 : 1 ≤ M := by omega
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγB : γ ^ B ≤ 2 * C' * (H : ℝ)⁻¹ := by
    have h1 : γ ^ B * (H : ℝ) < 2 * C' := by
      have h2 := mul_lt_mul_of_pos_left hBranch2 (Real.rpow_pos_of_pos hγPos B)
      have hCancel : γ ^ B * (2 * C' * γ ^ (-B)) = 2 * C' := by
        rw [mul_left_comm, ← Real.rpow_add hγPos, add_neg_cancel, Real.rpow_zero, mul_one]
      linarith only [h2, hCancel]
    have h2 := (lt_div_iff₀ hHPos).mpr h1
    rw [div_eq_mul_inv] at h2
    exact h2.le
  have hγB2 : γ ^ B ≤ (4 * C' * K_pow) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
    calc
      γ ^ B ≤ 2 * C' * (H : ℝ)⁻¹ := hγB
      _ ≤ 2 * C' * (2 * K_pow * (M : ℝ) ^ (-(1 / (2 * (D : ℝ))))) :=
        mul_le_mul_of_nonneg_left hInvHLe (by positivity)
      _ = (4 * C' * K_pow) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by ring
  have hγLe : γ ≤ (4 * C' * K_pow) ^ (1 / B) * (M : ℝ) ^ (-(1 / (2 * B * (D : ℝ)))) := by
    have h1 := Real.rpow_le_rpow (by positivity) hγB2 (show 0 ≤ 1 / B by positivity)
    rw [← Real.rpow_mul hγPos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hMPos.le] at h1
    have hE1 : B * (1 / B) = 1 := by field_simp [hB.ne']
    have hE2 : -(1 / (2 * (D : ℝ))) * (1 / B) = -(1 / (2 * B * (D : ℝ))) := by
      field_simp [hB.ne', hDPos.ne']
    rwa [hE1, Real.rpow_one, hE2] at h1
  have hρSq : ρ ^ 2 ≤ (4 * (K : ℝ) * (4 * C' * K_pow) ^ (1 / B)) *
      (M : ℝ) ^ (-(1 / (2 * B * (D : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_left hγLe (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
    dsimp [γ] at h1
    have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
    linarith only [h1, hCancel]
  have hρ2 : ρ ≤ Real.sqrt (4 * (K : ℝ)) * (4 * C' * K_pow) ^ (1 / (2 * B)) *
      (M : ℝ) ^ (-(1 / (4 * B * (D : ℝ)))) := by
    have hRoot := Real.sqrt_le_sqrt hρSq
    rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((4 * C' * K_pow) ^ (1 / B)), ← Real.rpow_mul (by positivity),
      Real.sqrt_eq_rpow ((M : ℝ) ^ (-(1 / (2 * B * (D : ℝ))))), ← Real.rpow_mul hMPos.le] at hRoot
    have hE1 : 1 / B * (1 / 2 : ℝ) = 1 / (2 * B) := by ring
    have hE2 : -(1 / (2 * B * (D : ℝ))) * (1 / 2 : ℝ) = -(1 / (4 * B * (D : ℝ))) := by ring
    rwa [hE1, hE2] at hRoot
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith only)
  have hcLe2 : cFinal ≤ 1 / (4 * B * (D : ℝ)) := by
    have h2 : 1 / (6 * B * (D : ℝ)) ≤ 1 / (4 * B * (D : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hB, hDPos])
    exact hcFinalLe.trans h2
  have hLog : (M : ℝ) ^ (-(1 / (4 * B * (D : ℝ)))) ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hcLe2)).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith only [hLogGe1]) hLogLeM (by linarith only [hcFinalPos]))
  have hδTerm : 0 ≤ δ ^ cFinal := Real.rpow_nonneg hδ0.le _
  exact hρ2.trans (mul_le_mul_of_nonneg_left (by linarith only [hLog, hδTerm]) (by positivity))

private lemma rho_bound_branch3 {M K D H Y : ℕ} {B α₀ ρ δ cFinal : ℝ}
    (hM3 : 3 ≤ M) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y)
    (hB : 0 < B) (hα₀Pos : 0 < α₀) (hδ0 : 0 < δ) (hρPos : 0 < ρ)
    (hcFinalPos : 0 < cFinal) (hcFinalLe : cFinal ≤ 1 / (6 * B * (D : ℝ)))
    (hHDivYLe : (H : ℝ) / (Y : ℝ) ≤ 2 * (K : ℝ) ^ (1 / (2 * (D : ℝ))) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))))
    (hBranch3 : α₀ * (ρ ^ 2 / (4 * (K : ℝ))) ^ (3 * B / 2) * (Y : ℝ) < (H : ℝ)) :
    let K_pow : ℝ := (K : ℝ) ^ (1 / (2 * (D : ℝ)))
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * ((2 / α₀) * K_pow) ^ (1 / (3 * B)) *
      (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
  intro K_pow
  have hM1 : 1 ≤ M := by omega
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγ3B : γ ^ (3 * B / 2) ≤ ((2 / α₀) * K_pow) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
    have h1 : γ ^ (3 * B / 2) < (1 / α₀) * ((H : ℝ) / (Y : ℝ)) := by
      have hA : α₀ * (γ ^ (3 * B / 2) * (Y : ℝ)) < (H : ℝ) := by linarith only [hBranch3]
      have hB' : γ ^ (3 * B / 2) * (Y : ℝ) < (H : ℝ) / α₀ := (lt_div_iff₀' hα₀Pos).mpr hA
      have hC' := (lt_div_iff₀ hYPos).mpr hB'
      calc
        γ ^ (3 * B / 2) < (H : ℝ) / α₀ / (Y : ℝ) := hC'
        _ = (1 / α₀) * ((H : ℝ) / (Y : ℝ)) := by field_simp [hα₀Pos.ne', hYPos.ne']
    calc
      γ ^ (3 * B / 2) ≤ (1 / α₀) * ((H : ℝ) / (Y : ℝ)) := h1.le
      _ ≤ (1 / α₀) * (2 * K_pow * (M : ℝ) ^ (-(1 / (2 * (D : ℝ))))) :=
        mul_le_mul_of_nonneg_left hHDivYLe (by positivity)
      _ = ((2 / α₀) * K_pow) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by ring
  have hγLe : γ ≤ ((2 / α₀) * K_pow) ^ (2 / (3 * B)) * (M : ℝ) ^ (-(1 / (3 * B * (D : ℝ)))) := by
    have h1 := Real.rpow_le_rpow (by positivity) hγ3B (show 0 ≤ 2 / (3 * B) by positivity)
    rw [← Real.rpow_mul hγPos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hMPos.le] at h1
    have hE1 : 3 * B / 2 * (2 / (3 * B)) = 1 := by field_simp [hB.ne']
    have hE2 : -(1 / (2 * (D : ℝ))) * (2 / (3 * B)) = -(1 / (3 * B * (D : ℝ))) := by
      field_simp [hB.ne', hDPos.ne']
    rwa [hE1, Real.rpow_one, hE2] at h1
  have hρSq : ρ ^ 2 ≤ (4 * (K : ℝ) * ((2 / α₀) * K_pow) ^ (2 / (3 * B))) *
      (M : ℝ) ^ (-(1 / (3 * B * (D : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_left hγLe (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
    dsimp [γ] at h1
    have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
    linarith only [h1, hCancel]
  have hρ3 : ρ ≤ Real.sqrt (4 * (K : ℝ)) * ((2 / α₀) * K_pow) ^ (1 / (3 * B)) *
      (M : ℝ) ^ (-(1 / (6 * B * (D : ℝ)))) := by
    have hRoot := Real.sqrt_le_sqrt hρSq
    rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (((2 / α₀) * K_pow) ^ (2 / (3 * B))), ← Real.rpow_mul (by positivity),
      Real.sqrt_eq_rpow ((M : ℝ) ^ (-(1 / (3 * B * (D : ℝ))))), ← Real.rpow_mul hMPos.le] at hRoot
    have hE1 : 2 / (3 * B) * (1 / 2 : ℝ) = 1 / (3 * B) := by ring
    have hE2 : -(1 / (3 * B * (D : ℝ))) * (1 / 2 : ℝ) = -(1 / (6 * B * (D : ℝ))) := by ring
    rwa [hE1, hE2] at hRoot
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith only)
  have hLog : (M : ℝ) ^ (-(1 / (6 * B * (D : ℝ)))) ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hcFinalLe)).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith only [hLogGe1]) hLogLeM (by linarith only [hcFinalPos]))
  have hδTerm : 0 ≤ δ ^ cFinal := Real.rpow_nonneg hδ0.le _
  exact hρ3.trans (mul_le_mul_of_nonneg_left (by linarith only [hLog, hδTerm]) (by positivity))

private lemma rho_bound_branch4
    {N M K D H Y L_j : ℕ} {B C' c' δ ρ cFinal : ℝ}
    (hM3 : 3 ≤ M) (hNleM : N ≤ M) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D) (hMeq : M = K * N)
    (hH1 : 1 ≤ H) (hHleM : H ≤ M) (hYLeLj : Y ≤ L_j) (hLjPos : (0 : ℝ) < (L_j : ℝ))
    (hHleSqM : (H : ℝ) ^ 2 ≤ (M : ℝ))
    (hInvHLe : (H : ℝ)⁻¹ ≤ 2 * (K : ℝ) ^ (1 / (2 * (D : ℝ))) * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))))
    (hB : 0 < B) (hC'1 : 1 ≤ C') (hc'Pos : 0 < c') (hc'Le1 : c' ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρPos : 0 < ρ) (hρLe1 : ρ ≤ 1)
    (hcFinalPos : 0 < cFinal) (hcFinalLe : cFinal ≤ (1 / (2 * (4 * B + 1))) / (2 * (D : ℝ)))
    (hHge2Q : 2 * C' * (ρ ^ 2 / (4 * (K : ℝ))) ^ (-B) ≤ (H : ℝ))
    (hHleReb : (H : ℝ) ≤ (c' * Real.sqrt c' / 2) * (ρ ^ 2 / (4 * (K : ℝ))) ^ (3 * B / 2) * (Y : ℝ))
    {L_tr : ℕ} (hLtrM : L_tr ≤ M) {fj : ℕ → ℂ}
    (hfj1 : ∀ n : ℕ, 0 < n → n ≤ M → ‖fj n‖ ≤ 1)
    (hLoc : ∀ α : ℝ,
      ∑ v ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, fj (v + h) * eC (α * ((v + h : ℕ) : ℝ))‖ ≤
        δ * (H : ℝ) * (M : ℝ))
    {GoodH : Finset ℤ} (hGoodSub : GoodH ⊆ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1))
    (hGoodCard : ρ ^ 2 * (N : ℝ) / 2 ≤ (GoodH.card : ℝ))
    (hGoodPair : ∀ h ∈ GoodH,
      ∃ q : ℕ, q ∈ Finset.Icc 1 ⌊C' * (ρ ^ 2 / (4 * (K : ℝ))) ^ (-B)⌋₊ ∧
        ∃ H_h : ℕ, 1 ≤ H_h ∧ c' * (ρ ^ 2 / (4 * (K : ℝ))) ^ B * (L_j : ℝ) ≤ (H_h : ℝ) ∧
          c' * (ρ ^ 2 / (4 * (K : ℝ))) ^ B * (M : ℝ) ≤
            ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_h : ℤ)) (M : ℤ),
              ‖boxAvg q H_h
                (fun n => (if n ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then fj n.toNat else 0) *
                  star (if n + h ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then fj (n + h).toNat else 0)) x‖ ^ 2) :
    let expDen : ℝ := 4 * B + 1
    let p : ℝ := 1 / (2 * expDen)
    let A_loc : ℝ := 224 * C' ^ 3 / c'
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (2 * (1 + (2 * (K : ℝ) ^ (1 / (2 * (D : ℝ)))) ^ p)) *
      (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
  intro expDen p A_loc
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    have hKGe1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hρSq : ρ ^ 2 ≤ 1 := by nlinarith only [hρPos, hρLe1]
    rw [div_le_one (by positivity)]; nlinarith only [hKGe1, hρSq]
  let Q_max : ℕ := ⌊C' * γ ^ (-B)⌋₊
  have hγNegB1 : 1 ≤ γ ^ (-B) := by
    rw [Real.rpow_neg hγPos.le, one_le_inv₀ (Real.rpow_pos_of_pos hγPos B)]
    exact Real.rpow_le_one hγPos.le hγLe1 hB.le
  have hQ1 : 1 ≤ Q_max := Nat.le_floor (by rw [Nat.cast_one]; nlinarith only [hC'1, hγNegB1])
  have hQPos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hQLe : (Q_max : ℝ) ≤ C' * γ ^ (-B) := Nat.floor_le (by positivity)
  let uj : ℤ → ℂ := fun n => if n ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then fj n.toNat else 0
  have hujSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → uj n = 0 := fun n hn => by
    dsimp only [uj]
    have hNotL : n ∉ Finset.Icc (1 : ℤ) (L_tr : ℤ) := fun hMem => by
      rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
      exact hn (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    simp only [hNotL, ↓reduceIte]
  have huj1 : ∀ n : ℤ, ‖uj n‖ ≤ 1 := fun n => by
    dsimp only [uj]
    split_ifs with hn
    · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hfj1 n.toNat (by omega) (by omega)
    · rw [norm_zero]; exact zero_le_one
  choose qOf hqMem hHOf using hGoodPair
  let fib (q : ℕ) : Finset ℤ := GoodH.filter (fun h => ∃ hh : h ∈ GoodH, qOf h hh = q)
  have hCover : GoodH ⊆ (Finset.Icc 1 Q_max).biUnion fib := by
    intro h hh
    rw [Finset.mem_biUnion]
    exact ⟨qOf h hh, hqMem h hh, Finset.mem_filter.mpr ⟨hh, hh, rfl⟩⟩
  have hQne : (Finset.Icc 1 Q_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩⟩
  obtain ⟨q₀, hq₀Mem, hq₀Max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 Q_max) (fun q => (fib q).card) hQne
  have hFibCard : (GoodH.card : ℝ) ≤ (Q_max : ℝ) * ((fib q₀).card : ℝ) := by
    have hNat : GoodH.card ≤ Q_max * (fib q₀).card := by
      calc
        GoodH.card ≤ ((Finset.Icc 1 Q_max).biUnion fib).card := Finset.card_le_card hCover
        _ ≤ ∑ q ∈ Finset.Icc 1 Q_max, (fib q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Finset.Icc 1 Q_max, (fib q₀).card := Finset.sum_le_sum fun q hq => hq₀Max q hq
        _ = Q_max * (fib q₀).card := by
          have hC : (Finset.Icc 1 Q_max).card = Q_max := by rw [Nat.card_Icc]; omega
          simp [hC]
    exact_mod_cast hNat
  have hq₀1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq₀Mem).1
  have hq₀Q : q₀ ≤ Q_max := (Finset.mem_Icc.mp hq₀Mem).2
  have hq₀Le : (q₀ : ℝ) ≤ C' * γ ^ (-B) := (by exact_mod_cast hq₀Q : (q₀ : ℝ) ≤ (Q_max : ℝ)).trans hQLe
  let H₀ : ℕ := H / (2 * q₀)
  have h2q₀LeH : 2 * q₀ ≤ H := by
    have hR : (2 * (q₀ : ℝ)) ≤ (H : ℝ) := by linarith only [hq₀Le, hHge2Q]
    have hCast : ((2 * q₀ : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; exact hR
    exact_mod_cast hCast
  have hH₀1 : 1 ≤ H₀ := Nat.div_pos h2q₀LeH (by omega)
  have hLqLeH : 2 * q₀ * H₀ ≤ H := Nat.mul_div_le H (2 * q₀)
  have hTail : H - 2 * q₀ * H₀ < 2 * q₀ := by
    have hMod : H % (2 * q₀) < 2 * q₀ := Nat.mod_lt H (by omega)
    have hDiv := Nat.div_add_mod H (2 * q₀)
    dsimp [H₀]; omega
  have hH₀LeReb : (H₀ : ℝ) ≤ (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (L_j : ℝ) := by
    have hH₀LeH : (H₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.div_le_self H (2 * q₀)
    have hYLj : (Y : ℝ) ≤ (L_j : ℝ) := by exact_mod_cast hYLeLj
    exact hH₀LeH.trans (hHleReb.trans (mul_le_mul_of_nonneg_left hYLj (by positivity)))
  have hFibEnergy : ∀ h ∈ fib q₀,
      (c' / 4) * γ ^ B * (M : ℝ) ≤
        ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
          ‖boxAvg q₀ H₀ (fun n => uj n * star (uj (n + h))) x‖ ^ 2 := by
    intro h hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨hhG, hqEq⟩
    rcases hHOf h hhG with ⟨H_h, _, hHhLo, hELo⟩
    rw [hqEq] at hELo
    have hFSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → uj n * star (uj (n + h)) = 0 :=
      fun n hn => by rw [hujSupp n hn, zero_mul]
    have hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖uj n * star (uj (n + h))‖ ≤ 1 := fun n _ => by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (huj1 n) (huj1 (n + h)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact reblock_boxAvg_local_energy hH₀1 hB hc'Pos hc'Le1 hγPos hγLe1 hLjPos
      hH₀LeReb hHhLo hFSupp hF1 hELo
  have hUpperEnergy := sum_boxAvg_diff_l2_le_of_local_u2 hLtrM hHleM hq₀1 hH₀1 hLqLeH hTail hδ0.le
    hfj1 hLoc
  have hFibSub : fib q₀ ⊆ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1) := by
    intro h hh
    have hhN := hGoodSub (Finset.mem_filter.mp hh).1
    rcases Finset.mem_Icc.mp hhN with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hGoodM : 2 * γ * (M : ℝ) ≤ (GoodH.card : ℝ) := by
    have hEq : 2 * γ * (M : ℝ) = ρ ^ 2 * (N : ℝ) / 2 := by
      dsimp [γ]; rw [hMeq]; push_cast; field_simp [hKPos.ne']; ring
    rw [hEq]; exact hGoodCard
  have hFibLo : (2 * γ * (M : ℝ)) / (C' * γ ^ (-B)) ≤ ((fib q₀).card : ℝ) := by
    calc
      (2 * γ * (M : ℝ)) / (C' * γ ^ (-B))
          ≤ (GoodH.card : ℝ) / (Q_max : ℝ) := by
            have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * γ * (M : ℝ) by positivity) hQPos hQLe
            exact h1.trans (div_le_div_of_nonneg_right hGoodM hQPos.le)
      _ ≤ ((fib q₀).card : ℝ) := (div_le_iff₀ hQPos).mpr (by linarith only [hFibCard])
  have hLowerEnergy :
      (c' / (2 * C')) * γ ^ (2 * B + 1) * (M : ℝ) ^ 2 ≤
        16 * (q₀ : ℝ) * (M : ℝ) ^ 2 * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) := by
    have hFibSum :
        ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) ≤
          16 * (q₀ : ℝ) * (M : ℝ) ^ 2 * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) := by
      calc
        ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ))
            = ∑ _h ∈ fib q₀, ((c' / 4) * γ ^ B * (M : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ fib q₀, ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
              ‖boxAvg q₀ H₀ (fun n => uj n * star (uj (n + h))) x‖ ^ 2 :=
              Finset.sum_le_sum hFibEnergy
        _ ≤ ∑ h ∈ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1),
              ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
                ‖boxAvg q₀ H₀ (fun n => uj n * star (uj (n + h))) x‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hFibSub
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ _ := hUpperEnergy
    have hLHS :
        (c' / (2 * C')) * γ ^ (2 * B + 1) * (M : ℝ) ^ 2 ≤
          ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hFibLo (show 0 ≤ (c' / 4) * γ ^ B * (M : ℝ) by positivity)
      have hPow : γ * (γ ^ (-B))⁻¹ * γ ^ B = γ ^ (2 * B + 1) := by
        calc
          γ * (γ ^ (-B))⁻¹ * γ ^ B = γ ^ (1 : ℝ) * γ ^ B * γ ^ B := by
            rw [Real.rpow_one, ← Real.rpow_neg hγPos.le, neg_neg]
          _ = γ ^ (1 + B + B) := by rw [← Real.rpow_add hγPos, ← Real.rpow_add hγPos]
          _ = γ ^ (2 * B + 1) := by congr 1; ring
      have hEq :
          ((2 * γ * (M : ℝ)) / (C' * γ ^ (-B))) * ((c' / 4) * γ ^ B * (M : ℝ)) =
            (c' / (2 * C')) * γ ^ (2 * B + 1) * (M : ℝ) ^ 2 := by
        rw [← hPow]
        have hC'Ne : C' ≠ 0 := by linarith only [hC'1]
        have hγNe : γ ^ (-B) ≠ 0 := (Real.rpow_pos_of_pos hγPos (-B)).ne'
        field_simp [hC'Ne, hγNe]; ring
      rwa [hEq] at h1
    exact hLHS.trans hFibSum
  exact rho_bound_of_local_u2_energy hM3 hK1 hD1 hMeq hH1 hHleSqM hInvHLe
    hB hC'1 hc'Pos hδ0 hδ1 hρPos hρLe1 hq₀1 hq₀Le hcFinalPos hcFinalLe hLowerEnergy

/-! ### 5. Per-Slot Wave 2 Reduction and Main Theorem (`→ PeluseLocalU2Hyp`) -/

private lemma peluseLocalU2_for_j_of_unweightedBoxAvg
    (hBox : UnweightedAnySlotBoxAvgHyp)
    {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ)
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P) (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hG : DistinctDegCond P) (j : Fin (k + 1)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let M : ℕ := (polyScale P * N) / 2
      let H : ℕ := ⌊(N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ)))⌋₊
      ∀ (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) (δ : ℝ),
        0 < δ → δ ≤ 1 →
        (∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
        (∀ α : ℝ,
          ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f j (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
            δ * (H : ℝ) * (M : ℝ)) →
        ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
          ((polyBox P N).card : ℝ) * C * (δ ^ c + (Real.log (M : ℝ)) ^ (-c)) := by
  have hD1 : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  let D : ℕ := PolyDeg P
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨b, hbj, hbDist, hjDegPos, hDegQ⟩ :=
    exists_distinctDeg_base_ne_any hk hP0 hInj hEval0 hG j
  let Q : Fin (k + 1) → Polynomial ℤ := fun i => P i - P b
  let K : ℕ := polyScale P / 2
  have hScale16 : 16 ≤ polyScale P := polyScale_ge_16 P
  have hK8 : 8 ≤ K := by dsimp [K]; omega
  have hK1 : 1 ≤ K := by omega
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hEven : 2 * K = polyScale P := by
    have h1 := two_mul_half_polyScale_mul P 1
    simp only [mul_one] at h1
    exact h1
  have hMQ : ∀ N : ℕ, (polyScale P * N) / 2 = K * N := fun N => by
    have h1 : polyScale P * N = 2 * (K * N) := by rw [← hEven]; ring
    rw [h1, Nat.mul_div_right _ (by norm_num)]
  have hQb : Q b = 0 := sub_self _
  have hQInj : Function.Injective Q := fun i₁ i₂ hEq => hInj (sub_left_inj.mp hEq)
  have hQEval0 : ∀ i, (Q i).eval 0 = 0 := fun i => by
    dsimp [Q]; rw [Polynomial.eval_sub, hEval0 i, hEval0 b, sub_self]
  obtain ⟨C₁, B, c₁, c₀, hC₁, hB, hc₁, hc₀, N₀, hUnw⟩ :=
    hBox k Q b j K hk hK1 hbj hQb hQInj hQEval0 hbDist
  let C' : ℝ := max C₁ 1
  let c' : ℝ := min c₁ 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'Ge : C₁ ≤ C' := le_max_left _ _
  have hc'Pos : 0 < c' := lt_min hc₁ zero_lt_one
  have hc'Le1 : c' ≤ 1 := min_le_right _ _
  have hc'Le : c' ≤ c₁ := min_le_left _ _
  let α₀ : ℝ := c' * Real.sqrt c' / 2
  have hα₀Pos : 0 < α₀ := by dsimp [α₀]; positivity
  let expDen : ℝ := 4 * B + 1
  let p : ℝ := 1 / (2 * expDen)
  let A_loc : ℝ := 224 * C' ^ 3 / c'
  let K_pow : ℝ := (K : ℝ) ^ (1 / (2 * (D : ℝ)))
  have hKpowPos : 0 < K_pow := by dsimp [K_pow]; positivity
  let cFinal : ℝ := min (min (c₀ / 2) (1 / (6 * B * (D : ℝ)))) (p / (2 * (D : ℝ)))
  have hcFinalPos : 0 < cFinal := by dsimp [cFinal, p, expDen]; positivity
  let C_b1 : ℝ := Real.sqrt (4 * (K : ℝ))
  let C_b2 : ℝ := Real.sqrt (4 * (K : ℝ)) * (4 * C' * K_pow) ^ (1 / (2 * B))
  let C_b3 : ℝ := Real.sqrt (4 * (K : ℝ)) * ((2 / α₀) * K_pow) ^ (1 / (3 * B))
  let C_b4 : ℝ := Real.sqrt (4 * (K : ℝ)) * A_loc ^ p * (2 * (1 + (2 * K_pow) ^ p))
  let CFinal : ℝ := max (max C_b1 C_b2) (max C_b3 (max C_b4 1))
  have hCFinalPos : 0 < CFinal :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨CFinal, cFinal, hCFinalPos, hcFinalPos, max N₀ 3, ?_⟩
  intro N hN M H f w δ hδ0 hδ1 hf1 hw1 hLoc
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hMeq : M = K * N := hMQ N
  have hM3 : 3 ≤ M := by rw [hMeq]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have hNleM : N ≤ M := by rw [hMeq]; nlinarith
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hY1 : 1 ≤ Y := Nat.le_floor (Real.one_le_rpow hNge1R (by positivity))
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hH1 : 1 ≤ H := Nat.le_floor (Real.one_le_rpow hNge1R (by positivity))
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHleN : H ≤ N := by
    have hR : (H : ℝ) ≤ (N : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      have hExpLe : 1 / (2 * (D : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hNge1R hExpLe).trans_eq (Real.rpow_one _)
    exact_mod_cast hR
  have hHleM : H ≤ M := hHleN.trans hNleM
  have hHleSqM : (H : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hHleHalf : (H : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (H : ℝ) ≤ (N : ℝ) ^ (1 / (2 * (D : ℝ))) := Nat.floor_le (by positivity)
      have h2 : (N : ℝ) ^ (1 / (2 * (D : ℝ))) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hNge1R ?_
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hNPos.le (by exact_mod_cast hNleM) (by norm_num)
      exact h1.trans (h2.trans h3)
    have hSq := pow_le_pow_left₀ hHPos.le hHleHalf 2
    rw [← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hMPos.le] at hSq
    have hOne : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rwa [hOne, Real.rpow_one] at hSq
  have hNpowEq : (N : ℝ) ^ (-(1 / (2 * (D : ℝ)))) = K_pow * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
    have hNM : (N : ℝ) = (K : ℝ)⁻¹ * (M : ℝ) := by
      have hCast : (M : ℝ) = (K : ℝ) * (N : ℝ) := by exact_mod_cast hMeq
      field_simp [hKPos.ne']; linarith
    rw [hNM, Real.mul_rpow (inv_nonneg.mpr hKPos.le) hMPos.le,
      ← Real.rpow_neg_one (K : ℝ), ← Real.rpow_mul hKPos.le]
    dsimp [K_pow]; congr 2; ring
  have hInvHLe : (H : ℝ)⁻¹ ≤ 2 * K_pow * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
    have hLt : (N : ℝ) ^ (1 / (2 * (D : ℝ))) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2H : (N : ℝ) ^ (1 / (2 * (D : ℝ))) ≤ 2 * (H : ℝ) := by
      have h1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      linarith
    have hInv : (2 * (H : ℝ))⁻¹ ≤ ((N : ℝ) ^ (1 / (2 * (D : ℝ))))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hNPos _) h2H
    rw [← Real.rpow_neg hNPos.le, hNpowEq] at hInv
    have hMul := mul_le_mul_of_nonneg_left hInv (show (0 : ℝ) ≤ 2 by norm_num)
    have hCancel : 2 * (2 * (H : ℝ))⁻¹ = (H : ℝ)⁻¹ := by field_simp [hHPos.ne']
    linarith
  have hHDivYLe : (H : ℝ) / (Y : ℝ) ≤ 2 * K_pow * (M : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
    have hHUp : (H : ℝ) ≤ (N : ℝ) ^ (1 / (2 * (D : ℝ))) := Nat.floor_le (by positivity)
    have hYLt : (N : ℝ) ^ (1 / (D : ℝ)) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hYLo : (N : ℝ) ^ (1 / (D : ℝ)) / 2 ≤ (Y : ℝ) := by
      have h1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
      linarith
    have hRatio : (H : ℝ) / (Y : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
      have hPosD : 0 < (N : ℝ) ^ (1 / (D : ℝ)) / 2 := by positivity
      calc
        (H : ℝ) / (Y : ℝ) ≤ (N : ℝ) ^ (1 / (2 * (D : ℝ))) / ((N : ℝ) ^ (1 / (D : ℝ)) / 2) :=
          div_le_div₀ (by positivity) hHUp hPosD hYLo
        _ = 2 * ((N : ℝ) ^ (1 / (2 * (D : ℝ))) * (N : ℝ) ^ (-(1 / (D : ℝ)))) := by
          rw [Real.rpow_neg hNPos.le]; field_simp [(Real.rpow_pos_of_pos hNPos _).ne']
        _ = 2 * (N : ℝ) ^ (-(1 / (2 * (D : ℝ)))) := by
          rw [← Real.rpow_add hNPos]; congr 2; field_simp [hDPos.ne']; ring
    rw [hNpowEq] at hRatio
    linarith
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith)
  have hPowToLog : ∀ r : ℝ, cFinal ≤ r → (M : ℝ) ^ (-r) ≤ (Real.log (M : ℝ)) ^ (-cFinal) := by
    intro r hr
    calc
      (M : ℝ) ^ (-r) ≤ (M : ℝ) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hr)
      _ ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hLogLeM (by linarith)
  have hBoxCard : ((polyBox P N).card : ℝ) = (N : ℝ) * (Y : ℝ) := by
    have hC : (polyBox P N).card = N * Y := by
      unfold polyBox; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; dsimp [Y, D]
    exact_mod_cast hC
  let u := extSlotL N M f
  have huSuppM := extSlotL_supp_M hNleM f
  have hu0Supp := extSlotL_zero_supp (N := N) (M := M) f
  have hu1 := norm_extSlotL_le_one hNleM hf1
  have hSumEq := valid_sum_eq_extSlotL_sum hD1 hP0 hNleM f w
  let ρ : ℝ := ((N : ℝ) * (Y : ℝ))⁻¹ *
    ‖∑ y ∈ Finset.Icc 1 Y, w y *
      ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖
  suffices hρBound : ρ ≤ CFinal * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) by
    rw [hSumEq, hBoxCard]
    have h1 := mul_le_mul_of_nonneg_left hρBound (mul_nonneg hNPos.le hYPos.le)
    have hCancel : ((N : ℝ) * (Y : ℝ)) * ρ =
        ‖∑ y ∈ Finset.Icc 1 Y, w y *
          ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖ := by
      dsimp [ρ]; field_simp [hNPos.ne', hYPos.ne']
    linarith
  have hρNonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  by_cases hρ0 : ρ = 0
  · rw [hρ0]; positivity
  have hρPos : 0 < ρ := lt_of_le_of_ne hρNonneg (Ne.symm hρ0)
  have hρLe1 : ρ ≤ 1 := by
    dsimp [ρ]
    calc
      ((N : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc 1 Y, w y *
            ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖
          ≤ ((N : ℝ) * (Y : ℝ))⁻¹ *
              ∑ y ∈ Finset.Icc 1 Y, ∑ _x ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
              (inv_nonneg.mpr (mul_nonneg hNPos.le hYPos.le))
            rw [norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) (hw1 y)).trans
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
                prod_norm_le_one Finset.univ _ fun i _ => hu1 i _))
      _ = 1 := by
            have hCN : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
            have hCY : (Finset.Icc 1 Y).card = Y := by rw [Nat.card_Icc]; omega
            simp only [Finset.sum_const, hCN, hCY, nsmul_eq_mul, mul_one]
            field_simp [hNPos.ne', hYPos.ne']
  obtain ⟨_, hGoodCard⟩ := good_shifts_card_lower hN1 hY1 hP0 hu0Supp hu1 hw1
  let Λ : ℤ → ℂ := fun h =>
    ((((N : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h)))
  let GoodH := (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).filter (fun h => ρ ^ 2 / 4 ≤ ‖Λ h‖)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    have hKGe1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hρSq : ρ ^ 2 ≤ 1 := by nlinarith only [hρPos, hρLe1]
    rw [div_le_one (by positivity)]; nlinarith only [hKGe1, hρSq]
  let L_j : ℕ := Y ^ (Q j).natDegree
  have hYLeLj : Y ≤ L_j := Nat.le_self_pow (by dsimp [Q]; omega) Y
  have hLjPos : (0 : ℝ) < (L_j : ℝ) := by exact_mod_cast (lt_of_lt_of_le (show 0 < Y by omega) hYLeLj)
  have hUnwForH (h : ℤ) (hh : h ∈ GoodH) :
      γ ≤ (M : ℝ) ^ (-c₀) ∨
      ∃ q H_j : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
        1 ≤ H_j ∧ c₁ * γ ^ B * (L_j : ℝ) ≤ (H_j : ℝ) ∧
        c₁ * γ ^ B * (M : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_j : ℤ)) (M : ℤ),
            ‖boxAvg q H_j (fun n => u j n * star (u j (n + h))) x‖ ^ 2 := by
    let F_h : Fin (k + 1) → ℤ → ℂ := fun i n => u i n * star (u i (n + h))
    have hFh1 : ∀ i n, ‖F_h i n‖ ≤ 1 := fun i n => by
      change ‖u i n * star (u i (n + h))‖ ≤ 1
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hu1 i n) (hu1 i (n + h)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hFhSuppM : ∀ i n, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → F_h i n = 0 := fun i n hn => by
      change u i n * star (u i (n + h)) = 0; dsimp only [u]; rw [huSuppM i n hn, zero_mul]
    have hFh0Supp : ∀ n, n ∉ Finset.Icc (1 : ℤ) (N : ℤ) → F_h 0 n = 0 := fun n hn => by
      change u 0 n * star (u 0 (n + h)) = 0; dsimp only [u]; rw [hu0Supp n hn, zero_mul]
    have hΛLo : ρ ^ 2 / 4 ≤ ‖Λ h‖ := (Finset.mem_filter.mp hh).2
    have hRebSum :
        ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ)) =
          ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (M : ℤ),
            ∏ i, F_h i (x + (Q i).eval (y : ℤ)) :=
      Finset.sum_congr rfl fun y _ => unweighted_diff_rebase_eq hP0 hFh0Supp (hFhSuppM b)
    have hCorr : γ * ((M : ℝ) * (Y : ℝ)) ≤
        ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (M : ℤ),
          ∏ i, F_h i (x + (Q i).eval (y : ℤ))‖ := by
      have hMul := mul_le_mul_of_nonneg_right hΛLo (mul_nonneg hNPos.le hYPos.le)
      dsimp only [Λ] at hMul
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hNPos.le hYPos.le))] at hMul
      have hCancel : ((N : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ))‖ * ((N : ℝ) * (Y : ℝ)) =
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ))‖ := by
        field_simp [hNPos.ne', hYPos.ne']
      rw [hCancel, hRebSum] at hMul
      have hEqLHS : γ * ((M : ℝ) * (Y : ℝ)) = ρ ^ 2 / 4 * ((N : ℝ) * (Y : ℝ)) := by
        dsimp [γ]; rw [hMeq]; push_cast; field_simp [hKPos.ne']
      rwa [hEqLHS]
    have hRes := hUnw N hN0 F_h γ hγPos hγLe1 hFh1 (by rw [← hMeq]; exact hFhSuppM)
      (by rw [← hMeq, hDegQ]; exact hCorr)
    rw [← hMeq, hDegQ] at hRes
    exact hRes
  -- Branch 1: γ ≤ M^(-c₀)
  by_cases hBranch1 : γ ≤ (M : ℝ) ^ (-c₀)
  · have hρSq : ρ ^ 2 ≤ 4 * (K : ℝ) * (M : ℝ) ^ (-c₀) := by
      have h1 := mul_le_mul_of_nonneg_left hBranch1 (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
      dsimp [γ] at h1
      have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
      linarith
    have hρ1 : ρ ≤ C_b1 * (M : ℝ) ^ (-(c₀ / 2)) := by
      have hRoot := Real.sqrt_le_sqrt hρSq
      rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((M : ℝ) ^ (-c₀)), ← Real.rpow_mul hMPos.le] at hRoot
      have hExp : -c₀ * (1 / 2 : ℝ) = -(c₀ / 2) := by ring
      rwa [hExp] at hRoot
    have hLog := hPowToLog (c₀ / 2) ((min_le_left _ _).trans (min_le_left _ _))
    have hCLe : C_b1 ≤ CFinal := (le_max_left _ _).trans (le_max_left _ _)
    have hδTerm : 0 ≤ δ ^ cFinal := Real.rpow_nonneg hδ0.le _
    exact (hρ1.trans (mul_le_mul hCLe hLog (by positivity) hCFinalPos.le)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCFinalPos.le)
  -- Branch 2: 2 * C' * γ^(-B) > H
  · by_cases hBranch2 : (H : ℝ) < 2 * C' * γ ^ (-B)
    · have hClosed := rho_bound_branch2 hM3 hK1 hD1 hH1 hB hC'1 hδ0 hρPos hcFinalPos
        ((min_le_left _ _).trans (min_le_right _ _)) hInvHLe hBranch2
      have hCLe : C_b2 ≤ CFinal := (le_max_right _ _).trans (le_max_left _ _)
      exact hClosed.trans (mul_le_mul_of_nonneg_right hCLe (by positivity))
    -- Branch 3: α₀ * γ^(3 B / 2) * Y < H
    · by_cases hBranch3 : α₀ * γ ^ (3 * B / 2) * (Y : ℝ) < (H : ℝ)
      · have hClosed := rho_bound_branch3 hM3 hK1 hD1 hY1 hB hα₀Pos hδ0 hρPos hcFinalPos
          ((min_le_left _ _).trans (min_le_right _ _)) hHDivYLe hBranch3
        have hCLe : C_b3 ≤ CFinal := (le_max_left _ _).trans (le_max_right _ _)
        exact hClosed.trans (mul_le_mul_of_nonneg_right hCLe (by positivity))
      -- Branch 4: Main Toeplitz Autocorrelation Parseval branch!
      · have hHge2Q : 2 * C' * γ ^ (-B) ≤ (H : ℝ) := not_lt.mp hBranch2
        have hHleReb : (H : ℝ) ≤ α₀ * γ ^ (3 * B / 2) * (Y : ℝ) := not_lt.mp hBranch3
        let L_tr : ℕ := if j = 0 then N else M
        have hLtrM : L_tr ≤ M := by
          dsimp only [L_tr]
          split_ifs
          · exact hNleM
          · exact le_rfl
        have hEqUj : ∀ n : ℤ, u j n =
            (if n ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then f j n.toNat else 0) := fun n => by
          dsimp only [u, extSlotL, L_tr]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp [hj0]
        have hGoodPair : ∀ h ∈ GoodH,
            ∃ q : ℕ, q ∈ Finset.Icc 1 ⌊C' * γ ^ (-B)⌋₊ ∧
              ∃ H_h : ℕ, 1 ≤ H_h ∧ c' * γ ^ B * (L_j : ℝ) ≤ (H_h : ℝ) ∧
                c' * γ ^ B * (M : ℝ) ≤
                  ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_h : ℤ)) (M : ℤ),
                    ‖boxAvg q H_h
                      (fun n => (if n ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then f j n.toNat else 0) *
                        star (if n + h ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then f j (n + h).toNat else 0)) x‖ ^ 2 := by
          intro h hh
          rcases hUnwForH h hh with hB1 | ⟨q, H_h, hq1, hqLe, hHh1, hHhLo, hELo⟩
          · exact absurd hB1 hBranch1
          · have hqQ : q ≤ ⌊C' * γ ^ (-B)⌋₊ :=
              Nat.le_floor (hqLe.trans (mul_le_mul_of_nonneg_right hC'Ge (by positivity)))
            have hHhLo' : c' * γ ^ B * (L_j : ℝ) ≤ (H_h : ℝ) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc'Le (by positivity)) hLjPos.le).trans hHhLo
            have hELo' : c' * γ ^ B * (M : ℝ) ≤
                ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_h : ℤ)) (M : ℤ),
                  ‖boxAvg q H_h (fun n => u j n * star (u j (n + h))) x‖ ^ 2 :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc'Le (by positivity)) hMPos.le).trans hELo
            have hFnEq : (fun n => u j n * star (u j (n + h))) =
                (fun n => (if n ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then f j n.toNat else 0) *
                  star (if n + h ∈ Finset.Icc (1 : ℤ) (L_tr : ℤ) then f j (n + h).toNat else 0)) := by
              funext n; rw [hEqUj n, hEqUj (n + h)]
            rw [hFnEq] at hELo'
            exact ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, H_h, hHh1, hHhLo', hELo'⟩
        have hClosed := rho_bound_branch4 hM3 hNleM hK1 hD1 hMeq hH1 hHleM hYLeLj hLjPos
          hHleSqM hInvHLe hB hC'1 hc'Pos hc'Le1 hδ0 hδ1 hρPos hρLe1 hcFinalPos (min_le_right _ _)
          hHge2Q hHleReb hLtrM (hf1 j) hLoc (Finset.filter_subset _ _) hGoodCard hGoodPair
        have hCLe : C_b4 ≤ CFinal :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact hClosed.trans (mul_le_mul_of_nonneg_right hCLe (by positivity))

/-- **Main Wave 2 Track A Reduction (`#490`)**: unweighted any-slot box-average inverse theorem
implies the full arbitrarily-weighted `L1Interface.PeluseLocalU2Hyp` (`PROB-L1 + PROB-L2`),
completely eliminating Teräväinen Thm 4.1, dummy-degree insertion, and real polynomial phase
absorption from Wave 2. -/
theorem peluseLocalU2_of_unweightedAnySlotBoxAvg
    (hBox : UnweightedAnySlotBoxAvgHyp) : PeluseLocalU2Hyp := by
  intro k P hk hP0 hInj hEval0 hG
  have hEach (j : Fin (k + 1)) := peluseLocalU2_for_j_of_unweightedBoxAvg hBox P hk hP0 hInj hEval0 hG j
  choose Cj cj hCj hcj N₀j hMj using hEach
  have hU : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let C : ℝ := Finset.univ.sup' hU Cj
  let c : ℝ := Finset.univ.inf' hU cj
  let N₀ : ℕ := max 3 (Finset.univ.sup N₀j)
  have hCpos : 0 < C := lt_of_lt_of_le (hCj 0) (Finset.le_sup' Cj (Finset.mem_univ 0))
  have hcpos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hcj j
  refine ⟨C, c, hCpos, hcpos, N₀, ?_⟩
  intro N hN M H j f w δ hδ0 hδ1 hf1 hw1 hLoc
  have hNj : N₀j j ≤ N :=
    ((Finset.le_sup (f := N₀j) (Finset.mem_univ j)).trans (le_max_right 3 _)).trans hN
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN
  have hM3 : 3 ≤ M := by
    have h1 : 16 * 3 ≤ polyScale P * N := Nat.mul_le_mul (polyScale_ge_16 P) hN3
    dsimp [M]; omega
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hCLe : Cj j ≤ C := Finset.le_sup' Cj (Finset.mem_univ j)
  have hcLe : c ≤ cj j := Finset.inf'_le cj (Finset.mem_univ j)
  have hδMono : δ ^ (cj j) ≤ δ ^ c := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hcLe
  have hLogMono : (Real.log (M : ℝ)) ^ (-(cj j)) ≤ (Real.log (M : ℝ)) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hLogGe1 (neg_le_neg hcLe)
  have hBound := hMj j N hNj f w δ hδ0 hδ1 hf1 hw1 hLoc
  refine hBound.trans ?_
  refine mul_le_mul ?_ (add_le_add hδMono hLogMono) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hCLe (Nat.cast_nonneg _)

end

end Conjectures.Goldbach.Ogp07.PeluseLocal
