import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
2D Gauss lattice reduction, Lemma C.3 (primitive sublattice points in a strip),
and rational approximation (C.30) from (G1#) for Appendix C of
Karalis-Cleveland Zenodo v4 (pages 180 and 185).
-/

namespace KcThm16.LatticeStrip

section Geometry2D

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
def euclidSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def euclidNorm (v : ℝ × ℝ) : ℝ := Real.sqrt (euclidSq v)

/-- Standard inner product on `ℝ × ℝ`. -/
def dot2 (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

/-- Standard 2D determinant on `ℝ × ℝ`. -/
def det2 (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

lemma euclidSq_nonneg (v : ℝ × ℝ) : 0 ≤ euclidSq v := by
  unfold euclidSq
  positivity

lemma euclidSq_eq_zero_iff (v : ℝ × ℝ) : euclidSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold euclidSq at h
    have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
  · intro h
    subst h
    simp [euclidSq]

lemma euclidSq_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < euclidSq v := by
  rcases lt_or_eq_of_le (euclidSq_nonneg v) with h | h
  · exact h
  · exact absurd ((euclidSq_eq_zero_iff v).mp h.symm) hv

lemma euclidNorm_nonneg (v : ℝ × ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq (v : ℝ × ℝ) : euclidNorm v ^ 2 = euclidSq v :=
  Real.sq_sqrt (euclidSq_nonneg v)

lemma euclidNorm_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < euclidNorm v :=
  Real.sqrt_pos.mpr (euclidSq_pos_of_ne_zero hv)

lemma euclidNorm_le_iff {v w : ℝ × ℝ} :
    euclidNorm v ≤ euclidNorm w ↔ euclidSq v ≤ euclidSq w := by
  constructor
  · intro h
    have h2 : euclidNorm v ^ 2 ≤ euclidNorm w ^ 2 := by
      nlinarith [euclidNorm_nonneg v, euclidNorm_nonneg w]
    rwa [euclidNorm_sq, euclidNorm_sq] at h2
  · intro h
    exact Real.sqrt_le_sqrt h

lemma abs_fst_le_euclidNorm (v : ℝ × ℝ) : |v.1| ≤ euclidNorm v := by
  rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold euclidSq; nlinarith [sq_nonneg v.2])

lemma abs_snd_le_euclidNorm (v : ℝ × ℝ) : |v.2| ≤ euclidNorm v := by
  rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold euclidSq; nlinarith [sq_nonneg v.1])

lemma lagrange_identity (v w : ℝ × ℝ) :
    det2 v w ^ 2 + dot2 v w ^ 2 = euclidSq v * euclidSq w := by
  unfold det2 dot2 euclidSq
  ring

lemma abs_det2_le (v w : ℝ × ℝ) : |det2 v w| ≤ euclidNorm v * euclidNorm w := by
  have hsq : det2 v w ^ 2 ≤ (euclidNorm v * euclidNorm w) ^ 2 := by
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, ← lagrange_identity]
    nlinarith [sq_nonneg (dot2 v w)]
  have hnn : 0 ≤ euclidNorm v * euclidNorm w :=
    mul_nonneg (euclidNorm_nonneg v) (euclidNorm_nonneg w)
  have h1 : Real.sqrt (det2 v w ^ 2) ≤ Real.sqrt ((euclidNorm v * euclidNorm w) ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at h1

lemma abs_dot2_le (v w : ℝ × ℝ) : |dot2 v w| ≤ euclidNorm v * euclidNorm w := by
  have hsq : dot2 v w ^ 2 ≤ (euclidNorm v * euclidNorm w) ^ 2 := by
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, ← lagrange_identity]
    nlinarith [sq_nonneg (det2 v w)]
  have hnn : 0 ≤ euclidNorm v * euclidNorm w :=
    mul_nonneg (euclidNorm_nonneg v) (euclidNorm_nonneg w)
  have h1 : Real.sqrt (dot2 v w ^ 2) ≤ Real.sqrt ((euclidNorm v * euclidNorm w) ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at h1

lemma euclidNorm_add_le (v w : ℝ × ℝ) : euclidNorm (v + w) ≤ euclidNorm v + euclidNorm w := by
  have hdot : dot2 v w ≤ euclidNorm v * euclidNorm w :=
    le_trans (le_abs_self _) (abs_dot2_le v w)
  have hsq : euclidSq (v + w) ≤ (euclidNorm v + euclidNorm w) ^ 2 := by
    have hadd : euclidSq (v + w) = euclidSq v + 2 * dot2 v w + euclidSq w := by
      unfold euclidSq dot2
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    have hexp : (euclidNorm v + euclidNorm w) ^ 2 =
        euclidSq v + 2 * (euclidNorm v * euclidNorm w) + euclidSq w := by
      have hv := euclidNorm_sq v
      have hw := euclidNorm_sq w
      nlinarith
    linarith
  have hnn : 0 ≤ euclidNorm v + euclidNorm w := by
    exact add_nonneg (euclidNorm_nonneg v) (euclidNorm_nonneg w)
  rw [euclidNorm, ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma zsmul_prod_fst (k : ℤ) (v : ℝ × ℝ) : (k • v).1 = (k : ℝ) * v.1 := by
  simp [zsmul_eq_mul]

lemma zsmul_prod_snd (k : ℤ) (v : ℝ × ℝ) : (k • v).2 = (k : ℝ) * v.2 := by
  simp [zsmul_eq_mul]

lemma euclidSq_zsmul (k : ℤ) (v : ℝ × ℝ) : euclidSq (k • v) = (k : ℝ) ^ 2 * euclidSq v := by
  unfold euclidSq
  rw [zsmul_prod_fst, zsmul_prod_snd]
  ring

lemma euclidNorm_zsmul (k : ℤ) (v : ℝ × ℝ) : euclidNorm (k • v) = |(k : ℝ)| * euclidNorm v := by
  unfold euclidNorm
  rw [euclidSq_zsmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma euclidSq_linComb (u₁ u₂ : ℝ × ℝ) (m₁ m₂ : ℤ) :
    euclidSq (m₁ • u₁ + m₂ • u₂) =
      (m₁ : ℝ) ^ 2 * euclidSq u₁ + 2 * (m₁ : ℝ) * (m₂ : ℝ) * dot2 u₁ u₂ +
        (m₂ : ℝ) ^ 2 * euclidSq u₂ := by
  unfold euclidSq dot2
  simp only [Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
  ring

lemma det2_linComb_right (v₁ v₂ : ℝ × ℝ) (m n : ℤ) :
    det2 (m • v₁ + n • v₂) v₂ = (m : ℝ) * det2 v₁ v₂ := by
  unfold det2
  simp only [Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
  ring

lemma det2_linComb_left (v₁ v₂ : ℝ × ℝ) (m n : ℤ) :
    det2 v₁ (m • v₁ + n • v₂) = (n : ℝ) * det2 v₁ v₂ := by
  unfold det2
  simp only [Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
  ring

lemma det2_linComb (v₁ v₂ : ℝ × ℝ) (a b c d : ℤ) :
    det2 (a • v₁ + b • v₂) (c • v₁ + d • v₂) = ((a * d - b * c : ℤ) : ℝ) * det2 v₁ v₂ := by
  unfold det2
  simp only [Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
  push_cast
  ring

lemma linComb_eq_zero_iff {v₁ v₂ : ℝ × ℝ} (hD : det2 v₁ v₂ ≠ 0) (m n : ℤ) :
    m • v₁ + n • v₂ = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro h
    have hm : (m : ℝ) * det2 v₁ v₂ = 0 := by
      rw [← det2_linComb_right v₁ v₂ m n, h]
      simp [det2]
    have hn : (n : ℝ) * det2 v₁ v₂ = 0 := by
      rw [← det2_linComb_left v₁ v₂ m n, h]
      simp [det2]
    have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp hm).resolve_right hD
    have hn0 : (n : ℝ) = 0 := (mul_eq_zero.mp hn).resolve_right hD
    exact ⟨Int.cast_eq_zero.mp hm0, Int.cast_eq_zero.mp hn0⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma unimodular_repr (v₁ v₂ : ℝ × ℝ) {a b c d : ℤ} (h : |a * d - b * c| = 1) (k₁ k₂ : ℤ) :
    ∃ m₁ m₂ : ℤ,
      k₁ • v₁ + k₂ • v₂ = m₁ • (a • v₁ + b • v₂) + m₂ • (c • v₁ + d • v₂) := by
  set ε : ℤ := a * d - b * c
  have hε2 : ε * ε = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
    · simp [ε, h1]
    · simp [ε, h1]
  refine ⟨ε * (d * k₁ - c * k₂), ε * (-b * k₁ + a * k₂), ?_⟩
  have hε2R : (ε : ℝ) * (ε : ℝ) = 1 := by exact_mod_cast hε2
  have hεR : (ε : ℝ) = (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) := by
    dsimp [ε]
    push_cast
    ring
  apply Prod.ext
  · simp only [Prod.fst_add, zsmul_prod_fst]
    push_cast
    calc
      (k₁ : ℝ) * v₁.1 + (k₂ : ℝ) * v₂.1
          = (ε : ℝ) * (ε : ℝ) * ((k₁ : ℝ) * v₁.1 + (k₂ : ℝ) * v₂.1) := by rw [hε2R, one_mul]
      _ = (ε : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) *
            ((k₁ : ℝ) * v₁.1 + (k₂ : ℝ) * v₂.1) := by rw [← hεR]
      _ = _ := by ring
  · simp only [Prod.snd_add, zsmul_prod_snd]
    push_cast
    calc
      (k₁ : ℝ) * v₁.2 + (k₂ : ℝ) * v₂.2
          = (ε : ℝ) * (ε : ℝ) * ((k₁ : ℝ) * v₁.2 + (k₂ : ℝ) * v₂.2) := by rw [hε2R, one_mul]
      _ = (ε : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) *
            ((k₁ : ℝ) * v₁.2 + (k₂ : ℝ) * v₂.2) := by rw [← hεR]
      _ = _ := by ring

end Geometry2D

section GaussReduction

private lemma exists_shortest_nonzero_lattice_vec
    (v₁ v₂ : ℝ × ℝ) (hD : 0 < |det2 v₁ v₂|) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧
      ∀ m n : ℤ, (m, n) ≠ (0, 0) →
        euclidSq (a • v₁ + b • v₂) ≤ euclidSq (m • v₁ + n • v₂) := by
  set D : ℝ := |det2 v₁ v₂|
  set R : ℝ := euclidNorm v₁
  have hR_nn : 0 ≤ R := euclidNorm_nonneg v₁
  set M₁ : ℤ := ⌈R * euclidNorm v₂ / D⌉
  set M₂ : ℤ := ⌈R * euclidNorm v₁ / D⌉
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-M₁) M₁ ×ˢ Finset.Icc (-M₂) M₂).filter (fun p => p ≠ (0, 0))
  have h10_mem : (1, 0) ∈ box := by
    have hD_le : D ≤ euclidNorm v₁ * euclidNorm v₂ := abs_det2_le v₁ v₂
    have h1_le_M1 : (1 : ℤ) ≤ M₁ := by
      have h1R : (1 : ℝ) ≤ R * euclidNorm v₂ / D := by
        rw [one_le_div hD]
        exact hD_le
      exact Int.le_ceil_iff.mpr (by linarith)
    have h0_le_M2 : (0 : ℤ) ≤ M₂ := by
      have h0R : (0 : ℝ) ≤ R * euclidNorm v₁ / D := by positivity
      exact Int.ceil_nonneg h0R
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by decide⟩
  have hbox_ne : box.Nonempty := ⟨(1, 0), h10_mem⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image box (fun p => euclidSq (p.1 • v₁ + p.2 • v₂)) hbox_ne
  refine ⟨a, b, (Finset.mem_filter.mp hab_mem).2, ?_⟩
  intro m n hmn
  by_cases hle : euclidSq (m • v₁ + n • v₂) ≤ euclidSq v₁
  · have hnorm_le : euclidNorm (m • v₁ + n • v₂) ≤ R := by
      exact Real.sqrt_le_sqrt hle
    have hm_bound : |(m : ℝ)| ≤ R * euclidNorm v₂ / D := by
      rw [le_div_iff₀ hD]
      calc
        |(m : ℝ)| * D = |(m : ℝ) * det2 v₁ v₂| := by rw [abs_mul]
        _ = |det2 (m • v₁ + n • v₂) v₂| := by rw [det2_linComb_right]
        _ ≤ euclidNorm (m • v₁ + n • v₂) * euclidNorm v₂ := abs_det2_le _ _
        _ ≤ R * euclidNorm v₂ := mul_le_mul_of_nonneg_right hnorm_le (euclidNorm_nonneg _)
    have hn_bound : |(n : ℝ)| ≤ R * euclidNorm v₁ / D := by
      rw [le_div_iff₀ hD]
      calc
        |(n : ℝ)| * D = |(n : ℝ) * det2 v₁ v₂| := by rw [abs_mul]
        _ = |det2 v₁ (m • v₁ + n • v₂)| := by rw [det2_linComb_left]
        _ ≤ euclidNorm v₁ * euclidNorm (m • v₁ + n • v₂) := abs_det2_le _ _
        _ ≤ euclidNorm v₁ * R := mul_le_mul_of_nonneg_left hnorm_le (euclidNorm_nonneg _)
        _ = R * euclidNorm v₁ := by ring
    have hm_le : m ≤ M₁ := by
      have : (m : ℝ) ≤ (M₁ : ℝ) :=
        le_trans (le_abs_self _) (le_trans hm_bound (Int.le_ceil _))
      exact_mod_cast this
    have hm_ge : -M₁ ≤ m := by
      have : -(M₁ : ℝ) ≤ (m : ℝ) := by
        have hneg : -(m : ℝ) ≤ (M₁ : ℝ) :=
          le_trans (neg_le_abs _) (le_trans hm_bound (Int.le_ceil _))
        linarith
      exact_mod_cast this
    have hn_le : n ≤ M₂ := by
      have : (n : ℝ) ≤ (M₂ : ℝ) :=
        le_trans (le_abs_self _) (le_trans hn_bound (Int.le_ceil _))
      exact_mod_cast this
    have hn_ge : -M₂ ≤ n := by
      have : -(M₂ : ℝ) ≤ (n : ℝ) := by
        have hneg : -(n : ℝ) ≤ (M₂ : ℝ) :=
          le_trans (neg_le_abs _) (le_trans hn_bound (Int.le_ceil _))
        linarith
      exact_mod_cast this
    have hmem : (m, n) ∈ box := by
      simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hm_ge, hm_le⟩, ⟨hn_ge, hn_le⟩⟩, hmn⟩
    exact hab_min (m, n) hmem
  · push Not at hle
    have hab_le_v1 : euclidSq (a • v₁ + b • v₂) ≤ euclidSq v₁ := by
      have h := hab_min (1, 0) h10_mem
      simpa using h
    linarith

private lemma second_min_of_reduced
    {u₁ u₂ : ℝ × ℝ} (hA_pos : 0 < euclidSq u₁)
    (hAB : euclidSq u₁ ≤ euclidSq u₂)
    (hdot : |dot2 u₁ u₂| ≤ euclidSq u₁ / 2)
    (m₁ m₂ : ℤ) (hm₂ : m₂ ≠ 0) :
    euclidSq u₂ ≤ euclidSq (m₁ • u₁ + m₂ • u₂) := by
  set A : ℝ := euclidSq u₁
  set B : ℝ := euclidSq u₂
  set C : ℝ := dot2 u₁ u₂
  have hC_le : C ≤ A / 2 := (abs_le.mp hdot).2
  have hC_ge : -(A / 2) ≤ C := (abs_le.mp hdot).1
  have hC2 : 4 * C ^ 2 ≤ A ^ 2 := by nlinarith
  have hexp : euclidSq (m₁ • u₁ + m₂ • u₂) =
      (m₁ : ℝ) ^ 2 * A + 2 * (m₁ : ℝ) * (m₂ : ℝ) * C + (m₂ : ℝ) ^ 2 * B :=
    euclidSq_linComb u₁ u₂ m₁ m₂
  rw [hexp]
  have hid : A * ((m₁ : ℝ) ^ 2 * A + 2 * (m₁ : ℝ) * (m₂ : ℝ) * C + (m₂ : ℝ) ^ 2 * B) =
      ((m₁ : ℝ) * A + (m₂ : ℝ) * C) ^ 2 + (m₂ : ℝ) ^ 2 * (A * B - C ^ 2) := by
    ring
  have hgoal : A * B ≤ A * ((m₁ : ℝ) ^ 2 * A + 2 * (m₁ : ℝ) * (m₂ : ℝ) * C + (m₂ : ℝ) ^ 2 * B) := by
    rw [hid]
    by_cases h1 : m₂ = 1 ∨ m₂ = -1
    · have hm2_sq : (m₂ : ℝ) ^ 2 = 1 := by
        rcases h1 with rfl | rfl <;> norm_num
      rw [hm2_sq, one_mul]
      have hC_sq_le : C ^ 2 ≤ ((m₁ : ℝ) * A + (m₂ : ℝ) * C) ^ 2 := by
        by_cases hm1 : m₁ = 0
        · subst hm1
          rcases h1 with rfl | rfl <;> simp
        · have hm1_abs : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
            have : (1 : ℤ) ≤ |m₁| := Int.one_le_abs hm1
            exact_mod_cast this
          have htri : A / 2 ≤ |(m₁ : ℝ) * A + (m₂ : ℝ) * C| := by
            have h1' : |(m₁ : ℝ) * A| - |(m₂ : ℝ) * C| ≤ |(m₁ : ℝ) * A + (m₂ : ℝ) * C| := by
              have hrev := abs_sub_abs_le_abs_sub ((m₁ : ℝ) * A) (-((m₂ : ℝ) * C))
              simpa [sub_neg_eq_add, abs_neg] using hrev
            have h2' : |(m₁ : ℝ) * A| = |(m₁ : ℝ)| * A := by
              rw [abs_mul, abs_of_pos hA_pos]
            have h3' : |(m₂ : ℝ) * C| = |C| := by
              rcases h1 with rfl | rfl <;> simp
            nlinarith
          have hC_le_abs : |C| ≤ |(m₁ : ℝ) * A + (m₂ : ℝ) * C| := le_trans hdot htri
          nlinarith [abs_nonneg C, sq_abs C, sq_abs ((m₁ : ℝ) * A + (m₂ : ℝ) * C)]
      linarith
    · have hm2_ge2 : (2 : ℤ) ≤ |m₂| := by
        rcases lt_or_gt_of_ne hm₂ with hlt | hgt
        · have : m₂ ≤ -2 := by omega
          have : 2 ≤ -m₂ := by omega
          rwa [abs_of_neg hlt]
        · have : 2 ≤ m₂ := by omega
          rwa [abs_of_pos hgt]
      have hm2_sq : (4 : ℝ) ≤ (m₂ : ℝ) ^ 2 := by
        have h2R : (2 : ℝ) ≤ |(m₂ : ℝ)| := by exact_mod_cast hm2_ge2
        nlinarith [sq_abs (m₂ : ℝ)]
      have hAB_sub : 0 ≤ A * B - C ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((m₁ : ℝ) * A + (m₂ : ℝ) * C)]
  nlinarith

/-- **Gauss 2D Lattice Reduction**:
Given `v₁, v₂ : ℝ × ℝ` with `D = |det2 v₁ v₂| > 0`, produces a unimodular integer basis
`(a, b, c, d)` (`|a*d - b*c| = 1`) with reduced vectors `u₁ = a • v₁ + b • v₂`,
`u₂ = c • v₁ + d • v₂` achieving shortest nonzero length, Gauss dot-product reduction,
covolume bound `‖u₁‖ * ‖u₂‖ ≤ (2 / √3) * D`, shortest outside `ℝ u₁`, and coordinate bounds. -/
theorem gauss_reduce_2d
    (v₁ v₂ : ℝ × ℝ) (hD : 0 < |det2 v₁ v₂|) :
    ∃ a b c d : ℤ,
      |a * d - b * c| = 1 ∧
      let u₁ : ℝ × ℝ := a • v₁ + b • v₂
      let u₂ : ℝ × ℝ := c • v₁ + d • v₂
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      euclidNorm u₁ ≤ euclidNorm u₂ ∧
      |dot2 u₁ u₂| ≤ euclidNorm u₁ ^ 2 / 2 ∧
      euclidNorm u₁ * euclidNorm u₂ ≤ (2 / Real.sqrt 3) * |det2 v₁ v₂| ∧
      (∀ m n : ℤ, (m, n) ≠ (0, 0) → euclidNorm u₁ ≤ euclidNorm (m • v₁ + n • v₂)) ∧
      (∀ m₁ m₂ : ℤ, m₂ ≠ 0 → euclidNorm u₂ ≤ euclidNorm (m₁ • u₁ + m₂ • u₂)) ∧
      (∀ (m₁ m₂ : ℤ) (R : ℝ), 0 < R → euclidNorm (m₁ • u₁ + m₂ • u₂) ≤ R →
        |(m₁ : ℝ)| ≤ 2 * R / (Real.sqrt 3 * euclidNorm u₁) ∧
        |(m₂ : ℝ)| ≤ 2 * R / (Real.sqrt 3 * euclidNorm u₂)) := by
  have hD_ne : det2 v₁ v₂ ≠ 0 := abs_pos.mp hD
  obtain ⟨a, b, hab_ne, hab_min⟩ := exists_shortest_nonzero_lattice_vec v₁ v₂ hD
  set u₁ : ℝ × ℝ := a • v₁ + b • v₂
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have ⟨ha0, hb0⟩ := (linComb_eq_zero_iff hD_ne a b).mp h0
    exact hab_ne (Prod.ext ha0 hb0)
  have hu₁_sq_pos : 0 < euclidSq u₁ := euclidSq_pos_of_ne_zero hu₁_ne
  have hgcd : Int.gcd a b = 1 := by
    set g : ℕ := Int.gcd a b
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hpos
      · have hga : a = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
        have hgb : b = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
        exact absurd (Prod.ext hga hgb) hab_ne
      · exact hpos
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    change a = (g : ℤ) * a' at ha'
    change b = (g : ℤ) * b' at hb'
    have hab'_ne : (a', b') ≠ (0, 0) := by
      intro h0
      have ha'0 : a' = 0 := congrArg Prod.fst h0
      have hb'0 : b' = 0 := congrArg Prod.snd h0
      rw [ha'0, mul_zero] at ha'
      rw [hb'0, mul_zero] at hb'
      exact hab_ne (Prod.ext ha' hb')
    have hu₁_eq : u₁ = (g : ℤ) • (a' • v₁ + b' • v₂) := by
      apply Prod.ext <;>
        simp only [u₁, Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd] <;>
        rw [ha', hb'] <;> push_cast <;> ring
    have hu'_ne : a' • v₁ + b' • v₂ ≠ 0 := by
      intro h0
      have ⟨h1, h2⟩ := (linComb_eq_zero_iff hD_ne a' b').mp h0
      exact hab'_ne (Prod.ext h1 h2)
    have hu'_pos : 0 < euclidSq (a' • v₁ + b' • v₂) := euclidSq_pos_of_ne_zero hu'_ne
    have hle : euclidSq u₁ ≤ euclidSq (a' • v₁ + b' • v₂) := hab_min a' b' hab'_ne
    rw [hu₁_eq, euclidSq_zsmul] at hle
    have hg2_le : ((g : ℤ) : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hg_le1 : g ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2 : (2 : ℝ) ≤ ((g : ℤ) : ℝ) := by exact_mod_cast hgt
      nlinarith
    omega
  -- Extend (a, b) via Bezout to a unimodular basis (a, b; c0, d0) with a*d0 - b*c0 = 1
  set d₀ : ℤ := Int.gcdA a b
  set c₀ : ℤ := -Int.gcdB a b
  have hbez : a * d₀ - b * c₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hgcd] at h
    simp only [Nat.cast_one] at h
    dsimp [d₀, c₀]
    linarith
  set w : ℝ × ℝ := c₀ • v₁ + d₀ • v₂
  set k : ℤ := round (dot2 u₁ w / euclidSq u₁)
  set c : ℤ := c₀ - k * a
  set d : ℤ := d₀ - k * b
  set u₂ : ℝ × ℝ := c • v₁ + d • v₂
  have hdet_int : a * d - b * c = 1 := by
    dsimp [c, d]
    linarith
  have hunim : |a * d - b * c| = 1 := by
    rw [hdet_int]
    norm_num
  have hcd_ne : (c, d) ≠ (0, 0) := by
    intro h0
    have hc0 : c = 0 := congrArg Prod.fst h0
    have hd0 : d = 0 := congrArg Prod.snd h0
    rw [hc0, hd0] at hdet_int
    norm_num at hdet_int
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    have ⟨hc0, hd0⟩ := (linComb_eq_zero_iff hD_ne c d).mp h0
    exact hcd_ne (Prod.ext hc0 hd0)
  have hu₁_le_u₂_sq : euclidSq u₁ ≤ euclidSq u₂ := hab_min c d hcd_ne
  have hu₁_le_u₂ : euclidNorm u₁ ≤ euclidNorm u₂ := euclidNorm_le_iff.mpr hu₁_le_u₂_sq
  have hu₂_eq : u₂ = w - k • u₁ := by
    apply Prod.ext <;>
      simp only [u₂, w, u₁, c, d, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        zsmul_prod_fst, zsmul_prod_snd] <;>
      push_cast <;> ring
  have hdot_eq : dot2 u₁ u₂ = dot2 u₁ w - (k : ℝ) * euclidSq u₁ := by
    rw [hu₂_eq]
    unfold dot2 euclidSq
    simp only [Prod.fst_sub, Prod.snd_sub, zsmul_prod_fst, zsmul_prod_snd]
    ring
  have hdot_le : |dot2 u₁ u₂| ≤ euclidSq u₁ / 2 := by
    have hr : |dot2 u₁ w / euclidSq u₁ - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hdiv : |dot2 u₁ u₂| / euclidSq u₁ ≤ 1 / 2 := by
      rw [← abs_of_pos hu₁_sq_pos, ← abs_div, hdot_eq, sub_div,
        mul_div_cancel_right₀ _ (ne_of_gt hu₁_sq_pos)]
      exact hr
    rw [div_le_iff₀ hu₁_sq_pos] at hdiv
    linarith
  have hdot_norm : |dot2 u₁ u₂| ≤ euclidNorm u₁ ^ 2 / 2 := by
    rwa [euclidNorm_sq]
  have hdet_u : |det2 u₁ u₂| = |det2 v₁ v₂| := by
    rw [det2_linComb v₁ v₂ a b c d, hdet_int]
    simp
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_le : euclidNorm u₁ * euclidNorm u₂ ≤ (2 / Real.sqrt 3) * |det2 v₁ v₂| := by
    have hlag := lagrange_identity u₁ u₂
    have hdot_sq : dot2 u₁ u₂ ^ 2 ≤ euclidSq u₁ * euclidSq u₂ / 4 := by
      have h1 : dot2 u₁ u₂ ^ 2 ≤ (euclidSq u₁ / 2) ^ 2 := by
        nlinarith [abs_nonneg (dot2 u₁ u₂), sq_abs (dot2 u₁ u₂)]
      nlinarith
    have hdet_sq : (3 / 4 : ℝ) * (euclidSq u₁ * euclidSq u₂) ≤ det2 u₁ u₂ ^ 2 := by
      linarith
    have hdet_sq_eq : det2 u₁ u₂ ^ 2 = det2 v₁ v₂ ^ 2 := by
      rw [← sq_abs (det2 u₁ u₂), hdet_u, sq_abs]
    have hsq_bound : (euclidNorm u₁ * euclidNorm u₂) ^ 2 ≤
        ((2 / Real.sqrt 3) * |det2 v₁ v₂|) ^ 2 := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs, ← hdet_sq_eq]
      linarith
    have hnn1 : 0 ≤ euclidNorm u₁ * euclidNorm u₂ :=
      mul_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)
    have hnn2 : 0 ≤ (2 / Real.sqrt 3) * |det2 v₁ v₂| := by positivity
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at hsqrt
  have hmin1 : ∀ m n : ℤ, (m, n) ≠ (0, 0) → euclidNorm u₁ ≤ euclidNorm (m • v₁ + n • v₂) := by
    intro m n hmn
    exact euclidNorm_le_iff.mpr (hab_min m n hmn)
  have hmin2 : ∀ m₁ m₂ : ℤ, m₂ ≠ 0 → euclidNorm u₂ ≤ euclidNorm (m₁ • u₁ + m₂ • u₂) := by
    intro m₁ m₂ hm₂
    exact euclidNorm_le_iff.mpr (second_min_of_reduced hu₁_sq_pos hu₁_le_u₂_sq hdot_le m₁ m₂ hm₂)
  have hcoord : ∀ (m₁ m₂ : ℤ) (R : ℝ), 0 < R → euclidNorm (m₁ • u₁ + m₂ • u₂) ≤ R →
      |(m₁ : ℝ)| ≤ 2 * R / (Real.sqrt 3 * euclidNorm u₁) ∧
      |(m₂ : ℝ)| ≤ 2 * R / (Real.sqrt 3 * euclidNorm u₂) := by
    intro m₁ m₂ R _hR hz
    have hu₁_pos : 0 < euclidNorm u₁ := euclidNorm_pos_of_ne_zero hu₁_ne
    have hu₂_pos : 0 < euclidNorm u₂ := euclidNorm_pos_of_ne_zero hu₂_ne
    have hD_ge : Real.sqrt 3 * (euclidNorm u₁ * euclidNorm u₂) / 2 ≤ |det2 u₁ u₂| := by
      rw [hdet_u]
      have h1 : Real.sqrt 3 * (euclidNorm u₁ * euclidNorm u₂) ≤
          Real.sqrt 3 * ((2 / Real.sqrt 3) * |det2 v₁ v₂|) :=
        mul_le_mul_of_nonneg_left hprod_le (le_of_lt hsqrt3_pos)
      have hsimp : Real.sqrt 3 * ((2 / Real.sqrt 3) * |det2 v₁ v₂|) = 2 * |det2 v₁ v₂| := by
        field_simp [ne_of_gt hsqrt3_pos]
      linarith
    constructor
    · rw [le_div_iff₀ (mul_pos hsqrt3_pos hu₁_pos)]
      have hm1_det : |(m₁ : ℝ)| * |det2 u₁ u₂| ≤ R * euclidNorm u₂ := by
        calc
          |(m₁ : ℝ)| * |det2 u₁ u₂| = |(m₁ : ℝ) * det2 u₁ u₂| := (abs_mul _ _).symm
          _ = |det2 (m₁ • u₁ + m₂ • u₂) u₂| := by rw [det2_linComb_right]
          _ ≤ euclidNorm (m₁ • u₁ + m₂ • u₂) * euclidNorm u₂ := abs_det2_le _ _
          _ ≤ R * euclidNorm u₂ := mul_le_mul_of_nonneg_right hz (euclidNorm_nonneg _)
      have hmul : |(m₁ : ℝ)| * (Real.sqrt 3 * euclidNorm u₁) * euclidNorm u₂ ≤
          (2 * R) * euclidNorm u₂ := by
        have hstep : |(m₁ : ℝ)| * (Real.sqrt 3 * (euclidNorm u₁ * euclidNorm u₂) / 2) ≤
            |(m₁ : ℝ)| * |det2 u₁ u₂| :=
          mul_le_mul_of_nonneg_left hD_ge (abs_nonneg _)
        linarith
      nlinarith
    · rw [le_div_iff₀ (mul_pos hsqrt3_pos hu₂_pos)]
      have hm2_det : |(m₂ : ℝ)| * |det2 u₁ u₂| ≤ euclidNorm u₁ * R := by
        calc
          |(m₂ : ℝ)| * |det2 u₁ u₂| = |(m₂ : ℝ) * det2 u₁ u₂| := (abs_mul _ _).symm
          _ = |det2 u₁ (m₁ • u₁ + m₂ • u₂)| := by rw [det2_linComb_left]
          _ ≤ euclidNorm u₁ * euclidNorm (m₁ • u₁ + m₂ • u₂) := abs_det2_le _ _
          _ ≤ euclidNorm u₁ * R := mul_le_mul_of_nonneg_left hz (euclidNorm_nonneg _)
      have hmul : |(m₂ : ℝ)| * (Real.sqrt 3 * euclidNorm u₂) * euclidNorm u₁ ≤
          (2 * R) * euclidNorm u₁ := by
        have hstep : |(m₂ : ℝ)| * (Real.sqrt 3 * (euclidNorm u₁ * euclidNorm u₂) / 2) ≤
            |(m₂ : ℝ)| * |det2 u₁ u₂| :=
          mul_le_mul_of_nonneg_left hD_ge (abs_nonneg _)
        linarith
      nlinarith
  exact ⟨a, b, c, d, hunim, hu₁_ne, hu₂_ne, hu₁_le_u₂, hdot_norm, hprod_le, hmin1, hmin2, hcoord⟩

end GaussReduction

section LemmaC3

private lemma primitive_collinear_eq_or_neg
    {x₀ x : ℤ × ℤ} (h₀ : Int.gcd x₀.1 x₀.2 = 1) (hx : Int.gcd x.1 x.2 = 1)
    (hdet : x₀.1 * x.2 - x₀.2 * x.1 = 0) :
    x = x₀ ∨ x = (-x₀.1, -x₀.2) := by
  have heq : x₀.1 * x.2 = x₀.2 * x.1 := by linarith
  by_cases ha0 : x₀.1 = 0
  · rw [ha0, zero_mul] at heq
    have hb_abs : x₀.2.natAbs = 1 := by
      simpa [ha0] using h₀
    have hb_ne : x₀.2 ≠ 0 := by
      intro h
      rw [h] at hb_abs
      norm_num at hb_abs
    have hc0 : x.1 = 0 := (mul_eq_zero.mp heq.symm).resolve_left hb_ne
    have hd_abs : x.2.natAbs = 1 := by
      simpa [hc0] using hx
    have hbd : x.2 = x₀.2 ∨ x.2 = -x₀.2 := by
      rw [← Int.natAbs_eq_natAbs_iff, hd_abs, hb_abs]
    rcases hbd with h | h
    · left; exact Prod.ext (by rw [hc0, ha0]) h
    · right; exact Prod.ext (by rw [hc0, ha0]; ring) h
  · have hcop0 : IsCoprime x₀.1 x₀.2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact h₀
    have hcopx : IsCoprime x.1 x.2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hx
    have hdvd1 : x₀.1 ∣ x.1 := by
      have hd : x₀.1 ∣ x₀.2 * x.1 := ⟨x.2, heq.symm⟩
      exact hcop0.dvd_of_dvd_mul_left hd
    have hdvd2 : x.1 ∣ x₀.1 := by
      have hd : x.1 ∣ x.2 * x₀.1 := ⟨x₀.2, by linarith⟩
      exact hcopx.dvd_of_dvd_mul_left hd
    have hca : x.1 = x₀.1 ∨ x.1 = -x₀.1 := by
      have hna : x.1.natAbs = x₀.1.natAbs :=
        Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd2) (Int.natAbs_dvd_natAbs.mpr hdvd1)
      exact Int.natAbs_eq_natAbs_iff.mp hna
    rcases hca with h | h
    · rw [h] at heq
      have hdb : x.2 = x₀.2 := mul_left_cancel₀ ha0 (by linarith)
      left; exact Prod.ext h hdb
    · rw [h] at heq
      have hdb : x.2 = -x₀.2 := mul_left_cancel₀ ha0 (by linarith)
      right; exact Prod.ext h hdb

/-- **Lemma C.3 (Primitive points of a sublattice in a strip)**:
Karalis-Cleveland Zenodo v4, page 180. -/
theorem primitive_sublattice_strip_card
    (m : ℕ) (hm : 1 ≤ m) (α U₁ : ℝ) (hU₁ : 0 < U₁)
    (Λ : AddSubgroup (ℤ × ℤ))
    (hidx : ∃ b₁ b₂ : ℤ × ℤ, |b₁.1 * b₂.2 - b₁.2 * b₂.1| = (m : ℤ) ∧
      ∀ x ∈ Λ, ∃ k₁ k₂ : ℤ, x = (k₁ * b₁.1 + k₂ * b₂.1, k₁ * b₁.2 + k₂ * b₂.2))
    (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, x ∈ Λ ∧ Int.gcd x.1 x.2 = 1 ∧
      |(x.2 : ℝ)| ≤ U₁ ∧ |(x.1 : ℝ) + (x.2 : ℝ) * α| ≤ 16) :
    (S.card : ℝ) ≤ 2 + 512 * U₁ / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  by_cases hcol : ∀ x ∈ S, ∀ y ∈ S, x.1 * y.2 - x.2 * y.1 = 0
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hsub : S ⊆ ({x₀, (-x₀.1, -x₀.2)} : Finset (ℤ × ℤ)) := by
        intro x hx
        have h := primitive_collinear_eq_or_neg (hS x₀ hx₀).2.1 (hS x hx).2.1 (hcol x₀ hx₀ x hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact h
      have hcard : S.card ≤ 2 := by
        calc
          S.card ≤ ({x₀, (-x₀.1, -x₀.2)} : Finset (ℤ × ℤ)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      have hnonneg : 0 ≤ 512 * U₁ / (m : ℝ) := by positivity
      linarith
  · push Not at hcol
    obtain ⟨x₁, hx₁, x₂, hx₂, hdet_x⟩ := hcol
    obtain ⟨b₁, b₂, hb_det, hb_span⟩ := hidx
    let T : ℤ × ℤ → ℝ × ℝ := fun x => (((x.1 : ℝ) + (x.2 : ℝ) * α) / 16, (x.2 : ℝ) / U₁)
    have hT_inj : Function.Injective T := by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp [T] at h1 h2
      have huR : (x.2 : ℝ) = (y.2 : ℝ) := (div_left_inj₀ (ne_of_gt hU₁)).mp h2
      have hu : x.2 = y.2 := Int.cast_injective huR
      rw [huR] at h1
      have hjR : (x.1 : ℝ) = (y.1 : ℝ) := by linarith
      have hj : x.1 = y.1 := Int.cast_injective hjR
      exact Prod.ext hj hu
    have hT_lin : ∀ k₁ k₂ : ℤ,
        T (k₁ * b₁.1 + k₂ * b₂.1, k₁ * b₁.2 + k₂ * b₂.2) = k₁ • T b₁ + k₂ • T b₂ := by
      intro k₁ k₂
      apply Prod.ext
      · simp only [T, Prod.fst_add, zsmul_prod_fst]
        push_cast
        ring
      · simp only [T, Prod.snd_add, zsmul_prod_snd]
        push_cast
        ring
    have hT_det : ∀ p q : ℤ × ℤ, det2 (T p) (T q) =
        ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) / (16 * U₁) := by
      intro p q
      unfold det2
      dsimp [T]
      push_cast
      ring
    set v₁ : ℝ × ℝ := T b₁
    set v₂ : ℝ × ℝ := T b₂
    have hD_eq : |det2 v₁ v₂| = (m : ℝ) / (16 * U₁) := by
      rw [hT_det b₁ b₂, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * U₁)]
      have hcast : |((b₁.1 * b₂.2 - b₁.2 * b₂.1 : ℤ) : ℝ)| = (m : ℝ) := by
        rw [← Int.cast_abs, hb_det]
        simp
      rw [hcast]
    have hD_pos : 0 < |det2 v₁ v₂| := by
      rw [hD_eq]
      positivity
    obtain ⟨a, b, c, d, hunim, hu₁_ne, hu₂_ne, hu₁_le_u₂, _hdot, _hprod, _hmin1, hmin2, hcoord⟩ :=
      gauss_reduce_2d v₁ v₂ hD_pos
    set u₁ : ℝ × ℝ := a • v₁ + b • v₂
    set u₂ : ℝ × ℝ := c • v₁ + d • v₂
    have hS_repr : ∀ x ∈ S, ∃ p : ℤ × ℤ, T x = p.1 • u₁ + p.2 • u₂ := by
      intro x hx
      obtain ⟨k₁, k₂, hxk⟩ := hb_span x (hS x hx).1
      obtain ⟨m₁, m₂, hrep⟩ := unimodular_repr v₁ v₂ hunim k₁ k₂
      refine ⟨(m₁, m₂), ?_⟩
      rw [hxk, hT_lin k₁ k₂, hrep]
    have hS_norm : ∀ x ∈ S, euclidNorm (T x) ≤ Real.sqrt 2 := by
      intro x hx
      have h1 : |((x.1 : ℝ) + (x.2 : ℝ) * α) / 16| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_one (by norm_num)]
        exact (hS x hx).2.2.2
      have h2 : |(x.2 : ℝ) / U₁| ≤ 1 := by
        rw [abs_div, abs_of_pos hU₁, div_le_one hU₁]
        exact (hS x hx).2.2.1
      have hsq : euclidSq (T x) ≤ 2 := by
        unfold euclidSq
        dsimp [T]
        nlinarith [sq_abs (((x.1 : ℝ) + (x.2 : ℝ) * α) / 16), sq_abs ((x.2 : ℝ) / U₁),
          abs_nonneg (((x.1 : ℝ) + (x.2 : ℝ) * α) / 16), abs_nonneg ((x.2 : ℝ) / U₁)]
      exact Real.sqrt_le_sqrt hsq
    -- Show euclidNorm u₂ ≤ √2 using the two non-collinear points x₁, x₂ ∈ S
    have hu₂_le_sqrt2 : euclidNorm u₂ ≤ Real.sqrt 2 := by
      obtain ⟨⟨p₁, p₂⟩, hp⟩ := hS_repr x₁ hx₁
      obtain ⟨⟨q₁, q₂⟩, hq⟩ := hS_repr x₂ hx₂
      have hdet_Tx : det2 (T x₁) (T x₂) ≠ 0 := by
        rw [hT_det x₁ x₂]
        have hnum : ((x₁.1 * x₂.2 - x₁.2 * x₂.1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet_x
        exact div_ne_zero hnum (by positivity)
      rw [hp, hq, det2_linComb u₁ u₂ p₁ p₂ q₁ q₂] at hdet_Tx
      have hnotboth : ¬ (p₂ = 0 ∧ q₂ = 0) := by
        rintro ⟨rfl, rfl⟩
        simp at hdet_Tx
      by_cases hp₂ : p₂ ≠ 0
      · calc
          euclidNorm u₂ ≤ euclidNorm (p₁ • u₁ + p₂ • u₂) := hmin2 p₁ p₂ hp₂
          _ = euclidNorm (T x₁) := by rw [← hp]
          _ ≤ Real.sqrt 2 := hS_norm x₁ hx₁
      · push Not at hp₂
        have hq₂ : q₂ ≠ 0 := fun h => hnotboth ⟨hp₂, h⟩
        calc
          euclidNorm u₂ ≤ euclidNorm (q₁ • u₁ + q₂ • u₂) := hmin2 q₁ q₂ hq₂
          _ = euclidNorm (T x₂) := by rw [← hq]
          _ ≤ Real.sqrt 2 := hS_norm x₂ hx₂
    have hu₁_le_sqrt2 : euclidNorm u₁ ≤ Real.sqrt 2 := le_trans hu₁_le_u₂ hu₂_le_sqrt2
    have hu₁_pos : 0 < euclidNorm u₁ := euclidNorm_pos_of_ne_zero hu₁_ne
    have hu₂_pos : 0 < euclidNorm u₂ := euclidNorm_pos_of_ne_zero hu₂_ne
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    set B₁ : ℝ := 2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u₁)
    set B₂ : ℝ := 2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u₂)
    set M₁ : ℕ := ⌊B₁⌋₊
    set M₂ : ℕ := ⌊B₂⌋₊
    let coord : ℤ × ℤ → ℤ × ℤ := fun x =>
      if h : ∃ p : ℤ × ℤ, T x = p.1 • u₁ + p.2 • u₂ then Classical.choose h else (0, 0)
    have hcoord_spec : ∀ x ∈ S, T x = (coord x).1 • u₁ + (coord x).2 • u₂ := by
      intro x hx
      dsimp only [coord]
      split_ifs with h
      · exact Classical.choose_spec h
      · exact absurd (hS_repr x hx) h
    let target : Finset (ℤ × ℤ) :=
      Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ) ×ˢ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ)
    have hmaps : ∀ x ∈ S, coord x ∈ target := by
      intro x hx
      have hspec := hcoord_spec x hx
      have hnorm : euclidNorm ((coord x).1 • u₁ + (coord x).2 • u₂) ≤ Real.sqrt 2 := by
        rw [← hspec]
        exact hS_norm x hx
      have ⟨hb1, hb2⟩ := hcoord (coord x).1 (coord x).2 (Real.sqrt 2) hsqrt2_pos hnorm
      have hn1 : (coord x).1.natAbs ≤ M₁ := by
        apply Nat.le_floor
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact hb1
      have hn2 : (coord x).2.natAbs ≤ M₂ := by
        apply Nat.le_floor
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact hb2
      have hI1 : -(M₁ : ℤ) ≤ (coord x).1 ∧ (coord x).1 ≤ (M₁ : ℤ) := by
        have hle1 : |(coord x).1| ≤ (M₁ : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hn1
        exact abs_le.mp hle1
      have hI2 : -(M₂ : ℤ) ≤ (coord x).2 ∧ (coord x).2 ≤ (M₂ : ℤ) := by
        have hle2 : |(coord x).2| ≤ (M₂ : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hn2
        exact abs_le.mp hle2
      simp only [target, Finset.mem_product, Finset.mem_Icc]
      exact ⟨hI1, hI2⟩
    have hinj : Set.InjOn coord S := by
      intro x hx y hy hxy
      apply hT_inj
      rw [hcoord_spec x hx, hcoord_spec y hy, hxy]
    have hcard_le : S.card ≤ target.card :=
      Finset.card_le_card_of_injOn coord hmaps hinj
    have htarget_card : target.card = (2 * M₁ + 1) * (2 * M₂ + 1) := by
      dsimp [target]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have h1 : ((M₁ : ℤ) + 1 - -(M₁ : ℤ)).toNat = 2 * M₁ + 1 := by omega
      have h2 : ((M₂ : ℤ) + 1 - -(M₂ : ℤ)).toNat = 2 * M₂ + 1 := by omega
      rw [h1, h2]
    have h4_div_sqrt3 : 4 / Real.sqrt 3 ≤ 3 := by
      rw [div_le_iff₀ hsqrt3_pos]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hnn : 0 ≤ 3 * Real.sqrt 3 := by positivity
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hnn] at hs
    have hfactor : ∀ (u : ℝ × ℝ), 0 < euclidNorm u → euclidNorm u ≤ Real.sqrt 2 →
        2 * (⌊2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u)⌋₊ : ℝ) + 1 ≤
          4 * Real.sqrt 2 / euclidNorm u := by
      intro u hu_pos hu_le
      have hfl : (⌊2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u)⌋₊ : ℝ) ≤
          2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u) :=
        Nat.floor_le (by positivity)
      have h1_le : 1 ≤ Real.sqrt 2 / euclidNorm u := (one_le_div hu_pos).mpr hu_le
      have hstep : 2 * (2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u)) +
          Real.sqrt 2 / euclidNorm u =
          ((4 / Real.sqrt 3) + 1) * (Real.sqrt 2 / euclidNorm u) := by
        field_simp [ne_of_gt hsqrt3_pos, ne_of_gt hu_pos]
        ring
      have hstep2 : ((4 / Real.sqrt 3) + 1) * (Real.sqrt 2 / euclidNorm u) ≤
          4 * (Real.sqrt 2 / euclidNorm u) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc
        2 * (⌊2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u)⌋₊ : ℝ) + 1
            ≤ 2 * (2 * Real.sqrt 2 / (Real.sqrt 3 * euclidNorm u)) +
                Real.sqrt 2 / euclidNorm u := by linarith
        _ = ((4 / Real.sqrt 3) + 1) * (Real.sqrt 2 / euclidNorm u) := hstep
        _ ≤ 4 * (Real.sqrt 2 / euclidNorm u) := hstep2
        _ = 4 * Real.sqrt 2 / euclidNorm u := by ring
    have hf1 := hfactor u₁ hu₁_pos hu₁_le_sqrt2
    have hf2 := hfactor u₂ hu₂_pos hu₂_le_sqrt2
    have hD_le_prod : (m : ℝ) / (16 * U₁) ≤ euclidNorm u₁ * euclidNorm u₂ := by
      have hdet_u : |det2 u₁ u₂| = |det2 v₁ v₂| := by
        rw [det2_linComb v₁ v₂ a b c d, abs_mul]
        have hc : |((a * d - b * c : ℤ) : ℝ)| = 1 := by
          rw [← Int.cast_abs, hunim]
          simp
        rw [hc, one_mul]
      rw [← hD_eq, ← hdet_u]
      exact abs_det2_le u₁ u₂
    have hcard_R : (S.card : ℝ) ≤ (2 * (M₁ : ℝ) + 1) * (2 * (M₂ : ℝ) + 1) := by
      have h1 : (S.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard_le
      rw [htarget_card] at h1
      push_cast at h1
      exact h1
    have hfinal : (S.card : ℝ) ≤ 512 * U₁ / (m : ℝ) := by
      calc
        (S.card : ℝ) ≤ (2 * (M₁ : ℝ) + 1) * (2 * (M₂ : ℝ) + 1) := hcard_R
        _ ≤ (4 * Real.sqrt 2 / euclidNorm u₁) * (4 * Real.sqrt 2 / euclidNorm u₂) :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
        _ = 32 / (euclidNorm u₁ * euclidNorm u₂) := by
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            field_simp [ne_of_gt hu₁_pos, ne_of_gt hu₂_pos]
            nlinarith
        _ ≤ 32 / ((m : ℝ) / (16 * U₁)) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_le_prod
        _ = 512 * U₁ / (m : ℝ) := by
            field_simp [ne_of_gt hU₁, ne_of_gt hm_pos]
            ring
    linarith

/-- Subgroup of `ℤ × ℤ` cut out by linear congruences modulo each prime factor of `b'`. -/
def primeLinesSubgroup (b' : ℕ) (γ₁ γ₂ : ℕ → ℤ) : AddSubgroup (ℤ × ℤ) :=
  { carrier := {x : ℤ × ℤ | ∀ p ∈ b'.primeFactors, (p : ℤ) ∣ γ₁ p * x.1 + γ₂ p * x.2}
  , zero_mem' := by intro p _hp; simp
  , add_mem' := by
      intro x y hx hy p hp
      have h1 := hx p hp
      have h2 := hy p hp
      have heq : γ₁ p * (x + y).1 + γ₂ p * (x + y).2 =
          (γ₁ p * x.1 + γ₂ p * x.2) + (γ₁ p * y.1 + γ₂ p * y.2) := by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      rw [heq]
      exact dvd_add h1 h2
  , neg_mem' := by
      intro x hx p hp
      have h1 := hx p hp
      have heq : γ₁ p * (-x).1 + γ₂ p * (-x).2 = -(γ₁ p * x.1 + γ₂ p * x.2) := by
        simp only [Prod.fst_neg, Prod.snd_neg]
        ring
      rw [heq]
      exact dvd_neg.mpr h1 }

private lemma prime_int_dvd_mul {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  have hN : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul.mp hN with hx | hy
  · left; exact Int.ofNat_dvd_left.mpr hx
  · right; exact Int.ofNat_dvd_left.mpr hy

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {Q : Finset ℕ}
    (h : p ∣ ∏ q ∈ Q, q) : ∃ q ∈ Q, p ∣ q := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hp.ne_one
  | @insert q Q' hqQ' ih =>
    rw [Finset.prod_insert hqQ'] at h
    rcases hp.dvd_mul.mp h with hpq | hpQ'
    · exact ⟨q, Finset.mem_insert_self q Q', hpq⟩
    · obtain ⟨r, hrQ', hpr⟩ := ih hpQ'
      exact ⟨r, Finset.mem_insert_of_mem hrQ', hpr⟩

private lemma bezout_prime_not_dvd {p : ℕ} (hp : p.Prime) {α : ℤ} (hα : ¬ ((p : ℤ) ∣ α)) :
    ∃ u v : ℤ, u * α + v * (p : ℤ) = 1 := by
  set g : ℕ := Int.gcd (p : ℤ) α
  have hg_dvd_p : g ∣ p := by
    have h := Int.gcd_dvd_left (p : ℤ) α
    exact_mod_cast h
  have hg_dvd_α : (g : ℤ) ∣ α := Int.gcd_dvd_right (p : ℤ) α
  have hg1 : Int.gcd (p : ℤ) α = 1 := by
    rcases hp.eq_one_or_self_of_dvd g hg_dvd_p with h1 | hp'
    · exact h1
    · rw [hp'] at hg_dvd_α
      exact absurd hg_dvd_α hα
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) α
  rw [hg1] at hbez
  simp only [Nat.cast_one] at hbez
  refine ⟨Int.gcdB (p : ℤ) α, Int.gcdA (p : ℤ) α, ?_⟩
  linarith

private lemma sublattice_of_prime_finset
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (γ₁ γ₂ : ℕ → ℤ)
    (hγ : ∀ p ∈ P, ¬ ((p : ℤ) ∣ γ₁ p ∧ (p : ℤ) ∣ γ₂ p)) :
    ∃ b₁ b₂ : ℤ × ℤ,
      b₁.1 * b₂.2 - b₁.2 * b₂.1 = ((∏ p ∈ P, p : ℕ) : ℤ) ∧
      ∀ x : ℤ × ℤ, (∀ p ∈ P, (p : ℤ) ∣ γ₁ p * x.1 + γ₂ p * x.2) →
        ∃ k₁ k₂ : ℤ, x = (k₁ * b₁.1 + k₂ * b₂.1, k₁ * b₁.2 + k₂ * b₂.2) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨(1, 0), (0, 1), by simp, ?_⟩
    intro x _
    exact ⟨x.1, x.2, by ext <;> ring⟩
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hγQ : ∀ q ∈ Q, ¬ ((q : ℤ) ∣ γ₁ q ∧ (q : ℤ) ∣ γ₂ q) :=
      fun q hq => hγ q (Finset.mem_insert_of_mem hq)
    have hγp : ¬ ((p : ℤ) ∣ γ₁ p ∧ (p : ℤ) ∣ γ₂ p) := hγ p (Finset.mem_insert_self p Q)
    obtain ⟨b₁, b₂, hdetQ, hspanQ⟩ := ih hQ hγQ
    set DQ : ℕ := ∏ q ∈ Q, q
    have hp_ndvd_DQ : ¬ ((p : ℤ) ∣ (DQ : ℤ)) := by
      intro hdvd
      have hdvdN : p ∣ DQ := Int.ofNat_dvd.mp hdvd
      obtain ⟨q, hqQ, hpq⟩ := prime_dvd_finset_prod hp hdvdN
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hQ q hqQ)).mp hpq
      subst heq
      exact hpQ hqQ
    set α₁ : ℤ := γ₁ p * b₁.1 + γ₂ p * b₁.2
    set α₂ : ℤ := γ₁ p * b₂.1 + γ₂ p * b₂.2
    have hnotboth : ¬ ((p : ℤ) ∣ α₁ ∧ (p : ℤ) ∣ α₂) := by
      rintro ⟨h1, h2⟩
      have hd1 : (p : ℤ) ∣ (DQ : ℤ) * γ₁ p := by
        have heq : (DQ : ℤ) * γ₁ p = b₂.2 * α₁ - b₁.2 * α₂ := by
          dsimp [α₁, α₂]
          rw [← hdetQ]
          ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hd2 : (p : ℤ) ∣ (DQ : ℤ) * γ₂ p := by
        have heq : (DQ : ℤ) * γ₂ p = -b₂.1 * α₁ + b₁.1 * α₂ := by
          dsimp [α₁, α₂]
          rw [← hdetQ]
          ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hγ1 : (p : ℤ) ∣ γ₁ p := (prime_int_dvd_mul hp hd1).resolve_left hp_ndvd_DQ
      have hγ2 : (p : ℤ) ∣ γ₂ p := (prime_int_dvd_mul hp hd2).resolve_left hp_ndvd_DQ
      exact hγp ⟨hγ1, hγ2⟩
    have hprod_eq : ((∏ q ∈ insert p Q, q : ℕ) : ℤ) = (p : ℤ) * (DQ : ℤ) := by
      rw [Finset.prod_insert hpQ, Nat.cast_mul]
    by_cases h1 : ¬ ((p : ℤ) ∣ α₁)
    · obtain ⟨u, v, huv⟩ := bezout_prime_not_dvd hp h1
      set t : ℤ := -u * α₂
      have ht_dvd : (p : ℤ) ∣ t * α₁ + α₂ := by
        refine ⟨v * α₂, ?_⟩
        dsimp [t]
        linear_combination -α₂ * huv
      refine ⟨((p : ℤ) * b₁.1, (p : ℤ) * b₁.2), (t * b₁.1 + b₂.1, t * b₁.2 + b₂.2), ?_, ?_⟩
      · rw [hprod_eq, ← hdetQ]
        ring
      · intro x hx
        have hxQ : ∀ q ∈ Q, (q : ℤ) ∣ γ₁ q * x.1 + γ₂ q * x.2 :=
          fun q hq => hx q (Finset.mem_insert_of_mem hq)
        have hxp : (p : ℤ) ∣ γ₁ p * x.1 + γ₂ p * x.2 :=
          hx p (Finset.mem_insert_self p Q)
        obtain ⟨k₁, k₂, hxk⟩ := hspanQ x hxQ
        have hcomb_dvd : (p : ℤ) ∣ k₁ * α₁ + k₂ * α₂ := by
          have heq : k₁ * α₁ + k₂ * α₂ = γ₁ p * x.1 + γ₂ p * x.2 := by
            rw [hxk]
            dsimp [α₁, α₂]
            ring
          rw [heq]
          exact hxp
        have hmul_dvd : (p : ℤ) ∣ (k₁ - k₂ * t) * α₁ := by
          have heq : (k₁ - k₂ * t) * α₁ = (k₁ * α₁ + k₂ * α₂) - k₂ * (t * α₁ + α₂) := by ring
          rw [heq]
          exact dvd_sub hcomb_dvd (dvd_mul_of_dvd_right ht_dvd _)
        have hk_dvd : (p : ℤ) ∣ k₁ - k₂ * t := (prime_int_dvd_mul hp hmul_dvd).resolve_right h1
        obtain ⟨r, hr⟩ := hk_dvd
        refine ⟨r, k₂, ?_⟩
        rw [hxk]
        apply Prod.ext
        · dsimp; linear_combination b₁.1 * hr
        · dsimp; linear_combination b₁.2 * hr
    · push Not at h1
      have h2 : ¬ ((p : ℤ) ∣ α₂) := fun h => hnotboth ⟨h1, h⟩
      obtain ⟨u, v, huv⟩ := bezout_prime_not_dvd hp h2
      set t : ℤ := -u * α₁
      have ht_dvd : (p : ℤ) ∣ α₁ + t * α₂ := by
        refine ⟨v * α₁, ?_⟩
        dsimp [t]
        linear_combination -α₁ * huv
      refine ⟨(b₁.1 + t * b₂.1, b₁.2 + t * b₂.2), ((p : ℤ) * b₂.1, (p : ℤ) * b₂.2), ?_, ?_⟩
      · rw [hprod_eq, ← hdetQ]
        ring
      · intro x hx
        have hxQ : ∀ q ∈ Q, (q : ℤ) ∣ γ₁ q * x.1 + γ₂ q * x.2 :=
          fun q hq => hx q (Finset.mem_insert_of_mem hq)
        have hxp : (p : ℤ) ∣ γ₁ p * x.1 + γ₂ p * x.2 :=
          hx p (Finset.mem_insert_self p Q)
        obtain ⟨k₁, k₂, hxk⟩ := hspanQ x hxQ
        have hcomb_dvd : (p : ℤ) ∣ k₁ * α₁ + k₂ * α₂ := by
          have heq : k₁ * α₁ + k₂ * α₂ = γ₁ p * x.1 + γ₂ p * x.2 := by
            rw [hxk]
            dsimp [α₁, α₂]
            ring
          rw [heq]
          exact hxp
        have hmul_dvd : (p : ℤ) ∣ (k₂ - k₁ * t) * α₂ := by
          have heq : (k₂ - k₁ * t) * α₂ = (k₁ * α₁ + k₂ * α₂) - k₁ * (α₁ + t * α₂) := by ring
          rw [heq]
          exact dvd_sub hcomb_dvd (dvd_mul_of_dvd_right ht_dvd _)
        have hk_dvd : (p : ℤ) ∣ k₂ - k₁ * t := (prime_int_dvd_mul hp hmul_dvd).resolve_right h2
        obtain ⟨r, hr⟩ := hk_dvd
        refine ⟨k₁, r, ?_⟩
        rw [hxk]
        apply Prod.ext
        · dsimp; linear_combination b₂.1 * hr
        · dsimp; linear_combination b₂.2 * hr

/-- Helper for Lemma C.3: a squarefree product of prime linear congruences on `ℤ × ℤ`
is contained in a sublattice spanned by a basis `(b₁, b₂)` of determinant `b'`. -/
theorem sublattice_of_prime_lines
    (b' : ℕ) (hb'_sqf : Squarefree b') (hb'_pos : 1 ≤ b')
    (γ₁ γ₂ : ℕ → ℤ)
    (hγ : ∀ p ∈ b'.primeFactors, ¬ ((p : ℤ) ∣ γ₁ p ∧ (p : ℤ) ∣ γ₂ p)) :
    ∃ b₁ b₂ : ℤ × ℤ, |b₁.1 * b₂.2 - b₁.2 * b₂.1| = (b' : ℤ) ∧
      ∀ x ∈ primeLinesSubgroup b' γ₁ γ₂,
        ∃ k₁ k₂ : ℤ, x = (k₁ * b₁.1 + k₂ * b₂.1, k₁ * b₁.2 + k₂ * b₂.2) := by
  have _ := hb'_pos
  have hP : ∀ p ∈ b'.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨b₁, b₂, hdet, hspan⟩ := sublattice_of_prime_finset b'.primeFactors hP γ₁ γ₂ hγ
  have hprod : ∏ p ∈ b'.primeFactors, p = b' := Nat.prod_primeFactors_of_squarefree hb'_sqf
  refine ⟨b₁, b₂, ?_, ?_⟩
  · rw [hdet, hprod, abs_of_nonneg (Int.natCast_nonneg b')]
  · intro x hx
    exact hspan x hx

end LemmaC3

section RationalApproxC30

private lemma abs_sub_round_le_abs_sub (x : ℝ) (k : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
  by_cases hkr : k = round x
  · rw [hkr]
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff_int : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs (sub_ne_zero.mpr hkr)
    have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by exact_mod_cast hdiff_int
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (k : ℝ) - (round x : ℝ) = -((x - (k : ℝ))) + (x - (round x : ℝ)) := by ring
      rw [heq]
      calc
        |-((x - (k : ℝ))) + (x - (round x : ℝ))|
            ≤ |-((x - (k : ℝ)))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (k : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    linarith

private lemma coprime_of_unimodular {a b c d : ℤ} (h : |a * d - b * c| = 1) :
    Nat.Coprime a.natAbs b.natAbs := by
  have hg_dvd : (Int.gcd a b : ℤ) ∣ a * d - b * c :=
    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) d)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) c)
  have hg_dvd1 : (Int.gcd a b : ℤ) ∣ 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
    · rwa [h1] at hg_dvd
    · rw [h1] at hg_dvd
      exact dvd_neg.mp hg_dvd
  have hgnat : Int.gcd a b ∣ 1 := Int.ofNat_dvd.mp hg_dvd1
  have hg1 : Int.gcd a b = 1 := Nat.dvd_one.mp hgnat
  simpa [Int.gcd, Nat.Coprime] using hg1

/-- **Rational approximation `(C.30)` from `(G1#)`**:
Karalis-Cleveland Zenodo v4, page 185. -/
theorem rational_approx_C30
    (Y : ℝ) (hY : 16 ≤ Y) (α : ℝ) (p_e : ℕ) (hpe : p_e.Prime)
    (hG1 : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ ((49 : ℝ) / 100) →
      Y ^ (-(51 : ℝ) / 100) < |(l : ℝ) * α - (round ((l : ℝ) * α) : ℝ)|) :
    ∃ q : ℕ, ∃ c : ℤ,
      Nat.Coprime q c.natAbs ∧
      (Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (4 / Real.sqrt 3) * Y ^ ((51 : ℝ) / 100) ∧
      |(q : ℝ) * α - (c : ℝ)| ≤ (4 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100) ∧
      ¬ ((p_e : ℤ) ∣ c) := by
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  set sY : ℝ := Real.sqrt Y
  have hsY_pos : 0 < sY := Real.sqrt_pos.mpr hY_pos
  have hsY_ge1 : 1 ≤ sY := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hY_ge1
  have hsY_rpow : sY = Y ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow Y
  set v₁ : ℝ × ℝ := (1 / sY, sY * α)
  set v₂ : ℝ × ℝ := (0, -sY)
  have hdet_v : det2 v₁ v₂ = -1 := by
    unfold det2
    dsimp [v₁, v₂]
    field_simp [ne_of_gt hsY_pos]
    ring
  have hD_eq : |det2 v₁ v₂| = 1 := by
    rw [hdet_v]
    norm_num
  have hD_pos : 0 < |det2 v₁ v₂| := by rw [hD_eq]; norm_num
  have hvec_eq : ∀ q c : ℤ,
      q • v₁ + c • v₂ = ((q : ℝ) / sY, sY * ((q : ℝ) * α - (c : ℝ))) := by
    intro q c
    apply Prod.ext
    · simp only [v₁, v₂, Prod.fst_add, zsmul_prod_fst]
      ring
    · simp only [v₁, v₂, Prod.snd_add, zsmul_prod_snd]
      ring
  -- Step 1: Lower bound on every nonzero vector of Γ₀
  have hmin_bound : ∀ q c : ℤ, (q, c) ≠ (0, 0) →
      Y ^ (-(1 : ℝ) / 100) ≤ euclidNorm (q • v₁ + c • v₂) := by
    intro q c hqc
    by_cases hq0 : q = 0
    · have hc0 : c ≠ 0 := fun h => hqc (Prod.ext hq0 h)
      have hc_abs : (1 : ℝ) ≤ |(c : ℝ)| := by
        have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
        exact_mod_cast this
      have hy_rpow : Y ^ (-(1 : ℝ) / 100) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hY_ge1 (by norm_num)
      have h2 : sY * |(c : ℝ)| ≤ euclidNorm (q • v₁ + c • v₂) := by
        calc
          sY * |(c : ℝ)| = |(q • v₁ + c • v₂).2| := by
            rw [hvec_eq, hq0]
            simp [abs_mul, abs_of_pos hsY_pos]
          _ ≤ euclidNorm (q • v₁ + c • v₂) := abs_snd_le_euclidNorm _
      nlinarith
    · set l : ℕ := q.natAbs
      have hl_pos : 1 ≤ l := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hq0)
      have hq_abs : |(q : ℝ)| = (l : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        simp [l]
      by_cases hl_le : (l : ℝ) ≤ Y ^ ((49 : ℝ) / 100)
      · have hdist : |(l : ℝ) * α - (round ((l : ℝ) * α) : ℝ)| ≤ |(q : ℝ) * α - (c : ℝ)| := by
          rcases le_or_gt 0 q with hq_nn | hq_neg
          · have hq_nnR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_nn
            have hql : (q : ℝ) = (l : ℝ) := by
              rw [← hq_abs, abs_of_nonneg hq_nnR]
            rw [hql]
            exact abs_sub_round_le_abs_sub ((l : ℝ) * α) c
          · have hq_negR : (q : ℝ) < 0 := by exact_mod_cast hq_neg
            have hql : (q : ℝ) = -(l : ℝ) := by
              have h1 : -(q : ℝ) = (l : ℝ) := by
                rw [← hq_abs, abs_of_neg hq_negR]
              linarith
            rw [hql]
            have heq : |-(l : ℝ) * α - (c : ℝ)| = |(l : ℝ) * α - ((-c : ℤ) : ℝ)| := by
              rw [← abs_neg]
              push_cast
              ring_nf
            rw [heq]
            exact abs_sub_round_le_abs_sub ((l : ℝ) * α) (-c)
        have hG := lt_of_lt_of_le (hG1 l hl_pos hl_le) hdist
        have h2 : sY * |(q : ℝ) * α - (c : ℝ)| ≤ euclidNorm (q • v₁ + c • v₂) := by
          calc
            sY * |(q : ℝ) * α - (c : ℝ)| = |(q • v₁ + c • v₂).2| := by
              rw [hvec_eq]
              simp [abs_mul, abs_of_pos hsY_pos]
            _ ≤ euclidNorm (q • v₁ + c • v₂) := abs_snd_le_euclidNorm _
        have hrpow_mul : Y ^ (-(1 : ℝ) / 100) = sY * Y ^ (-(51 : ℝ) / 100) := by
          rw [hsY_rpow, ← Real.rpow_add hY_pos]
          congr 1
          norm_num
        rw [hrpow_mul]
        exact le_trans (le_of_lt (mul_lt_mul_of_pos_left hG hsY_pos)) h2
      · push Not at hl_le
        have h1 : |(q : ℝ)| / sY ≤ euclidNorm (q • v₁ + c • v₂) := by
          calc
            |(q : ℝ)| / sY = |(q • v₁ + c • v₂).1| := by
              rw [hvec_eq]
              simp [abs_div, abs_of_pos hsY_pos]
            _ ≤ euclidNorm (q • v₁ + c • v₂) := abs_fst_le_euclidNorm _
        have hrpow_div : Y ^ (-(1 : ℝ) / 100) = Y ^ ((49 : ℝ) / 100) / sY := by
          rw [hsY_rpow, ← Real.rpow_sub hY_pos]
          congr 1
          norm_num
        rw [hrpow_div]
        have hstep : Y ^ ((49 : ℝ) / 100) / sY ≤ |(q : ℝ)| / sY := by
          apply div_le_div_of_nonneg_right (by linarith [hq_abs]) (le_of_lt hsY_pos)
        exact le_trans hstep h1
  -- Step 2: Apply Gauss 2D lattice reduction
  obtain ⟨q₁, c₁, q₂, c₂, hunim, hu₁_ne, hu₂_ne, hu₁_le_u₂, _hdot, hprod, _hmin1, _hmin2, _hcoord⟩ :=
    gauss_reduce_2d v₁ v₂ hD_pos
  set u₁ : ℝ × ℝ := q₁ • v₁ + c₁ • v₂
  set u₂ : ℝ × ℝ := q₂ • v₁ + c₂ • v₂
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hqc1_ne : (q₁, c₁) ≠ (0, 0) := by
    intro h0
    have hq0 : q₁ = 0 := congrArg Prod.fst h0
    have hc0 : c₁ = 0 := congrArg Prod.snd h0
    rw [hq0, hc0] at hunim
    norm_num at hunim
  have hu₁_ge : Y ^ (-(1 : ℝ) / 100) ≤ euclidNorm u₁ := hmin_bound q₁ c₁ hqc1_ne
  have hu₁_pos : 0 < euclidNorm u₁ := euclidNorm_pos_of_ne_zero hu₁_ne
  have hu₂_le : euclidNorm u₂ ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by
    rw [hD_eq, mul_one] at hprod
    have h1 : Y ^ (-(1 : ℝ) / 100) * euclidNorm u₂ ≤ 2 / Real.sqrt 3 :=
      le_trans (mul_le_mul_of_nonneg_right hu₁_ge (euclidNorm_nonneg u₂)) hprod
    have hinv : Y ^ ((1 : ℝ) / 100) * Y ^ (-(1 : ℝ) / 100) = 1 := by
      rw [← Real.rpow_add hY_pos]
      norm_num
    have hpos1 : 0 < Y ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hY_pos _
    have h2 : Y ^ ((1 : ℝ) / 100) * (Y ^ (-(1 : ℝ) / 100) * euclidNorm u₂) ≤
        Y ^ ((1 : ℝ) / 100) * (2 / Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hpos1)
    have hlhs : Y ^ ((1 : ℝ) / 100) * (Y ^ (-(1 : ℝ) / 100) * euclidNorm u₂) = euclidNorm u₂ := by
      rw [← mul_assoc, hinv, one_mul]
    rw [hlhs] at h2
    linarith
  have hu₁_le : euclidNorm u₁ ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) :=
    le_trans hu₁_le_u₂ hu₂_le
  -- Step 3: Lower bound max(|q₁|, |q₂|) ≥ (√3 / 4) * Y^0.49
  have hmax_q : (Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100) ≤ max |(q₁ : ℝ)| |(q₂ : ℝ)| := by
    have hdet_u : |det2 u₁ u₂| = 1 := by
      rw [det2_linComb v₁ v₂ q₁ c₁ q₂ c₂, abs_mul, hD_eq, mul_one]
      have : |((q₁ * c₂ - c₁ * q₂ : ℤ) : ℝ)| = 1 := by
        rw [← Int.cast_abs]
        have h1 : |q₁ * c₂ - c₁ * q₂| = 1 := by
          simpa [mul_comm] using hunim
        rw [h1]
        simp
      exact this
    have hu1_1 : |u₁.1| = |(q₁ : ℝ)| / sY := by
      rw [show u₁ = ((q₁ : ℝ) / sY, sY * ((q₁ : ℝ) * α - (c₁ : ℝ))) from hvec_eq q₁ c₁]
      simp [abs_div, abs_of_pos hsY_pos]
    have hu2_1 : |u₂.1| = |(q₂ : ℝ)| / sY := by
      rw [show u₂ = ((q₂ : ℝ) / sY, sY * ((q₂ : ℝ) * α - (c₂ : ℝ))) from hvec_eq q₂ c₂]
      simp [abs_div, abs_of_pos hsY_pos]
    have hu1_2 : |u₁.2| ≤ euclidNorm u₂ := le_trans (abs_snd_le_euclidNorm u₁) hu₁_le_u₂
    have hu2_2 : |u₂.2| ≤ euclidNorm u₂ := abs_snd_le_euclidNorm u₂
    have htri : (1 : ℝ) ≤ |u₁.1| * |u₂.2| + |u₁.2| * |u₂.1| := by
      rw [← hdet_u]
      unfold det2
      calc
        |u₁.1 * u₂.2 - u₁.2 * u₂.1| ≤ |u₁.1 * u₂.2| + |u₁.2 * u₂.1| := abs_sub _ _
        _ = |u₁.1| * |u₂.2| + |u₁.2| * |u₂.1| := by rw [abs_mul, abs_mul]
    set M : ℝ := max |(q₁ : ℝ)| |(q₂ : ℝ)|
    have hq1_le_M : |(q₁ : ℝ)| ≤ M := le_max_left _ _
    have hq2_le_M : |(q₂ : ℝ)| ≤ M := le_max_right _ _
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) hq1_le_M
    have hstep1 : (1 : ℝ) ≤ 2 * M * (euclidNorm u₂ / sY) := by
      have ha : |u₁.1| * |u₂.2| ≤ (M / sY) * euclidNorm u₂ := by
        rw [hu1_1]
        exact mul_le_mul (div_le_div_of_nonneg_right hq1_le_M (le_of_lt hsY_pos))
          hu2_2 (abs_nonneg _) (by positivity)
      have hb : |u₁.2| * |u₂.1| ≤ euclidNorm u₂ * (M / sY) := by
        rw [hu2_1]
        exact mul_le_mul hu1_2 (div_le_div_of_nonneg_right hq2_le_M (le_of_lt hsY_pos))
          (by positivity) (euclidNorm_nonneg _)
      have hsum : (M / sY) * euclidNorm u₂ + euclidNorm u₂ * (M / sY) =
          2 * M * (euclidNorm u₂ / sY) := by ring
      have : |u₁.1| * |u₂.2| + |u₁.2| * |u₂.1| ≤ 2 * M * (euclidNorm u₂ / sY) := by linarith
      exact le_trans htri this
    have hu2_div : euclidNorm u₂ / sY ≤ (2 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100) := by
      calc
        euclidNorm u₂ / sY ≤ ((2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100)) / sY :=
          div_le_div_of_nonneg_right hu₂_le (le_of_lt hsY_pos)
        _ = (2 / Real.sqrt 3) * (Y ^ ((1 : ℝ) / 100) / Y ^ ((1 : ℝ) / 2)) := by
            rw [hsY_rpow]; ring
        _ = (2 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100) := by
            rw [← Real.rpow_sub hY_pos]
            congr 2
            norm_num
    have hstep2 : (1 : ℝ) ≤ 2 * M * ((2 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100)) :=
      le_trans hstep1 (mul_le_mul_of_nonneg_left hu2_div (by positivity))
    have hmul_pos : 0 < (Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100) := by positivity
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hmul_pos)
    have hrpow_id : Y ^ ((49 : ℝ) / 100) * Y ^ (-(49 : ℝ) / 100) = 1 := by
      rw [← Real.rpow_add hY_pos]
      norm_num
    have hrhs : ((Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100)) *
        (2 * M * ((2 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100))) = M := by
      have h1 : ((Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100)) *
          (2 * M * ((2 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100))) =
          ((Real.sqrt 3 / 4) * (4 / Real.sqrt 3)) *
            (Y ^ ((49 : ℝ) / 100) * Y ^ (-(49 : ℝ) / 100)) * M := by ring
      rw [h1, hrpow_id]
      field_simp [ne_of_gt hsqrt3_pos]
    rw [mul_one, hrhs] at hstep3
    exact hstep3
  -- Step 4: Order the two basis elements so |Q₀| ≥ |Q₁|
  have hex_ordered : ∃ (Q₀ C₀ Q₁ C₁ : ℤ),
      |Q₀ * C₁ - Q₁ * C₀| = 1 ∧
      (Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100) ≤ |(Q₀ : ℝ)| ∧
      euclidNorm (Q₀ • v₁ + C₀ • v₂) ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) ∧
      euclidNorm (Q₁ • v₁ + C₁ • v₂) ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by
    by_cases hord : |(q₂ : ℝ)| ≤ |(q₁ : ℝ)|
    · refine ⟨q₁, c₁, q₂, c₂, ?_, ?_, hu₁_le, hu₂_le⟩
      · simpa [mul_comm] using hunim
      · rwa [max_eq_left hord] at hmax_q
    · push Not at hord
      refine ⟨q₂, c₂, q₁, c₁, ?_, ?_, hu₂_le, hu₁_le⟩
      · rw [← abs_neg]
        have heq : -(q₂ * c₁ - q₁ * c₂) = q₁ * c₂ - c₁ * q₂ := by ring
        rw [heq]
        simpa [mul_comm] using hunim
      · rwa [max_eq_right (le_of_lt hord)] at hmax_q
  obtain ⟨Q₀, C₀, Q₁, C₁, hQC_unim, hQ₀_ge, hU₀_le, hU₁_le⟩ := hex_ordered
  -- Step 5: Pick signed pair (q', c') avoiding p_e ∣ c'
  have hex_signed : ∃ q' c' : ℤ,
      Nat.Coprime q'.natAbs c'.natAbs ∧
      (Real.sqrt 3 / 4) * Y ^ ((49 : ℝ) / 100) ≤ |(q' : ℝ)| ∧
      euclidNorm (q' • v₁ + c' • v₂) ≤ (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) ∧
      ¬ ((p_e : ℤ) ∣ c') := by
    by_cases hpe0 : ¬ ((p_e : ℤ) ∣ C₀)
    · refine ⟨Q₀, C₀, coprime_of_unimodular (by simpa [mul_comm] using hQC_unim), hQ₀_ge, ?_, hpe0⟩
      have hpos : 0 ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by positivity
      have h24 : (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) =
          2 * ((2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100)) := by ring
      linarith
    · push Not at hpe0
      have hpe1 : ¬ ((p_e : ℤ) ∣ C₁) := by
        intro hC1
        have hdvd : (p_e : ℤ) ∣ Q₀ * C₁ - Q₁ * C₀ :=
          dvd_sub (dvd_mul_of_dvd_right hC1 _) (dvd_mul_of_dvd_right hpe0 _)
        have hdvd1 : (p_e : ℤ) ∣ 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hQC_unim with h1 | h1
          · rwa [h1] at hdvd
          · rw [h1] at hdvd; exact dvd_neg.mp hdvd
        have hle1 : p_e ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one (Int.ofNat_dvd.mp hdvd1)
        exact absurd hle1 (not_le.mpr hpe.one_lt)
      set ε : ℤ := if 0 ≤ Q₀ * Q₁ then 1 else -1
      have hε_cases : ε = 1 ∨ ε = -1 := by
        dsimp [ε]
        split_ifs <;> simp
      have hε_abs : |(ε : ℝ)| = 1 := by
        rcases hε_cases with h | h <;> rw [h] <;> norm_num
      set q' : ℤ := Q₀ + ε * Q₁
      set c' : ℤ := C₀ + ε * C₁
      have hunim' : |q' * C₁ - Q₁ * c'| = 1 := by
        have heq : q' * C₁ - Q₁ * c' = Q₀ * C₁ - Q₁ * C₀ := by
          dsimp [q', c']
          ring
        rw [heq]
        exact hQC_unim
      have hq'_ge : |(Q₀ : ℝ)| ≤ |(q' : ℝ)| := by
        have hsq : (Q₀ : ℝ) ^ 2 ≤ (q' : ℝ) ^ 2 := by
          have hq'R : (q' : ℝ) = (Q₀ : ℝ) + (ε : ℝ) * (Q₁ : ℝ) := by
            dsimp [q']; push_cast; ring
          rw [hq'R]
          dsimp [ε]
          split_ifs with hsign
          · have hsignR : (0 : ℝ) ≤ (Q₀ : ℝ) * (Q₁ : ℝ) := by exact_mod_cast hsign
            push_cast
            nlinarith [sq_nonneg (Q₁ : ℝ)]
          · push Not at hsign
            have hsignR : (Q₀ : ℝ) * (Q₁ : ℝ) < 0 := by exact_mod_cast hsign
            push_cast
            nlinarith [sq_nonneg (Q₁ : ℝ)]
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at hsqrt
      have hw_eq : q' • v₁ + c' • v₂ = (Q₀ • v₁ + C₀ • v₂) + ε • (Q₁ • v₁ + C₁ • v₂) := by
        apply Prod.ext <;>
          simp only [q', c', Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd] <;>
          push_cast <;> ring
      have hw_le : euclidNorm (q' • v₁ + c' • v₂) ≤ (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by
        rw [hw_eq]
        calc
          euclidNorm ((Q₀ • v₁ + C₀ • v₂) + ε • (Q₁ • v₁ + C₁ • v₂))
              ≤ euclidNorm (Q₀ • v₁ + C₀ • v₂) + euclidNorm (ε • (Q₁ • v₁ + C₁ • v₂)) :=
                euclidNorm_add_le _ _
          _ = euclidNorm (Q₀ • v₁ + C₀ • v₂) + euclidNorm (Q₁ • v₁ + C₁ • v₂) := by
              rw [euclidNorm_zsmul, hε_abs, one_mul]
          _ ≤ (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) +
                (2 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := add_le_add hU₀_le hU₁_le
          _ = (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by ring
      have hpe' : ¬ ((p_e : ℤ) ∣ c') := by
        intro hc'
        have hd : (p_e : ℤ) ∣ ε * C₁ := by
          have heq : ε * C₁ = c' - C₀ := by dsimp [c']; ring
          rw [heq]
          exact dvd_sub hc' hpe0
        rcases hε_cases with h | h
        · rw [h, one_mul] at hd; exact hpe1 hd
        · rw [h, neg_one_mul] at hd; exact hpe1 (dvd_neg.mp hd)
      have hcop' : Nat.Coprime q'.natAbs c'.natAbs := by
        have h1 : |q' * C₁ - c' * Q₁| = 1 := by simpa [mul_comm] using hunim'
        exact coprime_of_unimodular h1
      exact ⟨q', c', hcop', le_trans hQ₀_ge hq'_ge, hw_le, hpe'⟩
  obtain ⟨q', c', hcop', hq'_ge, hw_le, hpe'⟩ := hex_signed
  -- Step 6: Flip sign if q' < 0 so q : ℕ
  set q : ℕ := q'.natAbs
  set c : ℤ := if 0 ≤ q' then c' else -c'
  have hq_real : (q : ℝ) = |(q' : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    simp [q]
  have hc_natAbs : c.natAbs = c'.natAbs := by
    dsimp [c]
    split_ifs <;> simp
  have happrox_eq : |(q : ℝ) * α - (c : ℝ)| = |(q' : ℝ) * α - (c' : ℝ)| := by
    dsimp [c]
    split_ifs with hsign
    · have hsignR : (0 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hsign
      rw [hq_real, abs_of_nonneg hsignR]
    · push Not at hsign
      have hsignR : (q' : ℝ) < 0 := by exact_mod_cast hsign
      rw [hq_real, abs_of_neg hsignR]
      push_cast
      rw [← abs_neg]
      ring_nf
  have hq_upper : (q : ℝ) ≤ (4 / Real.sqrt 3) * Y ^ ((51 : ℝ) / 100) := by
    have hfst : (q : ℝ) / sY ≤ (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by
      have h : (q : ℝ) / sY ≤ euclidNorm (q' • v₁ + c' • v₂) := by
        calc
          (q : ℝ) / sY = |(q' • v₁ + c' • v₂).1| := by
            rw [hvec_eq]
            simp [abs_div, abs_of_pos hsY_pos, hq_real]
          _ ≤ euclidNorm (q' • v₁ + c' • v₂) := abs_fst_le_euclidNorm _
      exact le_trans h hw_le
    have hmul := (div_le_iff₀ hsY_pos).mp hfst
    have hrpow : (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) * sY =
        (4 / Real.sqrt 3) * Y ^ ((51 : ℝ) / 100) := by
      rw [hsY_rpow, mul_assoc, ← Real.rpow_add hY_pos]
      congr 2
      norm_num
    linarith
  have hdist_upper : |(q : ℝ) * α - (c : ℝ)| ≤ (4 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100) := by
    have hsnd : sY * |(q : ℝ) * α - (c : ℝ)| ≤ (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) := by
      have h : sY * |(q : ℝ) * α - (c : ℝ)| ≤ euclidNorm (q' • v₁ + c' • v₂) := by
        calc
          sY * |(q : ℝ) * α - (c : ℝ)| = |(q' • v₁ + c' • v₂).2| := by
            rw [hvec_eq]
            simp [abs_mul, abs_of_pos hsY_pos, happrox_eq]
          _ ≤ euclidNorm (q' • v₁ + c' • v₂) := abs_snd_le_euclidNorm _
      exact le_trans h hw_le
    have hdiv := (le_div_iff₀' hsY_pos).mpr hsnd
    have hrpow : (4 / Real.sqrt 3) * Y ^ ((1 : ℝ) / 100) / sY =
        (4 / Real.sqrt 3) * Y ^ (-(49 : ℝ) / 100) := by
      rw [hsY_rpow, mul_div_assoc, ← Real.rpow_sub hY_pos]
      congr 2
      norm_num
    linarith
  have hpe_c : ¬ ((p_e : ℤ) ∣ c) := by
    dsimp [c]
    split_ifs
    · exact hpe'
    · exact fun h => hpe' (dvd_neg.mp h)
  refine ⟨q, c, ?_, ?_, hq_upper, hdist_upper, hpe_c⟩
  · rw [hc_natAbs]
    exact hcop'
  · rw [hq_real]
    exact hq'_ge

end RationalApproxC30

end KcThm16.LatticeStrip
