import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.LargeSieve
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianFactorization

/-!
# Finite Fourier Smoothing and Gaussian Reciprocity for Extended Type I

Provides the two analytic-algebraic engines for extending Type I distribution of `fiOddRep`
beyond `x^(1/2)`:
1. Finite Fourier orthogonality on `Z / M Z`, geometric sum bounds, and 3-fold discrete box
   smoothing (`boxWeight3`) with exact pointwise upper/lower bounds on `Icc 1 A` and exact
   Fourier expansion `sum_boxWeight3_cong_eq_fourier`.
2. Gaussian reciprocity for odd squarefree `d ≥ 3` and `ν < d` with `d ∣ ν^2 + 1`:
   produces `(u, v, t)` with `u^2 + v^2 = d`, `0 < v`, `|u| ≤ v`, `v * ν = u + t * d`,
   `Nat.Coprime t.natAbs v.natAbs`, `|(u : ℝ) / (v * d)| ≤ 1 / d`, and proves that the
   Farey map `(d, ν) ↦ (v, (t mod v).toNat)` is at most 2-to-1.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Finite Fourier Orthogonality and Geometric Sum Bounds -/

/-- Finite Fourier orthogonality on `Finset.range M`:
`∑ h ∈ Finset.range M, eExp (h * a / M)` equals `M` if `(M : ℤ) ∣ a`, and `0` otherwise. -/
lemma sum_eExp_div_eq_ite {M : ℕ} (hM : 1 ≤ M) (a : ℤ) :
    (∑ h ∈ Finset.range M, eExp (((h : ℝ) * (a : ℝ)) / (M : ℝ))) =
      if (M : ℤ) ∣ a then (M : ℂ) else 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpow : ∀ h : ℕ, eExp (((h : ℝ) * (a : ℝ)) / (M : ℝ)) = (eExp ((a : ℝ) / (M : ℝ))) ^ h := by
    intro h
    rw [← eExp_mul_nat]
    congr 1; ring
  simp_rw [hpow]
  by_cases hdvd : (M : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : eExp ((((M : ℤ) * k : ℤ) : ℝ) / (M : ℝ)) = 1 := by
      push_cast
      have hdiv : ((M : ℝ) * (k : ℝ)) / (M : ℝ) = (k : ℝ) := by field_simp [hM_pos.ne']
      rw [hdiv, eExp_int]
    have hrew : ∀ h ∈ Finset.range M, (eExp ((((M : ℤ) * k : ℤ) : ℝ) / (M : ℝ))) ^ h = 1 := by
      intro h _; rw [h1, one_pow]
    rw [Finset.sum_congr rfl hrew]
    simp
  · simp only [hdvd, ↓reduceIte]
    set ζ : ℂ := eExp ((a : ℝ) / (M : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hnorm : ‖ζ - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
      have hge := norm_eExp_sub_one_ge ((a : ℝ) / (M : ℝ))
      have hdist0 : distInt ((a : ℝ) / (M : ℝ)) = 0 := by
        have hnn := distInt_nonneg ((a : ℝ) / (M : ℝ))
        linarith
      unfold distInt at hdist0
      have heq : (a : ℝ) / (M : ℝ) = (round ((a : ℝ) / (M : ℝ)) : ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp hdist0)
      have ha_eq : (a : ℝ) = (M : ℝ) * (round ((a : ℝ) / (M : ℝ)) : ℝ) := by
        have hmul := congrArg (fun x : ℝ => x * (M : ℝ)) heq
        rw [div_mul_cancel₀ _ hM_pos.ne'] at hmul
        linarith
      have ha_int : a = (M : ℤ) * round ((a : ℝ) / (M : ℝ)) := by exact_mod_cast ha_eq
      exact hdvd ⟨round ((a : ℝ) / (M : ℝ)), ha_int⟩
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← eExp_mul_nat]
      have hmul : (M : ℝ) * ((a : ℝ) / (M : ℝ)) = (a : ℝ) := by field_simp [hM_pos.ne']
      rw [hmul, eExp_int]
    have hgeom := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Trivial triangle-inequality bound for an exponential sum over `Finset.Icc A B`. -/
lemma norm_sum_eExp_Icc_int_le (A B : ℤ) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖ ≤ ((Finset.Icc A B).card : ℝ) := by
  calc ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ Finset.Icc A B, ‖eExp ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc A B, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro _ _; exact eExp_norm _
    _ = ((Finset.Icc A B).card : ℝ) := by simp

/-- Geometric sum bound `‖∑_{k ∈ Icc A B} eExp (k * θ)‖ ≤ 1 / (2 * distInt θ)` when `distInt θ > 0`. -/
lemma norm_sum_eExp_Icc_int_le_inv_dist (A B : ℤ) {θ : ℝ} (hθ : 0 < distInt θ) :
    ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  by_cases hAB : B < A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  push Not at hAB
  set m : ℕ := (B - A + 1).toNat
  have hm_cast : (m : ℤ) = B - A + 1 := Int.toNat_of_nonneg (by omega)
  have hshift : ∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ) =
      eExp ((A : ℝ) * θ) * ∑ j ∈ Finset.range m, (eExp θ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (k - A).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨A + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← eExp_mul_nat, ← eExp_add]
      congr 1
      have hsub : ((k - A).toNat : ℝ) = (k : ℝ) - (A : ℝ) := by
        have h1 : ((k - A).toNat : ℤ) = k - A := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hsub]; ring
  rw [hshift, norm_mul, eExp_norm, one_mul]
  set ζ : ℂ := eExp θ
  have hge := norm_eExp_sub_one_ge θ
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := by linarith
  have hζ_ne : ζ ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hζ_sub_pos)
  have hgeom : (∑ j ∈ Finset.range m, ζ ^ j) * (ζ - 1) = ζ ^ m - 1 := geom_sum_mul ζ m
  have hnorm_prod : ‖∑ j ∈ Finset.range m, ζ ^ j‖ * ‖ζ - 1‖ = ‖ζ ^ m - 1‖ := by
    rw [← norm_mul, hgeom]
  have hnum : ‖ζ ^ m - 1‖ ≤ 2 := by
    calc ‖ζ ^ m - 1‖ ≤ ‖ζ ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ m + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ m + 1 := by rw [eExp_norm]
      _ = 2 := by norm_num
  have h1 : ‖∑ j ∈ Finset.range m, ζ ^ j‖ ≤ 2 / ‖ζ - 1‖ := by
    rw [le_div_iff₀ hζ_sub_pos, hnorm_prod]; exact hnum
  have h2 : 2 / ‖ζ - 1‖ ≤ 2 / (4 * distInt θ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
  have h3 : 2 / (4 * distInt θ) = 1 / (2 * distInt θ) := by ring
  linarith

/-! ### Section 2: 3-Fold Discrete Box Smoothing and Exact Fourier Expansion -/

/-- Symmetric Dirichlet kernel `∑_{l = -L}^{L} eExp (l * θ)`. -/
noncomputable def dirichletKernel (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), eExp ((l : ℝ) * θ)

lemma dirichletKernel_zero (L : ℕ) :
    dirichletKernel L 0 = ((2 * L + 1 : ℕ) : ℂ) := by
  unfold dirichletKernel
  have h1 : ∀ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), eExp ((l : ℝ) * 0) = 1 := by
    intro l _; simp [eExp_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Icc]
  have hcard : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rw [hcard, nsmul_eq_mul, mul_one]

lemma norm_dirichletKernel_le (L : ℕ) (θ : ℝ) :
    ‖dirichletKernel L θ‖ ≤ ((2 * L + 1 : ℕ) : ℝ) := by
  have h := norm_sum_eExp_Icc_int_le (-(L : ℤ)) (L : ℤ) θ
  rw [Int.card_Icc] at h
  have hcard : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rwa [hcard] at h

lemma norm_dirichletKernel_le_inv_dist (L : ℕ) {θ : ℝ} (hθ : 0 < distInt θ) :
    ‖dirichletKernel L θ‖ ≤ 1 / (2 * distInt θ) :=
  norm_sum_eExp_Icc_int_le_inv_dist (-(L : ℤ)) (L : ℤ) hθ

/-- 3-fold discrete box convolution of the indicator of `Finset.Icc A B` with `[-L, L]`. -/
noncomputable def boxWeight3 (A B : ℤ) (L : ℕ) (a : ℤ) : ℝ :=
  (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ))).filter
    (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧ a + l.1 + l.2.1 + l.2.2 ≤ B)).card : ℝ) /
    (((2 * L + 1 : ℕ) : ℝ) ^ 3)

lemma boxWeight3_nonneg (A B : ℤ) (L : ℕ) (a : ℤ) : 0 ≤ boxWeight3 A B L a := by
  unfold boxWeight3; positivity

lemma boxWeight3_le_one (A B : ℤ) (L : ℕ) (a : ℤ) : boxWeight3 A B L a ≤ 1 := by
  unfold boxWeight3
  set box := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hcard_box : box.card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  have hcard_cube : (box ×ˢ (box ×ˢ box)).card = (2 * L + 1) ^ 3 := by
    rw [Finset.card_product, Finset.card_product, hcard_box]; ring
  have hle : ((box ×ˢ (box ×ˢ box)).filter
      (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧ a + l.1 + l.2.1 + l.2.2 ≤ B)).card ≤
      (2 * L + 1) ^ 3 := by
    rw [← hcard_cube]
    exact Finset.card_filter_le _ _
  have hden : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) ^ 3 := by positivity
  rw [div_le_one hden]
  exact_mod_cast hle

/-- Pointwise upper bound: `1_{[1, A]}(a) ≤ boxWeight3 (1 - 3L) (A + 3L) L a`. -/
lemma ind_Icc_le_boxWeight3 (A : ℕ) (L : ℕ) (a : ℤ) (ha1 : 1 ≤ a) (haA : a ≤ (A : ℤ)) :
    (1 : ℝ) ≤ boxWeight3 (1 - 3 * (L : ℤ)) ((A : ℤ) + 3 * (L : ℤ)) L a := by
  unfold boxWeight3
  set box := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hcard_box : box.card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hcard_cube : (box ×ˢ (box ×ˢ box)).card = (2 * L + 1) ^ 3 := by
    rw [Finset.card_product, Finset.card_product, hcard_box]; ring
  have hall : (box ×ˢ (box ×ˢ box)).filter
      (fun l => 1 - 3 * (L : ℤ) ≤ a + l.1 + l.2.1 + l.2.2 ∧
        a + l.1 + l.2.1 + l.2.2 ≤ (A : ℤ) + 3 * (L : ℤ)) = box ×ˢ (box ×ˢ box) := by
    rw [Finset.filter_eq_self]
    intro l hl
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hl
    omega
  rw [hall, hcard_cube]
  have hden : (((2 * L + 1 : ℕ) : ℝ) ^ 3) ≠ 0 := by positivity
  rw [Nat.cast_pow]
  exact le_of_eq (div_self hden).symm

/-- Support of `boxWeight3 A B L`: vanishes outside `[A - 3L, B + 3L]`. -/
lemma boxWeight3_eq_zero_of_not_mem (A B : ℤ) (L : ℕ) (a : ℤ)
    (ha : a < A - 3 * (L : ℤ) ∨ B + 3 * (L : ℤ) < a) :
    boxWeight3 A B L a = 0 := by
  unfold boxWeight3
  set box := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hemp : (box ×ˢ (box ×ˢ box)).filter
      (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧ a + l.1 + l.2.1 + l.2.2 ≤ B) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hl
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Pointwise lower bound: `boxWeight3 (1 + 3L) (A - 3L) L a ≤ 1_{[1, A]}(a)`. -/
lemma boxWeight3_le_ind_Icc (A : ℕ) (L : ℕ) (a : ℤ) :
    boxWeight3 (1 + 3 * (L : ℤ)) ((A : ℤ) - 3 * (L : ℤ)) L a ≤
      if 1 ≤ a ∧ a ≤ (A : ℤ) then (1 : ℝ) else 0 := by
  split_ifs with h
  · exact boxWeight3_le_one _ _ _ _
  · have hor : a < (1 + 3 * (L : ℤ)) - 3 * (L : ℤ) ∨ ((A : ℤ) - 3 * (L : ℤ)) + 3 * (L : ℤ) < a := by
      omega
    rw [boxWeight3_eq_zero_of_not_mem _ _ _ _ hor]

/-- Exact finite Fourier expansion of the 3-fold smoothed congruence count on `Z / M Z`. -/
theorem sum_boxWeight3_cong_eq_fourier {M : ℕ} (hM : 1 ≤ M) (A B : ℤ) (hAB : A ≤ B)
    (L : ℕ) (r : ℤ) :
    ((∑ a ∈ (Finset.Icc (A - 3 * (L : ℤ)) (B + 3 * (L : ℤ))).filter (fun a => (M : ℤ) ∣ (a - r)),
        boxWeight3 A B L a : ℝ) : ℂ) =
      (((B - A + 1 : ℤ) : ℂ) / (M : ℂ)) +
      (1 / (M : ℂ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
        (dirichletKernel L (-((h : ℝ) / (M : ℝ))) / ((2 * L + 1 : ℕ) : ℂ)) ^ 3 *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
  classical
  set box := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set cube := box ×ˢ (box ×ˢ box)
  set I_out := Finset.Icc (A - 3 * (L : ℤ)) (B + 3 * (L : ℤ))
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hL_ne : (((2 * L + 1 : ℕ) : ℂ) ^ 3) ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  -- Step 1: Express the LHS as (1 / (2L+1)^3) * ∑_{l ∈ cube} ∑_{k ∈ Icc A B} 1_{M | (k - l1 - l2 - l3 - r)}
  have hlhs : ((∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)), boxWeight3 A B L a : ℝ) : ℂ) =
      (1 / (((2 * L + 1 : ℕ) : ℂ) ^ 3)) *
        ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
          if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℂ) else 0 := by
    have hreal : ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)), boxWeight3 A B L a =
        (1 / (((2 * L + 1 : ℕ) : ℝ) ^ 3)) *
          ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
            if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℝ) else 0 := by
      unfold boxWeight3
      have hdiv : ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)),
            (((cube.filter (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧
                a + l.1 + l.2.1 + l.2.2 ≤ B)).card : ℝ) / (((2 * L + 1 : ℕ) : ℝ) ^ 3)) =
          (1 / (((2 * L + 1 : ℕ) : ℝ) ^ 3)) *
            ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)),
              ((cube.filter (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧
                a + l.1 + l.2.1 + l.2.2 ≤ B)).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro _ _; ring
      rw [hdiv]
      congr 1
      calc ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)),
            ((cube.filter (fun l => A ≤ a + l.1 + l.2.1 + l.2.2 ∧
              a + l.1 + l.2.1 + l.2.2 ≤ B)).card : ℝ)
          = ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)),
              ∑ l ∈ cube, if A ≤ a + l.1 + l.2.1 + l.2.2 ∧ a + l.1 + l.2.1 + l.2.2 ≤ B
                then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.sum_boole]
        _ = ∑ l ∈ cube, ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)),
              if A ≤ a + l.1 + l.2.1 + l.2.2 ∧ a + l.1 + l.2.1 + l.2.2 ≤ B
                then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
              if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro l hl
              simp only [cube, box, Finset.mem_product, Finset.mem_Icc] at hl
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_bij (fun a _ => a + l.1 + l.2.1 + l.2.2) ?_ ?_ ?_ ?_
              · intro a ha
                simp only [Finset.mem_filter, I_out, Finset.mem_Icc] at ha ⊢
                refine ⟨ha.2, ?_⟩
                have heq : a + l.1 + l.2.1 + l.2.2 - l.1 - l.2.1 - l.2.2 - r = a - r := by ring
                rw [heq]; exact ha.1.2
              · intro a₁ _ a₂ _ heq; omega
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                refine ⟨k - l.1 - l.2.1 - l.2.2, ?_, by ring⟩
                simp only [Finset.mem_filter, I_out, Finset.mem_Icc]
                exact ⟨⟨⟨by omega, by omega⟩, hk.2⟩, ⟨by omega, by omega⟩⟩
              · intro _ _; rfl
    rw [hreal]
    push_cast
    congr 1
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> simp
  rw [hlhs]
  -- Step 2: Expand 1_{M | (...)} via sum_eExp_div_eq_ite
  have hind : ∀ l ∈ cube, ∀ k ∈ Finset.Icc A B,
      (if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℂ) else 0) =
      (1 / (M : ℂ)) * ∑ h ∈ Finset.range M,
        eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
        eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
        eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
        eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
    intro l _ k _
    have horth := sum_eExp_div_eq_ite hM (k - l.1 - l.2.1 - l.2.2 - r)
    have hsum_eq : ∑ h ∈ Finset.range M,
          eExp (((h : ℝ) * ((k - l.1 - l.2.1 - l.2.2 - r : ℤ) : ℝ)) / (M : ℝ)) =
        ∑ h ∈ Finset.range M,
          eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
          eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
      apply Finset.sum_congr rfl; intro h _
      rw [← eExp_add, ← eExp_add, ← eExp_add, ← eExp_add]
      congr 1; push_cast; ring
    rw [← hsum_eq, horth]
    split_ifs
    · field_simp [hM_ne]
    · simp
  have hexp : ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
        (if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℂ) else 0) =
      (1 / (M : ℂ)) * ∑ h ∈ Finset.range M,
        (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
        (dirichletKernel L (-((h : ℝ) / (M : ℝ)))) ^ 3 *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
    have h1 : ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
          (if (M : ℤ) ∣ (k - l.1 - l.2.1 - l.2.2 - r) then (1 : ℂ) else 0) =
        ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B, (1 / (M : ℂ)) * ∑ h ∈ Finset.range M,
          eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
          eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
          eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
      apply Finset.sum_congr rfl; intro l hl
      apply Finset.sum_congr rfl; intro k hk
      exact hind l hl k hk
    rw [h1]
    simp_rw [← Finset.mul_sum]
    congr 1
    -- Swap sums so h is outermost
    calc ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B, ∑ h ∈ Finset.range M,
            eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
            eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ)))
        = ∑ l ∈ cube, ∑ h ∈ Finset.range M, ∑ k ∈ Finset.Icc A B,
            eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
            eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
            apply Finset.sum_congr rfl; intro l _; exact Finset.sum_comm
      _ = ∑ h ∈ Finset.range M, ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
            eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
            eExp ((l.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.1 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp ((l.2.2 : ℝ) * (-((h : ℝ) / (M : ℝ)))) *
            eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := Finset.sum_comm
      _ = ∑ h ∈ Finset.range M,
            (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
            (dirichletKernel L (-((h : ℝ) / (M : ℝ)))) ^ 3 *
            eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
            apply Finset.sum_congr rfl; intro h _
            set θ : ℝ := -((h : ℝ) / (M : ℝ))
            have hcube_sum : ∑ l ∈ cube,
                  (eExp ((l.1 : ℝ) * θ) * eExp ((l.2.1 : ℝ) * θ) * eExp ((l.2.2 : ℝ) * θ)) =
                (dirichletKernel L θ) ^ 3 := by
              dsimp only [cube, dirichletKernel]
              simp_rw [Finset.sum_product]
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
              ring
            calc ∑ l ∈ cube, ∑ k ∈ Finset.Icc A B,
                    eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ)) *
                    eExp ((l.1 : ℝ) * θ) * eExp ((l.2.1 : ℝ) * θ) * eExp ((l.2.2 : ℝ) * θ) *
                    eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ)))
                = ∑ l ∈ cube, (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
                    (eExp ((l.1 : ℝ) * θ) * eExp ((l.2.1 : ℝ) * θ) * eExp ((l.2.2 : ℝ) * θ)) *
                    eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
                    apply Finset.sum_congr rfl; intro l _
                    rw [Finset.sum_mul, Finset.sum_mul]
                    apply Finset.sum_congr rfl; intro k _; ring
              _ = (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
                    (∑ l ∈ cube, eExp ((l.1 : ℝ) * θ) * eExp ((l.2.1 : ℝ) * θ) * eExp ((l.2.2 : ℝ) * θ)) *
                    eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ = _ := by rw [hcube_sum]
  rw [hexp]
  -- Step 3: Split h = 0 from 1 <= h <= M - 1
  have hrange_split : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
    ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (M - 1) := by simp
  rw [hrange_split, Finset.sum_insert h0_not_mem]
  have h0_term : (∑ k ∈ Finset.Icc A B, eExp (((0 : ℕ) : ℝ) * (k : ℝ) / (M : ℝ))) *
      (dirichletKernel L (-(((0 : ℕ) : ℝ) / (M : ℝ)))) ^ 3 *
      eExp (-((((0 : ℕ) : ℝ) * (r : ℝ)) / (M : ℝ))) =
      ((B - A + 1 : ℤ) : ℂ) * ((2 * L + 1 : ℕ) : ℂ) ^ 3 := by
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, eExp_zero, dirichletKernel_zero,
      Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcast : ((B + 1 - A).toNat : ℂ) = ((B - A + 1 : ℤ) : ℂ) := by
      have h1 : ((B + 1 - A).toNat : ℤ) = B - A + 1 := by omega
      exact_mod_cast h1
    rw [hcast]
  rw [h0_term]
  have hdist : (1 / ((2 * L + 1 : ℕ) : ℂ) ^ 3) *
      ((1 / (M : ℂ)) * (((B - A + 1 : ℤ) : ℂ) * ((2 * L + 1 : ℕ) : ℂ) ^ 3 +
        ∑ h ∈ Finset.Icc 1 (M - 1),
          (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
          (dirichletKernel L (-((h : ℝ) / (M : ℝ)))) ^ 3 *
          eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))))) =
      ((B - A + 1 : ℤ) : ℂ) / (M : ℂ) +
      (1 / (M : ℂ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc A B, eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
        (dirichletKernel L (-((h : ℝ) / (M : ℝ))) / ((2 * L + 1 : ℕ) : ℂ)) ^ 3 *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ))) := by
    rw [mul_add, mul_add]
    congr 1
    · have hL1_ne : ((2 * L + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hM_ne, hL1_ne]
    · rw [← mul_assoc, mul_comm (1 / ((2 * L + 1 : ℕ) : ℂ) ^ 3) (1 / (M : ℂ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow]
      field_simp [hL_ne]
  exact hdist

/-! ### Section 3: Gaussian Reciprocity and 2-to-1 Farey Map -/

/-- Reciprocity representation of `(d, ν)` with `d ≥ 3` odd, `ν < d`, and `d ∣ ν^2 + 1`:
produces `u, v, t : ℤ` with `u^2 + v^2 = d`, `0 < v`, `|u| ≤ v`, `v * ν = u + t * d`,
and `Nat.Coprime t.natAbs v.natAbs`. -/
theorem gaussian_reciprocity_of_root {d ν : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hν_lt : ν < d) (hdvd : d ∣ ν ^ 2 + 1) :
    ∃ u v t : ℤ,
      u ^ 2 + v ^ 2 = (d : ℤ) ∧
      0 < v ∧
      |u| ≤ v ∧
      v * (ν : ℤ) = u + t * (d : ℤ) ∧
      Nat.Coprime u.natAbs v.natAbs ∧
      Nat.Coprime t.natAbs v.natAbs := by
  -- Choose ν' ∈ {ν, d - ν} with ν' even so that α = ν' + i has odd norm ν'^2 + 1.
  set ν' : ℕ := if Even ν then ν else d - ν
  have hν'_even : Even ν' := by
    dsimp only [ν']
    split_ifs with h
    · exact h
    · rcases hodd with ⟨k, hk⟩
      have hν_odd : Odd ν := Nat.not_even_iff_odd.mp h
      rcases hν_odd with ⟨m, hm⟩
      refine ⟨k - m, by omega⟩
  have hν'_dvd : d ∣ ν' ^ 2 + 1 := by
    dsimp only [ν']
    split_ifs with h
    · exact hdvd
    · have hdiff : ((d - ν : ℕ) : ℤ) ^ 2 + 1 = ((d : ℤ) - (ν : ℤ)) ^ 2 + 1 := by
        rw [Nat.cast_sub (le_of_lt hν_lt)]
      have hdiv_z : (d : ℤ) ∣ ((d - ν : ℕ) : ℤ) ^ 2 + 1 := by
        rw [hdiff]
        have h1 : ((d : ℤ) - (ν : ℤ)) ^ 2 + 1 = (d : ℤ) * ((d : ℤ) - 2 * (ν : ℤ)) + ((ν ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h1]
        exact dvd_add (dvd_mul_right _ _) (by exact_mod_cast hdvd)
      exact_mod_cast hdiv_z
  set α : GaussianInt := ⟨(ν' : ℤ), 1⟩
  have hα_prim : IsPrimitive α := by
    unfold IsPrimitive; simp [α]
  have hα_norm : α.norm = ((ν' ^ 2 + 1 : ℕ) : ℤ) := by
    rw [gnorm_eq]; dsimp only [α]; push_cast; ring
  have hα_odd : Odd α.norm := by
    rw [hα_norm]
    rcases hν'_even with ⟨k, hk⟩
    refine ⟨2 * (k : ℤ) ^ 2, ?_⟩
    rw [hk]; push_cast; ring
  have hd_dvd_norm : (d : ℤ) ∣ α.norm := by
    rw [hα_norm]; exact_mod_cast hν'_dvd
  obtain ⟨π, ⟨_, hπ_dvd, hπ_norm⟩, _⟩ :=
    exists_unique_primary_dvd_of_dvd_norm hα_prim hα_odd (by omega : 1 ≤ d) hd_dvd_norm
  rcases hπ_dvd with ⟨q, hq⟩
  have hmul : star π * α = ((d : ℤ) : GaussianInt) * q := by
    rw [hq, ← mul_assoc, mul_comm (star π) π, mul_star_eq_norm, hπ_norm]
  have hre_dvd : (d : ℤ) ∣ π.re * (ν' : ℤ) + π.im := by
    have h1 : (star π * α).re = (d : ℤ) * q.re := by
      rw [hmul, gmul_re]; simp
    have h2 : (star π * α).re = π.re * (ν' : ℤ) + π.im := by
      rw [gmul_re]; simp [α]
    exact ⟨q.re, by linarith⟩
  have him_dvd : (d : ℤ) ∣ π.re - π.im * (ν' : ℤ) := by
    have h1 : (star π * α).im = (d : ℤ) * q.im := by
      rw [hmul, gmul_im]; simp
    have h2 : (star π * α).im = π.re - π.im * (ν' : ℤ) := by
      rw [gmul_im]; simp [α]; ring
    exact ⟨q.im, by linarith⟩
  have hsq : π.re ^ 2 + π.im ^ 2 = (d : ℤ) := by
    rw [← gnorm_eq, hπ_norm]
  have hcop_pi : Nat.Coprime π.re.natAbs π.im.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd π.re.natAbs π.im.natAbs
    have hgre : (g : ℤ) ∣ π.re := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hgim : (g : ℤ) ∣ π.im := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hg1 : (g : ℤ) ∣ 1 := by
      have him_eq : (1 : ℤ) = π.re * q.im + π.im * q.re := by
        have h1 : α.im = (π * q).im := congrArg Zsqrtd.im hq
        rw [gmul_im] at h1
        simpa [α] using h1
      rw [him_eq]
      exact dvd_add (dvd_mul_of_dvd_left hgre _) (dvd_mul_of_dvd_left hgim _)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hg1)
  -- Choose (u', v) for ν' with 0 < v, |u'| ≤ v, d ∣ (v*ν' - u'), and coprime
  have hex_uv' : ∃ u' v : ℤ, u' ^ 2 + v ^ 2 = (d : ℤ) ∧ 0 < v ∧ |u'| ≤ v ∧
      (d : ℤ) ∣ (v * (ν' : ℤ) - u') ∧ Nat.Coprime u'.natAbs v.natAbs := by
    by_cases hcmp : |π.re| ≤ |π.im|
    · have him_ne : π.im ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hcmp
        have hre0 : π.re = 0 := abs_eq_zero.mp (le_antisymm hcmp (abs_nonneg _))
        rw [h0, hre0] at hsq; omega
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · refine ⟨-π.re, -π.im, by nlinarith, by omega, ?_, ?_, ?_⟩
        · rw [abs_neg]; rw [abs_of_neg hneg] at hcmp; exact hcmp
        · rcases him_dvd with ⟨k, hk⟩; exact ⟨k, by linarith⟩
        · simpa [Int.natAbs_neg] using hcop_pi
      · refine ⟨π.re, π.im, by nlinarith, hpos, ?_, ?_, hcop_pi⟩
        · rw [abs_of_pos hpos] at hcmp; exact hcmp
        · rcases him_dvd with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
    · push Not at hcmp
      have hre_ne : π.re ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hcmp; linarith [abs_nonneg π.im]
      rcases lt_or_gt_of_ne hre_ne with hneg | hpos
      · refine ⟨π.im, -π.re, by nlinarith, by omega, ?_, ?_, ?_⟩
        · rw [abs_of_neg hneg] at hcmp; linarith
        · rcases hre_dvd with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
        · simpa [Int.natAbs_neg] using hcop_pi.symm
      · refine ⟨-π.im, π.re, by nlinarith, hpos, ?_, ?_, ?_⟩
        · rw [abs_neg]; rw [abs_of_pos hpos] at hcmp; linarith
        · rcases hre_dvd with ⟨k, hk⟩; exact ⟨k, by linarith⟩
        · simpa [Int.natAbs_neg] using hcop_pi.symm
  rcases hex_uv' with ⟨u', v, huv_sq', hv_pos, hu_le_v', ⟨t', ht'⟩, hcop_uv'⟩
  -- Convert back from ν' to ν
  have hex_uv : ∃ u t : ℤ, u ^ 2 + v ^ 2 = (d : ℤ) ∧ |u| ≤ v ∧
      v * (ν : ℤ) = u + t * (d : ℤ) ∧ Nat.Coprime u.natAbs v.natAbs := by
    by_cases hev : Even ν
    · have hν'_eq : ν' = ν := by simp [ν', hev]
      rw [hν'_eq] at ht'
      exact ⟨u', t', huv_sq', hu_le_v', by linarith, hcop_uv'⟩
    · have hν'_eq : ν' = d - ν := by simp [ν', hev]
      rw [hν'_eq, Nat.cast_sub (le_of_lt hν_lt)] at ht'
      refine ⟨-u', v - t', by nlinarith, by rwa [abs_neg], by linarith, ?_⟩
      simpa [Int.natAbs_neg] using hcop_uv'
  rcases hex_uv with ⟨u, t, huv_sq, hu_le_v, hlin, hcop_uv⟩
  have hcop_tv : Nat.Coprime t.natAbs v.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd t.natAbs v.natAbs
    have hgt : (g : ℤ) ∣ t := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hgv : (g : ℤ) ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hgu : (g : ℤ) ∣ u := by
      have h1 : u = v * (ν : ℤ) - t * (d : ℤ) := by linarith
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_left hgv _) (dvd_mul_of_dvd_left hgt _)
    have hgu_nat : g ∣ u.natAbs := Int.ofNat_dvd_left.mp hgu
    have hgv_nat : g ∣ v.natAbs := Nat.gcd_dvd_right _ _
    have hgdvd : g ∣ Nat.gcd u.natAbs v.natAbs := Nat.dvd_gcd hgu_nat hgv_nat
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_uv] at hgdvd
    exact Nat.dvd_one.mp hgdvd
  exact ⟨u, v, t, huv_sq, hv_pos, hu_le_v, hlin, hcop_uv, hcop_tv⟩

/-- Uniqueness (at most 2 preimages): if `(u₁, v, t₁)` and `(u₂, v, t₂)` are reciprocity triples
with the same `v > 0` and `t₁ % v = t₂ % v`, then `u₁ = u₂` or `u₁ = u₂ - v` or `u₁ = u₂ + v`;
in particular `u₂ ∈ {u₁, u₁ - v, u₁ + v}` (and since `|u₁|, |u₂| ≤ v`, there are at most 2
distinct values of `u` with `|u| ≤ v` in any residue class mod `v`, except `u = ±v` which only
happens when `v = 1, d = 2` (even, impossible)). -/
theorem gaussian_reciprocity_fiber_eq {d₁ d₂ ν₁ ν₂ : ℕ} {u₁ u₂ v t₁ t₂ : ℤ}
    (hd₁ : 3 ≤ d₁) (hd₂ : 3 ≤ d₂)
    (hν₁ : ν₁ < d₁) (hν₂ : ν₂ < d₂)
    (hsq₁ : u₁ ^ 2 + v ^ 2 = (d₁ : ℤ)) (hsq₂ : u₂ ^ 2 + v ^ 2 = (d₂ : ℤ))
    (hv : 0 < v) (hu₁ : |u₁| ≤ v) (hu₂ : |u₂| ≤ v)
    (hlin₁ : v * (ν₁ : ℤ) = u₁ + t₁ * (d₁ : ℤ))
    (hlin₂ : v * (ν₂ : ℤ) = u₂ + t₂ * (d₂ : ℤ))
    (hcop₁ : Nat.Coprime u₁.natAbs v.natAbs) (hcop₂ : Nat.Coprime u₂.natAbs v.natAbs)
    (ht_mod : t₁ % v = t₂ % v) :
    (u₁ = u₂ ∧ d₁ = d₂ ∧ ν₁ = ν₂) ∨
    (u₂ = u₁ + v ∨ u₂ = u₁ - v) := by
  have hv_dvd_1 : v ∣ (1 + t₁ * u₁) := by
    have hmul : v ∣ u₁ * (1 + t₁ * u₁) := by
      refine ⟨(ν₁ : ℤ) - t₁ * v, ?_⟩
      calc u₁ * (1 + t₁ * u₁)
          = (u₁ + t₁ * (u₁ ^ 2 + v ^ 2)) - t₁ * v ^ 2 := by ring
        _ = v * (ν₁ : ℤ) - t₁ * v ^ 2 := by rw [hsq₁, ← hlin₁]
        _ = v * ((ν₁ : ℤ) - t₁ * v) := by ring
    have hcop_int : IsCoprime u₁ v := by
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop₁)
    exact hcop_int.symm.dvd_of_dvd_mul_left hmul
  have hv_dvd_2 : v ∣ (1 + t₂ * u₂) := by
    have hmul : v ∣ u₂ * (1 + t₂ * u₂) := by
      refine ⟨(ν₂ : ℤ) - t₂ * v, ?_⟩
      calc u₂ * (1 + t₂ * u₂)
          = (u₂ + t₂ * (u₂ ^ 2 + v ^ 2)) - t₂ * v ^ 2 := by ring
        _ = v * (ν₂ : ℤ) - t₂ * v ^ 2 := by rw [hsq₂, ← hlin₂]
        _ = v * ((ν₂ : ℤ) - t₂ * v) := by ring
    have hcop_int : IsCoprime u₂ v := by
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop₂)
    exact hcop_int.symm.dvd_of_dvd_mul_left hmul
  have hv_dvd_t : v ∣ (t₁ - t₂) := by
    refine ⟨t₁ / v - t₂ / v, ?_⟩
    have h1 := Int.emod_add_mul_ediv t₁ v
    have h2 := Int.emod_add_mul_ediv t₂ v
    linarith
  have hv_dvd_diff : v ∣ t₁ * (u₁ - u₂) := by
    have h1 : t₁ * (u₁ - u₂) = (1 + t₁ * u₁) - (1 + t₂ * u₂) - (t₁ - t₂) * u₂ := by ring
    rw [h1]
    exact dvd_sub (dvd_sub hv_dvd_1 hv_dvd_2) (dvd_mul_of_dvd_left hv_dvd_t u₂)
  have hcop_t1v : IsCoprime t₁ v := by
    have hcop_nat : Nat.Coprime t₁.natAbs v.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd t₁.natAbs v.natAbs
      have hgt : (g : ℤ) ∣ t₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hgv : (g : ℤ) ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
      have hg1 : (g : ℤ) ∣ 1 := by
        have h2 : (g : ℤ) ∣ (1 + t₁ * u₁) := dvd_trans hgv hv_dvd_1
        have h3 : (g : ℤ) ∣ t₁ * u₁ := dvd_mul_of_dvd_left hgt u₁
        have h4 : (1 : ℤ) = (1 + t₁ * u₁) - t₁ * u₁ := by ring
        rw [h4]; exact dvd_sub h2 h3
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hg1)
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_nat)
  have hv_dvd_u : v ∣ (u₁ - u₂) := hcop_t1v.symm.dvd_of_dvd_mul_left hv_dvd_diff
  rcases hv_dvd_u with ⟨m, hm⟩
  have hu₁_lt : |u₁| < v := by
    by_contra hge
    have heq : |u₁| = v := le_antisymm hu₁ (not_lt.mp hge)
    have h1 : u₁.natAbs = v.natAbs := by
      rcases abs_cases u₁ with ⟨h, _⟩ | ⟨h, _⟩
      · have : u₁ = v := by linarith
        rw [this]
      · have : u₁ = -v := by linarith
        rw [this, Int.natAbs_neg]
    have h2 := Nat.coprime_iff_gcd_eq_one.mp hcop₁
    rw [h1, Nat.gcd_self] at h2
    have hv_eq1 : v = 1 := by omega
    have hu1_sq : u₁ ^ 2 = 1 := by
      have : |u₁| = 1 := by linarith
      nlinarith [sq_abs u₁]
    have : (d₁ : ℤ) = 2 := by rw [← hsq₁, hu1_sq, hv_eq1]; norm_num
    omega
  have hu₂_lt : |u₂| < v := by
    by_contra hge
    have heq : |u₂| = v := le_antisymm hu₂ (not_lt.mp hge)
    have h1 : u₂.natAbs = v.natAbs := by
      rcases abs_cases u₂ with ⟨h, _⟩ | ⟨h, _⟩
      · have : u₂ = v := by linarith
        rw [this]
      · have : u₂ = -v := by linarith
        rw [this, Int.natAbs_neg]
    have h2 := Nat.coprime_iff_gcd_eq_one.mp hcop₂
    rw [h1, Nat.gcd_self] at h2
    have hv_eq1 : v = 1 := by omega
    have hu2_sq : u₂ ^ 2 = 1 := by
      have : |u₂| = 1 := by linarith
      nlinarith [sq_abs u₂]
    have : (d₂ : ℤ) = 2 := by rw [← hsq₂, hu2_sq, hv_eq1]; norm_num
    omega
  have hm_range : m = 0 ∨ m = -1 ∨ m = 1 := by
    have hdiff_lt : |u₁ - u₂| < 2 * v := by
      have h1 := abs_sub u₁ u₂
      linarith
    rw [hm, abs_mul, abs_of_pos hv] at hdiff_lt
    have hm_lt : |m| < 2 := by nlinarith
    rw [abs_lt] at hm_lt
    omega
  rcases hm_range with rfl | rfl | rfl
  · left
    have hu_eq : u₁ = u₂ := by omega
    have hd_eq : d₁ = d₂ := by
      have hdz : (d₁ : ℤ) = (d₂ : ℤ) := by rw [← hsq₁, ← hsq₂, hu_eq]
      exact_mod_cast hdz
    refine ⟨hu_eq, hd_eq, ?_⟩
    have hd_dvd : (d₁ : ℤ) ∣ v * ((ν₁ : ℤ) - (ν₂ : ℤ)) := by
      refine ⟨t₁ - t₂, ?_⟩
      subst hd_eq; linarith
    have hcop_vd : IsCoprime v (d₁ : ℤ) := by
      have h1 : Nat.Coprime v.natAbs d₁ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd v.natAbs d₁
        have hgv : (g : ℤ) ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have hgd : (g : ℤ) ∣ (d₁ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hgu2 : (g : ℤ) ∣ u₁ ^ 2 := by
          have : u₁ ^ 2 = (d₁ : ℤ) - v ^ 2 := by linarith
          rw [this]; exact dvd_sub hgd (dvd_pow hgv (by norm_num))
        by_contra hne
        set p := g.minFac
        have hp_pr : p.Prime := Nat.minFac_prime hne
        have hpg : p ∣ g := Nat.minFac_dvd g
        have hpv : p ∣ v.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hpu2 : (p : ℤ) ∣ u₁ ^ 2 := dvd_trans (Int.ofNat_dvd.mpr hpg) hgu2
        have hpu : (p : ℤ) ∣ u₁ := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_pr)).dvd_of_dvd_pow hpu2
        have hpu_nat : p ∣ u₁.natAbs := Int.ofNat_dvd_left.mp hpu
        have hpgcd : p ∣ Nat.gcd u₁.natAbs v.natAbs := Nat.dvd_gcd hpu_nat hpv
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop₁] at hpgcd
        exact hp_pr.ne_one (Nat.dvd_one.mp hpgcd)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using h1)
    have hd_dvd_nu : (d₁ : ℤ) ∣ ((ν₁ : ℤ) - (ν₂ : ℤ)) :=
      hcop_vd.symm.dvd_of_dvd_mul_left hd_dvd
    rcases hd_dvd_nu with ⟨k, hk⟩
    have hk0 : k = 0 := by
      subst hd_eq
      have h1 : -((d₁ : ℤ)) < (ν₁ : ℤ) - (ν₂ : ℤ) := by omega
      have h2 : (ν₁ : ℤ) - (ν₂ : ℤ) < (d₁ : ℤ) := by omega
      nlinarith
    have hdiff0 : (ν₁ : ℤ) - (ν₂ : ℤ) = 0 := by rw [hk, hk0, mul_zero]
    omega
  · right; left; omega
  · right; right; omega

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
