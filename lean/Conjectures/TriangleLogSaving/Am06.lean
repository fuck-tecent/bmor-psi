import Mathlib

theorem Conjectures.TriangleLogSaving.Am06 : (open MeasureTheory in
open scoped Classical in
let P := fun (c : ℕ → ℂ) (z : ℂ) => ∑' j : ℕ, c j * z^j
(∀ c : ℕ → ℂ, c 0 = 1 → c 1 = 1 → (∀ j, ‖c j‖ = 1) →
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ∀ z : ℂ, ‖z‖ ≤ 1 / Real.sqrt p →
    Summable (fun j : ℕ => ‖c j * z^j‖) ∧
    0 < (1 - 2*‖z‖)/(1-‖z‖) ∧ (1 - 2*‖z‖)/(1-‖z‖) ≤ ‖P c z‖) ∧
(∃ x : ℝ, -57/100 < x ∧ x < -56/100 ∧ |x| < 1/Real.sqrt 3 ∧
  P (fun j => if j = 2 then -1 else 1) x = 0)) := by
  intro P
  constructor
  · intro c hc _ hunit p _ hp z hz
    have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hs : 2 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hr : ‖z‖ < 1/2 :=
      hz.trans_lt (one_div_lt_one_div_of_lt (by norm_num) hs)
    have hr' : ‖z‖ < 1 := by linarith
    have hm : 0 < 1-‖z‖ := by linarith
    have hgeo := summable_geometric_of_lt_one (norm_nonneg z) hr'
    have hn : ∀ j : ℕ, ‖c j * z^j‖ = ‖z‖^j := by
      intro j
      rw [norm_mul, hunit, one_mul, norm_pow]
    have hsum : Summable (fun j : ℕ => ‖c j * z^j‖) := by
      simp only [hn]
      exact hgeo
    refine ⟨hsum, div_pos (by linarith) hm, ?_⟩
    have hs1 : Summable (fun j : ℕ => ‖c (j+1) * z^(j+1)‖) :=
      (summable_nat_add_iff (f := fun j : ℕ => ‖c j * z^j‖) 1).mpr hsum
    have ht := norm_tsum_le_tsum_norm (f := fun j : ℕ => c (j+1) * z^(j+1)) hs1
    have hb := hsum.tsum_eq_zero_add
    rw [hc, pow_zero, mul_one, norm_one] at hb
    have hfull : (∑' j : ℕ, ‖c j * z^j‖) = (1-‖z‖)⁻¹ := by
      simp only [hn]
      exact tsum_geometric_of_lt_one (norm_nonneg z) hr'
    rw [hfull] at hb
    unfold P
    have hs2 : Summable (fun j : ℕ => c j * z^j) := hsum.of_norm
    rw [hs2.tsum_eq_zero_add, hc, pow_zero, mul_one]
    have hv := norm_sub_norm_le (1:ℂ) (-(∑' j : ℕ, c (j+1) * z^(j+1)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at hv
    rw [show (1-2*‖z‖)/(1-‖z‖) = 2 - (1-‖z‖)⁻¹ by field_simp; ring]
    linarith only [hv, ht, hb]
  · let F : ℝ → ℝ := fun x => 2*x^2*(1-x)
    obtain ⟨x, ⟨hl, hu⟩, hF⟩ := intermediate_value_Ioo'
      (show (-57/100 : ℝ) ≤ -56/100 by norm_num) (f := F)
      (by unfold F; fun_prop)
      (show 1 ∈ Set.Ioo (F (-56/100)) (F (-57/100)) by
        constructor <;> norm_num [F])
    have hab : |x| < 57/100 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx : ‖(x:ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    refine ⟨x, hl, hu, hab.trans ?_, ?_⟩
    · apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)).mpr
      have hsq : Real.sqrt 3 < 7/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    · let q : ℕ → ℂ := fun j => if j = 2 then 2*(x:ℂ)^2 else 0
      have hq : Summable q := summable_of_ne_finset_zero (s := {2}) (by
        intro j hj
        have hj' : j ≠ 2 := by simpa using hj
        simp [q,hj'])
      have he : (fun j : ℕ => (if j = 2 then (-1:ℂ) else 1)*(x:ℂ)^j) =
          (fun j => (x:ℂ)^j - q j) := by
        funext j
        by_cases h : j = 2
        · subst j; simp [q]; ring
        simp [q, h]
      unfold P
      rw [he, (summable_geometric_of_norm_lt_one hx).tsum_sub hq,
        tsum_geometric_of_norm_lt_one hx, tsum_eq_single 2 (by intro j hj; simp [q, hj])]
      simp only [q, ↓reduceIte]
      have heq : 2*(x:ℂ)^2*(1-x) = 1 := by
        unfold F at hF
        exact_mod_cast hF
      exact sub_eq_zero.mpr (inv_eq_of_mul_eq_one_left heq)
