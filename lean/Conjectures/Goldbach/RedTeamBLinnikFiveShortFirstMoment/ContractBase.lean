import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractMeans

/-! The base contraction, split into the labels a on the left and b,c on the right. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Five.Contract

variable {A B : Type} [Fintype A] [Fintype B]

private theorem weighted_root {u f : A → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hf : ∀ a, 0 ≤ f a) :
    (𝔼 a, u a * Real.sqrt (f a)) ≤
      Real.sqrt ((𝔼 a, u a) * (𝔼 a, u a * f a)) := by
  refine Eq.trans_le ?_ (avg_root hu (fun a => mul_nonneg (hu a) (hf a)))
  apply expect_congr rfl
  intro a _
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hu a)]

private theorem split_root {u f : A → ℝ} {v g : B → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hf : ∀ a, 0 ≤ f a)
    (hv : ∀ b, 0 ≤ v b) (hg : ∀ b, 0 ≤ g b) :
    (𝔼 a, 𝔼 b, u a * v b / Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) *
      Real.sqrt (f a * g b)) ≤
      Real.sqrt ((𝔼 a, u a * f a) * (𝔼 b, v b * g b)) := by
  have hu' : 0 ≤ 𝔼 a, u a := expect_nonneg fun _ _ => hu _
  have hv' : 0 ≤ 𝔼 b, v b := expect_nonneg fun _ _ => hv _
  have hf' : 0 ≤ 𝔼 a, u a * f a :=
    expect_nonneg fun _ _ => mul_nonneg (hu _) (hf _)
  calc
    _ = ((𝔼 a, u a * Real.sqrt (f a)) * (𝔼 b, v b * Real.sqrt (g b))) /
        Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) := by
      rw [Fintype.expect_mul_expect (fun a => u a * Real.sqrt (f a)) (fun b => v b * Real.sqrt (g b))]
      simp_rw [expect_div]
      apply expect_congr rfl
      intro a _
      apply expect_congr rfl
      intro b _
      rw [Real.sqrt_mul (hf a)]
      ring
    _ ≤ (Real.sqrt ((𝔼 a, u a) * (𝔼 a, u a * f a)) *
          Real.sqrt ((𝔼 b, v b) * (𝔼 b, v b * g b))) /
        Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul (weighted_root hu hf)
        (weighted_root hv hg) (expect_nonneg fun _ _ =>
          mul_nonneg (hv _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← Real.sqrt_mul (mul_nonneg hu' hf'), mul_mul_mul_comm,
        Real.sqrt_mul (mul_nonneg hu' hv')]
      by_cases h : Real.sqrt ((𝔼 a, u a) * (𝔼 b, v b)) = 0
      · rw [h, zero_mul, zero_div]
        exact Real.sqrt_nonneg _
      · rw [mul_div_cancel_left₀ _ h]

variable {X ι : Type} [AddCommGroup X] [Fintype ι]
  {Z f g : X → ℝ} {h : ι → ℝ}

private theorem base_step (hZ : ∀ x, 0 ≤ Z x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ a, 0 ≤ h a) (v : ι → X) (n t : X) :
    (𝔼 a, 𝔼 b, 𝔼 c, Z (t-v a) * Z (n-t-v b-v c) /
        Real.sqrt (d2 Z v t * d3 Z v (n-t)) *
        Real.sqrt ((f (t-v a) * h a) * (g (n-t-v b-v c) * (h b * h c)))) ≤
      Real.sqrt ((𝔼 a, (Z (t-v a) * f (t-v a)) * h a) *
        (𝔼 b, 𝔼 c, (Z (n-t-v b-v c) * g (n-t-v b-v c)) * (h b * h c))) := by
  have hb := split_root (fun a => hZ (t-v a)) (fun a => mul_nonneg (hf (t-v a)) (hh a))
    (fun p : ι × ι => hZ (n-t-v p.1-v p.2))
    (fun p : ι × ι => mul_nonneg (hg (n-t-v p.1-v p.2)) (mul_nonneg (hh p.1) (hh p.2)))
  simpa only [d2, d3, prod_mean, mul_assoc] using hb

private theorem root_final {u v k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) :
    Real.sqrt ((u*k) * (v*(k*k))) ≤ k * Real.sqrt k * ((u+v)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow (k * Real.sqrt k), mul_pow k, Real.sq_sqrt hk]
  calc
    _ = k^3 * (u*v) := by ring
    _ ≤ k^3 * ((u+v)/2)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u-v)]) (by positivity)
    _ = _ := by ring

variable [Fintype X]

theorem base_bound (hZ : ∀ x, 0 ≤ Z x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ a, 0 ≤ h a) (v : ι → X) (n : X) :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, Z (t-v a) * Z (n-t-v b-v c) /
        Real.sqrt (d2 Z v t * d3 Z v (n-t)) *
        Real.sqrt ((f (t-v a) * h a) * (g (n-t-v b-v c) * (h b * h c)))) ≤
      (𝔼 a, h a) * Real.sqrt (𝔼 a, h a) *
        (((𝔼 x, Z x * f x) + (𝔼 x, Z x * g x))/2) := by
  refine (expect_le_expect fun t _ => base_step hZ hf hg hh v n t).trans ?_
  have h₁ (t : X) : 0 ≤ 𝔼 a, (Z (t-v a) * f (t-v a)) * h a :=
    expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (hZ _) (hf _)) (hh _)
  have h₂ (t : X) : 0 ≤ 𝔼 b, 𝔼 c, (Z (n-t-v b-v c) * g (n-t-v b-v c)) * (h b * h c) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hZ _) (hg _)) (mul_nonneg (hh _) (hh _))
  refine (avg_root h₁ h₂).trans ?_
  rw [left_shift (fun x => Z x * f x), right_shift (fun x => Z x * g x)]
  exact root_final (expect_nonneg fun _ _ => mul_nonneg (hZ _) (hf _))
    (expect_nonneg fun _ _ => mul_nonneg (hZ _) (hg _)) (expect_nonneg fun _ _ => hh _)

end Five.Contract
