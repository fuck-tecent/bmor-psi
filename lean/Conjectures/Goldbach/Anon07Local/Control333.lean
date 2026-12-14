import Conjectures.Goldbach.Anon07Local.Base333
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

def kernel (η : 𝓢(ℝ, ℂ)) (r : ℝ) (a b : ℤ) (x : ℤ × ℤ) : ℂ :=
  smoothingKernel η r ((x.1:ℝ)-a) * smoothingKernel η r ((x.2:ℝ)-b)

theorem control (η : 𝓢(ℝ, ℂ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r → ∀ a b : ℤ,
      (∀ x, ‖kernel η r a b x‖ ≤ D) ∧
      ∀ x y : ℤ × ℤ, ‖kernel η r a b x - kernel η r a b y‖ ≤
         D / r^3 * (|(x.1:ℝ) - y.1| + |(x.2:ℝ) - y.2|) := by
  obtain ⟨K,hK,H⟩ := smoothingKernel2D_perturb η
  let M := SchwartzMap.seminorm ℝ 0 0 (𝓕 η)
  have hM : 0 ≤ M := apply_nonneg _ _
  let D := 1 + K + 2*M^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro r hr a b
  have r0 : 0 < r := by linarith
  have h (x : ℝ) : ‖smoothingKernel η r x‖ ≤ r⁻¹ * M := by
    rw [smoothingKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ _ _) (by positivity)
  have hh (x : ℤ × ℤ) : ‖kernel η r a b x‖ ≤ M^2/r^2 := by
    rw [kernel, norm_mul]
    exact (mul_le_mul (h _) (h _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨fun x => (hh x).trans ?_,?_⟩
  · exact (div_le_self (sq_nonneg M) (one_le_pow₀ hr)).trans (by unfold D; nlinarith [sq_nonneg M])
  intro x y
  let j := y.1 - a
  let k := y.2 - b
  let u : ℝ := (x.1:ℝ) - y.1
  let w : ℝ := (x.2:ℝ) - y.2
  change _ ≤ D / r^3 * (|u|+|w|)
  by_cases hs : |u| + |w| ≤ r
  · have hE (i : ℤ) : latticeEnvelope r i ≤ 1/r := by
      unfold latticeEnvelope
      rw [div_le_div_iff₀ (by positivity) r0]
      nlinarith [abs_nonneg (i:ℝ), mul_nonneg r0.le (abs_nonneg (i:ℝ))]
    have hu : |u/r| ≤ 1 := by rw [abs_div,abs_of_pos r0,div_le_one r0]; linarith [abs_nonneg w]
    have hw : |w/r| ≤ 1 := by rw [abs_div,abs_of_pos r0,div_le_one r0]; linarith [abs_nonneg u]
    have hz := H r0 j k u w hu hw
    have hj : (j:ℝ)+u = (x.1:ℝ)-a := by dsimp [j,u]; push_cast; ring
    have hk : (k:ℝ)+w = (x.2:ℝ)-b := by dsimp [k,w]; push_cast; ring
    have hj' : (j:ℝ) = (y.1:ℝ)-a := by simp [j]
    have hk' : (k:ℝ) = (y.2:ℝ)-b := by simp [k]
    rw [hj,hk,hj',hk',abs_div,abs_div,abs_of_pos r0] at hz
    refine hz.trans ?_
    calc
      _ ≤ D * (|u|/r+|w|/r) * (1/r * (1/r)) := by
        have ej := (latticeEnvelope_range hr j).1
        have ek := (latticeEnvelope_range hr k).1
        have kd : K ≤ D := by unfold D; nlinarith [sq_nonneg M]
        exact mul_le_mul (mul_le_mul_of_nonneg_right kd (by positivity))
          (mul_le_mul (hE j) (hE k) ek (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  · refine (norm_sub_le _ _).trans ((add_le_add (hh x) (hh y)).trans ?_)
    calc
      _ = 2*M^2/r^3*r := by field_simp; ring
      _ ≤ _ := by
        have h₂ : 2*M^2 ≤ D := by unfold D; linarith
        exact mul_le_mul (div_le_div_of_nonneg_right h₂ (by positivity)) (le_of_not_ge hs)
          r0.le (by positivity)

def Tail : Prop := ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ X →
    let V := ∑ p ∈ (band X h).filter (5 ≤ ·), ((p : ℝ))⁻¹
    U X / 2 ≤ V ∧ |V - U X| ≤ (U X) ^ (1/8 : ℝ) ∧
    (∑ n ∈ Icc 1 (2*X), |(val n : ℝ) - (subval X h n : ℝ)|) ≤ K * X * (v X)^2

def Transfer : Prop := ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ X →
    ∀ (G : ℤ × ℤ → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
    ‖(∑ n ∈ Icc 1 X, G (subval X h n, subval X h (n+h))) -
      (X : ℂ) * ∫ x, G x ∂primeModel2D .total .total (band X h)‖ ≤ B * K * X * exp (-c * v X)

theorem tail_add {X h : ℕ} (hh : h ≤ X) (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) :
    (∑ n ∈ Icc 1 X, (d n + d (n+h))) ≤ 2 * ∑ n ∈ Icc 1 (2*X), d n := by
  have sub : (Icc 1 X).image (·+h) ⊆ Icc 1 (2*X) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [mem_Icc] at hn ⊢
    omega
  rw [sum_add_distrib, two_mul]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) (fun i _ _ => hd i)
  · have hs := sum_le_sum_of_subset_of_nonneg (f:=d) sub (fun i _ _ => hd i)
    rwa [sum_image (by intro i _ j _ hij; exact Nat.add_right_cancel hij)] at hs

set_option maxHeartbeats 500000 in
theorem tail_kernel {D K : ℝ} {η : 𝓢(ℝ,ℂ)} {X h : ℕ} (hh : h ≤ X)
    (a b : ℤ) (hD : 0 < D)
    (hp : ∀ x y : ℤ × ℤ, ‖kernel η (R X) a b x - kernel η (R X) a b y‖ ≤
         D / (R X)^3 * (|(x.1:ℝ) - y.1| + |(x.2:ℝ) - y.2|))
    (ht : (∑ n ∈ Icc 1 (2*X), |(val n:ℝ) - (subval X h n:ℝ)|) ≤ K * X * (v X)^2)
    (hU : 1 ≤ U X) (hK : 0 < K) :
    ‖(∑ n ∈ Icc 1 X, kernel η (R X) a b (val n, val (n+h))) -
     (∑ n ∈ Icc 1 X, kernel η (R X) a b (subval X h n, subval X h (n+h)))‖ ≤
       (2*D*K) * X / (U X)^(4/3:ℝ) := by
  have hu : 0 < U X := by linarith
  have hr : 0 < R X := by unfold R; positivity
  let d (n : ℕ) := |(val n:ℝ) - (subval X h n:ℝ)|
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 X, D / (R X)^3 * (d n + d (n+h)) := sum_le_sum fun n _ => hp (val n, val (n+h)) (subval X h n, subval X h (n+h))
    _ ≤ D / (R X)^3 * (2 * (K * X * (v X)^2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((tail_add hh d (fun n => abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ht (by norm_num))) (by positivity)
    _ = 2*D*K*X / (U X)^(11/8:ℝ) := by
      have he : (R X)^3 = (U X)^(11/8:ℝ) * (v X)^2 := by
        unfold R v
        rw [← rpow_mul_natCast hu.le, ← rpow_mul_natCast hu.le, ← rpow_add hu]
        norm_num
      rw [he]
      have hv : 0 < v X := by unfold v; positivity
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow_of_exponent_le hU (by norm_num))

end Sq333
end
