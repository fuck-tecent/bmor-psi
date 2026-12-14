import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Spacing

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
namespace PCFourier

def model (Q n : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 Q, coeff r * ∑ u ∈ units r, ee ((u:ℝ) * n / r)

def row (A B : ℕ) (θ : ℝ) (r : ℕ) : ℂ :=
  coeff r * ∑ u ∈ units r, geom A B (θ + (u:ℝ)/r)

theorem model_sum (Q A B : ℕ) (θ : ℝ) :
    block (model Q) θ A B = ∑ r ∈ Icc 1 Q, row A B θ r := by
  unfold block model row geom
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun n _ => ?_
  rw [show (θ + (u:ℝ)/r) * n = θ * n + (u:ℝ)*n/r by ring, ee_add]
  ring

theorem coeff_mul_le {X r : ℕ} (hX : 10 ≤ X) (hr : 1 ≤ r) (hrX : r ≤ X) :
    ‖coeff r‖ * r ≤ 30 * logs X ^ 2 := by
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (r:ℝ) ≤ X := by exact_mod_cast hrX
  have h3 : Real.log ((r:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h4 : 0 ≤ Real.log ((r:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hm : |((moebius r : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := r)
  rw [coeff, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  calc
    _ ≤ 1 / (r.totient : ℝ) * r := by gcongr
    _ = (r:ℝ) / r.totient := by ring
    _ ≤ 30 * Real.log ((r:ℝ)+2) ^ 2 := div_totient_le hr
    _ ≤ _ := by gcongr

theorem row_bound (A B : ℕ) {X q J r v : ℕ} {a k : ℤ} (hX : 10 ≤ X)
    (hJX : J ≤ X) (hq : 1 ≤ q) (hqJ : q ≤ J) (hr : 1 ≤ r) (hrJ : 2*r ≤ J)
    (ha : a.natAbs.Coprime q) (hv : v ∈ units q) (he : a + v = (q:ℤ) * k)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    ‖row A B ((a:ℝ)/q + β) r - (if r = q then coeff q * geom A B β else 0)‖ ≤
      60 * (J:ℝ) * logs X ^ 2 := by
  let θ := (a:ℝ)/q + β
  let s := if r = q then (units r).erase v else units r
  have hsub : s ⊆ units r := by
    unfold s
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hne : ∀ u ∈ s, ¬(r = q ∧ u = v) := by
    rintro u hu ⟨rfl,rfl⟩
    simp [s] at hu
  have hsum := sum_except A B hq hr ha hv he hrJ hβ s hsub hne
  have heq : row A B θ r - (if r = q then coeff q * geom A B β else 0) =
      coeff r * ∑ u ∈ s, geom A B (θ + (u:ℝ)/r) := by
    by_cases h : r = q
    · subst r
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have hi : θ + (v:ℝ)/q = β + k := by
        have he' : (a:ℝ) + v = (q:ℝ) * k := by exact_mod_cast he
        unfold θ
        field_simp
        linarith
      rw [row, ite_eq_left rfl, ← add_sum_erase _ _ hv, hi, geom_period,
        mul_add, add_sub_cancel_left]
      simp [s]
    · simp [s,h,row]
  change ‖row A B θ r - _‖ ≤ _
  rw [heq,norm_mul]
  have hc := coeff_mul_le hX hr (show r ≤ X by omega)
  have hqr : (q:ℝ) + r ≤ 2 * J := by exact_mod_cast (show q+r ≤ 2*J by omega)
  calc
    _ ≤ ‖coeff r‖ * ((q:ℝ)*r + (r:ℝ)*r) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖coeff r‖ * r * ((q:ℝ) + r) := by ring
    _ ≤ 30 * logs X ^ 2 * (2 * J) := by gcongr
    _ = _ := by ring

theorem model_approx (A B : ℕ) {X J Q q : ℕ} {a : ℤ} (hX : 10 ≤ X)
    (hJX : J ≤ X) (hQJ : 2*Q ≤ J) (hq : 1 ≤ q) (hqJ : q ≤ J)
    (ha : a.natAbs.Coprime q) {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    ‖block (model Q) ((a:ℝ)/q + β) A B - (if q ≤ Q then coeff q * geom A B β else 0)‖ ≤
      60 * (J:ℝ) * Q * logs X ^ 2 := by
  obtain ⟨v,hv,k,he⟩ := find_unit hq ha
  have hm : (if q ≤ Q then coeff q * geom A B β else 0) =
      ∑ r ∈ Icc 1 Q, if r = q then coeff q * geom A B β else 0 := by
    simp only [sum_ite_eq',mem_Icc,hq,true_and]
  rw [model_sum,hm,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ Icc 1 Q, 60 * (J:ℝ) * logs X ^ 2 := by
      apply sum_le_sum
      intro r hr
      rw [mem_Icc] at hr
      exact row_bound A B hX hJX hq hqJ hr.1 (by omega) ha hv he hβ
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; ring

theorem tail_main {X Q q A B : ℕ} (hX : 10 ≤ X) (hq : 1 ≤ q) (hqX : q ≤ X)
    (hb : B ≤ X) (β : ℝ) :
    ‖coeff q * geom A B β - (if q ≤ Q then coeff q * geom A B β else 0)‖ ≤
      30 * logs X ^ 2 * ((X:ℝ) / (Q+1:ℝ)) := by
  by_cases h : q ≤ Q
  · rw [ite_eq_left h,sub_self,norm_zero]
    positivity
  rw [ite_eq_right h,sub_zero,norm_mul]
  have h1 : (Q:ℝ)+1 ≤ q := by exact_mod_cast (show Q+1 ≤ q by omega)
  have h2 : ‖geom A B β‖ ≤ (X:ℝ) := (geom_size A B β).trans (by exact_mod_cast hb)
  have h3 := coeff_mul_le hX hq hqX
  calc
    _ ≤ ‖coeff q‖ * (X:ℝ) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖coeff q‖ * ((Q:ℝ)+1) * ((X:ℝ) / (Q+1:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h3) (by positivity)

end PCFourier
