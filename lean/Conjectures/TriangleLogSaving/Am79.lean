import Mathlib

/- On the centered unit interval, compute the Fourier coefficients by an elementary integral. Use Parseval on the residual, telescope its two squared sinc tails separately, and move the resulting energy back to the requested period. -/


open MeasureTheory Real
noncomputable section
namespace Fourier79

def ph (x : ℝ) := Complex.exp (Complex.I*(x:ℂ))
def phi (m : ℤ) (x : ℝ) := ph (2*π*m*x)
def A (θ : ℝ) (m : ℤ) := Real.sinc ((θ+2*π*m)/2)
def poly (θ : ℝ) (S : Finset ℤ) (x : ℝ) := ∑ m ∈ S, (A θ m:ℂ) * phi m x
def G (θ : ℝ) (S : Finset ℤ) (x : ℝ) := ph (-θ*x)-poly θ S x

lemma kernel (t : ℝ) :
    (∫ x in (-1/2:ℝ)..(1/2), ph (-2*t*x)) = (Real.sinc t:ℂ) := by
  by_cases ht : t = 0
  · subst t; norm_num [ph, intervalIntegral.integral_const]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  let c := -2*(t:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht') Complex.I_ne_zero
  have he : (fun x : ℝ => ph (-2*t*x)) = (fun x : ℝ => Complex.exp (c*x)) := by
    funext x
    unfold ph c
    push_cast
    congr 1; ring
  rw [he, integral_exp_mul_complex hc, Real.sinc_of_ne_zero ht]
  push_cast
  rw [show c*(1/2:ℂ) = -(t:ℂ)*Complex.I by unfold c; ring,
      show c*(-1/2:ℂ) = (t:ℂ)*Complex.I by unfold c; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  unfold c
  have hi := Complex.I_ne_zero
  field_simp
  ring

lemma character (m : ℤ) :
    (∫ x in (-1/2:ℝ)..(1/2), phi m x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m; norm_num [phi,ph,intervalIntegral.integral_const]
  have h : ((-m:ℤ):ℝ)*π ≠ 0 := mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr hm) pi_pos.ne'
  have he : phi m = (fun x => ph (-2*(((-m:ℤ):ℝ)*π)*x)) := by
    funext x; unfold phi; push_cast; congr 1; ring
  rw [he, kernel, Real.sinc_of_ne_zero h, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero,
    ite_eq_right hm]

lemma periodic_phi (m : ℤ) : Function.Periodic (phi m) 1 := by
  intro x
  unfold phi ph
  push_cast
  rw [show Complex.I*(2*(π:ℂ)*m*((x:ℂ)+1)) =
    Complex.I*(2*(π:ℂ)*m*x) + m*(2*(π:ℂ)*Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cG (θ : ℝ) (S : Finset ℤ) : Continuous (G θ S) := by
  unfold G poly phi ph
  fun_prop

theorem coeff (θ : ℝ) (S : Finset ℤ) (m : ℤ) :
    fourierCoeffOn (by norm_num : (-1/2:ℝ)<1/2) (G θ S) m =
      if m ∈ S then 0 else (A θ m:ℂ) := by
  rw [fourierCoeffOn_eq_integral, show (1/2:ℝ)-(-1/2) = 1 by norm_num, div_one, one_smul]
  have he (x : ℝ) : fourier (-m) (x : AddCircle (1:ℝ)) • G θ S x =
      ph (-2*((θ+2*π*m)/2)*x) - ∑ j ∈ S, (A θ j:ℂ) * phi (j-m) x := by
    rw [fourier_coe_apply, smul_eq_mul, G, poly, mul_sub, Finset.mul_sum]
    congr 1
    · unfold ph
      rw [← Complex.exp_add]
      push_cast; congr 1; ring
    · apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm]
      congr 1
      unfold phi ph
      rw [← Complex.exp_add]
      push_cast; congr 1; ring
  have h1 : Continuous (fun x => ph (-2*((θ+2*π*m)/2)*x)) := by unfold ph; fun_prop
  have h2 : ∀ j : ℤ, Continuous (fun x => (A θ j:ℂ)*phi (j-m) x) := by
    intro j; unfold phi ph; fun_prop
  have h3 : Continuous (fun x => ∑ j ∈ S, (A θ j:ℂ) * phi (j-m) x) :=
    continuous_finsetSum _ (fun j _ => h2 j)
  simp_rw [he]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
    kernel, intervalIntegral.integral_finsetSum (fun j _ => (h2 j).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, character, sub_eq_zero, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ S <;> simp [A,hm]

end Fourier79
end

open Real
namespace Fourier79

lemma one_tail (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (N : ℕ) (hN : 1 ≤ N)
    (hz : ∀ i ≤ N, f i = 0) (hb : ∀ i, N < i → f i ≤ (1:ℝ)/(i:ℝ)^2) :
    ∑' i, f i ≤ 1/(N:ℝ) := by
  have h (M : ℕ) : ∑ i ∈ Finset.range M, f i ≤ 1/(N:ℝ) - 1/(max (N:ℝ) ((M:ℝ)-1)) := by
    induction M with
    | zero => simp [max_eq_left (show (-1:ℝ) ≤ (N:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N])] 
    | succ i ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_cancel_right]
      by_cases hi : i ≤ N
      · have hir : (i:ℝ) ≤ N := by exact_mod_cast hi
        rw [max_eq_left hir, hz i hi, add_zero]
        rwa [max_eq_left (show (i:ℝ)-1 ≤ N by linarith)] at ih
      have hn : (N:ℝ) ≤ (i:ℝ)-1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (show N + 1 ≤ i by omega)
      have hi₀ : 1 < (i:ℝ) := by exact_mod_cast (show 1 < i by omega)
      have hi₁ : 0 < (i:ℝ)-1 := by linarith
      have hi₂ : 0 < (i:ℝ) := by linarith
      rw [max_eq_right hn] at ih
      rw [max_eq_right (show (N:ℝ) ≤ i by linarith)]
      have hstep : (1:ℝ)/(i:ℝ)^2 ≤ 1/((i:ℝ)-1)-1/(i:ℝ) := by
        field_simp
        linarith
      linarith [hb i (by omega)]
  apply Real.tsum_le_of_sum_range_le hf
  intro M
  exact (h M).trans (sub_le_self _ (by positivity))

lemma two_tail (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f) (k : ℤ)
    (N : ℕ) (hN : 1 ≤ N)
    (hz : ∀ m ∈ Finset.Icc (k-N) (k+N), f m = 0)
    (hb : ∀ m ∉ Finset.Icc (k-N) (k+N), f m ≤ (1:ℝ)/((m:ℝ)-k)^2) :
    ∑' i, f i ≤ 2/(N:ℝ) := by
  let g := fun i : ℤ => f (k+i)
  have hg : Summable g := hs.comp_injective (i := fun i => k + i) (add_right_injective k)
  have hp : Summable (fun i : ℕ => g i) := hg.comp_injective Nat.cast_injective
  have hn : Summable (fun i : ℕ => g (-i)) :=
    hg.comp_injective (i := fun i : ℕ => -(i:ℤ)) (neg_injective.comp Nat.cast_injective)
  have hpos : ∑' i : ℕ, g i ≤ 1/(N:ℝ) := by
    apply one_tail _ (fun _ => hf _) _ hN
    · intro i hi; exact hz _ (Finset.mem_Icc.mpr (by omega))
    · intro i hi
      have hm := hb (k+i) (by rw [Finset.mem_Icc]; omega)
      simpa [g] using hm
  have hneg : ∑' i : ℕ, g (-i) ≤ 1/(N:ℝ) := by
    apply one_tail _ (fun _ => hf _) _ hN
    · intro i hi; exact hz _ (Finset.mem_Icc.mpr (by omega))
    · intro i hi
      have hm := hb (k+ -i) (by rw [Finset.mem_Icc]; omega)
      simpa [g] using hm
  have hh : ∑' i, f i = ∑' i, g i := ((Equiv.addLeft k).tsum_eq f).symm
  rw [hh, Summable.tsum_of_nat_of_neg hp hn]
  have h0 : 0 ≤ g 0 := hf _
  rw [show (2:ℝ)/N=1/(N:ℝ)+1/(N:ℝ) by ring]
  exact (sub_le_self _ h0).trans (add_le_add hpos hneg)

end Fourier79

open Real MeasureTheory Set
noncomputable section

namespace Fourier79

def err (θ : ℝ) (S : Finset ℤ) (x : ℝ) :=
  ‖ph (-θ*(x-(⌊x+1/2⌋:ℝ))) - poly θ S x‖^2

lemma eperiod (θ : ℝ) (S : Finset ℤ) : Function.Periodic (err θ S) 1 := by
  intro x
  have hp : poly θ S (x+1) = poly θ S x := by
    unfold poly
    exact Finset.sum_congr rfl fun m _ => by rw [periodic_phi m x]
  unfold err
  rw [hp, show x+1+1/2 = (x+1/2)+1 by ring, Int.floor_add_one,
      Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

lemma err_eq (θ : ℝ) (S : Finset ℤ) :
    IntegrableOn (err θ S) (Icc 0 1) ∧ (∫ x in Icc (0:ℝ) 1, err θ S x) =
      ∫ x in (-1/2:ℝ)..(1/2), ‖G θ S x‖^2 := by
  have h : (-1/2:ℝ) ≤ 1/2 := by norm_num
  have he : EqOn (err θ S) (fun x => ‖G θ S x‖^2) (Ico (-1/2) (1/2)) := by
    intro x hx
    have h0 : ⌊x+1/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [err, h0, Int.cast_zero, sub_zero, G]
  have hi : IntervalIntegrable (err θ S) volume (-1/2) (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h, integrableOn_Icc_iff_integrableOn_Ico]
    exact ((cG θ S).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      |>.congr_fun he.symm measurableSet_Ico
  have hper := eperiod θ S
  have hhi : IntervalIntegrable (err θ S) volume (-1/2) (-1/2+1) := by
    rwa [show (-1/2:ℝ)+1 = 1/2 by norm_num]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
    (hper.intervalIntegrable one_ne_zero hhi 0 1),?_⟩
  have hp := hper.intervalIntegral_add_eq 0 (-1/2)
  rw [zero_add, show (-1/2:ℝ)+1 = 1/2 by norm_num] at hp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hp,
      intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico he

lemma sinc_bound (θ : ℝ) (k m : ℤ) (hk : |θ+2*π*k| ≤ π) (hne : m ≠ k) :
    ‖(A θ m:ℂ)‖ ^ 2 ≤ (1:ℝ)/((m:ℝ)-k)^2 := by
  let d := (m:ℝ)-k
  have hd : 1 ≤ |d| := by
    unfold d
    rw [le_abs]
    rcases lt_or_gt_of_ne hne with h|h
    · right; have h' : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
      linarith
    · left; have h' : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
      linarith
  let t := (θ+2*π*m)/2
  have hx : |d| ≤ |t| := by
    have h1 := abs_sub_le (θ+2*π*m) 0 (θ+2*π*k)
    rw [sub_zero, zero_sub, abs_neg, show θ+2*π*m - (θ+2*π*k) = 2*π*d by unfold d; ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2*π)] at h1
    unfold t
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_gt_three]
  have ht : t ≠ 0 := abs_pos.mp (by linarith)
  rw [Complex.norm_real, norm_eq_abs, A, sinc_of_ne_zero ht, abs_div, div_pow, sq_abs]
  change (sin t)^2 / |t|^2 ≤ 1/d^2
  have hs : (sin t)^2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one t) 2
  have hd' : 0 < |d| := lt_of_lt_of_le zero_lt_one hd
  rw [← sq_abs d]
  exact div_le_div₀ (by norm_num) hs (pow_pos hd' 2) (pow_le_pow_left₀ (abs_nonneg _) hx 2)

theorem result (θ : ℝ) (k : ℤ) (N : ℕ) (hk : |θ+2*π*k| ≤ π) (hN : 1 ≤ N) :
    let S := Finset.Icc (k-N) (k+N)
    IntegrableOn (err θ S) (Icc 0 1) ∧ (∫ x in Icc (0:ℝ) 1, err θ S x) ≤ 2/N := by
  intro S
  obtain ⟨hi,he⟩ := err_eq θ S
  refine ⟨hi, he.trans_le ?_⟩
  have h : (-1/2:ℝ) < 1/2 := by norm_num
  have hg := (cG θ S).norm.continuousOn
    (s := Icc (-1/2:ℝ) (1/2))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hg
  have hl : MemLp (G θ S) 2 (volume.restrict (Ioc (-1/2) (1/2))) := by
    refine MemLp.of_bound (cG θ S).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact hB ⟨x, Ioc_subset_Icc_self hx, rfl⟩
  have hp := hasSum_sq_fourierCoeffOn h hl
  rw [show (1/2:ℝ)-(-1/2) = 1 by norm_num, inv_one, one_smul] at hp
  rw [← hp.tsum_eq]
  refine two_tail _ (fun i => sq_nonneg _) hp.summable k N hN ?_ ?_
  · intro m hm; rw [coeff, ite_eq_left (show m ∈ S from hm)]; simp
  · intro m hm
    rw [coeff, ite_eq_right (show m ∉ S from hm)]
    apply sinc_bound θ k m hk
    intro hf; subst m
    exact hm (Finset.mem_Icc.mpr (by omega))

end Fourier79
end

theorem Conjectures.TriangleLogSaving.Am79 : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (k : ℤ) (N : ℕ),
 |θ+2*Real.pi*k| ≤ Real.pi → 1 ≤ N →
 let a := fun m : ℤ => let t := (θ+2*Real.pi*m)/2
                       if t = 0 then 1 else Real.sin t/t
 let f := fun x : ℝ => e (-θ*(x-(⌊x+1/2⌋:ℝ)))
 let P := fun x : ℝ => ∑ m ∈ Finset.Icc (k-N) (k+N), (a m:ℂ)*e (2*Real.pi*m*x)
 let R := fun x => ‖f x-P x‖^2
 IntegrableOn R (Set.Icc 0 1) ∧ (∫ x in Set.Icc (0:ℝ) 1, R x) ≤ C/N := by
  intro e
  refine ⟨2, by norm_num, ?_⟩
  intro θ k N hk hN
  exact Fourier79.result θ k N hk hN
