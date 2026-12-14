import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPruning
import Mathlib.Analysis.Fourier.ZMod

section
noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticMinor KawadaWooley.QuarticDifference
open KawadaWooley.QuarticPruning

namespace KawadaWooley.QuarticResonant

def shiftSum (P α : ℝ) (h : ℤ) :=
  ∑ n ∈ Ioc (sliceStart P h) (sliceStart P h+sliceLength P h), e (cubic α h (n:ℝ))

/-- The part of Vaughan's differenced quartic sum for which q divides the shift. -/
def divisibleKernel (P W : ℝ) (q : ℕ) (α : ℝ) := ∑ h ∈ (allowedShifts P W).filter
    (fun h => (q:ℤ) ∣ h), shiftSum P α h

/-- Complementary shifts are explicitly isolated at each modulus. -/
theorem kernel_split (P W : ℝ) (q : ℕ) (α : ℝ) : shortKernel P W α = divisibleKernel P W q α +
    ∑ h ∈ (allowedShifts P W).filter (fun h => ¬ (q:ℤ) ∣ h), shiftSum P α h := by
  rw [kernel_as_slices]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

private theorem shift_translate (a : ℤ) {q : ℕ} (hq : 0 < q) {h : ℤ} (hd : (q:ℤ) ∣ h) (P β : ℝ) :
    shiftSum P ((a:ℝ)/q+β) h = shiftSum P β h := by
  obtain ⟨k,rfl⟩ := hd
  unfold shiftSum
  apply sum_congr rfl
  intro n _
  let m : ℤ := a*k*(4*(n:ℤ)^3+6*((q:ℤ)*k)*(n:ℤ)^2+4*((q:ℤ)*k)^2*(n:ℤ)+((q:ℤ)*k)^3)
  have he : cubic ((a:ℝ)/q+β) ((q:ℤ)*k) (n:ℝ) = (m:ℝ)+cubic β ((q:ℤ)*k) (n:ℝ) := by
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    dsimp [m,cubic]
    push_cast
    field_simp
  rw [he,e_add,e_intCast,one_mul]

theorem divisible_translate (a : ℤ) {q : ℕ} (hq : 0 < q) (P W β : ℝ) :
    divisibleKernel P W q ((a:ℝ)/q+β) = divisibleKernel P W q β := by
  apply sum_congr rfl
  intro h hh
  exact shift_translate a hq (mem_filter.mp hh).2 P β

private theorem quotient_reindex {q : ℕ} (hq : 0 < q) (S : Finset ℤ)
    (hdiv : ∀ h ∈ S, (q:ℤ) ∣ h) {H : ℕ} (hn : ∀ h ∈ S, h ≠ 0 ∧ h.natAbs ≤ H)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ h ∈ S, f h.natAbs) ≤ 2*∑ k ∈ Icc 1 (H/q), f (q*k) := by
  let F := fun h : ℤ => h/(q:ℤ)
  have hre (h : ℤ) (hh : h ∈ S) : F h*(q:ℤ)=h := Int.ediv_mul_cancel (hdiv h hh)
  have hi : Set.InjOn F S := by
    intro x hx y hy he
    simpa [hre x hx,hre y hy] using congrArg (fun k : ℤ => k*(q:ℤ)) he
  have habs (h : ℤ) (hh : h ∈ S) : h.natAbs = q*(F h).natAbs := by
    conv_lhs => rw [← hre h hh]
    simp [Int.natAbs_mul,mul_comm]
  have hk (k : ℤ) (hk : k ∈ S.image F) : k ≠ 0 ∧ k.natAbs ≤ H/q := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
    have hn' := hn h hh
    have h := habs h hh
    constructor
    · intro hz
      rw [hz] at h
      simp at h
      omega
    · apply (Nat.le_div_iff_mul_le hq).mpr
      rw [mul_comm,← h]
      exact hn'.2
  calc _ = ∑ h ∈ S, f (q*(F h).natAbs) := sum_congr rfl (fun h hh => congrArg f (habs h hh))
       _ = ∑ k ∈ S.image F, f (q*k.natAbs) := by rw [sum_image hi]
       _ ≤ _ := KawadaWooley.QuarticPruning.sum_abs_shifts hk (fun k => f (q*k)) (fun k => hf _)

theorem divisible_kernel_bound (a : ℤ) {q H : ℕ} (hq : 0 < q) {P W β : ℝ}
    (hP : 0 < P) (hβ : 0 ≤ β) (hcut : ⌊cutoff P W⌋ ≤ (H:ℤ)) (hsmall : β*H*P^2 ≤ 1/100) :
    ‖divisibleKernel P W q ((a:ℝ)/q+β)‖ ≤ 8*∑ k ∈ Icc 1 (H/q), P/(1+β*q*k*P^3) := by
  rw [divisible_translate a hq]
  let S := (allowedShifts P W).filter (fun h => (q:ℤ) ∣ h)
  let f := fun n : ℕ => P/(1+β*n*P^3)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hn (h : ℤ) (hh : h ∈ S) : h ≠ 0 ∧ h.natAbs ≤ H := by
    obtain ⟨h0,hb⟩ := mem_erase.mp (mem_filter.mp hh).1
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨h0,by omega⟩
  calc _ ≤ ∑ h ∈ S, ‖shiftSum P β h‖ := norm_sum_le _ _
       _ ≤ ∑ h ∈ S, 4*f h.natAbs := by
           apply sum_le_sum
           intro h hh
           have hcast : ((h.natAbs:ℕ):ℝ) = |(h:ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
           have hh' : |(h:ℝ)| ≤ (H:ℝ) := hcast ▸ (show ((h.natAbs:ℕ):ℝ) ≤ H by exact_mod_cast (hn h hh).2)
           have hsm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hβ)
             (sq_nonneg P)).trans hsmall
           simpa only [shiftSum,f,hcast,mul_div_assoc] using central_slice hP hβ h hsm
       _ = 4*∑ h ∈ S, f h.natAbs := (mul_sum ..).symm
       _ ≤ 4*(2*∑ k ∈ Icc 1 (H/q), f (q*k)) := mul_le_mul_of_nonneg_left
          (quotient_reindex hq S (fun _ hh => (mem_filter.mp hh).2) hn f hf) (by norm_num)
       _ = _ := by simp only [f,Nat.cast_mul,← mul_assoc]; ring

/-- The resonant shifts at every reduced or unreduced rational give one full power of q
in the integrated bound. -/
theorem weighted_divisible_pruning (a : ℤ) {q H : ℕ} (hq : 0 < q) (hqH : q ≤ H)
    {P W B T : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (hcut : ⌊cutoff P W⌋ ≤ (H:ℤ))
    (hsmall : B*H*P^2 ≤ 1/100) (f : ℝ → ℂ) (hc : Continuous f)
    (ht : ∀ β ∈ Set.Icc 0 B, ‖f β‖ ≤ T) :
    (∫ β in (0:ℝ)..B, ‖divisibleKernel P W q ((a:ℝ)/q+β)‖ * ‖f β‖^2) ≤
      8*T^2*(1+Real.log (H/q:ℕ))*Real.log (1+B*q*(H/q:ℕ)*P^3)/(q*P^2) := by
  let L := H/q
  have hL : 0 < L := Nat.div_pos hqH hq
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let d := fun y : ℝ => ∑ k ∈ Icc 1 L, P/(1+y*k*P^3)
  have hd : ContinuousOn (fun β : ℝ => d (β*q)) (Set.uIcc 0 B) := by
    apply continuousOn_finsetSum
    intro h _
    have hg : Continuous (fun β : ℝ => 1+β*(q:ℝ)*(h:ℝ)*P^3) :=
      continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).mul continuous_const)
    apply ContinuousOn.div continuousOn_const hg.continuousOn
    intro β hβ
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have hK : Continuous (divisibleKernel P W q) := by
    apply continuous_finsetSum
    intro h _
    apply continuous_finsetSum
    intro n _
    exact AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (continuous_id.mul continuous_const)
  have h := local_pruning_integral (q := 1) (by decide) hL hP (mul_nonneg hB hq'.le)
  simp [Nat.divisors_one] at h
  change (∫ y in (0:ℝ)..B*q, d y) ≤ _ at h
  calc _ ≤ ∫ β in (0:ℝ)..B, (8*T^2)*d (β*q) := by
           apply intervalIntegral.integral_mono_on hB
             (((hK.comp (continuous_const.add continuous_id)).norm.mul (hc.norm.pow 2)).intervalIntegrable _ _)
             ((continuousOn_const.mul hd).intervalIntegrable)
           intro β hβ
           have hz := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ.2
             (Nat.cast_nonneg H)) (sq_nonneg P)).trans hsmall
           have hk := divisible_kernel_bound a hq hP hβ.1 hcut hz
           have ht' := pow_le_pow_left₀ (norm_nonneg _) (ht β hβ) 2
           have hdβ : 0 ≤ d (β*q) := sum_nonneg fun k _ => by have := hβ.1; positivity
           change ‖divisibleKernel P W q ((a:ℝ)/q+β)‖ * ‖f β‖^2 ≤ (8*T^2)*d (β*q)
           change ‖divisibleKernel P W q ((a:ℝ)/q+β)‖ ≤ 8*d (β*q) at hk
           exact (mul_le_mul hk ht' (sq_nonneg _) (mul_nonneg (by norm_num) hdβ)).trans_eq (by ring)
       _ = (8*T^2*(q:ℝ)⁻¹)*(∫ y in (0:ℝ)..B*q, d y) := by
           rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right d hq'.ne', zero_mul]
           simp only [smul_eq_mul]
           ring
       _ ≤ (8*T^2*(q:ℝ)⁻¹)*((1+Real.log L)*Real.log (1+B*q*L*P^3)/P^2) :=
           mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by dsimp [L]; ring

end KawadaWooley.QuarticResonant
end
end

section
noncomputable section
open Finset
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticMinor KawadaWooley.QuarticDifference
open KawadaWooley.QuarticPruning KawadaWooley.QuarticResonant

namespace KawadaWooley.QuarticCompletion

/-- Complete coefficient in Vaughan's Fourier decomposition of the differenced quartic. -/
def rationalPhase {q : ℕ} [NeZero q] (a h : ℤ) (x : ZMod q) : ℂ :=
  ZMod.stdAddChar ((a:ZMod q)*(4*(h:ZMod q)*x^3+6*(h:ZMod q)^2*x^2+4*(h:ZMod q)^3*x+(h:ZMod q)^4))

def completeCoeff {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) := ZMod.dft (rationalPhase a h) b

def twistedSum {q : ℕ} [NeZero q] (P β : ℝ) (h : ℤ) (b : ZMod q) :=
  ∑ n ∈ Ioc (sliceStart P h) (sliceStart P h+sliceLength P h), e (cubic β h n + (b.val:ℝ)/q*n)

theorem rationalPhase_integer {q : ℕ} [NeZero q] (a h : ℤ) (n : ℕ) :
    rationalPhase (q := q) a h n = e (cubic ((a:ℝ)/q) h n) := by
  let k := a*cubicPhase n h
  have hk : (k:ZMod q) = (a:ZMod q)*(4*(h:ZMod q)*(n:ZMod q)^3+6*(h:ZMod q)^2*(n:ZMod q)^2+
      4*(h:ZMod q)^3*(n:ZMod q)+(h:ZMod q)^4) := by simp [k,cubicPhase]
  rw [rationalPhase,← hk,ZMod.stdAddChar_coe]
  unfold e cubic
  congr 1
  dsimp [k,cubicPhase]
  push_cast
  ring

theorem linearPhase_integer {q : ℕ} [NeZero q] (b : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (b*(n:ZMod q)) = e ((b.val:ℝ)/q*n) := by
  rw [show b*(n:ZMod q) = ((b.val*(n:ℤ):ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

/-- Exact finite Fourier completion, with all endpoints preserved. -/
theorem shift_fourier_completion {q : ℕ} [NeZero q] (a h : ℤ) (P β : ℝ) :
    shiftSum P ((a:ℝ)/q+β) h = (q:ℂ)⁻¹ *
      ∑ b : ZMod q, completeCoeff a h b*twistedSum P β h b := by
  classical
  have hinv (n : ℕ) : rationalPhase (q := q) a h n =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, e ((b.val:ℝ)/q*n) * completeCoeff a h b := by
    have hy := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (rationalPhase a h)) (n:ZMod q)
    simpa only [ZMod.invDFT_apply,smul_eq_mul,linearPhase_integer,completeCoeff] using hy.symm
  have hsum (n : ℕ) : e (cubic ((a:ℝ)/q+β) h n) =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, completeCoeff a h b * e (cubic β h n + (b.val:ℝ)/q*n) := by
    rw [show cubic ((a:ℝ)/q+β) h n = cubic ((a:ℝ)/q) h n + cubic β h n by unfold cubic; ring,
      e_add,← rationalPhase_integer,hinv,mul_assoc,sum_mul]
    apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
    apply sum_congr rfl
    intro b _
    rw [e_add]
    ring
  unfold shiftSum twistedSum
  simp_rw [hsum]
  rw [← mul_sum]
  apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Finset.mul_sum]

/-- Kuzmin–Landau estimate for nonzero rational twists of a monotone normalized cubic.
d is the distance of the twisting numerator to the nearest multiple of q. -/
private theorem twist_phase_bound {P γ h : ℝ} {a b : ℕ} (hab : a ≤ b) (hP : 0 < P) (hγ : 0 ≤ γ)
    {q m : ℕ} (hm0 : 0 < m) (hmq : m < q) (hsmall : γ*P^2*(q:ℝ) ≤ 1/100)
    (hbox : ∀ y ∈ Set.Icc (a:ℝ) (b:ℝ), P ≤ y ∧ y ≤ 2*P ∧ P ≤ y+h ∧ y+h ≤ 2*P) :
    ‖∑ n ∈ Icc a b, e (phase γ h n + (m:ℝ)/q*n)‖ ≤ 2*(q:ℝ)/(min m (q-m):ℕ) := by
  let d := min m (q-m)
  let l := (d:ℝ)/(2*q)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by unfold d; omega)
  have hd1 : (d:ℝ) ≤ m := by exact_mod_cast min_le_left m (q-m)
  have hd2 : (d:ℝ) ≤ (q:ℝ)-m := by
    rw [← Nat.cast_sub hmq.le]
    exact_mod_cast min_le_right m (q-m)
  have hmg : (m:ℝ)+1 ≤ q := by exact_mod_cast hmq
  have hml : 1 ≤ (m:ℝ) := by exact_mod_cast hm0
  have hl : 0 < l := div_pos hd (by positivity)
  have hl' : l ≤ 1/2 := by apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr; linarith
  let g := fun y : ℝ => phase γ h y + (m:ℝ)/q*y
  have hder (y : ℝ) : deriv g y = deriv (phase γ h) y + m/q := by
    have hf : DifferentiableAt ℝ (phase γ h) y := by unfold phase; fun_prop
    have hy : HasDerivAt (fun y : ℝ => (m:ℝ)/q*y) ((m:ℝ)/q) y := by simpa using (hasDerivAt_id y).const_mul ((m:ℝ)/q)
    exact (hf.hasDerivAt.add hy).deriv
  have hmon : MonotoneOn (deriv g) (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro u hu v hv huv
    rw [hder,hder,deriv_phase,deriv_phase]
    apply add_le_add_left
    obtain ⟨hu0,_,huh,_⟩ := hbox u hu
    obtain ⟨hv0,_,_,_⟩ := hbox v hv
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+(u+h) by linarith)]
  have hband (y : ℝ) (hya : (a:ℝ) ≤ y) (hyb : y ≤ (b:ℝ)) : l ≤ deriv g y ∧ deriv g y ≤ 1-l := by
    rw [hder,deriv_phase]
    obtain ⟨hy,hy',hs,hs'⟩ := hbox y ⟨hya,hyb⟩
    have h1 := mul_le_mul hs' hs' (by linarith : 0 ≤ y+h) (by positivity)
    have h2 := mul_le_mul hs' hy' (by linarith : 0 ≤ y) (by positivity)
    have h3 := mul_le_mul hy' hy' (by linarith : 0 ≤ y) (by positivity)
    have hh : (y+h)^2+(y+h)*y+y^2 ≤ 12*P^2 := by nlinarith only [h1,h2,h3]
    have hz : 0 ≤ (y+h)^2+(y+h)*y+y^2 := by
      have h4 := mul_nonneg (by linarith : 0 ≤ y+h) (by linarith : 0 ≤ y)
      nlinarith [sq_nonneg (y+h),sq_nonneg y]
    have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ γ*4*(q:ℝ) by positivity)
    have hnon := mul_nonneg (show 0 ≤ γ*4*(q:ℝ) by positivity) hz
    dsimp [l]
    constructor <;> field_simp <;> nlinarith only [hd1,hd2,hml,hmg,hnon,hg,hsmall]
  have hgc : ContDiff ℝ 1 g := by unfold g phase; fun_prop
  have hk := KusminLandau.continuous_estimate a b hab g hgc hmon l hl hl' hband
  change ‖∑ n ∈ Icc a b, Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/l at hk
  have he (n : ℕ) : e (phase γ h n + (m:ℝ)/q*n) = Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold e g
    congr 1
    ring
  simp_rw [he]
  apply hk.trans_eq
  dsimp [l,d]
  rw [one_div, inv_div]


theorem twisted_positive {P β : ℝ} (hP : 0 < P) (hβ : 0 ≤ β) (h : ℤ)
    {q : ℕ} [NeZero q] (b : ZMod q) (hb : b ≠ 0)
    (hsmall : β*|(h:ℝ)| *P^2*(q:ℝ) ≤ 1/100) :
    ‖twistedSum P β h b‖ ≤ 2*(q:ℝ)/(min b.val (q-b.val):ℕ) := by
  let a := sliceStart P h+1
  let c := sliceStart P h+sliceLength P h
  let m := b.val
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun hz => hb (ZMod.val_injective q (by simpa [m] using hz)))
  have hmq : m < q := b.val_lt
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hm' : (q-m:ℕ) < q := by omega
  have hm0' : 0 < (q-m:ℕ) := by omega
  have hi : Ioc (sliceStart P h) c = Icc a c := by ext x; simp [a]
  change ‖∑ n ∈ Ioc (sliceStart P h) c, e (cubic β h n + (m:ℝ)/q*n)‖ ≤ _
  rw [hi]
  by_cases hac : a ≤ c
  · have hlen : 0 < sliceLength P h := by unfold a c at hac; omega
    have hbox := slice_box hP h hlen (show c = _ from rfl)
    by_cases hh : 0 ≤ (h:ℝ)
    · rw [abs_of_nonneg hh] at hsmall
      have he (n : ℕ) : cubic β h n = phase (β*(h:ℝ)) h n := by unfold cubic phase; ring
      simp_rw [he]
      exact twist_phase_bound hac hP (mul_nonneg hβ hh) hm0 hmq hsmall hbox
    · have hh' := (lt_of_not_ge hh).le
      rw [abs_of_nonpos hh'] at hsmall
      let γ := β*(-(h:ℝ))
      have he (n : ℕ) : e (cubic β h n + (m:ℝ)/q*n) =
          star (e (phase γ h n+((q-m:ℕ):ℝ)/q*n)) := by
        rw [star_e]
        have hx : cubic β h n + (m:ℝ)/q*n = (n:ℝ) - (phase γ h n+((q-m:ℕ):ℝ)/q*n) := by
          unfold γ phase cubic
          rw [Nat.cast_sub hmq.le]
          field_simp
          ring
        rw [hx,sub_eq_add_neg,e_add,e_natCast,one_mul]
      simp_rw [he]
      rw [← star_sum,norm_star]
      have hy := twist_phase_bound hac hP (mul_nonneg hβ (neg_nonneg.mpr hh')) hm0' hm' hsmall hbox
      have hm2 : q-(q-m) = m := by omega
      simpa only [hm2,min_comm (q-m) m,m,γ] using hy
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hac),sum_empty,norm_zero]
    positivity

/-- A sum of the reciprocal distances to zero modulo q costs only a harmonic logarithm. -/
theorem sum_inv_dist {q : ℕ} [NeZero q] :
    (∑ b ∈ (univ : Finset (ZMod q)).erase 0, ((min b.val (q-b.val):ℕ):ℝ)⁻¹) ≤
      2*(1+Real.log q) := by
  let S : Finset (ZMod q) := univ.erase 0
  have hf (b : ZMod q) (hb : b ∈ S) : 0 < b.val ∧ b.val < q :=
    ⟨Nat.pos_of_ne_zero (fun h => (mem_erase.mp hb).1 (ZMod.val_injective q (by simpa using h))),b.val_lt⟩
  have hsum (F : ZMod q → ℕ) (hinj : Set.InjOn F S) (hr : ∀ b ∈ S, F b ∈ Icc 1 q) :
      (∑ b ∈ S, ((F b:ℕ):ℝ)⁻¹) ≤ 1+Real.log q := by
    have hsub : S.image F ⊆ Icc 1 q := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact hr b hb
    calc _ = ∑ n ∈ S.image F, (n:ℝ)⁻¹ := by rw [sum_image hinj]
         _ ≤ ∑ n ∈ Icc 1 q, (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
         _ = (harmonic q:ℝ) := by simp [harmonic_eq_sum_Icc]
         _ ≤ _ := harmonic_le_one_add_log q
  have h1 := hsum ZMod.val (fun x _ y _ he => ZMod.val_injective q he)
    (fun b hb => mem_Icc.mpr ⟨(hf b hb).1,(hf b hb).2.le⟩)
  have hinj : Set.InjOn (fun b : ZMod q => q-b.val) S := by
    intro x hx y hy he
    have hx' := (hf x hx).2
    have hy' := (hf y hy).2
    dsimp only at he
    exact ZMod.val_injective q (by omega)
  have h2 := hsum _ hinj (by intro b hb; have := hf b hb; exact mem_Icc.mpr ⟨by omega,by omega⟩)
  calc _ ≤ ∑ b ∈ S, ((b.val:ℝ)⁻¹ + ((q-b.val:ℕ):ℝ)⁻¹) := by
           apply sum_le_sum
           intro b hb
           rcases le_total b.val (q-b.val) with hl|hl
           · rw [min_eq_left hl]; exact le_add_of_nonneg_right (by positivity)
           · rw [min_eq_right hl]; exact le_add_of_nonneg_left (by positivity)
       _ = _ := sum_add_distrib
       _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)


/-- Fourier completion plus cancellation of every nonzero rational twist. The only arithmetic
input on the right is the maximum of the unnormalized complete Fourier coefficients. -/
theorem complete_error {q : ℕ} [NeZero q] (a h : ℤ) {P β M : ℝ}
    (hP : 0 < P) (hβ : 0 ≤ β) (hsmall : β*|(h:ℝ)| *P^2*(q:ℝ) ≤ 1/100)
    (hM : ∀ b : ZMod q, b ≠ 0 → ‖completeCoeff a h b‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖shiftSum P ((a:ℝ)/q+β) h - (q:ℂ)⁻¹ * completeCoeff a h (0:ZMod q) * shiftSum P β h‖ ≤
      4*M*(1+Real.log q) := by
  classical
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : Finset (ZMod q) := univ.erase 0
  let A := fun b : ZMod q => completeCoeff a h b*twistedSum P β h b
  have h0 : twistedSum P β h (0:ZMod q) = shiftSum P β h := by simp [twistedSum,shiftSum]
  have he := sum_erase_add (s := (univ : Finset (ZMod q))) A (mem_univ (0:ZMod q))
  change (∑ b ∈ S, A b) + A 0 = ∑ b, A b at he
  have he' : shiftSum P ((a:ℝ)/q+β) h - (q:ℂ)⁻¹ * completeCoeff a h (0:ZMod q) * shiftSum P β h =
      (q:ℂ)⁻¹ * ∑ b ∈ S, A b := by
    rw [shift_fourier_completion (q := q) a h P β]
    change (q:ℂ)⁻¹*(∑ b, A b)-_ = _
    rw [← he]
    dsimp only [A]
    rw [h0]
    ring
  rw [he', norm_mul]
  have hnorm : ‖(q:ℂ)⁻¹‖ = (q:ℝ)⁻¹ := by simp
  rw [hnorm]
  have hcoeff : (∑ b ∈ S, ‖A b‖) ≤ (2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [show ‖A b‖ = ‖completeCoeff a h b‖*‖twistedSum P β h b‖ by simp [A]]
    exact (mul_le_mul (hM b (mem_erase.mp hb).1) (twisted_positive hP hβ h b (mem_erase.mp hb).1 hsmall)
      (norm_nonneg _) hM0).trans_eq (by ring)
  calc _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hcoeff) (by positivity)
       _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*(2*(1+Real.log q))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum_inv_dist (by positivity)) (by positivity)
       _ = _ := by field_simp; ring

end KawadaWooley.QuarticCompletion
end
end
