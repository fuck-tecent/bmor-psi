import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Data.Nat.Prime.Nth

section
namespace GoldbachDot.HinzMitsuiWeightedIdeals
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiSectorIdeals HinzMitsuiUnweightedSector HinzMitsuiSectorPartialSummation
open scoped Classical BigOperators Interval
open Set MeasureTheory

noncomputable def frequency (k : ℤ) : ℂ := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)

theorem phase_deriv (k : ℤ) (t : ℝ) : HasDerivAt (phase k) (frequency k * phase k t) t := by
  have h := ((hasDerivAt_id (t:ℂ)).const_mul (frequency k)).cexp
  change HasDerivAt (fun x:ℝ=>Complex.exp (frequency k*(x:ℂ))) _ t
  simpa only [id_eq,mul_one,one_mul,mul_comm,phase,frequency] using h.comp_ofReal

theorem frequency_norm (k : ℤ) : ‖frequency k‖=2*Real.pi*|(k:ℝ)| := by
  unfold frequency
  simp [Real.norm_eq_abs]

theorem integral_phase (k : ℤ) : (∫ t in (0:ℝ)..1,phase k t)=if k=0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    simp [phase]
  · have hp : frequency k≠0 := by
      simpa [frequency,Real.pi_ne_zero] using hk
    have hD (t : ℝ) : HasDerivAt (fun x=> (frequency k)⁻¹*phase k x) (phase k t) t := by
      simpa [←mul_assoc,inv_mul_cancel₀ hp] using (phase_deriv k t).const_mul (frequency k)⁻¹
    have hc : Continuous (phase k) := continuous_iff_continuousAt.mpr fun t=>(phase_deriv k t).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) (hc.intervalIntegrable _ _)]
    have h1 : phase k 1=1 := by simpa using phase_int k 1
    have h0 : phase k 0=1 := by simp [phase]
    rw [h1,h0,sub_self]

 


theorem all_ideal_angle_estimate {r s Y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (k : ℤ) :
    ‖(∑ J∈bounded Y,idealMode ht hn hr k J)-
      (if k=0 then (idealDensity r s*Y:ℝ) else 0 : ℂ)‖≤
      17*Real.sqrt Y*(1+2*Real.pi*|(k:ℝ)|) := by
  let S := (bounded Y).attach
  let a (J : {J // J∈bounded Y}) :=
    rawAngle r s (canonicalGenerator ht hn hr J.1 ((mem_bounded (zero_le_one.trans hY)).mp J.2).1)
  have ha (J : {J // J∈bounded Y}) : a J∈Ico 0 1 :=
    (canonical_spec ht hn hr J.1 ((mem_bounded (zero_le_one.trans hY)).mp J.2).1).2.2
  have he (t : ℝ) : prefixCount S a t=((sectorIdeals r s Y t).card:ℝ) := by
    unfold prefixCount
    congr 1
    apply Finset.card_nbij (fun J : {J // J∈bounded Y}=>J.1)
    · intro J hJ
      exact (mem_sector_canonical ht hn hr (zero_le_one.trans hY) J.2).mpr
        (Finset.mem_filter.mp hJ).2
    · intro x _ y _ he; exact Subtype.ext he
    · intro J hJ
      have hB := (Finset.mem_filter.mp hJ).1
      let j : {J // J∈bounded Y} := ⟨J,hB⟩
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,?_⟩,rfl⟩
      exact (mem_sector_canonical ht hn hr (zero_le_one.trans hY) hB).mp hJ
  have hf : Continuous (phase k) := continuous_iff_continuousAt.mpr
    fun t=>(phase_deriv k t).continuousAt
  have hcomp := compare_sum S a (idealDensity r s*Y) (17*Real.sqrt Y)
    (2*Real.pi*|(k:ℝ)|) (fun J _=>ha J) (fun t ht'=>by
      rw [he]; exact sector_prefix_count ht hn hr hY ht'.1 ht'.2)
    (phase k) (fun t=>frequency k*phase k t) (phase_deriv k)
    (continuous_const.mul hf) (by rw [phase_norm])
    (fun t _=>by rw [norm_mul,phase_norm,mul_one,frequency_norm])
  have hsum : (∑ J∈S,phase k (a J))=(∑ J∈bounded Y,idealMode ht hn hr k J) := by
    have h : ∀ J : {J // J∈bounded Y}, phase k (a J)=idealMode ht hn hr k J.1 := by
      intro J; simp [a,idealMode,((mem_bounded (zero_le_one.trans hY)).mp J.2).1]
    simp only [h,S,Finset.sum_attach]
  rw [hsum,integral_phase] at hcomp
  by_cases hk : k=0 <;> simpa [hk] using hcomp

end GoldbachDot.HinzMitsuiWeightedIdeals

end

section
namespace GoldbachDot.HinzMitsuiAngularContinuation
open HinzMitsuiNormGrouping HinzMitsuiWeightedIdeals HinzMitsuiUnweightedSector HinzAbelContinuation
open HinzVaughan HinzMitsuiModes HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators

noncomputable def growthConstant (r s : ℝ) (k : ℤ) : ℝ :=
    17*(1+2*Real.pi*|(k:ℝ)|)+|modeDensity r s k|

theorem centered_sqrt_bound {r s X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (k : ℤ) :
    ‖summatory (centeredCoeff ht hn hr k) X‖≤growthConstant r s k*Real.sqrt X := by
  rw [centered_summatory ht hn hr (zero_le_one.trans hX)]
  let ρ := modeDensity r s k
  let S := ∑ J∈bounded X,idealMode ht hn hr k J
  change ‖S-(⌊X⌋₊:ℂ)*(ρ:ℂ)‖≤_
  have hS : ‖S-(ρ*X:ℝ)‖≤17*Real.sqrt X*(1+2*Real.pi*|(k:ℝ)|) := by
    by_cases hk : k=0 <;> simpa [hk,S,ρ,modeDensity] using
      all_ideal_angle_estimate ht hn hr hX k
  have hfloor : |X-(⌊X⌋₊:ℝ)|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hX)))]
    linarith [Nat.lt_floor_add_one X]
  have hE : ‖(((X-(⌊X⌋₊:ℝ))*ρ:ℝ):ℂ)‖≤|ρ| * Real.sqrt X := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right hfloor (abs_nonneg ρ)).trans
      (by simpa [mul_comm] using (mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hX) (abs_nonneg ρ)))
  rw [show S-(⌊X⌋₊:ℂ)*(ρ:ℂ) =
    (S-(ρ*X:ℝ))+(((X-(⌊X⌋₊:ℝ))*ρ:ℝ):ℂ) by push_cast; ring]
  have hh := add_le_add hS hE
  apply (norm_add_le _ _).trans
  unfold growthConstant
  change _≤(17*(1+2*Real.pi*|(k:ℝ)|)+|ρ|)*Real.sqrt X
  nlinarith only [hh]

theorem centered_O {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ) :
    (fun n : ℕ => ∑ j∈Finset.Icc 1 n, centeredCoeff ht hn hr k j)
      =O[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/2)) := by
  refine IsBigO.of_bound (growthConstant r s k) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have h := centered_sqrt_bound ht hn hr (X:=(n:ℝ)) (by exact_mod_cast hN) k
  simpa [summatory,Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using h

 

theorem angular_centered_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ) :
    DifferentiableOn ℂ (continued (centeredCoeff ht hn hr k)) {z : ℂ | (1:ℝ)/2 < z.re} :=
  continued_differentiable _ (by norm_num) (centered_O ht hn hr k)

theorem angular_centered_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ)
    {z : ℂ} (hz : (1:ℝ)/2<z.re) :
    ‖continued (centeredCoeff ht hn hr k) z‖ ≤ ‖z‖*(growthConstant r s k/(z.re-1/2)) := by
  apply continued_bound _ hz
  intro x hx
  rw [←Real.sqrt_eq_rpow]
  exact centered_sqrt_bound ht hn hr hx.le k

end GoldbachDot.HinzMitsuiAngularContinuation

end

section
namespace GoldbachDot.HinzMitsuiAngularSeries
open HinzMitsuiNormGrouping HinzMitsuiAngularContinuation HinzMitsuiUnweightedSector
open HinzAbelContinuation HinzVaughan HinzMitsuiModes HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators

theorem centered_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ)
    {z : ℂ} (hz : 1<z.re) : LSeriesSummable (centeredCoeff ht hn hr k) z := by
  apply LSeriesSummable_of_sum_norm_bigO (r:=1) _ zero_le_one hz
  refine IsBigO.of_bound (17+|idealDensity r s|+|modeDensity r s k|) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hN0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have hc : ((bounded n).card:ℝ)≤(17+|idealDensity r s|)*n := by
    have hh:=sector_prefix_count ht hn hr hN' zero_le_one le_rfl
    rw [sector_one ht hn hr hN0,mul_one,abs_le] at hh
    have hsq : Real.sqrt (n:ℝ)≤n := (Real.sqrt_le_iff).mpr ⟨hN0,by nlinarith⟩
    have hx := mul_le_mul_of_nonneg_right (le_abs_self (idealDensity r s)) hN0
    nlinarith
  have hrow (m : ℕ) : ‖centeredCoeff ht hn hr k m‖≤(normFiber m).card+|modeDensity r s k| := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine add_le_add ?_ le_rfl
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _J∈normFiber m,(1:ℝ) := by
        exact Finset.sum_le_sum fun J hJ => (idealMode_norm ht hn hr k J (mem_normFiber.mp hJ).1).le
      _ = _ := by simp
  have hsum : (∑ m∈Finset.Icc 1 n,((normFiber m).card:ℝ))=((bounded n).card:ℝ) := by
    have hh := group_by_norm hN0 (fun _=>(1:ℂ))
    simp only [Nat.floor_natCast,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  have hh := Finset.sum_le_sum (s:=Finset.Icc 1 n) (fun m _=>hrow m)
  rw [Finset.sum_add_distrib,hsum,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at hh
  have hf := hh.trans (add_le_add hc le_rfl)
  rw [Real.rpow_one,Real.norm_of_nonneg hN0,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _))]
  nlinarith only [hf]

 

theorem centered_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ)
    {z : ℂ} (hz : 1<z.re) :
    continued (centeredCoeff ht hn hr k) z=LSeries (centeredCoeff ht hn hr k) z :=
  continued_agrees _ (by norm_num) (by linarith)
    (centered_summable ht hn hr k hz) (centered_O ht hn hr k)

theorem nonzero_mode_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ)
    (hk : k≠0) {z : ℂ} (hz : 1<z.re) :
    continued (centeredCoeff ht hn hr k) z = LSeries (angularCoeff ht hn hr k) z := by
  rw [centered_agrees ht hn hr k hz]
  apply LSeries_congr _ _
  intro n _
  simp [centeredCoeff,modeDensity,hk]

end GoldbachDot.HinzMitsuiAngularSeries

end

section
namespace GoldbachDot.HinzEulerPositivity
open Complex

theorem re_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

noncomputable def factorL {ι : Type*} (u : ι → ℂ) : ℂ :=
  Complex.exp (∑' p, -Complex.log (1 - u p))

 

theorem norm_three_four_one {ι : Type*} (A : ι → ℝ) (Z : ι → ℂ)
    (hA : Summable A) (hAm : ∀ j, 0 ≤ A j ∧ A j < 1) (hZ : ∀ j, ‖Z j‖ = 1) :
    1 ≤ ‖factorL (fun j => (A j : ℂ)) ^ 3 *
      factorL (fun j => (A j : ℂ) * Z j) ^ 4 *
      factorL (fun j => (A j : ℂ) * Z j ^ 2)‖ := by
  have h₀ : Summable (fun j => ‖(A j : ℂ)‖) := by
    simpa only [Complex.norm_of_nonneg (hAm _).1] using hA
  have h₁ : Summable (fun j => ‖(A j : ℂ) * Z j‖) := by simpa [norm_mul,hZ] using h₀
  have h₂ : Summable (fun j => ‖(A j : ℂ) * Z j^2‖) := by simpa [norm_mul,norm_pow,hZ] using h₀
  have H₀ := h₀.of_norm.clog_one_sub.neg
  have H₁ := h₁.of_norm.clog_one_sub.neg
  have H₂ := h₂.of_norm.clog_one_sub.neg
  have H₀' := (hasSum_re H₀.hasSum).summable.mul_left 3
  have H₁' := (hasSum_re H₁.hasSum).summable.mul_left 4
  have H₂' := (hasSum_re H₂.hasSum).summable
  simp only [factorL, ← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum H₀,re_tsum H₁,re_tsum H₂, ← tsum_mul_left, ← tsum_mul_left,
      ← H₀'.tsum_add H₁', ← (H₀'.add H₁').tsum_add H₂']
  exact tsum_nonneg fun j => re_log_comb_nonneg (hAm j).1 (hAm j).2 (hZ j)


theorem factorL_eq_of_hasProd {ι : Type*} (u : ι → ℂ) (hu : Summable u)
    (hsmall : ∀ j, ‖u j‖ < 1) {L : ℂ}
    (hL : HasProd (fun j => (1-u j)⁻¹) L) : factorL u = L := by
  have hprod := hu.clog_one_sub.neg.hasSum.cexp
  have hn (j : ι) : 1-u j ≠ 0 := by
    intro h
    have huj : u j = 1 := (sub_eq_zero.mp h).symm
    simpa [huj] using hsmall j
  have h' : HasProd (fun j => (1-u j)⁻¹) (factorL u) := by
    apply hprod.congr_fun
    intro j
    simp only [Function.comp_apply,exp_neg,exp_log (hn j)]
  exact h'.unique hL

end GoldbachDot.HinzEulerPositivity

end

section
section

namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

structure RayClassCharacter (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) where
  toFun : Ideal (𝓞 F) → ℂ
  map_mul' : ∀ I J, toFun (I * J) = toFun I * toFun J
  map_top' : toFun ⊤ = 1
  eq_zero_iff' : ∀ I, toFun I = 0 ↔ (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤)
  map_span' : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔪 → (∀ φ : F →+* ℝ, 0 < φ (α : F)) →
    toFun (Ideal.span {α}) = 1

instance (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) :
    CoeFun (RayClassCharacter F 𝔪) (fun _ => Ideal (𝓞 F) → ℂ) :=
  ⟨RayClassCharacter.toFun⟩

def RayClassCharacter.IsPrimitive {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ 𝔣 : Ideal (𝓞 F), 𝔪 < 𝔣 → ∃ α : 𝓞 F, α ≠ 0 ∧ α - 1 ∈ 𝔣 ∧ (∀ φ : F →+* ℝ, 0 < φ (α : F)) ∧
    Ideal.span {α} ⊔ 𝔪 = ⊤ ∧ η (Ideal.span {α}) ≠ 1

def RayClassCharacter.IsPrincipal {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ 𝔪 = ⊤ → η I = 1

structure QuadraticHeckeFamily (F : Type) [Field F] [NumberField F] (𝔠 : Ideal (𝓞 F)) where
  cond : Ideal (𝓞 F) → Ideal (𝓞 F)
  χ : (𝔞 : Ideal (𝓞 F)) → RayClassCharacter F (cond 𝔞)
  primitive : ∀ 𝔞, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → cond 𝔞 ≠ ⊥ ∧ (χ 𝔞).IsPrimitive
  quadratic : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → (χ 𝔞) 𝔟 ^ 3 = (χ 𝔞) 𝔟
  G : Type
  instGroup : Group G
  instFinite : Finite G
  cls : Ideal (𝓞 F) → G
  cls_top : cls ⊤ = 1
  cls_mul : ∀ 𝔞 𝔟, 𝔞 ⊔ 𝔠 = ⊤ → 𝔟 ⊔ 𝔠 = ⊤ → cls (𝔞 * 𝔟) = cls 𝔞 * cls 𝔟
  C : G → G → ℂ
  C_sq : ∀ g h, C g h ^ 2 = 1
  reciprocity : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ → 𝔞 ⊔ 𝔟 = ⊤ →
    (χ 𝔞) 𝔟 = (χ 𝔟) 𝔞 * C (cls 𝔞) (cls 𝔟)
  product_primitive : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ →
    𝔞 ⊔ 𝔟 = ⊤ → cls 𝔞 = cls 𝔟 →
    ∃ ψ : RayClassCharacter F (𝔞 * 𝔟), ψ.IsPrimitive ∧
      ∀ 𝔫, 𝔫 ⊔ (cond 𝔞 * cond 𝔟) = ⊤ → ψ 𝔫 = (χ 𝔞) 𝔫 * (starRingEnd ℂ) ((χ 𝔟) 𝔫)

end

end DedekindZetaZeroFree

end
