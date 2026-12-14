import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Count
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.BigOperators.Ring.Nat

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part008.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzAbelContinuation
open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology
open Set

noncomputable def summatory (a : ℕ → ℂ) (x : ℝ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem summatory_locallyIntegrable (a : ℕ → ℂ) :
    LocallyIntegrableOn (summatory a) (Ioi (0:ℝ)) := by
  classical
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro K _ hK
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖a n‖
  have hmeas : Measurable (summatory a) := by
    unfold summatory
    exact (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, a n)).comp Nat.measurable_floor
  refine (integrableOn_const hK.measure_lt_top.ne (C:=M)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hh : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono (hB hx)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  have h := Finset.mem_Icc.mp hn
  exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans hh⟩

noncomputable def continued (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (summatory a) (-s)


theorem continued_differentiable (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n => (n : ℝ)^r) :
    DifferentiableOn ℂ (continued a) {s | r < s.re} := by
  intro s hs
  change r < s.re at hs
  have htop : summatory a =O[atTop] (· ^ (-(-r))) := by
    simp only [neg_neg]
    exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)
  have hb : summatory a =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
    have hz : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    simp [summatory,hz]
  have hbot : summatory a =O[𝓝[>] (0:ℝ)] (· ^ (-((-s).re-1))) :=
    (isBigO_zero _ _).congr' hb.symm (EventuallyEq.rfl)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (summatory_locallyIntegrable a) htop
    (by simpa using neg_lt_neg hs) hbot (by linarith : (-s).re-1 < (-s).re)
  exact (differentiableAt_id.mul (hdiff.comp s differentiableAt_id.neg)).differentiableWithinAt

theorem continued_as_integral (a : ℕ → ℂ) (s : ℂ) :
    continued a s = s * ∫ t in Ioi (1:ℝ), summatory a t * (t:ℂ)^(-(s+1)) := by
  rw [continued,mellin]
  congr 1
  have hsubset : Ici (1:ℝ) ⊆ Ioi 0 := fun _ hx => mem_Ioi.mpr ((show (0:ℝ)<1 by norm_num).trans_le (mem_Ici.mp hx))
  calc
    _ = ∫ t in Ici (1:ℝ), (t:ℂ)^(-s-1) • summatory a t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset
      intro t ht
      have hlt : t < 1 := lt_of_not_ge ht.2
      have hz : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      simp [summatory,hz]
    _ = _ := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change (t:ℂ)^(-s-1) • summatory a t = summatory a t * (t:ℂ)^(-(s+1))
      rw [smul_eq_mul, mul_comm, show -s-1 = -(s+1) by ring]

theorem continued_agrees (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hS : LSeriesSummable a s)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n => (n : ℝ)^r) :
    continued a s = LSeries a s := by
  rw [LSeries_eq_mul_integral a hr hs hS hO,continued_as_integral]
  rfl

theorem continued_bound (a : ℕ → ℂ) {r C : ℝ} {s : ℂ} (hs : r < s.re)
    (hA : ∀ x : ℝ, 1 < x → ‖summatory a x‖ ≤ C * x^r) :
    ‖continued a s‖ ≤ ‖s‖ * (C/(s.re-r)) := by
  rw [continued_as_integral,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let f (x : ℝ) := summatory a x * (x:ℂ)^(-(s+1))
  let g (x : ℝ) := C * x^(r - s.re - 1)
  have hg : IntegrableOn g (Ioi (1:ℝ)) := by
    dsimp [g]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : r-s.re-1 < -1) zero_lt_one).const_mul C
  have hf (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : ‖f x‖ ≤ g x := by
    have hx' : 0 < x := zero_lt_one.trans hx
    dsimp [f,g]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx']
    calc
      _ ≤ (C*x^r) * x^(-(s+1)).re := mul_le_mul_of_nonneg_right (hA x hx) (by positivity)
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add hx']
        congr 1
        simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
        ring
  have hgi : (∫ x in Ioi (1:ℝ), g x) = C/(s.re-r) := by
    dsimp [g]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : r-s.re-1 < -1) zero_lt_one,
        Real.one_rpow]
    rw [show r-s.re-1+1 = -(s.re-r) by ring]
    simp [div_eq_mul_inv]
    rw [show r-s.re = -(s.re-r) by ring, inv_neg, mul_neg, neg_neg]
  rw [← hgi]
  exact norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hf)

end Zsqrt3Chen.HinzAbelContinuation

end

namespace Zsqrt3Chen.HinzMitsuiModes
open HinzVaughan
open scoped Classical
noncomputable def principalWeight (J : Ideal GI) : ℂ := if J = ⊥ then 0 else 1
theorem principalWeight_norm (J : Ideal GI) (hJ : J≠⊥) : ‖principalWeight J‖=1 := by
  simp [principalWeight,hJ]

theorem principalWeight_mul (J K : Ideal GI) :
    principalWeight (J*K)=principalWeight J*principalWeight K := by
  by_cases hJ : J=⊥
  · subst J; simp [principalWeight]
  by_cases hK : K=⊥
  · subst K; simp [principalWeight]
  have hJK : J*K ≠ ⊥ := mul_ne_zero hJ hK
  simp [principalWeight,hJK,hJ,hK]

theorem principalWeight_one : principalWeight ⊤=1 := by simp [principalWeight]
end Zsqrt3Chen.HinzMitsuiModes

section
namespace Zsqrt3Chen.HinzMitsuiNormGrouping
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiUnweightedSector
open HinzAbelContinuation
open scoped Classical BigOperators
open Filter Asymptotics
noncomputable def principalCoeff {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (n : ℕ) : ℂ := ∑ J∈normFiber n,principalWeight J

noncomputable def centeredCoeff {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (n : ℕ) : ℂ := principalCoeff ht hn hr n - (idealDensity r s:ℂ)

theorem centered_summatory {r s X : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hX : 0≤X) :
    summatory (centeredCoeff ht hn hr) X =
    (∑ J∈bounded X,principalWeight J) - (⌊X⌋₊:ℂ)*(idealDensity r s:ℂ) := by
  unfold summatory centeredCoeff
  rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,principalCoeff,group_by_norm hX]

end Zsqrt3Chen.HinzMitsuiNormGrouping
end

section
namespace Zsqrt3Chen.HinzMitsuiAngularContinuation
open HinzMitsuiNormGrouping HinzMitsuiUnweightedSector HinzAbelContinuation
open HinzVaughan HinzMitsuiModes HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators

noncomputable def growthConstant (r s : ℝ) : ℝ :=
    102+|idealDensity r s|

theorem centered_sqrt_bound {r s X : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hX : 1≤X) :
    ‖summatory (centeredCoeff ht hn hr) X‖≤growthConstant r s*Real.sqrt X := by
  rw [centered_summatory ht hn hr (zero_le_one.trans hX)]
  let ρ := idealDensity r s
  let S := ∑ J∈bounded X,principalWeight J
  change ‖S-(⌊X⌋₊:ℂ)*(ρ:ℂ)‖≤_
  have hS : ‖S-(ρ*X:ℝ)‖≤102*Real.sqrt X := by
    have he : S = (((bounded X).card:ℝ):ℂ) := by
      calc
        S = ∑ _J ∈ bounded X, (1:ℂ) := Finset.sum_congr rfl fun J hJ => by
          simp [principalWeight, ((mem_bounded (zero_le_one.trans hX)).mp hJ).1]
        _ = _ := by simp
    rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ideal_count_error ht hn hr hX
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
  change _≤(102+|ρ|)*Real.sqrt X
  nlinarith only [hh]

theorem centered_O {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    (fun n : ℕ => ∑ j∈Finset.Icc 1 n, centeredCoeff ht hn hr j)
      =O[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/2)) := by
  refine IsBigO.of_bound (growthConstant r s) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have h := centered_sqrt_bound ht hn hr (X:=(n:ℝ)) (by exact_mod_cast hN)
  simpa [summatory,Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using h


theorem angular_centered_holomorphic {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    DifferentiableOn ℂ (continued (centeredCoeff ht hn hr)) {z : ℂ | (1:ℝ)/2 < z.re} :=
  continued_differentiable _ (by norm_num) (centered_O ht hn hr)

theorem angular_centered_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {z : ℂ} (hz : (1:ℝ)/2<z.re) :
    ‖continued (centeredCoeff ht hn hr) z‖ ≤ ‖z‖*(growthConstant r s/(z.re-1/2)) := by
  apply continued_bound _ hz
  intro x hx
  rw [←Real.sqrt_eq_rpow]
  exact centered_sqrt_bound ht hn hr hx.le

end Zsqrt3Chen.HinzMitsuiAngularContinuation

end

section
namespace Zsqrt3Chen.HinzMitsuiAngularSeries
open HinzMitsuiNormGrouping HinzMitsuiAngularContinuation HinzMitsuiUnweightedSector
open HinzAbelContinuation HinzVaughan HinzMitsuiModes HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators

theorem centered_summable {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {z : ℂ} (hz : 1<z.re) : LSeriesSummable (centeredCoeff ht hn hr) z := by
  apply LSeriesSummable_of_sum_norm_bigO (r:=1) _ zero_le_one hz
  refine IsBigO.of_bound (102+|idealDensity r s|+|idealDensity r s|) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hN0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have hc : ((bounded n).card:ℝ)≤(102+|idealDensity r s|)*n := by
    have hh:=abs_le.mp (ideal_count_error ht hn hr hN')
    have hsq : Real.sqrt (n:ℝ)≤n := (Real.sqrt_le_iff).mpr ⟨hN0,by nlinarith⟩
    have hx := mul_le_mul_of_nonneg_right (le_abs_self (idealDensity r s)) hN0
    nlinarith
  have hrow (m : ℕ) : ‖centeredCoeff ht hn hr m‖≤(normFiber m).card+|idealDensity r s| := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine add_le_add ?_ le_rfl
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _J∈normFiber m,(1:ℝ) := by
        exact Finset.sum_le_sum fun J hJ => (principalWeight_norm J (mem_normFiber.mp hJ).1).le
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


theorem centered_agrees {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {z : ℂ} (hz : 1<z.re) :
    continued (centeredCoeff ht hn hr) z=LSeries (centeredCoeff ht hn hr) z :=
  continued_agrees _ (by norm_num) (by linarith)
    (centered_summable ht hn hr hz) (centered_O ht hn hr)
end Zsqrt3Chen.HinzMitsuiAngularSeries

end

section
namespace Zsqrt3Chen.HinzEulerPositivity
open Complex

noncomputable def factorL {ι : Type*} (u : ι → ℂ) : ℂ :=
  Complex.exp (∑' p, -Complex.log (1 - u p))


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

end Zsqrt3Chen.HinzEulerPositivity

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

section
section


noncomputable section

open Ideal IsDedekindDomain UniqueFactorizationMonoid

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

abbrev NonzeroIdeal :=
  {I : Ideal (𝓞 K) // I ≠ 0}

noncomputable def idealPrimeFactors (I : NonzeroIdeal K) :
    Multiset (HeightOneSpectrum (𝓞 K)) :=
  Multiset.pmap
    (p := fun P : Ideal (𝓞 K) ↦ Prime P)
    (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
    (normalizedFactors (I : Ideal (𝓞 K)))
    prime_of_normalized_factor

noncomputable def idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) : NonzeroIdeal K :=
  ⟨(m.map HeightOneSpectrum.asIdeal).prod, by
    exact Multiset.prod_ne_zero fun h ↦
      let ⟨P, hP, heq⟩ := Multiset.mem_map.mp h
      P.ne_bot (heq ▸ rfl)⟩

omit [NumberField K] in
@[simp] theorem idealOfPrimeFactors_coe
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      (m.map HeightOneSpectrum.asIdeal).prod :=
  rfl

theorem idealOfPrimeFactors_idealPrimeFactors (I : NonzeroIdeal K) :
    idealOfPrimeFactors K (idealPrimeFactors K I) = I := by
  apply Subtype.ext
  simp only [idealOfPrimeFactors_coe, idealPrimeFactors, Multiset.map_pmap]
  rw [show Multiset.pmap
      (fun _ hP ↦ (HeightOneSpectrum.ofPrime hP).asIdeal)
      (normalizedFactors (I : Ideal (𝓞 K))) prime_of_normalized_factor =
      normalizedFactors (I : Ideal (𝓞 K)) by
        calc
          _ = Multiset.pmap (fun P (_ : Prime P) ↦ P)
              (normalizedFactors (I : Ideal (𝓞 K)))
              prime_of_normalized_factor := by simp
          _ = Multiset.map id (normalizedFactors (I : Ideal (𝓞 K))) :=
                Multiset.pmap_eq_map _ _ _ _
          _ = normalizedFactors (I : Ideal (𝓞 K)) := Multiset.map_id _]
  simpa only [normalize_eq] using prod_normalizedFactors_eq I.2

theorem idealPrimeFactors_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    idealPrimeFactors K (idealOfPrimeFactors K m) = m := by
  rw [idealPrimeFactors]
  have hprime :
      ∀ P ∈ m.map HeightOneSpectrum.asIdeal, Prime P := by
    intro P hP
    obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.mp hP
    exact Q.prime
  have hpmap :
      Multiset.pmap (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
        (m.map HeightOneSpectrum.asIdeal) hprime = m := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih =>
        simp_all
  have hnorm : normalizedFactors
      (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      m.map HeightOneSpectrum.asIdeal := by
    rw [idealOfPrimeFactors_coe]
    exact normalizedFactors_prod_of_prime hprime
  simp_all

noncomputable def nonzeroIdealEquivPrimeFactors :
    NonzeroIdeal K ≃ Multiset (HeightOneSpectrum (𝓞 K)) where
  toFun := idealPrimeFactors K
  invFun := idealOfPrimeFactors K
  left_inv := idealOfPrimeFactors_idealPrimeFactors K
  right_inv := idealPrimeFactors_idealOfPrimeFactors K

end DedekindZetaZeroFree.Odlyzko

end

end

section
section


open NumberField

namespace DedekindZetaZeroFree.Odlyzko

theorem tsum_sigma_of_summable {β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T3Space E]
    {γ : β → Type*} (w : (Σ b, γ b) → E)
    (hfiber : ∀ b, Summable (fun x : γ b ↦ w ⟨b, x⟩))
    (hw : Summable w) :
    (∑' x, w x) = ∑' b, ∑' x, w ⟨b, x⟩ :=
  Summable.tsum_sigma' hfiber hw

theorem hasSum_inversePower_eq_lSeries_fiberCard
    {α : Type*} (ν : α → ℕ) [∀ n, Finite {a : α // ν a = n}]
    (hν : ∀ a, ν a ≠ 0) {s : ℂ}
    (hsum : Summable (fun a ↦ ((ν a : ℂ) ^ (-s)))) :
    HasSum (fun a ↦ ((ν a : ℂ) ^ (-s)))
      (LSeries (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s) := by
  let e := Equiv.sigmaFiberEquiv ν
  apply e.hasSum_iff.mp
  have hsigma :
      Summable (fun x : Σ n, {a : α // ν a = n} ↦
        ((ν x.2.1 : ℂ) ^ (-s))) :=
    hsum.comp_injective e.injective
  have hfiber (n : ℕ) :
      Summable (fun a : {a : α // ν a = n} ↦
        ((ν a.1 : ℂ) ^ (-s))) :=
    Summable.of_finite
  have hfiberSum (n : ℕ) :
      (∑' a : {a : α // ν a = n}, ((ν a.1 : ℂ) ^ (-s))) =
        LSeries.term
          (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n := by
    by_cases hn : n = 0
    · subst n
      have : IsEmpty {a : α // ν a = 0} :=
        ⟨fun a ↦ (hν a.1) a.2⟩
      simp
    · let : Fintype {a : α // ν a = n} := Fintype.ofFinite _
      rw [tsum_fintype, LSeries.term_of_ne_zero hn]
      simp_rw [show ∀ a : {a : α // ν a = n}, ν a.1 = n from fun a ↦ a.2]
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Finset.card_univ, Complex.cpow_neg, div_eq_mul_inv]
  have heq :
      (∑' x : Σ n, {a : α // ν a = n},
        ((ν x.2.1 : ℂ) ^ (-s))) =
        LSeries (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s := by
    calc
      _ = ∑' n, ∑' a : {a : α // ν a = n},
          ((ν a.1 : ℂ) ^ (-s)) :=
        tsum_sigma_of_summable
          (fun x : Σ n, {a : α // ν a = n} ↦
            ((ν x.2.1 : ℂ) ^ (-s))) hfiber hsigma
      _ = ∑' n, LSeries.term
          (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n := by simp_all
      _ = LSeries (fun n ↦
          (Nat.card {a : α // ν a = n} : ℂ)) s := rfl
  exact heq ▸ hsigma.hasSum

theorem summable_inversePower_of_lSeriesSummable_fiberCard
    {α : Type*} (ν : α → ℕ) [∀ n, Finite {a : α // ν a = n}]
    (hν : ∀ a, ν a ≠ 0) {s : ℂ}
    (hsum :
      LSeriesSummable
        (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s) :
    Summable (fun a ↦ ((ν a : ℂ) ^ (-s))) := by
  rw [← summable_norm_iff]
  let e := Equiv.sigmaFiberEquiv ν
  apply e.summable_iff.mp
  change Summable (fun x : Σ n, {a : α // ν a = n} ↦
    ‖((ν x.2.1 : ℂ) ^ (-s))‖)
  apply (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
  constructor
  · intro n
    exact Summable.of_finite
  · have houter :
        (fun n ↦
          ∑' a : {a : α // ν a = n},
            ‖((ν a.1 : ℂ) ^ (-s))‖) =
        (fun n ↦
          ‖LSeries.term
            (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n‖) := by
      funext n
      by_cases hn : n = 0
      · subst n
        have : IsEmpty {a : α // ν a = 0} :=
          ⟨fun a ↦ (hν a.1) a.2⟩
        simp
      · let : Fintype {a : α // ν a = n} := Fintype.ofFinite _
        rw [tsum_fintype, LSeries.term_of_ne_zero hn]
        simp_rw [show ∀ a : {a : α // ν a = n}, ν a.1 = n from
          fun a ↦ a.2]
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Finset.card_univ, norm_div, Complex.norm_natCast,
          Complex.cpow_neg, norm_inv, div_eq_mul_inv]
    rw [houter]
    exact hsum.norm

end DedekindZetaZeroFree.Odlyzko

end

section
section


open NumberField

namespace DedekindZetaZeroFree.Odlyzko

noncomputable def inverseNormPower (q : ℕ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-s)

noncomputable def localFactor (q : ℕ) (s : ℂ) : ℂ :=
  (1 - inverseNormPower q s)⁻¹

lemma norm_inverseNormPower (q : ℕ) (hq : 0 < q) (s : ℂ) :
    ‖inverseNormPower q s‖ = (q : ℝ) ^ (-s.re) := by
  simp [inverseNormPower, Complex.norm_natCast_cpow_of_pos hq]

end DedekindZetaZeroFree.Odlyzko

end

section
section


open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  absNorm P.asIdeal

lemma one_lt_primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) :
    1 < primeIdealNorm K P := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · simpa [primeIdealNorm, Ideal.absNorm_eq_zero_iff] using P.ne_bot
  · simpa [primeIdealNorm, Ideal.absNorm_eq_one_iff] using P.isPrime.ne_top

noncomputable def primeIdealFactor (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  localFactor (primeIdealNorm K P) s

end DedekindZetaZeroFree.Odlyzko

end

section
section


open Ideal

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealNormCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

lemma dedekindZeta_eq_LSeries_idealNormCount (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (fun n ↦ (idealNormCount K n : ℂ)) s :=
  rfl

end DedekindZetaZeroFree.Odlyzko

end

section
section


noncomputable section

open Filter Ideal Set Topology

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem tendsto_sum_idealNormCount_div :
    Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  norm_cast
  simp only [idealNormCount]
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem lSeriesSummable_idealNormCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealNormCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun n ↦ by positivity) zero_le_one hs
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa using tendsto_sum_idealNormCount_div K)

theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (idealNormCount K n : ℂ)) s)
      (NumberField.dedekindZeta K s) := by
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  exact (lSeriesSummable_idealNormCount K hs).LSeriesHasSum

end DedekindZetaZeroFree.Odlyzko

end

end

section
section


noncomputable section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_ideal_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  apply (summable_sigma_of_nonneg (fun x ↦
    Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
  constructor
  · intro n
    let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).fintype
    exact Summable.of_finite
  · have hseries :=
      (lSeriesSummable_idealNormCount K (s := (σ : ℂ)) (by simpa using hσ)).norm
    convert hseries using 1
    ext n
    simp only [e, Equiv.sigmaFiberEquiv_apply, LSeries.norm_term_eq]
    split_ifs with hn
    · subst n
      have hzero :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = 0} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) = 0 := by
        funext y
        rw [y.2]
        simp [ne_of_gt (zero_lt_one.trans hσ)]
      rw [hzero]
      change (∑' _ : {I : Ideal (𝓞 K) // absNorm I = 0}, (0 : ℝ)) = 0
      simp
    · have hconst :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = n} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) =
            fun _ ↦ (n : ℝ) ^ (-σ) := by grind
      rw [hconst, tsum_const]
      simp only [idealNormCount, nsmul_eq_mul, norm_natCast]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      simp [div_eq_mul_inv]

end DedekindZetaZeroFree.Odlyzko

end

end

section
section


noncomputable section

section

open Complex Nat

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def dedekindZetaSummand (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun m ↦ (idealNormCount K m : ℂ)) s n

@[simp] lemma dedekindZetaSummand_zero (s : ℂ) :
    dedekindZetaSummand K s 0 = 0 := by
  simp [dedekindZetaSummand]

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealInverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if I = 0 then 0 else ((absNorm I : ℂ) ^ (-s))

lemma idealInverseNormPower_zero (s : ℂ) :
    idealInverseNormPower K s 0 = 0 := by
  simp [idealInverseNormPower]

lemma idealInverseNormPower_of_ne_zero (s : ℂ) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) :
    idealInverseNormPower K s I = ((absNorm I : ℂ) ^ (-s)) := by
  unfold idealInverseNormPower
  simp_all

theorem summable_norm_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖idealInverseNormPower K s I‖) := by
  apply (summable_ideal_absNorm_rpow K hs).congr
  intro I
  by_cases hI : I = 0
  · subst I
    simp [idealInverseNormPower, ne_of_gt (zero_lt_one.trans hs)]
  · rw [idealInverseNormPower_of_ne_zero K s hI,
      show ((absNorm I : ℂ) ^ (-s)) =
        inverseNormPower (absNorm I) s by rfl,
      norm_inverseNormPower]
    exact Nat.pos_of_ne_zero (by
      simpa [Ideal.absNorm_eq_zero_iff] using hI)

theorem summable_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (idealInverseNormPower K s) :=
  (summable_norm_idealInverseNormPower K hs).of_norm

lemma hasSum_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I)
      (dedekindZetaSummand K s n) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have hf := hasSum_fintype
    (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
      idealInverseNormPower K s I)
  convert hf using 1
  by_cases hn : n = 0
  · subst n
    rw [dedekindZetaSummand_zero]
    symm
    apply Finset.sum_eq_zero
    intro I _
    rw [show (I : Ideal (𝓞 K)) = 0 from
      Ideal.absNorm_eq_zero_iff.mp I.2,
      idealInverseNormPower_zero]
  · simp only [dedekindZetaSummand, LSeries.term_of_ne_zero hn,
      idealNormCount]
    have hconst :
        (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
          idealInverseNormPower K s I) =
        fun _ ↦ inverseNormPower n s := by
      funext I
      rw [idealInverseNormPower_of_ne_zero K s]
      · rw [I.2]
        rfl
      · grind
    rw [hconst, Finset.sum_const, nsmul_eq_mul, inverseNormPower,
      Complex.cpow_neg, div_eq_mul_inv]
    simp

private lemma summable_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    Summable
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Summable.of_finite

theorem hasSum_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealInverseNormPower K s) (NumberField.dedekindZeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.hasSum_iff.mp
  have hsum :
      Summable (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s x.2) :=
    (summable_idealInverseNormPower K hs).comp_injective e.injective
  have heq :
      (∑' x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n},
        idealInverseNormPower K s x.2) =
        NumberField.dedekindZeta K s := by
    calc
      _ = ∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
          idealInverseNormPower K s I :=
        tsum_sigma_of_summable
          (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
            idealInverseNormPower K s x.2)
          (summable_idealInverseNormPower_fiber K s)
          hsum
      _ = ∑' n, dedekindZetaSummand K s n := by
        apply tsum_congr
        intro n
        exact (hasSum_idealInverseNormPower_fiber K s n).tsum_eq
      _ = NumberField.dedekindZeta K s :=
        (hasSum_dedekindZeta K hs).tsum_eq
  exact heq ▸ hsum.hasSum

theorem hasSum_nonzeroIdeal_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : NonzeroIdeal K ↦
        ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (NumberField.dedekindZeta K s) := by
  have h := hasSum_idealInverseNormPower K hs
  let f := fun I : NonzeroIdeal K ↦
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hext :
      idealInverseNormPower K s =
        Function.extend (Subtype.val : NonzeroIdeal K → Ideal (𝓞 K)) f 0 := by
    funext I
    by_cases hI : I = 0
    · subst I
      rw [idealInverseNormPower_zero]
      simp
    · rw [idealInverseNormPower_of_ne_zero K s hI]
      let J : NonzeroIdeal K := ⟨I, hI⟩
      simpa [f, J] using
        (Subtype.val_injective.extend_apply f 0 J).symm
  rw [hext] at h
  exact (hasSum_extend_zero Subtype.val_injective).1 h

end DedekindZetaZeroFree.Odlyzko

end

end

end

section
section

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField

theorem weightedIdealSummability
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hmul : ∀ I J, w (I * J) = w I * w J)
    (htop : w ⊤ = 1) (hbot : w ⊥ = 0)
    (hnorm : ∀ I, ‖w I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) =>
      ‖w I * (Ideal.absNorm I : ℂ) ^ (-s)‖) := by

  have hle : ∀ I : Ideal (𝓞 K),
      ‖w I * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤
        ‖DedekindZetaZeroFree.Odlyzko.idealInverseNormPower K s I‖ := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      simp [hbot, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
    · have hI0 : I ≠ 0 := hI
      rw [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower_of_ne_zero K s hI0, norm_mul]
      calc ‖w I‖ * ‖(Ideal.absNorm I : ℂ) ^ (-s)‖
          ≤ 1 * ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (hnorm I) (norm_nonneg _)
        _ = ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ := one_mul _
  exact Summable.of_nonneg_of_le (fun I => norm_nonneg _) hle
    (DedekindZetaZeroFree.Odlyzko.summable_norm_idealInverseNormPower K hs)

theorem weightedIdealSummandHom_exists
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hmul : ∀ I J, w (I * J) = w I * w J)
    (htop : w ⊤ = 1) (hbot : w ⊥ = 0)
    (hnorm : ∀ I, ‖w I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    ∃ g : Ideal (𝓞 K) →*₀ ℂ,
      ∀ I, g I = w I * (Ideal.absNorm I : ℂ) ^ (-s) := by

  let g : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I => w I * (Ideal.absNorm I : ℂ) ^ (-s)
      map_zero' := by simp [hbot]
      map_one' := by simp [htop]
      map_mul' := by
        intro I J
        rw [hmul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring }
  exact ⟨g, fun I => rfl⟩

end DedekindZetaZeroFree.AbelianQuotient

end

section
section


noncomputable section

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable {α β E : Type*}

noncomputable def extendByZero [AddCommMonoid E] (e : α → β) (f : α → E) (b : β) : E :=
  Function.extend e f 0 b

lemma extendByZero_apply [AddCommMonoid E] (e : α → β) (he : Function.Injective e)
    (f : α → E) (a : α) :
    extendByZero e f (e a) = f a := by
  exact he.extend_apply f 0 a

lemma extendByZero_eq_zero_of_not_mem_range [AddCommMonoid E] (e : α → β) (f : α → E)
    {b : β} (hb : b ∉ Set.range e) :
    extendByZero e f b = 0 := by
  exact Function.extend_apply' (f := e) f 0 b hb

theorem hasSum_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} {a : E} (hf : HasSum f a) :
    HasSum (extendByZero e f) a := by
  unfold extendByZero
  simp_all

theorem summable_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} (hf : Summable f) :
    Summable (extendByZero e f) := by
  unfold extendByZero
  simp_all

end DedekindZetaZeroFree.Odlyzko

section

open Complex Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem absNorm_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      (m.map (primeIdealNorm K)).prod := by
  rw [idealOfPrimeFactors_coe, map_multiset_prod]
  rw [Multiset.map_map]
  rfl

theorem inverseNormPower_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    ((absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      (m.map (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [absNorm_idealOfPrimeFactors]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons P m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [Nat.cast_mul]
      rw [show
        ((primeIdealNorm K P : ℂ) *
            ((m.map (primeIdealNorm K)).prod : ℂ)) ^ (-s) =
          (primeIdealNorm K P : ℂ) ^ (-s) *
            ((m.map (primeIdealNorm K)).prod : ℂ) ^ (-s) by
        simpa only [ofReal_natCast] using mul_cpow_ofReal_nonneg
          (Nat.cast_nonneg (primeIdealNorm K P))
          (Nat.cast_nonneg (m.map (primeIdealNorm K)).prod) (-s)]
      rw [ih]
      rfl

theorem inverseNormPower_nonzeroIdealEquivPrimeFactors
    (I : NonzeroIdeal K) (s : ℂ) :
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ((nonzeroIdealEquivPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [← inverseNormPower_idealOfPrimeFactors]
  congr 2
  exact congr_arg absNorm
    (congr_arg Subtype.val
      ((nonzeroIdealEquivPrimeFactors K).left_inv I).symm)

end DedekindZetaZeroFree.Odlyzko

end

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable {M : Type*} [CommMonoidWithZero M]

noncomputable def primeValueHom (a : ℕ → M) : ℕ →*₀ M where
  toFun n :=
    if n = 0 then 0 else
      n.factorization.prod fun p e ↦ a p ^ e
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hm, hn, mul_ne_zero hm hn, ↓reduceIte]
    rw [Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index'
      (f := m.factorization) (g := n.factorization)
      (h := fun p e ↦ a p ^ e)
      (fun p ↦ pow_zero (a p))
      (fun p e₁ e₂ ↦ pow_add (a p) e₁ e₂)

@[simp] theorem primeValueHom_one (a : ℕ → M) :
    primeValueHom a 1 = 1 :=
  map_one _

@[simp] theorem primeValueHom_apply_of_prime (a : ℕ → M) {p : ℕ}
    (hp : p.Prime) :
    primeValueHom a p = a p := by
  rw [primeValueHom]
  simp [hp.ne_zero, hp.factorization]

@[simp] theorem primeValueHom_apply_prime_subtype (a : ℕ → M)
    (p : Nat.Primes) :
    primeValueHom a p = a p :=
  primeValueHom_apply_of_prime a p.prop

theorem primeValueHom_multiset_prod_of_prime (a : ℕ → M)
    {m : Multiset ℕ} (hm : ∀ p ∈ m, p.Prime) :
    primeValueHom a m.prod = (m.map a).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      simp_all

end DedekindZetaZeroFree.Odlyzko

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable instance countableIdealRingOfIntegers :
    Countable (Ideal (𝓞 K)) := by
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Countable.of_equiv
    ((n : ℕ) × {I : Ideal (𝓞 K) // absNorm I = n})
    (Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ))

noncomputable instance countableHeightOneSpectrum :
    Countable (HeightOneSpectrum (𝓞 K)) :=
  HeightOneSpectrum.asIdeal_injective.countable

noncomputable instance encodableHeightOneSpectrum :
    Encodable (HeightOneSpectrum (𝓞 K)) :=
  Encodable.ofCountable _

noncomputable def primeIdealCode (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (Encodable.encode P)

lemma prime_primeIdealCode (P : HeightOneSpectrum (𝓞 K)) :
    Nat.Prime (primeIdealCode K P) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma primeIdealCode_injective :
    Function.Injective (primeIdealCode K) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
    Encodable.encode_injective

noncomputable def primeIdealCodeEmbedding :
    HeightOneSpectrum (𝓞 K) ↪ Nat.Primes where
  toFun P := ⟨primeIdealCode K P, prime_primeIdealCode K P⟩
  inj' := fun _ _ h ↦ primeIdealCode_injective K (Subtype.ext_iff.mp h)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain UniqueFactorizationMonoid

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealPrimeCode (I : NonzeroIdeal K) : ℕ :=
  ((idealPrimeFactors K I).map (primeIdealCode K)).prod

lemma prime_mem_idealPrimeCode_factors (I : NonzeroIdeal K) :
    ∀ p ∈ (idealPrimeFactors K I).map (primeIdealCode K), p.Prime := by
  intro p hp
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hp
  exact prime_primeIdealCode K P

lemma normalizedFactors_idealPrimeCode (I : NonzeroIdeal K) :
    normalizedFactors (idealPrimeCode K I) =
      (idealPrimeFactors K I).map (primeIdealCode K) := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  exact Nat.prime_iff.mp (prime_mem_idealPrimeCode_factors K I p hp)

lemma idealPrimeCode_injective :
    Function.Injective (idealPrimeCode K) := by
  intro I J h
  apply (nonzeroIdealEquivPrimeFactors K).injective
  change idealPrimeFactors K I = idealPrimeFactors K J
  apply Multiset.map_injective (primeIdealCode_injective K)
  rw [← normalizedFactors_idealPrimeCode K I,
    ← normalizedFactors_idealPrimeCode K J, h]

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealAtCode (p : ℕ) :
    Option (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact if h : ∃ P, primeIdealCode K P = p then some (Classical.choose h) else none

lemma primeIdealAtCode_eq_some_iff {p : ℕ} {P : HeightOneSpectrum (𝓞 K)} :
    primeIdealAtCode K p = some P ↔ primeIdealCode K P = p := by
  classical
  constructor
  · intro h
    unfold primeIdealAtCode at h
    split at h
    · grind
    · simp at h
  · intro h
    unfold primeIdealAtCode
    rw [dite_eq_left ⟨P, h⟩]
    congr
    exact primeIdealCode_injective K
      ((Classical.choose_spec (show ∃ Q, primeIdealCode K Q = p from ⟨P, h⟩)).trans h.symm)

@[simp] lemma primeIdealAtCode_primeIdealCode
    (P : HeightOneSpectrum (𝓞 K)) :
    primeIdealAtCode K (primeIdealCode K P) = some P :=
  primeIdealAtCode_eq_some_iff K |>.2 rfl

noncomputable def encodedPrimeIdealWeight (s : ℂ) (p : ℕ) : ℂ :=
  (primeIdealAtCode K p).elim 0 fun P ↦
    inverseNormPower (primeIdealNorm K P) s

@[simp] lemma encodedPrimeIdealWeight_primeIdealCode
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    encodedPrimeIdealWeight K s (primeIdealCode K P) =
      inverseNormPower (primeIdealNorm K P) s := by
  simp [encodedPrimeIdealWeight]

private lemma inverseNormPower_primeIdeal_ne_zero
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    inverseNormPower (primeIdealNorm K P) s ≠ 0 := by
  rw [inverseNormPower, Complex.cpow_ne_zero_iff]
  left
  exact_mod_cast (Nat.zero_lt_of_lt (one_lt_primeIdealNorm K P)).ne'

lemma encodedPrimeIdealWeight_ne_zero_iff (s : ℂ) (p : ℕ) :
    encodedPrimeIdealWeight K s p ≠ 0 ↔
      ∃ P, primeIdealCode K P = p := by
  constructor
  · intro hw
    cases h : primeIdealAtCode K p with
    | none => simp [encodedPrimeIdealWeight, h] at hw
    | some P => exact ⟨P, (primeIdealAtCode_eq_some_iff K).1 h⟩
  · rintro ⟨P, hP⟩
    rw [encodedPrimeIdealWeight,
      (primeIdealAtCode_eq_some_iff K).2 hP]
    exact inverseNormPower_primeIdeal_ne_zero K s P

noncomputable def encodedIdealSummand (s : ℂ) : ℕ →*₀ ℂ :=
  primeValueHom (encodedPrimeIdealWeight K s)

lemma encodedIdealSummand_idealPrimeCode
    (s : ℂ) (I : NonzeroIdeal K) :
    encodedIdealSummand K s (idealPrimeCode K I) =
      ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  rw [encodedIdealSummand, idealPrimeCode,
    primeValueHom_multiset_prod_of_prime
      (encodedPrimeIdealWeight K s)
      (prime_mem_idealPrimeCode_factors K I)]
  rw [inverseNormPower_nonzeroIdealEquivPrimeFactors]
  change
    (((idealPrimeFactors K I).map (primeIdealCode K)).map
      (encodedPrimeIdealWeight K s)).prod =
      ((idealPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod
  simp

lemma exists_idealPrimeCode_eq_of_primeFactors {n : ℕ} (hn : n ≠ 0)
    (hcodes : ∀ p ∈ (n.primeFactorsList : Multiset ℕ),
      ∃ P, primeIdealCode K P = p) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  classical
  let m : Multiset (HeightOneSpectrum (𝓞 K)) :=
    Multiset.pmap
      (fun p hp ↦ Classical.choose (hcodes p hp))
      (n.primeFactorsList : Multiset ℕ)
      (fun p hp ↦ hp)
  have hmap :
      m.map (primeIdealCode K) = (n.primeFactorsList : Multiset ℕ) := by

    change (Multiset.pmap (fun p hp ↦ Classical.choose (hcodes p hp))
        (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp)).map (primeIdealCode K) =
      (n.primeFactorsList : Multiset ℕ)
    rw [Multiset.map_pmap]
    calc
      Multiset.pmap
          (fun p hp ↦ primeIdealCode K (Classical.choose (hcodes p hp)))
          (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) =
          Multiset.pmap (fun p (_ : p ∈ (n.primeFactorsList : Multiset ℕ)) ↦ p)
            (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) := by grind
      _ = Multiset.map id (n.primeFactorsList : Multiset ℕ) :=
        Multiset.pmap_eq_map _ _ _ _
      _ = (n.primeFactorsList : Multiset ℕ) := Multiset.map_id _
  refine ⟨idealOfPrimeFactors K m, ?_⟩
  rw [idealPrimeCode, idealPrimeFactors_idealOfPrimeFactors, hmap,
    Multiset.prod_coe, Nat.prod_primeFactorsList hn]

lemma exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero
    (s : ℂ) {n : ℕ} (hn : encodedIdealSummand K s n ≠ 0) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  have hn0 : n ≠ 0 := by grind
  apply exists_idealPrimeCode_eq_of_primeFactors K hn0
  intro p hp
  apply (encodedPrimeIdealWeight_ne_zero_iff K s p).1
  have hpsupp : p ∈ n.factorization.support := by simp_all
  have hprod : n.factorization.prod
      (fun q e ↦ encodedPrimeIdealWeight K s q ^ e) ≠ 0 := by
    simpa [encodedIdealSummand, primeValueHom, hn0] using hn
  have := (Finsupp.prod_ne_zero_iff.mp hprod p hpsupp)
  exact (pow_ne_zero_iff (Finsupp.mem_support_iff.mp hpsupp)).mp this

theorem encodedIdealSummand_ne_zero_iff (s : ℂ) (n : ℕ) :
    encodedIdealSummand K s n ≠ 0 ↔
      ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  constructor
  · exact exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero K s
  · rintro ⟨I, rfl⟩
    rw [encodedIdealSummand_idealPrimeCode]
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast (show absNorm (I : Ideal (𝓞 K)) ≠ 0 by
      simpa [Ideal.absNorm_eq_zero_iff] using I.2)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_nonzeroIdeal_norm_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : NonzeroIdeal K ↦
      ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  have hreal :
      Summable (fun I : NonzeroIdeal K ↦
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) := by
    change Summable
      ((fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s.re)) ∘
        Subtype.val)
    exact (summable_ideal_absNorm_rpow K hs).comp_injective
      Subtype.val_injective
  apply hreal.congr
  intro I
  rw [show ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      inverseNormPower (absNorm (I : Ideal (𝓞 K))) s by rfl,
    norm_inverseNormPower]
  exact Nat.pos_of_ne_zero (by
    simpa [Ideal.absNorm_eq_zero_iff] using I.2)

lemma norm_encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (fun n ↦ ‖encodedIdealSummand K s n‖) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn, norm_zero]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    apply (encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩
    simp_all
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem summable_norm_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖encodedIdealSummand K s n‖) := by
  rw [norm_encodedIdealSummand_eq_extendByZero]
  exact summable_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (summable_nonzeroIdeal_norm_inverseNormPower K hs)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

lemma encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (encodedIdealSummand K s : ℕ → ℂ) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    exact ((encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩) hn
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem hasSum_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    HasSum (encodedIdealSummand K s) (NumberField.dedekindZeta K s) := by
  rw [encodedIdealSummand_eq_extendByZero]
  exact hasSum_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (hasSum_nonzeroIdeal_inverseNormPower K hs)

noncomputable def encodedIdealFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 - encodedIdealSummand K s p)⁻¹

lemma encodedIdealFactor_primeIdealCode (s : ℂ)
    (P : HeightOneSpectrum (𝓞 K)) :
    encodedIdealFactor K s (primeIdealCodeEmbedding K P) =
      primeIdealFactor K P s := by
  rw [encodedIdealFactor, encodedIdealSummand,
    show ((primeIdealCodeEmbedding K P : Nat.Primes) : ℕ) =
      primeIdealCode K P by rfl]
  rw [primeValueHom_apply_of_prime _
      (prime_primeIdealCode K P),
    encodedPrimeIdealWeight_primeIdealCode]
  rfl

lemma encodedIdealFactor_eq_one_of_not_mem_range (s : ℂ)
    (p : Nat.Primes)
    (hp : p ∉ Set.range (primeIdealCodeEmbedding K)) :
    encodedIdealFactor K s p = 1 := by
  have hnone : primeIdealAtCode K p = none := by
    cases h : primeIdealAtCode K p with
    | none => simp
    | some P =>
        exfalso
        apply hp
        refine ⟨P, Subtype.ext ?_⟩
        exact (primeIdealAtCode_eq_some_iff K).1 h
  rw [encodedIdealFactor, encodedIdealSummand,
    primeValueHom_apply_prime_subtype, encodedPrimeIdealWeight, hnone]
  simp

theorem dedekindZeta_primeIdeal_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦ primeIdealFactor K P s)
      (NumberField.dedekindZeta K s) := by
  have hEuler :
      HasProd (encodedIdealFactor K s)
        (∑' n, encodedIdealSummand K s n) := by
    exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (summable_norm_encodedIdealSummand K hs)
  rw [(hasSum_encodedIdealSummand K hs).tsum_eq] at hEuler
  have hcodes :
      HasProd
        (encodedIdealFactor K s ∘ primeIdealCodeEmbedding K)
        (NumberField.dedekindZeta K s) :=
    ((primeIdealCodeEmbedding K).injective.hasProd_iff
      (encodedIdealFactor_eq_one_of_not_mem_range K s)).2 hEuler
  exact hcodes.congr_fun fun P ↦
    (encodedIdealFactor_primeIdealCode K s P).symm

end DedekindZetaZeroFree.Odlyzko

end

end

end
