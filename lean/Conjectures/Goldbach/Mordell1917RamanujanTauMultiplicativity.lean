import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace MordellHecke

variable {p : ℕ} [NeZero p]

private def mate (b : (ZMod p)ˣ) : (ZMod p)ˣ := -b⁻¹

private def pairing (p : ℕ) : Equiv.Perm (ZMod p)ˣ where
  toFun := mate
  invFun := mate
  left_inv b := by simp [mate]
  right_inv b := by simp [mate]

private def liftRep (b : (ZMod p)ˣ) : ℤ := ((b : ZMod p).val : ℤ)

theorem inversion_matrix (b : (ZMod p)ˣ) :
    ∃ e : ℤ, liftRep b * (-liftRep (mate b)) - e*(p:ℤ) = 1 := by
  have hd : (p:ℤ) ∣ (-1-liftRep b*liftRep (mate b)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [liftRep,mate]
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by linarith only [hk, mul_comm k (p:ℤ)]⟩

def ModularLaw12 (f : ℂ → ℂ) : Prop :=
  ∀ (a b c d : ℤ), a*d-b*c=1 → ∀ w : ℂ, 0<w.im →
    f (((a:ℂ)*w+b)/((c:ℂ)*w+d)) = ((c:ℂ)*w+d)^12*f w

theorem inversion_unit_term {f : ℂ → ℂ} (hf : ModularLaw12 f)
    (b : (ZMod p)ˣ) (z : ℂ) (hz : 0<z.im) :
    f ((-1/z+(liftRep b:ℂ))/(p:ℂ)) =
      z^12*f ((z+(liftRep (mate b):ℂ))/(p:ℂ)) := by
  obtain ⟨e,he⟩ := inversion_matrix b
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let w := (z+(liftRep (mate b):ℂ))/(p:ℂ)
  have hw : 0<w.im := by
    dsimp [w]
    simpa [Complex.div_im, Complex.normSq_apply] using
      (show 0 < z.im*(p:ℝ)/((p:ℝ)*(p:ℝ)) by
        have : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
        positivity)
  have h := hf _ _ _ _ he w hw
  have hden : (p:ℂ)*w+((-liftRep (mate b):ℤ):ℂ)=z := by dsimp [w];push_cast;field_simp;ring
  simp only [Int.cast_natCast] at h
  rw [hden] at h
  rw [← h]
  congr 1
  have hc : (liftRep b:ℂ) * (-(liftRep (mate b):ℂ)) - (e:ℂ)*(p:ℂ) = 1 := by exact_mod_cast he
  dsimp [w]
  field_simp [hp,hz0]
  linear_combination (norm := ring_nf) hc

noncomputable def heckeSum (p : ℕ) [NeZero p] (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (p:ℂ)^11*f ((p:ℂ)*z) + (p:ℂ)⁻¹ *
    (f (z/(p:ℂ)) + ∑ b : (ZMod p)ˣ, f ((z+(liftRep b:ℂ))/(p:ℂ)))

theorem heckeSum_inversion {f : ℂ → ℂ} (hf : ModularLaw12 f)
    (z : ℂ) (hz : 0<z.im) :
    heckeSum p f (-1/z) = z^12 * heckeSum p f z := by
  have hpR : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have S (v : ℂ) (hv : 0<v.im) : f (-1/v) = v^12*f v := by
    simpa using hf 0 (-1) 1 0 (by decide) v hv
  have hd : 0<(z/(p:ℂ)).im := by
    simp [Complex.div_im,Complex.normSq_apply]; positivity
  have hm : 0<((p:ℂ)*z).im := by simp [Complex.mul_im]; positivity
  have hfirst : f ((p:ℂ)*(-1/z)) = (z/(p:ℂ))^12*f (z/(p:ℂ)) := by
    convert S _ hd using 2
    field_simp
  have hzero : f ((-1/z)/(p:ℂ)) = ((p:ℂ)*z)^12*f ((p:ℂ)*z) := by
    convert S _ hm using 2
    field_simp
  have hsum : (∑ b : (ZMod p)ˣ, f ((-1/z+(liftRep b:ℂ))/(p:ℂ))) =
      z^12 * ∑ b : (ZMod p)ˣ, f ((z+(liftRep b:ℂ))/(p:ℂ)) := by
    simp_rw [inversion_unit_term hf _ z hz, ← Finset.mul_sum]
    exact congrArg (z^12 * ·) (Equiv.sum_comp (pairing p) (fun b => f ((z+(liftRep b:ℂ))/(p:ℂ))))
  unfold heckeSum
  rw [hfirst,hzero,hsum]
  field_simp
  ring

theorem heckeSum_eq_range (hp : p.Prime) (f : ℂ → ℂ) (z : ℂ) :
    heckeSum p f z = (p:ℂ)^11*f ((p:ℂ)*z) +
      (p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, f ((z+(b:ℂ))/(p:ℂ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let g (b : ℕ) := f ((z+(b:ℂ))/(p:ℂ))
  have hsum : (∑ b : (ZMod p)ˣ, g (b : ZMod p).val) =
      ∑ j ∈ (Finset.range p).erase 0, g j := by
    apply Finset.sum_bij (fun (b : (ZMod p)ˣ) _ => (b : ZMod p).val)
    · intro b _
      exact Finset.mem_erase.mpr ⟨fun h => b.ne_zero ((ZMod.val_eq_zero _).mp h),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩
    · intro b _ c _ h
      exact Units.ext (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) h)
    · intro j hj
      obtain ⟨hj0,hjp⟩ := Finset.mem_erase.mp hj
      have hlt := Finset.mem_range.mp hjp
      have hunit := (ZMod.isUnit_iff_coprime j p).mpr
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hlt)).symm
      exact ⟨hunit.unit,Finset.mem_univ _,by rw [hunit.unit_spec,ZMod.val_natCast_of_lt hlt]⟩
    · intro _ _; rfl
  have h := (Finset.range p).sum_erase_add g (Finset.mem_range.mpr hp.pos)
  rw [← hsum, add_comm] at h
  unfold heckeSum
  congr 2
  simpa [liftRep,g] using h

theorem heckeSum_translation (hp : p.Prime) {f : ℂ → ℂ} (hf : ModularLaw12 f)
    (z : ℂ) (hz : 0 < z.im) :
    heckeSum p f (z+1) = heckeSum p f z := by
  have tr (w : ℂ) (hw : 0 < w.im) (k : ℤ) : f (w+(k:ℂ))=f w := by
    simpa using hf 1 k 0 1 (by simp) w hw
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : 0 < (z/(p:ℂ)).im := by simp [Complex.div_im,Complex.normSq_apply]; positivity
  have hv : 0 < ((p:ℂ)*z).im := by simp [Complex.mul_im]; positivity
  let g (b : ℕ) := f ((z+(b:ℂ))/(p:ℂ))
  have edge : g p = g 0 := by
    dsimp [g]
    rw [show (z+(p:ℂ))/(p:ℂ)=z/(p:ℂ)+1 by field_simp]
    simpa using tr _ hw 1
  have hsum : (∑ i ∈ Finset.range p, g (i+1)) = ∑ i ∈ Finset.range p, g i := by
    have h := (Finset.sum_range_succ' g p).symm.trans (Finset.sum_range_succ g p)
    rw [edge] at h
    exact add_right_cancel h
  rw [heckeSum_eq_range hp, heckeSum_eq_range hp, mul_add, mul_one]
  have hfirst : f ((p:ℂ)*z+p)=f ((p:ℂ)*z) := by simpa using tr _ hv (p:ℤ)
  rw [hfirst]
  congr 2
  simpa [g, Nat.cast_add, add_assoc, add_comm (1:ℂ)] using hsum

theorem heckeSum_holomorphic (hp : p.Prime) {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (heckeSum p f) z := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hbig : 0 < ((p:ℂ)*z).im := by simp [Complex.mul_im]; positivity
  have hsmall (b : ℕ) : 0 < ((z+(b:ℂ))/(p:ℂ)).im := by
    simp [Complex.div_im,Complex.normSq_apply]; positivity
  simp_rw [show heckeSum p f = fun w => (p:ℂ)^11*f ((p:ℂ)*w) +
    (p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, f ((w+(b:ℂ))/(p:ℂ)) from funext (heckeSum_eq_range hp f)]
  apply DifferentiableAt.add
  · exact ((hf _ hbig).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (p:ℂ)*w) z)).const_mul _
  · apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro b _
    exact (hf _ (hsmall b)).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (w+(b:ℂ))/(p:ℂ)) z)

open Filter Topology

theorem heckeSum_cusp (hp : p.Prime) {f : ℂ → ℂ}
    (hf : Tendsto f (comap Complex.im atTop) (𝓝 0)) :
    Tendsto (heckeSum p f) (comap Complex.im atTop) (𝓝 0) := by
  let L := comap Complex.im atTop
  have hi : Tendsto Complex.im L atTop := tendsto_comap
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have big : Tendsto (fun z : ℂ => (p:ℂ)*z) L L := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def, Complex.mul_im] using hi.const_mul_atTop hpR
  have small (b : ℕ) : Tendsto (fun z : ℂ => (z+(b:ℂ))/(p:ℂ)) L L := by
    apply tendsto_comap_iff.mpr
    have heq (z : ℂ) : ((z+(b:ℂ))/(p:ℂ)).im = (p:ℝ)⁻¹*z.im := by
      simp [div_eq_mul_inv, Complex.mul_im, mul_comm]
      exact Or.inl (by field_simp [hpR.ne'])
    simpa only [Function.comp_def,heq] using hi.const_mul_atTop (inv_pos.mpr hpR)
  have hs := tendsto_finsetSum (Finset.range p) (fun b _ => hf.comp (small b))
  have h := ((hf.comp big).const_mul ((p:ℂ)^11)).add (hs.const_mul (p:ℂ)⁻¹)
  change Tendsto (fun z => heckeSum p f z) _ _
  simpa [Function.comp_def, heckeSum_eq_range hp, L] using h

end MordellHecke
open Function Complex SlashInvariantForm Filter UpperHalfPlane ModularForm
open scoped MatrixGroups Topology
namespace MordellHecke
noncomputable section
variable {p : ℕ} [NeZero p] {f : ℂ → ℂ}

def transform (p : ℕ) [NeZero p] (f : ℂ → ℂ) (z : ℍ) := heckeSum p f z

private theorem transform_S (hf : ModularLaw12 f) :
    (transform p f ∣[(12 : ℤ)] ModularGroup.S) = transform p f := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
  have h := heckeSum_inversion (p := p) hf z z.im_pos
  simp [transform, denom, neg_div] at h ⊢
  rw [h]
  field_simp [z.ne_zero]

private theorem transform_T (hp : p.Prime) (hf : ModularLaw12 f) :
    (transform p f ∣[(12 : ℤ)] ModularGroup.T) = transform p f := by
  ext z
  rw [SL_slash_apply, modular_T_smul]
  simp [transform, denom, add_comm (1 : ℂ), heckeSum_translation hp hf z z.im_pos]

def asCuspForm (hp : p.Prime) (hf : ModularLaw12 f)
    (hd : ∀ w : ℂ, 0<w.im → DifferentiableAt ℂ f w)
    (hc : Tendsto f (comap Complex.im atTop) (𝓝 0)) : CuspForm 𝒮ℒ 12 where
  toFun := transform p f
  slash_action_eq' A hA := by
    obtain ⟨A,rfl⟩ := hA
    exact slash_action_generators_SL2Z (transform_S hf) (transform_T hp hf) A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine .congr (fun z hz => (heckeSum_holomorphic hp hd z hz).differentiableWithinAt) ?_
    intro z hz
    simp [transform,ofComplex_apply_of_im_pos hz]
  zero_at_cusps' hh := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hh
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hh]
    intro γ _
    rw [slash_action_generators_SL2Z (transform_S hf) (transform_T hp hf)]
    exact (heckeSum_cusp hp hc).comp (tendsto_comap_iff.mpr tendsto_comap)
theorem transform_eigen (hp : p.Prime) (hf : ModularLaw12 f)
    (hd : ∀ w : ℂ, 0<w.im → DifferentiableAt ℂ f w)
    (hc : Tendsto f (comap Complex.im atTop) (𝓝 0)) :
    ∃ c : ℂ, ∀ z : ℍ, heckeSum p f z = c * ModularForm.discriminant z := by
  obtain ⟨c,h⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (asCuspForm hp hf hd hc)
  exact ⟨c,fun z => (congrArg (fun F : CuspForm 𝒮ℒ 12 => F z) h).symm⟩
end
end MordellHecke

namespace MordellHecke
noncomputable section
open Matrix
def D (w : ℂ) := ModularForm.discriminant (ofComplex w)

theorem deltaLaw : ModularLaw12 D := by
  intro a b c d h w hw
  let A : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using h⟩
  let z : ℍ := ⟨w,hw⟩
  have e : ((A • z : ℍ) : ℂ) = (((a:ℂ)*w+b)/((c:ℂ)*w+d)) := by
    rw [coe_specialLinearGroup_apply]
    simp [A,z]
  have t := slash_action_eqn' (Γ := 𝒮ℒ) (k := 12) CuspForm.discriminant (γ := Matrix.SpecialLinearGroup.mapGL ℝ A) ⟨A,rfl⟩ z
  change ModularForm.discriminant (A • z) = (((c:ℝ):ℂ)*w+((d:ℝ):ℂ))^(12:ℤ)*ModularForm.discriminant z at t
  rw [← e]
  simpa [D,ofComplex_apply_of_im_pos hw,denom,A,z] using t

theorem deltaEigen {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∃ c : ℂ, ∀ z : ℍ, heckeSum p D z = c * ModularForm.discriminant z := by
  apply transform_eigen hp deltaLaw
  · intro w hw
    exact (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant) w hw).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)
  · exact discriminant_isZeroAtImInfty.comp tendsto_comap_im_ofComplex
end
end MordellHecke


namespace MordellHecke

private theorem root_sum (p j : ℕ) (ζ : ℂ)
    (hζ : ∀ l : ℕ, ζ^l=1 ↔ p ∣ l) :
    ∑ b ∈ Finset.range p, (ζ^b)^j = if p ∣ j then (p:ℂ) else 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ j, pow_mul]
  by_cases h : p ∣ j
  · simp [h, (hζ j).mpr h]
  · rw [ite_eq_right h, geom_sum_eq (fun e => h ((hζ j).mp e))]
    simp [← pow_mul, (hζ (j*p)).mpr (dvd_mul_left _ _)]

theorem translated_average (p : ℕ) (hp : 0 < p) (ζ u : ℂ)
    (hζ : ∀ l : ℕ, ζ^l=1 ↔ p ∣ l) (a f : ℕ → ℂ)
    (hf : ∀ b ∈ Finset.range p, HasSum (fun j : ℕ => a j * (ζ^b*u)^j) (f b)) :
    HasSum (fun k : ℕ => a (p*k) * (u^p)^k)
      ((p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, f b) := by
  let g (j : ℕ) : ℂ := if p ∣ j then a j*u^j else 0
  have hg : HasSum g ((p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, f b) := by
    apply ((hasSum_sum hf).mul_left (p:ℂ)⁻¹).congr_fun
    intro j
    change g j = (p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, a j * (ζ^b*u)^j
    simp_rw [mul_pow, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, root_sum p j ζ hζ]
    have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    by_cases h : p ∣ j <;> simp [g,h]
    field_simp [hp']
  have hinj : Function.Injective (fun k : ℕ => p*k) := fun _ _ h => Nat.mul_left_cancel hp h
  have hout : ∀ j ∉ Set.range (fun k : ℕ => p*k), g j = 0 := by
    intro j hj
    apply ite_eq_right
    rintro ⟨l,rfl⟩
    exact hj ⟨l,rfl⟩
  apply ((hinj.hasSum_iff hout).mpr hg).congr_fun
  intro k
  simp [g,pow_mul]

theorem dilated_series (p : ℕ) (hp : 0 < p) (q s : ℂ) (a : ℕ → ℂ)
    (hf : HasSum (fun j : ℕ => a j*(q^p)^j) s) :
    HasSum (fun k : ℕ => if p ∣ k then a (k/p)*q^k else 0) s := by
  have hinj : Function.Injective (fun k : ℕ => p*k) := fun _ _ h => Nat.mul_left_cancel hp h
  apply (hinj.hasSum_iff ?_).mp
  · apply hf.congr_fun
    intro k
    simp [hp, pow_mul]
  · intro j hj
    apply ite_eq_right
    rintro ⟨l,rfl⟩
    exact hj ⟨l,rfl⟩

theorem prime_hecke_expansion (p : ℕ) (hp : 0 < p) (ζ u s : ℂ)
    (hζ : ∀ l : ℕ, ζ^l=1 ↔ p ∣ l) (a f : ℕ → ℂ)
    (htr : ∀ b ∈ Finset.range p, HasSum (fun k : ℕ => a k*(ζ^b*u)^k) (f b))
    (hdil : HasSum (fun k : ℕ => a k*((u^p)^p)^k) s) :
    HasSum (fun k : ℕ => (a (p*k) + if p ∣ k then (p:ℂ)^11*a (k/p) else 0)*(u^p)^k)
      ((p:ℂ)^11*s + (p:ℂ)⁻¹ * ∑ b ∈ Finset.range p, f b) := by
  apply (((dilated_series p hp (u^p) s a hdil).mul_left ((p:ℂ)^11)).add
    (translated_average p hp ζ u hζ a f htr)).congr_fun
  intro k
  by_cases h : p ∣ k <;> simp [h]
  ring

end MordellHecke

namespace MordellHecke
open Complex Function UpperHalfPlane ModularForm
noncomputable section
def a (k : ℕ) : ℂ := (qExpansion 1 ModularForm.discriminant).coeff k

theorem atD (w : ℂ) (hw : 0<w.im) :
    HasSum (fun k => a k * Periodic.qParam 1 w ^ k) (D w) := by
  simpa [D,a,ofComplex_apply_of_im_pos hw] using
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL (⟨w,hw⟩ : ℍ)

set_option maxHeartbeats 1800000 in
theorem expansionD {p : ℕ} [NeZero p] (hp : p.Prime) (z : ℍ) :
    HasSum (fun k => (a (p*k) + if p ∣ k then (p:ℂ)^11*a (k/p) else 0)*
      Periodic.qParam 1 z ^ k) (heckeSum p D z) := by
  let t : ℂ := 2*(Real.pi:ℂ)*Complex.I
  let u := exp (t*(z:ℂ)/p)
  let ζ := exp (t/p)
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qu : u^p = Periodic.qParam 1 z := by
    simp [u,Periodic.qParam,← exp_nat_mul,t]
    congr 1
    field_simp
  have qt (b : ℕ) : ζ^b*u = Periodic.qParam 1 (((z:ℂ)+b)/p) := by
    simp only [ζ,u,← exp_nat_mul,← exp_add,Periodic.qParam,Complex.ofReal_one,div_one,t]
    congr 1
    ring
  have qb : (u^p)^p = Periodic.qParam 1 ((p:ℂ)*z) := by
    rw [qu]
    simp only [Periodic.qParam,Complex.ofReal_one,div_one,← exp_nat_mul]
    congr 1
    ring
  have h := prime_hecke_expansion p hp.pos ζ u (D ((p:ℂ)*z))
    (fun l => (Complex.isPrimitiveRoot_exp p hp.ne_zero).pow_eq_one_iff_dvd l)
    a (fun b => D (((z:ℂ)+b)/p))
    (fun b _ => qt b ▸ atD _ (by simp [Complex.div_im,Complex.normSq_apply]; positivity))
    (qb ▸ atD _ (by simp [Complex.mul_im]; positivity))
  rwa [qu,← heckeSum_eq_range hp] at h

theorem fourierRecurrence {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    a (p*k) + (if p ∣ k then (p:ℂ)^11*a (k/p) else 0) = a p * a k := by
  obtain ⟨c,hc⟩ := deltaEigen hp
  let F : CuspForm 𝒮ℒ 12 := c • CuspForm.discriminant
  have hleft (j : ℕ) := ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun n => a (p*n) + if p ∣ n then (p:ℂ)^11*a (n/p) else 0)
    one_pos one_mem_strictPeriods_SL (fun z => hc z ▸ expansionD hp z) j
  have hright (j : ℕ) := ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun n => c*a n) one_pos one_mem_strictPeriods_SL (fun z => by
      simpa [F,D,mul_assoc] using (atD z z.im_pos).mul_left c) j
  have he (j : ℕ) := (hleft j).trans (hright j).symm
  have hc1 : a p = c := by
    simpa [hp.not_dvd_one,show a 1 = 1 from discriminant_qExpansion_coeff_one] using he 1
  simpa [hc1] using he k
end
end MordellHecke


namespace GoldbachShortDisplacements
open Polynomial

theorem highEulerFactor (P : Polynomial ℤ) (k j m : ℕ) (hk : j < k) :
    (P*(1-X^k)^m).coeff j = P.coeff j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    simp [Nat.not_le.mpr hk, ih]

theorem frozenCoefficientStable (j N : ℕ) (hN : j ≤ N) :
    (X*(∏ k ∈ Finset.Icc 1 N, (1-(X:Polynomial ℤ)^k)^24)).coeff j =
      (X*(∏ k ∈ Finset.Icc 1 j, (1-(X:Polynomial ℤ)^k)^24)).coeff j := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N+1), ← mul_assoc,
      highEulerFactor _ _ _ _ (by omega)]
    exact ih


private theorem eulerRange (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, (1-(X:Polynomial ℤ)^k)^24 =
      (∏ i ∈ Finset.range N, (1-(X:Polynomial ℤ)^(i+1)))^24 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N+1), ih, Finset.prod_range_succ, mul_pow]

open scoped PowerSeries.WithPiTopology Topology
open Filter

set_option maxRecDepth 4096 in
theorem frozenEulerSeries (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X *
      (∏' i : ℕ, ((1 : PowerSeries ℤ)-PowerSeries.X^(i+1)))^24) =
      (X*(∏ k ∈ Finset.Icc 1 j, (1-(X:Polynomial ℤ)^k)^24)).coeff j := by
  let F := fun i : ℕ => (1 : PowerSeries ℤ)-PowerSeries.X^(i+1)
  have hm := (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ).hasProd.tendsto_prod_nat
  have hc : Tendsto (fun N : ℕ => PowerSeries.coeff j (PowerSeries.X*(∏ i ∈ Finset.range N, F i)^24)) atTop (𝓝 (PowerSeries.coeff j (PowerSeries.X*(∏' i, F i)^24))) := (PowerSeries.WithPiTopology.continuous_coeff ℤ j).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (PowerSeries.X : PowerSeries ℤ))).mul (hm.pow 24))
  change PowerSeries.coeff j (PowerSeries.X*(∏' i, F i)^24) = _
  refine tendsto_nhds_unique hc ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop j] with N hN
  have he := frozenCoefficientStable j N hN
  rw [eulerRange N] at he
  rw [← he, ← Polynomial.coeff_coe]
  change PowerSeries.coeff j (Polynomial.coeToPowerSeries.ringHom _) = _
  simp only [map_mul,map_pow,map_prod,map_sub,map_one,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]
  rfl



end GoldbachShortDisplacements


namespace GoldbachShortDisplacements
open Polynomial
open scoped PowerSeries.WithPiTopology

theorem frozenPentagonal (n : ℕ) :
    (X*(∏ k ∈ Finset.Icc 1 (n+1), (1-(X:Polynomial ℤ)^k)^24)).coeff (n+1) =
      PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ)^24) := by
  rw [← frozenEulerSeries, PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
  simp


end GoldbachShortDisplacements



namespace GoldbachShortDisplacements
open Polynomial

private theorem powerSeriesCauchy (P S : PowerSeries ℤ) (q : ℂ) (n : ℕ) :
    (PowerSeries.coeff (R := ℤ) n (P*S):ℂ)*q^n =
      ∑ ij ∈ Finset.antidiagonal n, ((PowerSeries.coeff (R := ℤ) ij.1 P:ℂ)*q^ij.1) *
        ((PowerSeries.coeff (R := ℤ) ij.2 S:ℂ)*q^ij.2) := by
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

private noncomputable def pentTerm (q : ℂ) (m n : ℕ) : ℂ :=
  (PowerSeries.coeff (R := ℤ) n ((PowerSeries.pentagonalSeries ℤ)^m) : ℂ)*q^n

private theorem analyticPentagonalPowers (q y : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hbase : HasSum (pentTerm q 1) y) (habs : Summable fun n => ‖pentTerm q 1 n‖) :
    (Summable fun n => ‖pentTerm q m n‖) ∧ HasSum (pentTerm q m) (y^m) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨habs,by simpa using hbase⟩
  | succ m hm ih =>
    have hf : pentTerm q (m+1) = fun n => ∑ ij ∈ Finset.antidiagonal n,
        pentTerm q m ij.1 * pentTerm q 1 ij.2 := by
      funext n
      simpa only [pentTerm,pow_succ (PowerSeries.pentagonalSeries ℤ) m,pow_one] using
        powerSeriesCauchy ((PowerSeries.pentagonalSeries ℤ)^m) (PowerSeries.pentagonalSeries ℤ) q n
    rw [hf,pow_succ]
    have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := pentTerm q m) (g := pentTerm q 1) ih.1 habs
    refine ⟨hn, hn.of_norm.hasSum_iff.mpr ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := pentTerm q m) (g := pentTerm q 1) ih.1 habs, ih.2.tsum_eq, hbase.tsum_eq]


private theorem analyticEulerBase (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (pentTerm q 1) (∑' n, pentTerm q 1 n) ∧ Summable (fun n => ‖pentTerm q 1 n‖) := by
  have habs : Summable (fun n => ‖pentTerm q 1 n‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hn
      rcases Int.even_or_odd k with hk | hk
      · simp [pentTerm,Int.negOnePow_even k hk,norm_pow]
      · simp [pentTerm,Int.negOnePow_odd k hk,norm_pow]
    · simp [pentTerm,PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, pow_nonneg (norm_nonneg q)]

  exact ⟨habs.of_norm.hasSum,habs⟩

theorem frozenPentagonalHasSum (q : ℂ) (hq : ‖q‖ < 1) :
    let τ : ℕ → ℤ := fun j => (X*(∏ k ∈ Finset.Icc 1 j, (1-(X:Polynomial ℤ)^k)^24)).coeff j
    HasSum (fun j => (τ j : ℂ)*q^j) (q*(∑' n, PowerSeries.coeff (R := ℂ) n (PowerSeries.pentagonalSeries ℂ)*q^n)^24) := by
  intro τ
  obtain ⟨hbase,habs⟩ := analyticEulerBase q hq
  have he := (analyticPentagonalPowers q _ 24 (by decide) hbase habs).2.mul_left q
  have hz : τ 0 = 0 := by simp [τ]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simp only [hz, Int.cast_zero, zero_mul, sub_zero]
  have hcast (n : ℕ) : (PowerSeries.coeff (R := ℤ) n (PowerSeries.pentagonalSeries ℤ):ℂ) =
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) := by
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hn
      simp
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]
  have hseries : (∑' n, pentTerm q 1 n) =
      ∑' n, PowerSeries.coeff (R := ℂ) n (PowerSeries.pentagonalSeries ℂ)*q^n := by
    simp only [pentTerm,pow_one,hcast]
  rw [← hseries]
  refine he.congr_fun ?_
  intro n
  dsimp [τ]
  rw [frozenPentagonal,pow_succ]
  dsimp [pentTerm]
  ring



end GoldbachShortDisplacements


open Polynomial UpperHalfPlane

theorem GoldbachMomentShadow.frozenTauFourier (j : ℕ) :
    (((X * (∏ k ∈ Finset.Icc 1 j, (1 - (X : Polynomial ℤ)^k)^24)).coeff j : ℤ) : ℂ) =
      (qExpansion 1 ModularForm.discriminant).coeff j := by
  let τ (m : ℕ) : ℤ := (X * (∏ k ∈ Finset.Icc 1 m, (1 - (X : Polynomial ℤ)^k)^24)).coeff m
  apply ModularFormClass.qExpansion_coeff_unique (f := CuspForm.discriminant)
    (c := fun m => (τ m : ℂ)) one_pos one_mem_strictPeriods_SL _ j
  intro z
  let q := Function.Periodic.qParam 1 z
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have h := GoldbachShortDisplacements.frozenPentagonalHasSum q hq
  change HasSum (fun m => (τ m : ℂ) * q^m) (q * eulerFunction q ^ 24) at h
  change HasSum (fun m => (τ m : ℂ) * q^m) (ModularForm.discriminant z)
  rw [ModularForm.discriminant_eq_q_prod]
  have prodEq := ((hasProd_eulerFunction hq).pow 24).tprod_eq
  change (∏' i : ℕ, (1 - q^(i+1))^24) = (eulerFunction q)^24 at prodEq
  exact prodEq.symm ▸ h



namespace MordellReduction

noncomputable def tau (n : ℕ) : ℤ :=
  (∏ i ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^i)^24).coeff (n-1)

theorem tau_eq_frozen (n : ℕ) (hn : 1 ≤ n) :
    tau n = ((Polynomial.X : Polynomial ℤ) *
      ∏ i ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^i)^24).coeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [tau, Polynomial.coeff_X_mul]

theorem coprime_mul_of_prime_recurrence (a : ℕ → ℤ) (ha : a 1 = 1)
    (H : ∀ p k : ℕ, p.Prime → 0 < k →
      a (p*k) = a p * a k - if p ∣ k then (p:ℤ)^11 * a (k/p) else 0)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    a (m*n) = a m * a n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · simp [h1, ha]
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    obtain ⟨k,hk⟩ : p ∣ m := Nat.minFac_dvd m
    have hkpos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [hk, this] at hm
    have hkm : k < m := by
      rw [hk]
      exact lt_mul_of_one_lt_left hkpos hp.one_lt
    have hcop : p.Coprime n ∧ k.Coprime n := Nat.coprime_mul_iff_left.mp (hk ▸ hc)
    have hpn : ¬p ∣ n := hp.coprime_iff_not_dvd.mp hcop.1
    have ihk := ih k hkm hkpos hcop.2
    rw [hk, Nat.mul_assoc, H p (k*n) hp (Nat.mul_pos hkpos hn), H p k hp hkpos, ihk]
    by_cases hd : p ∣ k
    · obtain ⟨j,hj⟩ := hd
      have hjpos : 0 < j := by
        by_contra! h
        have : j = 0 := by omega
        simp [hj, this] at hkpos
      have hjk : j < k := hj ▸ lt_mul_of_one_lt_left hjpos hp.one_lt
      have hjc : j.Coprime n := (Nat.coprime_mul_iff_left.mp (hj ▸ hcop.2)).2
      have ihj := ih j (hjk.trans hkm) hjpos hjc
      simp [hj, Nat.mul_assoc, hp.pos, ihj]
      ring
    · simp [hd, hp.dvd_mul, hpn]
      ring

theorem frozen_of_prime_hecke (H : ∀ p k : ℕ, p.Prime → 0 < k →
    tau (p*k) = tau p * tau k - if p ∣ k then (p:ℤ)^11 * tau (k/p) else 0) :
    (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
  tau (m * n) = tau m * tau n) := by
  apply coprime_mul_of_prime_recurrence tau _ H
  simp [tau, Polynomial.coeff_zero_eq_eval_zero]

end MordellReduction


theorem Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
  tau (m * n) = tau m * tau n) := by
  apply MordellReduction.frozen_of_prime_hecke
  intro p k hp hk
  letI : NeZero p := ⟨hp.ne_zero⟩
  have eqc (n : ℕ) (hn : 0 < n) : (MordellReduction.tau n : ℂ) = MordellHecke.a n := by
    rw [MordellReduction.tau_eq_frozen n hn]
    exact GoldbachMomentShadow.frozenTauFourier n
  have h := MordellHecke.fourierRecurrence hp k
  rw [← eqc _ (Nat.mul_pos hp.pos hk), ← eqc _ hp.pos, ← eqc _ hk] at h
  by_cases hd : p ∣ k
  · rw [if_pos hd, ← eqc _ (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)] at h
    rw [if_pos hd,eq_sub_iff_add_eq]
    exact_mod_cast h
  · rw [if_neg hd,add_zero] at h
    rw [if_neg hd,sub_zero]
    exact_mod_cast h
