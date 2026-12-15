import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration on the logarithmic fundamental domain for Dirichlet units. -/
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical
namespace Fermat519.Angle

variable {K : Type*} [Field K] [NumberField K]

def dom (K : Type*) [Field K] [NumberField K] : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))

theorem dom_measurable (K : Type*) [Field K] [NumberField K] : MeasurableSet (dom K) :=
  ZSpan.fundamentalDomain_measurableSet _

theorem dom_bounded (K : Type*) [Field K] [NumberField K] : Bornology.IsBounded (dom K) :=
  ZSpan.fundamentalDomain_isBounded _

theorem dom_compact (K : Type*) [Field K] [NumberField K] : IsCompact (closure (dom K)) :=
  (dom_bounded K).isCompact_closure

theorem dom_fd (K : Type*) [Field K] [NumberField K] :
    IsAddFundamentalDomain (unitLattice K) (dom K) volume :=
  ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume

theorem dom_finite (K : Type*) [Field K] [NumberField K] : volume (dom K) < ⊤ :=
  (dom_bounded K).measure_lt_top

theorem vol_pos (K : Type*) [Field K] [NumberField K] : 0 < volume.real (dom K) := by
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain _ _ (dom_fd K)]
  exact ZLattice.covolume_pos (unitLattice K) volume

theorem integrable_dom {f : logSpace K → ℂ} (hf : Continuous f) :
    IntegrableOn f (dom K) :=
  (hf.continuousOn.integrableOn_compact (dom_compact K)).mono_set subset_closure

def Periodic (f : logSpace K → ℂ) : Prop :=
  ∀ (u : unitLattice K) (x : logSpace K), f (u.val + x) = f x

theorem periodic_iff {f : logSpace K → ℂ} : Periodic f ↔ ∀ (u : (𝓞 K)ˣ) (x : logSpace K),
    f (logEmbedding K (Additive.ofMul u) + x) = f x := by
  constructor
  · intro h u x
    exact h ⟨_,Additive.ofMul u,Submodule.mem_top,rfl⟩ x
  · intro h u x
    obtain ⟨v,_,hv⟩ := u.property
    change logEmbedding K v = u.val at hv
    rw [← hv]
    exact h v.toMul x

def avg (f : logSpace K → ℂ) : ℂ :=
  ((volume.real (dom K) : ℂ))⁻¹ * ∫ x in dom K, f x

theorem avg_const (K : Type*) [Field K] [NumberField K] (c : ℂ) :
    avg (K:=K) (fun _ => c) = c := by
  rw [avg, setIntegral_const, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr (vol_pos K).ne'

theorem avg_mul (c : ℂ) (f : logSpace K → ℂ) : avg (fun x => c * f x) = c * avg f := by
  rw [avg, avg, integral_const_mul, mul_left_comm]

theorem avg_sub {f g : logSpace K → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, avg, avg, integral_sub (integrable_dom hf) (integrable_dom hg), mul_sub]

theorem avg_change {f : logSpace K → ℂ} (hp : Periodic f)
    (σ : logSpace K ≃ᵐ logSpace K) (hσ : MeasurePreserving σ)
    (e : Equiv.Perm (unitLattice K))
    (he : ∀ (g : unitLattice K) (x : logSpace K), σ ((e g).val + x) = g.val + σ x) :
    avg (fun x => f (σ x)) = avg f := by
  have hs : IsAddFundamentalDomain (unitLattice K) (σ '' dom K) volume :=
    (dom_fd K).image_of_equiv σ.toEquiv hσ.symm.quasiMeasurePreserving e he
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  rw [avg, avg, ← hσ.setIntegral_image_emb σ.measurableEmbedding f,
    hs.setIntegral_eq (dom_fd K) hp]

theorem avg_add {f : logSpace K → ℂ} (hp : Periodic f) (y : logSpace K) :
    avg (fun x => f (x+y)) = avg f :=
  avg_change hp (MeasurableEquiv.addRight y) (measurePreserving_add_right volume y)
    (Equiv.refl _) (fun g x => add_assoc g.val x y)

theorem avg_add_left {f : logSpace K → ℂ} (hp : Periodic f) (y : logSpace K) :
    avg (fun x => f (y+x)) = avg f := by
  simpa only [add_comm y] using avg_add hp y

theorem avg_neg {f : logSpace K → ℂ} (hp : Periodic f) :
    avg (fun x => f (-x)) = avg f := by
  refine avg_change hp (MeasurableEquiv.neg _) (Measure.measurePreserving_neg _) (Equiv.neg _) ?_
  intro g x
  change -(-g.val + x) = g.val + -x
  simp [add_comm]

end Fermat519.Angle
