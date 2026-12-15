import Conjectures.Goldbach.Anon16Fermat5p19.ArchShift

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real
variable {K : Type*} [Field K] [NumberField K]

lemma class_eq {I J : Frac K} (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ a : K, a ≠ 0 ∧ J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * I.val := by
  have he : ClassGroup.mk K (J * I⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  letI := ClassGroup.mk_eq_one_iff.mp he
  let a := Submodule.IsPrincipal.generator ((J * I⁻¹).val : Submodule (𝓞 K) K)
  have ea : (J * I⁻¹).val = FractionalIdeal.spanSingleton (𝓞 K)⁰ a :=
    FractionalIdeal.eq_spanSingleton_of_principal _
  refine ⟨a,FractionalIdeal.spanSingleton_ne_zero_iff.mp (ea ▸ (J*I⁻¹).ne_zero),?_⟩
  rw [← ea,← Units.val_mul, inv_mul_cancel_right]

def fracTheta (I : Frac K) (y : ℝ) := Angle.avg (coneTheta I y)

lemma fracTheta_eq {I J : Frac K} (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    fracTheta I = fracTheta J := by
  obtain ⟨a,ha,he⟩ := class_eq h
  funext y
  rw [fracTheta,fracTheta,funext (coneTheta_shift ha he y),
    Angle.avg_add_left (coneTheta_periodic I y)]

lemma fracTheta_inv (I : Frac K) {y : ℝ} (hy : 0 < y) :
    fracTheta I (1/y) = ↑y * fracTheta (dualI I) y := by
  rw [fracTheta,fracTheta,funext (coneTheta_inv I hy), Angle.avg_mul,
    Angle.avg_neg (coneTheta_periodic (dualI I) y)]

def rep (c : ClassGroup (𝓞 K)) : Frac K :=
  FractionalIdeal.mk0 K (ClassGroup.mk0_surjective c).choose

lemma rep_mk (c : ClassGroup (𝓞 K)) : ClassGroup.mk K (rep c) = c := by
  rw [rep,ClassGroup.mk_mk0]
  exact (ClassGroup.mk0_surjective c).choose_spec

def classTheta (c : ClassGroup (𝓞 K)) := fracTheta (rep c)

lemma classTheta_mk (I : Frac K) : classTheta (ClassGroup.mk K I) = fracTheta I :=
  fracTheta_eq (rep_mk _)

def δ (K : Type*) [Field K] [NumberField K] : ClassGroup (𝓞 K) := ClassGroup.mk K (dualI 1)

def partner (K : Type*) [Field K] [NumberField K] : Equiv.Perm (ClassGroup (𝓞 K)) :=
  (Equiv.inv _).trans (Equiv.mulLeft (δ K))

lemma partner_apply (c : ClassGroup (𝓞 K)) : partner K c = δ K * c⁻¹ := rfl

lemma partner_mk (I : Frac K) :
    partner K (ClassGroup.mk K I) = ClassGroup.mk K (dualI I) := by
  have he : dualI I = dualI 1 * I⁻¹ := by
    apply Units.ext
    rw [dualI_formula,Units.val_mul,dualI_formula,Units.val_one,inv_one,mul_one,
      Units.val_inv_eq_inv_val]
  rw [he,map_mul,map_inv,partner_apply,δ]

lemma classTheta_inv (c : ClassGroup (𝓞 K)) (y : ℝ) (hy : 0 < y) :
    classTheta c (1/y) = ↑y * classTheta (partner K c) y := by
  rw [← rep_mk c,partner_mk,classTheta_mk,classTheta_mk,fracTheta_inv _ hy]

end
end Fermat519.Mixed
