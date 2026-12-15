import Conjectures.Goldbach.Anon16Fermat5p19.OrbitDef
namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
variable {K : Type*} [Field K] [NumberField K]

lemma rel_countable (J : IntIdeal K) : Countable (RelIdeals J) := by
  letI : Countable K := Function.Injective.countable (Module.finBasis ℚ K).equivFun.injective
  have h : Function.Injective (fun I : RelIdeals J => (orbitGen I : K)) := by
    intro I I' he
    apply Subtype.ext
    apply Subtype.ext
    apply mul_right_cancel₀ (nonZeroDivisors.ne_zero J.property)
    rw [orbitGen_eq,orbitGen_eq,RingOfIntegers.coe_injective he]
  exact h.countable

def unitSum {J : IntIdeal K} (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) (u : unitLattice K) :=
  orbitKernel (liftJ J) s (orbitGen I) (p.1,u.val+p.2)

def perSum {J : IntIdeal K} (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) :=
  (torsionOrder K:ℂ) * ∑' u, unitSum I s p u


def pointSeries (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) (z : Points J) :=
  orbitKernel (liftJ J) s z.val.val p

lemma pointSeries_sum (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :
    HasSum (pointSeries J s p) (logTheta J s p) := by
  let t := scal (p.1 - Real.log (cNorm (liftJ J))) p.2
  have hs := idealTheta_sum (liftJ J) (show ∀ v, 0 < t v from scal_pos _ _)
  have ht : HasSum (fun z : Points J => archTerm t z.val.val) (idealTheta (liftJ J) t - 1) := by
    refine (hs.subtype (fun z => z ≠ 0)).hasSum_iff.mpr ?_
    change ∑' z : {z : (liftJ J : Submodule (𝓞 K) K) | z ≠ 0}, archTerm t z.val.val = _
    rw [tsum_subtype {z : (liftJ J : Submodule (𝓞 K) K) | z ≠ 0} (fun z => archTerm t z.val),idealTheta,hs.tsum_eq_add_tsum_ite 0,
      Submodule.coe_zero,show archTerm t (0:K) = 1 by simp [archTerm],add_sub_cancel_left]
    refine tsum_congr fun z => ?_
    by_cases h : z = 0
    · rw [Set.indicator_of_notMem (show z ∉ {w | w ≠ 0} from not_not.mpr h),ite_eq_left h]
    · rw [Set.indicator_of_mem (show z ∈ {w | w ≠ 0} from h),ite_eq_right h]
  rw [logTheta,coneTheta,Real.log_exp]
  exact ht.mul_left _

def orbitEquiv (J : IntIdeal K) : RelIdeals J × (unitLattice K × torsion K) ≃ Points J :=
  ((Equiv.refl _).prodCongr (unitEquiv K)).trans (pointEquiv J)

lemma pointSeries_eq {J : IntIdeal K} (I : RelIdeals J)
    (s : ℂ) (p : ℝ × logSpace K) (q : unitLattice K × torsion K) :
    pointSeries J s p (orbitEquiv J (I,q)) = unitSum I s p q.1 := by
  change orbitKernel (liftJ J) s (algebraMap (𝓞 K) K (orbitGen I * (unitEquiv K q).val)) p = _
  rw [map_mul,orbitKernel,archTerm_unit]
  rfl

lemma orbitSeries_sum (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :
    HasSum (fun q : RelIdeals J × (unitLattice K × torsion K) =>
      unitSum q.1 s p q.2.1) (logTheta J s p) := by
  have h := (orbitEquiv J).hasSum_iff.mpr (pointSeries_sum J s p)
  refine h.congr_fun fun q => ?_
  exact (pointSeries_eq q.1 s p q.2).symm

lemma perSum_eq {J : IntIdeal K} (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) :
    (∑' q : unitLattice K × torsion K, unitSum I s p q.1) = perSum I s p := by
  letI := Fintype.ofFinite (torsion K)
  have h := (orbitSeries_sum J s p).summable.prod_factor I
  rw [h.tsum_prod]
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,tsum_mul_left,
    perSum,torsionOrder,Nat.card_eq_fintype_card]

lemma perSum_has (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :
    HasSum (fun I : RelIdeals J => perSum I s p) (logTheta J s p) := by
  have h := orbitSeries_sum J s p
  have hh := h.summable.prod.hasSum
  rw [← h.summable.tsum_prod,h.tsum_eq] at hh
  exact hh.congr_fun fun I => (perSum_eq I s p).symm

end
end Fermat519.Mixed
