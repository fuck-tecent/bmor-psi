import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Basic

open MeasureTheory

-- Statement source: OpenAI, NavierStokesAndEuler, FourierAlias.lean L147
-- (f9e8bc5b38b6e212696e8a30e3e91517af887bbd). Independent proof using Fubini.

private theorem mean_translate_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Function.Periodic f 1) (s : ℝ) :
    (∫ x in (0:ℝ)..1, f (x+s)) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq s 0

theorem Conjectures.Millennium.CharacteristicTotalMean : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let periodic := fun g : P → E => ∀ Y : P, ∀ k : ℤ × ℤ, g (Y+((k.1:ℝ),(k.2:ℝ))) = g Y
    let mean := fun g : P → E => ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, g (x,y)
    let Z := ℝ × P
    let slice := fun (g : Z → E) (u : ℝ) => mean (fun Y => g (u,Y))
    let total := fun (M : ℝ) (v : P) (g : Z → E) (z : Z) =>
      ∫ t : ℝ, g (z + (t,(M*t) • v))
    ∀ a b M : ℝ, ∀ v : P, ∀ g : Z → E, a ≤ b → Continuous g → (∀ u : ℝ, periodic (fun Y => g (u,Y))) → Function.support g ⊆ Prod.fst ⁻¹' (Set.Icc a b) → ∀ u : ℝ,
      slice (total M v g) u = ∫ r in a..b, slice g r) := by
  intro E _ _
  dsimp only
  intro a b M v g hab hg hp hs u
  let F : ℝ → ℝ → ℝ → E := fun y r x => g (r,(x,y)+(M*(r-u)) • v)
  have hI (x y : ℝ) : (∫ t : ℝ, g ((u,(x,y)) + (t,(M*t) • v))) =
      ∫ r in a..b, F y r x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    have hx : ∀ r ∉ Set.Icc a b, F y r x = 0 := by
      intro r hr
      by_contra h
      exact hr (hs (show (r, (x,y)+(M*(r-u)) • v) ∈ Function.support g from h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hx]
    rw [← integral_add_left_eq_self u (μ := volume) (f := fun r => F y r x)]
    simp [F, Prod.mk_add_mk]
  simp_rw [hI]
  have swap (y : ℝ) :
      (∫ x in (0:ℝ)..1, ∫ r in a..b, F y r x) =
      ∫ r in a..b, ∫ x in (0:ℝ)..1, F y r x := by
    apply intervalIntegral_intervalIntegral_swap
    have h : Continuous (Function.uncurry (fun x r => F y r x)) := by
      unfold Function.uncurry F
      fun_prop
    exact (h.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [swap]
  have hi : IntegrableOn (Function.uncurry (fun y r => ∫ x in (0:ℝ)..1, F y r x))
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b) := by
    have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) := by
      unfold F
      fun_prop
    have h : IntegrableOn (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2)
        ((Set.uIoc 0 1 ×ˢ Set.uIoc a b) ×ˢ Set.Ioc 0 1) :=
      (hc.continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact h.integral_prod_left
  rw [intervalIntegral_intervalIntegral_swap hi]
  congr 1
  funext r
  let c := (M*(r-u)) • v
  have hX (y : ℝ) : (∫ x in (0:ℝ)..1, F y r x) =
      ∫ x in (0:ℝ)..1, g (r,(x,y+c.2)) := by
    refine mean_translate_aux (fun x => g (r,(x,y+c.2))) ?_ c.1
    intro x
    simpa [Prod.mk_add_mk] using hp r (x,y+c.2) (1,0)
  simp_rw [hX]
  refine mean_translate_aux (fun y => ∫ x in (0:ℝ)..1, g (r,(x,y))) ?_ c.2
  intro y
  change (∫ x in (0:ℝ)..1, g (r,(x,y+1))) = ∫ x in (0:ℝ)..1, g (r,(x,y))
  apply intervalIntegral.integral_congr
  intro x _
  simpa [Prod.mk_add_mk] using hp r (x,y) (0,1)
