import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests

section

namespace OddLogChowla

open MeasureTheory Set Filter Function Matrix

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : StationaryIntAction X μ}

/-- A lower-field cocycle descends to a strict measurable cocycle on the
standard Borel base with its actual stationary pushforward measure. -/
theorem StrictFactorCocycle.descend {G : Type*} [Group G] [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableEq G] [MeasurableMul₂ G] (C : StrictFactorCocycle T m G) (hm : m ≤ mX)
    (hT : ∀ k, @Measurable X X m m (T.shift k)) :
    ∃ D : StrictFactorCocycle (T.codedBase hm hT) (inferInstance : MeasurableSpace LawSignal) G,
      ∀ k, C.val k =ᵐ[μ] D.val k ∘ T.factorCode m := by
  let π := T.factorCode m
  let η := μ.map π
  let S := T.codedBase hm hT
  have hp : Measurable π := (T.measurable_factorCode hT).mono hm le_rfl
  choose a ha he using fun k => T.exists_factorCode_version hm (C.measurable k)
  have hlaw (k l : ℤ) : ∀ᵐ y ∂η, a (k+l) y = a l (S.shift k y) * a k y := by
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (ha _) (((ha _).comp (S.preserves _).measurable).mul (ha _)))).mpr
    filter_upwards [he (k+l),he k,(T.preserves k).quasiMeasurePreserving.ae_eq_comp (he l)] with x h₁ h₂ h₃
    change C.val (k+l) x = a (k+l) (π x) at h₁
    change C.val k x = a k (π x) at h₂
    change C.val l (T.shift k x) = a l (π (T.shift k x)) at h₃
    change a (k+l) (π x) = a l (lawSignalShift k (π x)) * a k (π x)
    rw [←T.factorCode_shift k x,←h₃,←h₂,←h₁,C.add]
  obtain ⟨D,hD⟩ := exists_strict_factorCocycle S (fun k => (S.preserves k).measurable) a ha hlaw
  refine ⟨D,fun k => (he k).trans ?_⟩
  exact (ae_of_ae_map hp.aemeasurable (hD k)).mono fun _ h => h.symm

/-- The compact unitary group used by the frame coordinates is standard
Borel with the same measurable structure as its matrix entries. -/
theorem finiteUnitary_standardBorel (n : ℕ) : StandardBorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  let : StandardBorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℂ))
  let : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  exact (isClosed_unitary (R := Matrix (Fin n) (Fin n) ℂ)).measurableSet.standardBorel

theorem FiniteFactorFrame.exists_coded_coordinates {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    {n : ℕ} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    ∃ D : StrictFactorCocycle (T.codedBase hm hT) (inferInstance : MeasurableSpace LawSignal)
        (Matrix.unitaryGroup (Fin n) ℂ),
      ∀ k, ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (D.val k (T.factorCode m x)).val.mulVec (B.coordinates x) := by
  let : StandardBorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_standardBorel n
  let : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := finiteMatrix_secondCountable n
  let : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨C,hC⟩ := B.exists_unitary_coordinates T hT hM
  obtain ⟨D,hD⟩ := C.descend hm hT
  refine ⟨D,fun k => ?_⟩
  filter_upwards [hC k,hD k] with x hx hd
  exact hx.trans (congrArg (fun g : Matrix.unitaryGroup (Fin n) ℂ => g.val.mulVec (B.coordinates x)) hd)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Function Matrix
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X Y V G : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [mV : MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Equality of conditional distributions as whole probability laws. -/
theorem condDistrib_comp_eq_law {u : X → V} {π : X → Y} (hu : Measurable u) (hπ : Measurable π) :
    ∀ᵐ x ∂μ, condDistrib u π μ (π x) = (condExpKernel μ (mY.comap π) x).map u := by
  let (x : X) : IsProbabilityMeasure (condDistrib u π μ (π x)) := inferInstance
  let (x : X) : IsProbabilityMeasure ((condExpKernel μ (mY.comap π) x).map u) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  apply ae_eq_probability_laws (fun x => condDistrib u π μ (π x)) (fun x => (condExpKernel μ (mY.comap π) x).map u)
  intro s hs
  filter_upwards [condDistrib_apply_ae_eq_condExpKernel_map (μ := μ) hu hπ hs] with x hx
  simpa only [Kernel.map_apply _ hu] using hx

/-- Equivariance is an identity on the standard base itself, for the actual
disintegration of the joint law of the base and the observation. -/
theorem StationaryIntAction.condDistrib_shift [MeasurableSpace G] [MeasurableEq G]
    (T : StationaryIntAction X μ) {π : X → Y} (hp : Measurable π) {u : X → V} (hu : Measurable u)
    (S : ℤ → Y → Y) (hS : ∀ k, Measurable (S k)) (hπ : ∀ k x, π (T.shift k x) = S k (π x))
    (a : ℤ → Y → G) (ha : ∀ k, Measurable (a k)) (act : G → V → V)
    (hact : Measurable (uncurry act)) (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = act (a k (π x)) (u x))
    (k : ℤ) : ∀ᵐ y ∂μ.map π, condDistrib u π μ (S k y) = (condDistrib u π μ y).map (act (a k y)) := by
  let Q := condDistrib u π μ
  have hfixed (g : G) : Measurable (act g) := hact.comp measurable_prodMk_left
  have hp' : Measurable[mY.comap π] π := Measurable.of_comap_le le_rfl
  have hb (j : ℤ) : @Measurable X X (mY.comap π) (mY.comap π) (T.shift j) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨S j ⁻¹' s,hS j hs,by ext x; simp [hπ]⟩
  have ha' (j : ℤ) : Measurable[mY.comap π] (a j ∘ π) := (ha j).comp hp'
  have hv := T.conditionalLaw_shift hp.comap_le hb hu act hfixed ha' he k
  have hQ := condDistrib_comp_eq_law (μ := μ) hu hp
  have hx : ∀ᵐ x ∂μ, Q (S k (π x)) = (Q (π x)).map (act (a k (π x))) := by
    filter_upwards [hv,hQ,(T.preserves k).quasiMeasurePreserving.ae hQ] with x hvx h₀ h₁
    rw [←hπ,h₁,h₀]
    exact hvx
  let (y : Y) : IsProbabilityMeasure (Q (S k y)) := inferInstance
  let (y : Y) : IsProbabilityMeasure ((Q y).map (act (a k y))) :=
    (Measure.isProbabilityMeasure_map_iff (hfixed _).aemeasurable).mpr inferInstance
  apply ae_eq_probability_laws (fun y => Q (S k y)) (fun y => (Q y).map (act (a k y)))
  intro s hs
  have hab : Measurable (fun z : Y × V => act (a k z.1) z.2) :=
    hact.comp (((ha k).comp measurable_fst).prodMk measurable_snd)
  have hmeas : Measurable (fun y => (Q y).map (act (a k y)) s) := by
    simp only [Measure.map_apply (hfixed _) hs]
    exact Kernel.measurable_kernel_prodMk_left (κ := Q) (hab hs)
  apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun ((Q.measurable_coe hs).comp (hS k)) hmeas)).mpr
  exact hx.mono fun x h => congrArg (fun ν : Measure V => ν s) h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function Matrix TopologicalSpace
open scoped ProbabilityTheory MeasureTheory

noncomputable section

/-- Change fiber coordinates in a genuine disintegration, with the same
base and the pushforward laws in the fibers. -/
theorem compProd_map_fiber {Y V W : Type*} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace W]
    (η : Measure Y) [SFinite η] (Q : Kernel Y V) [IsSFiniteKernel Q] (R : Kernel Y W) [IsSFiniteKernel R]
    {f : Y × V → W} (hf : Measurable f) (he : ∀ᵐ y ∂η, (Q y).map (fun v => f (y,v)) = R y) :
    (η ⊗ₘ Q).map (fun z : Y × V => (z.1,f z)) = η ⊗ₘ R := by
  ext s hs
  have h := measurable_fst.prodMk hf
  rw [Measure.map_apply h hs,Measure.compProd_apply (h hs),Measure.compProd_apply hs]
  apply lintegral_congr_ae
  filter_upwards [he] with y hy
  have hf' : Measurable (fun v => f (y,v)) := hf.comp measurable_prodMk_left
  rw [←hy,Measure.map_apply hf' (measurable_prodMk_left hs)]
  rfl

variable {Y : Type*} [mY : MeasurableSpace Y] {η : Measure Y} {T : StationaryIntAction Y η}
  {G V : Type*} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace V] [CompactSpace V] [MeasurableSpace V]
  [BorelSpace V] [MulAction G V] [ContinuousSMul G V]

/-- The reference law is stabilized by the gauge-transformed cocycle, and
the true joint measure becomes a product in the new coordinates. -/
theorem exists_product_kernel_gauge [Nonempty V] [IsProbabilityMeasure η] (hT : Ergodic (T.shift 1) η)
    (C : StrictFactorCocycle T mY G) (Q : Kernel Y V) [IsMarkovKernel Q]
    (hQ : ∀ k, ∀ᵐ y ∂η, Q (T.shift k y) = (Q y).map (fun v : V => C.val k y • v)) :
    ∃ ν : ProbabilityMeasure V, ∃ b : Y → G, Measurable b ∧
      (∀ᵐ y ∂η, Q y = ν.toMeasure.map (fun v : V => b y • v)) ∧
      ((η ⊗ₘ Q).map (fun z : Y × V => (z.1,(b z.1)⁻¹ • z.2)) = η.prod ν.toMeasure) ∧
      ∀ k, ∀ᵐ y ∂η, ν.toMeasure.map (fun v : V => ((b (T.shift k y))⁻¹ * C.val k y * b y) • v) = ν.toMeasure := by
  obtain ⟨ν,b,hb,hg⟩ := exists_ergodic_kernel_gauge (G := G) hT Q ((hQ 1).mono fun y hy => ⟨C.val 1 y,hy⟩)
  have hM (g : G) : Measurable (fun w : V => g • w) := (continuous_const_smul g).measurable
  have undo (y : Y) (h : Q y = ν.toMeasure.map (fun v : V => b y • v)) :
      (Q y).map (fun v : V => (b y)⁻¹ • v) = ν.toMeasure := by
    rw [h,Measure.map_map (hM _) (hM _)]
    rw [show (fun v : V => (b y)⁻¹ • v) ∘ (fun v : V => b y • v) = id from funext fun v => inv_smul_smul _ _,Measure.map_id]
  refine ⟨ν,b,hb,hg,?_,?_⟩
  · rw [←Measure.compProd_const]
    exact compProd_map_fiber η Q (Kernel.const Y ν.toMeasure) ((hb.comp measurable_fst).inv.smul measurable_snd)
      (hg.mono undo)
  · intro k
    filter_upwards [hQ k,hg,(T.preserves k).quasiMeasurePreserving.ae hg] with y hy h₀ h₁
    have h := undo _ h₁
    rw [hy,h₀,Measure.map_map (hM _) (hM _),Measure.map_map ((hM _).comp (hM _)) (hM _)] at h
    simpa only [Function.comp_def,mul_smul] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function

noncomputable section

variable {Y G : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y] {η : Measure Y} [SFinite η]
  {T : StationaryIntAction Y η} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- The true group skew lift preserves base measure times left Haar. -/
def StrictFactorCocycle.groupLift (C : StrictFactorCocycle T mY G) (ν : Measure G) [SFinite ν]
    [Measure.IsMulLeftInvariant ν] : StationaryIntAction (Y × G) (η.prod ν) where
  shift k z := (T.shift k z.1,C.val k z.1 * z.2)
  shift_zero z := by simp [T.shift_zero,C.zero]
  shift_add a b z := by
    change (T.shift (a+b) z.1, C.val (a+b) z.1 * z.2) = _
    rw [T.shift_add,add_comm a b,C.add,mul_assoc]
  preserves k := by
    have hf : Measurable (fun z : Y × G => C.val k z.1 * z.2) :=
      ((C.measurable k).comp measurable_fst).mul measurable_snd
    have hshear : MeasurePreserving (fun z : Y × G => (z.1,C.val k z.1 * z.2)) (η.prod ν) (η.prod ν) := by
      refine ⟨measurable_fst.prodMk hf,?_⟩
      rw [←Measure.compProd_const]
      exact compProd_map_fiber η (Kernel.const Y ν) (Kernel.const Y ν) hf
        (ae_of_all _ fun y => map_mul_left_eq_self ν (C.val k y))
    exact ((T.preserves k).prod (MeasurePreserving.id ν)).comp hshear

omit [SFinite η] in
/-- A coordinate change on the lower field conjugates a strict cocycle at
every signed time. -/
def StrictFactorCocycle.gauge [MeasurableInv G] (C : StrictFactorCocycle T m G)
    (hT : ∀ k, @Measurable Y Y m m (T.shift k)) (b : Y → G) (hb : Measurable[m] b) :
    StrictFactorCocycle T m G where
  val k y := (b (T.shift k y))⁻¹ * C.val k y * b y
  measurable k := (((hb.comp (hT k)).inv.mul (C.measurable k)).mul hb)
  add k l y := by
    rw [C.add,add_comm k l,T.shift_add]
    group

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

def fiberRight (g : G) (z : Y × G) := (z.1,z.2*g)

theorem measurePreserving_fiberRight (g : G) : MeasurePreserving (fiberRight (Y := Y) g)
    (η.prod (compactHaarProbability G)) (η.prod (compactHaarProbability G)) :=
  (MeasurePreserving.id η).prod (measurePreserving_mul_right _ g)

/-- A phase eigenfunction on an ergodic compact group extension transforms
under fiberwise right translations by a measurable character. The almost
sure identity is asserted separately for each group element. -/
theorem exists_right_eigencharacter (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (f : Y × G → Circle) (hf : Measurable f) (eigenvalue : Circle)
    (he : ∀ᵐ z ∂η.prod (compactHaarProbability G), f ((C.groupLift (compactHaarProbability G)).shift 1 z) = eigenvalue * f z) :
    ∃ χ : G →* Circle, Measurable χ ∧ ∀ g, ∀ᵐ z ∂η.prod (compactHaarProbability G), f (fiberRight g z) = χ g * f z := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  let ratio (a : G × (Y × G)) := f (fiberRight a.1 a.2) / f a.2
  have hm : Measurable ratio := (hf.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).mul measurable_fst))).div (hf.comp measurable_snd)
  have hc (g : G) : ∃ a : Circle, ∀ᵐ z ∂γ, ratio (g,z) = a := by
    apply hE.ae_eq_const_of_ae_eq_comp₀ (hm.comp measurable_prodMk_left).nullMeasurable
    filter_upwards [he,(measurePreserving_fiberRight (η := η) g).quasiMeasurePreserving.ae he] with z hz hg
    change f (fiberRight g (E.shift 1 z)) / f (E.shift 1 z) = f (fiberRight g z) / f z
    have hcomm : fiberRight g (E.shift 1 z) = E.shift 1 (fiberRight g z) := Prod.ext rfl (mul_assoc _ _ _)
    rw [hcomm,hg,hz]
    exact mul_div_mul_left_eq_div _ _ _
  choose χ hχ using hc
  have hval (g : G) : ∀ᵐ z ∂γ, f (fiberRight g z) = χ g * f z :=
    (hχ g).mono fun _ hx => div_eq_iff_eq_mul.mp hx
  have hmχ : Measurable χ := by
    have hm' : Measurable (fun g : G => ∫ z, (ratio (g,z) : ℂ) ∂γ) :=
      (measurable_subtype_coe.comp hm).stronglyMeasurable.integral_prod_right'.measurable
    have hi : (fun g : G => ∫ z, (ratio (g,z) : ℂ) ∂γ) = fun g => (χ g : ℂ) := by
      funext g
      rw [integral_congr_ae (g := fun _ => (χ g : ℂ)) ((hχ g).mono fun _ h => congrArg ((↑) : Circle → ℂ) h)]
      simp
    rw [hi] at hm'
    exact hm'.subtype_mk
  have hmul (g h : G) : χ (g*h) = χ g * χ h := by
    obtain ⟨z,hgh,hg,hh⟩ := ((hval (g*h)).and ((hval g).and
      ((measurePreserving_fiberRight (η := η) g).quasiMeasurePreserving.ae (hval h)))).exists
    have heq : fiberRight (g*h) z = fiberRight h (fiberRight g z) := Prod.ext rfl (mul_assoc _ _ _).symm
    apply mul_right_cancel (b := f z)
    rw [←hgh,heq,hh,hg]
    ac_rfl
  have hone : χ 1 = 1 := by
    have h := hmul 1 1
    rw [one_mul] at h
    exact mul_right_cancel (b := χ 1) (by simpa using h.symm : χ 1 * χ 1 = 1 * χ 1)
  exact ⟨{ toFun := χ, map_one' := hone, map_mul' := hmul },hmχ,hval⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

/-- Separate almost-everywhere invariance for all right translations forces a
jointly measurable fiber observable to descend to Y. Fubini and Haar
invariance allow evaluation at a single common point of the fiber. -/
theorem exists_base_of_right_invariant {V : Type*} [MeasurableSpace V] [MeasurableEq V]
    (f : Y × G → V) (hf : Measurable f)
    (he : ∀ g, ∀ᵐ z ∂η.prod (compactHaarProbability G), f (fiberRight g z) = f z) :
    ∃ a : Y → V, Measurable a ∧ ∀ᵐ z ∂η.prod (compactHaarProbability G), f z = a z.1 := by
  let H := compactHaarProbability G
  let γ := η.prod H
  have h₁ : ∀ᵐ z ∂γ, ∀ᵐ g ∂H, f (fiberRight g z) = f z := by
    apply (Measure.ae_ae_comm (μ := H) (ν := γ) (p := fun g z => f (fiberRight g z) = f z) (measurableSet_eq_fun
      (hf.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).mul measurable_fst))) (hf.comp measurable_snd))).mp
    exact ae_of_all _ he
  have h₂ : ∀ᵐ z ∂γ, ∀ᵐ t ∂H, f (z.1,t) = f z := by
    filter_upwards [h₁] with z hz
    have hL := measurePreserving_mul_left H z.2
    rw [←hL.map_eq]
    exact (ae_map_iff hL.measurable.aemeasurable (measurableSet_eq_fun (hf.comp measurable_prodMk_left) measurable_const)).mpr hz
  have h₃ := (Measure.ae_ae_comm (μ := γ) (ν := H) (p := fun z t => f (z.1,t) = f z)
    (measurableSet_eq_fun (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) (hf.comp measurable_fst))).mp h₂
  obtain ⟨t,ht⟩ := h₃.exists
  exact ⟨fun y => f (y,t),hf.comp measurable_prodMk_right,ht.mono fun _ h => h.symm⟩

/-- A phase eigenfunction on an ergodic group extension separates as a
measurable base phase times one fiber character. This makes the left and
right translation rules agree, even for a noncommutative group. -/
theorem eigenfunction_fiber_factor (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (f : Y × G → Circle) (hf : Measurable f) (eigenvalue : Circle)
    (he : ∀ᵐ z ∂η.prod (compactHaarProbability G), f ((C.groupLift (compactHaarProbability G)).shift 1 z) = eigenvalue * f z) :
    ∃ (χ : G →* Circle) (a : Y → Circle), Measurable χ ∧ Measurable a ∧
      (∀ᵐ z ∂η.prod (compactHaarProbability G), f z = a z.1 * χ z.2) ∧
      ∀ g, ∀ᵐ z ∂η.prod (compactHaarProbability G), f (z.1,g*z.2) = χ g * f z := by
  let γ := η.prod (compactHaarProbability G)
  obtain ⟨χ,hχ,hr⟩ := exists_right_eigencharacter S C hE f hf eigenvalue he
  let F (z : Y × G) := f z / χ z.2
  have hm : Measurable F := hf.div (hχ.comp measurable_snd)
  have hF (g : G) : ∀ᵐ z ∂γ, F (fiberRight g z) = F z := by
    filter_upwards [hr g] with z hz
    change f (fiberRight g z) / χ (z.2*g) = f z / χ z.2
    rw [hz,map_mul,mul_comm (χ z.2) (χ g),mul_div_mul_left_eq_div]
  obtain ⟨a,ha,hbase⟩ := exists_base_of_right_invariant F hm hF
  have hfac : ∀ᵐ z ∂γ, f z = a z.1 * χ z.2 := hbase.mono fun _ h => div_eq_iff_eq_mul.mp h
  refine ⟨χ,a,hχ,ha,hfac,fun g => ?_⟩
  have hl : MeasurePreserving (fun z : Y × G => (z.1,g*z.2)) γ γ :=
    (MeasurePreserving.id η).prod (measurePreserving_mul_left _ g)
  filter_upwards [hl.quasiMeasurePreserving.ae hfac,hfac] with z h₁ h₂
  change f (z.1,g*z.2) = a z.1 * χ (g*z.2) at h₁
  rw [h₁,h₂,map_mul]
  ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

noncomputable section

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A Borel character of a compact metrizable group is continuous. Use a
support point of its Haar pushforward and Steinhaus on the inverse image
of a small neighborhood of that point. -/
theorem continuous_compact_character (χ : G →* Circle) (hχ : Measurable χ) : Continuous χ := by
  let H := compactHaarProbability G
  let ν := H.map χ
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hχ.aemeasurable).mpr inferInstance
  obtain ⟨v,hv⟩ := ν.nonempty_support (NeZero.ne ν)
  apply continuous_of_tendsto_nhds_one χ
  intro U hU
  have hn : (fun z : Circle × Circle => z.1/z.2) ⁻¹' U ∈ 𝓝 (v,v) :=
    (continuous_div' (G := Circle)).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨a,b,ha,hva,hb,hvb,hsub⟩ := mem_nhds_prod_iff'.mp hn
  let s := χ ⁻¹' (a ∩ b)
  have hs : MeasurableSet s := hχ (ha.inter hb).measurableSet
  have hpos : 0 < H s := by
    have h := (Measure.mem_support_iff_forall v).mp hv _ ((ha.inter hb).mem_nhds ⟨hva,hvb⟩)
    rwa [show ν = H.map χ from rfl,Measure.map_apply hχ (ha.inter hb).measurableSet] at h
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top H s hs hpos (measure_ne_top _ _))
  rintro _ ⟨g,hg,k,hk,rfl⟩
  change χ (g/k) ∈ U
  rw [map_div]
  have hg' : χ g ∈ a ∧ χ g ∈ b := hg
  have hk' : χ k ∈ a ∧ χ k ∈ b := hk
  exact @hsub (χ g,χ k) ⟨hg'.1,hk'.2⟩

variable {Y : Type*} [mY : MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- The diagonal left group action fixes the phase difference of every
eigenfunction on two independent copies of an ergodic group extension. -/
theorem eigenfunction_pair_left_invariant (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (f : Y × G → Circle) (hf : Measurable f) (eigenvalue : Circle)
    (he : ∀ᵐ z ∂η.prod (compactHaarProbability G), f ((C.groupLift (compactHaarProbability G)).shift 1 z) = eigenvalue * f z)
    (g : G) :
    let γ := η.prod (compactHaarProbability G)
    ∀ᵐ z ∂γ.prod γ, f (z.1.1,g*z.1.2) / f (z.2.1,g*z.2.2) = f z.1 / f z.2 := by
  let γ := η.prod (compactHaarProbability G)
  obtain ⟨χ,_,_,_,_,hl⟩ := eigenfunction_fiber_factor S C hE f hf eigenvalue he
  filter_upwards [(measurePreserving_fst (μ := γ) (ν := γ)).quasiMeasurePreserving.ae (hl g),
    (measurePreserving_snd (μ := γ) (ν := γ)).quasiMeasurePreserving.ae (hl g)] with z h₁ h₂
  rw [h₁,h₂,mul_div_mul_left_eq_div]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

/-- Each eigenspace of an ergodic Koopman operator has at most one complex
dimension. Two phase representatives with the same eigenvalue have constant ratio. -/
theorem ergodic_eigenline {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) {c : ℂ} {u v : Lp ℂ 2 μ}
    (hn : u ≠ 0) (hu : pullComplex (T.preserves 1) u = c • u) (hv : pullComplex (T.preserves 1) v = c • v) :
    ∃ κ : ℂ, v = κ • u := by
  by_cases hzero : v = 0
  · exact ⟨0,by simp [hzero]⟩
  obtain ⟨a,r,f,ha,hr,hf,hu',hf'⟩ := koopman_eigenvector_phase T hE u hn c hu
  obtain ⟨b,s,g,hb,_,hg,hv',hg'⟩ := koopman_eigenvector_phase T hE v hzero c hv
  have hab : b = a := Circle.ext (hb.trans ha.symm)
  subst b
  let w (x : X) := g x / f x
  have hw : Measurable w := hg.div hf
  have hi : w ∘ T.shift 1 =ᵐ[μ] w := by
    filter_upwards [hg',hf'] with x hx hy
    change g (T.shift 1 x) / f (T.shift 1 x) = g x / f x
    rw [hx,hy,mul_div_mul_left_eq_div]
  obtain ⟨z,hz⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hw.nullMeasurable hi
  let κ : ℂ := (s:ℂ) / (r:ℂ) * (z:ℂ)
  refine ⟨κ,Lp.ext ?_⟩
  filter_upwards [hu',hv',hz,Lp.coeFn_smul κ u] with x h₁ h₂ h₃ h₄
  change g x / f x = z at h₃
  change (κ • u) x = κ * u x at h₄
  rw [h₄,h₁,h₂,div_eq_iff_eq_mul.mp h₃,Circle.coe_mul]
  dsimp [κ]
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']

variable {Y G : Type*} [mY : MeasurableSpace Y] [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

def fiberLeft (g : G) (z : Y × G) := (z.1,g*z.2)

theorem measurePreserving_fiberLeft (g : G) : MeasurePreserving (fiberLeft (Y := Y) g)
    (η.prod (compactHaarProbability G)) (η.prod (compactHaarProbability G)) :=
  (MeasurePreserving.id η).prod (measurePreserving_mul_left _ g)

/-- Even without commuting with time on the whole extension, left
translation scales every individual temporal eigenvector by a phase. -/
theorem fiberLeft_on_eigenvector (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (g : G) (c : ℂ) (v : Lp ℂ 2 (η.prod (compactHaarProbability G)))
    (hv : pullComplex ((C.groupLift (compactHaarProbability G)).preserves 1) v = c • v) :
    ∃ a : Circle, pullComplex (measurePreserving_fiberLeft (η := η) g) v = (a:ℂ) • v := by
  let E := C.groupLift (compactHaarProbability G)
  let γ := η.prod (compactHaarProbability G)
  let L := measurePreserving_fiberLeft (η := η) g
  by_cases hzero : v = 0
  · exact ⟨1,by simp [hzero]⟩
  obtain ⟨a,r,u,_,_,hu,hv',he⟩ := koopman_eigenvector_phase E hE v hzero c hv
  obtain ⟨χ,_,_,_,_,hl⟩ := eigenfunction_fiber_factor S C hE u hu a he
  refine ⟨χ g,Lp.ext ?_⟩
  filter_upwards [pullComplex_apply L v,L.quasiMeasurePreserving.ae hv',hv',hl g,Lp.coeFn_smul (χ g : ℂ) v]
    with z h₁ h₂ h₃ h₄ h₅
  change v (fiberLeft g z) = (r : ℂ) * (u (fiberLeft g z) : ℂ) at h₂
  change u (fiberLeft g z) = χ g * u z at h₄
  change ((χ g : ℂ) • v) z = (χ g : ℂ) * v z at h₅
  change (pullComplex L v) z = v (fiberLeft g z) at h₁
  rw [h₁,h₂,h₄,Circle.coe_mul,h₅,h₃]
  ring

end

end OddLogChowla

end
