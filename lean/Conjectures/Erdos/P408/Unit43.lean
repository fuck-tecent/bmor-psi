import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit42
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.UniformSpace.Uniformizable

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
theorem normBound_sum_projected_contexts_sparseRows'
    {α Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (keep : α → Prop)
    (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j a, (Finset.univ.filter (fun ω => keep a ∧ bad j a ω)).card ≤ B)
    (hzero : ∀ j a ω, keep a → ¬ bad j a ω → ∀ b, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      (∑ j, Real.sqrt ((R j * ((B : ℝ) / (Fintype.card Ω : ℝ))) * C j)) := by
  classical
  let K' : κ → Ω → α → α → ℝ := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' : κ → α → Ω → Prop := fun j a ω => keep a ∧ bad j a ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω (t.filter keep)
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω (s.filter keep)
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le
  have hbadConverted : ∀ j a,
      (@Finset.filter Ω (fun ω => bad' j a ω)
        (fun ω => Classical.propDecidable (bad' j a ω)) Finset.univ).card ≤ B := by
    intro j a
    have hf : (@Finset.filter Ω (fun ω => bad' j a ω)
        (fun ω => Classical.propDecidable (bad' j a ω)) Finset.univ) =
        Finset.univ.filter (fun ω => keep a ∧ bad j a ω) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j a
  have hzero' : ∀ j a ω, ¬ bad' j a ω → ∀ b, K' j ω a b = 0 := by
    intro j a ω hnot b
    by_cases ha : keep a
    · have hnb : ¬ bad j a ω := fun h => hnot (show keep a ∧ bad j a ω from ⟨ha, h⟩)
      by_cases hb : keep b
      · simp [K', ha, hb, hzero j a ω ha hnb b]
      · simp [K', ha, hb]
    · simp [K', ha]
  simpa [K'] using normBound_sum_contexts_sparseRows mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'
theorem normBound_sum_projected_contexts_sparseCols'
    {α Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (keep : α → Prop)
    (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j b, (Finset.univ.filter (fun ω => keep b ∧ bad j b ω)).card ≤ B)
    (hzero : ∀ j b ω, keep b → ¬ bad j b ω → ∀ a, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      (∑ j, Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ))))) := by
  classical
  let K' : κ → Ω → α → α → ℝ := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' : κ → α → Ω → Prop := fun j b ω => keep b ∧ bad j b ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω (t.filter keep)
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω (s.filter keep)
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le
  have hbadConverted : ∀ j b,
      (@Finset.filter Ω (fun ω => bad' j b ω)
        (fun ω => Classical.propDecidable (bad' j b ω)) Finset.univ).card ≤ B := by
    intro j b
    have hf : (@Finset.filter Ω (fun ω => bad' j b ω)
        (fun ω => Classical.propDecidable (bad' j b ω)) Finset.univ) =
        Finset.univ.filter (fun ω => keep b ∧ bad j b ω) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j b
  have hzero' : ∀ j b ω, ¬ bad' j b ω → ∀ a, K' j ω a b = 0 := by
    intro j b ω hnot a
    by_cases hb : keep b
    · have hnb : ¬ bad j b ω := fun h => hnot (show keep b ∧ bad j b ω from ⟨hb, h⟩)
      by_cases ha : keep a
      · simp [K', ha, hb, hzero j b ω hb hnb a]
      · simp [K', ha, hb]
    · simp [K', hb]
  simpa [K'] using normBound_sum_contexts_sparseCols mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'
theorem promotionContextKernel_nonneg {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ promotionContextKernel A r theta i ctx O s t := by
  unfold promotionContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro c _
    dsimp only
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
theorem storeOnlyContextKernel_nonneg {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ storeOnlyContextKernel A r theta i ctx O s t := by
  unfold storeOnlyContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro c _
    dsimp only
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
theorem promotionOmissionAverage_projectedNormBound'
    {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (keep : P.MemoryState (J + F.ell) → Prop)
    (mass w : P.MemoryState (J + F.ell) → ℝ)
    (R C : EdgeTransferContext A → ℝ) (B : ℕ)
    (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s)
    (hD : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))
    (hR : ∀ ctx, 0 ≤ R ctx) (hC : ∀ ctx, 0 ≤ C ctx)
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, promotionContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * promotionContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx s,
      (Finset.univ.filter (fun O => keep s ∧ promotionContextBadOmission A i ctx s O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt ((R ctx * ((B : ℝ) /
          (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))) * C ctx)) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    promotionContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx s O => promotionContextBadOmission A i ctx s O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact promotionContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx s,
      (Finset.univ.filter (fun O : Ω => keep s ∧ bad ctx s O)).card ≤ B := by
    intro ctx s
    simpa [bad] using hbad ctx s
  have hzero' : ∀ ctx s O, keep s → ¬ bad ctx s O → ∀ t, K ctx O s t = 0 := by
    intro ctx s O _ hnot t
    exact promotionContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseRows' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [promotionOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g
theorem storeOnlyOmissionAverage_projectedNormBound'
    {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (keep : P.MemoryState (J + F.ell) → Prop)
    (mass w : P.MemoryState (J + F.ell) → ℝ)
    (R C : EdgeTransferContext A → ℝ) (B : ℕ)
    (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s)
    (hD : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))
    (hR : ∀ ctx, 0 ≤ R ctx) (hC : ∀ ctx, 0 ≤ C ctx)
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, storeOnlyContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * storeOnlyContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx t,
      (Finset.univ.filter (fun O => keep t ∧ storeOnlyContextBadOmission A i ctx t O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * (C ctx * ((B : ℝ) /
          (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))))) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    storeOnlyContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx t O => storeOnlyContextBadOmission A i ctx t O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact storeOnlyContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx t,
      (Finset.univ.filter (fun O : Ω => keep t ∧ bad ctx t O)).card ≤ B := by
    intro ctx t
    simpa [bad] using hbad ctx t
  have hzero' : ∀ ctx t O, keep t → ¬ bad ctx t O → ∀ s, K ctx O s t = 0 := by
    intro ctx t O _ hnot s
    exact storeOnlyContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseCols' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [storeOnlyOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g
theorem normBound_projected_dirty_of_sectorBounds {F: FixedData}
    {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ)
    (i : Fin n) (phi : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1)
    (mass : P.MemoryState (J + F.ell) → ℝ) (keep : P.MemoryState (J + F.ell) → Prop)
    (c₁ c₂ : ℝ) (hmass : ∀ s, 0 ≤ mass s)
    (hprom : NormBound mass
      (projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ))) c₁)
    (hstore : NormBound mass
      (projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ))) c₂) :
    NormBound mass (projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A n rho theta i .dirty phi))
      (c₁ + c₂) := by
  classical
  let K₁ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then promotionOmissionAverageKernel A rho theta i s t else 0
  let K₂ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then storeOnlyOmissionAverageKernel A rho theta i s t else 0
  have e₁ : (fun s t => ((K₁ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₁, projectKernel]
    split_ifs <;> simp
  have e₂ : (fun s t => ((K₂ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₂, projectKernel]
    split_ifs <;> simp
  apply normBound_of_two_positive_dominations mass _ K₁ K₂ c₁ c₂ hmass
  · intro s t
    simp only [K₁]
    split_ifs
    · exact promotionOmissionAverageKernel_nonneg A rho theta i s t
    · exact le_rfl
  · intro s t
    simp only [K₂]
    split_ifs
    · exact storeOnlyOmissionAverageKernel_nonneg A rho theta i s t
    · exact le_rfl
  · intro s t
    simp only [K₁, K₂, projectKernel]
    split_ifs
    · simpa [promotionOmissionAverageKernel, storeOnlyOmissionAverageKernel] using
        memoryEdgeKernel_dirty_omission_domination A rho theta i phi hphi s t
    · simp
  · rw [e₁]
    exact hprom
  · rw [e₂]
    exact hstore
theorem normBound_mono' {α: Type*} {mass: α → ℝ} {K: α → α → ℂ} {c c' : ℝ}
    (h : NormBound mass K c) (hc : c ≤ c') : NormBound mass K c' := by
  intro S T f g
  refine le_trans (h S T f g) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
end Erdos821.P3Rare
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
theorem memoryRareTask_holds (F: FixedData) (r: MemoryParameters F) :
    MemoryRareTask F r := by
  classical
  intro m C₁
  obtain ⟨Cprom, _hCprom_pos, hCprom⟩ :=
    Erdos821.P3Edge.promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    Erdos821.P3Edge.small_count_damp F.q F.q_pos F.q_lt F.ell
  have hCb_ge : 1 ≤ Erdos821.P3Edge.bigGroupConst F r m Cprom :=
    Erdos821.P3Edge.bigGroupConst_ge_one F r m Cprom
  have hCcol_ge : 1 ≤ Erdos821.P3Edge.colRevConst F m :=
    Erdos821.P3Edge.colRevConst_ge_one F m
  have hCs_ge : 1 ≤ max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := le_max_left _ _
  let CB2 : ℝ := Erdos821.P3Edge.colRevConst F m *
    Erdos821.P3Edge.bigGroupConst F r m Cprom *
    Erdos821.P3Edge.bigGroupConst F r m Cprom
  let CS2 : ℝ := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) *
    max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCB2_ge : 1 ≤ CB2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCcol_ge hCb_ge) hCb_ge
  have hCS2_ge : 1 ≤ CS2 := one_le_mul_of_one_le_of_one_le hCs_ge hCs_ge
  let Kbig : ℝ := F.C₀ * Real.log CB2
  let Ksmall : ℝ := F.C₀ * Real.log CS2
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCB2_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCS2_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J C₂ => ?_⟩
  obtain ⟨xp, hxp⟩ := promotionContextBadOmission_card_le_eventually F C₂ J m
  obtain ⟨xs, hxs⟩ := storeOnlyContextBadOmission_card_le_eventually F C₂ J m
  let xfact : ℝ := 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ)
  refine ⟨max (max 3 (Real.exp xfact)) (max xp xs), ?_⟩
  intro x hx P hP A hA hk0 hk theta i phi hphi
  have hx_base : max 3 (Real.exp xfact) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx_base
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx_base
  have hxps : max xp xs ≤ x := le_trans (le_max_right _ _) hx
  have hxp' : x ≥ xp := le_trans (le_max_left _ _) hxps
  have hxs' : x ≥ xs := le_trans (le_max_right _ _) hxps
  have hL1 : 1 < L x := Erdos821.P3Edge.one_lt_L hx3
  have hLpos : 0 < L x := lt_trans zero_lt_one hL1
  have hx1 : 1 ≤ L x := hL1.le
  have hL10 : 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ) ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => Erdos821.P3Edge.V_pos_of_adm hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => ne_of_gt (hVpos g)
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (Erdos821.P3Edge.tiltedMu_pos hx1 hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => Erdos821.P3Edge.tiltedMu_sum_le_two hx1 hP (N x) rfl hL10 g
  have hcard_big : ((Fintype.card P.BigGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.2.2.1
    have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
      rw [PrimeGroups.bigGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hcard_small : ((Fintype.card P.SmallGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.1
    have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
      rw [PrimeGroups.smallGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hbig_pow : CB2 ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    Erdos821.P3Edge.pow_groups_le_rpow CB2 (lt_of_lt_of_le zero_lt_one hCB2_ge) _
      F.C₀ (L x) Kbig F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
  have hsmall_pow : CS2 ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    Erdos821.P3Edge.pow_groups_le_rpow CS2 (lt_of_lt_of_le zero_lt_one hCS2_ge) _
      F.C₀ (L x) Ksmall F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
  let Gr : ℝ := Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  let Gc : ℝ := Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
    Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  have hGr : 1 ≤ Gr :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCb_ge) (one_le_pow₀ hCs_ge)
  have hGc : 1 ≤ Gc :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCcol_ge) (one_le_pow₀ hCb_ge))
      (one_le_pow₀ hCs_ge)
  have hGG : Gr * Gc = CB2 ^ Fintype.card P.BigGroup * CS2 ^ Fintype.card P.SmallGroup := by
    simp only [Gr, Gc, CB2, CS2, mul_pow]
    ring
  let BP : ℝ := (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ)
  have hBP : 0 < BP := by
    have : Nonempty (P.BigPermutations (J + F.ell)) := ⟨fun _ => Equiv.refl _⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have haux : ∀ (v : Fin A.patternCount) (u : P.Aux J), 0 ≤ (A.pattern v).auxMass u := by
    intro v u
    unfold Pattern.auxMass
    apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro j _
    exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le
  let a : EdgeTransferContext A → ℝ := fun ctx =>
    Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 / BP
  have ha : ∀ ctx, 0 ≤ a ctx := fun ctx =>
    div_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A ctx.1)
      (haux ctx.1 ctx.2.1)) hBP.le
  let R : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gr
  let C : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gc
  have hR : ∀ ctx, 0 ≤ R ctx := fun ctx => mul_nonneg (ha ctx) (by linarith)
  have hC : ∀ ctx, 0 ≤ C ctx := fun ctx => mul_nonneg (ha ctx) (by linarith)
  let keep : P.MemoryState (J + F.ell) → Prop := fun s => P.memorySize s ≤ memoryCutoff x
  have hm : ∀ s : P.MemoryState (J + F.ell), 0 ≤ P.memoryMass F J (N x) s := fun s =>
    Erdos821.P3Edge.memoryMass_nonneg F J (N x) hVpos htilted_nn s
  have hw : ∀ s : P.MemoryState (J + F.ell), 0 < P.memoryWeight r.v s := fun s => Erdos821.P3Edge.memoryWeight_pos r s
  let Ωc : ℝ := (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)
  have hΩ : Ωc = (omissionNumber F P J : ℝ) := by
    simp only [Ωc]
    rw [omissionChoices_card_eq_number]
  have hΩpos : 0 < Ωc := by
    rw [hΩ]
    unfold omissionNumber
    exact_mod_cast pow_pos (Nat.choose_pos (Nat.le_add_left _ _)) _
  have hprom := promotionOmissionAverage_projectedNormBound' A r theta i keep
    (P.memoryMass F J (N x)) (P.memoryWeight r.v) R C (memoryCutoff x) hm hw hΩpos hR hC
    (by
      intro ctx O s T
      have h := promotionContextKernel_rowCost_le A r theta i ctx O s T hVlo hVpos
        htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [R, a, Gr, BP]
      ring)
    (by
      intro ctx O t S
      have h := promotionContextKernel_columnCost_le A r theta i ctx O t S hVlo hVhi
        htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [C, a, Gc, BP]
      ring)
    (by
      intro ctx s
      by_cases hs : keep s
      · refine le_trans (Finset.card_le_card ?_) (hxp x hxp' P hP A hk0 hk (N x) i ctx s hs)
        intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        exact hO.2
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        refine Finset.card_eq_zero.mpr ?_
        ext O
        simp [hs])
  have hstore := storeOnlyOmissionAverage_projectedNormBound' A r theta i keep
    (P.memoryMass F J (N x)) (P.memoryWeight r.v) R C (memoryCutoff x) hm hw hΩpos hR hC
    (by
      intro ctx O s T
      have h := storeOnlyContextKernel_rowCost_le A r theta i ctx O s T hVlo hVpos
        htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [R, a, Gr, BP]
      ring)
    (by
      intro ctx O t S
      have h := storeOnlyContextKernel_columnCost_le A r theta i ctx O t S hVlo hVhi
        htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [C, a, Gc, BP]
      ring)
    (by
      intro ctx t
      by_cases ht : keep t
      · refine le_trans (Finset.card_le_card ?_) (hxs x hxs' P hP A hk0 hk (N x) i ctx t ht)
        intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        exact hO.2
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        refine Finset.card_eq_zero.mpr ?_
        ext O
        simp [ht])
  have hdirty := normBound_projected_dirty_of_sectorBounds A r.rho theta i phi hphi
    (P.memoryMass F J (N x)) keep _ _ hm hprom hstore
  let X : ℝ := Real.sqrt (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc))
  have hsqrtP : ∀ ctx, Real.sqrt ((R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx) =
      a ctx * X := by
    intro ctx
    have e : (R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx =
        (a ctx) ^ 2 * (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc)) := by
      simp only [R, C]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha ctx)]
  have hsqrtS : ∀ ctx, Real.sqrt (R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc))) =
      a ctx * X := by
    intro ctx
    have e : R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc)) =
        (a ctx) ^ 2 * (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc)) := by
      simp only [R, C]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha ctx)]
  have hsum_a : ∑ ctx, a ctx = A.patternMass := by
    rw [← Erdos821.P3Edge.sum_patternSup_eq]
    change ∑ ctx : Fin A.patternCount × P.Aux J × P.BigPermutations (J + F.ell),
        Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 / BP = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : ∀ u : P.Aux J,
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) *
          (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) =
        Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u := by
      intro u
      change BP * (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) = _
      field_simp
    simp_rw [e]
    rw [← Finset.mul_sum, Erdos821.P3Edge.auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
  have hconstP : (∑ ctx : EdgeTransferContext A,
      Real.sqrt ((R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx)) = A.patternMass * X := by
    simp_rw [hsqrtP]
    rw [← Finset.sum_mul, hsum_a]
  have hconstS : (∑ ctx : EdgeTransferContext A,
      Real.sqrt (R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc)))) = A.patternMass * X := by
    simp_rw [hsqrtS]
    rw [← Finset.sum_mul, hsum_a]
  have hGG1 : 1 ≤ Gr * Gc := one_le_mul_of_one_le_of_one_le hGr hGc
  have hsqrtGG : Real.sqrt (Gr * Gc) ≤ (L x) ^ Kbig * (L x) ^ Ksmall := by
    have h1 : Real.sqrt (Gr * Gc) ≤ Gr * Gc := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    calc Real.sqrt (Gr * Gc) ≤ Gr * Gc := h1
      _ = CB2 ^ Fintype.card P.BigGroup * CS2 ^ Fintype.card P.SmallGroup := hGG
      _ ≤ (L x) ^ Kbig * (L x) ^ Ksmall :=
        mul_le_mul hbig_pow hsmall_pow (pow_nonneg (by linarith) _)
          (Real.rpow_nonneg hLpos.le _)
  have hX : X = Real.sqrt (Gr * Gc) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
    simp only [X]
    rw [Real.sqrt_mul (by linarith)]
  have hpm0 : 0 ≤ A.patternMass := Erdos821.P3Edge.patternMass_nonneg A
  have hmain : A.patternMass * X ≤
      (L x) ^ (C₁ + Kbig + Ksmall) *
        Real.sqrt ((memoryCutoff x : ℝ) / (omissionNumber F P J : ℝ)) := by
    rw [hX, ← hΩ, Real.rpow_add hLpos, Real.rpow_add hLpos]
    have hs0 : 0 ≤ Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := Real.sqrt_nonneg _
    have hq0 : 0 ≤ Real.sqrt (Gr * Gc) := Real.sqrt_nonneg _
    calc A.patternMass * (Real.sqrt (Gr * Gc) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc))
        = (A.patternMass * Real.sqrt (Gr * Gc)) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
          ring
      _ ≤ ((L x) ^ C₁ * ((L x) ^ Kbig * (L x) ^ Ksmall)) *
            Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
          apply mul_le_mul_of_nonneg_right _ hs0
          exact mul_le_mul hA hsqrtGG hq0 (Real.rpow_nonneg hLpos.le _)
      _ = (L x) ^ C₁ * (L x) ^ Kbig * (L x) ^ Ksmall *
            Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by ring
  rw [hconstP, hconstS] at hdirty
  refine normBound_mono' hdirty ?_
  linarith
end Erdos821.P3Rare
open Erdos821.Blueprint.Graph Erdos821.S2Core in
theorem Erdos821.S2Core.MemoryRareTask_proof (F: FixedData) (r: MemoryParameters F) :
    Erdos821.S2Core.MemoryRareTask F r :=
  Erdos821.P3Rare.memoryRareTask_holds F r
open Erdos821.Blueprint.Graph in
example (F : FixedData) (r : MemoryParameters F) : Erdos821.S2Core.MemoryRareTask F r :=
  Erdos821.S2Core.MemoryRareTask_proof F r
end
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
def primeTupleFiber (S: Finset ℕ) (j n: ℕ): Finset (Fin j → ↥S) :=
  Finset.univ.filter fun z => (∏ i, (z i).val) = n
theorem count_nat_ofFn (j: ℕ) (f: Fin j → ℕ) (p: ℕ) :
    List.count p (List.ofFn f) = ∑ i, if f i = p then 1 else 0 := by
  induction j with
  | zero => simp [Finset.univ_eq_empty]
  | succ j ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    by_cases h : f 0 = p
    · simp [h, Nat.add_comm]
    · simp [h]
theorem tuple_factorization (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) :
    (S34.Core.product G k z).factorization =
      ∑ g, ∑ i, Finsupp.single (z g i).val 1 := by
  have hrow (g : Fin G.size) : (∏ i, (z g i).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (G.prime g _ (z g i).property).ne_zero
  unfold S34.Core.product
  rw [Nat.factorization_prod (fun g _ => hrow g)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Nat.factorization_prod (fun i _ => (G.prime g _ (z g i).property).ne_zero)]
  apply Finset.sum_congr rfl
  intro i _
  exact (G.prime g _ (z g i).property).factorization
theorem group_count_factorization (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) (g : Fin G.size) (p : ℕ) (hp : p ∈ G.primes g) :
    (S34.Core.product G k z).factorization p =
      List.count p (List.ofFn (fun i => (z g i).val)) := by
  rw [tuple_factorization, count_nat_ofFn]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  apply Finset.sum_eq_single g
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro i _
    have hneq : (z h i).val ≠ p := by
      intro heq
      have hmem : p ∈ G.primes h := heq ▸ (z h i).property
      exact Finset.disjoint_left.mp (G.disjoint h g hne) hmem hp
    simp [hneq]
  · intro hcontra
    exact False.elim (hcontra (Finset.mem_univ g))
theorem group_row_perm (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (z w : S34.Core.Tuple G k) (g : Fin G.size)
    (hprod : S34.Core.product G k z = S34.Core.product G k w) :
    (List.ofFn (fun i => (z g i).val)).Perm (List.ofFn (fun i => (w g i).val)) := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p ∈ G.primes g
  · rw [← group_count_factorization G k z g p hp,
      ← group_count_factorization G k w g p hp, hprod]
  · have hmem (v : S34.Core.Tuple G k) : p ∉ List.ofFn (fun i => (v g i).val) := by
      intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      apply hp
      rw [← hi]
      exact (v g i).property
    rw [List.count_eq_zero.mpr (hmem z), List.count_eq_zero.mpr (hmem w)]
def tupleFiber (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ) (n: ℕ) :
    Finset (S34.Core.Tuple G k) := Finset.univ.filter fun z => S34.Core.product G k z = n
theorem tupleFiber_card_le (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ) (n: ℕ) :
    (tupleFiber G k n).card ≤ ∏ g, Nat.factorial (k g) := by
  by_cases hne : (tupleFiber G k n).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let target : Type := ∀ g : Fin G.size,
      ↥((List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset)
    let encode : ↥(tupleFiber G k n) → target := fun z g =>
      ⟨List.ofFn (fun i => (z.val g i).val), by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply group_row_perm G k z.val z₀ g
        exact (Finset.mem_filter.mp z.property).2.trans (Finset.mem_filter.mp hz₀).2.symm⟩
    have hinj : Function.Injective encode := by
      intro z w h
      apply Subtype.ext
      funext g i
      apply Subtype.ext
      have hg := congrArg Subtype.val (congrFun h g)
      exact congrFun (List.ofFn_injective hg) i
    have hc := Fintype.card_le_of_injective encode hinj
    calc
      _ = Fintype.card ↥(tupleFiber G k n) := by simp
      _ ≤ Fintype.card target := hc
      _ = ∏ g, (List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset.card := by simp [target]
      _ ≤ ∏ g, Nat.factorial (k g) := by
        gcongr with g
        calc
          _ ≤ (List.ofFn (fun i => (z₀ g i).val)).permutations.length := List.toFinset_card_le _
          _ = _ := by rw [List.length_permutations]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
theorem tupleWeight_factorized (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) :
    S34.Core.tupleWeight G k z =
      (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (S34.Core.product G k z : ℝ)⁻¹ := by
  simp only [S34.Core.tupleWeight, S34.Core.mu, one_div, mul_inv_rev,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    S34.Core.product, Nat.cast_prod, Finset.prod_inv_distrib]
  ring
theorem rho_fiber_formula (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ) (n: ℕ) :
    S34.Core.rho G k n = (tupleFiber G k n).card *
      ((∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹) := by
  change (∑ z ∈ Finset.univ, if S34.Core.product G k z = n then
    S34.Core.tupleWeight G k z else 0) = _
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _ ∈ tupleFiber G k n, (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [tupleWeight_factorized, (Finset.mem_filter.mp hz).2]
    _ = _ := by simp
theorem product_atom_finite (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (n : ℕ) :
    S34.Core.rho G k n ≤
      (∏ g, (Nat.factorial (k g) : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g) / n := by
  have hc : ((tupleFiber G k n).card : ℝ) ≤ ∏ g, (Nat.factorial (k g) : ℝ) := by
    exact_mod_cast tupleFiber_card_le G k n
  have hw : 0 ≤ (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro g _
      exact pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _
    · positivity
  rw [rho_fiber_formula]
  have h := mul_le_mul_of_nonneg_right hc hw
  simpa only [Finset.prod_mul_distrib, div_eq_mul_inv, mul_assoc] using h
theorem product_atom_group_count (G: S34.Core.PrimeGroups) (k: Fin G.size → ℕ)
    (m : ℕ) (S : Finset (Fin G.size)) (v : ℝ) (hv : 0 < v)
    (hmass : ∀ g ∈ S, v ≤ S34.Core.mass G g)
    (hcap : ∀ g, k g ≤ m) (hinactive : ∀ g, g ∉ S → k g = 0) (n : ℕ) :
    S34.Core.rho G k n ≤
      ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ S.card / n := by
  let cost : Fin G.size → ℝ := fun g =>
    (Nat.factorial (k g) : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g
  have hcost₀ (g : Fin G.size) : 0 ≤ cost g := by
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _)
  have hcost (g : Fin G.size) (hg : g ∈ S) :
      cost g ≤ (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := by
    have hfac : (Nat.factorial (k g) : ℝ) ≤ Nat.factorial m := by
      exact_mod_cast Nat.factorial_le (hcap g)
    have hinv : (S34.Core.mass G g)⁻¹ ≤ v⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hv (hmass g hg)
    have hp : (S34.Core.mass G g)⁻¹ ^ k g ≤ (max 1 v⁻¹) ^ m :=
      (pow_le_pow_left₀ (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g))
        (hinv.trans (le_max_right _ _)) (k g)).trans
          (pow_le_pow_right₀ (le_max_left _ _) (hcap g))
    exact mul_le_mul hfac hp
      (pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _) (Nat.cast_nonneg _)
  have hdrop : (∏ g, cost g) = ∏ g ∈ S, cost g := by
    symm
    apply Finset.prod_subset (Finset.subset_univ S)
    intro g _ hg
    dsimp [cost]
    rw [hinactive g hg]
    simp
  have hprod : (∏ g, cost g) ≤
      ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ S.card := by
    rw [hdrop]
    calc
      _ ≤ ∏ _ ∈ S, (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m :=
        Finset.prod_le_prod₀ (fun g _ => hcost₀ g) hcost
      _ = _ := by simp
  exact (product_atom_finite G k n).trans
    (div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _))
theorem group_cost_log_power (m s: ℕ) (v C L: ℝ)
    (hL : 1 ≤ L) (hs : (s : ℝ) ≤ C * Real.log L) :
    ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ s ≤
      L ^ (C * (Real.log (Nat.factorial m) + m * Real.log (max 1 v⁻¹))) := by
  have hfacpos : 0 < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by
    exact_mod_cast (show 1 ≤ Nat.factorial m by have := Nat.factorial_pos m; omega)
  have hmax : (1 : ℝ) ≤ max 1 v⁻¹ := le_max_left _ _
  have hpow : (1 : ℝ) ≤ (max 1 v⁻¹) ^ m := one_le_pow₀ hmax
  have hbase : 1 ≤ (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := by
    simpa only [one_mul] using mul_le_mul hfac hpow (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg _)
  have hbasepos : 0 < (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := lt_of_lt_of_le zero_lt_one hbase
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    _ = ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ (C * Real.log L) :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    _ = _ := by
      rw [Real.rpow_def_of_pos hbasepos, Real.rpow_def_of_pos hLpos,
        Real.log_mul (ne_of_gt hfacpos) (by positivity), Real.log_pow]
      congr 1
      ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open Filter
namespace Erdos821.Blueprint.Analytic
theorem product_atom_bound_proof: Erdos821.Blueprint.Analytic.product_atom_bound_statement := by
  intro P m
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  intro G hG k hk n hn
  have hL : 1 ≤ L x := by
    rw [L, ← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hv : 0 < P.vmin := P.positive.2.2.1
  have hmass : ∀ g ∈ G.big, P.vmin ≤ Erdos821.S34.Core.mass (Erdos821.S34Core.coreGroups G) g := by
    intro g _
    exact (hG.2.2.1 g).1
  have hcap : ∀ g, k g ≤ m := fun g => (hk.2 g).1
  have hinactive : ∀ g, g ∉ G.big → k g = 0 := by
    intro g hg
    have hsmall : g ∈ G.small := by simpa only [PrimeGroups.big, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not] using hg
    exact (hk.2 g).2 hsmall
  have hc := Erdos821.S34Core.product_atom_group_count
    (Erdos821.S34Core.coreGroups G) k m G.big P.vmin hv hmass hcap hinactive n
  have hpow := Erdos821.S34Core.group_cost_log_power m G.big.card P.vmin P.C₀ (L x)
    hL (hG.2.1.2)
  exact hc.trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg n))
example : Erdos821.Blueprint.Analytic.product_atom_bound_statement := @product_atom_bound_proof
end Erdos821.Blueprint.Analytic
end

section
open Filter
namespace Erdos821.P4Cell
open Blueprint Blueprint.Analytic
noncomputable section
def CharacterCellTask: Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k (fun z => if cell h (product G k z) = j then
          star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤
          K * L x ^ (-D)
private def level {Q: ℕ} (χ: CharacterIndex Q): ℕ := χ.1.val + 1
private noncomputable def cellQuotient {Q : ℕ} (χ ψ : CharacterIndex Q) :
    DirichletCharacter ℂ (Nat.lcm (level χ) (level ψ)) :=
  (DirichletCharacter.changeLevel (Nat.dvd_lcm_left _ _) χ.2)⁻¹ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right _ _) ψ.2
private lemma primitive_of_mem {Q: ℕ} {χ: CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) : χ.2.IsPrimitive := by
  classical
  exact (Finset.mem_filter.mp hχ).2
private lemma cellQuotient_ne_one {Q: ℕ} {χ ψ: CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q)
    (hne : χ ≠ ψ) : cellQuotient χ ψ ≠ 1 := by
  intro hq
  let n := level χ
  let m := level ψ
  have hn : 0 < n := Nat.succ_pos _
  have hm : 0 < m := Nat.succ_pos _
  have hL : 0 < Nat.lcm n m := Nat.lcm_pos hn hm
  let : NeZero (Nat.lcm n m) := ⟨ne_of_gt hL⟩
  have hEq :
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 := by
    let A := DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
    let B := DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
    have hq' : A⁻¹ * B = 1 := by
      change A⁻¹ * B = 1 at hq
      exact hq
    calc
      A = A * 1 := by simp
      _ = A * (A⁻¹ * B) := by rw [← hq']
      _ = B := by group
  have hCond := congrArg DirichletCharacter.conductor hEq
  have hlevels : n = m := by
    have hnprim : χ.2.conductor = n := primitive_of_mem hχ
    have hmprim : ψ.2.conductor = m := primitive_of_mem hψ
    have hCondχ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2).conductor = χ.2.conductor :=
      χ.2.conductor_changeLevel (Nat.dvd_lcm_left n m)
    have hCondψ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2).conductor = ψ.2.conductor :=
      ψ.2.conductor_changeLevel (Nat.dvd_lcm_right n m)
    simpa [hCondχ, hCondψ, hnprim, hmprim] using hCond
  apply hne
  cases χ with
  | mk a c =>
    cases ψ with
    | mk b d =>
      have hab : a.val = b.val := by
        simpa [n, m, level] using congrArg (fun q : ℕ => q - 1) hlevels
      have hab' : a = b := Fin.ext hab
      subst b
      have hcd : c = d := by
        let : NeZero (Nat.lcm (a.val + 1) (a.val + 1)) :=
          ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
        have hEq' :
            DirichletCharacter.changeLevel
                (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) c =
              DirichletCharacter.changeLevel
                (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) d := by
          exact hEq
        exact DirichletCharacter.changeLevel_injective
          (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) hEq'
      subst d
      rfl
private lemma cellQuotient_eval {Q: ℕ} (χ ψ: CharacterIndex Q) (a: ℕ) :
    cellQuotient χ ψ (a : ZMod (Nat.lcm (level χ) (level ψ))) =
      star (charValue χ a) * charValue ψ a := by
  classical
  let n := level χ
  let m := level ψ
  let r := Nat.lcm n m
  let : NeZero r := ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  by_cases ha : IsUnit (a : ZMod r)
  · have hac : a.Coprime r := (ZMod.isUnit_iff_coprime a r).mp ha
    have hχ :
        DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 (a : ZMod r) =
          χ.2 (a : ZMod n) := by
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.2
        (Nat.dvd_lcm_left n m) ha.unit
      calc
        _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
            (ha.unit : ZMod r) := by rw [ha.unit_spec]
        _ = χ.2 (ZMod.cast (ha.unit : ZMod r)) := h
        _ = χ.2 (a : ZMod n) := by
          congr 1
          calc
            ZMod.cast (ha.unit : ZMod r) = ZMod.cast (a : ZMod r) := by
              rw [ha.unit_spec]
            _ = (a : ZMod n) := ZMod.cast_natCast (Nat.dvd_lcm_left n m) a
    have hψ :
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 (a : ZMod r) =
          ψ.2 (a : ZMod m) := by
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.2
        (Nat.dvd_lcm_right n m) ha.unit
      calc
        _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
            (ha.unit : ZMod r) := by rw [ha.unit_spec]
        _ = ψ.2 (ZMod.cast (ha.unit : ZMod r)) := h
        _ = ψ.2 (a : ZMod m) := by
          congr 1
          calc
            ZMod.cast (ha.unit : ZMod r) = ZMod.cast (a : ZMod r) := by
              rw [ha.unit_spec]
            _ = (a : ZMod m) := ZMod.cast_natCast (Nat.dvd_lcm_right n m) a
    change
      ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2)⁻¹ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2)
          (a : ZMod r) = _
    rw [MulChar.mul_apply, ← MulChar.star_apply']
    rw [hχ, hψ]
    rfl
  · have hnot : ¬ (a.Coprime n ∧ a.Coprime m) := by
      intro h
      have hprod : a.Coprime (n * m) := Nat.Coprime.mul_right h.1 h.2
      exact ha ((ZMod.isUnit_iff_coprime a r).2 <|
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul n m) hprod)
    rcases not_and_or.mp hnot with hn | hm
    · have hχ : ¬ IsUnit (a : ZMod n) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      have hv : charValue χ a = 0 := by
        exact MulChar.map_nonunit χ.2 hχ
      simp [hq, hv]
    · have hψ : ¬ IsUnit (a : ZMod m) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      have hv : charValue ψ a = 0 := by
        exact MulChar.map_nonunit ψ.2 hψ
      simp [hq, hv]
private abbrev Coordinate (G: PrimeGroups) (k: Fin G.size → ℕ) :=
  Σ g, Fin (k g)
private def coordinateEquiv (G: PrimeGroups) (k: Fin G.size → ℕ) :
    Tuple G k ≃ (∀ i : Coordinate G k, Label G i.1) :=
  (Equiv.piCurry (fun g (_ : Fin (k g)) => Label G g)).symm
private def splitCoordinate (G: PrimeGroups) (k: Fin G.size → ℕ)
    (i₀ : Coordinate G k) :
    Tuple G k ≃ Label G i₀.1 ×
      (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :=
  (coordinateEquiv G k).trans
    (Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1))
private def restWeight {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℝ :=
  ∏ i, mu G i.1.1 (y i).val
private def restProduct {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℕ :=
  ∏ i, (y i).val
private lemma product_coordinate {G: PrimeGroups} {k: Fin G.size → ℕ}
    (z : Tuple G k) :
    product G k z = ∏ i : Coordinate G k, (coordinateEquiv G k z i).val := by
  classical
  simp [product, coordinateEquiv, Finset.prod_sigma']
  rfl
private lemma tupleWeight_coordinate {G: PrimeGroups} {k: Fin G.size → ℕ}
    (z : Tuple G k) :
    tupleWeight G k z = ∏ i : Coordinate G k,
      mu G i.1 (coordinateEquiv G k z i).val := by
  classical
  simp [tupleWeight, coordinateEquiv, Finset.prod_sigma']
  rfl
private lemma tupleWeight_split {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    tupleWeight G k ((splitCoordinate G k i₀).symm (p, y)) =
      mu G i₀.1 p.val * restWeight i₀ y := by
  classical
  rw [tupleWeight_coordinate]
  change
    (∏ i : Coordinate G k,
      mu G i.1 (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
        (p, y) i).val) = _)
  let f : Coordinate G k → ℝ := fun i =>
    mu G i.1 (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
      (p, y) i).val)
  calc
    ∏ i, f i = f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = mu G i₀.1 p.val * restWeight i₀ y := by
      have hfirst : f i₀ = mu G i₀.1 p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restWeight i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i : Coordinate G k => i ≠ i₀) (F := inferInstance)
          (by intro i; simp)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, Equiv.piSplitAt, i.property]
      rw [hfirst, hrest]
private lemma product_split {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    product G k ((splitCoordinate G k i₀).symm (p, y)) =
      restProduct i₀ y * p.val := by
  classical
  rw [product_coordinate]
  change
    (∏ i : Coordinate G k,
      (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
        (p, y) i).val) = _)
  let f : Coordinate G k → ℕ := fun i =>
    (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
      (p, y) i).val)
  calc
    ∏ i, f i = f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = restProduct i₀ y * p.val := by
      have hfirst : f i₀ = p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restProduct i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i : Coordinate G k => i ≠ i₀) (F := inferInstance)
          (by intro i; simp)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, Equiv.piSplitAt, i.property]
      rw [hfirst, hrest, Nat.mul_comm]
private lemma labelWeight_sum {G: PrimeGroups} (g: Fin G.size)
    (hmass : 0 < mass G g) :
    ∑ p : Label G g, mu G g p.val = 1 := by
  classical
  have hrecip : ∑ p : Label G g, (p.val : ℝ)⁻¹ = mass G g := by
    simpa [mass, Label] using
      (Finset.sum_attach (G.primes g) fun p : ℕ => (p : ℝ)⁻¹)
  have hm0 : mass G g ≠ 0 := ne_of_gt hmass
  calc
    ∑ p : Label G g, mu G g p.val =
        ∑ p : Label G g, (mass G g)⁻¹ * (p.val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpPrime := G.prime g p.val p.property
      have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
      simp [mu, div_eq_mul_inv]
      field_simp
    _ = (mass G g)⁻¹ * ∑ p : Label G g, (p.val : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ = 1 := by rw [hrecip]; field_simp
set_option maxHeartbeats 1000000 in
private lemma groupWeight_sum_one {G: PrimeGroups} {k: Fin G.size → ℕ}
    (g : Fin G.size) (hmass : 0 < mass G g) :
    ∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val = 1 := by
  classical
  calc
    (∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val) =
      (∑ p : Label G g, mu G g p.val) ^ k g := by
        exact (Fintype.sum_pow (fun p : Label G g => mu G g p.val) (k g)).symm
    _ = 1 := by rw [labelWeight_sum g hmass]; simp
set_option maxHeartbeats 1000000 in
private lemma tupleWeight_sum_one {G: PrimeGroups} {k: Fin G.size → ℕ}
    (hmass : ∀ g, 0 < mass G g) :
    ∑ z : Tuple G k, tupleWeight G k z = 1 := by
  classical
  calc
    (∑ z : Tuple G k, tupleWeight G k z) =
        ∏ g : Fin G.size,
          ∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val := by
      unfold tupleWeight
      exact (Fintype.prod_sum
        (κ := fun g : Fin G.size => Fin (k g) → Label G g)
        (f := fun g f => ∏ j, mu G g (f j).val)).symm
    _ = 1 := by
      calc
        _ = ∏ g : Fin G.size, (1 : ℝ) := by
          apply Finset.prod_congr rfl
          intro g hg
          exact groupWeight_sum_one g (hmass g)
        _ = 1 := by simp
private lemma restWeight_sum_one {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k) (hmass : ∀ g, 0 < mass G g) :
    ∑ y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1), restWeight i₀ y = 1 := by
  classical
  let e := splitCoordinate G k i₀
  have htotal : ∑ z : Tuple G k, tupleWeight G k z = 1 := tupleWeight_sum_one hmass
  have hfactor :
      (∑ z : Tuple G k, tupleWeight G k z) =
        (∑ p : Label G i₀.1, mu G i₀.1 p.val) *
          ∑ y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1), restWeight i₀ y := by
    calc
      (∑ z : Tuple G k, tupleWeight G k z) =
          ∑ xy : Label G i₀.1 ×
              (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1),
            tupleWeight G k (e.symm xy) := by
        exact Fintype.sum_equiv e (fun z => tupleWeight G k z)
          (fun xy => tupleWeight G k (e.symm xy)) (by intro z; simp [e])
      _ = ∑ xy : Label G i₀.1 ×
              (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1),
            mu G i₀.1 xy.1.val * restWeight i₀ xy.2 := by
        apply Finset.sum_congr rfl
        intro xy hxy
        exact tupleWeight_split i₀ xy.1 xy.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_mul_sum Finset.univ Finset.univ
          (fun p : Label G i₀.1 => mu G i₀.1 p.val)
          (fun y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) =>
            restWeight i₀ y)).symm
  have hlabel := labelWeight_sum i₀.1 (hmass i₀.1)
  rw [htotal, hlabel] at hfactor
  simpa using hfactor.symm
private lemma restProduct_pos {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    0 < restProduct i₀ y := by
  classical
  unfold restProduct
  apply Finset.prod_pos
  intro i hi
  exact Nat.Prime.pos (G.prime i.1.1 (y i).val (y i).property)
private lemma restWeight_nonneg {G: PrimeGroups} {k: Fin G.size → ℕ}
    (i₀ : Coordinate G k)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1)
    (hmass : ∀ g, 0 < mass G g) :
    0 ≤ restWeight i₀ y := by
  classical
  unfold restWeight
  apply Finset.prod_nonneg
  intro i hi
  exact one_div_nonneg.mpr (mul_nonneg (le_of_lt (hmass i.1.1)) (Nat.cast_nonneg _))
private lemma cell_mul_eq_iff_band (h: ℝ) (j: ℤ) (a p: ℕ)
    (hh : 0 < h) (ha : 0 < a) (hp : 0 < p) :
    cell h (a * p) = j ↔
      Real.exp ((j : ℝ) * h) / (a : ℝ) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ) := by
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hprod : 0 < ((a * p : ℕ) : ℝ) := by positivity
  rw [cell, Int.floor_eq_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (j : ℝ) * h ≤ Real.log ((a * p : ℕ) : ℝ) := by
      exact (le_div_iff₀ hh).mp hlo
    have hhi' : Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h := by
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).mp hhi
    constructor
    · apply (div_le_iff₀ haR).2
      calc
        Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr hlo'
        _ = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
        _ = (p : ℝ) * (a : ℝ) := by rw [Nat.cast_mul]; ring
    · apply (lt_div_iff₀ haR).2
      calc
        (p : ℝ) * (a : ℝ) = (a : ℝ) * (p : ℝ) := by ring
        _ = ((a * p : ℕ) : ℝ) := by rw [Nat.cast_mul]
        _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
        _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := Real.exp_lt_exp.mpr hhi'
  · rintro ⟨hlo, hhi⟩
    constructor
    · apply (le_div_iff₀ hh).2
      have hmul : Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ (a : ℝ) * (p : ℝ) := by
            nlinarith [(div_le_iff₀ haR).1 hlo]
          _ = ((a * p : ℕ) : ℝ) := by rw [Nat.cast_mul]
      have hmul' : Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := hmul
          _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
      have hlog := Real.exp_le_exp.mp hmul'
      simpa using hlog
    ·
      have hmul : ((a * p : ℕ) : ℝ) < Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
        calc
          ((a * p : ℕ) : ℝ) = (a : ℝ) * (p : ℝ) := by rw [Nat.cast_mul]
          _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
            nlinarith [(lt_div_iff₀ haR).1 hhi]
      have hmul' : Real.exp (Real.log ((a * p : ℕ) : ℝ)) <
          Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
        calc
          Real.exp (Real.log ((a * p : ℕ) : ℝ)) = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
          _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := hmul
      have hloghi := Real.exp_lt_exp.mp hmul'
      have hloghi' : Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h := by
        exact hloghi
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).2 hloghi'
private lemma nat_mem_Icc_ceil_floor (lo hi: ℝ) (hhi: 0 ≤ hi) (p: ℕ) :
    p ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ↔ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  simp [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhi]
private lemma cell_group_interval_set_eq {G: PrimeGroups} (g: Fin G.size)
    (a : ℕ) (h : ℝ) (j : ℤ) (loGroup hiGroup lowerPrime upperPrime lo hi : ℝ)
    (hgroup : ∀ p, p ∈ G.primes g ↔ p.Prime ∧ loGroup ≤ (p : ℝ) ∧ (p : ℝ) ≤ hiGroup)
    (hprimeLower : ∀ p, p ∈ G.primes g → lowerPrime ≤ (p : ℝ))
    (hprimeUpper : ∀ p, p ∈ G.primes g → (p : ℝ) ≤ upperPrime)
    (ha : 0 < a) (hh : 0 < h) (hhiNonneg : 0 ≤ hi)
    (hlo : lo = max loGroup (max lowerPrime
      (Real.exp ((j : ℝ) * h) / (a : ℝ))))
    (hhi : hi = min hiGroup (min upperPrime
      ((Nat.ceil (Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)) - 1 : ℕ) : ℝ))) :
    (G.primes g).filter (fun p => cell h (a * p) = j) =
      (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime := by
  classical
  let upperCell := Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)
  let lastNat := Nat.ceil upperCell - 1
  have hupperCell : 0 < upperCell := by
    dsimp [upperCell]
    positivity
  have hceil : 1 ≤ Nat.ceil upperCell := Nat.one_le_ceil_iff.mpr hupperCell
  have hlast_lt : (lastNat : ℝ) < upperCell := by
    dsimp [lastNat]
    rw [Nat.cast_sub hceil]
    simpa [sub_lt_iff_lt_add] using Nat.ceil_lt_add_one hupperCell.le
  have hceil_of_lt {p : ℕ} (hp : (p : ℝ) < upperCell) : p < Nat.ceil upperCell := by
    exact Nat.lt_ceil.mpr hp
  have hp_le_last {p : ℕ} (hp : (p : ℝ) < upperCell) : p ≤ lastNat := by
    have := hceil_of_lt hp
    dsimp [lastNat]
    omega
  have hlastNat_lt {p : ℕ} (hp : p ≤ lastNat) : (p : ℝ) < upperCell := by
    exact lt_of_le_of_lt (Nat.cast_le.mpr hp) hlast_lt
  ext p
  simp only [Finset.mem_filter]
  rw [nat_mem_Icc_ceil_floor lo hi hhiNonneg p]
  constructor
  · rintro ⟨hpgroup, hcell⟩
    have hpinfo := (hgroup p).mp hpgroup
    rcases hpinfo with ⟨hpprime, hpLoGroup, hpHiGroup⟩
    have hpBounds := cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime) |>.mp hcell
    have hpLo : lo ≤ (p : ℝ) := by
      rw [hlo]
      exact max_le_iff.mpr ⟨hpLoGroup, max_le_iff.mpr ⟨hprimeLower p hpgroup, hpBounds.1⟩⟩
    have hpHi : (p : ℝ) ≤ hi := by
      rw [hhi]
      apply le_min
      · exact hpHiGroup
      · apply le_min
        · exact hprimeUpper p hpgroup
        · exact_mod_cast hp_le_last hpBounds.2
    exact ⟨⟨hpLo, hpHi⟩, hpprime⟩
  · rintro ⟨⟨hpLo, hpHi⟩, hpprime⟩
    rw [hlo] at hpLo
    rcases max_le_iff.mp hpLo with ⟨hpLoGroup, hpLower⟩
    rcases max_le_iff.mp hpLower with ⟨hpLowerPrime, hpCellLower⟩
    rw [hhi] at hpHi
    rcases le_min_iff.mp hpHi with ⟨hpHiGroup, hpUpper⟩
    rcases le_min_iff.mp hpUpper with ⟨hpUpperPrime, hpLast⟩
    have hpLast' : p ≤ lastNat := by exact_mod_cast hpLast
    have hpCellUpper : (p : ℝ) < upperCell := hlastNat_lt hpLast'
    have hpgroup : p ∈ G.primes g := (hgroup p).mpr ⟨hpprime, hpLoGroup, hpHiGroup⟩
    have hcell := (cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime)).mpr
      ⟨hpCellLower, hpCellUpper⟩
    exact ⟨hpgroup, hcell⟩
private lemma commonModulus_bound {x qexp: ℝ} {Q: ℕ} (χ ψ: CharacterIndex Q)
    (hlog : 1 ≤ L x) (hQ : (Q : ℝ) ≤ L x ^ qexp) :
    (Nat.lcm (level χ) (level ψ) : ℝ) ≤ L x ^ (2 * qexp) := by
  have hn : level χ ≤ Q := Nat.succ_le_of_lt χ.1.is_lt
  have hm : level ψ ≤ Q := Nat.succ_le_of_lt ψ.1.is_lt
  have hnpos : 0 < level χ := Nat.succ_pos _
  have hmpos : 0 < level ψ := Nat.succ_pos _
  have hlcm : Nat.lcm (level χ) (level ψ) ≤ level χ * level ψ :=
    Nat.le_of_dvd (Nat.mul_pos hnpos hmpos) (Nat.lcm_dvd_mul _ _)
  have hprod : level χ * level ψ ≤ Q * Q := Nat.mul_le_mul hn hm
  calc
    (Nat.lcm (level χ) (level ψ) : ℝ) ≤ (level χ : ℝ) * (level ψ : ℝ) := by
      exact_mod_cast hlcm
    _ ≤ (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hprod
    _ = (Q : ℝ) ^ 2 := by ring
    _ ≤ (L x ^ qexp) ^ 2 := by gcongr
    _ = L x ^ (2 * qexp) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hlog)]
      ring_nf
private lemma conditional_cell_harmonic_bound
    {P : Geometry} {x qexp D Kharm : ℝ} {G : PrimeGroups} {g : Fin G.size}
    (hHarm : ∀ (lo hi t : ℝ) (r : ℕ) (q : DirichletCharacter ℂ r),
      Real.exp (L x ^ P.c) ≤ lo → lo ≤ hi → hi ≤ x ^ (1 : ℝ) →
      1 ≤ r → (r : ℝ) ≤ L x ^ (2 * qexp) → q ≠ 1 →
      |t| ≤ L x ^ (2 * qexp) →
      ‖∑ p ∈ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime),
        q (p : ZMod r) * mellin p t / (p : ℂ)‖ ≤ Kharm * L x ^ (-D))
    (hKharm : 0 < Kharm) (hG : Admissible P x G) (hgsmall : g ∉ G.small)
    (a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h) (j : ℤ)
    (Q : ℕ) (χ ψ : CharacterIndex Q) (hQ : (Q : ℝ) ≤ L x ^ qexp)
    (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q)
    (hne : χ ≠ ψ) (hlog : 1 ≤ L x)
    (hExpUpper : Real.exp (L x ^ P.d) ≤ x) :
    ‖∑ p : Label G g, if cell h (a * p.val) = j then
        (mu G g p.val : ℂ) * cellQuotient χ ψ (a * p.val) else 0‖ ≤
      (Kharm / P.vmin) * L x ^ (-D) := by
  classical
  let n := level χ
  let m := level ψ
  let r := Nat.lcm n m
  let q := cellQuotient χ ψ
  have hrpos : 0 < r := Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hrone : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrpos.ne'
  have hrBound : (r : ℝ) ≤ L x ^ (2 * qexp) := by
    exact commonModulus_bound χ ψ hlog hQ
  have hqnot : q ≠ 1 := cellQuotient_ne_one hχ hψ hne
  have hmass : P.vmin ≤ mass G g := (hG.2.2.1 g).1
  have hvmin : 0 < P.vmin := P.positive.2.2.1
  have hmassPos : 0 < mass G g := lt_of_lt_of_le hvmin hmass
  have hgBig : g ∈ G.big := by simp [PrimeGroups.big, hgsmall]
  obtain ⟨loGroup, hiGroup, hgroup⟩ := hG.2.2.2.2 g hgBig
  have hprimeLower : ∀ p, p ∈ G.primes g → Real.exp (L x ^ P.c) ≤ (p : ℝ) := by
    intro p hp
    have h := hG.2.2.2.1 g p hp
    have h' : Real.exp (L x ^ P.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
      simpa [hgsmall] using h
    exact h'.1
  have hprimeUpper : ∀ p, p ∈ G.primes g → (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
    intro p hp
    have h := hG.2.2.2.1 g p hp
    have h' : Real.exp (L x ^ P.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
      simpa [hgsmall] using h
    exact h'.2
  have hprimesNonempty : (G.primes g).Nonempty := by
    by_contra hne'
    have hempty : G.primes g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
    have : mass G g = 0 := by simp [mass, hempty]
    linarith
  obtain ⟨p₀, hp₀⟩ := hprimesNonempty
  have hhiGroupNonneg : 0 ≤ hiGroup := by
    have hpInfo := (hgroup p₀).mp hp₀
    exact le_trans (Nat.cast_nonneg _) hpInfo.2.2
  let upperCell := Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)
  let lastNat := Nat.ceil upperCell - 1
  let lo := max loGroup (max (Real.exp (L x ^ P.c)) (Real.exp ((j : ℝ) * h) / (a : ℝ)))
  let hi := min hiGroup (min (Real.exp (L x ^ P.d)) (lastNat : ℝ))
  have hhiNonneg : 0 ≤ hi := by
    dsimp [hi]
    apply le_min_iff.mpr
    constructor
    · exact hhiGroupNonneg
    · apply le_min_iff.mpr
      exact ⟨le_of_lt (Real.exp_pos _), Nat.cast_nonneg _⟩
  have hLoBound : Real.exp (L x ^ P.c) ≤ lo := by
    dsimp [lo]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hHiBound : hi ≤ x := by
    dsimp [hi]
    exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hExpUpper)
  have hIntervalSet := cell_group_interval_set_eq g a h j loGroup hiGroup
    (Real.exp (L x ^ P.c)) (Real.exp (L x ^ P.d)) lo hi hgroup
    hprimeLower hprimeUpper ha hh hhiNonneg rfl rfl
  let S : Finset ℕ := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime
  have hSet : (G.primes g).filter (fun p => cell h (a * p) = j) = S := by
    simpa [S] using hIntervalSet
  have hμ (p : Label G g) :
      (mu G g p.val : ℂ) = (mass G g : ℂ)⁻¹ * (p.val : ℂ)⁻¹ := by
    have hm0 : (mass G g : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hmassPos
    have hpPrime := G.prime g p.val p.property
    have hp0 : (p.val : ℂ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
    simp [mu]
    ring
  have hqmul (p : ℕ) : q ((a : ZMod r) * (p : ZMod r)) =
      q (a : ZMod r) * q (p : ZMod r) := map_mul q _ _
  let c : ℂ := (mass G g : ℂ)⁻¹ * q (a : ZMod r)
  let f (p : ℕ) : ℂ := q (p : ZMod r) * mellin p 0 / (p : ℂ)
  have hterm (p : Label G g) :
      (mu G g p.val : ℂ) * q (a * p.val) = c * f p.val := by
    rw [hμ p, hqmul p.val]
    have hmell : mellin p.val 0 = 1 := by
      simp [Erdos821.Blueprint.Analytic.mellin]
    dsimp [c, f]
    simp only [hmell, div_eq_mul_inv]
    ring
  have hsum :
      (∑ p : Label G g, if cell h (a * p.val) = j then
          (mu G g p.val : ℂ) * q (a * p.val) else 0) =
        c * ∑ p ∈ S, f p := by
    calc
      _ = ∑ p : Label G g, c * (if cell h (a * p.val) = j then f p.val else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hc : cell h (a * p.val) = j
        · simp only [ite_eq_left hc]
          exact hterm p
        · simp [hc]
      _ = c * ∑ p : Label G g, if cell h (a * p.val) = j then f p.val else 0 := by
        rw [Finset.mul_sum]
      _ = c * ∑ p ∈ G.primes g, if cell h (a * p) = j then f p else 0 := by
        congr 1
        simpa [Label] using (Finset.sum_attach (G.primes g)
          (fun p : ℕ => if cell h (a * p) = j then f p else 0))
      _ = c * ∑ p ∈ (G.primes g).filter (fun p => cell h (a * p) = j), f p := by
        rw [← Finset.sum_filter]
      _ = c * ∑ p ∈ S, f p := by rw [hSet]
  by_cases hlohi : lo ≤ hi
  · have hHarmVal := hHarm lo hi 0 r q hLoBound hlohi (by simpa using hHiBound)
      hrone hrBound hqnot (by simp; positivity)
    have hqNorm : ‖q (a : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one q _
    have hInvNorm : ‖(mass G g : ℂ)⁻¹‖ = (mass G g)⁻¹ := by
      simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmassPos]
    have hCoeff : ‖c‖ ≤ P.vmin⁻¹ := by
      dsimp [c]
      rw [norm_mul, hInvNorm]
      calc
        (mass G g)⁻¹ * ‖q (a : ZMod r)‖ ≤ (mass G g)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hqNorm (by positivity)
        _ ≤ P.vmin⁻¹ := by
          simpa using one_div_le_one_div_of_le hvmin hmass
    rw [hsum]
    calc
      ‖c * ∑ p ∈ S, f p‖ = ‖c‖ * ‖∑ p ∈ S, f p‖ := norm_mul _ _
      _ ≤ P.vmin⁻¹ * (Kharm * L x ^ (-D)) :=
        mul_le_mul hCoeff hHarmVal (norm_nonneg _) (by positivity)
      _ = (Kharm / P.vmin) * L x ^ (-D) := by ring
  · have hSempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpint := (nat_mem_Icc_ceil_floor lo hi hhiNonneg p).mp (Finset.mem_filter.mp hp).1
      exact (not_le_of_gt (lt_of_not_ge hlohi)) (hpint.1.trans hpint.2)
    rw [hsum, hSempty]
    simp
    positivity
theorem CharacterCellTask_proof: CharacterCellTask := by
  intro H P m qexp D hqexp hD
  have hPc : 0 < P.c := by
    rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
    linarith
  have hB : 0 < 2 * qexp := by positivity
  have hC : (0 : ℝ) < 1 := by norm_num
  obtain ⟨K0, hK0, hHEvent⟩ := H P.c 1 (2 * qexp) D hPc hC hB hD
  have hvmin : 0 < P.vmin := P.positive.2.2.1
  have hK : 0 < K0 / P.vmin := div_pos hK0 hvmin
  refine ⟨K0 / P.vmin, hK, ?_⟩
  have hLarge : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x :=
    Filter.eventually_atTop.2 ⟨Real.exp 1, fun _ hx => hx⟩
  filter_upwards [hHEvent, hLarge] with x hHarm hxLarge
  have hlogx : 1 ≤ L x := by
    unfold L
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxLarge
  have hdle1 : P.d ≤ 1 := by
    rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
    linarith
  have hpow : L x ^ P.d ≤ L x := Real.rpow_le_self_of_one_le hlogx hdle1
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxLarge
  have hExpUpper : Real.exp (L x ^ P.d) ≤ x := by
    calc
      Real.exp (L x ^ P.d) ≤ Real.exp (L x) := Real.exp_le_exp.mpr hpow
      _ = x := Real.exp_log hxpos
  intro G hG k hk Q h j χ ψ hQ hwidth hχ hψ hne
  have hactive : ∃ g : Fin G.size, 0 < k g := by
    have hsumPos := hk.1
    by_contra hnone
    have hzero : ∀ g : Fin G.size, k g = 0 := by
      intro g
      have hn : ¬ 0 < k g := fun hkg => hnone ⟨g, hkg⟩
      omega
    have hsum : (∑ g : Fin G.size, k g) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      exact hzero g
    omega
  obtain ⟨g, hgk⟩ := hactive
  have hgsmall : g ∉ G.small := by
    intro hgs
    have hkzero := (hk.2 g).2 hgs
    omega
  let i0 : Coordinate G k := ⟨g, ⟨0, hgk⟩⟩
  have hmassAll : ∀ g : Fin G.size, 0 < mass G g := by
    intro g
    exact lt_of_lt_of_le hvmin (hG.2.2.1 g).1
  let e := splitCoordinate G k i0
  have hrestMass : ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
      restWeight i0 y = 1 := restWeight_sum_one i0 hmassAll
  let F : Tuple G k → ℂ := fun z =>
    if cell h (product G k z) = j then
      star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0
  have hsplit :
      expect G k F =
        ∑ xy : Label G g ×
            (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 xy.2 : ℂ) *
            (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
              (mu G g xy.1.val : ℂ) * cellQuotient χ ψ
                (restProduct i0 xy.2 * xy.1.val) else 0) := by
    calc
      expect G k F =
          ∑ z : Tuple G k, (tupleWeight G k z : ℂ) * F z := rfl
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy) := by
        exact Fintype.sum_equiv e
          (fun z => (tupleWeight G k z : ℂ) * F z)
          (fun xy => (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy))
          (by intro z; simp [e])
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (restWeight i0 xy.2 : ℂ) *
              (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
                (mu G g xy.1.val : ℂ) *
                  cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0) := by
        apply Finset.sum_congr rfl
        intro xy hxy
        change
          (tupleWeight G k ((splitCoordinate G k i0).symm xy) : ℂ) *
            (if cell h (product G k ((splitCoordinate G k i0).symm xy)) = j then
              star (charValue χ (product G k ((splitCoordinate G k i0).symm xy))) *
                charValue ψ (product G k ((splitCoordinate G k i0).symm xy)) else 0) = _
        rw [tupleWeight_split, product_split]
        by_cases hc : cell h (restProduct i0 xy.2 * xy.1.val) = j
        · simp only [ite_eq_left hc]
          rw [← cellQuotient_eval χ ψ (restProduct i0 xy.2 * xy.1.val)]
          push_cast
          ring
        · simp [hc]
  have hsplitOuter :
      (∑ xy : Label G g ×
          (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 xy.2 : ℂ) *
          (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
            (mu G g xy.1.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0)) =
        ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 y : ℂ) *
            ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
              (mu G g p.val : ℂ) *
                cellQuotient χ ψ (restProduct i0 y * p.val) else 0 := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
  have hinner (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
        (mu G g p.val : ℂ) *
          cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
        (K0 / P.vmin) * L x ^ (-D) := by
    exact conditional_cell_harmonic_bound hHarm hK0 hG hgsmall
      (restProduct i0 y) (restProduct_pos i0 y) h hwidth j Q χ ψ hQ hχ hψ hne
      hlogx hExpUpper
  have htermNorm (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖(restWeight i0 y : ℂ) *
        (∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
          (mu G g p.val : ℂ) *
            cellQuotient χ ψ (restProduct i0 y * p.val) else 0)‖ ≤
        restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
    have hnonneg := restWeight_nonneg i0 y hmassAll
    rw [norm_mul]
    have hnormCast : ‖(restWeight i0 y : ℂ)‖ = restWeight i0 y := by
      simp [Complex.norm_real, abs_of_nonneg hnonneg]
    rw [hnormCast]
    exact mul_le_mul_of_nonneg_left (hinner y) hnonneg
  rw [hsplit, hsplitOuter]
  calc
    ‖∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
      ∑ y, ‖(restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ y, restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact htermNorm y
    _ = (K0 / P.vmin) * L x ^ (-D) := by
      rw [← Finset.sum_mul, hrestMass]
      simp
end
end Erdos821.P4Cell
end

section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q: ℕ} [NeZero q] (χ: DirichletCharacter ℂ q) (u: (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
theorem inner_characterUnitVector {q: ℕ} [NeZero q] (u v: (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
theorem character_transform_bound {q: ℕ} [NeZero q] (f: (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ) := by
    intro u
    simp only [inner_characterUnitVector]
    simp_rw [apply_ite norm]
    simp
  have h := norm_sum_smul_sq_le_gram Finset.univ (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←Finset.sum_mul,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
noncomputable def primitiveCharacterMean (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
end LargePrimeGaps
end OAI
end

section
namespace Mertens
open Real Finset Filter Asymptotics Topology
theorem E₃.p408_error_little_o: E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one

theorem E₃.p408_product_asymptotic: (fun x ↦ ∏ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1 - (1:ℝ) / p)) ~[atTop] (fun x ↦ exp (-eulerMascheroniConstant) / log x) := by
   rw [isEquivalent_iff_tendsto_one]
   · convert Tendsto.congr' ?_ (Tendsto.rexp ((isLittleO_one_iff ℝ).mp E₃.p408_error_little_o)) using 2 with x
     · simp
     filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
     simp only [Pi.div_apply]
     rw [prod_one_minus_div_prime_eq (by linarith)]
     have : 0 < log x := by apply log_pos; linarith
     field_simp
   simp only [ne_eq, div_eq_zero_iff, exp_ne_zero, log_eq_zero, eventually_atTop]; use 2
   grind


end Mertens

noncomputable abbrev p408MertensError (x : ℝ) : ℝ := Mertens.E₃ x
noncomputable abbrev Erdos970.Mertens.E₃ (x : ℝ) : ℝ := p408MertensError x
alias Erdos970.Mertens.E₃.abs_le := Mertens.E₃.abs_le
alias Erdos970.Mertens.E₃.bound'' := Mertens.E₃.p408_product_asymptotic
alias Erdos970.Mertens.prod_one_minus_div_prime_eq := Mertens.prod_one_minus_div_prime_eq
alias Erdos970.Mertens.sum_prime_div_eq_log_log := Mertens.sum_prime_div_eq_log_log
end

section
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Set
noncomputable def mrtMeanSquareKernel (T ω t : ℝ) : ℂ :=
  (Real.exp (-|t| / T) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
lemma mrtMeanSquareKernel_right {T: ℝ} (ω: ℝ) {t: ℝ} (ht: 0 ≤ t) :
    mrtMeanSquareKernel T ω t =
      Complex.exp ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [mrtMeanSquareKernel, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma mrtMeanSquareKernel_left {T: ℝ} (ω: ℝ) {t: ℝ} (ht: t ≤ 0) :
    mrtMeanSquareKernel T ω t =
      Complex.exp ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  simp only [mrtMeanSquareKernel, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring
lemma mrtMeanSquareKernel_integrable {T: ℝ} (hT: 0 < T) (ω: ℝ) :
    Integrable (mrtMeanSquareKernel T ω) := by
  have hr : IntegrableOn (mrtMeanSquareKernel T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (mrtMeanSquareKernel_right ω ht.le).symm
  have hl : IntegrableOn (mrtMeanSquareKernel T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (mrtMeanSquareKernel_left ω ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr
theorem integral_mrtMeanSquareKernel {T: ℝ} (hT: 0 < T) (ω: ℝ) :
    (∫ t : ℝ, mrtMeanSquareKernel T ω t) =
      ((2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hi := mrtMeanSquareKernel_integrable hT ω
  have hr : (∫ t in Ioi (0 : ℝ), mrtMeanSquareKernel T ω t) =
      -1 / (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp
          ((((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using mrtMeanSquareKernel_right ω ht.le
      _ = _ := by
        simpa using integral_exp_mul_complex_Ioi
          (a := ((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl : (∫ t in Iic (0 : ℝ), mrtMeanSquareKernel T ω t) =
      1 / (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Complex.exp
          ((((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact mrtMeanSquareKernel_left ω ht
      _ = _ := by
        simpa using integral_exp_mul_complex_Iic
          (a := ((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
          (by simpa using one_div_pos.mpr hT) 0
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic, hl, hr]
  have hTp : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hp : (((1 / T : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    have he : (1 / T : ℝ) = 0 := by simpa using this
    exact (one_div_pos.mpr hT).ne' he
  have hm : (((-(1 / T) : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    have he : -(1 / T : ℝ) = 0 := by simpa using this
    exact (neg_lt_zero.mpr (one_div_pos.mpr hT)).ne he
  have hp1 : (1 + (T : ℂ) * (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hm1 : (-1 + (T : ℂ) * (ω : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hd : (1 + T ^ 2 * ω ^ 2 : ℝ) ≠ 0 := by positivity
  have hdc : (1 + (T : ℂ) ^ 2 * (ω : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
  ring_nf
  field_simp [hp1, hm1, hdc]
  ring_nf
  simp only [Complex.I_sq]
  ring
end TwoPointCorrelations
end OAI
end

section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped BigOperators
lemma mrt_log_gap {x y N: ℝ} (hx: 0 < x) (hxy: x ≤ y) (hyN: y ≤ N) :
    (y - x) / N ≤ Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : 0 < N := hy.trans_le hyN
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlog
  calc
    (y - x) / N ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _ = 1 - x / y := by field_simp
    _ ≤ _ := hlog
lemma mrt_quadratic_gap_sum {R: ℝ} (hR: 0 < R) (N: ℕ) :
    (∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ 2 * R + 1 := by
  let K := Nat.ceil R
  let M := max K N
  have hK : 0 < K := Nat.ceil_pos.mpr hR
  have hRK : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKR : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM : K ≤ M := le_max_left _ _
  have hsplit : Ioc 0 M = Ioc 0 K ∪ Ioc K M := by
    ext k
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 K) (Ioc K M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear : (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ (K : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K, (1 : ℝ) := by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k : ℝ) / R)])
      _ = _ := by simp
  have hfar : (∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ R := by
    calc
      _ ≤ ∑ k ∈ Ioc K M, R ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _ ≤ (((k : ℝ) / R) ^ 2)⁻¹ := by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _ := by field_simp
      _ = R ^ 2 * ∑ k ∈ Ioc K M, ((k : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ R ^ 2 * ((K : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _ ≤ R ^ 2 * (K : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ R := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _ = (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) +
        ∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by rw [hsplit, sum_union hd]
    _ ≤ (K : ℝ) + R := add_le_add hnear hfar
    _ ≤ 2 * R + 1 := by linarith
lemma mrt_nat_distance_sum (φ: ℕ → ℝ) (hφ: ∀ k, 0 ≤ φ k)
    {m N : ℕ} (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N, φ (Nat.dist n m)) ≤
      φ 0 + 2 * ∑ k ∈ Ioc 0 N, φ k := by
  have hm' := mem_Ioc.mp hm
  have hsplit : Ioc 0 N = Ioc 0 m ∪ Ioc m N := by
    ext n
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 m) (Ioc m N) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hleft : (∑ n ∈ Ioc 0 m, φ (Nat.dist n m)) = ∑ k ∈ range m, φ k := by
    apply sum_bij (fun n _ => m - n)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_range]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨m - k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2]
  have hright : (∑ n ∈ Ioc m N, φ (Nat.dist n m)) = ∑ k ∈ Ioc 0 (N - m), φ k := by
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_Ioc]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_Ioc.mp hk
      refine ⟨m + k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le]
  have hrange : range m = insert 0 (Ioc 0 (m - 1)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hzero : 0 ∉ Ioc 0 (m - 1) := by simp
  conv_lhs => rw [hsplit, sum_union hd, hleft, hright, hrange, sum_insert hzero]
  have hL : (∑ k ∈ Ioc 0 (m - 1), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  have hR : (∑ k ∈ Ioc 0 (N - m), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  linarith
lemma mrt_log_nat_gap {m n N: ℕ} (hm: m ∈ Ioc 0 N) (hn: n ∈ Ioc 0 N) :
    (Nat.dist m n : ℝ) / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' := mem_Ioc.mp hm
  have hn' := mem_Ioc.mp hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
    exact mrt_log_gap hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
    exact mrt_log_gap hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)
theorem mrt_logarithmic_kernel_row {T: ℝ} (hT: 0 < T) {N m: ℕ}
    (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) ≤
      8 * (T + (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  let R := (N : ℝ) / T
  have hR : 0 < R := div_pos hN hT
  have hterm (n : ℕ) (hn : n ∈ Ioc 0 N) :
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤
      2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ := by
    have hgap := mrt_log_nat_gap hn hm
    rw [abs_sub_comm] at hgap
    have hsq : ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 ≤
        (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have he : ((Nat.dist n m : ℝ) / R) ^ 2 =
        T ^ 2 * ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp only [R]
      field_simp
    rw [he, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg T))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      sum_le_sum hterm
    _ = 2 * T * ∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ 2 * T * (1 + 2 * (2 * R + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := mrt_nat_distance_sum (fun k => (1 + ((k : ℝ) / R) ^ 2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹) ≤
          1 + 2 * ∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
        simpa only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mrt_quadratic_gap_sum hR N)
          (by norm_num : (0 : ℝ) ≤ 2)))
    _ ≤ 8 * (T + (N : ℝ)) := by
      dsimp only [R]
      have hc : T * ((N : ℝ) / T) = N := mul_div_cancel₀ _ hT.ne'
      nlinarith
end TwoPointCorrelations
end OAI
end

section
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def mrtExponentialPolynomial {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)
lemma mrt_phase_pair (x y: ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) *
        conj (Complex.exp ((y : ℂ) * Complex.I)) =
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  ring
lemma mrt_weighted_square_expansion {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    ((Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [mrtExponentialPolynomial, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  have he : (((freq i - freq j) * t : ℝ) : ℂ) * Complex.I =
      ((freq i * t - freq j * t : ℝ) : ℂ) * Complex.I := by congr 1; push_cast; ring
  dsimp only [mrtMeanSquareKernel]
  rw [he, ← hp]
  ring
lemma mrt_weighted_square_integrable {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (mrt_weighted_square_expansion S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re
theorem mrt_weighted_mean_square {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [mrt_weighted_square_expansion]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, integral_mrtMeanSquareKernel hT]
      · intro j _
        exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr
lemma mrt_weighted_mean_square_le {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [mrt_weighted_mean_square S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))
lemma mrt_symmetric_row_bound {ι: Type*} (S: Finset ι) (K: ι → ι → ℝ)
    (v : ι → ℝ) (C : ℝ) (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, v i * v j * K i j) ≤ C * ∑ i ∈ S, (v i) ^ 2 := by
  have he : (∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j) =
      ∑ i ∈ S, (v i) ^ 2 * ∑ j ∈ S, K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun i j => (v j) ^ 2 / 2 * K i j)]
    simp only [← mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hk : (∑ j ∈ S, K j i) = ∑ j ∈ S, K i j :=
      sum_congr rfl fun j hj => hsymm j hj i hi
    rw [hk]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]
theorem mrt_weighted_mean_square_of_rows {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hrow : ∀ i ∈ S, (∑ j ∈ S, 2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  apply (mrt_weighted_mean_square_le S a freq hT).trans
  apply mrt_symmetric_row_bound S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
lemma mrtExponentialPolynomial_continuous {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (mrtExponentialPolynomial S a freq) := by
  unfold mrtExponentialPolynomial
  fun_prop
lemma mrt_unweighted_mean_square_le {ι: Type*} (S: Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := by
  have hf := (mrtExponentialPolynomial_continuous S a freq).norm.pow 2
  have hi := mrt_weighted_square_integrable S a freq hT
  have hc : Continuous (fun t : ℝ => Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, Real.exp 1 * (Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul hc).intervalIntegrable (-T) T)
      intro t ht
      have hat : |t| ≤ T := abs_le.mpr ht
      have hh : 0 ≤ 1 + -|t| / T := by
        have := (div_le_one hT).mpr hat
        rw [neg_div]
        linarith
      have he : 1 ≤ Real.exp 1 * Real.exp (-|t| / T) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp hh
      change ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖mrtExponentialPolynomial S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)
theorem mrt_dirichlet_mean_square (N: ℕ) (a: ℕ → ℂ) {T: ℝ} (hT: 0 < T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ Finset.Ioc 0 N,
      (∑ n ∈ Finset.Ioc 0 N, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    convert mrt_logarithmic_kernel_row hT hm using 1
    apply sum_congr rfl
    intro n _
    congr 2
    ring
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      mrt_unweighted_mean_square_le _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mrt_weighted_mean_square_of_rows _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring
end TwoPointCorrelations
end OAI
end

section
open scoped BigOperators
open MeasureTheory
namespace Erdos821.Classical
noncomputable section
def mellin (n: ℕ) (t: ℝ): ℂ := Complex.exp (Complex.I * t * Real.log n)
def dp (s: Finset ℕ) (c: ℕ → ℂ) (t: ℝ): ℂ :=
  ∑ n ∈ s, c n * mellin n t
def sqNorm (s: Finset ℕ) (c: ℕ → ℂ): ℝ := ∑ n ∈ s, ‖c n‖ ^ 2
def MeanSquares: Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      K * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) a ∧
    ∀ E : Finset ℝ, (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
        K * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
          sqNorm (Finset.Icc 1 Y) a
lemma ioc_zero_eq_icc_one (Y: ℕ): Finset.Ioc 0 Y = Finset.Icc 1 Y := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega
lemma mellin_add (n: ℕ) (x y: ℝ) :
    mellin n (x + y) = mellin n x * mellin n y := by
  unfold mellin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma mellin_norm (n: ℕ) (x: ℝ): ‖mellin n x‖ = 1 := by
  have he : mellin n x = Complex.exp ((x * Real.log n : ℝ) * Complex.I) := by
    unfold mellin
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I _
lemma sqNorm_mellin_mul (s: Finset ℕ) (a: ℕ → ℂ) (x: ℝ) :
    sqNorm s (fun n => a n * mellin n x) = sqNorm s a := by
  unfold sqNorm
  apply Finset.sum_congr rfl
  intro n hn
  rw [norm_mul, mellin_norm, mul_one]
lemma dp_shift (s: Finset ℕ) (a: ℕ → ℂ) (x y: ℝ) :
    dp s a (x + y) = dp s (fun n => a n * mellin n x) y := by
  unfold dp
  apply Finset.sum_congr rfl
  intro n hn
  rw [mellin_add]
  ring
lemma intervalIntegral_symmetric_reflect (T: ℝ) (f: ℝ → ℝ) :
    (∫ t : ℝ in -T..T, f (-t)) = (∫ t : ℝ in -T..T, f t) := by
  simp
lemma mrt_negative_phase_eq_dp (n: ℕ) (t: ℝ) :
    Complex.exp (((-Real.log (n : ℝ) * t : ℝ) * Complex.I)) = mellin n (-t) := by
  unfold mellin
  congr 1
  push_cast
  ring
lemma mrtExponentialPolynomial_eq_dp (Y: ℕ) (a: ℕ → ℂ) (t: ℝ) :
    OAI.TwoPointCorrelations.mrtExponentialPolynomial (Finset.Ioc 0 Y) a
        (fun n => -Real.log (n : ℝ)) t = dp (Finset.Icc 1 Y) a (-t) := by
  unfold OAI.TwoPointCorrelations.mrtExponentialPolynomial dp
  rw [← ioc_zero_eq_icc_one Y]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mrt_negative_phase_eq_dp]
set_option maxHeartbeats 800000 in
lemma symmetric_mean_square (Y: ℕ) (a: ℕ → ℂ) {T: ℝ} (hT: 0 < T) :
    (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) a := by
  have hm := OAI.TwoPointCorrelations.mrt_dirichlet_mean_square Y a hT
  have hreflect :
      (∫ t : ℝ in -T..T,
          ‖OAI.TwoPointCorrelations.mrtExponentialPolynomial
            (Finset.Ioc 0 Y) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) =
        (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) := by
    calc
      _ = ∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a (-t)‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (mrtExponentialPolynomial_eq_dp Y a t)
      _ = _ := intervalIntegral_symmetric_reflect T
        (fun t => ‖dp (Finset.Icc 1 Y) a t‖ ^ 2)
  rw [hreflect] at hm
  simpa only [sqNorm, ioc_zero_eq_icc_one] using hm
lemma mellin_hasDerivAt (n: ℕ) (x: ℝ) :
    HasDerivAt (fun t => mellin n t)
      (Complex.I * Real.log n * mellin n x) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul
    (Complex.I * (Real.log n : ℂ))).cexp
  convert h using 1
  · ext t
    simp [mellin]
    ring_nf
  · simp [mellin]
    ring_nf
lemma dp_hasDerivAt (s: Finset ℕ) (a: ℕ → ℂ) (x: ℝ) :
    HasDerivAt (fun t => dp s a t)
      (dp s (fun n => a n * (Complex.I * Real.log n)) x) x := by
  change HasDerivAt (fun t => ∑ n ∈ s, a n * mellin n t)
    (∑ n ∈ s, (a n * (Complex.I * Real.log n)) * mellin n x) x
  simpa only [mul_assoc] using
    HasDerivAt.fun_sum (fun n (_ : n ∈ s) => (mellin_hasDerivAt n x).const_mul (a n))
lemma dp_derivative_continuous (s: Finset ℕ) (a: ℕ → ℂ) :
    Continuous (fun t => dp s (fun n => a n * (Complex.I * Real.log n)) t) := by
  unfold dp mellin
  fun_prop
lemma half_lt_log_two_mul_nat {Y: ℕ} (hY: Y ≠ 0) :
    (1 / 2 : ℝ) < Real.log (2 * Y) := by
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have htwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply htwo.trans_le
  apply Real.log_le_log (by norm_num)
  nlinarith
set_option maxHeartbeats 800000 in
lemma continuous_of_symmetric_mean (Y: ℕ) (a: ℕ → ℂ) (lo hi: ℝ)
    (hlohi : lo ≤ hi)
    (hsym : ∀ (b : ℕ → ℂ) (T : ℝ), 0 < T →
      (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) b) :
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  by_cases hI : lo = hi
  · subst hi
    have hlog : 0 ≤ Real.log (2 * Y) := by
      linarith [half_lt_log_two_mul_nat hY]
    have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
      Finset.sum_nonneg fun n hn => sq_nonneg _
    simp only [intervalIntegral.integral_same, sub_self, zero_add]
    positivity
  have hlt : lo < hi := by
    by_contra h
    have h' : hi ≤ lo := le_of_not_gt h
    exact hI (le_antisymm hlohi h')
  let T : ℝ := (hi - lo) / 2
  let mid : ℝ := (lo + hi) / 2
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * mellin n mid
  have hT : 0 < T := by dsimp [T]; linarith
  have hleft : mid - T = lo := by dsimp [mid, T]; ring
  have hright : mid + T = hi := by dsimp [mid, T]; ring
  have hdp : ∀ x, dp s a (x + mid) = dp s b x := by
    intro x
    simpa [b, add_comm] using dp_shift s a mid x
  have htranslate :
      (∫ t : ℝ in lo..hi, ‖dp s a t‖ ^ 2) =
        (∫ x : ℝ in -T..T, ‖dp s b x‖ ^ 2) := by
    calc
      _ = ∫ x : ℝ in (-T) + mid..T + mid, ‖dp s a x‖ ^ 2 := by
        simp only [show -T + mid = lo by linarith, show T + mid = hi by linarith]
      _ = ∫ x : ℝ in -T..T, ‖dp s a (x + mid)‖ ^ 2 :=
        (intervalIntegral.integral_comp_add_right (fun x => ‖dp s a x‖ ^ 2) mid).symm
      _ = ∫ x : ℝ in -T..T, ‖dp s b x‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hdp x)
  have hcoeff : sqNorm s b = sqNorm s a := by
    simpa [b] using (sqNorm_mellin_mul s a mid)
  have hS : 0 ≤ sqNorm s a := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hLhalf := half_lt_log_two_mul_nat hY
  have hYbound : (Y : ℝ) ≤ 2 * (Y : ℝ) * Real.log (2 * Y) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg Y)
      (sub_nonneg.mpr (show (1 : ℝ) ≤ 2 * Real.log (2 * Y) by linarith))]
  have htime : T + Y ≤ 2 * (hi - lo + Y * Real.log (2 * Y)) := by
    dsimp [T]
    nlinarith [hYbound, sub_nonneg.mpr hlohi]
  have hm := hsym b T hT
  rw [hcoeff] at hm
  have hscale : 8 * Real.exp 1 * (T + Y) * sqNorm s a ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) * sqNorm s a := by
    calc
      _ ≤ 8 * Real.exp 1 * (2 * (hi - lo + Y * Real.log (2 * Y))) *
            sqNorm s a := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left htime (by positivity)
        · exact hS
      _ = _ := by ring
  rw [htranslate]
  exact hm.trans hscale
lemma dp_derivative_sqNorm_le (Y: ℕ) (a: ℕ → ℂ) :
    sqNorm (Finset.Icc 1 Y) (fun n => a n * (Complex.I * Real.log n)) ≤
      Real.log (2 * Y) ^ 2 * sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, sqNorm]
  have hYpos : 0 < (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have hL : 0 < Real.log (2 * (Y : ℝ)) :=
    Real.log_pos (by nlinarith)
  simp only [sqNorm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'.1
  have hnY : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hn'.2
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * (Y : ℝ)) := by
    calc
      Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by positivity) hnY
      _ ≤ Real.log (2 * (Y : ℝ)) :=
        Real.log_le_log hYpos (by nlinarith)
  have hlogabs : |Real.log (n : ℝ)| ≤ Real.log (2 * (Y : ℝ)) := by
    rw [abs_of_nonneg hlog0]
    exact hlogn
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hlogabs 2
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (sq_nonneg ‖a n‖)
lemma local_sampling (F G: ℝ → ℂ) (hF: ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (t : ℝ) :
    ‖F t‖ ^ 2 ≤ ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hF x).continuousAt)
  let U : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  let B : ℝ → ℝ := fun x => ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  have huc : Continuous U := hc.norm.pow 2
  have hbc : Continuous B := (hc.norm.pow 2).add (hG.norm.pow 2)
  have hb0 : ∀ x, 0 ≤ B x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hud : ∀ x, DifferentiableAt ℝ U x := fun x => (hF x).norm_sq.differentiableAt
  have hbd : ∀ x, ‖deriv U x‖ ≤ B x := by
    intro x
    dsimp only [U]
    rw [(hF x).norm_sq.deriv, norm_mul]
    have hi := norm_inner_le_norm (𝕜 := ℝ) (F x) (G x)
    norm_num only [Real.norm_ofNat]
    dsimp only [B]
    nlinarith [sq_nonneg (‖F x‖ - ‖G x‖)]
  have hp (x : ℝ) (hx : x ∈ Set.Icc t (t + 1)) :
      U t ≤ U x + ∫ z in t..t + 1, B z := by
    have hd := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1 huc.continuousOn
      (fun z hz => (hud z).differentiableWithinAt)
      (Filter.Eventually.of_forall (fun z _ => hbd z)) (hbc.intervalIntegrable t x)
    have hm := intervalIntegral.integral_mono_interval (μ := volume) (le_refl t) hx.1 hx.2
      (Filter.Eventually.of_forall hb0) (hbc.intervalIntegrable t (t + 1))
    rw [Real.norm_eq_abs] at hd
    have ha := neg_le_abs (U x - U t)
    linarith
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t ≤ t + 1)
    intervalIntegrable_const
    (huc.intervalIntegrable t (t + 1) |>.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
    intervalIntegrable_const] at hh
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
  have he : ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 =
      (∫ x in t..t + 1, U x) + (∫ x in t..t + 1, B x) := by
    rw [← intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
      (hbc.intervalIntegrable t (t + 1))]
    congr 1
    ext x
    dsimp [U, B]
    ring
  rw [he]
  dsimp only [U] at hh
  convert hh using 1 <;> ring
lemma spaced_sampling (F G: ℝ → ℂ) (hF: ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (E : Finset ℝ) {lo hi : ℝ}
    (hE : ∀ t ∈ E, t ∈ Set.Icc lo hi)
    (hsep : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) :
    ∑ t ∈ E, ‖F t‖ ^ 2 ≤
      ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
  classical
  let Q : ℝ → ℝ := fun x => 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  have hfc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hF x).continuousAt)
  have hqc : Continuous Q := by dsimp [Q]; fun_prop
  have hqd : Set.Pairwise (↑E) (fun t u : ℝ =>
      Disjoint (Set.Ioc t (t + 1)) (Set.Ioc u (u + 1))) := by
    intro t ht u hu htu
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hb := hsep t ht u hu htu
    have hlt : |t - u| < 1 := abs_lt.mpr
      ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    linarith
  have hsub : (⋃ t ∈ E, Set.Ioc t (t + 1)) ⊆ Set.Icc lo (hi + 1) := by
    intro x hx
    obtain ⟨t, htE, htx⟩ := Set.mem_iUnion₂.mp hx
    have ht := hE t htE
    exact ⟨by linarith [htx.1, htx.2, ht.1], by linarith [htx.1, htx.2, ht.2]⟩
  calc
    _ ≤ ∑ t ∈ E, ∫ x in Set.Ioc t (t + 1), Q x := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [intervalIntegral.integral_of_le (by linarith : t ≤ t + 1)] using
        local_sampling F G hF hG t
    _ = ∫ x in ⋃ t ∈ E, Set.Ioc t (t + 1), Q x := by
      exact (integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) hqd
        (fun t _ => hqc.integrableOn_Ioc)).symm
    _ ≤ _ := setIntegral_mono_set hqc.integrableOn_Icc
      (Filter.Eventually.of_forall (fun x => by dsimp [Q]; positivity))
      (Filter.Eventually.of_forall (fun x hx => hsub hx))
lemma discrete_of_interval_mean (C: ℝ) (hC: 0 < C) (Y: ℕ) (a: ℕ → ℂ)
    (hmean : ∀ (b : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
      (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        C * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) b)
    (lo hi : ℝ) (hlohi : lo ≤ hi) (E : Finset ℝ)
    (hE : ∀ t ∈ E, lo ≤ t ∧ t ≤ hi)
    (hsep : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) :
    (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      9 * C * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have hLhalf : (1 / 2 : ℝ) < Real.log (2 * (Y : ℝ)) := by
    have htwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply htwo.trans_le
    apply Real.log_le_log (by norm_num)
    nlinarith
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * (Complex.I * Real.log n)
  let F : ℝ → ℂ := fun t => dp s a t
  let G : ℝ → ℂ := fun t => dp s b t
  let M : ℝ := hi - lo + 1 + Y * Real.log (2 * Y)
  let L : ℝ := Real.log (2 * (Y : ℝ))
  have hM : 0 ≤ M := by
    dsimp [M]
    have hlog : 0 ≤ Real.log (2 * (Y : ℝ)) := by linarith
    positivity
  have hS : 0 ≤ sqNorm s a := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hS' : 0 ≤ sqNorm s b := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hFderiv : ∀ x, HasDerivAt F (G x) x := by
    intro x
    exact dp_hasDerivAt s a x
  have hGcont : Continuous G := by
    exact dp_derivative_continuous s a
  have hsample :
      (∑ t ∈ E, ‖F t‖ ^ 2) ≤
        ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 :=
    spaced_sampling F G hFderiv hGcont E
      (fun t ht => Set.mem_Icc.mpr (hE t ht)) hsep
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hFderiv x).continuousAt)
  have hFc : Continuous (fun x => ‖F x‖ ^ 2) := hFcont.norm.pow 2
  have hGc : Continuous (fun x => ‖G x‖ ^ 2) := hGcont.norm.pow 2
  have hFi : IntegrableOn (fun x => 2 * ‖F x‖ ^ 2) (Set.Icc lo (hi + 1)) :=
    hFc.integrableOn_Icc.const_mul 2
  have hGi : IntegrableOn (fun x => ‖G x‖ ^ 2) (Set.Icc lo (hi + 1)) :=
    hGc.integrableOn_Icc
  have hFset :
      (∫ x in Set.Icc lo (hi + 1), ‖F x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) := by
    calc
      _ = ∫ x in Set.Ioc lo (hi + 1), ‖F x‖ ^ 2 :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith : lo ≤ hi + 1)).symm
  have hGset :
      (∫ x in Set.Icc lo (hi + 1), ‖G x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = ∫ x in Set.Ioc lo (hi + 1), ‖G x‖ ^ 2 :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith : lo ≤ hi + 1)).symm
  have henergy :
      (∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2) =
        2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = 2 * (∫ x in Set.Icc lo (hi + 1), ‖F x‖ ^ 2) +
            (∫ x in Set.Icc lo (hi + 1), ‖G x‖ ^ 2) := by
        rw [MeasureTheory.integral_add hFi hGi, MeasureTheory.integral_const_mul]
      _ = _ := by rw [hFset, hGset]
  have hlen : (hi + 1 - lo) + Y * Real.log (2 * Y) = M := by
    dsimp [M]
    ring
  have hmeanF := hmean a lo (hi + 1) (by linarith)
  have hmeanG := hmean b lo (hi + 1) (by linarith)
  rw [hlen] at hmeanF hmeanG
  have hFbound :
      (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) ≤ C * M * sqNorm s a := by
    simpa [F, s] using hmeanF
  have hGbound :
      (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤ C * M * sqNorm s b := by
    simpa [G, s, b] using hmeanG
  have hderivNorm : sqNorm s b ≤ L ^ 2 * sqNorm s a := by
    simpa [s, b, L] using dp_derivative_sqNorm_le Y a
  have hGbound' :
      (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤ C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ C * M * sqNorm s b := hGbound
      _ ≤ C * M * (L ^ 2 * sqNorm s a) :=
        mul_le_mul_of_nonneg_left hderivNorm (mul_nonneg hC.le hM)
      _ = _ := by ring
  have hcombined :
      2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤
        C * M * (2 + L ^ 2) * sqNorm s a := by
    calc
      _ ≤ 2 * (C * M * sqNorm s a) + C * M * L ^ 2 * sqNorm s a := add_le_add (mul_le_mul_of_nonneg_left hFbound (by norm_num)) hGbound'
      _ = _ := by ring
  have hLsq : (1 / 2 : ℝ) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hLhalf.le 2
  have hfactor : 2 + L ^ 2 ≤ 9 * L ^ 2 := by nlinarith [hLsq]
  have hscale : C * M * (2 + L ^ 2) * sqNorm s a ≤
      9 * C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ (C * M * (9 * L ^ 2)) * sqNorm s a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfactor (mul_nonneg hC.le hM)) hS
      _ = _ := by ring
  calc
    (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) = ∑ t ∈ E, ‖F t‖ ^ 2 := by
      simp [F, s]
    _ ≤ ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := hsample
    _ = 2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := henergy
    _ ≤ C * M * (2 + L ^ 2) * sqNorm s a := hcombined
    _ ≤ 9 * C * M * L ^ 2 * sqNorm s a := hscale
    _ = 9 * C * (hi - lo + 1 + Y * Real.log (2 * Y)) *
          Real.log (2 * Y) ^ 2 * sqNorm (Finset.Icc 1 Y) a := by
      simp [M, L, s]
lemma continuous_mean_square_bound (Y: ℕ) (a: ℕ → ℂ) (lo hi: ℝ)
    (hlohi : lo ≤ hi) :
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a :=
  continuous_of_symmetric_mean Y a lo hi hlohi
    (fun b _ hT => symmetric_mean_square Y b hT)
theorem meanSquares: MeanSquares := by
  let C : ℝ := 16 * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨9 * C, by positivity, ?_⟩
  intro Y a lo hi hlohi
  constructor
  · have hcont := continuous_mean_square_bound Y a lo hi hlohi
    have hlog : 0 ≤ Real.log (2 * Y) := by
      by_cases hY : Y = 0
      · simp [hY]
      · linarith [half_lt_log_two_mul_nat hY]
    have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
      Finset.sum_nonneg fun n hn => sq_nonneg _
    have hFactor : C ≤ 9 * C := by nlinarith
    have hscale : C * (hi - lo + Y * Real.log (2 * Y)) *
          sqNorm (Finset.Icc 1 Y) a ≤
        9 * C * (hi - lo + Y * Real.log (2 * Y)) *
          sqNorm (Finset.Icc 1 Y) a := by
      have hCX : C * (hi - lo + Y * Real.log (2 * Y)) ≤
          9 * C * (hi - lo + Y * Real.log (2 * Y)) :=
        mul_le_mul_of_nonneg_right hFactor (by positivity)
      exact mul_le_mul_of_nonneg_right hCX hS
    exact hcont.trans hscale
  · intro E hE hsep
    exact discrete_of_interval_mean C hC Y a
      (fun b left right hleft => continuous_mean_square_bound Y b left right hleft)
      lo hi hlohi E hE hsep
theorem blueprint_meanSquares: Erdos821.Blueprint.MeanSquares := by exact meanSquares
end
end Erdos821.Classical
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
def crudeTerm (A₀ x Y: ℝ) (b a: ℕ) (t: ℤ): ℝ :=
  plateau (t / Y) * ‖(if t = (b : ℤ) - a then (1 : ℂ) else 0) - arcIntegral A₀ x Y (t - b + a)‖
def crudeKernel (A₀ x Y: ℝ) (D b a: ℕ) (n: ℤ): ℝ :=
  if (D : ℤ) ∣ n then crudeTerm A₀ x Y b a (n / D) else 0
theorem crudeTerm_nonneg (A₀ x Y: ℝ) (b a: ℕ) (t: ℤ): 0 ≤ crudeTerm A₀ x Y b a t :=
  mul_nonneg (smoothTransition.nonneg _) (norm_nonneg _)
theorem crudeKernel_nonneg (A₀ x Y: ℝ) (D b a: ℕ) (n: ℤ): 0 ≤ crudeKernel A₀ x Y D b a n := by
  unfold crudeKernel
  split_ifs
  exacts [crudeTerm_nonneg _ _ _ _ _ _, le_rfl]
theorem sum_crudeTerm_le (A₀: ℝ) {x Y: ℝ} (hL: 0 < Real.log x) (hY: 1 ≤ Y) (b a: ℕ) :
    ∑ t ∈ Icc (-(⌈5 * Y⌉₊ : ℤ)) ⌈5 * Y⌉₊, crudeTerm A₀ x Y b a t ≤
      1 + 52 * Real.log x ^ (3 * A₀) := by
  set M := ⌈5 * Y⌉₊ with hM
  have hY0 : 0 < Y := by linarith
  have hA : 0 ≤ 4 * Real.log x ^ (3 * A₀) / Y := by positivity
  have hpt : ∀ t : ℤ, crudeTerm A₀ x Y b a t ≤
      (if t = (b : ℤ) - a then 1 else 0) + 4 * Real.log x ^ (3 * A₀) / Y := by
    intro t
    have hψ : plateau (t / Y) ≤ 1 := smoothTransition.le_one _
    have hn : ‖(if t = (b : ℤ) - a then (1 : ℂ) else 0) - arcIntegral A₀ x Y (t - b + a)‖ ≤
        (if t = (b : ℤ) - a then 1 else 0) + 4 * Real.log x ^ (3 * A₀) / Y := by
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (norm_arcIntegral_le A₀ hL hY0 _))
      split_ifs <;> simp
    calc crudeTerm A₀ x Y b a t
        ≤ 1 * ‖(if t = (b : ℤ) - a then (1 : ℂ) else 0) - arcIntegral A₀ x Y (t - b + a)‖ :=
          mul_le_mul_of_nonneg_right hψ (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hn
  have hcard : ((Icc (-(M : ℤ)) M).card : ℝ) ≤ 13 * Y := by
    have hM' : (M : ℝ) < 5 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Int.card_Icc, show (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast
    linarith
  calc ∑ t ∈ Icc (-(M : ℤ)) M, crudeTerm A₀ x Y b a t
      ≤ ∑ t ∈ Icc (-(M : ℤ)) M,
          ((if t = (b : ℤ) - a then 1 else 0) + 4 * Real.log x ^ (3 * A₀) / Y) :=
        sum_le_sum fun t _ => hpt t
    _ = (if (b : ℤ) - a ∈ Icc (-(M : ℤ)) M then 1 else 0) +
          ((Icc (-(M : ℤ)) M).card : ℝ) * (4 * Real.log x ^ (3 * A₀) / Y) := by
        rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
    _ ≤ 1 + 13 * Y * (4 * Real.log x ^ (3 * A₀) / Y) := by
        gcongr
        split_ifs <;> norm_num
    _ = 1 + 52 * Real.log x ^ (3 * A₀) := by field_simp; ring
theorem mem_Icc_of_crudeTerm_ne_zero {A₀ x Y: ℝ} (hY: 0 < Y) {b a: ℕ} {t: ℤ}
    (h : crudeTerm A₀ x Y b a t ≠ 0) : t ∈ Icc (-(⌈5 * Y⌉₊ : ℤ)) ⌈5 * Y⌉₊ := by
  have hψ : plateau (t / Y) ≠ 0 := fun h0 => h (by rw [crudeTerm, h0, zero_mul])
  have h5 := abs_lt_of_plateau_ne_zero hψ
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at h5
  have hle : |(t : ℝ)| ≤ ⌈5 * Y⌉₊ := h5.le.trans (Nat.le_ceil _)
  rw [abs_le] at hle
  exact mem_Icc.2 ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
theorem sum_crudeKernel_le (A₀: ℝ) {x Y U V u v r: ℝ} (hL: 0 < Real.log x) (hY: 1 ≤ Y)
    (hU : 0 < U) {w : ℤ × ℤ} (hw : w ∈ rootPositions U V u v r) {D : ℕ} (hD : 0 < D)
    (b a : ℕ) :
    ∑ z : ↥(rootPositions U V u v r), crudeKernel A₀ x Y D b a (w.1 * z.1.2 - w.2 * z.1.1) ≤
      16 * (1 + 52 * Real.log x ^ (3 * A₀)) := by
  rw [sum_coe_sort (rootPositions U V u v r)
    (fun z => crudeKernel A₀ x Y D b a (w.1 * z.2 - w.2 * z.1))]
  refine (sum_dvd_le_of_card_le (card_filter_det_le hU hw) hD (crudeTerm_nonneg A₀ x Y b a)
    (fun t ht => mem_Icc_of_crudeTerm_ne_zero (by linarith) ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_crudeTerm_le A₀ hL hY b a) (by norm_num)
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
