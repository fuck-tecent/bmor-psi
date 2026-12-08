import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Rat.Star
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.UniformSpace.Uniformizable

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem bigAveragedConditionedKernel_controlled (A: Model F P J m) (n B: ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J) :
    bigAveragedConditionedKernel A n theta forward (B := B) d =
      controlledKernel (symmetricCycleKernel A n B theta forward d)
        (cycleAct (pendingTranslationEquiv (P := P) B 1)) := by
  funext a b
  simp only [bigAveragedConditionedKernel, cutoffConditionedKernel_cycle, permuteBetween]
  change (bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) = _
  have hs : (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) =
      ∑ r : PendingCycle P B, ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
          regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun q r => if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig _ a.1) (P.actBig q b.1) r else 0)]
    rw [Finset.sum_comm]
  rw [hs, Finset.mul_sum]
  unfold controlledKernel
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
  · simp only [ite_eq_left h, symmetricCycleKernel]
  · simp only [ite_eq_right h, Finset.sum_const_zero, mul_zero]
theorem normBound_bigAveragedConditionedKernel (A: Model F P J m) (n B: ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hbig : ∀ theta' : ℝ, NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) :
    NormBound (betweenMass F n (B := B))
      (bigAveragedConditionedKernel A n theta forward (B := B) d) C := by
  have hm (a : P.BigLabels (J + F.ell)) : 0 ≤ tiltedIdealMass F n a := by
    exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ =>
      (tiltedMu_pos F P n g.val (a g i) (hb g _)).le))
  have hw (a : CutPendingState P B) : 0 ≤ pendingMass F n a.val := by
    unfold pendingMass
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun g _ =>
      groupMemoryMass_nonneg F P n g.val (hb g) (a.val.2 g)))
  have hf (psi : AddChar (PendingCycle P B) ℂ) :
      NormBound (tiltedIdealMass F n) (fourierFibre (symmetricCycleKernel A n B theta forward d) psi) C := by
    obtain ⟨theta', he⟩ := symmetricCycleKernel_ideal_frequency A n B theta forward d psi
    have h := normBound_mul_endpoints hm hC (hbig theta')
      (fun _ => smallSignedCoefficient A forward d) (fun _ => 1)
      (fun _ => (smallSignedCoefficient_norm A forward d).le) (fun _ => by simp)
    have hk : fourierFibre (symmetricCycleKernel A n B theta forward d) psi =
        (fun a b => smallSignedCoefficient A forward d * tiltedBannedKernel A n theta' forward a b) :=
      funext (fun a => funext (he a))
    rw [hk]
    simpa only [mul_one] using h
  rw [bigAveragedConditionedKernel_controlled A n B theta forward d]
  exact normBound_controlledKernel (tiltedIdealMass F n) (fun a : CutPendingState P B => pendingMass F n a.val)
    (cycleAct (pendingTranslationEquiv (P := P) B 1))
    (cycleAct_preserves_weight (pendingTranslationEquiv (P := P) B 1)
      (fun a : CutPendingState P B => pendingMass F n a.val)
      (fun a : CutPendingState P B => pendingMass_translate F n 1 a.val))
    (cycleAct_add _) (symmetricCycleKernel A n B theta forward d) C hm hw hC hf
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph Erdos821.S2Core
theorem clean_projected_norm (F: FixedData) (r: MemoryParameters F) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) (A : Model F P J m) (theta : ℝ) (i : Fin n) (C : ℝ), 0 ≤ C →
        (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
        (∀ theta' : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) →
        NormBound (P.memoryMass F J n)
          (projectKernel (fun s => P.memorySize s ≤ B)
            (Erdos821.S2Core.memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)))
          (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hraw⟩ := big_averaged_clean_norm F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B A theta i C hC hb hbig
  let : Fintype (CutPendingState P B) := Fintype.ofFinite _
  have hV (g : P.Group) : 0 < P.V g := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hm := memoryMass_nonneg (P := P) (F := F) J n hV hb
  have hCC : 0 ≤ C * (L x) ^ Cs := mul_nonneg hC (Real.rpow_nonneg hL.le _)
  have hcoordinate := hraw x P hP hL J m n B A theta (Erdos821.S2Core.edgeForward i) C hC
    (betweenMass_nonneg F P n hb)
    (fun d => normBound_bigAveragedConditionedKernel A n B theta (Erdos821.S2Core.edgeForward i) d C hC hb
      (fun theta' => hbig theta' (Erdos821.S2Core.edgeForward i)))
  have hsmall := normBound_averageSmallCoordinateKernel F J n B _ _ hcoordinate
  let e := cutoffStateCoordinates P (J + F.ell) B
  have hcut := normBound_equiv (coordinateMass F J n B)
    (averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (Erdos821.S2Core.edgeForward i) (B := B)))
    (C * (L x) ^ Cs) e hsmall
  have hmass : (fun s : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      coordinateMass F J n B (e s)) = fun s => P.memoryMass F J n s.val := by
    funext s
    simpa only [e, Equiv.symm_apply_apply] using coordinateMass_eq_memoryMass F J n B (e s)
  have hkernel : (fun s t : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (Erdos821.S2Core.edgeForward i) (B := B)) (e s) (e t)) =
      fun s t => cleanEdgeKernel A n 1 theta i s.val t.val := by
    funext s t
    simpa only [e, Equiv.symm_apply_apply] using averageSmallCoordinateKernel_clean A n theta i (e s) (e t)
  rw [hmass, hkernel] at hcut
  have hproject := normBound_subtype_project (P.memoryMass F J n) (cleanEdgeKernel A n 1 theta i)
    (fun s => P.memorySize s ≤ B) (C * (L x) ^ Cs) hm hCC hcut
  have h := normBound_mul_endpoints hm hCC hproject
    (fun s => (pendingDamping r.rho s : ℂ)) (fun s => (pendingDamping r.rho s : ℂ))
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
  have he : (fun s t => (pendingDamping r.rho s : ℂ) *
      projectKernel (fun s => P.memorySize s ≤ B) (cleanEdgeKernel A n 1 theta i) s t *
        (pendingDamping r.rho t : ℂ)) =
      projectKernel (fun s => P.memorySize s ≤ B)
        (Erdos821.S2Core.memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)) := by
    funext s t
    unfold projectKernel
    rw [memoryEdgeKernel_rho]
    rw [memoryEdgeKernel_clean]
    by_cases hs : P.memorySize s ≤ B <;> by_cases ht : P.memorySize t ≤ B <;>
      simp [hs, ht]
  rw [he] at h
  exact h
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
def densityNormalizedKernel {α: Type*} (density: α → ℝ) (K: α → α → ℂ) (a b: α): ℂ :=
  (Real.sqrt (density a) : ℂ) / (Real.sqrt (density b) : ℂ) * K a b
theorem normBound_density_identification {α: Type*} (mass density: α → ℝ)
    (K : α → α → ℂ) (C : ℝ) (hd : ∀ a, 0 < density a)
    (hK : NormBound mass (densityNormalizedKernel density K) C) :
    NormBound (fun a => mass a * density a) K C := by
  intro s t f g
  have hs (a : α) : 0 ≤ density a := (hd a).le
  have hnorm (a : α) (z : ℂ) : ‖(Real.sqrt (density a) : ℂ) * z‖ ^ 2 = density a * ‖z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hs a)]
  have h := hK s t (fun a => (Real.sqrt (density a) : ℂ) * f a)
    (fun b => (Real.sqrt (density b) : ℂ) * g b)
  have hentry (a b : α) :
      (mass a : ℂ) * star ((Real.sqrt (density a) : ℂ) * f a) *
        densityNormalizedKernel density K a b * ((Real.sqrt (density b) : ℂ) * g b) =
      (mass a * density a : ℝ) * star (f a) * K a b * g b := by
    have hb : (Real.sqrt (density b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hd b)))
    have ha : (Real.sqrt (density a) : ℂ) ^ 2 = (density a : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hs a)
    simp only [densityNormalizedKernel, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    simp only [starRingEnd_apply]
    field_simp [hb]
    calc
      _ = (mass a : ℂ) * (Real.sqrt (density a) : ℂ) ^ 2 * star (f a) * K a b * g b := by ring
      _ = _ := by rw [ha]; ring
  simp only [hentry, hnorm] at h
  simpa only [mul_assoc] using h
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def activeDensity (F: FixedData) (n: ℕ) {M: ℕ} (a: P.BigLabels M): ℝ :=
  bigProductMass (fun _ p => (baselinePrime F n p.val)⁻¹) a
def freshDensity (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (a : P.BigLabels (J + F.ell)) : ℝ :=
  bigFreshMass ν (fun _ p => (baselinePrime F n p.val)⁻¹) a
theorem tiltedIdealMass_density (F: FixedData) (n: ℕ) {M: ℕ} (a: P.BigLabels M) :
    tiltedIdealMass F n a = P.idealMass a * activeDensity F n a := by
  unfold tiltedIdealMass PrimeGroups.idealMass activeDensity bigProductMass
  simp only [tiltedMu_eq_mu_mul, Finset.prod_mul_distrib]
theorem tiltedFreshMass_density (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (a : P.BigLabels (J + F.ell)) :
    tiltedFreshMass F n ν a = ν.freshMass a * freshDensity F n ν a := by
  unfold tiltedFreshMass Pattern.freshMass freshDensity bigFreshMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · simp only [ite_eq_left hi, one_mul]
  · simp only [ite_eq_right hi, tiltedMu_eq_mu_mul]
theorem activeDensity_pos (F: FixedData) (n: ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < activeDensity F n a := by
  unfold activeDensity bigProductMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (hb g (a g i))
theorem freshDensity_pos (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (a : P.BigLabels (J + F.ell)) : 0 < freshDensity F n ν a := by
  unfold freshDensity bigFreshMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact zero_lt_one
  · exact inv_pos.mpr (hb g (a g i))
theorem density_reversal (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (h : ν.matchesBig a b) :
    activeDensity F n a * freshDensity F n ν b =
      activeDensity F n b * freshDensity F n ν a :=
  bigFreshMass_reversal ν (fun _ p => (baselinePrime F n p.val)⁻¹) a b h
theorem bigProductMass_actBig {M: ℕ}
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (p : P.BigPermutations M) (a : P.BigLabels M) :
    bigProductMass mu (P.actBig p a) = bigProductMass mu a := by
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (p g) (fun i => mu g (a g i))
theorem activeDensity_actBig (F: FixedData) (n: ℕ) {M: ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    activeDensity F n (P.actBig p a) = activeDensity F n a :=
  bigProductMass_actBig _ p a
theorem tiltedIdealMass_actBig (F: FixedData) (n: ℕ) {M: ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    tiltedIdealMass F n (P.actBig p a) = tiltedIdealMass F n a :=
  bigProductMass_actBig (fun g q => tiltedMu F P n g.val q) p a
end Erdos821.P3Clean
end
end

section
noncomputable section
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
theorem sqrt_density_balance (A B P Q: ℝ) (hA: 0 < A) (hB: 0 < B)
    (hP : 0 < P) (hQ : 0 < Q) (h : A * Q = B * P) :
    Real.sqrt A / Real.sqrt B * Q = Real.sqrt P * Real.sqrt Q := by
  have hx : 0 ≤ Real.sqrt A / Real.sqrt B * Q :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hQ.le
  have hy : 0 ≤ Real.sqrt P * Real.sqrt Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ hx hy).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le,
    Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
  calc
    _ = (A * Q) / B * Q := by field_simp [hB.ne']
    _ = _ := by rw [h]; field_simp [hB.ne']
theorem normalizedFreshDensityFactor (F: FixedData) (P: PrimeGroups) (n: ℕ)
    {J m : ℕ} (ν : Pattern P J F.ell m) (a b : P.BigLabels (J + F.ell))
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (h : ν.matchesBig a b) :
    Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * tiltedFreshMass F n ν b =
      ν.freshMass b * (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b)) := by
  rw [tiltedFreshMass_density]
  have he := sqrt_density_balance
    (activeDensity F n a) (activeDensity F n b) (freshDensity F n ν a) (freshDensity F n ν b)
    (activeDensity_pos F n hb a) (activeDensity_pos F n hb b)
    (freshDensity_pos F n ν hb a) (freshDensity_pos F n ν hb b)
    (density_reversal F n ν a b h)
  calc
    _ = ν.freshMass b *
        (Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * freshDensity F n ν b) := by ring
    _ = _ := by rw [he]
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
theorem bigFreshMass_bounds {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g p, 1 ≤ mu g p ∧ mu g p ≤ 1 + eps) (a : P.BigLabels (J + ell)) :
    1 ≤ bigFreshMass ν mu a ∧
      bigFreshMass ν mu a ≤ (1 + eps) ^ ((J + ell) * Fintype.card P.BigGroup) := by
  have hlo (g : P.BigGroup) (i : Fin (J + ell)) :
      1 ≤ (if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) := by
    split_ifs
    · exact le_rfl
    · exact (hmu g _).1
  have hhi (g : P.BigGroup) (i : Fin (J + ell)) :
      (if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) ≤ 1 + eps := by
    split_ifs
    · linarith
    · exact (hmu g _).2
  have hlg (g : P.BigGroup) : 1 ≤
      ∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g (a g i) := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (J + ell) => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun i _ => hlo g i))
  refine ⟨?_, ?_⟩
  · simpa only [Finset.prod_const_one, bigFreshMass] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : P.BigGroup => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun g _ => hlg g))
  have hg (g : P.BigGroup) :
      (∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) ≤
        (1 + eps) ^ (J + ell) := by
    calc
      _ ≤ ∏ _ : Fin (J + ell), (1 + eps) := Finset.prod_le_prod₀
        (fun i _ => zero_le_one.trans (hlo g i)) (fun i _ => hhi g i)
      _ = _ := by simp
  calc
    _ ≤ ∏ _ : P.BigGroup, (1 + eps) ^ (J + ell) := Finset.prod_le_prod₀
      (fun g _ => Finset.prod_nonneg (fun i _ => zero_le_one.trans (hlo g i))) (fun g _ => hg g)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul]
theorem freshDensity_bounds (F: FixedData) (P: PrimeGroups) (n: ℕ) {J m: ℕ}
    (ν : Pattern P J F.ell m) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
    (a : P.BigLabels (J + F.ell)) :
    1 ≤ freshDensity F n ν a ∧
      freshDensity F n ν a ≤ (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) :=
  bigFreshMass_bounds ν (fun _ p => (baselinePrime F n p.val)⁻¹) eps he hmu a
theorem freshSqrtFactor_bounds (F: FixedData) (P: PrimeGroups) (n: ℕ) {J m: ℕ}
    (ν : Pattern P J F.ell m) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
    (a b : P.BigLabels (J + F.ell)) :
    1 ≤ Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ∧
      Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ≤
        (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) := by
  obtain ⟨ha0, ha1⟩ := freshDensity_bounds F P n ν eps he hmu a
  obtain ⟨hb0, hb1⟩ := freshDensity_bounds F P n ν eps he hmu b
  have hsa : 1 ≤ Real.sqrt (freshDensity F n ν a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha0
  have hsb : 1 ≤ Real.sqrt (freshDensity F n ν b) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb0
  refine ⟨by nlinarith, ?_⟩
  calc
    _ ≤ Real.sqrt ((1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup)) *
        Real.sqrt ((1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup)) :=
      mul_le_mul (Real.sqrt_le_sqrt ha1) (Real.sqrt_le_sqrt hb1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (pow_nonneg (by linarith) _)
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
theorem N_add_one_le (x: ℝ) (hL: 1 ≤ L x): (N x: ℝ) + 1 ≤ 5 * L x := by
  have hp : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (52 : ℝ) / 100 ≤ 1 by norm_num)
  have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hL) ((52 : ℝ) / 100))).le
  change (⌈(L x) ^ ((52 : ℝ) / 100)⌉₊ : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 at hc
  unfold N R
  push_cast
  linarith
theorem bigGroup_card (P: PrimeGroups): Fintype.card P.BigGroup = P.bigGroups.card := by
  rw [Fintype.card_subtype]
  rfl
theorem bigGroup_card_le (F: FixedData) (x: ℝ) (P: PrimeGroups)
    (hP : P.Admissible F x) (hL : 1 ≤ L x) :
    (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * L x := by
  rw [bigGroup_card]
  exact hP.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (zero_le_one.trans hL)) F.C₀_pos.le)
theorem bigPrime_lower (F: FixedData) (x: ℝ) (P: PrimeGroups) (hP: P.Admissible F x)
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  have hh : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
    simpa [g.property] using h
  exact hh.1
theorem density_power_error (eps: ℝ) (he: 0 ≤ eps) (q: ℕ) (ht: (q: ℝ) * eps ≤ 1) :
    1 ≤ (1 + eps) ^ q ∧ (1 + eps) ^ q - 1 ≤ 2 * q * eps ∧ (1 + eps) ^ q ≤ 3 := by
  have hlo : 1 ≤ (1 + eps) ^ q := one_le_pow₀ (by linarith)
  have hpow : (1 + eps) ^ q ≤ Real.exp ((q : ℝ) * eps) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp eps) q
  have ht0 : 0 ≤ (q : ℝ) * eps := mul_nonneg (Nat.cast_nonneg _) he
  have herr := Real.abs_exp_sub_one_le (x := (q : ℝ) * eps)
    (by simpa only [abs_of_nonneg ht0] using ht)
  have hexp : 0 ≤ Real.exp ((q : ℝ) * eps) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht0)
  rw [abs_of_nonneg hexp, abs_of_nonneg ht0] at herr
  refine ⟨hlo, ?_, ?_⟩ <;> nlinarith
theorem eventually_polynomial_exp (c: ℝ) (hc: 0 < c) (K s E: ℝ) :
    ∀ᶠ x : ℝ in atTop, K * (L x) ^ s / Real.exp ((L x) ^ c) ≤ (L x) ^ (-E) := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x => (L x) ^ c) atTop atTop := (tendsto_rpow_atTop hc).comp hlog
  have hlim := (tendsto_exp_div_rpow_atTop ((s + E) / c)).comp hpow
  filter_upwards [hlim.eventually (eventually_ge_atTop K), hlog.eventually (eventually_ge_atTop 1)] with x hx hL
  have hp : 0 < L x := zero_lt_one.trans_le hL
  have hpc : 0 ≤ L x := hp.le
  have heq : ((L x) ^ c) ^ ((s + E) / c) = (L x) ^ (s + E) := by
    rw [← Real.rpow_mul hpc]
    congr 1
    field_simp [hc.ne']
  change K ≤ Real.exp ((L x) ^ c) / ((L x) ^ c) ^ ((s + E) / c) at hx
  rw [heq] at hx
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hp (s + E))).mp hx
  rw [Real.rpow_add hp] at h
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [Real.rpow_neg hp.le, mul_comm ((L x) ^ E)⁻¹]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hp E)).mpr (by simpa only [mul_assoc] using h)
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def patternAmplitude (A: Model F P J m) (v: Fin A.patternCount): ℝ :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
theorem coefficient_norm_le_amplitude (A: Model F P J m) (v: Fin A.patternCount)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤ patternAmplitude A v := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨(a, b, u), rfl⟩
theorem patternAmplitude_nonneg (A: Model F P J m) (v: Fin A.patternCount) :
    0 ≤ patternAmplitude A v := by
  classical
  let T := P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J
  cases isEmpty_or_nonempty T with
  | inl h =>
    let : IsEmpty T := h
    have hr : Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      ext x
      simp
    change 0 ≤ sSup (Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
    rw [hr]
    simp
  | inr h =>
    obtain ⟨a, b, u⟩ := h.some
    exact (norm_nonneg _).trans (coefficient_norm_le_amplitude A v a b u)
theorem sum_patternAmplitude (A: Model F P J m) :
    (∑ v : Fin A.patternCount, patternAmplitude A v) = A.patternMass := rfl
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph Erdos821.S2Core
theorem normBound_probability_mixture {α δ: Type*} [Fintype α] [Fintype δ]
    (mass : α → ℝ) (R : δ → α → α → ℝ) (amplitude : δ → ℝ) (K : α → α → ℂ)
    (hm : ∀ a, 0 ≤ mass a) (hR : ∀ d a b, 0 ≤ R d a b)
    (ha : ∀ d, 0 ≤ amplitude d)
    (hrow : ∀ d a, (∑ b, R d a b) = 1)
    (hrev : ∀ d a b, mass a * R d a b = mass b * R d b a)
    (hK : ∀ a b, ‖K a b‖ ≤ ∑ d, amplitude d * R d a b) :
    NormBound mass K (∑ d, amplitude d) := by
  have hC : 0 ≤ ∑ d, amplitude d := Finset.sum_nonneg (fun d _ => ha d)
  have hb := finite_support_schur mass (fun _ => 1) K
    (∑ d, amplitude d) (∑ d, amplitude d) hm (fun _ => zero_lt_one) hC hC
  have hr (a : α) (t : Finset α) : ∑ b ∈ t, ‖K a b‖ * (1 : ℝ) ≤ (∑ d, amplitude d) * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ b ∈ t, ∑ d, amplitude d * R d a b := Finset.sum_le_sum (fun b _ => hK a b)
      _ ≤ ∑ b, ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg (fun b => Finset.sum_nonneg (fun d _ => mul_nonneg (ha d) (hR d a b)))
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hrow, mul_one]
  have hc (b : α) (s : Finset α) :
      ∑ a ∈ s, mass a * ‖K a b‖ * 1 ≤ (∑ d, amplitude d) * mass b * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ a ∈ s, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hK a b) (hm a))
      _ ≤ ∑ a, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg (fun a => mul_nonneg (hm a)
          (Finset.sum_nonneg (fun d _ => mul_nonneg (ha d) (hR d a b))))
      _ = ∑ d, amplitude d * (mass b * ∑ a, R d b a) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = amplitude d * (mass a * R d a b) := by ring
          _ = _ := by rw [hrev]
      _ = _ := by simp only [hrow, mul_one, Finset.sum_mul]
  simpa only [Real.sqrt_mul_self hC] using hb hr hc
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def idealMultiplierRaw (A: Model F P J m) (theta: ℝ)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (a b : P.BigLabels (J + F.ell)) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
        (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
        phase (theta * ((A.pattern v).DBig a u : ℝ)) * w v a b u else 0
theorem phase_norm (theta: ℝ): ‖phase theta‖ = 1 := by
  have h2 : Complex.im (2 : ℂ) = 0 := rfl
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    h2, mul_zero, zero_mul, mul_one, add_zero, sub_zero, Real.exp_zero]
theorem freshMass_nonneg (ν: Pattern P J F.ell m) (b: P.BigLabels (J + F.ell)) :
    0 ≤ ν.freshMass b := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact zero_le_one
  · exact (mu_pos g.val _).le
theorem bigAuxMass_nonneg (ν: Pattern P J F.ell m) (u: P.BigAux J) :
    0 ≤ ν.bigAuxMass u := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  exact (mu_pos g.val _).le
theorem idealMultiplierRaw_sub_one (A: Model F P J m) (theta: ℝ)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (a b : P.BigLabels (J + F.ell)) :
    idealMultiplierRaw A theta w a b - A.idealRaw theta a b =
      idealMultiplierRaw A theta (fun v a b u => w v a b u - 1) a b := by
  simp only [idealMultiplierRaw, Model.idealRaw, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b
  · simp only [ite_eq_left h, mul_sub, mul_one]
  · simp only [ite_eq_right h, sub_self]
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
theorem productMass_coordinate_sum {I: Type*} [Fintype I] [DecidableEq I]
    {alpha : I → Type*} [∀ i, Fintype (alpha i)] (mu : ∀ i, alpha i → ℝ)
    (hmu : ∀ i, (∑ x, mu i x) = 1) (i : I) (f : alpha i → ℝ) :
    (∑ a : ∀ j, alpha j, productMass mu a * f (a i)) = ∑ x, mu i x * f x := by
  let w (j : I) (x : alpha j) : ℝ := mu j x * if h : j = i then f (h ▸ x) else 1
  have hp (a : ∀ j, alpha j) : productMass mu a * f (a i) = ∏ j, w j (a j) := by
    simp only [w, Finset.prod_mul_distrib]
    congr 1
    symm
    calc
      _ = (if h : i = i then f (h ▸ a i) else 1) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          simp only [dite_eq_right hji]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = _ := by simp
  simp only [hp]
  rw [← Fintype.prod_sum w]
  calc
    _ = ∑ x, w i x := by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simp only [w, dite_eq_right hji, mul_one, hmu]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _ = _ := by simp [w]
theorem bigAuxMass_marginal {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) (g : P.BigGroup) (i : Fin J)
    (q : P.Prime g.val) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0)) = P.mu g.val q := by
  have h := productMass_coordinate_sum
    (fun z : P.BigGroup × Fin J => P.mu z.1.val)
    (fun z => mu_sum z.1.val (hV z.1)) (g, i) (fun p => if p = q then 1 else 0)
  have hs := Equiv.sum_comp (flattenBigLabels P J)
    (fun u => productMass (fun z : P.BigGroup × Fin J => P.mu z.1.val) u *
      (if u (g, i) = q then 1 else 0))
  have hh := hs.trans h
  simp only [productMass, Fintype.prod_prod_type, flattenBigLabels, Equiv.coe_fn_mk] at hh
  change (∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0)) =
    (∑ x : P.Prime g.val, P.mu g.val x * (if x = q then 1 else 0)) at hh
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh
theorem bigBan_indicator_le {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (a b : P.BigLabels (J + ell)) (u : P.BigAux J) :
    (if bigBan ν a b u then (0 : ℝ) else 1) ≤
      ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + ell),
        ((if u g i = a g j then (1 : ℝ) else 0) + (if u g i = b g j then 1 else 0)) := by
  have hn (g : P.BigGroup) (i : Fin J) (j : Fin (J + ell)) :
      0 ≤ (if u g i = a g j then (1 : ℝ) else 0) + (if u g i = b g j then 1 else 0) := by
    positivity
  by_cases h : bigBan ν a b u
  · simp only [ite_eq_left h]
    exact Finset.sum_nonneg (fun g _ => Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hn g i j)))
  · simp only [ite_eq_right h]
    unfold bigBan at h
    push Not at h
    obtain ⟨g, i, _, j, hbad⟩ := h
    have hs : 1 ≤ (if u g i = a g j then (1 : ℝ) else 0) +
        (if u g i = b g j then 1 else 0) := by
      by_cases ha : u g i = a g j
      · simp only [ite_eq_left ha]
        have hz : 0 ≤ (if u g i = b g j then (1 : ℝ) else 0) := by positivity
        linarith
      · simp only [ite_eq_right ha, ite_eq_left (hbad ha)]; norm_num
    exact hs.trans ((Finset.single_le_sum (fun z _ => hn g i z) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun t _ => hn g z t))
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun t _ =>
          Finset.sum_nonneg (fun s _ => hn z t s))) (Finset.mem_univ g))))
theorem bigAuxMass_ban_probability {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) (atom : ℝ)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (a b : P.BigLabels (J + ell)) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * (if bigBan ν a b u then 0 else 1)) ≤
      (Fintype.card P.BigGroup : ℝ) * J * (J + ell) * (2 * atom) := by
  have hn (u : P.BigAux J) : 0 ≤ ν.bigAuxMass u := by
    exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => (mu_pos g.val (u g i)).le))
  calc
    _ ≤ ∑ u : P.BigAux J, ν.bigAuxMass u *
        ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + ell),
          ((if u g i = a g j then (1 : ℝ) else 0) + (if u g i = b g j then 1 else 0)) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (bigBan_indicator_le ν a b u)
        (hn u))
    _ = ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + ell),
        (P.mu g.val (a g j) + P.mu g.val (b g j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_add, Finset.sum_add_distrib]
      rw [bigAuxMass_marginal ν hV, bigAuxMass_marginal ν hV]
    _ ≤ ∑ _ : P.BigGroup, ∑ _ : Fin J, ∑ _ : Fin (J + ell), 2 * atom := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have ha := hatom g (a g j)
      have hb := hatom g (b g j)
      linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]; ring
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem idealMultiplierRaw_norm_le_average (A: Model F P J m) (theta delta: ℝ)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (hw : ∀ v a b, (∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖) ≤ delta)
    (a b : P.BigLabels (J + F.ell)) :
    ‖idealMultiplierRaw A theta w a b‖ ≤
      ∑ v : Fin A.patternCount, (delta * patternAmplitude A v) *
        (if (A.pattern v).matchesBig a b then (A.pattern v).freshMass b else 0) := by
  unfold idealMultiplierRaw
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro v _
  by_cases h : (A.pattern v).matchesBig a b
  · simp only [ite_eq_left h]
    calc
      _ ≤ ∑ u : P.BigAux J, ‖((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
          (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
          phase (theta * ((A.pattern v).DBig a u : ℝ)) * w v a b u‖ := norm_sum_le _ _
      _ ≤ ∑ u : P.BigAux J, ((A.pattern v).bigAuxMass u * ‖w v a b u‖) *
          (patternAmplitude A v * (A.pattern v).freshMass b) := by
        apply Finset.sum_le_sum
        intro u _
        have hu := bigAuxMass_nonneg (A.pattern v) u
        have hf := freshMass_nonneg (A.pattern v) b
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu, abs_of_nonneg hf, imaginaryPower_norm, phase_norm, mul_one]
        have hh := mul_le_mul_of_nonneg_left (coefficient_norm_le_amplitude A v a b u)
          (mul_nonneg (mul_nonneg hu hf) (norm_nonneg (w v a b u)))
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
      _ = (∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖) *
          (patternAmplitude A v * (A.pattern v).freshMass b) := by rw [Finset.sum_mul]
      _ ≤ delta * (patternAmplitude A v * (A.pattern v).freshMass b) :=
        mul_le_mul_of_nonneg_right (hw v a b)
          (mul_nonneg (patternAmplitude_nonneg A v) (freshMass_nonneg (A.pattern v) b))
      _ = _ := by ring
  · simp only [ite_eq_right h, Finset.sum_const_zero, norm_zero, mul_zero, le_refl]
theorem normBound_idealMultiplierRaw_average (A: Model F P J m) (theta delta: ℝ) (hd: 0 ≤ delta)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (hw : ∀ v a b, (∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖) ≤ delta)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) :
    NormBound P.idealMass (idealMultiplierRaw A theta w) (delta * A.patternMass) := by
  let R (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) : ℝ :=
    if (A.pattern v).matchesBig a b then (A.pattern v).freshMass b else 0
  have hm (a : P.BigLabels (J + F.ell)) : 0 ≤ P.idealMass a := by
    apply Finset.prod_nonneg
    intro g _
    exact Finset.prod_nonneg (fun i _ => (mu_pos g.val _).le)
  have hR (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) : 0 ≤ R v a b := by
    unfold R
    split_ifs
    · exact freshMass_nonneg (A.pattern v) b
    · exact le_refl 0
  have hrow (v : Fin A.patternCount) (a : P.BigLabels (J + F.ell)) : (∑ b, R v a b) = 1 := by
    exact bigFreshMass_row_sum (A.pattern v) (fun g p => P.mu g.val p)
      (fun g => mu_sum g.val (hV g)) a
  have hrev (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) :
      P.idealMass a * R v a b = P.idealMass b * R v b a := by
    have hs : (A.pattern v).matchesBig a b ↔ (A.pattern v).matchesBig b a := by
      unfold Pattern.matchesBig
      exact forall_congr' (fun g => forall_congr' (fun i => imp_congr_right (fun _ => eq_comm)))
    by_cases h : (A.pattern v).matchesBig a b
    · simp only [R, ite_eq_left h, ite_eq_left (hs.mp h)]
      exact bigFreshMass_reversal (A.pattern v) (fun g p => P.mu g.val p) a b h
    · simp only [R, ite_eq_right h, ite_eq_right (fun hh => h (hs.mpr hh)), mul_zero]
  have h := normBound_probability_mixture P.idealMass R (fun v => delta * patternAmplitude A v)
    (idealMultiplierRaw A theta w) hm hR
    (fun v => mul_nonneg hd (patternAmplitude_nonneg A v)) hrow hrev
    (idealMultiplierRaw_norm_le_average A theta delta w hw)
  simpa only [← Finset.mul_sum, sum_patternAmplitude] using h
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups} {M: ℕ}
def bigPermutationEquiv (p: P.BigPermutations M): P.BigLabels M ≃ P.BigLabels M where
  toFun := P.actBig p
  invFun := P.actBig (fun g => (p g).symm)
  left_inv := by intro a; funext g i; simp [PrimeGroups.actBig]
  right_inv := by intro a; funext g i; simp [PrimeGroups.actBig]
def averageBigKernel (K: P.BigLabels M → P.BigLabels M → ℂ) (a b: P.BigLabels M): ℂ :=
  bigSymmetryFactor P M * ∑ p : P.BigPermutations M, ∑ q : P.BigPermutations M,
    K (P.actBig p a) (P.actBig q b)
theorem normBound_averageBigKernel (mass: P.BigLabels M → ℝ)
    (K : P.BigLabels M → P.BigLabels M → ℂ) (C : ℝ)
    (hm : ∀ p : P.BigPermutations M, ∀ a, mass (P.actBig p a) = mass a)
    (hK : NormBound mass K C) : NormBound mass (averageBigKernel K) C := by
  let T := P.BigPermutations M × P.BigPermutations M
  let w : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ t, 0 ≤ w t := fun _ => inv_nonneg.mpr hn.le
  have hw1 : (∑ t : T, w t) = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hrel (t : T) : NormBound mass (fun a b => K (P.actBig t.1 a) (P.actBig t.2 b)) C :=
    normBound_relabel mass K C hK (bigPermutationEquiv t.1) (bigPermutationEquiv t.2)
      (hm t.1) (hm t.2)
  have h := normBound_convex_sum mass
    (fun t : T => fun a b => K (P.actBig t.1 a) (P.actBig t.2 b)) w C hw hw1 hrel
  have he : (fun a b => ∑ t : T, (w t : ℂ) * K (P.actBig t.1 a) (P.actBig t.2 b)) =
      averageBigKernel K := by
    funext a b
    simp only [w, T, Fintype.card_prod, Nat.cast_mul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Fintype.sum_prod_type,
      averageBigKernel, bigSymmetryFactor, pow_two, Finset.mul_sum]
  rw [he] at h
  exact h
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def cleanBigMultiplier (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) : ℂ :=
  (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) : ℝ) *
    (if bigBan ν a b u then 1 else 0)
theorem cleanBigMultiplier_average_error (F: FixedData) (n: ℕ)
    (ν : Pattern P J F.ell m) (D atom : ℝ) (hD : 1 ≤ D)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ a b, 1 ≤ Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ∧
      Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ≤ D)
    (a b : P.BigLabels (J + F.ell)) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * ‖cleanBigMultiplier F n ν a b u - 1‖) ≤
      (D - 1) + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom)) := by
  have hs := hsqrt a b
  have hp (u : P.BigAux J) : ‖cleanBigMultiplier F n ν a b u - 1‖ ≤
      (D - 1) + D * (if bigBan ν a b u then (0 : ℝ) else 1) := by
    by_cases h : bigBan ν a b u
    · simp only [cleanBigMultiplier, ite_eq_left h, mul_one, mul_zero, add_zero]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤
        Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) - 1)]
      linarith
    · simp only [cleanBigMultiplier, ite_eq_right h, mul_zero, zero_sub, norm_neg, norm_one, mul_one]
      linarith
  calc
    _ ≤ ∑ u : P.BigAux J, ν.bigAuxMass u *
        ((D - 1) + D * (if bigBan ν a b u then (0 : ℝ) else 1)) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hp u) (bigAuxMass_nonneg ν u))
    _ = (D - 1) + D * ∑ u : P.BigAux J, ν.bigAuxMass u *
        (if bigBan ν a b u then (0 : ℝ) else 1) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, bigAuxMass_sum ν hV,
        one_mul, mul_left_comm, ← Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (bigAuxMass_ban_probability ν hV atom hatom a b) (zero_le_one.trans hD)) _
theorem normalizedTiltedBannedRaw_forward (A: Model F P J m) (n: ℕ) (theta: ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    densityNormalizedKernel (activeDensity F n) (tiltedBannedRaw A n theta true) =
      idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n (A.pattern v)) := by
  funext a b
  simp only [densityNormalizedKernel, tiltedBannedRaw, idealMultiplierRaw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases hm : (A.pattern v).matchesBig a b
  · by_cases hban : bigBan (A.pattern v) a b u
    · have hg : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u := ⟨hm, hban⟩
      simp only [ite_eq_left hm, ite_eq_left hg, cleanBigMultiplier, ite_eq_left hban,
        mul_one, bigSignedCoefficient, ite_true]
      have h := normalizedFreshDensityFactor F P n (A.pattern v) a b hb hm
      have hc : ((Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) *
          tiltedFreshMass F n (A.pattern v) b : ℝ) : ℂ) =
          ((A.pattern v).freshMass b : ℂ) *
            (Real.sqrt (freshDensity F n (A.pattern v) a) *
              Real.sqrt (freshDensity F n (A.pattern v) b) : ℝ) := by
        exact_mod_cast h
      simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc ⊢
      calc
        _ = (((A.pattern v).bigAuxMass u : ℂ) *
            ((Real.sqrt (activeDensity F n a) : ℂ) / (Real.sqrt (activeDensity F n b) : ℂ) *
              (tiltedFreshMass F n (A.pattern v) b : ℂ))) *
            ((A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta) *
            phase (theta * ((A.pattern v).DBig a u : ℝ)) := by ring
        _ = _ := by rw [hc]; ring
    · have hg : ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u) := fun h => hban h.2
      simp only [ite_eq_left hm, ite_eq_right hg, cleanBigMultiplier, ite_eq_right hban, mul_zero]
  · have hg : ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u) := fun h => hm h.1
    simp only [ite_eq_right hm, ite_eq_right hg, mul_zero]
theorem densityNormalizedKernel_averageBig (n: ℕ)
    (K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    densityNormalizedKernel (activeDensity F n) (averageBigKernel K) =
      averageBigKernel (densityNormalizedKernel (activeDensity F n) K) := by
  funext a b
  simp only [densityNormalizedKernel, averageBigKernel, activeDensity_actBig,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring
theorem averageBigKernel_sub (K H: P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    averageBigKernel (fun a b => K a b - H a b) =
      fun a b => averageBigKernel K a b - averageBigKernel H a b := by
  funext a b
  simp only [averageBigKernel, Finset.sum_sub_distrib, mul_sub]
theorem normBound_tiltedBannedKernel_forward (A: Model F P J m) (n: ℕ) (theta C D atom: ℝ)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : NormBound P.idealMass (A.idealKernel theta) C) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta true)
      (C + ((D - 1) + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass) := by
  let delta := (D - 1) + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))
  have hd : 0 ≤ delta := by unfold delta; positivity
  have herr := normBound_idealMultiplierRaw_average A theta delta hd
    (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1)
    (fun v a b => cleanBigMultiplier_average_error F n (A.pattern v) D atom hD hV hatom
      (hsqrt v) a b) hV
  have havg := normBound_averageBigKernel P.idealMass _ _
    (fun p a => bigProductMass_actBig (fun g q => P.mu g.val q) p a) herr
  have he : averageBigKernel
      (idealMultiplierRaw A theta (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1)) =
      fun a b => densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b -
        A.idealKernel theta a b := by
    have hraw : idealMultiplierRaw A theta
        (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1) =
        fun a b => idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n (A.pattern v)) a b -
          A.idealRaw theta a b := by
      funext a b
      exact (idealMultiplierRaw_sub_one A theta (fun v => cleanBigMultiplier F n (A.pattern v)) a b).symm
    rw [hraw, averageBigKernel_sub]
    rw [← normalizedTiltedBannedRaw_forward A n theta hb, ← densityNormalizedKernel_averageBig]
    rfl
  rw [he] at havg
  have hadd := Erdos821.S2Core.normBound_add P.idealMass (A.idealKernel theta) _ C
    (delta * A.patternMass) hideal havg
  have hn : NormBound P.idealMass
      (densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true))
      (C + delta * A.patternMass) := by
    have hk : (fun a b => A.idealKernel theta a b +
        (densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b -
          A.idealKernel theta a b)) =
        densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) := by
      funext a b
      ring
    rw [hk] at hadd
    exact hadd
  have ht := normBound_density_identification P.idealMass (activeDensity F n)
    (tiltedBannedKernel A n theta true) _ (activeDensity_pos F n hb) hn
  simpa only [← tiltedIdealMass_density] using ht
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
def weightedAdjoint {α: Type*} (mass: α → ℝ) (K: α → α → ℂ) (a b: α): ℂ :=
  ((mass b / mass a : ℝ) : ℂ) * star (K b a)
theorem normBound_weightedAdjoint {α: Type*} (mass: α → ℝ) (K: α → α → ℂ)
    (C : ℝ) (hm : ∀ a, mass a ≠ 0) (hK : NormBound mass K C) :
    NormBound mass (weightedAdjoint mass K) C := by
  intro s t f g
  have h := hK t s g f
  have hform : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * star (f a) * weightedAdjoint mass K a b * g b) =
      star (∑ b ∈ t, ∑ a ∈ s, (mass b : ℂ) * star (g b) * K b a * f a) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    unfold weightedAdjoint
    have hma : (mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hm a)
    simp only [Complex.ofReal_div, Complex.star_def]
    simp only [starRingEnd_apply]
    field_simp [hma]
  rw [hform, norm_star]
  have heq : C * Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) *
      Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) =
      C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by ring
  exact h.trans_eq heq
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem phase_star (theta: ℝ): star (phase theta) = phase (-theta) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring
theorem bigBan_comm (ν: Pattern P J F.ell m) (a b: P.BigLabels (J + F.ell)) (u: P.BigAux J) :
    bigBan ν a b u ↔ bigBan ν b a u := by
  unfold bigBan
  exact forall_congr' (fun _ => forall_congr' (fun _ => imp_congr_right
    (fun _ => forall_congr' (fun _ => and_comm))))
theorem tiltedIdealMass_pos (F: FixedData) (n: ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < tiltedIdealMass F n a := by
  exact Finset.prod_pos (fun g _ => Finset.prod_pos (fun i _ =>
    tiltedMu_pos F P n g.val (a g i) (hb g _)))
theorem tiltedFreshMass_reversal (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (h : ν.matchesBig a b) :
    tiltedIdealMass F n a * tiltedFreshMass F n ν b =
      tiltedIdealMass F n b * tiltedFreshMass F n ν a :=
  bigFreshMass_reversal ν (fun g q => tiltedMu F P n g.val q) a b h
theorem tiltedBannedRaw_backward (A: Model F P J m) (n: ℕ) (theta: ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    tiltedBannedRaw A n theta false =
      weightedAdjoint (tiltedIdealMass F n) (tiltedBannedRaw A n (-theta) true) := by
  funext a b
  simp only [tiltedBannedRaw, weightedAdjoint, star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  have hmatches : (A.pattern v).matchesBig a b ↔ (A.pattern v).matchesBig b a := by
    unfold Pattern.matchesBig
    exact forall_congr' (fun _ => forall_congr' (fun _ => imp_congr_right (fun _ => eq_comm)))
  have hg : ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u) ↔
      ((A.pattern v).matchesBig b a ∧ bigBan (A.pattern v) b a u) :=
    and_congr hmatches (bigBan_comm (A.pattern v) a b u)
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · have hs (t : ℝ) : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [ite_eq_left h, ite_eq_left (hg.mp h)]
    simp only [bigSignedCoefficient, Bool.false_eq_true, ite_false, ite_true]
    simp only [star_mul, phase_star, hs]
    rw [← DBig_eq_of_matches (A.pattern v) a b u h.1]
    have hr : (tiltedIdealMass F n b / tiltedIdealMass F n a) * tiltedFreshMass F n (A.pattern v) a =
        tiltedFreshMass F n (A.pattern v) b := by
      have hm := (tiltedIdealMass_pos F n hb a).ne'
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hm).mpr
      simpa only [mul_comm] using (tiltedFreshMass_reversal F n (A.pattern v) a b h.1).symm
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc
    simp only [neg_mul, neg_neg, Complex.ofReal_mul, Complex.ofReal_div]
    calc
      _ = ((A.pattern v).bigAuxMass u : ℂ) * (tiltedFreshMass F n (A.pattern v) b : ℂ) *
          star ((A.pattern v).coefficient b a u * imaginaryPower ((A.pattern v).DBig a u) A.zeta) *
          phase (theta * ((A.pattern v).DBig a u : ℝ)) := by simp only [star_mul]
      _ = _ := by rw [← hc]; simp only [star_mul]; ring
  · simp only [ite_eq_right h, ite_eq_right (fun hh => h (hg.mpr hh)), star_zero, mul_zero]
theorem weightedAdjoint_averageBig (mass: P.BigLabels (J + F.ell) → ℝ)
    (K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ)
    (hm : ∀ p : P.BigPermutations (J + F.ell), ∀ a, mass (P.actBig p a) = mass a) :
    weightedAdjoint mass (averageBigKernel K) = averageBigKernel (weightedAdjoint mass K) := by
  funext a b
  simp only [weightedAdjoint, averageBigKernel, star_mul, star_sum, Finset.mul_sum, hm]
  have hs : star (bigSymmetryFactor P (J + F.ell)) = bigSymmetryFactor P (J + F.ell) := by
    simp only [bigSymmetryFactor, map_inv₀, map_pow, Complex.star_def, Complex.conj_natCast]
  rw [hs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring
theorem tiltedBannedKernel_backward (A: Model F P J m) (n: ℕ) (theta: ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    tiltedBannedKernel A n theta false =
      weightedAdjoint (tiltedIdealMass F n) (tiltedBannedKernel A n (-theta) true) := by
  change averageBigKernel (tiltedBannedRaw A n theta false) =
    weightedAdjoint (tiltedIdealMass F n) (averageBigKernel (tiltedBannedRaw A n (-theta) true))
  rw [tiltedBannedRaw_backward A n theta hb,
    weightedAdjoint_averageBig _ _ (tiltedIdealMass_actBig F n)]
end Erdos821.P3Clean
end
end

section
noncomputable section
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem normBound_tiltedBannedKernel (A: Model F P J m) (n: ℕ) (C D atom: ℝ)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : ∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) C)
    (theta : ℝ) (forward : Bool) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta forward)
      (C + ((D - 1) + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass) := by
  cases forward with
  | false =>
    rw [tiltedBannedKernel_backward A n theta hb]
    exact normBound_weightedAdjoint _ _ _ (fun a => (tiltedIdealMass_pos F n hb a).ne')
      (normBound_tiltedBannedKernel_forward A n (-theta) C D atom hD hat hV hb hatom hsqrt (hideal (-theta)))
  | true =>
    exact normBound_tiltedBannedKernel_forward A n theta C D atom hD hat hV hb hatom hsqrt (hideal theta)
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
def comparisonPolynomial (F: FixedData) (J: ℕ): ℝ :=
  20 * (J + F.ell) * F.C₀ + 6 * F.C₀ * J * (J + F.ell) / F.vMin
theorem comparisonPolynomial_nonneg (F: FixedData) (J: ℕ): 0 ≤ comparisonPolynomial F J := by
  have hC := F.C₀_pos
  have hv := F.vMin_pos
  unfold comparisonPolynomial
  positivity
theorem eventually_tiltedBanned_norm (F: FixedData) (J m: ℕ) (C₁ Eid: ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      (0 < L x ∧ (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F (N x) p.val)) ∧
      ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
        (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) ((L x) ^ (-Eid))) →
        ∀ theta : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F (N x)) (tiltedBannedKernel A (N x) theta forward)
            (2 * (L x) ^ (-Eid)) := by
  have hC₀ := F.C₀_pos
  have hv := F.vMin_pos
  have hPolynomial := comparisonPolynomial_nonneg F J
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hprime := eventually_polynomial_exp F.c hc 10 1 0
  have hsmall := eventually_polynomial_exp F.c hc (10 * (J + F.ell) * F.C₀) 2 0
  have herr := eventually_polynomial_exp F.c hc (comparisonPolynomial F J) (2 + C₁) Eid
  have hall : ∀ᶠ x : ℝ in atTop,
      1 ≤ L x ∧ 10 * L x / Real.exp ((L x) ^ F.c) ≤ 1 ∧
      (10 * (J + F.ell) * F.C₀) * (L x) ^ (2 : ℕ) / Real.exp ((L x) ^ F.c) ≤ 1 ∧
      comparisonPolynomial F J * (L x) ^ (2 + C₁) / Real.exp ((L x) ^ F.c) ≤ (L x) ^ (-Eid) := by
    filter_upwards [hL, hprime, hsmall, herr] with x hL hp hs he
    exact ⟨hL, by simpa only [Real.rpow_one, neg_zero, Real.rpow_zero] using hp,
      by simpa only [Real.rpow_two, neg_zero, Real.rpow_zero] using hs, he⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hall
  refine ⟨x₀, ?_⟩
  intro x hx P hP
  obtain ⟨hL1, hprime, hsmall, herr⟩ := hx₀ x hx
  have hLpos : 0 < L x := zero_lt_one.trans_le hL1
  let pstar := Real.exp ((L x) ^ F.c)
  let t := pstar⁻¹
  have hpstar : 0 < pstar := Real.exp_pos _
  have ht : 0 < t := inv_pos.mpr hpstar
  have hG := bigGroup_card_le F x P hP hL1
  have hN := N_add_one_le x hL1
  have hpbound : 10 * L x ≤ pstar := by
    exact (div_le_one hpstar).mp hprime
  have hV (g : P.Group) : 0 < P.V g := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hbase (g : P.BigGroup) (p : P.Prime g.val) :
      0 < baselinePrime F (N x) p.val ∧ 1 ≤ (baselinePrime F (N x) p.val)⁻¹ ∧
        (baselinePrime F (N x) p.val)⁻¹ ≤ 1 + 10 * L x * t := by
    have hpl := bigPrime_lower F x P hP g p
    have hpp : 0 < (p.val : ℝ) := hpstar.trans_le hpl
    have hn : 2 * (N x + 1) ≤ p.val := by
      have hnR : 2 * ((N x : ℝ) + 1) ≤ (p.val : ℝ) := by linarith
      exact_mod_cast hnR
    obtain ⟨hb, h1, h2⟩ := baselinePrime_bounds F (N x) p.val (P.prime g.val p.val p.property).pos hn
    have hinv : (p.val : ℝ)⁻¹ ≤ t := (inv_le_inv₀ hpp hpstar).mpr hpl
    have hfrac : 2 * ((N x + 1 : ℕ) : ℝ) / p.val ≤ 10 * L x * t := by
      have hnum : 2 * ((N x + 1 : ℕ) : ℝ) ≤ 10 * L x := by push_cast; linarith
      exact (by simpa only [div_eq_mul_inv] using
        mul_le_mul hnum hinv (inv_nonneg.mpr hpp.le) (by positivity : 0 ≤ 10 * L x))
    exact ⟨hb, h1, h2.trans (by linarith)⟩
  have hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F (N x) p.val :=
    fun g p => (hbase g p).1
  refine ⟨⟨hLpos, hb⟩, ?_⟩
  intro A hpat hideal theta forward
  let eps := 10 * L x * t
  let atom := F.vMin⁻¹ * t
  let q := (J + F.ell) * Fintype.card P.BigGroup
  let D := (1 + eps) ^ q
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hatom0 : 0 ≤ atom := by dsimp [atom]; positivity
  have hatom (g : P.BigGroup) (p : P.Prime g.val) : P.mu g.val p ≤ atom := by
    have hden : F.vMin * pstar ≤ P.V g.val * (p.val : ℝ) :=
      mul_le_mul (hP.2.2.2.2.1 g.val).1 (bigPrime_lower F x P hP g p)
        hpstar.le (hV g.val).le
    have hi := (inv_le_inv₀
      (mul_pos (hV g.val) (hpstar.trans_le (bigPrime_lower F x P hP g p)))
      (mul_pos F.vMin_pos hpstar)).mpr hden
    simpa only [PrimeGroups.mu, atom, t, mul_inv_rev, mul_comm] using hi
  have hqeps : (q : ℝ) * eps ≤ (10 * (J + F.ell) * F.C₀) * (L x) ^ (2 : ℕ) * t := by
    have h := mul_le_mul_of_nonneg_left hG
      (show 0 ≤ 10 * ((J + F.ell : ℕ) : ℝ) * L x * t by positivity)
    dsimp [q, eps]
    push_cast at h ⊢
    nlinarith only [h]
  have hqt : (q : ℝ) * eps ≤ 1 := hqeps.trans (by simpa only [div_eq_mul_inv, t] using hsmall)
  obtain ⟨hD, hDe, hD3⟩ := density_power_error eps heps q hqt
  have hsqrt (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) :
      1 ≤ Real.sqrt (freshDensity F (N x) (A.pattern v) a) * Real.sqrt (freshDensity F (N x) (A.pattern v) b) ∧
        Real.sqrt (freshDensity F (N x) (A.pattern v) a) * Real.sqrt (freshDensity F (N x) (A.pattern v) b) ≤ D :=
    freshSqrtFactor_bounds F P (N x) (A.pattern v) eps heps (fun g p => (hbase g p).2) a b
  let banCost := (Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom)
  have hban0 : 0 ≤ banCost := by dsimp [banCost]; positivity
  have hLsq : L x ≤ (L x) ^ (2 : ℕ) := by nlinarith
  have hban : 3 * banCost ≤
      (6 * F.C₀ * J * (J + F.ell) / F.vMin) * (L x) ^ (2 : ℕ) * t := by
    have hGs : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * (L x) ^ (2 : ℕ) :=
      hG.trans (mul_le_mul_of_nonneg_left hLsq F.C₀_pos.le)
    have h := mul_le_mul_of_nonneg_left hGs
      (show 0 ≤ 6 * (J : ℝ) * (J + F.ell : ℕ) * F.vMin⁻¹ * t by positivity)
    dsimp [banCost, atom]
    push_cast at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  have hdelta : (D - 1) + D * banCost ≤
      comparisonPolynomial F J * (L x) ^ (2 : ℕ) * t := by
    have hfirst : D - 1 ≤ (20 * (J + F.ell) * F.C₀) * (L x) ^ (2 : ℕ) * t :=
      hDe.trans (by nlinarith only [hqeps])
    have hsecond := (mul_le_mul_of_nonneg_right hD3 hban0).trans hban
    dsimp [comparisonPolynomial]
    nlinarith only [hfirst, hsecond]
  have hdelta0 : 0 ≤ (D - 1) + D * banCost := by positivity
  have hp0 : 0 ≤ A.patternMass := by rw [← sum_patternAmplitude]; exact Finset.sum_nonneg (fun v _ => patternAmplitude_nonneg A v)
  have herror : ((D - 1) + D * banCost) * A.patternMass ≤ (L x) ^ (-Eid) := by
    calc
      _ ≤ (comparisonPolynomial F J * (L x) ^ (2 : ℕ) * t) * (L x) ^ C₁ :=
        mul_le_mul hdelta hpat hp0 (by positivity)
      _ = comparisonPolynomial F J * (L x) ^ (2 + C₁) / pstar := by
        rw [Real.rpow_add hLpos, Real.rpow_two]
        dsimp [t]
        ring
      _ ≤ _ := herr
  have hnorm := normBound_tiltedBannedKernel A (N x) ((L x) ^ (-Eid)) D atom hD hatom0
    (fun g => (hV g.val).ne') hb hatom hsqrt hideal theta forward
  exact normBound_mono hnorm (by change (L x) ^ (-Eid) + ((D - 1) + D * banCost) * A.patternMass ≤ _; linarith)
end Erdos821.P3Clean
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph Erdos821.P3Clean
theorem MemoryCleanTask_proof (F: FixedData) (r: MemoryParameters F): MemoryCleanTask F r := by
  obtain ⟨Cs, hclean⟩ := clean_projected_norm F r
  refine ⟨Cs, ?_⟩
  intro m C₁ J C₂ Eid hEid
  obtain ⟨x₀, hx₀⟩ := eventually_tiltedBanned_norm F J m C₁ Eid
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hpat _ _ hideal theta i
  obtain ⟨⟨hL, hb⟩, hbig⟩ := hx₀ x hx P hP
  have h := hclean x P hP hL J m (N x) (memoryCutoff x) A theta i
    (2 * (L x) ^ (-Eid)) (by positivity) hb (hbig A hpat hideal)
  rw [mul_assoc, ← Real.rpow_add hL] at h
  exact h
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Lowrank
open Erdos821.Blueprint.Graph
theorem phase_eq_exp (t: ℝ) :
    phase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  push_cast
  ring_nf
theorem norm_phase (t: ℝ): ‖phase t‖ = 1 := by
  rw [phase_eq_exp, Complex.norm_exp_ofReal_mul_I]
theorem phase_add (s t: ℝ): phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem phase_zero: phase 0 = 1 := by
  simp [phase]
theorem phase_sum {ι: Type*} (S: Finset ι) (f: ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]
theorem phase_nat_mul (k: ℕ) (t: ℝ): phase (k * t) = phase t ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem phase_int (k: ℤ): phase k = 1 := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩
theorem phase_eq_one_imp (t: ℝ) (h: phase t = 1): ∃ k: ℤ, t = k := by
  unfold phase at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (t : ℂ) = k := by
    apply mul_right_cancel₀ h2
    linear_combination hk
  exact_mod_cast this
theorem sum_phase (Q: ℕ) (hQ: 0 < Q) (d: ℤ) :
    ∑ x : Fin Q, phase (((x : ℕ) : ℝ) * ((d : ℝ) / Q)) = if (Q : ℤ) ∣ d then (Q : ℂ) else 0 := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp_rw [phase_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun x => phase ((d : ℝ) / Q) ^ x) Q]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have : (((Q * k : ℤ) : ℝ)) / Q = (k : ℝ) := by
      push_cast
      field_simp
    rw [this, phase_int]
    simp
  · have hz : phase ((d : ℝ) / Q) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := phase_eq_one_imp _ h
      apply hd
      refine ⟨k, ?_⟩
      have : (d : ℝ) = Q * k := by
        rw [div_eq_iff hQ'] at hk
        rw [hk]
        ring
      exact_mod_cast this
    rw [geom_sum_eq hz, ← phase_nat_mul]
    have : (Q : ℝ) * ((d : ℝ) / Q) = (d : ℝ) := by field_simp
    rw [this, phase_int]
    simp
theorem dvd_sub_iff_eq (Q x y: ℕ) (hx: x < Q) (hy: y < Q) :
    (Q : ℤ) ∣ ((x : ℤ) - y) ↔ x = y := by
  constructor
  · intro h
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_sub_lt_iff]; constructor <;> omega)
    omega
  · intro h
    subst h
    simp
def Represents {a: ℕ} (π: Finset (Finset (Fin a))) (Q: ℕ) (Ξ: Type) [Fintype Ξ]
    (m : Ξ → Fin a → Prop → ℕ → ℂ) : Prop :=
  (∀ ξ j p v, ‖m ξ j p v‖ ≤ 1) ∧ 0 < Fintype.card Ξ ∧
  ∀ (perf : Finset (Fin a)) (value : Fin a → ℕ), (∀ j, value j < Q) →
    (if birthEvent perf value π then (1 : ℂ) else 0) =
      (Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, ∏ j ∈ π.biUnion id, m ξ j (j ∈ perf) (value j)
theorem prod_ite_mem_univ {α M: Type*} [Fintype α] [CommMonoid M] (s: Finset α)
    [∀ k, Decidable (k ∈ s)] (f : α → M) :
    ∏ k, (if k ∈ s then f k else 1) = ∏ k ∈ s, f k := by
  rw [← Finset.prod_filter]
  congr 1
  ext k
  simp
def gate (P: Prop) (z: ℂ): ℂ := if P then z else 0
theorem gate_pos {P: Prop} (h: P) (z: ℂ): gate P z = z := ite_eq_left h
theorem gate_neg {P: Prop} (h: ¬ P) (z: ℂ): gate P z = 0 := ite_eq_right h
theorem norm_gate_le (P: Prop) {z: ℂ} (hz: ‖z‖ ≤ 1): ‖gate P z‖ ≤ 1 := by
  by_cases h : P
  · rw [gate_pos h]
    exact hz
  · rw [gate_neg h, norm_zero]
    exact zero_le_one
theorem block_rep {a: ℕ} (Q: ℕ) (hQ: 0 < Q) (B: Finset (Fin a)) (hB: B.Nonempty) :
    ∃ m : (Fin a → Fin Q) → Fin a → Prop → ℕ → ℂ, (∀ ξ j p v, ‖m ξ j p v‖ ≤ 1) ∧
      ∀ (perf : Finset (Fin a)) (value : Fin a → ℕ), (∀ j, value j < Q) →
        (if B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j then (1 : ℂ) else 0) =
          ((Q : ℂ) ^ a)⁻¹ * ∑ ξ : Fin a → Fin Q, ∏ j ∈ B, m ξ j (j ∈ perf) (value j) := by
  obtain ⟨p, hp⟩ := hB
  let cf : (Fin a → Fin Q) → Fin a → ℤ := fun ξ j =>
    if j = p then -(∑ k ∈ B.erase p, ((ξ k : ℕ) : ℤ)) else ((ξ j : ℕ) : ℤ)
  refine ⟨fun ξ j P v => gate P (phase ((cf ξ j : ℝ) * v / Q)), ?_, ?_⟩
  · intro ξ j P v
    exact norm_gate_le P (le_of_eq (norm_phase _))
  intro perf value hv
  dsimp only
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  by_cases hsub : B ⊆ perf
  · let D : Fin a → ℝ := fun k => (((value k : ℤ) - (value p : ℤ) : ℤ) : ℝ) / Q
    have hprod : ∀ ξ : Fin a → Fin Q,
        ∏ j ∈ B, gate (j ∈ perf) (phase ((cf ξ j : ℝ) * (value j : ℝ) / Q)) =
          ∏ k, (if k ∈ B.erase p then phase (((ξ k : ℕ) : ℝ) * D k) else 1) := by
      intro ξ
      rw [Finset.prod_congr rfl (fun j hj => gate_pos (hsub hj) _), prod_ite_mem_univ,
        ← phase_sum, ← phase_sum]
      congr 1
      rw [← Finset.add_sum_erase B _ hp]
      have hcp : ((cf ξ p : ℤ) : ℝ) = -(∑ k ∈ B.erase p, ((ξ k : ℕ) : ℝ)) := by
        simp only [cf, ite_eq_left rfl]
        push_cast
        rfl
      have hcf : ∀ k ∈ B.erase p, ((cf ξ k : ℤ) : ℝ) = ((ξ k : ℕ) : ℝ) := by
        intro k hk
        simp only [cf, ite_eq_right (Finset.ne_of_mem_erase hk)]
        push_cast
        rfl
      have e1 : ∑ x ∈ B.erase p, ((cf ξ x : ℤ) : ℝ) * ((value x : ℕ) : ℝ) / (Q : ℝ) =
          ∑ x ∈ B.erase p, ((ξ x : ℕ) : ℝ) * ((value x : ℕ) : ℝ) / (Q : ℝ) :=
        Finset.sum_congr rfl (fun k hk => by rw [hcf k hk])
      rw [e1, hcp]
      simp only [D]
      push_cast
      rw [neg_mul, neg_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hk : ∀ k : Fin a,
        ∑ x : Fin Q, (if k ∈ B.erase p then phase (((x : ℕ) : ℝ) * D k) else 1) =
          (Q : ℂ) * (if (k ∈ B.erase p → value k = value p) then 1 else 0) := by
      intro k
      by_cases hkB : k ∈ B.erase p
      · simp only [ite_eq_left hkB, D]
        rw [sum_phase Q hQ]
        by_cases he : value k = value p
        · rw [ite_eq_left ((dvd_sub_iff_eq Q _ _ (hv k) (hv p)).mpr he)]
          simp [he]
        · rw [ite_eq_right (fun h => he ((dvd_sub_iff_eq Q _ _ (hv k) (hv p)).mp h))]
          simp [he, hkB]
      · simp [hkB]
    have hiff : (B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j) ↔
        ∀ k, k ∈ B.erase p → value k = value p := by
      constructor
      · intro h k hk
        exact h.2 k (Finset.mem_of_mem_erase hk) p hp
      · intro h
        refine ⟨hsub, fun i hi j hj => ?_⟩
        have hi' : value i = value p := by
          by_cases hip : i = p
          · rw [hip]
          · exact h i (Finset.mem_erase.mpr ⟨hip, hi⟩)
        have hj' : value j = value p := by
          by_cases hjp : j = p
          · rw [hjp]
          · exact h j (Finset.mem_erase.mpr ⟨hjp, hj⟩)
        rw [hi', hj']
    simp only [hprod]
    rw [← Fintype.prod_sum (fun (k : Fin a) (x : Fin Q) =>
      if k ∈ B.erase p then phase (((x : ℕ) : ℝ) * D k) else 1)]
    simp only [hk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_boole]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hQ'), one_mul]
    by_cases hall : ∀ k, k ∈ B.erase p → value k = value p
    · rw [ite_eq_left (hiff.mpr hall), ite_eq_left (fun k _ => hall k)]
    · rw [ite_eq_right (fun h => hall (hiff.mp h)),
        ite_eq_right (fun h => hall (fun k => h k (Finset.mem_univ k)))]
  · obtain ⟨j, hjB, hjp⟩ := Finset.not_subset.mp hsub
    rw [ite_eq_right (fun h => hsub h.1)]
    have h0 : ∀ ξ : Fin a → Fin Q,
        ∏ j ∈ B, gate (j ∈ perf) (phase ((cf ξ j : ℝ) * (value j : ℝ) / Q)) = 0 :=
      fun ξ => Finset.prod_eq_zero hjB (gate_neg hjp _)
    simp only [h0, Finset.sum_const_zero, mul_zero]
theorem exists_represents {a: ℕ} (Q: ℕ) (hQ: 0 < Q) (π: Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (m : Ξ → Fin a → Prop → ℕ → ℂ), Represents π Q Ξ m := by
  induction π using Finset.induction_on with
  | empty =>
      refine ⟨Unit, inferInstance, fun _ _ _ _ => 1, ?_, ?_, ?_⟩
      · intros
        simp
      · simp
      · intro perf value _
        simp [birthEvent]
  | @insert B π hB ih =>
      have hπ' : BirthCollection π :=
        ⟨fun B' hB' => hπ.1 B' (Finset.mem_insert_of_mem hB'),
          hπ.2.mono (Finset.coe_subset.mpr (Finset.subset_insert B π))⟩
      have hBcard := hπ.1 B (Finset.mem_insert_self B π)
      have hdisj : ∀ B' ∈ π, Disjoint B B' := fun B' hB' =>
        hπ.2 (Finset.mem_coe.mpr (Finset.mem_insert_self B π))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hB')) (fun h => hB (h ▸ hB'))
      have hdU : Disjoint B (π.biUnion id) := (Finset.disjoint_biUnion_right _ _ _).mpr hdisj
      obtain ⟨Ξ, hΞ, m', hm', hcard', hrep'⟩ := ih hπ'
      obtain ⟨mB, hmB, hrepB⟩ := block_rep Q hQ B (Finset.card_pos.mp (by omega))
      refine ⟨(Fin a → Fin Q) × Ξ, inferInstance,
        fun ξ j P v => if j ∈ B then mB ξ.1 j P v else m' ξ.2 j P v, ?_, ?_, ?_⟩
      · intro ξ j P v
        dsimp only
        split_ifs
        · exact hmB _ _ _ _
        · exact hm' _ _ _ _
      · rw [Fintype.card_prod]
        exact Nat.mul_pos (by simp [hQ]) hcard'
      · intro perf value hv
        have hev : birthEvent perf value (insert B π) ↔
            (B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j) ∧ birthEvent perf value π := by
          simp only [birthEvent, Finset.forall_mem_insert]
        have hL : (if birthEvent perf value (insert B π) then (1 : ℂ) else 0) =
            (if B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j then (1 : ℂ) else 0) *
              (if birthEvent perf value π then (1 : ℂ) else 0) := by
          by_cases h1 : B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j
          · by_cases h2 : birthEvent perf value π
            · rw [ite_eq_left (hev.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, one_mul]
            · rw [ite_eq_right (fun h => h2 (hev.mp h).2), ite_eq_right h2, mul_zero]
          · rw [ite_eq_right (fun h => h1 (hev.mp h).1), ite_eq_right h1, zero_mul]
        rw [hL, hrepB perf value hv, hrep' perf value hv]
        have hsplit : ∀ ξ : (Fin a → Fin Q) × Ξ,
            (∏ j ∈ B ∪ π.biUnion id,
              (if j ∈ B then mB ξ.1 j (j ∈ perf) (value j) else m' ξ.2 j (j ∈ perf) (value j))) =
            (∏ j ∈ B, mB ξ.1 j (j ∈ perf) (value j)) *
              ∏ j ∈ π.biUnion id, m' ξ.2 j (j ∈ perf) (value j) := by
          intro ξ
          rw [Finset.prod_union hdU]
          congr 1
          · exact Finset.prod_congr rfl fun j hj => ite_eq_left hj
          · exact Finset.prod_congr rfl fun j hj =>
              ite_eq_right (Finset.disjoint_right.mp hdU hj)
        rw [Finset.biUnion_insert, id_eq]
        simp only [hsplit]
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum, Fintype.card_prod, Fintype.card_fun]
        simp only [Fintype.card_fin]
        push_cast
        rw [mul_inv]
        ring
end Erdos821.P3Lowrank
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Tail
theorem fiber_step {α β: Type*} [DecidableEq α] (w K: α → ℝ) (C M ws: ℝ)
    (hK : ∀ t, 0 ≤ K t) (hw : ∀ t, 0 ≤ w t) (hM : 0 ≤ M)
    (hsum : Summable (fun t => K t * w t)) (hrow : ∑' t, K t * w t ≤ C * ws)
    (S : Finset β) (h : β → α) (R : β → ℝ)
    (hfib : ∀ t, ∑ x ∈ S.filter (fun x => h x = t), R x ≤ M * w t) :
    ∑ x ∈ S, K (h x) * R x ≤ M * (C * ws) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := S.image h)
    (fun x hx => Finset.mem_image_of_mem h hx)]
  calc ∑ t ∈ S.image h, ∑ x ∈ S.filter (fun x => h x = t), K (h x) * R x
      = ∑ t ∈ S.image h, K t * ∑ x ∈ S.filter (fun x => h x = t), R x := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.1 hx).2]
    _ ≤ ∑ t ∈ S.image h, K t * (M * w t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hfib t) (hK t)
    _ = M * ∑ t ∈ S.image h, K t * w t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ ≤ M * ∑' t, K t * w t :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun t _ => mul_nonneg (hK t) (hw t))) hM
    _ ≤ M * (C * ws) := mul_le_mul_of_nonneg_left hrow hM
def pathWeight {α: Type*} (w: α → ℝ) (n: ℕ) (G: Fin (n + 1) → α → α → ℝ)
    (E : Fin n → α → α → ℝ) (z : Fin (n + 1) → α × α) : ℝ :=
  (∏ i, G i (z i).1 (z i).2) * (∏ i : Fin n, E i (z i.castSucc).2 (z i.succ).1) *
    w (z (Fin.last n)).2
theorem pathWeight_succ {α: Type*} (w: α → ℝ) (n: ℕ) (G: Fin (n + 2) → α → α → ℝ)
    (E : Fin (n + 1) → α → α → ℝ) (z : Fin (n + 2) → α × α) :
    pathWeight w (n + 1) G E z =
      G 0 (z 0).1 (z 0).2 * (E 0 (z 0).2 (z 1).1 *
        pathWeight w n (fun i => G i.succ) (fun i => E i.succ) (Fin.tail z)) := by
  unfold pathWeight
  have hc : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ := fun i => Fin.ext rfl
  rw [Fin.prod_univ_succ (f := fun i : Fin (n + 2) => G i (z i).1 (z i).2),
    Fin.prod_univ_succ (f := fun i : Fin (n + 1) => E i (z i.castSucc).2 (z i.succ).1)]
  simp only [Fin.tail, Fin.succ_last, Fin.castSucc_zero, Fin.succ_zero_eq_one, hc]
  ring
theorem path_bound {α: Type*} (w: α → ℝ) (hw: ∀ t, 0 ≤ w t) (CG CE: ℝ)
    (hCG : 0 ≤ CG) (hCE : 0 ≤ CE) :
    ∀ (n : ℕ) (G : Fin (n + 1) → α → α → ℝ) (E : Fin n → α → α → ℝ),
      (∀ i s t, 0 ≤ G i s t) → (∀ i s t, 0 ≤ E i s t) →
      (∀ i s, Summable (fun t => G i s t * w t) ∧ ∑' t, G i s t * w t ≤ CG * w s) →
      (∀ i s, Summable (fun t => E i s t * w t) ∧ ∑' t, E i s t * w t ≤ CE * w s) →
      ∀ (S : Finset (Fin (n + 1) → α × α)) (s : α), (∀ z ∈ S, (z 0).1 = s) →
        ∑ z ∈ S, pathWeight w n G E z ≤ CG ^ (n + 1) * CE ^ n * w s := by
  classical
  intro n
  induction n with
  | zero =>
      intro G E hG _ hGr _ S s hS
      have hrw : ∑ z ∈ S, pathWeight w 0 G E z =
          ∑ z ∈ S, G 0 s ((fun z : Fin 1 → α × α => (z 0).2) z) * w (z 0).2 := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [pathWeight, hS z hz, Fin.last, Finset.univ_eq_empty]
      rw [hrw]
      have := fiber_step w (G 0 s) CG 1 (w s) (hG 0 s) hw zero_le_one (hGr 0 s).1 (hGr 0 s).2
        S (fun z : Fin 1 → α × α => (z 0).2) (fun z => w (z 0).2) (by
          intro t
          have hc : (S.filter (fun z : Fin 1 → α × α => (z 0).2 = t)).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            funext i
            have hi : i = 0 := Subsingleton.elim _ _
            subst hi
            exact Prod.ext ((hS a ha.1).trans (hS b hb.1).symm) (ha.2.trans hb.2.symm)
          calc ∑ z ∈ S.filter (fun z : Fin 1 → α × α => (z 0).2 = t), w (z 0).2
              = ∑ z ∈ S.filter (fun z : Fin 1 → α × α => (z 0).2 = t), w t := by
                apply Finset.sum_congr rfl
                intro z hz
                rw [(Finset.mem_filter.1 hz).2]
            _ = (S.filter (fun z : Fin 1 → α × α => (z 0).2 = t)).card * w t := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * w t := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw t))
      simpa using this
  | succ n ih =>
      intro G E hG hE hGr hEr S s hS
      let G' : Fin (n + 1) → α → α → ℝ := fun i => G i.succ
      let E' : Fin n → α → α → ℝ := fun i => E i.succ
      have IH := ih G' E' (fun i => hG i.succ) (fun i => hE i.succ)
        (fun i => hGr i.succ) (fun i => hEr i.succ)
      have hK : 0 ≤ CG ^ (n + 1) * CE ^ n := by positivity
      have hrw : ∑ z ∈ S, pathWeight w (n + 1) G E z =
          ∑ z ∈ S, G 0 s ((fun z : Fin (n + 2) → α × α => (z 0).2) z) *
            (E 0 (z 0).2 (z 1).1 * pathWeight w n G' E' (Fin.tail z)) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [pathWeight_succ, hS z hz]
      rw [hrw]
      have hstep := fiber_step w (G 0 s) CG (CG ^ (n + 1) * CE ^ n * CE) (w s) (hG 0 s) hw
        (mul_nonneg hK hCE) (hGr 0 s).1 (hGr 0 s).2 S
        (fun z : Fin (n + 2) → α × α => (z 0).2)
        (fun z => E 0 (z 0).2 (z 1).1 * pathWeight w n G' E' (Fin.tail z)) (by
          intro t
          let St := S.filter (fun z : Fin (n + 2) → α × α => (z 0).2 = t)
          have hrw2 : ∑ z ∈ St, E 0 (z 0).2 (z 1).1 * pathWeight w n G' E' (Fin.tail z) =
              ∑ z ∈ St, E 0 t ((fun z : Fin (n + 2) → α × α => (z 1).1) z) *
                pathWeight w n G' E' (Fin.tail z) := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [(Finset.mem_filter.1 hz).2]
          change ∑ z ∈ St, _ ≤ _
          rw [hrw2]
          have h2 := fiber_step w (E 0 t) CE (CG ^ (n + 1) * CE ^ n) (w t) (hE 0 t) hw hK
            (hEr 0 t).1 (hEr 0 t).2 St (fun z : Fin (n + 2) → α × α => (z 1).1)
            (fun z => pathWeight w n G' E' (Fin.tail z)) (by
              intro u
              let Su := St.filter (fun z : Fin (n + 2) → α × α => (z 1).1 = u)
              have hinj : Set.InjOn (fun z : Fin (n + 2) → α × α => Fin.tail z) Su := by
                intro a ha b hb hab
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha hb
                have h0 : a 0 = b 0 :=
                  Prod.ext ((hS a ha.1.1).trans (hS b hb.1.1).symm) (ha.1.2.trans hb.1.2.symm)
                rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
                simp only at hab
                rw [h0, hab]
              change ∑ z ∈ Su, _ ≤ _
              rw [← Finset.sum_image (f := pathWeight w n G' E') hinj]
              apply IH
              intro y hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
              exact (Finset.mem_filter.1 hz).2)
          calc _ ≤ CG ^ (n + 1) * CE ^ n * (CE * w t) := h2
            _ = CG ^ (n + 1) * CE ^ n * CE * w t := by ring)
      calc _ ≤ CG ^ (n + 1) * CE ^ n * CE * (CG * w s) := hstep
        _ = CG ^ (n + 1 + 1) * CE ^ (n + 1) * w s := by ring
end Erdos821.P3Tail
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Tail
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def ghostTerm (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M: ℕ}
    {s t : P.MemoryState M} (c : Erdos821.S2Core.GhostChoice s t) : ℝ :=
  if Erdos821.S2Core.ghostChoiceValid c then |Erdos821.S2Core.ghostChoiceWeight F n rho i c| * (2 : ℝ) ^ Erdos821.S2Core.ghostBirthCount c
  else 0
def edgeTerm (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) : ℝ :=
  if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
    Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖
  else 0
theorem ghostTerm_nonneg (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M: ℕ}
    {s t : P.MemoryState M} (c : Erdos821.S2Core.GhostChoice s t) : 0 ≤ ghostTerm F n rho i c := by
  unfold ghostTerm
  split_ifs <;> positivity
theorem edgeTerm_nonneg (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) :
    0 ≤ edgeTerm A n rho theta i s t c := by
  unfold edgeTerm
  split_ifs
  · exact mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)) (norm_nonneg _)
  · exact le_rfl
theorem ghostKernel_nonneg (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i s t := by
  unfold Erdos821.S2Core.absoluteScaledMemoryGhostKernel
  split_ifs
  · exact Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
  · exact le_rfl
theorem edgeKernel_nonneg (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
  apply mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))
  exact Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
theorem sum_ghostTerm_eq (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) (h : s.1 = t.1 ∧ s.2.1 = t.2.1) :
    ∑ c : Erdos821.S2Core.GhostChoice s t, ghostTerm F n rho i c =
      Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i s t := by
  simp only [Erdos821.S2Core.absoluteScaledMemoryGhostKernel, ite_eq_left h]
  rfl
theorem sum_edgeTerm_eq (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    ∑ c : Erdos821.S2Core.EdgeChoice A s, edgeTerm A n rho theta i s t c =
      Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  unfold edgeTerm
  split_ifs <;> simp
def doubledWeight {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n) (rho theta: ℝ): ℝ :=
  |P.memoryMass F J n (H.before 0)| * (∏ i, ghostTerm F n rho i (H.ghost i)) *
    ∏ i, edgeTerm A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)
theorem doubledWeight_nonneg {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n)
    (rho theta : ℝ) : 0 ≤ doubledWeight H rho theta := by
  unfold doubledWeight
  apply mul_nonneg (mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => ghostTerm_nonneg F n rho i _))
  exact Finset.prod_nonneg fun i _ => edgeTerm_nonneg A n rho theta i _ _ _
theorem norm_weight_mul_pow {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n)
    (rho theta : ℝ) (hH : H.Valid) :
    ‖H.Weight rho theta‖ * (2 : ℝ) ^ H.totalGhostBirths = doubledWeight H rho theta := by
  have hg : ∀ i, ghostTerm F n rho i (H.ghost i) =
      |Erdos821.S2Core.ghostChoiceWeight F n rho i (H.ghost i)| * (2 : ℝ) ^ Erdos821.S2Core.ghostBirthCount (H.ghost i) :=
    fun i => ite_eq_left (hH.2.2.1 i).2.2
  have he : ∀ i, edgeTerm A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i) =
      Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)‖ :=
    fun i => ite_eq_left (hH.2.2.2 i)
  simp only [doubledWeight, hg, he, Erdos821.S2Core.MemoryHistory.Weight, Erdos821.S2Core.MemoryHistory.totalGhostBirths,
    norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)), Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  ring
theorem tail_norm_le {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n) (rho theta: ℝ)
    (B : ℕ) (hH : H.Valid) (htail : ¬ H.Truncated B) :
    ‖H.Weight rho theta‖ ≤
      (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
        doubledWeight H rho theta := by
  have hlt := H.tail_requires_births B hH htail
  have hz : ((B : ℕ) : ℤ) < (H.totalGhostBirths : ℤ) +
      ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) := by
    exact_mod_cast hlt
  rw [← norm_weight_mul_pow H rho theta hH]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
      (B : ℤ)) * (2 : ℝ) ^ H.totalGhostBirths := by
    rw [← zpow_natCast (2 : ℝ) H.totalGhostBirths, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    apply one_le_zpow₀ (by norm_num)
    linarith
  calc ‖H.Weight rho theta‖ = ‖H.Weight rho theta‖ * 1 := (mul_one _).symm
    _ ≤ ‖H.Weight rho theta‖ * ((2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
          (B : ℤ)) * (2 : ℝ) ^ H.totalGhostBirths) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring
def statePath {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n) :
    Fin (n + 1) → P.MemoryState (J + F.ell) × P.MemoryState (J + F.ell) :=
  fun i => (H.before i, H.after i)
theorem fiber_sum_le (A: Model F P J m) (n: ℕ) (rho theta v: ℝ) (hv: 1 ≤ v)
    (S : Finset (Erdos821.S2Core.MemoryHistory A n)) (H0 : Erdos821.S2Core.MemoryHistory A n) (hH0 : H0.Valid) :
    ∑ H ∈ S.filter (fun H => statePath H = statePath H0), doubledWeight H rho theta ≤
      |P.memoryMass F J n (H0.before 0)| *
        pathWeight (P.memoryWeight v) n (fun i => Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i)
          (fun i => Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all) (statePath H0) := by
  let : Fintype ((i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (H0.before i) (H0.after i)) := Pi.instFintype
  let : Fintype ((i : Fin n) → Erdos821.S2Core.EdgeChoice A (H0.after i.castSucc)) := Pi.instFintype
  let : Fintype (((i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (H0.before i) (H0.after i)) ×
      ((i : Fin n) → Erdos821.S2Core.EdgeChoice A (H0.after i.castSucc))) := instFintypeProd _ _
  let mk : ((i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (H0.before i) (H0.after i)) ×
      ((i : Fin n) → Erdos821.S2Core.EdgeChoice A (H0.after i.castSucc)) → Erdos821.S2Core.MemoryHistory A n :=
    fun c => ⟨H0.before, H0.after, c.1, c.2⟩
  have hinj : Function.Injective mk := by
    intro c c' h
    simp only [mk, Erdos821.S2Core.MemoryHistory.mk.injEq, heq_eq_eq, true_and] at h
    exact Prod.ext h.1 h.2
  have hsub : S.filter (fun H => statePath H = statePath H0) ⊆ Finset.univ.image mk := by
    intro H hH
    have hp := (Finset.mem_filter.1 hH).2
    have hb : H.before = H0.before := funext fun i => congrArg Prod.fst (congrFun hp i)
    have ha : H.after = H0.after := funext fun i => congrArg Prod.snd (congrFun hp i)
    rw [Finset.mem_image]
    obtain ⟨b, a, g, e⟩ := H
    simp only at hb ha
    subst hb
    subst ha
    exact ⟨(g, e), Finset.mem_univ _, rfl⟩
  have hK : ∀ i, (H0.before i).1 = (H0.after i).1 ∧ (H0.before i).2.1 = (H0.after i).2.1 :=
    fun i => ⟨(hH0.2.2.1 i).1, (hH0.2.2.1 i).2.1⟩
  have hPG : 0 ≤ ∏ i, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i) :=
    Finset.prod_nonneg fun i _ => ghostKernel_nonneg F J n rho i _ _
  have hPE : 0 ≤ ∏ i : Fin n, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
      (H0.after i.castSucc) (H0.before i.succ) :=
    Finset.prod_nonneg fun i _ => edgeKernel_nonneg A n rho theta i _ _
  have hw : 1 ≤ P.memoryWeight v (H0.after (Fin.last n)) := one_le_pow₀ hv
  have h1 : (∑ c1 : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (H0.before i) (H0.after i),
      ∏ i, ghostTerm F n rho i (c1 i)) =
      ∏ i, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i) := by
    rw [← Fintype.prod_sum (fun i c => ghostTerm F n rho i c)]
    exact Finset.prod_congr rfl fun i _ => sum_ghostTerm_eq F J n rho i _ _ (hK i)
  have h2 : (∑ c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (H0.after i.castSucc),
      ∏ i, edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) (c2 i)) =
      ∏ i : Fin n, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
        (H0.after i.castSucc) (H0.before i.succ) := by
    rw [← Fintype.prod_sum (fun i c =>
      edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) c)]
    exact Finset.prod_congr rfl fun i _ => sum_edgeTerm_eq A n rho theta i _ _
  calc ∑ H ∈ S.filter (fun H => statePath H = statePath H0), doubledWeight H rho theta
      ≤ ∑ H ∈ Finset.univ.image mk, doubledWeight H rho theta :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun H _ _ => doubledWeight_nonneg H rho theta
    _ = ∑ c, doubledWeight (mk c) rho theta :=
        Finset.sum_image fun c _ c' _ h => hinj h
    _ = |P.memoryMass F J n (H0.before 0)| *
          ((∑ c1 : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (H0.before i) (H0.after i),
            ∏ i, ghostTerm F n rho i (c1 i)) *
          (∑ c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (H0.after i.castSucc),
            ∏ i, edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) (c2 i))) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c1 _
        apply Finset.sum_congr rfl
        intro c2 _
        simp only [doubledWeight, mk]
        ring
    _ = |P.memoryMass F J n (H0.before 0)| *
          ((∏ i, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i)) *
          (∏ i : Fin n, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
            (H0.after i.castSucc) (H0.before i.succ))) := by
        rw [h1, h2]
    _ ≤ |P.memoryMass F J n (H0.before 0)| *
          ((∏ i, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i)) *
          (∏ i : Fin n, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
            (H0.after i.castSucc) (H0.before i.succ)) *
          P.memoryWeight v (H0.after (Fin.last n))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc _ = (∏ i, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i)) *
              (∏ i : Fin n, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
                (H0.after i.castSucc) (H0.before i.succ)) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hw (mul_nonneg hPG hPE)
    _ = _ := rfl
theorem start_sum_le (A: Model F P J m) (n: ℕ) (T: Finset (P.MemoryState (J + F.ell)))
    (hT : ∀ s ∈ T, ∀ g, s.2.2 g = 0) :
    ∑ s ∈ T, |P.memoryMass F J n s| ≤ initialMemoryBoundaryMass A n := by
  let emb : P.SmallResidues × P.Labels (J + F.ell) → P.MemoryState (J + F.ell) :=
    fun p => (p.1, p.2, fun _ => 0)
  have hinj : Function.Injective emb := by
    intro p q h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hsub : T ⊆ Finset.univ.image emb := by
    intro s hs
    rw [Finset.mem_image]
    exact ⟨(s.1, s.2.1), Finset.mem_univ _,
      Prod.ext rfl (Prod.ext rfl (funext fun g => (hT s hs g).symm))⟩
  calc ∑ s ∈ T, |P.memoryMass F J n s|
      ≤ ∑ s ∈ Finset.univ.image emb, |P.memoryMass F J n s| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = ∑ p, |P.memoryMass F J n (emb p)| := Finset.sum_image fun p _ q _ h => hinj h
    _ = initialMemoryBoundaryMass A n := by
        rw [Fintype.sum_prod_type]
        rfl
theorem finite_doubled_sum_le (A: Model F P J m) (n: ℕ) (rho theta v CG CE: ℝ)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ∧
      (∑' t, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ≤ CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s)
    (S : Finset (Erdos821.S2Core.MemoryHistory A n)) (hS : ∀ H ∈ S, H.Valid) :
    ∑ H ∈ S, doubledWeight H rho theta ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  let G : Fin (n + 1) → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ :=
    fun i => Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n rho 2 i
  let E : Fin n → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ :=
    fun i => Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all
  let w := P.memoryWeight (M := J + F.ell) v
  have hw0 : ∀ t, 0 ≤ w t := fun t => pow_nonneg (by linarith) _
  let Z := S.image statePath
  let St := Z.image (fun z => (z 0).1)
  have hK : 0 ≤ CG ^ (n + 1) * CE ^ n := by positivity
  have hSt : ∀ s ∈ St, ∃ H ∈ S, H.before 0 = s := by
    intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨H, hH, rfl⟩
  have hempty : ∀ s ∈ St, ∀ g, s.2.2 g = 0 := by
    intro s hs g
    obtain ⟨H, hH, rfl⟩ := hSt s hs
    exact (hS H hH).1 g
  have hw1 : ∀ s ∈ St, w s = 1 := by
    intro s hs
    have h0 : P.memorySize s = 0 := by
      simp [PrimeGroups.memorySize, hempty s hs]
    simp [w, PrimeGroups.memoryWeight, h0]
  calc ∑ H ∈ S, doubledWeight H rho theta
      = ∑ z ∈ Z, ∑ H ∈ S.filter (fun H => statePath H = z), doubledWeight H rho theta :=
        (Finset.sum_fiberwise_of_maps_to (fun H hH => Finset.mem_image_of_mem statePath hH) _).symm
    _ ≤ ∑ z ∈ Z, |P.memoryMass F J n (z 0).1| * pathWeight w n G E z := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨H0, hH0, rfl⟩ := Finset.mem_image.1 hz
        exact fiber_sum_le A n rho theta v hv S H0 (hS H0 hH0)
    _ = ∑ s ∈ St, ∑ z ∈ Z.filter (fun z => (z 0).1 = s),
          |P.memoryMass F J n (z 0).1| * pathWeight w n G E z :=
        (Finset.sum_fiberwise_of_maps_to
          (fun z hz => Finset.mem_image_of_mem (fun z => (z 0).1) hz) _).symm
    _ = ∑ s ∈ St, |P.memoryMass F J n s| *
          ∑ z ∈ Z.filter (fun z => (z 0).1 = s), pathWeight w n G E z := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.1 hz).2]
    _ ≤ ∑ s ∈ St, |P.memoryMass F J n s| * (CG ^ (n + 1) * CE ^ n * w s) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact path_bound w hw0 CG CE hCG hCE n G E
          (fun i => ghostKernel_nonneg F J n rho i) (fun i => edgeKernel_nonneg A n rho theta i)
          hG hE _ s (fun z hz => (Finset.mem_filter.1 hz).2)
    _ = (CG ^ (n + 1) * CE ^ n) * ∑ s ∈ St, |P.memoryMass F J n s| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [hw1 s hs]
        ring
    _ ≤ (CG ^ (n + 1) * CE ^ n) * initialMemoryBoundaryMass A n :=
        mul_le_mul_of_nonneg_left (start_sum_le A n St hempty) hK
end Erdos821.P3Tail
open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Tail in
theorem Erdos821.S2Core.MemoryTailTask_proof: Erdos821.S2Core.MemoryTailTask := by
  intro F P J m n A rho v theta CG CE hv hCG hCE hG hE B
  have h0 : Set.Finite {H : Erdos821.S2Core.MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (Erdos821.S2Core.MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (Erdos821.S2Core.MemoryHistory.valid_distinct_finite A n)
  have hfin : Set.Finite
      {H : Erdos821.S2Core.MemoryHistory A n | H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B} :=
    h0.subset fun H hH => ⟨hH.1, hH.2.1⟩
  have hpow : 0 ≤ (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
      (B : ℤ)) := zpow_nonneg (by norm_num) _
  rw [tsum_eq_sum (s := hfin.toFinset) (fun H hH => by
    rw [Set.Finite.mem_toFinset] at hH
    exact ite_eq_right hH)]
  calc ∑ H ∈ hfin.toFinset,
        (if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0)
      = ∑ H ∈ hfin.toFinset, ‖H.Weight rho theta‖ :=
        Finset.sum_congr rfl fun H hH => ite_eq_left (hfin.mem_toFinset.1 hH)
    _ ≤ ∑ H ∈ hfin.toFinset,
          (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
            doubledWeight H rho theta :=
        Finset.sum_le_sum fun H hH =>
          tail_norm_le H rho theta B (hfin.mem_toFinset.1 hH).1 (hfin.mem_toFinset.1 hH).2.2
    _ = (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          ∑ H ∈ hfin.toFinset, doubledWeight H rho theta := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          (CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n) :=
        mul_le_mul_of_nonneg_left (finite_doubled_sum_le A n rho theta v CG CE hv hCG hCE hG hE
          hfin.toFinset fun H hH => (hfin.mem_toFinset.1 hH).1) hpow
    _ = _ := by ring
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Lowrank
variable {β: Type*} [Fintype β]
def wnorm (mass: β → ℝ) (h: β → ℂ): ℝ := Real.sqrt (∑ s, mass s * ‖h s‖ ^ 2)
def applyK (K: β → β → ℂ) (h: β → ℂ): β → ℂ := fun s => ∑ t, K s t * h t
def FinNormBound (mass: β → ℝ) (K: β → β → ℂ) (C: ℝ): Prop :=
  ∀ f g : β → ℂ, ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
    C * wnorm mass f * wnorm mass g
theorem wnorm_nonneg (mass: β → ℝ) (h: β → ℂ): 0 ≤ wnorm mass h := Real.sqrt_nonneg _
theorem wnorm_sq (mass: β → ℝ) (hm: ∀ s, 0 ≤ mass s) (h: β → ℂ) :
    wnorm mass h ^ 2 = ∑ s, mass s * ‖h s‖ ^ 2 := by
  unfold wnorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hm s) (sq_nonneg _)
theorem applyK_bound (mass: β → ℝ) (hm: ∀ s, 0 ≤ mass s) (K: β → β → ℂ) (C: ℝ)
    (hC : 0 ≤ C) (hK : FinNormBound mass K C) (h : β → ℂ) :
    wnorm mass (applyK K h) ≤ C * wnorm mass h := by
  set x := applyK K h with hx
  have heq : ((∑ s, mass s * ‖x s‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (mass a : ℂ) * star (x a) * K a b * h b := by
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    have hxa : x a = ∑ b, K a b * h b := rfl
    calc (mass a : ℂ) * (‖x a‖ : ℂ) ^ 2 = (mass a : ℂ) * star (x a) * x a := by
          rw [mul_assoc, Complex.star_def, Complex.conj_mul']
      _ = _ := by
          rw [hxa, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [← hxa]
          ring
  have hle : wnorm mass x ^ 2 ≤ C * wnorm mass x * wnorm mass h := by
    rw [wnorm_sq mass hm x]
    have hnn : 0 ≤ ∑ s, mass s * ‖x s‖ ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hm s) (sq_nonneg _)
    calc ∑ s, mass s * ‖x s‖ ^ 2 = ‖((∑ s, mass s * ‖x s‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = _ := by rw [heq]
      _ ≤ _ := hK x h
  have hw := wnorm_nonneg mass x
  have hh := wnorm_nonneg mass h
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hC hh
  · have : wnorm mass x * wnorm mass x ≤ wnorm mass x * (C * wnorm mass h) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos
def pathSum (n: ℕ) (G: Fin (n + 1) → β → β → ℂ) (E: Fin n → β → β → ℂ) (u v: β → ℂ): ℂ :=
  ∑ b : Fin (n + 1) → β, ∑ a : Fin (n + 1) → β,
    u (b 0) * (∏ i, G i (b i) (a i)) * (∏ i : Fin n, E i (a i.castSucc) (b i.succ)) *
      v (a (Fin.last n))
def tailVec: (n: ℕ) → (Fin (n + 1) → β → β → ℂ) → (Fin n → β → β → ℂ) → (β → ℂ) → β → ℂ
  | 0, _, _, v => v
  | n + 1, G, E, v =>
      applyK (E 0) (applyK (G (Fin.succ 0)) (tailVec n (fun i => G i.succ) (fun i => E i.succ) v))
theorem sum_fin_cons {M: Type*} [AddCommMonoid M] (n: ℕ) (f: (Fin (n + 1) → β) → M) :
    ∑ b : Fin (n + 1) → β, f b = ∑ b0 : β, ∑ b' : Fin n → β, f (Fin.cons b0 b') := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl
theorem pathSum_eq: ∀ (n: ℕ) (G: Fin (n + 1) → β → β → ℂ) (E: Fin n → β → β → ℂ)
    (u v : β → ℂ), pathSum n G E u v = ∑ s, ∑ t, u s * G 0 s t * tailVec n G E v t := by
  intro n
  induction n with
  | zero =>
      intro G E u v
      unfold pathSum
      rw [sum_fin_cons]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_unique]
      rw [sum_fin_cons]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_unique]
      simp [tailVec, Fin.last, Finset.univ_eq_empty]
  | succ n ih =>
      intro G E u v
      unfold pathSum
      rw [sum_fin_cons]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [sum_fin_cons (n := n + 1)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have hih := ih (fun i => G i.succ) (fun i => E i.succ) (E 0 t) v
      simp only [pathSum] at hih
      have hc : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ :=
        fun i => Fin.ext rfl
      have hrw : ∀ (b' a' : Fin (n + 1) → β),
          u ((Fin.cons s b' : Fin (n + 2) → β) 0) *
            (∏ i, G i ((Fin.cons s b' : Fin (n + 2) → β) i)
              ((Fin.cons t a' : Fin (n + 2) → β) i)) *
            (∏ i : Fin (n + 1), E i ((Fin.cons t a' : Fin (n + 2) → β) i.castSucc)
              ((Fin.cons s b' : Fin (n + 2) → β) i.succ)) *
            v ((Fin.cons t a' : Fin (n + 2) → β) (Fin.last (n + 1))) =
          u s * G 0 s t * (E 0 t (b' 0) * (∏ i, G i.succ (b' i) (a' i)) *
            (∏ i : Fin n, E i.succ (a' i.castSucc) (b' i.succ)) * v (a' (Fin.last n))) := by
        intro b' a'
        rw [Fin.prod_univ_succ (n := n), Fin.prod_univ_succ (n := n + 1)]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, hc]
        rw [← Fin.succ_last, Fin.cons_succ]
        ring
      simp_rw [hrw, ← Finset.mul_sum]
      rw [hih]
      congr 1
      simp only [tailVec, applyK, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      apply Finset.sum_congr rfl
      intro t' _
      ring
theorem tailVec_bound (mass: β → ℝ) (hm: ∀ s, 0 ≤ mass s) (CG: ℝ) (hCG: 0 ≤ CG) :
    ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ) (c : Fin n → ℝ),
      (∀ i, 0 ≤ c i) → (∀ i, FinNormBound mass (G i) CG) →
      (∀ i, FinNormBound mass (E i) (c i)) → ∀ v : β → ℂ,
      wnorm mass (tailVec n G E v) ≤ CG ^ n * (∏ i, c i) * wnorm mass v := by
  intro n
  induction n with
  | zero =>
      intro G E c _ _ _ v
      simp [tailVec, Finset.univ_eq_empty]
  | succ n ih =>
      intro G E c hc hG hE v
      have h1 := ih (fun i => G i.succ) (fun i => E i.succ) (fun i => c i.succ)
        (fun i => hc i.succ) (fun i => hG i.succ) (fun i => hE i.succ) v
      set w := tailVec n (fun i => G i.succ) (fun i => E i.succ) v
      have h2 := applyK_bound mass hm (G (Fin.succ 0)) CG hCG (hG _) w
      have h3 := applyK_bound mass hm (E 0) (c 0) (hc 0) (hE 0) (applyK (G (Fin.succ 0)) w)
      have hprod : 0 ≤ ∏ i : Fin n, c i.succ := Finset.prod_nonneg fun i _ => hc i.succ
      change wnorm mass (applyK (E 0) (applyK (G (Fin.succ 0)) w)) ≤ _
      rw [Fin.prod_univ_succ]
      calc wnorm mass (applyK (E 0) (applyK (G (Fin.succ 0)) w))
          ≤ c 0 * wnorm mass (applyK (G (Fin.succ 0)) w) := h3
        _ ≤ c 0 * (CG * wnorm mass w) := mul_le_mul_of_nonneg_left h2 (hc 0)
        _ ≤ c 0 * (CG * (CG ^ n * (∏ i : Fin n, c i.succ) * wnorm mass v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCG) (hc 0)
        _ = _ := by ring
theorem pathSum_bound (mass: β → ℝ) (hm: ∀ s, 0 ≤ mass s) (CG: ℝ) (hCG: 0 ≤ CG)
    (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hG : ∀ i, FinNormBound mass (G i) CG)
    (hE : ∀ i, FinNormBound mass (E i) (c i)) (f v : β → ℂ) :
    ‖pathSum n G E (fun s => (mass s : ℂ) * star (f s)) v‖ ≤
      CG ^ (n + 1) * (∏ i, c i) * wnorm mass f * wnorm mass v := by
  rw [pathSum_eq]
  have h1 := hG 0 f (tailVec n G E v)
  have h2 := tailVec_bound mass hm CG hCG n G E c hc hG hE v
  have hf := wnorm_nonneg mass f
  calc _ ≤ CG * wnorm mass f * wnorm mass (tailVec n G E v) := h1
    _ ≤ CG * wnorm mass f * (CG ^ n * (∏ i, c i) * wnorm mass v) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hCG hf)
    _ = _ := by ring
end Erdos821.P3Lowrank
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Lowrank
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
noncomputable scoped instance bmsFintype (P : PrimeGroups) (M B : ℕ) : Fintype (BoundedMemoryState P M B) :=
  @Fintype.ofFinite _ (bounded_memoryState_finite P M B)
noncomputable scoped instance ghostChoiceFintype {M : ℕ} (s t : P.MemoryState M) : Fintype (Erdos821.S2Core.GhostChoice s t) :=
  inferInstance
noncomputable scoped instance edgeChoiceFintype (A : Model F P J m) (s : P.MemoryState (J + F.ell)) :
    Fintype (Erdos821.S2Core.EdgeChoice A s) :=
  inferInstance
open scoped Erdos821.P3Lowrank
def mkH {A: Model F P J m} {n B: ℕ} (d: BoundedHistoryData A n B): Erdos821.S2Core.MemoryHistory A n :=
  ⟨fun i => (d.1 i).val, fun i => (d.2.1 i).val, d.2.2.1, d.2.2.2⟩
theorem mkH_truncated {A: Model F P J m} {n B: ℕ} (d: BoundedHistoryData A n B) :
    (mkH d).Truncated B := fun i => ⟨(d.1 i).property, (d.2.1 i).property⟩
def truncEquiv (A: Model F P J m) (n B: ℕ) :
    BoundedHistoryData A n B ≃ ↥{H : Erdos821.S2Core.MemoryHistory A n | H.Truncated B} where
  toFun d := ⟨mkH d, mkH_truncated d⟩
  invFun H := ⟨fun i => ⟨H.val.before i, ((show H.val.Truncated B from H.property) i).1⟩,
    fun i => ⟨H.val.after i, ((show H.val.Truncated B from H.property) i).2⟩,
    H.val.ghost, H.val.edge⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem tsum_trunc (A: Model F P J m) (n B: ℕ) (f: Erdos821.S2Core.MemoryHistory A n → ℂ)
    (hf : ∀ H, ¬ H.Truncated B → f H = 0) :
    ∑' H, f H = ∑ d : BoundedHistoryData A n B, f (mkH d) := by
  have hs : Function.support f ⊆ {H : Erdos821.S2Core.MemoryHistory A n | H.Truncated B} := by
    intro H hH
    by_contra h
    exact hH (hf H h)
  rw [← tsum_subtype_eq_of_support_subset hs, ← (truncEquiv A n B).tsum_eq, tsum_fintype]
  rfl
def localFactor (A: Model F P J m) (n: ℕ)
    (Φ0 : P.MemoryState (J + F.ell) → ℂ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.GhostChoice s t → ℂ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (H : Erdos821.S2Core.MemoryHistory A n) : ℂ :=
  Φ0 (H.before 0) * (∏ i, φG i (H.before i) (H.after i) (H.ghost i)) *
    ∏ i, φE i (H.after i.castSucc) (H.before i.succ) (H.edge i)
theorem choice_sum (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℂ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.GhostChoice s t → ℂ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (bf af : Fin (n + 1) → P.MemoryState (J + F.ell)) :
    ∑ c1 : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (af i.castSucc),
        (if (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid then
          (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Weight rho theta *
            localFactor A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
      (if ∀ g, (bf 0).2.2 g = 0 then (P.memoryMass F J n (bf 0) : ℂ) * Φ0 (bf 0) else 0) *
        (∏ i, Erdos821.S2Core.memoryGhostKernel F J n rho i (φG i) (bf i) (af i)) *
        (∏ i : Fin n, Erdos821.S2Core.memoryEdgeKernel A n rho theta i .all (φE i) (af i.castSucc) (bf i.succ)) *
        (if ∀ g, (af (Fin.last n)).2.2 g = 0 then (1 : ℂ) else 0) := by
  set X0 : ℂ := if ∀ g, (bf 0).2.2 g = 0 then (P.memoryMass F J n (bf 0) : ℂ) * Φ0 (bf 0) else 0
    with hX0
  set Y0 : ℂ := if ∀ g, (af (Fin.last n)).2.2 g = 0 then (1 : ℂ) else 0 with hY0
  let gT : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (bf i) (af i) → ℂ := fun i c =>
    if (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧ Erdos821.S2Core.ghostChoiceValid c then
      (Erdos821.S2Core.ghostChoiceWeight F n rho i c : ℂ) * φG i (bf i) (af i) c else 0
  let eT : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (af i.castSucc) → ℂ := fun i c =>
    if Erdos821.S2Core.edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c then
      (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) : ℂ) *
        Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) c *
          φE i (af i.castSucc) (bf i.succ) c else 0
  have hpt : ∀ (c1 : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (bf i) (af i))
      (c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (af i.castSucc)),
      (if (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid then
          (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Weight rho theta *
            localFactor A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 := by
    intro c1 c2
    by_cases h0 : ∀ g, (bf 0).2.2 g = 0
    · by_cases hn : ∀ g, (af (Fin.last n)).2.2 g = 0
      · by_cases hg : ∀ i, (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧
            Erdos821.S2Core.ghostChoiceValid (c1 i)
        · by_cases he : ∀ i, Erdos821.S2Core.edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) (c2 i)
          · have hV : (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid := ⟨h0, hn, hg, he⟩
            rw [ite_eq_left hV, hX0, hY0, ite_eq_left h0, ite_eq_left hn]
            have hgT : ∀ i, gT i (c1 i) =
                (Erdos821.S2Core.ghostChoiceWeight F n rho i (c1 i) : ℂ) * φG i (bf i) (af i) (c1 i) :=
              fun i => ite_eq_left (hg i)
            have heT : ∀ i, eT i (c2 i) = (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) : ℂ) *
                Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) (c2 i) *
                  φE i (af i.castSucc) (bf i.succ) (c2 i) :=
              fun i => ite_eq_left (he i)
            simp only [hgT, heT, Erdos821.S2Core.MemoryHistory.Weight, localFactor, Finset.prod_mul_distrib]
            ring
          · have hV : ¬ (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid := fun hV => he hV.2.2.2
            obtain ⟨i, hi⟩ := not_forall.mp he
            rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
            ring
        · have hV : ¬ (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid := fun hV => hg hV.2.2.1
          obtain ⟨i, hi⟩ := not_forall.mp hg
          rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
          ring
      · have hV : ¬ (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid := fun hV => hn hV.2.1
        rw [ite_eq_right hV, hY0, ite_eq_right hn]
        ring
    · have hV : ¬ (⟨bf, af, c1, c2⟩ : Erdos821.S2Core.MemoryHistory A n).Valid := fun hV => h0 hV.1
      rw [ite_eq_right hV, hX0, ite_eq_right h0]
      ring
  have hG : ∀ i, ∑ c, gT i c = Erdos821.S2Core.memoryGhostKernel F J n rho i (φG i) (bf i) (af i) := by
    intro i
    unfold Erdos821.S2Core.memoryGhostKernel
    by_cases hag : (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1
    · rw [ite_eq_left hag]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : Erdos821.S2Core.ghostChoiceValid c
      · rw [ite_eq_left hc]
        exact ite_eq_left ⟨hag.1, hag.2, hc⟩
      · rw [ite_eq_right hc]
        exact ite_eq_right (fun h => hc h.2.2)
    · rw [ite_eq_right hag]
      apply Finset.sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => hag ⟨h.1, h.2.1⟩)
  have hE : ∀ i, ∑ c, eT i c =
      Erdos821.S2Core.memoryEdgeKernel A n rho theta i .all (φE i) (af i.castSucc) (bf i.succ) := by
    intro i
    unfold Erdos821.S2Core.memoryEdgeKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : Erdos821.S2Core.edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c
    · rw [ite_eq_left hc]
      simp only [eT, ite_eq_left hc]
      ring
    · rw [ite_eq_right hc]
      simp only [eT, ite_eq_right hc, mul_zero]
  have hsplit : ∀ c1 : (i : Fin (n + 1)) → Erdos821.S2Core.GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (af i.castSucc),
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 =
      (X0 * (∏ i, gT i (c1 i)) * Y0) * ∑ c2 : (i : Fin n) → Erdos821.S2Core.EdgeChoice A (af i.castSucc),
        ∏ i, eT i (c2 i) := by
    intro c1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c2 _
    ring
  simp only [hpt, hsplit]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum gT,
    ← Fintype.prod_sum eT]
  simp only [hG, hE]
  ring
theorem finNormBound_of_normBound {α: Type*} (keep: α → Prop) [Fintype {x // keep x}]
    (mass : α → ℝ) (K : α → α → ℂ) (C : ℝ) (h : NormBound mass (projectKernel keep K) C) :
    FinNormBound (fun s : {x // keep x} => mass s.val) (fun s t => K s.val t.val) C := by
  intro f g
  let S : Finset α := Finset.univ.map (Function.Embedding.subtype keep)
  let f' : α → ℂ := fun x => if hx : keep x then f ⟨x, hx⟩ else 0
  let g' : α → ℂ := fun x => if hx : keep x then g ⟨x, hx⟩ else 0
  have h1 := h S S f' g'
  have hf' : ∀ s : {x // keep x}, f' s.val = f s := fun s => dite_eq_left s.property
  have hg' : ∀ s : {x // keep x}, g' s.val = g s := fun s => dite_eq_left s.property
  have hp : ∀ s t : {x // keep x}, projectKernel keep K s.val t.val = K s.val t.val :=
    fun s t => ite_eq_left ⟨s.property, t.property⟩
  simp only [S, Finset.sum_map, Function.Embedding.coe_subtype, hf', hg', hp] at h1
  exact h1
theorem boundary_sum_le (A: Model F P J m) (n B: ℕ) :
    ∑ s : BoundedMemoryState P (J + F.ell) B,
      (if ∀ g, s.val.2.2 g = 0 then P.memoryMass F J n s.val else 0) ≤
        initialMemoryBoundaryMass A n := by
  rw [← Finset.sum_filter]
  let T := (Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
    ∀ g, s.val.2.2 g = 0)).map (Function.Embedding.subtype _)
  calc ∑ s ∈ Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
        ∀ g, s.val.2.2 g = 0), P.memoryMass F J n s.val
      = ∑ x ∈ T, P.memoryMass F J n x := by
        simp only [T, Finset.sum_map, Function.Embedding.coe_subtype]
    _ ≤ ∑ x ∈ T, |P.memoryMass F J n x| := Finset.sum_le_sum fun x _ => le_abs_self _
    _ ≤ _ := by
        apply Erdos821.P3Tail.start_sum_le A n T
        intro x hx
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact hs
theorem star_ite_mul (p: Prop) [Decidable p] (x: ℝ) (z: ℂ) :
    (x : ℂ) * star (if p then star z else 0) = if p then (x : ℂ) * z else 0 := by
  split_ifs <;> simp
theorem local_history_bound (A: Model F P J m) (n B: ℕ) (rho theta CG: ℝ) (c: Fin n → ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℂ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.GhostChoice s t → ℂ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (hmass : ∀ s, 0 ≤ P.memoryMass F J n s) (hCG : 0 ≤ CG) (hc : ∀ i, 0 ≤ c i)
    (hΦ0 : ∀ s, ‖Φ0 s‖ ≤ 1)
    (hG : ∀ i, NormBound (P.memoryMass F J n)
      (projectKernel (fun s => P.memorySize s ≤ B) (Erdos821.S2Core.memoryGhostKernel F J n rho i (φG i))) CG)
    (hE : ∀ i, NormBound (P.memoryMass F J n)
      (projectKernel (fun s => P.memorySize s ≤ B)
        (Erdos821.S2Core.memoryEdgeKernel A n rho theta i .all (φE i))) (c i)) :
    ‖∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid then (mkH d).Weight rho theta * localFactor A n Φ0 φG φE (mkH d)
          else 0)‖ ≤
      initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i := by
  let mass' : BoundedMemoryState P (J + F.ell) B → ℝ := fun s => P.memoryMass F J n s.val
  let Gk : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B →
      BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun i s t => Erdos821.S2Core.memoryGhostKernel F J n rho i (φG i) s.val t.val
  let Ek : Fin n → BoundedMemoryState P (J + F.ell) B →
      BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun i s t => Erdos821.S2Core.memoryEdgeKernel A n rho theta i .all (φE i) s.val t.val
  let f : BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun s => if ∀ g, s.val.2.2 g = 0 then star (Φ0 s.val) else 0
  let v : BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0
  have hsum : (∑ d : BoundedHistoryData A n B,
      (if (mkH d).Valid then (mkH d).Weight rho theta * localFactor A n Φ0 φG φE (mkH d)
        else 0)) = pathSum n Gk Ek (fun s => (mass' s : ℂ) * star (f s)) v := by
    unfold pathSum
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    refine (choice_sum A n rho theta Φ0 φG φE (fun i => (b i).val) (fun i => (a i).val)).trans ?_
    simp only [mass', f, star_ite_mul]
    rfl
  rw [hsum]
  have hmass' : ∀ s, 0 ≤ mass' s := fun s => hmass s.val
  have hfin := pathSum_bound mass' hmass' CG hCG n Gk Ek c hc
    (fun i => finNormBound_of_normBound (fun s => P.memorySize s ≤ B) _ _ CG (hG i))
    (fun i => finNormBound_of_normBound (fun s => P.memorySize s ≤ B) _ _ (c i) (hE i)) f v
  set M := initialMemoryBoundaryMass A n with hMdef
  have hbd := boundary_sum_le A n B
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : wnorm mass' f ≤ Real.sqrt M := by
    apply Real.sqrt_le_sqrt
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) hbd
    show mass' s * ‖f s‖ ^ 2 ≤ if ∀ g, s.val.2.2 g = 0 then P.memoryMass F J n s.val else 0
    by_cases hs : ∀ g, s.val.2.2 g = 0
    · simp only [f, ite_eq_left hs, norm_star]
      have h1 : ‖Φ0 s.val‖ ^ 2 ≤ 1 := by
        have := hΦ0 s.val
        have h0 := norm_nonneg (Φ0 s.val)
        nlinarith
      calc mass' s * ‖Φ0 s.val‖ ^ 2 ≤ mass' s * 1 := mul_le_mul_of_nonneg_left h1 (hmass' s)
        _ = _ := mul_one _
    · simp only [f, ite_eq_right hs, norm_zero]
      simp
  have hv : wnorm mass' v ≤ Real.sqrt M := by
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) hbd
    by_cases hs : ∀ g, s.val.2.2 g = 0
    · simp only [v, ite_eq_left hs, norm_one]
      simp [mass']
    · simp only [v, ite_eq_right hs, norm_zero]
      simp
  have hK : 0 ≤ CG ^ (n + 1) * ∏ i, c i :=
    mul_nonneg (pow_nonneg hCG _) (Finset.prod_nonneg fun i _ => hc i)
  calc _ ≤ CG ^ (n + 1) * (∏ i, c i) * wnorm mass' f * wnorm mass' v := hfin
    _ ≤ CG ^ (n + 1) * (∏ i, c i) * Real.sqrt M * Real.sqrt M := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hf hK) hv (wnorm_nonneg _ _)
        exact mul_nonneg hK (Real.sqrt_nonneg _)
    _ = M * CG ^ (n + 1) * ∏ i, c i := by
        rw [mul_assoc (CG ^ (n + 1) * ∏ i, c i), Real.mul_self_sqrt hM]
        ring
end Erdos821.P3Lowrank
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Lowrank
open Erdos821.Blueprint.Graph Erdos821.S2Core
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def addrLoc {M n B: ℕ}: Erdos821.S2Core.BirthAddress P M n B → Unit ⊕ (Fin n ⊕ Fin (n + 1))
  | .inl _ => .inl ()
  | .inr (.inl (i, _, _)) => .inr (.inl i)
  | .inr (.inr (i, _, _)) => .inr (.inr i)
def initVal {M n B: ℕ}: Erdos821.S2Core.BirthAddress P M n B → P.MemoryState M → ℕ
  | .inl (g, h), s => (s.2.1 g.val h).val
  | _, _ => 0
def ghostPerf {M n B: ℕ} (x: Erdos821.S2Core.BirthAddress P M n B) {s t: P.MemoryState M}
    (c : Erdos821.S2Core.GhostChoice s t) : Prop :=
  match x with
  | .inr (.inr (_, g, h)) => h.val < (c.2.1 g).val
  | _ => False
def ghostVal {M n B: ℕ} (x: Erdos821.S2Core.BirthAddress P M n B) {s t: P.MemoryState M}
    (c : Erdos821.S2Core.GhostChoice s t) : ℕ :=
  match x with
  | .inr (.inr (_, g, h)) =>
      if hh : h.val < (c.2.1 g).val then (c.2.2 g ⟨h.val, hh⟩).val else 0
  | _ => 0
def edgePerf (A: Model F P J m) {n B: ℕ} (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    {s : P.MemoryState (J + F.ell)} (c : Erdos821.S2Core.EdgeChoice A s) : Prop :=
  match x with
  | .inr (.inl (_, g, h)) =>
      h ∈ Finset.univ.filter (fun h => ¬ (A.pattern c.2.2.1).shared g.val h ∧
        h ∉ c.2.2.2.2.2.1 g)
  | _ => False
def edgeVal (A: Model F P J m) {n B: ℕ} (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    {s : P.MemoryState (J + F.ell)} (t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) : ℕ :=
  match x with
  | .inr (.inl (_, g, h)) => ((Erdos821.S2Core.permuteActive c.2.1 t).2.1 g.val h).val
  | _ => 0
def addrIdx (P: PrimeGroups) (M n B: ℕ) :
    Fin (Fintype.card (Erdos821.S2Core.BirthAddress P M n B)) → Erdos821.S2Core.BirthAddress P M n B :=
  (Fintype.equivFin _).symm
section Local
variable {A: Model F P J m} {n: ℕ} (H: Erdos821.S2Core.MemoryHistory A n) (B: ℕ)
theorem loc_init (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B) (hx: addrLoc x = .inl ()) :
    H.addressPerformed B x ∧ H.addressValue B x = initVal x (H.before 0) := by
  rcases x with ⟨g, h⟩ | ⟨i, g, h⟩ | ⟨i, g, h⟩
  · exact ⟨trivial, rfl⟩
  · simp [addrLoc] at hx
  · simp [addrLoc] at hx
theorem loc_ghost (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B) (i: Fin (n + 1))
    (hx : addrLoc x = .inr (.inr i)) :
    (H.addressPerformed B x ↔ ghostPerf x (H.ghost i)) ∧
      H.addressValue B x = ghostVal x (H.ghost i) := by
  rcases x with ⟨g, h⟩ | ⟨i', g, h⟩ | ⟨i', g, h⟩
  · simp [addrLoc] at hx
  · simp [addrLoc] at hx
  · simp only [addrLoc, Sum.inr.injEq] at hx
    subst hx
    exact ⟨Iff.rfl, rfl⟩
theorem loc_edge (x: Erdos821.S2Core.BirthAddress P (J + F.ell) n B) (i: Fin n)
    (hx : addrLoc x = .inr (.inl i)) :
    (H.addressPerformed B x ↔ edgePerf A x (H.edge i)) ∧
      H.addressValue B x = edgeVal A x (H.before i.succ) (H.edge i) := by
  rcases x with ⟨g, h⟩ | ⟨i', g, h⟩ | ⟨i', g, h⟩
  · simp [addrLoc] at hx
  · simp only [addrLoc, Sum.inr.injEq, Sum.inl.injEq] at hx
    subst hx
    refine ⟨?_, rfl⟩
    simp only [Erdos821.S2Core.MemoryHistory.addressPerformed, Erdos821.S2Core.MemoryHistory.freshTargetSlots, edgePerf]
  · simp [addrLoc] at hx
end Local
variable (A: Model F P J m) (n B: ℕ)
end Erdos821.P3Lowrank
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
