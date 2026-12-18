import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FullAtomTransferWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CellGroupExponentialCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Mathlib.Data.Fintype.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DirectedPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSamples
import Mathlib.Logic.Equiv.Prod

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SpectatorWeightFactorization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate BigOperators

theorem recursiveTransferWeight_mul_leaf {State : Type*}
    (sys : TransferHistorySystem State) (F G : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight sys (fun σ s => F σ s * G σ s) cutoff n σ t =
      recursiveTransferWeight sys F cutoff n σ t *
        recursiveTransferWeight sys G (fun _ _ _ _ => 1) n σ t := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp only [recursiveTransferWeight]
    split_ifs with hv
    · rw [ih, ih]
      simp only [star_mul, Complex.ofReal_one, one_mul]
      ring
    · simp only [zero_mul]

theorem copyScheduleSurvives_outside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .outside) (n : ℕ) :
    CopyScheduleSurvives role n (copyScheduleOutside n i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_, ?_⟩ <;> rw [copyScheduleRole_outside, hi] <;> rfl

noncomputable def persistentSpectatorAtom {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .outside) (n : ℕ) : CopyScheduleAtoms role n :=
  ⟨copyScheduleOutside n i, copyScheduleSurvives_outside role i hi n⟩

theorem persistentSpectatorAtom_reverse {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .outside) (n : ℕ) (b : Bool) (P : A)
    (x : CopyScheduleAtoms role (n + 1) → A) :
    reverseCopyLabelMap role n b P x (persistentSpectatorAtom role i hi n) =
      x (persistentSpectatorAtom role i hi (n + 1)) := by
  let y : CopyScheduleY role n := ⟨copyScheduleOutside n i,
    copyScheduleSurvives_outside role i hi n,
    by rw [copyScheduleRole_outside, hi]; rfl,
    by rw [copyScheduleRole_outside, hi]; rfl⟩
  exact reverseCopyLabelMap_retained role n b P x y

theorem coprime_spectator_cast_ne_zero {q P : ℕ} [Fact q.Prime]
    (h : P.Coprime q) : (P : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ P := (ZMod.natCast_eq_zero_iff P q).mp hz
  have ho : q ∣ 1 := by
    rw [← h.gcd_eq_one]
    exact Nat.dvd_gcd hd (dvd_refl q)
  exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp ho)


theorem full_support_spectator_cutoff {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (i : I) (hi : role i = .outside) {q : ℕ} [Fact q.Prime]
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hq : x (persistentSpectatorAtom role i hi n) = q)
    (hc : scheduleAtomFullCoprimeValid role childBound pivotBound n x t)
    (G : ScheduleAtomState role → ℤ → ℂ) :
    recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound) G
      (spectatorHistoryCutoff (q := q) (scheduleAtomSystem role childBound pivotBound)) n ⟨n, x⟩ t =
    recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound) G
      (fun _ _ _ _ => 1) n ⟨n, x⟩ t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let sys := scheduleAtomSystem role childBound pivotBound
    let P := historyPivot sys ⟨n + 1, x⟩ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    have hPq : P.Coprime q := by
      have h := hc.2.1 (persistentSpectatorAtom role i hi (n + 1))
      simpa only [hq] using h
    have hP0 := coprime_spectator_cast_ne_zero hPq
    have hL := ih (reverseCopyLabelMap role n true P x) t.2.1
      (by rw [persistentSpectatorAtom_reverse]; exact hq) hc.2.2.1
    have hR := ih (reverseCopyLabelMap role n false P x) t.2.2
      (by rw [persistentSpectatorAtom_reverse]; exact hq) hc.2.2.2
    change recursiveTransferWeight sys G _ (n + 1) ⟨n + 1, x⟩ t = _
    simp only [recursiveTransferWeight]
    split_ifs
    · change (spectatorHistoryCutoff sys ⟨n + 1, x⟩ t.1
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ℂ) * _ * _ = _
      have hcut : spectatorHistoryCutoff (q := q) sys ⟨n + 1, x⟩ t.1
          (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) = 1 := by
        exact ite_eq_right hP0
      rw [hcut, Complex.ofReal_one, one_mul]
      change _ * star _ = (1 : ℂ) * _ * star _
      simpa only [sys, scheduleAtomSystem, scheduleAtomChild, one_mul, P] using
        congrArg₂ (fun a b : ℂ => a * star b) hL hR
    · rfl

theorem fullAtomTransferWeight_spectator_factor {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : I) (hi : role i = .outside) {q : ℕ} [Fact q.Prime]
    (modulus : ScheduleAtomState role → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    (F : ScheduleAtomState role → ℤ → ℂ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hq : x (persistentSpectatorAtom role i hi n) = q) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun σ s => F σ s * spectatorHistoryLeaf modulus g D σ s) n x t =
      fullAtomTransferWeight role childBound pivotBound ranges F n x t *
        spectatorHistoryWeight (scheduleAtomSystem role childBound pivotBound) modulus g D n ⟨n, x⟩ t := by
  unfold fullAtomTransferWeight
  split_ifs with h
  · rw [recursiveTransferWeight_mul_leaf]
    rw [← full_support_spectator_cutoff role childBound pivotBound i hi n x t hq h.1
      (spectatorHistoryLeaf modulus g D)]
    rfl
  · simp only [zero_mul]

theorem fullAtomTransferWeight_mul_leaf {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (F G : ScheduleAtomState role → ℤ → ℂ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun σ s => F σ s * G σ s) n x t =
      fullAtomTransferWeight role childBound pivotBound ranges F n x t *
        recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
          G (fun _ _ _ _ => 1) n ⟨n, x⟩ t := by
  unfold fullAtomTransferWeight
  split_ifs
  · exact recursiveTransferWeight_mul_leaf _ F G _ n ⟨n, x⟩ t
  · exact (zero_mul _).symm

theorem fullAtomTransferWeight_prod_leaf {I J : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (F : ScheduleAtomState role → ℤ → ℂ)
    (G : J → ScheduleAtomState role → ℤ → ℂ) (S : Finset J)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun σ s => F σ s * ∏ j ∈ S, G j σ s) n x t =
      fullAtomTransferWeight role childBound pivotBound ranges F n x t *
        ∏ j ∈ S, recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
          (G j) (fun _ _ _ _ => 1) n ⟨n, x⟩ t := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp only [Finset.prod_empty, mul_one]
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    have he : (fun σ s => F σ s * (G j σ s * ∏ k ∈ S, G k σ s)) =
        (fun σ s => (F σ s * G j σ s) * ∏ k ∈ S, G k σ s) := by
      funext σ s
      exact (mul_assoc _ _ _).symm
    rw [he, ih, fullAtomTransferWeight_mul_leaf]
    exact mul_assoc _ _ _

theorem fullAtomTransferWeight_spectator_tree {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : I) (hi : role i = .outside) {q : ℕ} [Fact q.Prime]
    (modulus : ScheduleAtomState role → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    (F : ScheduleAtomState role → ℤ → ℂ) {n : ℕ} {C : (ZMod q)ˣ}
    (T : RationalTreeData (ZMod q)ˣ n C)
    (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (XL XR : (ZMod q)ˣ) (bulk : TreeLeafTuple (ZMod q)ˣ n)
    (hq : x (persistentSpectatorAtom role i hi n) = q)
    (hreal : SpectatorHistoryRealizes (scheduleAtomSystem role childBound pivotBound)
      modulus T ⟨n, x⟩ t XL XR bulk) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun σ s => F σ s * spectatorHistoryLeaf modulus g D σ s) n x t =
      fullAtomTransferWeight role childBound pivotBound ranges F n x t *
        rationalTreeAmplitude g D T XL XR (transferConjugations n false) bulk := by
  rw [fullAtomTransferWeight_spectator_factor role childBound pivotBound ranges i hi
    modulus g D F n x t hq]
  congr 1
  exact spectatorHistoryWeight_eq_tree _ modulus g D T ⟨n, x⟩ t XL XR bulk hreal false

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentScheduleMap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def copyScheduleMap {I J : Type*} (f : I → J) :
    (n : ℕ) → CopyScheduleVertex I n → CopyScheduleVertex J n
  | 0, i => f i
  | n + 1, .inl (b, i) => .inl (b, copyScheduleMap f n i)
  | n + 1, .inr i => .inr (copyScheduleMap f n i)

@[simp] theorem copyScheduleOrigin_map {I J : Type*} (f : I → J)
    (n : ℕ) (i : CopyScheduleVertex I n) :
    copyScheduleOrigin n (copyScheduleMap f n i) = f (copyScheduleOrigin n i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases i with ⟨b, i⟩ | i <;> exact ih i

@[simp] theorem copyScheduleMap_positive {I J : Type*} (f : I → J) (n : ℕ) (i : I) :
    copyScheduleMap f n (copySchedulePositive n i) = copySchedulePositive n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun i => Sum.inl (true, i)) ih

@[simp] theorem copyScheduleMap_path {I J : Type*} (f : I → J) (n : ℕ)
    (path : Fin n → Bool) (i : I) :
    copyScheduleMap f n (copySchedulePath n path i) = copySchedulePath n path (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun i => Sum.inl (path (Fin.last n), i)) (ih _)

@[simp] theorem copyScheduleRole_map {I J : Type*} (f : I → J)
    (role : J → CopyScheduleRole) (n : ℕ) (i : CopyScheduleVertex I n) :
    copyScheduleRole role n (copyScheduleMap f n i) = copyScheduleRole (role ∘ f) n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases i with ⟨b, i⟩ | i
    · exact congrArg (fun r => r.afterCopy b) (ih i)
    · exact ih i

theorem copyScheduleSurvives_map_iff {I J : Type*} (f : I → J)
    (role : J → CopyScheduleRole) (n : ℕ) (i : CopyScheduleVertex I n) :
    CopyScheduleSurvives role n (copyScheduleMap f n i) ↔
      CopyScheduleSurvives (role ∘ f) n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases i with ⟨b, i⟩ | i
    · change (_ ∧ _) ↔ (_ ∧ _)
      rw [ih, copyScheduleRole_map]
    · change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
      rw [ih, copyScheduleRole_map]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhaseGiantTest.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def complexUnitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

@[simp] theorem complexUnitPhase_zero : complexUnitPhase 0 = 0 := by
  simp [complexUnitPhase]

theorem complexUnitPhase_norm_le (z : ℂ) : ‖complexUnitPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexUnitPhase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [div_self (norm_ne_zero_iff.mpr hz)]

theorem complexUnitPhase_conj (z : ℂ) :
    complexUnitPhase (conj z) = conj (complexUnitPhase z) := by
  simp only [complexUnitPhase, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

theorem complexUnitPhase_mul_conj (z : ℂ) :
    complexUnitPhase z * conj z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    unfold complexUnitPhase
    rw [div_mul_eq_mul_div, Complex.mul_conj']
    field_simp

noncomputable def densityFourierInverse {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (x : ZMod p) : ℂ := densityFourier g (-x)

noncomputable def phaseGiantPhysical {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) : ZMod p → ℂ :=
  densityFourierInverse (fun b => complexUnitPhase (g b))

theorem additiveFourier_reflect {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (x : ZMod p) :
    additiveFourier (fun b => g (-b)) x = additiveFourier g (-x) := by
  simp only [additiveFourier_apply]
  apply congrArg (fun z : ℂ => (p : ℂ)⁻¹ * z)
  apply Fintype.sum_equiv (Equiv.neg (ZMod p))
  intro b
  simp only [Equiv.neg_apply, neg_neg, neg_mul, mul_neg]

theorem densityFourierInverse_real {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (hg : ∀ b, g (-b) = conj (g b)) (x : ZMod p) :
    (densityFourierInverse g x).im = 0 := by
  have hr : (fun b => conj (g b)) = fun b => g (-b) := funext fun b => (hg b).symm
  have he := additiveFourier_conj g x
  rw [hr, additiveFourier_reflect] at he
  have hc : conj (densityFourierInverse g x) = densityFourierInverse g x := by
    unfold densityFourierInverse densityFourier
    rw [map_mul, Complex.conj_ofReal, ← he]
  have hh := congrArg Complex.im hc
  simp only [Complex.conj_im] at hh
  linarith

theorem phaseGiantPhysical_real {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (hg : ∀ b, g (-b) = conj (g b)) (x : ZMod p) :
    (phaseGiantPhysical g x).im = 0 := by
  apply densityFourierInverse_real
  intro b
  rw [hg, complexUnitPhase_conj]

theorem densityFourierInverse_energy {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    (∑ x, ‖densityFourierInverse g x‖ ^ 2) = ∑ b, ‖g b‖ ^ 2 := by
  rw [← densityFourier_energy g]
  exact (Equiv.neg (ZMod p)).bijective.sum_comp (fun x => ‖densityFourier g x‖ ^ 2)

theorem phaseGiantPhysical_energy {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    (∑ x, ‖phaseGiantPhysical g x‖ ^ 2) ≤ p := by
  rw [phaseGiantPhysical, densityFourierInverse_energy]
  calc
    _ ≤ ∑ _b : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun b _ =>
      by simpa only [one_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (complexUnitPhase_norm_le (g b)) 2
    _ = _ := by simp

theorem phaseGiantPhysical_bound {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (x : ZMod p) :
    ‖phaseGiantPhysical g x‖ ≤ Real.sqrt p := by
  have hx : ‖phaseGiantPhysical g x‖ ^ 2 ≤ p :=
    (Finset.single_le_sum (fun b _ => sq_nonneg ‖phaseGiantPhysical g b‖)
      (Finset.mem_univ x)).trans (phaseGiantPhysical_energy g)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ),
    norm_nonneg (phaseGiantPhysical g x)]

theorem densityFourier_pairing {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) :
    (∑ x, f x * densityFourierInverse g x) =
      ∑ b, densityFourier f (-b) * g b := by
  simp only [densityFourierInverse, densityFourier, additiveFourier_apply,
    Finset.mul_sum, mul_neg, neg_neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm b x]
  ring

theorem phaseGiantPhysical_pairing {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ)
    (hf : ∀ b, densityFourier f (-b) = conj (densityFourier f b)) :
    (∑ x, f x * phaseGiantPhysical (densityFourier f) x) =
      ((∑ b, ‖densityFourier f b‖ : ℝ) : ℂ) := by
  rw [phaseGiantPhysical, densityFourier_pairing, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hf, mul_comm, complexUnitPhase_mul_conj]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhaseGiantMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem densityFourier_reflect {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (x : ZMod p) :
    densityFourier (fun b => g (-b)) x = densityFourier g (-x) := by
  simp only [densityFourier, additiveFourier_reflect]

theorem densityFourier_twice {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (x : ZMod p) :
    densityFourier (densityFourier g) x = g (-x) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hs : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = p := by
    exact_mod_cast (by simpa only [pow_two] using Real.sq_sqrt (Nat.cast_nonneg p))
  unfold densityFourier
  rw [additiveFourier_const_mul, additiveFourier_twice]
  calc
    _ = ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) * (p : ℂ)⁻¹ * g (-x) := by ring
    _ = _ := by rw [hs, mul_inv_cancel₀ hp, one_mul]

theorem densityFourier_inverse {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (x : ZMod p) :
    densityFourier (densityFourierInverse g) x = g x := by
  change densityFourier (fun b => densityFourier g (-b)) x = g x
  rw [densityFourier_reflect, densityFourier_twice, neg_neg]


theorem phaseGiantPhysical_transform {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (b : ZMod p) :
    densityFourier (phaseGiantPhysical g) b = complexUnitPhase (g b) :=
  densityFourier_inverse _ _

theorem densityFourierInverse_sum {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    (∑ x, densityFourierInverse g x) = (Real.sqrt (p : ℝ) : ℂ) * g 0 := by
  have hi := additiveFourier_inversion g 0
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one] at hi
  unfold densityFourierInverse densityFourier
  have hn : (∑ x, additiveFourier g (-x)) = ∑ x, additiveFourier g x := by
    simpa only [Equiv.neg_apply] using
      (Equiv.neg (ZMod p)).bijective.sum_comp (additiveFourier g)
  rw [← Finset.mul_sum, hn, ← hi]

theorem phaseGiantPhysical_sum_zero {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (hg : g 0 = 0) : (∑ x, phaseGiantPhysical g x) = 0 := by
  rw [phaseGiantPhysical, densityFourierInverse_sum, hg, complexUnitPhase_zero, mul_zero]

theorem phaseGiantPhysical_support_sum {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) :
    (∑ x ∈ S, phaseGiantPhysical (normalizedResidueTransform S) x) =
      (Real.sqrt (residueVariance S) : ℂ) *
        ((∑ b, ‖normalizedResidueTransform S b‖ : ℝ) : ℂ) := by
  let T := phaseGiantPhysical (normalizedResidueTransform S)
  have hs : (Real.sqrt (residueVariance S) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (residueVariance_pos S hS hSp)).ne'
  have hp := phaseGiantPhysical_pairing (normalizedResidueIndicator S)
    (normalizedResidueTransform_neg S)
  change (∑ x, normalizedResidueIndicator S x * T x) =
    ((∑ b, ‖normalizedResidueTransform S b‖ : ℝ) : ℂ) at hp
  have hzero : ∑ x, T x = 0 :=
    phaseGiantPhysical_sum_zero _ (normalizedResidueTransform_zero S)
  have he (x : ZMod p) : normalizedResidueIndicator S x * T x =
      ((if x ∈ S then T x else 0) - (residueDensity S : ℂ) * T x) /
        (Real.sqrt (residueVariance S) : ℂ) := by
    unfold normalizedResidueIndicator centeredDensity residueDensity
    split_ifs <;> push_cast <;> ring
  simp_rw [he] at hp
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero] at hp
  have hsum : (∑ x : ZMod p, if x ∈ S then T x else 0) = ∑ x ∈ S, T x := by simp
  rw [hsum] at hp
  exact ((div_eq_iff hs).mp hp).trans (mul_comm _ _)


theorem phaseGiantPhysical_uniform_mean_lower {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hσ : residueDensity S ≤ 2 / 3) :
    (1 / 2 : ℝ) * ((p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖) ≤
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, (phaseGiantPhysical (normalizedResidueTransform S) x).re := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hσpos : 0 < residueDensity S := div_pos hc hp
  have hvar := residueVariance_pos S hS hSp
  have hroot : residueDensity S / 2 ≤ Real.sqrt (residueVariance S) := by
    have hs := Real.sq_sqrt hvar.le
    dsimp only [residueVariance] at hs ⊢
    have hnn := Real.sqrt_nonneg (residueDensity S * (1 - residueDensity S))
    nlinarith
  have hσp : residueDensity S * p = S.card := by
    unfold residueDensity
    exact div_mul_cancel₀ _ hp.ne'
  have hcoeff : (1 / 2 : ℝ) * (p : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ * Real.sqrt (residueVariance S) := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hp hc)).mp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hroot hp.le]
  have he := congrArg Complex.re (phaseGiantPhysical_support_sum S hS hSp)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  rw [he]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff
    (Finset.sum_nonneg (s := Finset.univ) fun b _ => norm_nonneg (normalizedResidueTransform S b))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhaseGiantCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem phaseGiantPhysical_empirical_error {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (μ : ZMod p → ℝ) (g : ZMod p → ℂ) :
    ‖(∑ x ∈ S, (μ x : ℂ) * phaseGiantPhysical g x) -
      (S.card : ℂ)⁻¹ * ∑ x ∈ S, phaseGiantPhysical g x‖ ^ 2 ≤
        (p : ℝ) * ∑ x ∈ S, (μ x - 1 / (S.card : ℝ)) ^ 2 := by
  have henergy : (∑ x ∈ S, ‖phaseGiantPhysical g x‖ ^ 2) ≤ (p : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans
      (phaseGiantPhysical_energy g)
  have h := centered_test_bound S μ (phaseGiantPhysical g) p henergy
  convert h using 1
  congr 2
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]


theorem phaseGiant_weighted_empirical_error {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (μ : ∀ i, ZMod (p i) → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : ℝ)
    (hbudget : (∑ i, w i * ((p i : ℝ) *
      ∑ x ∈ S i, (μ i x - 1 / ((S i).card : ℝ)) ^ 2)) ≤ B) :
    ‖∑ i, (w i : ℂ) * ((∑ x ∈ S i, (μ i x : ℂ) * phaseGiantPhysical (g i) x) -
      ((S i).card : ℂ)⁻¹ * ∑ x ∈ S i, phaseGiantPhysical (g i) x)‖ ≤
      Real.sqrt (∑ i, w i) * Real.sqrt B := by
  let E := fun i => (∑ x ∈ S i, (μ i x : ℂ) * phaseGiantPhysical (g i) x) -
    ((S i).card : ℂ)⁻¹ * ∑ x ∈ S i, phaseGiantPhysical (g i) x
  have he : (∑ i, w i * ‖E i‖ ^ 2) ≤ B := by
    apply le_trans _ hbudget
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (phaseGiantPhysical_empirical_error (S i) (μ i) (g i)) (hw i)
  have h := weighted_correlation_le_sqrt_energy Finset.univ w (fun _ => 1) E
    (fun i _ => hw i)
  simp only [one_mul, norm_one, one_pow, mul_one] at h
  have hc : ‖∑ i, (w i : ℂ) * E i‖ = ‖∑ i, (w i : ℂ) * star (E i)‖ := by
    calc
      _ = ‖starRingEnd ℂ (∑ i, (w i : ℂ) * E i)‖ := (Complex.norm_conj _).symm
      _ = _ := by simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def]
  change ‖∑ i, (w i : ℂ) * E i‖ ≤ _
  rw [hc]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))


theorem phaseGiant_weighted_empirical_mean_lower {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (μ : ∀ i, ZMod (p i) → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : ℝ)
    (hbudget : (∑ i, w i * ((p i : ℝ) *
      ∑ x ∈ S i, (μ i x - 1 / ((S i).card : ℝ)) ^ 2)) ≤ B) :
    (∑ i, w i * (((S i).card : ℝ)⁻¹ *
      ∑ x ∈ S i, (phaseGiantPhysical (g i) x).re)) -
        Real.sqrt (∑ i, w i) * Real.sqrt B ≤
      ∑ i, w i * ∑ x ∈ S i, μ i x * (phaseGiantPhysical (g i) x).re := by
  have h := phaseGiant_weighted_empirical_error p S μ g w hw B hbudget
  let e : ℂ := ∑ i, (w i : ℂ) * ((∑ x ∈ S i, (μ i x : ℂ) * phaseGiantPhysical (g i) x) -
    ((S i).card : ℂ)⁻¹ * ∑ x ∈ S i, phaseGiantPhysical (g i) x)
  have he : -e.re ≤ ‖e‖ := by
    simpa only [Complex.neg_re, norm_neg] using Complex.re_le_norm (-e)
  have hr : e.re =
      (∑ i, w i * ∑ x ∈ S i, μ i x * (phaseGiantPhysical (g i) x).re) -
      (∑ i, w i * (((S i).card : ℝ)⁻¹ * ∑ x ∈ S i, (phaseGiantPhysical (g i) x).re)) := by
    dsimp only [e]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_sub, Finset.sum_sub_distrib]
  change ‖e‖ ≤ _ at h
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MaskedPhaseGiantMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

@[simp] theorem phaseGiantPhysical_zero {p : ℕ} [NeZero p] (x : ZMod p) :
    phaseGiantPhysical (fun _ : ZMod p => (0 : ℂ)) x = 0 := by
  simp [phaseGiantPhysical, densityFourierInverse, densityFourier, additiveFourier_apply]

noncomputable def favorablePhaseTransform {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] (S : ∀ i, Finset (ZMod (p i)))
    (F : Finset I) (i : I) : ZMod (p i) → ℂ :=
  if i ∈ F then normalizedResidueTransform (S i) else fun _ => 0

theorem favorablePhaseTransform_real {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (S : ∀ i, Finset (ZMod (p i)))
    (F : Finset I) (i : I) (x : ZMod (p i)) :
    (phaseGiantPhysical (favorablePhaseTransform p S F i) x).im = 0 := by
  apply phaseGiantPhysical_real
  intro b
  by_cases hi : i ∈ F
  · simpa only [favorablePhaseTransform, ite_eq_left hi] using normalizedResidueTransform_neg (S i) b
  · simp only [favorablePhaseTransform, ite_eq_right hi, map_zero]


theorem favorablePhase_uniform_mean_lower {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (S : ∀ i, Finset (ZMod (p i)))
    (F : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (γ : ℝ)
    (hS : ∀ i ∈ F, (S i).Nonempty) (hSp : ∀ i ∈ F, (S i).card < p i)
    (hσ : ∀ i ∈ F, residueDensity (S i) ≤ 2 / 3)
    (hγ : ∀ i ∈ F, γ ≤ (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖) :
    (γ / 2) * (∑ i ∈ F, w i) ≤
      ∑ i, w i * (((S i).card : ℝ)⁻¹ *
        ∑ x ∈ S i, (phaseGiantPhysical (favorablePhaseTransform p S F i) x).re) := by
  have hi (i : I) : (if i ∈ F then (γ / 2) * w i else 0) ≤
      w i * (((S i).card : ℝ)⁻¹ *
        ∑ x ∈ S i, (phaseGiantPhysical (favorablePhaseTransform p S F i) x).re) := by
    by_cases hmem : i ∈ F
    · simp only [ite_eq_left hmem, favorablePhaseTransform]
      have hu := phaseGiantPhysical_uniform_mean_lower (S i) (hS i hmem) (hSp i hmem) (hσ i hmem)
      have hh : γ / 2 ≤ ((S i).card : ℝ)⁻¹ *
          ∑ x ∈ S i, (phaseGiantPhysical (normalizedResidueTransform (S i)) x).re := by
        linarith [hγ i hmem]
      simpa only [mul_comm (γ / 2)] using mul_le_mul_of_nonneg_left hh (hw i)
    · simp [favorablePhaseTransform, hmem]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simpa only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum] using hh


theorem favorablePhase_empirical_mean_lower {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (S : ∀ i, Finset (ZMod (p i)))
    (F : Finset I) (μ : ∀ i, ZMod (p i) → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (γ B : ℝ)
    (hS : ∀ i ∈ F, (S i).Nonempty) (hSp : ∀ i ∈ F, (S i).card < p i)
    (hσ : ∀ i ∈ F, residueDensity (S i) ≤ 2 / 3)
    (hγ : ∀ i ∈ F, γ ≤ (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖)
    (hbudget : (∑ i, w i * ((p i : ℝ) *
      ∑ x ∈ S i, (μ i x - 1 / ((S i).card : ℝ)) ^ 2)) ≤ B) :
    (γ / 2) * (∑ i ∈ F, w i) - Real.sqrt (∑ i, w i) * Real.sqrt B ≤
      ∑ i, w i * ∑ x ∈ S i, μ i x *
        (phaseGiantPhysical (favorablePhaseTransform p S F i) x).re := by
  have hu := favorablePhase_uniform_mean_lower p S F w hw γ hS hSp hσ hγ
  have he := phaseGiant_weighted_empirical_mean_lower p S μ
    (favorablePhaseTransform p S F) w hw B hbudget
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PreorderTransferPaths.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def transferNodeAtPath {State : Type*} (sys : TransferHistorySystem State) :
    (n : ℕ) → State → FrequencyTree ℤ n → List Bool → ReconstructedTransferNode State
  | 0, σ, t, _ => ⟨σ, t, t, t⟩
  | n + 1, σ, t, [] => ⟨σ, t.1, frequencyRoot n t.2.1, frequencyRoot n t.2.2⟩
  | n + 1, σ, t, b :: path =>
      let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      if b then transferNodeAtPath sys n (sys.rightState σ P) t.2.2 path
      else transferNodeAtPath sys n (sys.leftState σ P) t.2.1 path

theorem transferNodeList_get_path {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (path : List Bool)
    (hp : path.length < n) (fallback : ReconstructedTransferNode State) :
    (transferNodeList sys n σ t).getD (nodePathIndex n path) fallback =
      transferNodeAtPath sys n σ t path := by
  induction n generalizing σ path with
  | zero => simp at hp
  | succ n ih =>
    cases path with
    | nil => rfl
    | cons b path =>
      have hp' : path.length < n := by simpa using hp
      have hidx := nodePathIndex_lt n path hp'
      have hpow := Nat.one_le_two_pow (n := n)
      cases b
      · simp only [nodePathIndex, Bool.false_eq_true, ite_false, transferNodeList]
        rw [show 1 + nodePathIndex n path = nodePathIndex n path + 1 by omega,
          List.getD_cons_succ, List.getD_append _ _ _ _ (by
            rw [transferNodeList_length]; exact hidx)]
        exact ih _ _ path hp'
      · simp only [nodePathIndex, ite_true, transferNodeList]
        rw [show 2 ^ n + nodePathIndex n path = (2 ^ n - 1 + nodePathIndex n path) + 1 by omega,
          List.getD_cons_succ, List.getD_append_right _ _ _ _ (by
            rw [transferNodeList_length]; omega), transferNodeList_length]
        rw [show 2 ^ n - 1 + nodePathIndex n path - (2 ^ n - 1) = nodePathIndex n path by omega]
        exact ih _ _ path hp'

theorem transferNodeAtPath_valid {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n)
    (hv : ValidTransferHistory sys n σ t) (path : List Bool) (hp : path.length < n) :
    (transferNodeAtPath sys n σ t path).Valid sys := by
  apply (validTransferHistory_nodeList_iff sys n σ t).mp hv
  rw [← transferNodeList_get_path sys n σ t path hp (transferNodeAtPath sys n σ t path)]
  rw [List.getD_eq_getElem _ _ (by rw [transferNodeList_length]; exact nodePathIndex_lt n path hp)]
  exact List.getElem_mem _

noncomputable def replayNodeIndices {State : Type*} (sys : TransferHistorySystem State) :
    List Bool → ℕ → (ℕ → ℕ) → State → State
  | [], _, _, σ => σ
  | b :: path, d, p, σ => replayNodeIndices sys path (d + 1) p
      (if b then sys.rightState σ (p d) else sys.leftState σ (p d))


theorem replayNodeIndices_actual {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (path : List Bool)
    (hp : path.length < n) (d : ℕ) (p : ℕ → ℕ)
    (hanc : ∀ k < path.length, p (d + k) =
      (transferNodeAtPath sys n σ t (path.take k)).pivot sys) :
    replayNodeIndices sys path d p σ = (transferNodeAtPath sys n σ t path).state := by
  induction n generalizing σ path d with
  | zero => simp at hp
  | succ n ih =>
    cases path with
    | nil => rfl
    | cons b path =>
      have hp' : path.length < n := by simpa using hp
      have hroot : p d = historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) := by
        simpa only [Nat.add_zero, List.take_zero, transferNodeAtPath,
          ReconstructedTransferNode.pivot] using hanc 0 (by simp)
      cases b
      · simp only [replayNodeIndices, Bool.false_eq_true, ite_false, transferNodeAtPath]
        rw [hroot]
        apply ih _ _ path hp' (d + 1)
        intro k hk
        have hh := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
        simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
          transferNodeAtPath, Bool.false_eq_true, ite_false] using hh
      · simp only [replayNodeIndices, ite_true, transferNodeAtPath]
        rw [hroot]
        apply ih _ _ path hp' (d + 1)
        intro k hk
        have hh := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
        simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
          transferNodeAtPath, ite_true] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryGiantSources.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

inductive HistoryGiantSource where
  | fixed : ℤ → HistoryGiantSource
  | ancestor : ℕ → HistoryGiantSource

def HistoryGiantSource.knownBefore : HistoryGiantSource → ℕ → Prop
  | .fixed _, _ => True
  | .ancestor i, d => i < d

def HistoryGiantSource.eval (p : ℕ → ℤ) : HistoryGiantSource → ℤ
  | .fixed c => c
  | .ancestor i => p i

def evolveGiantSources : ℕ → HistoryGiantSource × HistoryGiantSource → List Bool →
    HistoryGiantSource × HistoryGiantSource
  | _, g, [] => g
  | d, g, b :: path => evolveGiantSources (d + 1) (.ancestor d, if b then g.2 else g.1) path

theorem evolveGiantSources_known (d : ℕ) (g : HistoryGiantSource × HistoryGiantSource)
    (hg : g.1.knownBefore d ∧ g.2.knownBefore d) (path : List Bool) :
    (evolveGiantSources d g path).1.knownBefore (d + path.length) ∧
      (evolveGiantSources d g path).2.knownBefore (d + path.length) := by
  induction path generalizing d g with
  | nil => exact hg
  | cons b path ih =>
    have hs : (.ancestor d : HistoryGiantSource).knownBefore (d + 1) ∧
        (if b then g.2 else g.1).knownBefore (d + 1) := by
      constructor
      · exact Nat.lt_succ_self d
      · cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · cases h : g.1 with
          | fixed c => trivial
          | ancestor i =>
            have hi : i < d := by simpa only [h, HistoryGiantSource.knownBefore] using hg.1
            exact hi.trans (Nat.lt_succ_self d)
        · cases h : g.2 with
          | fixed c => trivial
          | ancestor i =>
            have hi : i < d := by simpa only [h, HistoryGiantSource.knownBefore] using hg.2
            exact hi.trans (Nat.lt_succ_self d)
    simpa only [evolveGiantSources, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
      ih (d + 1) (.ancestor d, if b then g.2 else g.1) hs


def evolveGiantValues (p : ℕ → ℤ) : ℕ → ℤ × ℤ → List Bool → ℤ × ℤ
  | _, g, [] => g
  | d, g, b :: path => evolveGiantValues p (d + 1) (p d, if b then g.2 else g.1) path

theorem evolveGiantSources_eval (p : ℕ → ℤ) (d : ℕ)
    (g : HistoryGiantSource × HistoryGiantSource) (path : List Bool) :
    ((evolveGiantSources d g path).1.eval p, (evolveGiantSources d g path).2.eval p) =
      evolveGiantValues p d (g.1.eval p, g.2.eval p) path := by
  induction path generalizing d g with
  | nil => rfl
  | cons b path ih =>
    rw [evolveGiantSources, ih, evolveGiantValues]
    cases b <;> rfl

def historyGiantSources (XL XR : ℤ) (path : List Bool) : HistoryGiantSource × HistoryGiantSource :=
  evolveGiantSources 0 (.fixed XL, .fixed XR) path

theorem historyGiantSources_known (XL XR : ℤ) (path : List Bool) :
    (historyGiantSources XL XR path).1.knownBefore path.length ∧
      (historyGiantSources XL XR path).2.knownBefore path.length := by
  simpa only [historyGiantSources, Nat.zero_add] using
    evolveGiantSources_known 0 (.fixed XL, .fixed XR) ⟨trivial, trivial⟩ path

def HistoryGiantSource.fixedFactor : HistoryGiantSource → ℤ
  | .fixed c => c
  | .ancestor _ => 1

def HistoryGiantSource.ancestorLevels (path : List Bool) (s : HistoryGiantSource)
    (hs : s.knownBefore path.length) : Finset (Fin path.length) :=
  match s with
  | .fixed _ => ∅
  | .ancestor i => {⟨i, hs⟩}

def HistoryGiantSource.nodeValue (n : ℕ) (j : Fin (2 ^ n - 1))
    (p : Fin (2 ^ n - 1) → ℤ) (s : HistoryGiantSource)
    (hs : s.knownBefore (preorderNodePath n j).length) : ℤ :=
  match s with
  | .fixed c => c
  | .ancestor i => p (ancestorNodeIndex n j ⟨i, hs⟩)

theorem HistoryGiantSource.coefficient (n : ℕ) (j : Fin (2 ^ n - 1))
    (p : Fin (2 ^ n - 1) → ℤ) (C : ℤ) (s : HistoryGiantSource)
    (hs : s.knownBefore (preorderNodePath n j).length) :
    ancestorCoefficient (C * s.fixedFactor)
      ((s.ancestorLevels (preorderNodePath n j) hs).image (ancestorNodeIndex n j)) p =
      C * s.nodeValue n j p hs := by
  cases s with
  | fixed c => simp [ancestorCoefficient, fixedFactor, ancestorLevels, nodeValue]
  | ancestor i => simp [ancestorCoefficient, fixedFactor, ancestorLevels, nodeValue]

noncomputable def forwardTreeAncestorScheme (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) : PivotDependencyScheme (2 ^ n - 1) :=
  treeAncestorScheme S n t
    (fun path => CR path * (historyGiantSources XL XR path).2.fixedFactor)
    (fun path => CL path * (historyGiantSources XL XR path).1.fixedFactor)
    (fun path => (historyGiantSources XL XR path).2.ancestorLevels path
      (historyGiantSources_known XL XR path).2)
    (fun path => (historyGiantSources XL XR path).1.ancestorLevels path
      (historyGiantSources_known XL XR path).1)

theorem forwardTreeAncestorScheme_left (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (p : Fin (2 ^ n - 1) → ℤ)
    (j : Fin (2 ^ n - 1)) :
    (forwardTreeAncestorScheme S n t XL XR CL CR).leftCoefficient p j =
      CR (preorderNodePath n j) *
        (historyGiantSources XL XR (preorderNodePath n j)).2.nodeValue n j p
          (historyGiantSources_known XL XR _).2 :=
  HistoryGiantSource.coefficient n j p _ _ _

theorem forwardTreeAncestorScheme_right (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (p : Fin (2 ^ n - 1) → ℤ)
    (j : Fin (2 ^ n - 1)) :
    (forwardTreeAncestorScheme S n t XL XR CL CR).rightCoefficient p j =
      CL (preorderNodePath n j) *
        (historyGiantSources XL XR (preorderNodePath n j)).1.nodeValue n j p
          (historyGiantSources_known XL XR _).1 :=
  HistoryGiantSource.coefficient n j p _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SpectatorNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem uniform_absolute_pair_le {A : Type*} [Fintype A] [Nonempty A]
    (F G : A → ℂ) (B : ℝ)
    (hF : (∑ x, ‖F x‖ ^ 2) / (Fintype.card A : ℝ) ≤ B)
    (hG : (∑ x, ‖G x‖ ^ 2) / (Fintype.card A : ℝ) ≤ B) :
    (∑ x, ‖F x * star (G x)‖) / (Fintype.card A : ℝ) ≤ B := by
  have hpoint (x : A) : 2 * ‖F x * star (G x)‖ ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖F x‖ - ‖G x‖)]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset A)) => hpoint x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  have hF' := (div_le_iff₀ hc).mp hF
  have hG' := (div_le_iff₀ hc).mp hG
  linarith

theorem rationalTree_absolute_pair_le {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (D₁ D₂ : (ZMod p)ˣ) {n : ℕ} {C₁ C₂ : (ZMod p)ˣ}
    (T₁ : RationalTreeData (ZMod p)ˣ n C₁)
    (T₂ : RationalTreeData (ZMod p)ˣ n C₂)
    (XL₁ XR₁ XL₂ XR₂ : (ZMod p)ˣ) (c₁ c₂ : TreeLeafTuple Bool n) :
    (∑ x : TreeLeafTuple (ZMod p)ˣ n,
      ‖rationalTreeAmplitude g D₁ T₁ XL₁ XR₁ c₁ x *
        star (rationalTreeAmplitude g D₂ T₂ XL₂ XR₂ c₂ x)‖) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have : Nonempty (TreeLeafTuple (ZMod p)ˣ n) := Fintype.card_pos_iff.mp (by
    rw [card_treeLeafTuple]
    exact pow_pos Fintype.card_pos _)
  exact uniform_absolute_pair_le _ _ _
    (rationalTreeAmplitude_l2_bound hp g hg henergy D₁ T₁ XL₁ XR₁ c₁)
    (rationalTreeAmplitude_l2_bound hp g hg henergy D₂ T₂ XL₂ XR₂ c₂)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SpectatorProductNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem product_uniform_mean {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] (F : ∀ i, A i → ℝ) :
    (Fintype.card (∀ i, A i) : ℝ)⁻¹ * (∑ x : ∀ i, A i, ∏ i, F i (x i)) =
      ∏ i, (Fintype.card (A i) : ℝ)⁻¹ * ∑ a, F i a := by
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

theorem product_uniform_mean_le {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] (F : ∀ i, A i → ℝ) (hF : ∀ i a, 0 ≤ F i a)
    (B : I → ℝ) (hB : ∀ i, (Fintype.card (A i) : ℝ)⁻¹ * ∑ a, F i a ≤ B i) :
    (Fintype.card (∀ i, A i) : ℝ)⁻¹ * (∑ x : ∀ i, A i, ∏ i, F i (x i)) ≤ ∏ i, B i := by
  rw [product_uniform_mean]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun a _ => hF i a)) (fun i _ => hB i)

structure SpectatorDiagram (p n : ℕ) [Fact p.Prime] where
  D : (ZMod p)ˣ
  C : (ZMod p)ˣ
  tree : RationalTreeData (ZMod p)ˣ n C
  XL : (ZMod p)ˣ
  XR : (ZMod p)ˣ
  conjugations : TreeLeafTuple Bool n

noncomputable def SpectatorDiagram.value {p n : ℕ} [Fact p.Prime]
    (d : SpectatorDiagram p n) (g : ZMod p → ℂ) (x : TreeLeafTuple (ZMod p)ˣ n) : ℂ :=
  rationalTreeAmplitude g d.D d.tree d.XL d.XR d.conjugations x

theorem spectator_product_absolute_le {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (n : ℕ)
    (hp : ∀ i, 3 ≤ p i) (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) ≤ (p i : ℝ))
    (d e : ∀ i, SpectatorDiagram (p i) n) :
    (Fintype.card (∀ i, TreeLeafTuple (ZMod (p i))ˣ n) : ℝ)⁻¹ *
      (∑ x : ∀ i, TreeLeafTuple (ZMod (p i))ˣ n,
        ∏ i, ‖(d i).value (g i) (x i) * star ((e i).value (g i) (x i))‖) ≤
      (3 : ℝ) ^ (2 ^ n * Fintype.card I) := by
  have h := product_uniform_mean_le
    (fun i x => ‖(d i).value (g i) x * star ((e i).value (g i) x)‖)
    (fun _ _ => norm_nonneg _) (fun _ => (3 : ℝ) ^ (2 ^ n)) (fun i => by
      simpa only [SpectatorDiagram.value, div_eq_mul_inv, mul_comm] using
        rationalTree_absolute_pair_le (hp i) (g i) (hg i) (henergy i)
          (d i).D (e i).D (d i).tree (e i).tree (d i).XL (d i).XR (e i).XL (e i).XR
          (d i).conjugations (e i).conjugations)
  simpa only [Finset.prod_const, Finset.card_univ, ← pow_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullAtomWeightSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem fullAtomTransferWeight_support {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (h : fullAtomTransferWeight role childBound pivotBound ranges leaf n x t ≠ 0) :
    fullAtomWeightGuard role childBound pivotBound ranges n x t ∧
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n ⟨n, x⟩ t := by
  unfold fullAtomTransferWeight at h
  split_ifs at h with hg
  · exact ⟨hg, recursiveTransferWeight_nonzero_valid _ _ _ _ _ _ h⟩
  · exact False.elim (h rfl)

theorem fullAtomTransferWeight_top_support {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (h : fullAtomTransferWeight role childBound pivotBound ranges leaf n x t ≠ 0) :
    Pairwise (fun i j => (x i).Coprime (x j)) ∧
      (∀ i, (x i).Coprime (frequencyRoot n t).natAbs) := by
  have hg := (fullAtomTransferWeight_support role childBound pivotBound ranges leaf n x t h).1
  exact ⟨(schedule_full_coprime_reduced role childBound pivotBound n x t hg.1).1,
    scheduleAtomUnitsValid_root role childBound pivotBound n x t hg.2.1⟩

theorem fullAtomTransferWeight_square_exp_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (Δ K : ℝ)
    (hleaf : ∀ σ v, ‖leaf σ v‖ ^ 2 ≤ Real.exp (-Δ + K))
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n) :
    ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n x t‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * K) := by
  unfold fullAtomTransferWeight
  split_ifs
  · exact recursiveTransferWeight_square_exp_le _ leaf (fun _ _ _ _ => 1) Δ K hleaf
      (by intros; norm_num) n ⟨n, x⟩ t
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (Real.exp_pos _).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullWeightForcedNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem fullAtomTransferWeight_forced_node {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (x : CopyScheduleAtoms role (n + 1) → ℕ) (s : ℤ) (t t' : FrequencyTree ℤ n) (M : ℕ)
    (hs : s ≠ 0)
    (hrel : frequencyRoot n t * (scheduleAtomRight role ⟨n + 1, x⟩ : ℤ) -
      frequencyRoot n t' * (scheduleAtomLeft role ⟨n + 1, x⟩ : ℤ) = s * M)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1) x (s, t, t') ≠ 0) :
    ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, x⟩ s (frequencyRoot n t) (frequencyRoot n t') M ∧
      fullAtomRootGuard role ranges n x M s := by
  obtain ⟨hg, Q, hQ, _, _⟩ := fullAtomTransferWeight_support role childBound pivotBound ranges leaf
    (n + 1) x (s, t, t') hw
  have hMQ : (M : ℤ) = Q := mul_left_cancel₀ hs (hrel.symm.trans hQ.relation)
  have he : M = Q := Int.ofNat_inj.mp hMQ
  subst Q
  exact ⟨hQ, ((fullAtomWeightGuard_node role childBound pivotBound ranges n x (s, t, t') M hQ).mp hg).1⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalHistoryCorrelations.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def finalHistorySum {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (s : ℤ)
    (W Θ : FrequencyTree ℤ n → ℂ) : ℂ :=
  ∑ h ∈ historiesAtRoot sys n σ T s, W h * Θ h


theorem final_history_energy {X State : Type*} [Fintype X]
    (sys : TransferHistorySystem State) (n : ℕ) (state : X → State)
    (T : Finset (FrequencyTree ℤ n)) (S : Finset ℤ) (μ : X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (W Θ : X → FrequencyTree ℤ n → ℂ)
    (hS : ∀ x h, h ∈ T → ValidTransferHistory sys n (state x) h → frequencyRoot n h ∈ S)
    (hΘ : ∀ x h, h ∈ T → ValidTransferHistory sys n (state x) h → ‖Θ x h‖ ≤ 1) :
    (∑ s ∈ S, ∑ x, μ x * ‖finalHistorySum sys n (state x) T s (W x) (Θ x)‖ ^ 2) ≤
      ∑ x, μ x * ∑ h ∈ T, if ValidTransferHistory sys n (state x) h then ‖W x h‖ ^ 2 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (transfer_history_phase_energy_le sys n (state x) T S (hS x) (W x) (Θ x) (hΘ x)) (hμ x)


theorem finite_history_pair_expansion {X H K : Type*} [Fintype X]
    (μ : X → ℝ) (T : Finset H) (U : Finset K) (a : H → X → ℂ) (b : K → X → ℂ) :
    (∑ x, (μ x : ℂ) * ((∑ h ∈ T, a h x) * conj (∑ k ∈ U, b k x))) =
      ∑ h ∈ T, ∑ k ∈ U, ∑ x, (μ x : ℂ) * (a h x * conj (b k x)) := by
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ U, ∑ h ∈ T, ∑ x, (μ x : ℂ) * (a h x * conj (b k x)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm


theorem finite_history_pair_bound {X H K : Type*} [Fintype X]
    (μ : X → ℝ) (T : Finset H) (U : Finset K) (a : H → X → ℂ) (b : K → X → ℂ)
    (E : ℝ) (hpair : ∀ h ∈ T, ∀ k ∈ U,
      ‖∑ x, (μ x : ℂ) * (a h x * conj (b k x))‖ ≤ E) :
    ‖∑ x, (μ x : ℂ) * ((∑ h ∈ T, a h x) * conj (∑ k ∈ U, b k x))‖ ≤
      (T.card : ℝ) * U.card * E := by
  rw [finite_history_pair_expansion]
  calc
    _ ≤ ∑ h ∈ T, ‖∑ k ∈ U, ∑ x, (μ x : ℂ) * (a h x * conj (b k x))‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ T, ∑ _k ∈ U, E := by
      apply Finset.sum_le_sum
      intro h hh
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hpair h hh k hk)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem diagonal_pair_eq_energy {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (A : X → ℂ) :
    ‖∑ x, (μ x : ℂ) * (A x * conj (A x))‖ = ∑ x, μ x * ‖A x‖ ^ 2 := by
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _))]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalHistoryCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Filter

theorem card_frequencyTree (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (FrequencyTree A n) = (Fintype.card A) ^ (2 ^ (n + 1) - 1) := by
  induction n with
  | zero => simp [FrequencyTree]
  | succ n ih =>
    simp only [FrequencyTree, Fintype.card_prod] at *
    rw [ih, ← pow_add, ← pow_succ']
    congr 1
    have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

theorem frequency_history_pair_card_bound (S : Finset ℤ) (n : ℕ) (C m : ℝ)
    (hS : (S.card : ℝ) ≤ Real.exp (C * m)) :
    ((Fintype.card (FrequencyTree S n) : ℝ) ^ 2) ≤
      Real.exp ((2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * C * m) := by
  rw [card_frequencyTree]
  simp only [Fintype.card_coe]
  push_cast
  rw [← pow_mul]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hS ((2 ^ (n + 1) - 1) * 2)
  rw [← Real.exp_nat_mul] at h
  convert h using 1
  congr 1
  push_cast
  ring


theorem eventual_history_pair_decay (n : ℕ) (C z α c : ℝ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (S : Finset ℤ), 0 ≤ m → m ≤ z * L →
      (S.card : ℝ) ≤ Real.exp (C * m) →
      (Fintype.card (FrequencyTree S n) : ℝ) ^ 2 * Real.exp (-c * Real.exp (α * L)) ≤
        Real.exp (-(c / 2) * Real.exp (α * L)) := by
  let A : ℝ := (2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * C
  have hA : 0 ≤ A := mul_nonneg (by positivity) hC
  filter_upwards [eventual_polynomial_log_budget A z α (c / 2) 1 hA hz hα (by positivity)]
    with L hL m S hm hmL hS
  have hb := hL m hm hmL
  simp only [pow_one] at hb
  have hcard := frequency_history_pair_card_bound S n C m hS
  calc
    _ ≤ Real.exp (A * m) * Real.exp (-c * Real.exp (α * L)) := by
      exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteFormulaRenaming.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def finiteProductPrior {K A : Type*} [Fintype K]
    (μ : K → A → ℝ) (x : K → A) : ℝ := ∏ i, μ i (x i)

namespace HistoryFormula

def rename {V W : Type*} (f : V → W) (F : HistoryFormula V) : HistoryFormula W :=
  F.bind (fun i => .prime (f i))

theorem rename_value {V W : Type*} (f : V → W) (F : HistoryFormula V) (x : W → ℚ) :
    (F.rename f).value x = F.value (x ∘ f) := by
  rw [rename, value_bind]
  simp only [value_prime, Function.comp_def]

theorem rename_cost {V W : Type*} (f : V → W) (F : HistoryFormula V) :
    (F.rename f).cost = F.cost := by
  induction F with
  | prime i => rfl
  | external z => rfl
  | product l r hl hr => exact congrArg₂ (· + ·) hl hr
  | solve l r v w s hs hl hr =>
    change (l.rename f).cost + (r.rename f).cost + 2 = l.cost + r.cost + 2
    rw [hl, hr]

theorem rename_frequencies {V W : Type*} (f : V → W) (F : HistoryFormula V) :
    (F.rename f).frequencies = F.frequencies := by
  induction F with
  | prime i => rfl
  | external z => rfl
  | product l r hl hr => exact congrArg₂ List.append hl hr
  | solve l r v w s hs hl hr => exact congrArg (s :: ·) (congrArg₂ List.append hl hr)

theorem rename_denominator {V W : Type*} (f : V → W) (F : HistoryFormula V) :
    (F.rename f).cleared.denominator = F.cleared.denominator := by
  rw [denominator_eq_frequency_product, rename_frequencies, denominator_eq_frequency_product]

theorem rename_inputs {V W : Type*} (f : V → W) (F : HistoryFormula V)
    (R : ℝ) (hF : F.InputsBounded R) : (F.rename f).InputsBounded R :=
  inputsBounded_bind F _ R hF (fun _ => trivial)

end HistoryFormula

theorem finite_prior_reindex {V W A : Type*} [Fintype V] [Fintype W] [Fintype A]
    (e : V ≃ W) (μ : W → A → ℝ) (F : (W → A) → ℂ) :
    (∑ x : V → A, ((∏ i, μ (e i) (x i) : ℝ) : ℂ) * F (x ∘ e.symm)) =
      ∑ x : W → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x := by
  have he := (Equiv.arrowCongr e (Equiv.refl A)).sum_comp
    (fun x : W → A => ((∏ i, μ i (x i) : ℝ) : ℂ) * F x)
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  change ((∏ i, μ (e i) (x i) : ℝ) : ℂ) * F (x ∘ e.symm) =
    ((∏ i, μ i (x (e.symm i)) : ℝ) : ℂ) * F (x ∘ e.symm)
  congr 2
  simpa only [Equiv.symm_apply_apply] using
    e.prod_comp (fun i => μ i (x (e.symm i)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteCoordinatePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def finiteCoordinatePrior {σ A : Type*} [Fintype A]
    (μ : σ → A → ℝ) (i : σ) (F : (σ → A) → ℂ) (x : σ → A) : ℂ :=
  ∑ a, (μ i a : ℂ) * F (Function.update x i a)

noncomputable def finiteCoordinatePriors {σ A : Type*} [Fintype A]
    (μ : σ → A → ℝ) : List σ → ((σ → A) → ℂ) → (σ → A) → ℂ
  | [], F => F
  | i :: l, F => finiteCoordinatePrior μ i (finiteCoordinatePriors μ l F)

theorem finite_prior_splitAt {σ A : Type*} [Fintype σ] [Fintype A]
    (μ : σ → A → ℝ) (F : (σ → A) → ℂ) (i : σ) :
    (∑ x, ((∏ j, μ j (x j) : ℝ) : ℂ) * F x) =
      ∑ o : {j : σ // j ≠ i} → A, ((∏ j : {j : σ // j ≠ i}, μ j (o j) : ℝ) : ℂ) *
        ∑ a, (μ i a : ℂ) * F ((Equiv.piSplitAt i (fun _ : σ => A)).symm (a, o)) := by
  let e := Equiv.piSplitAt i (fun _ : σ => A)
  rw [← e.symm.sum_comp (fun x => ((∏ j, μ j (x j) : ℝ) : ℂ) * F x),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hp : (∏ j, μ j (e.symm (a, o) j)) = μ i a * ∏ j : {j : σ // j ≠ i}, μ j (o j) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [e, Equiv.piSplitAt, Equiv.coe_fn_mk, Equiv.symm_mk]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [dite_eq_right j.property]
  change ((∏ j, μ j (e.symm (a, o) j) : ℝ) : ℂ) * F (e.symm (a, o)) = _
  rw [hp, Complex.ofReal_mul]
  ring

theorem piSplitAt_update {σ A : Type*} (i : σ)
    (o : {j : σ // j ≠ i} → A) (a b : A) :
    Function.update ((Equiv.piSplitAt i (fun _ : σ => A)).symm (a, o)) i b =
      (Equiv.piSplitAt i (fun _ : σ => A)).symm (b, o) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hj]

theorem finite_prior_coordinate_preserves {σ A : Type*} [Fintype σ] [Fintype A]
    (μ : σ → A → ℝ) (i : σ) (hmass : ∑ a, μ i a = 1) (F : (σ → A) → ℂ) :
    (∑ x, ((∏ j, μ j (x j) : ℝ) : ℂ) * finiteCoordinatePrior μ i F x) =
      ∑ x, ((∏ j, μ j (x j) : ℝ) : ℂ) * F x := by
  rw [finite_prior_splitAt μ _ i, finite_prior_splitAt μ F i]
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  simp only [finiteCoordinatePrior, piSplitAt_update]
  have hm : (∑ a, (μ i a : ℂ)) = 1 := by exact_mod_cast hmass
  rw [← Finset.sum_mul, hm, one_mul]

theorem finiteCoordinatePriors_preserves {σ A : Type*} [Fintype σ] [Fintype A]
    (μ : σ → A → ℝ) (hmass : ∀ i, ∑ a, μ i a = 1)
    (l : List σ) (F : (σ → A) → ℂ) :
    (∑ x, ((∏ j, μ j (x j) : ℝ) : ℂ) * finiteCoordinatePriors μ l F x) =
      ∑ x, ((∏ j, μ j (x j) : ℝ) : ℂ) * F x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (finite_prior_coordinate_preserves μ i (hmass i) _).trans ih

theorem finiteCoordinatePriors_update {σ A : Type*} [Fintype A]
    (μ : σ → A → ℝ) (l : List σ) (F : (σ → A) → ℂ)
    (i : σ) (hi : i ∈ l) (x : σ → A) (a : A) :
    finiteCoordinatePriors μ l F (Function.update x i a) = finiteCoordinatePriors μ l F x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    change (∑ b, (μ j b : ℂ) * finiteCoordinatePriors μ l F (Function.update (Function.update x i a) j b)) = _
    by_cases hij : i = j
    · subst j
      simp only [Function.update_idem]
      rfl
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left hij
      apply Finset.sum_congr rfl
      intro b _
      rw [Function.update_comm hij]
      exact congrArg ((μ j b : ℂ) * ·) (ih hil (Function.update x j b))


theorem finiteCoordinatePriors_all {σ A : Type*} [Fintype σ] [Fintype A]
    (μ : σ → A → ℝ) (hmass : ∀ i, ∑ a, μ i a = 1)
    (l : List σ) (hl : ∀ i, i ∈ l) (F : (σ → A) → ℂ) (x : σ → A) :
    finiteCoordinatePriors μ l F x = ∑ y, ((∏ j, μ j (y j) : ℝ) : ℂ) * F y := by
  let H := finiteCoordinatePriors μ l F
  have hc (s : Finset σ) : ∀ x y : σ → A, (∀ i ∉ s, x i = y i) → H x = H y := by
    induction s using Finset.induction_on with
    | empty =>
      intro x y h
      exact congrArg H (funext fun i => h i (by simp))
    | @insert i s hi ih =>
      intro x y h
      have hu := finiteCoordinatePriors_update μ l F i (hl i) x (y i)
      apply hu.symm.trans
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · rw [Function.update_of_ne hji]
        exact h j (by simp [hj, hji])
  have hconst (y : σ → A) : H y = H x := hc Finset.univ y x (by simp)
  have hpres := finiteCoordinatePriors_preserves μ hmass l F
  change (∑ y, ((∏ j, μ j (y j) : ℝ) : ℂ) * H y) = _ at hpres
  simp_rw [hconst, ← Finset.sum_mul] at hpres
  have hp : (∑ y : σ → A, (∏ j, μ j (y j) : ℝ)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass, Finset.prod_const_one]
  rw [← Complex.ofReal_sum, hp, Complex.ofReal_one, one_mul] at hpres
  exact hpres

end Ostmann

end OAI

end
