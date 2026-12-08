import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem weight_rho_independent (rho theta: ℝ) (hρ: rho ≠ 0) (hH: H.Valid) :
    H.Weight rho theta = H.Weight 1 theta := by
  let u (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.before i) : ℝ)
  let v (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.after i) : ℝ)
  let g (i : Fin (n + 1)) : ℂ := (ghostChoiceWeight F n rho i (H.ghost i) : ℝ)
  let e (i : Fin n) : ℂ := (edgeSymmetryFactor P (J + F.ell) : ℂ) *
    edgeChoiceCoefficient A n 1 theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)
  have hU : u 0 = 1 := by
    simp [u, pendingZeroCount, zeroMemoryIndices_card, hH.1]
  have hV : v (Fin.last n) = 1 := by
    simp [v, pendingZeroCount, zeroMemoryIndices_card, hH.2.1]
  have hG (i : Fin (n + 1)) : u i * g i * v i = (ghostChoiceWeight F n 1 i (H.ghost i) : ℝ) := by
    have he := ghostChoiceWeight_rho_cancel F n rho hρ i (H.ghost i) (hH.2.2.1 i).2.2
    dsimp only [u, v, g, pendingZeroCount]
    exact_mod_cast he
  have hE (i : Fin n) :
      (edgeSymmetryFactor P (J + F.ell) : ℂ) *
        edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i) =
      v i.castSucc * e i * u i.succ := by
    rw [edgeChoiceCoefficient_rho_factor]
    dsimp only [u, v, e]
    simp only [pow_add, Complex.ofReal_mul]
    ring
  unfold Weight
  simp_rw [hE]
  rw [mul_assoc, interleaved_product n u v g e hU hV]
  simp_rw [hG]
  dsimp only [e]
  rw [mul_assoc]
end MemoryHistory

end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
theorem ghostFactorial_cast (S: LifespanAssignment P n) :
    (Q.ghostFactorial S : ℂ) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) := by
  simp [ghostFactorial]
theorem reconstructed_weight_factorial (hGhost: SpanGhostWeightTask)
    (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (Q.reconstructedHistory S hS y).Weight rho theta * (Q.ghostFactorial S : ℂ) =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
          (∏ i : Fin n, Q.smallEdgeDamping y i) *
          (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) : ℝ) *
        ∏ i : Fin n, Q.edgeCoefficient theta i := by
  have hv := Q.reconstructedHistory_valid_of_lifespans S hQ hS hk y hy
  rw [(Q.reconstructedHistory S hS y).weight_rho_independent rho theta hrho hv,
    Q.reconstructed_weight_split S hS y 1 theta]
  have he : (Q.reconstructedScalarWeight S hS y 1 : ℂ) *
      (∏ i : Fin n, Q.edgeOscillation theta i) * (Q.ghostFactorial S : ℂ) =
      (Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S : ℝ) *
        ∏ i : Fin n, Q.edgeOscillation theta i := by
    simp only [Complex.ofReal_mul]
    ac_rfl
  rw [he, Q.reconstructedScalarWeight_factorial hGhost hMark S hQ hS hk hV y hy]
  simp_rw [Q.edgeCoefficient_split theta]
  simp only [scalarPathPrefactor, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.prod_mul_distrib]
  ac_rfl
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2
lemma prefix_ghost_ordered {ι R: Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 - f i)) =
      1 - ∑ j ∈ s, f j * ∏ i ∈ s.filter (fun i => j < i), (1 - f i) := by
  classical
  exact Finset.prod_one_sub_ordered (ι := OrderDual ι) s f


theorem orphan_polynomial_ordered {ι R: Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 - f i)) =
      1 - (∑ i ∈ s, f i) +
        ∑ j ∈ s, ∑ i ∈ s.filter (fun i => j < i),
          f j * f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t) := by
  classical
  have hs (j : ι) :
      (∏ i ∈ s.filter (fun i => j < i), (1 - f i)) =
        1 - ∑ i ∈ s.filter (fun i => j < i),
          f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t) := by
    simpa only [Finset.filter_filter] using
      Finset.prod_one_sub_ordered (s.filter (fun i => j < i)) f
  calc
    _ = 1 - ∑ j ∈ s, f j *
        (1 - ∑ i ∈ s.filter (fun i => j < i),
          f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t)) := by
      rw [prefix_ghost_ordered]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hs]
    _ = _ := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring

end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
def onePrimeExpectation (p n: ℕ) [NeZero p] (eta: Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) : ℝ :=
  (p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i : Fin n,
    if i ∈ active then (if r + h i = 0 then 1 else 0)
    else 1 - eta i * if r + h i = 0 then 1 else 0
theorem onePrimeExpectation_active (p n: ℕ) [NeZero p] (eta: Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) (a : Fin n) (ha : a ∈ active) :
    onePrimeExpectation p n eta h active = (p : ℝ)⁻¹ *
      (if ∀ i ∈ active, h i = h a then
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ active),
          (1 - eta i * if h i = h a then 1 else 0)
      else 0) := by
  have hh (i : Fin n) : -h a + h i = 0 ↔ h i = h a := by
    constructor
    · intro he
      have he' := congrArg (fun z => h a + z) he
      simpa only [add_assoc, add_neg_cancel_left, add_zero] using he'
    · rintro he
      simp [he]
  unfold onePrimeExpectation
  congr 1
  rw [Finset.sum_eq_single (-h a)]
  · simp only [hh]
    by_cases hc : ∀ i ∈ active, h i = h a
    · rw [ite_eq_left hc]
      calc
        _ = ∏ i : Fin n, if i ∉ active then (1 - eta i * if h i = h a then 1 else 0) else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ active
          · simp [hi, hc i hi]
          · simp [hi]
        _ = _ := (Finset.prod_filter _ _).symm
    · rw [ite_eq_right hc]
      obtain ⟨i, hi, he⟩ : ∃ i ∈ active, h i ≠ h a := by
        push Not at hc
        exact hc
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [ite_eq_left hi, ite_eq_right he]
  · intro r _ hr
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    have hn : ¬ r + h a = 0 := by
      intro he
      apply hr
      calc
        r = (r + h a) - h a := by abel
        _ = -h a := by rw [he]; simp
    simp only [ite_eq_left ha, ite_eq_right hn]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))
theorem unmarked_product_split {R: Type*} [CommMonoid R] (n: ℕ)
    (f : Fin n → R) (active : Finset (Fin n)) (a z : Fin n)
    (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (fun i => i ∉ active), f i) =
      (∏ i ∈ Finset.univ.filter (fun i => i < a), f i) *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), f i) *
      (∏ i ∈ Finset.univ.filter (fun i => z < i), f i) := by
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have haz := hfirst z hz
  by_cases hi : i ∈ active
  · have hlo := hfirst i hi
    have hhi := hlast i hi
    have hpre : ¬ i < a := not_lt.mpr hlo
    have hpost : ¬ z < i := not_lt.mpr hhi
    simp [hi, hpre, hpost]
  · have hia : i ≠ a := fun he => hi (he.symm ▸ ha)
    have hiz : i ≠ z := fun he => hi (he.symm ▸ hz)
    by_cases hpre : i < a
    · have hmid : ¬ a < i := not_lt.mpr (le_of_lt hpre)
      have hpost : ¬ z < i := not_lt.mpr (le_trans (le_of_lt hpre) haz)
      simp [hi, hpre, hmid, hpost]
    · by_cases hpost : z < i
      · have hmid : ¬ i < z := not_lt.mpr (le_of_lt hpost)
        simp [hi, hpre, hpost, hmid]
      · have hlo : a < i := lt_of_le_of_ne (le_of_not_gt hpre) (Ne.symm hia)
        have hhi : i < z := lt_of_le_of_ne (le_of_not_gt hpost) hiz
        simp [hi, hpre, hpost, hlo, hhi]
theorem active_lifespan_expansion (n: ℕ) (f: Fin n → ℝ)
    (active : Finset (Fin n)) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - f i)) =
      (1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i)) *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
      (1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i)) := by
  rw [unmarked_product_split n (fun i => 1 - f i) active a z ha hz hfirst hlast]
  have hp : (∏ i ∈ Finset.univ.filter (fun i => i < a), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
    simpa only [Finset.filter_filter, and_comm] using
      Erdos821.S2.prefix_ghost_ordered (Finset.univ.filter (fun i => i < a)) f
  have hs : (∏ i ∈ Finset.univ.filter (fun i => z < i), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
    simpa only [Finset.filter_filter] using
      Finset.prod_one_sub_ordered (Finset.univ.filter (fun i => z < i)) f
  rw [hp, hs]
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
def prefixChoice {n: ℕ} (a: Fin n) (f: Fin n → ℝ): Option (Fin n) → ℝ
  | none => 1
  | some j => if j < a then -f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) else 0
def suffixChoice {n: ℕ} (z: Fin n) (f: Fin n → ℝ): Option (Fin n) → ℝ
  | none => 1
  | some j => if z < j then -f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) else 0
theorem prefixChoice_sum {n: ℕ} (a: Fin n) (f: Fin n → ℝ) :
    (∑ b : Option (Fin n), prefixChoice a f b) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [prefixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring
theorem suffixChoice_sum {n: ℕ} (z: Fin n) (f: Fin n → ℝ) :
    (∑ e : Option (Fin n), suffixChoice z f e) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [suffixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring
def activeSpanTerm (p n: ℕ) [NeZero p] (eta: Fin n → ℝ) (h: Fin n → ZMod p)
    (active : Finset (Fin n)) (a z : Fin n) (birth stop : Option (Fin n)) : ℝ :=
  let f i := eta i * if h i = h a then 1 else 0
  if ∀ i ∈ active, h i = h a then
    (p : ℝ)⁻¹ * prefixChoice a f birth *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
      suffixChoice z f stop
  else 0
theorem active_span_sum (p n: ℕ) [NeZero p] (eta: Fin n → ℝ) (h: Fin n → ZMod p)
    (active : Finset (Fin n)) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∑ birth : Option (Fin n), ∑ stop : Option (Fin n), activeSpanTerm p n eta h active a z birth stop) =
      onePrimeExpectation p n eta h active := by
  let f (i : Fin n) := eta i * if h i = h a then (1 : ℝ) else 0
  let mid : ℝ := ∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)
  have he := active_lifespan_expansion n f active a z ha hz hfirst hlast
  rw [onePrimeExpectation_active p n eta h active a ha]
  by_cases hc : ∀ i ∈ active, h i = h a
  · simp only [activeSpanTerm, ite_eq_left hc]
    have hs :
        (∑ birth : Option (Fin n), ∑ stop : Option (Fin n),
          (p : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
        (p : ℝ)⁻¹ * (∑ birth : Option (Fin n), prefixChoice a f birth) * mid *
          (∑ stop : Option (Fin n), suffixChoice z f stop) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    change (∑ birth : Option (Fin n), ∑ stop : Option (Fin n),
      (p : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
        (p : ℝ)⁻¹ * ∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - f i)
    rw [hs, prefixChoice_sum, suffixChoice_sum]
    simpa only [mid, mul_assoc] using congrArg (fun v => (p : ℝ)⁻¹ * v) he.symm
  · simp only [activeSpanTerm, ite_eq_right hc, Finset.sum_const_zero, mul_zero]
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
lemma uniform_residue_hit_sum (p: ℕ) [NeZero p] (h: ZMod p) :
    (∑ r : ZMod p, if r + h = 0 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (-h)]
  · simp
  · intro r _ hr
    apply ite_eq_right
    intro he
    apply hr
    calc
      r = (r + h) - h := by abel
      _ = -h := by rw [he]; simp
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))
lemma uniform_residue_pair_sum (p: ℕ) [NeZero p] (n: ℕ)
    (η : Fin n → ℝ) (h : Fin n → ZMod p) (j i : Fin n) :
    (∑ r : ZMod p,
      (η j * if r + h j = 0 then 1 else 0) *
      (η i * if r + h i = 0 then 1 else 0) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
        (1 - η t * if r + h t = 0 then 1 else 0)) =
    η j * η i * (if h j = h i then 1 else 0) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
        (1 - η t * if h t = h j then 1 else 0) := by
  have hz (u : ZMod p) : -h j + u = 0 ↔ u = h j := by
    constructor
    · intro he
      have he' := congrArg (fun z => h j + z) he
      simpa only [add_assoc, add_neg_cancel_left, add_zero] using he'
    · intro he
      rw [he]
      simp
  have hi : -h j + h i = 0 ↔ h j = h i := (hz (h i)).trans eq_comm
  rw [Finset.sum_eq_single (-h j)]
  · simp only [hi, hz, neg_add_cancel, ite_true, mul_one]
    ring
  · intro r _ hr
    have hn : ¬ r + h j = 0 := by
      intro he
      apply hr
      calc
        r = (r + h j) - h j := by abel
        _ = -h j := by rw [he]; simp
    simp only [ite_eq_right hn, mul_zero, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))
theorem orphan_expansion (p n: ℕ) [NeZero p] (η: Fin n → ℝ) (h: Fin n → ZMod p) :
    ((p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0)) =
      1 - (p : ℝ)⁻¹ * ∑ i, η i + (p : ℝ)⁻¹ *
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          η j * η i * (if h j = h i then 1 else 0) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
              (1 - η t * if h t = h j then 1 else 0) := by
  let f (r : ZMod p) (i : Fin n) : ℝ := η i * if r + h i = 0 then 1 else 0
  let pair (j i : Fin n) : ℝ := η j * η i * (if h j = h i then 1 else 0) *
    ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
      (1 - η t * if h t = h j then 1 else 0)
  have hsing : (∑ r : ZMod p, ∑ i : Fin n, f r i) = ∑ i, η i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ r : ZMod p, η i * if r + h i = 0 then 1 else 0) = η i
    rw [← Finset.mul_sum, uniform_residue_hit_sum]
    simp
  have hpairs :
      (∑ r : ZMod p, ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
        f r j * f r i * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f r t)) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact uniform_residue_pair_sum p n η h j i
  have hpoly (r : ZMod p) := orphan_polynomial_ordered (Finset.univ : Finset (Fin n)) (f r)
  have hsum : (∑ r : ZMod p, ∏ i : Fin n, (1 - f r i)) =
      (p : ℝ) - (∑ i, η i) +
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i := by
    calc
      _ = ∑ r : ZMod p, (1 - (∑ i : Fin n, f r i) +
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f r j * f r i * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f r t)) :=
        Finset.sum_congr rfl (fun r _ => hpoly r)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsing, hpairs]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, mul_one]
  change (p : ℝ)⁻¹ * (∑ r : ZMod p, ∏ i : Fin n, (1 - f r i)) =
    1 - (p : ℝ)⁻¹ * (∑ i, η i) + (p : ℝ)⁻¹ *
      (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i)
  rw [hsum]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp [hp]
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def SpanSumTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val),
    baselinePrime F n p.val ≠ 0 →
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
def spanProduct (S: LifespanAssignment P n): ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)
def bigResidueExpectation: ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    onePrimeExpectation p.val (n + 1) (eta F n)
      (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)
theorem spanWeight_zero_of_invalid (g: P.BigGroup) (p: P.Prime g.val)
    (span : PrimeSpan n) (hn : ¬ Q.spanValid g p span) : Q.spanWeight g p span = 0 := by
  cases span with
  | none => exact ite_eq_right hn
  | some be =>
    rcases be with ⟨b, e⟩
    exact ite_eq_right hn
theorem spanProduct_zero_of_invalid (S: LifespanAssignment P n)
    (hn : ¬ Q.lifespanValid S) : Q.spanProduct S = 0 := by
  change ¬ ∀ g p, Q.spanValid g p (S g p) at hn
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨p, hp⟩ := not_forall.mp hg
  apply Finset.prod_eq_zero (Finset.mem_univ g)
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  exact Q.spanWeight_zero_of_invalid g p (S g p) hp
theorem spanProduct_sum :
    (∑ S : LifespanAssignment P n, Q.spanProduct S) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  unfold spanProduct
  have hOuter := Fintype.prod_sum (fun (g : P.BigGroup) (s : P.Prime g.val → PrimeSpan n) =>
    ∏ p : P.Prime g.val, Q.spanWeight g p (s p))
  rw [← hOuter]
  apply Finset.prod_congr rfl
  intro g _
  exact (Fintype.prod_sum (fun (p : P.Prime g.val) (span : PrimeSpan n) =>
    Q.spanWeight g p span)).symm
theorem valid_spanProduct_sum :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  have hz : (∑ S : {S : LifespanAssignment P n // ¬ Q.lifespanValid S},
      Q.spanProduct S.val) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    exact Q.spanProduct_zero_of_invalid S.val S.property
  have he := Fintype.sum_subtype_add_sum_subtype (fun S : LifespanAssignment P n => Q.lifespanValid S)
    Q.spanProduct
  rw [hz, add_zero] at he
  exact he.trans Q.spanProduct_sum
theorem valid_spanProduct_sum_normalized (hSpan: SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) *
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum]
  calc
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        (baselinePrime F n p.val)⁻¹ *
          onePrimeExpectation p.val (n + 1) (eta F n)
            (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
      apply Finset.prod_congr rfl
      intro g _
      apply Finset.prod_congr rfl
      intro p _
      exact hSpan F P J m n A Q g p (hbp g p)
    _ = _ := by simp only [bigResidueExpectation, Finset.prod_mul_distrib]
end ResiduePath
theorem bigBaseline_eq_subtypes (F: FixedData) (P: PrimeGroups) (n: ℕ) :
    bigBaseline F P n = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val := by
  unfold bigBaseline
  rw [Finset.prod_subtype (p := fun g : P.Group => P.big g = true)
    P.bigGroups (by simp [PrimeGroups.bigGroups])]
  apply Finset.prod_congr rfl
  intro g _
  exact Finset.prod_subtype (P.primes g.val) (fun _ => Iff.rfl) (baselinePrime F n)
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
theorem baseline_mul_valid_spanProduct_sum (hSpan: SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    bigBaseline F P n *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum_normalized hSpan hbp, bigBaseline_eq_subtypes]
  have hc : (∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val) *
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro g _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p _
    exact mul_inv_cancel₀ (hbp g p)
  rw [← mul_assoc, hc, one_mul]
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
def smallResidueExpression: ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ * ∑ y : P.SmallResidues,
    if Q.SmallCompatible y then
      ∏ i : Fin n, smallDamping (P := P) F J
          (translateSmallResidues (Q.offset i.castSucc) y) *
        smallDamping (P := P) F J (translateSmallResidues (Q.offset i.succ) y)
    else 0
end ResiduePath
def ResidueFactorizationTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n), 0 < n → Q.Valid →
      P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        Q.smallResidueExpression *
          ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
            onePrimeExpectation p.val (n + 1) (eta F n)
              (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem sum_pair_factor {α β: Type*} [Fintype α] [Fintype β]
    (c : ℂ) (f : α → ℂ) (g : β → ℂ) :
    (∑ a : α, ∑ b : β, c * f a * g b) = c * (∑ a : α, f a) * ∑ b : β, g b := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
def coefficientPrefactor (theta: ℝ): ℂ :=
  (P.markMass (J + F.ell) : ℂ) * ∏ i : Fin n, Q.edgeCoefficient theta i
theorem smallResidueExpression_eq_subtype :
    Q.smallResidueExpression = (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      ∑ y : {y : P.SmallResidues // Q.SmallCompatible y}, ∏ i : Fin n, Q.smallEdgeDamping y.val i := by
  change (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∑ y : P.SmallResidues, if Q.SmallCompatible y then ∏ i : Fin n, Q.smallEdgeDamping y i else 0) = _
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter Q.SmallCompatible) (by simp)
    (fun y => ∏ i : Fin n, Q.smallEdgeDamping y i)
theorem factorial_weight_separated (hGhost: SpanGhostWeightTask) (hMark: SpanMarkWeightTask)
    (S : LifespanAssignment P n) (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) *
        (Q.reconstructedHistory S hS y).Weight rho theta =
      Q.coefficientPrefactor theta * (Q.spanProduct S : ℂ) *
        (Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
          (∏ i : Fin n, Q.smallEdgeDamping y i : ℝ)) := by
  rw [← Q.ghostFactorial_cast]
  calc
    _ = (Q.reconstructedHistory S hS y).Weight rho theta * (Q.ghostFactorial S : ℂ) := mul_comm _ _
    _ = _ := by
      rw [Q.reconstructed_weight_factorial hGhost hMark S hQ hS hk hV y hy rho theta hrho]
      simp only [coefficientPrefactor, spanProduct, Complex.ofReal_mul]
      ac_rfl
theorem memory_fiber_sum (hGhost: SpanGhostWeightTask) (hMark: SpanMarkWeightTask)
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (hn : 0 < n) (hQ : Q.Valid)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (bigBaseline F P n : ℂ) *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S},
        ∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
          ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
            (Q.reconstructedHistory S.val S.property y.val).Weight rho theta) = Q.Weight theta := by
  have hY : (∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
      Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
        (∏ i : Fin n, Q.smallEdgeDamping y.val i : ℝ)) = (Q.smallResidueExpression : ℂ) := by
    rw [Q.smallResidueExpression_eq_subtype]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  have hB : (bigBaseline F P n : ℂ) *
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) =
        (Q.bigResidueExpectation : ℂ) := by
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal
      (Q.baseline_mul_valid_spanProduct_sum hSpan hbp)
  have hR := hRes F P J m n A Q hn hQ
  change P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
    Q.smallResidueExpression * Q.bigResidueExpectation at hR
  have hSep (S : {S : LifespanAssignment P n // Q.lifespanValid S})
      (y : {y : P.SmallResidues // Q.SmallCompatible y}) :=
    Q.factorial_weight_separated hGhost hMark S.val hQ S.property hk hV y.val y.property
      rho theta hrho
  simp_rw [hSep]
  rw [sum_pair_factor, hY]
  have hC : (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, (Q.spanProduct S.val : ℂ)) =
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  rw [hC]
  calc
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression : ℂ) *
        ((bigBaseline F P n : ℂ) *
          ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ)) := by
      ac_rfl
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression * Q.bigResidueExpectation : ℝ) := by
      rw [hB, Complex.ofReal_mul, mul_assoc]
    _ = Q.Weight theta := by
      rw [← hR]
      rfl
end ResiduePath
theorem residueExpression_eq_valid_sum {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℕ) (theta : ℝ) :
    residueExpression A n theta = ∑ Q : {Q : ResiduePath A n // Q.Valid}, Q.val.Weight theta := by
  unfold residueExpression
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun Q : ResiduePath A n => Q.Valid)) (by simp)
    (fun Q => Q.Weight theta)
theorem memory_identity_of_tasks {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (hStructure : HistoryStructureProofs) (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (A : Model F P J m)
    (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    residueExpression A n theta = (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta := by
  rw [residueExpression_eq_valid_sum,
    distinctMemoryExpression_eq_lifespans hStructure A n hn hk rho theta, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  exact (Q.val.memory_fiber_sum hGhost hMark hSpan hRes hn Q.property hk hV hbp rho theta hrho).symm
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
def birthPrefixBefore (i: Fin (n + 1)): Multiset ℕ :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0)
def birthPrefixAfter (i: Fin (n + 1)): Multiset ℕ :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0)
theorem liveValues_prefix (hH: H.Valid) (i: Fin (n + 1)) :
    liveValues (H.before i) ≤ H.birthPrefixBefore i ∧
      liveValues (H.after i) ≤ H.birthPrefixAfter i := by
  exact finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le EdgeLiveConservationTask_proof hH) i
private theorem ghostPrefix_le_all (i: Fin (n + 1)) :
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j : Fin (n + 1), H.ghostBirthValues j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp

private theorem freshPrefix_lt_le_all (i: Fin (n + 1)) :
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp
private theorem freshPrefix_le_all (i: Fin n) :
    (∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp
theorem birthPrefixBefore_add_ghost_le (i: Fin (n + 1)) :
    H.birthPrefixBefore i + H.ghostBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
          H.ghostBirthValues i =
        ∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0 :=
    (sum_fin_through (n + 1) H.ghostBirthValues i).symm
  have hg := H.ghostPrefix_le_all i
  have hf := H.freshPrefix_lt_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
        (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) := by
          simp only [birthPrefixBefore]
          rw [← hid]
          ac_rfl
    _ ≤ H.initialBirthValues + (∑ j : Fin (n + 1), H.ghostBirthValues j) +
        (∑ e : Fin n, H.freshBirthValues e) := by
          exact add_le_add (add_le_add (le_refl _) hg) hf
    _ = H.birthValues := rfl
theorem birthPrefixAfter_add_fresh_le (i: Fin n) :
    H.birthPrefixAfter i.castSucc + H.freshBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) +
          H.freshBirthValues i =
        ∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0 :=
    (sum_fin_through n H.freshBirthValues i).symm
  have hg := H.ghostPrefix_le_all i.castSucc
  have hf := H.freshPrefix_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then H.ghostBirthValues j else 0) +
        (∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0) := by
          simp only [birthPrefixAfter]
          rw [← hid]
          ac_rfl
    _ ≤ H.initialBirthValues + (∑ j : Fin (n + 1), H.ghostBirthValues j) +
        (∑ e : Fin n, H.freshBirthValues e) := by
          exact add_le_add (add_le_add (le_refl _) hg) hf
    _ = H.birthValues := rfl
theorem birthPrefixBefore_ghost_disjoint (hd: H.DistinctBirths) (i: Fin (n + 1)) :
    Disjoint (H.birthPrefixBefore i) (H.ghostBirthValues i) := by
  have hn := Multiset.nodup_of_le (H.birthPrefixBefore_add_ghost_le i) hd
  exact (Multiset.nodup_add.mp hn).2.2
theorem birthPrefixAfter_fresh_disjoint (hd: H.DistinctBirths) (i: Fin n) :
    Disjoint (H.birthPrefixAfter i.castSucc) (H.freshBirthValues i) := by
  have hn := Multiset.nodup_of_le (H.birthPrefixAfter_add_fresh_le i) hd
  exact (Multiset.nodup_add.mp hn).2.2
theorem birthPrefixAfter_mono (i j: Fin (n + 1)) (hij: i ≤ j) :
    H.birthPrefixAfter i ≤ H.birthPrefixAfter j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hj : k.val ≤ j.val <;> by_cases hi : k.val ≤ i.val <;>
      simp [hi, hj]; omega
  have hf :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hj : e.val < j.val <;> by_cases hi : e.val < i.val <;>
      simp [hi, hj]; omega
  unfold birthPrefixAfter
  exact add_le_add (add_le_add (le_refl _) hg) hf
theorem birthPrefixAfter_castSucc_le_before_succ (i: Fin n) :
    H.birthPrefixAfter i.castSucc ≤ H.birthPrefixBefore i.succ := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ i.castSucc.val then H.ghostBirthValues k else 0) =
        ∑ k : Fin (n + 1), if k.val < i.succ.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
  have hf :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < i.succ.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hlt : e.val < i.val
    · simp [hlt, Nat.le_of_lt hlt]
    · simp [hlt]
  unfold birthPrefixAfter birthPrefixBefore
  rw [hg]
  exact add_le_add (add_le_add (le_refl _) le_rfl) hf
theorem birthPrefixAfter_le_before_of_lt (b j: Fin (n + 1)) (hbj: b < j) :
    H.birthPrefixAfter b ≤ H.birthPrefixBefore j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ b.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val < j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hleft : k.val ≤ b.val
    · have hright : k.val < j.val := by
        exact lt_of_le_of_lt hleft (Fin.lt_def.mp hbj)
      simp [hleft, hright]
    · simp [hleft]
  have hf :
      (∑ e : Fin n, if e.val < b.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hleft : e.val < b.val
    · have hright : e.val < j.val := lt_trans hleft (Fin.lt_def.mp hbj)
      simp [hleft, hright]
    · simp [hleft]
  unfold birthPrefixAfter birthPrefixBefore
  exact add_le_add (add_le_add (le_refl _) hg) hf
theorem no_ghost_birth_after_prefix_lt (hd: H.DistinctBirths)
    (b j : Fin (n + 1)) (hbj : b < j) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.ghostBirthValues j := by
  have hp' : p ∈ H.birthPrefixBefore j :=
    Multiset.mem_of_le (H.birthPrefixAfter_le_before_of_lt b j hbj) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd j)) hp'
theorem ghost_live_predecessor_lt (hH: H.Valid) (hd: H.DistinctBirths)
    (b j : Fin (n + 1)) (hbj : b < j) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.after j)) :
    p ∈ liveValues (H.before j) := by
  have hnot := H.no_ghost_birth_after_prefix_lt hd b j hbj hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH j) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim
theorem activePrime_iff_visit (i: Fin (n + 1)) (g: P.BigGroup) (p: P.Prime g.val) :
    p ∈ activePrimes (H.before i).2.1 g.val ↔ i ∈ H.toResiduePath.activeVisits g p := by
  simp [activePrimes, ResiduePath.activeVisits, MemoryHistory.toResiduePath, eq_comm]
theorem no_fresh_after_prefix (hd: H.DistinctBirths) (b: Fin (n + 1)) (i: Fin n)
    (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.freshBirthValues i := by
  have hp' : p ∈ H.birthPrefixAfter i.castSucc :=
    Multiset.mem_of_le (H.birthPrefixAfter_mono b i.castSucc hbi) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixAfter_fresh_disjoint hd i)) hp'
theorem no_ghost_after_prefix (hd: H.DistinctBirths) (b: Fin (n + 1)) (i: Fin n)
    (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.ghostBirthValues i.succ := by
  have hp' : p ∈ H.birthPrefixBefore i.succ :=
    Multiset.mem_of_le
      ((H.birthPrefixAfter_mono b i.castSucc hbi).trans
        (H.birthPrefixAfter_castSucc_le_before_succ i)) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd i.succ)) hp'
theorem edge_live_predecessor (hH: H.Valid) (hd: H.DistinctBirths)
    (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.before i.succ)) :
    p ∈ liveValues (H.after i.castSucc) := by
  have hnot := H.no_fresh_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.edge_liveValues_le EdgeLiveConservationTask_proof hH i) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim
theorem ghost_live_predecessor (hH: H.Valid) (hd: H.DistinctBirths)
    (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.after i.succ)) :
    p ∈ liveValues (H.before i.succ) := by
  have hnot := H.no_ghost_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH i.succ) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim
theorem birthPrefixBefore_le_after (i: Fin (n + 1)) :
    H.birthPrefixBefore i ≤ H.birthPrefixAfter i := by
  have hg :
      (∑ k : Fin (n + 1), if k.val < i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hlt : k.val < i.val <;> by_cases hle : k.val ≤ i.val <;>
      simp [hlt, hle]; omega
  unfold birthPrefixBefore birthPrefixAfter
  exact add_le_add (add_le_add (le_refl _) hg) le_rfl
theorem groupLive_mem_liveValues {M: ℕ} (s: P.MemoryState M) (g: P.BigGroup)
    {p : P.Prime g.val} (hp : p ∈ groupLivePrimes s g) : p.val ∈ liveValues s := by
  have hle : (groupLivePrimes s g).map Subtype.val ≤ liveValues s := by
    unfold liveValues
    exact Finset.single_le_sum (f := fun h : P.BigGroup => (groupLivePrimes s h).map Subtype.val)
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ g)
  exact Multiset.mem_of_le hle (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
theorem liveValues_mem_groupLive {M: ℕ} (s: P.MemoryState M) (g: P.BigGroup)
    (p : P.Prime g.val) (hp : p.val ∈ liveValues s) : p ∈ groupLivePrimes s g := by
  simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨h, hp⟩
  rcases Multiset.mem_map.mp hp with ⟨q, hq, hval⟩
  have hgroup : h.val = g.val := by
    by_contra hne
    have hqg : q.val ∈ P.primes g.val := by rw [hval]; exact p.property
    exact (Finset.disjoint_left.mp (P.disjoint h.val g.val hne)) q.property hqg
  have hh : h = g := Subtype.ext hgroup
  subst h
  have hqeq : q = p := Subtype.ext hval
  rw [hqeq] at hq
  exact hq
def liveVisits (g: P.BigGroup) (p: P.Prime g.val): Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i =>
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i))
def lifeSpan (g: P.BigGroup) (p: P.Prime g.val): PrimeSpan n := by
  classical
  let L := H.liveVisits g p
  exact if h : L.Nonempty then some (L.min' h, L.max' h) else none
def lifeAssignment: LifespanAssignment P n := fun g p => H.lifeSpan g p
theorem liveVisits_mem {g: P.BigGroup} {p: P.Prime g.val} {i: Fin (n + 1)}
    (hi : i ∈ H.liveVisits g p) :
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i) :=
  (Finset.mem_filter.mp hi).2
theorem activeVisits_subset_liveVisits (g: P.BigGroup) (p: P.Prime g.val) :
    (H.toResiduePath.activeVisits g p) ⊆ H.liveVisits g p := by
  intro i hi
  have hlabel : ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p := by
    change i ∈ Finset.univ.filter
      (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := hlabel
  have hpAct : p ∈ activePrimes (H.before i).2.1 g.val := by
    unfold activePrimes
    simp only [Multiset.mem_sum]
    exact ⟨j, Finset.mem_univ j, Multiset.mem_singleton.mpr hj.symm⟩
  have hpLive : p ∈ groupLivePrimes (H.before i) g :=
    Multiset.mem_add.mpr (Or.inl hpAct)
  have hpGlobal := groupLive_mem_liveValues (H.before i) g hpLive
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hpGlobal⟩
theorem slotPrimes_mem_active {M: ℕ} (a: P.Labels M) (g: P.Group)
    (B : Finset (Fin M)) {p : P.Prime g} (hp : p ∈ slotPrimes (a g) B) :
    p ∈ activePrimes a g := by
  rw [slotPrimes_eq_val_map] at hp
  rcases Multiset.mem_map.mp hp with ⟨i, hi, hpi⟩
  unfold activePrimes
  simp only [Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ i, Multiset.mem_singleton.mpr hpi.symm⟩
theorem edge_pending_live_backward (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes ((H.before i.succ).2.2 g)) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hraw : rawEdgeValid A ν (edgeForward i) u ss tt c := (hH.2.2.2 i).1
  have hcons := EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
    ss tt c hraw g
  have hpT : p ∈ pendingPrimes (tt.2.2 g) := by simpa [tt, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.succ
  have hdisT0 := big_live_structure (H.before i.succ) hND.1 g
  have hdisT : Disjoint (activePrimes tt.2.1 g.val) (pendingPrimes (tt.2.2 g)) := by
    simpa [tt, permuteActive, activePrimes_act] using hdisT0.2.2
  have hL : p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) +
      slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) := by
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hpT)))
  rw [hcons] at hL
  rcases Multiset.mem_add.mp hL with hS | hTD
  · rcases Multiset.mem_add.mp hS with hSA | hSP
    · have hgroup : p ∈ groupLivePrimes (H.after i.castSucc) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inl (by simpa [ss, permuteActive, activePrimes_act] using hSA))
      exact groupLive_mem_liveValues (H.after i.castSucc) g hgroup
    · have hgroup : p ∈ groupLivePrimes (H.after i.castSucc) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr (by simpa [ss, permuteActive] using hSP))
      exact groupLive_mem_liveValues (H.after i.castSucc) g hgroup
  · have hActive : p ∈ activePrimes tt.2.1 g.val :=
      slotPrimes_mem_active tt.2.1 g.val _ hTD
    exact False.elim ((Multiset.disjoint_left.mp hdisT) hActive hpT)
theorem edge_pending_live_forward (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes ((H.after i.castSucc).2.2 g)) :
    p.val ∈ liveValues (H.before i.succ) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hraw : rawEdgeValid A ν (edgeForward i) u ss tt c := (hH.2.2.2 i).1
  have hcons := EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
    ss tt c hraw g
  have hpS : p ∈ pendingPrimes (ss.2.2 g) := by simpa [ss, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.castSucc
  have hdisS0 := big_live_structure (H.after i.castSucc) hND.2 g
  have hdisS : Disjoint (activePrimes ss.2.1 g.val) (pendingPrimes (ss.2.2 g)) := by
    simpa [ss, permuteActive, activePrimes_act] using hdisS0.2.2
  have hR : p ∈ activePrimes ss.2.1 g.val + pendingPrimes (ss.2.2 g) +
      slotPrimes (tt.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g)) := by
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hpS)))
  have hL : p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) +
      slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) := by
    simpa only [hcons] using hR
  rcases Multiset.mem_add.mp hL with hT | hSD
  · rcases Multiset.mem_add.mp hT with hTA | hTP
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inl (by simpa [tt, permuteActive, activePrimes_act] using hTA))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr (by simpa [tt, permuteActive] using hTP))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
  · have hActive : p ∈ activePrimes ss.2.1 g.val := slotPrimes_mem_active ss.2.1 g.val _ hSD
    exact False.elim ((Multiset.disjoint_left.mp hdisS) hActive hpS)
theorem no_pendingBefore_min (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    p ∉ pendingPrimes ((H.before ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  intro hp
  by_cases hb0 : b = 0
  · have hpB : p ∈ pendingPrimes ((H.before b).2.2 g) := by
      exact hp
    have hp0 : p ∈ pendingPrimes ((H.before 0).2.2 g) := by
      simpa only [hb0] using hpB
    have hzero := hH.1 g
    have hzeroP : pendingPrimes ((H.before 0).2.2 g) = 0 := by
      calc
        _ = pendingPrimes (0 : P.Memory g.val) := congrArg pendingPrimes hzero
        _ = 0 := by simp [pendingPrimes]
    have hp0 := Eq.mp (congrArg (fun z : Multiset (P.Prime g.val) => p ∈ z) hzeroP) hp0
    simp at hp0
  · have hbpos : 0 < b.val := by
      by_contra h
      have heq : b.val = 0 := Nat.eq_zero_of_not_pos h
      exact hb0 (Fin.ext heq)
    let e : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
    have he : e.succ = b := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [e]
      omega
    have hpE : p ∈ pendingPrimes ((H.before e.succ).2.2 g) := by rw [he]; exact hp
    have hprev := H.edge_pending_live_backward hH hd e g p hpE
    have hprevVisit : e.castSucc ∈ H.liveVisits g p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hprev⟩
    have hmin : b ≤ e.castSucc := Finset.min'_le _ _ hprevVisit
    have hltVal : e.castSucc.val < b.val := by
      simp only [Fin.val_castSucc]
      dsimp [e]
      omega
    have hlt : e.castSucc < b := Fin.lt_def.mpr hltVal
    exact (not_lt_of_ge hmin) hlt
theorem no_pendingAfter_max (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    p ∉ pendingPrimes ((H.after ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  intro hp
  by_cases hlast : s = Fin.last n
  · have hpS : p ∈ pendingPrimes ((H.after s).2.2 g) := by
      exact hp
    have hpLast : p ∈ pendingPrimes ((H.after (Fin.last n)).2.2 g) := by
      simpa only [hlast] using hpS
    have hzero := hH.2.1 g
    have hzeroP : pendingPrimes ((H.after (Fin.last n)).2.2 g) = 0 := by
      calc
        _ = pendingPrimes (0 : P.Memory g.val) := congrArg pendingPrimes hzero
        _ = 0 := by simp [pendingPrimes]
    have hp0 := Eq.mp (congrArg (fun z : Multiset (P.Prime g.val) => p ∈ z) hzeroP) hpLast
    simp at hp0
  · have hslt : s.val < n := by
      have hsle : s.val ≤ n := Nat.lt_succ_iff.mp s.isLt
      have hsne : s.val ≠ n := by
        intro heq
        apply hlast
        exact Fin.ext heq
      omega
    let e : Fin n := ⟨s.val, hslt⟩
    have he : e.castSucc = s := Fin.ext rfl
    have hpE : p ∈ pendingPrimes ((H.after e.castSucc).2.2 g) := by rw [he]; exact hp
    have hnext := H.edge_pending_live_forward hH hd e g p hpE
    have hnextVisit : e.succ ∈ H.liveVisits g p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hnext⟩
    have hmax : e.succ ≤ s := Finset.le_max' _ _ hnextVisit
    have hlt : s < e.succ := by
      apply Fin.lt_def.mpr
      dsimp [e]
      omega
    exact (not_lt_of_ge hmax) hlt
theorem first_noactive_pendingAfter (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.after ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  have hAt := H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL)
  have hActAfter : p ∉ activePrimes (H.after b).2.1 g.val := by
    have heq := (hH.2.2.1 b).2.1
    intro ha
    apply hAct
    simpa only [← heq] using ha
  have hBeforeNot : p ∉ pendingPrimes ((H.before b).2.2 g) := by
    simpa [b] using H.no_pendingBefore_min hH hd g p hL
  rcases hAt with hBefore | hAfter
  · have hgroup := liveValues_mem_groupLive (H.before b) g p hBefore
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hAct hActive).elim
    · exact (hBeforeNot hPending).elim
  · have hgroup := liveValues_mem_groupLive (H.after b) g p hAfter
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hActAfter hActive).elim
    · exact hPending
theorem last_noactive_pendingBefore (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.before ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  have hAt := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hActAfter : p ∉ activePrimes (H.after s).2.1 g.val := by
    have heq := (hH.2.2.1 s).2.1
    intro ha
    apply hAct
    simpa only [← heq] using ha
  have hAfterNot : p ∉ pendingPrimes ((H.after s).2.2 g) := by
    simpa [s] using H.no_pendingAfter_max hH hd g p hL
  rcases hAt with hBefore | hAfter
  · have hgroup := liveValues_mem_groupLive (H.before s) g p hBefore
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hAct hActive).elim
    · exact hPending
  · have hgroup := liveValues_mem_groupLive (H.after s) g p hAfter
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hActAfter hActive).elim
    · exact (hAfterNot hPending).elim
theorem ghostBirth_particle_zero_at_first (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    ∃ z ∈ (H.after ((H.liveVisits g p).min' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let b := (H.liveVisits g p).min' hL
  have hpAfter := H.first_noactive_pendingAfter hH hd g p hL hAct
  rcases Multiset.mem_map.mp hpAfter with ⟨z, hzAfter, hzPrime⟩
  have hGhost := (hH.2.2.1 b).2.2 g
  have hEq := hGhost.2
  have hzSum : z ∈ deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g) +
      zeroBirthBatch ((H.ghost b).2.2 g) :=
    Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) hEq).symm hzAfter
  rcases Multiset.mem_add.mp hzSum with hzDel | hzBirth
  · have hpart := memory_indices_partition ((H.before b).2.2 g) ((H.ghost b).1 g)
    have hdelLe : deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g) ≤
        (H.before b).2.2 g := by
      have hle := Multiset.le_add_right
        (deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g))
        (((H.ghost b).1 g).val.map (memoryEntry ((H.before b).2.2 g)))
      rw [hpart] at hle
      exact hle
    have hzBefore := Multiset.mem_of_le hdelLe hzDel
    have hpBefore : p ∈ pendingPrimes ((H.before b).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, hzBefore, hzPrime⟩
    have hnone := H.no_pendingBefore_min hH hd g p hL
    exact (hnone (by simpa [b] using hpBefore)).elim
  · obtain ⟨j, hzEq⟩ := (zeroBirthBatch_mem _ _).mp hzBirth
    have hBatchLe : zeroBirthBatch ((H.ghost b).2.2 g) ≤ (H.after b).2.2 g :=
      Eq.mp (congrArg (fun m : P.Memory g.val =>
        zeroBirthBatch ((H.ghost b).2.2 g) ≤ m) hEq) (Multiset.le_add_left _ _)
    have hzMem := Multiset.mem_of_le hBatchLe hzBirth
    have hz0 : z.2 = 0 := by rw [hzEq]
    exact ⟨z, hzMem, hzPrime, hz0⟩
theorem ghostStop_particle_zero_at_last (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    ∃ z ∈ (H.before ((H.liveVisits g p).max' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let s := (H.liveVisits g p).max' hL
  have hpBefore := H.last_noactive_pendingBefore hH hd g p hL hAct
  rcases Multiset.mem_map.mp hpBefore with ⟨z, hzBefore, hzPrime⟩
  have hGhost := (hH.2.2.1 s).2.2 g
  have hEq := hGhost.2
  have hzNotAfter : z ∉ (H.after s).2.2 g := by
    intro hz
    have hpAfter : p ∈ pendingPrimes ((H.after s).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, hz, hzPrime⟩
    exact (H.no_pendingAfter_max hH hd g p hL) (by simpa [s] using hpAfter)
  have hPart : z ∈ deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) +
      ((H.ghost s).1 g).val.map (memoryEntry ((H.before s).2.2 g)) := by
    rw [memory_indices_partition]
    exact hzBefore
  rcases Multiset.mem_add.mp hPart with hzDel | hzSelected
  · have hdelLe : deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) ≤
        (H.after s).2.2 g :=
      Eq.mp (congrArg (fun m : P.Memory g.val =>
        deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) ≤ m) hEq)
        (Multiset.le_add_right _ _)
    exact (hzNotAfter (Multiset.mem_of_le hdelLe hzDel)).elim
  · rcases Multiset.mem_map.mp hzSelected with ⟨j, hj, hzj⟩
    have hjB : j ∈ (H.ghost s).1 g := by simpa using hj
    have hjZero : (memoryEntry ((H.before s).2.2 g) j).2 = 0 := by
      have hsubset := hGhost.1
      have hmem := hsubset hjB
      simpa [zeroMemoryIndices] using (Finset.mem_filter.mp hmem).2
    have hzZero : z.2 = 0 := by rw [← hzj]; exact hjZero
    exact ⟨z, hzBefore, hzPrime, hzZero⟩
theorem active_anchor_hit (hAnch: ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (hi : i ∈ H.toResiduePath.activeVisits g p) :
    (H.toResiduePath.offset i : ZMod p.val) = (H.anchorOffset p.val : ZMod p.val) := by
  have hlabel : ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p := by
    change i ∈ Finset.univ.filter
      (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := hlabel
  have h := (hAnch i).1.1 g j
  cases hj
  exact h
theorem birthAnchor_zero (hAnch: ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (z : P.Particle g.val) (hz : z ∈ (H.after i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).2.2 g z hz
  cases hp
  exact hInv.symm.trans hz0
theorem stopAnchor_zero (hAnch: ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (z : P.Particle g.val) (hz : z ∈ (H.before i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).1.2 g z hz
  cases hp
  exact hInv.symm.trans hz0
theorem birthPrefixAfter_at_first (hH: H.Valid) (g: P.BigGroup) (p: P.Prime g.val)
    (hL : (H.liveVisits g p).Nonempty) :
    p.val ∈ H.birthPrefixAfter ((H.liveVisits g p).min' hL) := by
  let b := (H.liveVisits g p).min' hL
  have hAt := H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL)
  rcases hAt with hBefore | hAfter
  · have hprefix := (H.liveValues_prefix hH b).1
    have hp := Multiset.mem_of_le hprefix hBefore
    exact Multiset.mem_of_le (H.birthPrefixBefore_le_after b) hp
  · exact Multiset.mem_of_le (H.liveValues_prefix hH b).2 hAfter
theorem firstOffset_eq_anchor (hH: H.Valid) (hd: H.DistinctBirths)
    (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    (H.toResiduePath.offset ((H.liveVisits g p).min' hL) : ZMod p.val) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let b := (H.liveVisits g p).min' hL
  by_cases hAct : p ∈ activePrimes (H.before b).2.1 g.val
  · have hVisit := (H.activePrime_iff_visit b g p).mp hAct
    exact H.active_anchor_hit hAnch g p b hVisit
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostBirth_particle_zero_at_first hH hd g p hL (by simpa [b] using hAct)
    have hzero := H.birthAnchor_zero hAnch g p b z hz hzp hz0
    exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using hzero)
theorem lastOffset_eq_anchor (hH: H.Valid) (hd: H.DistinctBirths)
    (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    (H.toResiduePath.offset ((H.liveVisits g p).max' hL) : ZMod p.val) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let s := (H.liveVisits g p).max' hL
  by_cases hAct : p ∈ activePrimes (H.before s).2.1 g.val
  · have hVisit := (H.activePrime_iff_visit s g p).mp hAct
    exact H.active_anchor_hit hAnch g p s hVisit
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostStop_particle_zero_at_last hH hd g p hL (by simpa [s] using hAct)
    have hzero := H.stopAnchor_zero hAnch g p s z hz hzp hz0
    exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using hzero)
theorem lifeAssignment_lifespanValid (hH: H.Valid) (hd: H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) : H.toResiduePath.lifespanValid H.lifeAssignment := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  intro g p
  by_cases hL : (H.liveVisits g p).Nonempty
  · let L := H.liveVisits g p
    let birth := L.min' hL
    let stop := L.max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, L, birth, stop, hL]
    rw [hS]
    unfold ResiduePath.spanValid
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.min'_le L stop (Finset.max'_mem L hL)
    · intro hEmpty
      by_contra hlt
      have hsb : stop ≤ birth := not_lt.mp hlt
      have hEq : birth = stop := le_antisymm (Finset.min'_le L stop (Finset.max'_mem L hL)) hsb
      have hNoAct : p ∉ activePrimes (H.before birth).2.1 g.val := by
        intro hAct
        have hVisit := (H.activePrime_iff_visit birth g p).mp hAct
        rw [hEmpty] at hVisit
        exact Finset.notMem_empty _ hVisit
      have hBirthPending := H.first_noactive_pendingAfter hH hd g p hL (by simpa [L, birth] using hNoAct)
      have hStopNoPending := H.no_pendingAfter_max hH hd g p hL
      exact hStopNoPending (by simpa [L, birth, stop, hEq] using hBirthPending)
    · intro i hi
      have hmem : i ∈ L := H.activeVisits_subset_liveVisits g p hi
      exact ⟨Finset.min'_le L i hmem, Finset.le_max' L i hmem⟩
    · have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hStop := H.lastOffset_eq_anchor hH hd hAnch g p hL
      rw [Int.cast_sub, hStop, hBirth]
      simp
    · intro i hi
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hHit := H.active_anchor_hit hAnch g p i hi
      rw [Int.cast_sub, hHit, hBirth]
      simp
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    unfold ResiduePath.spanValid
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hL ⟨i, H.activeVisits_subset_liveVisits g p hi⟩
theorem live_interval_global (hH: H.Valid) (hd: H.DistinctBirths) (p: ℕ) :
    ∀ j : Fin (n + 1), ∀ b : Fin (n + 1), b ≤ j →
      p ∈ H.birthPrefixAfter b →
      (p ∈ liveValues (H.before j) ∨ p ∈ liveValues (H.after j)) →
      ∀ k : Fin (n + 1), b ≤ k → k ≤ j →
        p ∈ liveValues (H.before k) ∨ p ∈ liveValues (H.after k) := by
  intro j
  induction j using Fin.induction with
  | zero =>
      intro b hb hp hEnd k hbk hkj
      have hb0 : b = 0 := le_antisymm hb (Fin.zero_le b)
      have hk0 : k = 0 := le_antisymm hkj (Fin.zero_le k)
      subst b
      subst k
      exact hEnd
  | succ j ih =>
      intro b hbj hp hEnd k hbk hkj
      by_cases hke : k = j.succ
      · subst k
        exact hEnd
      · have hkj' : k ≤ j.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          have hle := Fin.le_iff_val_le_val.mp hkj
          have hne : k.val ≠ j.val + 1 := by
            intro he
            apply hke
            apply Fin.ext
            simpa only [Fin.val_succ] using he
          have hbound : k.val ≤ j.val := by
            simp only [Fin.val_succ] at hle
            omega
          simpa only [Fin.val_castSucc] using hbound
        have hbj' : b ≤ j.castSucc := hbk.trans hkj'
        have hAfterPrev : p ∈ liveValues (H.after j.castSucc) := by
          rcases hEnd with hBefore | hAfter
          · exact H.edge_live_predecessor hH hd b j hbj' hp hBefore
          · have hBefore : p ∈ liveValues (H.before j.succ) :=
              H.ghost_live_predecessor hH hd b j hbj' hp hAfter
            exact H.edge_live_predecessor hH hd b j hbj' hp hBefore
        have hPrev := ih b hbj' hp (Or.inr hAfterPrev)
        exact hPrev k hbk hkj'
theorem live_before_between (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (i : Fin (n + 1))
    (hb : (H.liveVisits g p).min' hL ≤ i)
    (hi : i ≤ (H.liveVisits g p).max' hL)
    (hstrict : (H.liveVisits g p).min' hL < i) :
    p.val ∈ liveValues (H.before i) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hbs : b ≤ s := Finset.min'_le _ s (Finset.max'_mem _ hL)
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  have hend := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hAt := H.live_interval_global hH hd p s b hbs hpref hend i (by simpa [b] using hb)
    (by simpa [s] using hi)
  rcases hAt with hBefore | hAfter
  · exact hBefore
  · exact H.ghost_live_predecessor_lt hH hd b i (by simpa [b] using hstrict) hpref hAfter
theorem live_after_before_stop (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (i : Fin n)
    (hb : (H.liveVisits g p).min' hL ≤ i.castSucc)
    (hi : i.castSucc < (H.liveVisits g p).max' hL) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hbs : b ≤ s := Finset.min'_le _ s (Finset.max'_mem _ hL)
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  have hend := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hnext : i.succ ≤ s := by
    apply Fin.le_iff_val_le_val.mpr
    have hlt0 := Fin.lt_def.mp (by simpa [s] using hi)
    have hlt : i.val < s.val := by simpa only [Fin.val_castSucc] using hlt0
    simpa only [Fin.val_succ] using (Nat.succ_le_of_lt hlt)
  have hAt := H.live_interval_global hH hd p s b hbs hpref hend i.succ
    (by simpa [b] using (hb.trans (Fin.castSucc_le_succ i))) (by simpa [s] using hnext)
  rcases hAt with hBefore | hAfter
  · exact H.edge_live_predecessor hH hd b i (by simpa [b] using hb) hpref hBefore
  · have hBefore : p.val ∈ liveValues (H.before i.succ) :=
      H.ghost_live_predecessor hH hd b i (by simpa [b] using hb) hpref hAfter
    exact H.edge_live_predecessor hH hd b i (by simpa [b] using hb) hpref hBefore
theorem pendingBefore_iff_memory (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    H.toResiduePath.pendingBefore g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.before i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, birth, stop, hL]
    rw [hS]
    simp only [ResiduePath.pendingBefore]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hBefore := H.live_before_between hH hd g p hL i hbi.le his hbi
      have hAct : p ∉ activePrimes (H.before i).2.1 g.val := by
        intro ha
        exact hnot ((H.activePrime_iff_visit i g p).mp ha)
      have hgroup := liveValues_mem_groupLive (H.before i) g p hBefore
      rcases Multiset.mem_add.mp hgroup with ha | hpending
      · exact (hAct ha).elim
      · exact hpending
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.before i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.before i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hglobal⟩
      have hbi : birth ≤ i := by
        exact Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : birth < i := by
        by_contra hn
        have heq : i = birth := le_antisymm (not_lt.mp hn) hbi
        have hnone := H.no_pendingBefore_min hH hd g p hL
        exact hnone (by simpa [birth, heq] using hpending)
      have hnd := H.liveValues_nodup_of_distinct hH hd i
      have hstruct := big_live_structure (H.before i) hnd.1 g
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have ha := (H.activePrime_iff_visit i g p).mpr hv
        exact (Multiset.disjoint_left.mp hstruct.2.2) ha hpending
      exact ⟨hstrict, his, hnot⟩
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    simp only [ResiduePath.pendingBefore]
    constructor
    · intro hfalse
      exact hfalse.elim
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.before i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.before i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hglobal⟩
      exact hL ⟨i, hiLive⟩
theorem pendingAfter_iff_memory (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    H.toResiduePath.pendingAfter g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.after i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, birth, stop, hL]
    rw [hS]
    simp only [ResiduePath.pendingAfter]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hilt : i.val < n := by
        have hlt := Fin.lt_def.mp his
        have hstop := stop.isLt
        omega
      let e : Fin n := ⟨i.val, hilt⟩
      have he : e.castSucc = i := Fin.ext rfl
      have hAfter := H.live_after_before_stop hH hd g p hL e
        (by simpa [birth, he] using hbi) (by simpa [stop, he] using his)
      have hActAfter : p ∉ activePrimes (H.after i).2.1 g.val := by
        intro ha
        have heq := (hH.2.2.1 i).2.1
        have hb : p ∈ activePrimes (H.before i).2.1 g.val := by
          simpa only [← heq] using ha
        exact hnot ((H.activePrime_iff_visit i g p).mp hb)
      have hgroup := liveValues_mem_groupLive (H.after i) g p hAfter
      rcases Multiset.mem_add.mp hgroup with ha | hpending
      · exact (hActAfter ha).elim
      · exact hpending
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.after i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.after i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hglobal⟩
      have hbi : birth ≤ i := Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : i < stop := by
        by_contra hn
        have heq : i = stop := le_antisymm his (not_lt.mp hn)
        have hnone := H.no_pendingAfter_max hH hd g p hL
        exact hnone (by simpa [stop, heq] using hpending)
      have hnd := H.liveValues_nodup_of_distinct hH hd i
      have hstruct := big_live_structure (H.after i) hnd.2 g
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have hb := (H.activePrime_iff_visit i g p).mpr hv
        have heq := (hH.2.2.1 i).2.1
        rw [heq] at hb
        exact (Multiset.disjoint_left.mp hstruct.2.2) hb hpending
      exact ⟨hbi, hstrict, hnot⟩
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    simp only [ResiduePath.pendingAfter]
    constructor
    · intro hfalse
      exact hfalse.elim
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.after i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.after i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hglobal⟩
      exact hL ⟨i, hiLive⟩
theorem memory_eq_anchor_map_before (i: Fin (n + 1)) (g: P.BigGroup)
    (hAnch : H.AnchorInvariant i (H.before i)) :
    (H.before i).2.2 g =
      (pendingPrimes ((H.before i).2.2 g)).map
        (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let z := (H.before i).2.2 g
  calc
    z = (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k : Fin z.card =>
        (⟨(memoryEntry z k).1,
          ((H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ) :
            ZMod (memoryEntry z k).1.val)⟩ : P.Particle g.val)) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (Erdos821.S2Core.memoryEntry_mem z k)
          exact Sigma.ext rfl (heq_of_eq he)
    _ = _ := by
      rw [Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl
theorem memory_eq_anchor_map_after (i: Fin (n + 1)) (g: P.BigGroup)
    (hAnch : H.AnchorInvariant i (H.after i)) :
    (H.after i).2.2 g =
      (pendingPrimes ((H.after i).2.2 g)).map
        (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let z := (H.after i).2.2 g
  calc
    z = (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k : Fin z.card =>
        (⟨(memoryEntry z k).1,
          ((H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ) :
            ZMod (memoryEntry z k).1.val)⟩ : P.Particle g.val)) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (Erdos821.S2Core.memoryEntry_mem z k)
          exact Sigma.ext rfl (heq_of_eq he)
    _ = _ := by
      rw [Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl
theorem pendingBeforePrimes_val_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (i : Fin (n + 1)) :
    (H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.before i).2.2 g) := by
  have hnd : (pendingPrimes ((H.before i).2.2 g)).Nodup :=
    (big_live_structure (H.before i) (H.liveValues_nodup_of_distinct hH hd i).1 g).2.1
  have hs : H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g =
      (pendingPrimes ((H.before i).2.2 g)).toFinset := by
    ext p
    simp only [ResiduePath.pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ,
      true_and, Multiset.mem_toFinset]
    exact H.pendingBefore_iff_memory hH hd g p i
  rw [hs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
theorem pendingAfterPrimes_val_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (g : P.BigGroup) (i : Fin (n + 1)) :
    (H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.after i).2.2 g) := by
  have hnd : (pendingPrimes ((H.after i).2.2 g)).Nodup :=
    (big_live_structure (H.after i) (H.liveValues_nodup_of_distinct hH hd i).2 g).2.1
  have hs : H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g =
      (pendingPrimes ((H.after i).2.2 g)).toFinset := by
    ext p
    simp only [ResiduePath.pendingAfterPrimes, Finset.mem_filter, Finset.mem_univ,
      true_and, Multiset.mem_toFinset]
    exact H.pendingAfter_iff_memory hH hd g p i
  rw [hs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
theorem memoryBefore_lifecycle_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) (i : Fin (n + 1)) (g : P.BigGroup) :
    H.toResiduePath.memoryBefore H.lifeAssignment i g = (H.before i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    H.toResiduePath.memoryBefore H.lifeAssignment i g =
        (H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g).val.map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) :=
      H.toResiduePath.memoryBefore_eq_map H.lifeAssignment i g
    _ = (pendingPrimes ((H.before i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      rw [H.pendingBeforePrimes_val_eq hH hd g i]
    _ = (pendingPrimes ((H.before i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      apply Multiset.map_congr rfl
      intro p hp
      have hBefore := (H.pendingBefore_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        have hnone : H.lifeAssignment g p = none := by
          simp [lifeAssignment, lifeSpan, hnon]
        simp [hnone, ResiduePath.pendingBefore] at hBefore
      have hLifeEq : H.lifeAssignment g p =
          some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) := by
        simp [lifeAssignment, lifeSpan, hnon]
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes' :
          ((H.toResiduePath.offset i - H.toResiduePath.offset ((H.liveVisits g p).min' hnon) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        rw [Int.cast_sub, Int.cast_sub, hBirth]
      have hRes :
          ((H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, hLifeEq] using hRes'
      exact Sigma.ext rfl (heq_of_eq hRes)
    _ = (H.before i).2.2 g := (H.memory_eq_anchor_map_before i g (hAnch i).1).symm
theorem memoryAfter_lifecycle_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) (i : Fin (n + 1)) (g : P.BigGroup) :
    H.toResiduePath.memoryAfter H.lifeAssignment i g = (H.after i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    H.toResiduePath.memoryAfter H.lifeAssignment i g =
        (H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g).val.map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) :=
      H.toResiduePath.memoryAfter_eq_map H.lifeAssignment i g
    _ = (pendingPrimes ((H.after i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      rw [H.pendingAfterPrimes_val_eq hH hd g i]
    _ = (pendingPrimes ((H.after i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      apply Multiset.map_congr rfl
      intro p hp
      have hAfter := (H.pendingAfter_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        have hnone : H.lifeAssignment g p = none := by
          simp [lifeAssignment, lifeSpan, hnon]
        simp [hnone, ResiduePath.pendingAfter] at hAfter
      have hLifeEq : H.lifeAssignment g p =
          some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) := by
        simp [lifeAssignment, lifeSpan, hnon]
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes' :
          ((H.toResiduePath.offset i - H.toResiduePath.offset ((H.liveVisits g p).min' hnon) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        rw [Int.cast_sub, Int.cast_sub, hBirth]
      have hRes :
          ((H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, hLifeEq] using hRes'
      exact Sigma.ext rfl (heq_of_eq hRes)
    _ = (H.after i).2.2 g := (H.memory_eq_anchor_map_after i g (hAnch i).2).symm
theorem lifespanClassificationTask_proof: LifespanClassificationTask := by
  intro hAnchor F P J m n A H hH hd
  refine ⟨H.lifeAssignment, H.lifeAssignment_lifespanValid hH hd hAnchor, ?_⟩
  intro i g
  exact ⟨H.memoryBefore_lifecycle_eq hH hd hAnchor i g,
    H.memoryAfter_lifecycle_eq hH hd hAnchor i g⟩
end MemoryHistory
theorem LifespanClassificationTask_proof: LifespanClassificationTask :=
  MemoryHistory.lifespanClassificationTask_proof
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Birth
open Erdos821.Blueprint.Graph hiding BirthAddress ResiduePath edgeForward edgeDelta
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
variable {A: Model F P J m} {n: ℕ}
namespace MemoryHistory
variable (H: Erdos821.S2Core.MemoryHistory A n)
def birthCutoff: ℕ :=
  ∑ i : Fin (n + 1),
    (P.memorySize (H.before i) + P.memorySize (H.after i) +
      ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val)
theorem birthCutoff_truncated: H.Truncated (birthCutoff H) := by
  intro i
  have hterm := Finset.single_le_sum
    (f := fun j : Fin (n + 1) =>
      P.memorySize (H.before j) + P.memorySize (H.after j) +
        ∑ g : P.BigGroup, ((H.ghost j).2.1 g).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hterm' :
      P.memorySize (H.before i) + P.memorySize (H.after i) +
        ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val ≤ birthCutoff H := by
    simpa [birthCutoff] using hterm
  constructor <;> omega

end MemoryHistory
theorem initial_birth_at_zero
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (g : P.BigGroup) (h : Fin (J + F.ell)) :
    ∃ stop, S g (Q.labels 0 g.val h) = some (0, stop) := by
  let p := Q.labels 0 g.val h
  have hactive : (0 : Fin (n + 1)) ∈ Q.activeVisits g p := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩
  rcases hs : S g p with _ | ⟨birth, stop⟩
  · have hnone : Q.activeVisits g p = ∅ := by
      simpa [ResiduePath.spanValid, hs] using hS g p
    simp [hnone] at hactive
  · have hspan : Q.spanValid g p (some (birth, stop)) := by
      simpa [hs] using hS g p
    have hbirth := (hspan.2.2.1 0 hactive).1
    have hb0 : birth = 0 := by
      apply Fin.ext
      have hbirthVal : birth.val ≤ 0 := by
        simpa using (Fin.le_iff_val_le_val).mp hbirth
      simpa using Nat.le_antisymm hbirthVal (Nat.zero_le _)
    exact ⟨stop, by simp [hb0]⟩
theorem fresh_birth_at_target
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (i : Fin n) (g : P.BigGroup) (h : Fin (J + F.ell))
    (hfresh : h ∈ (Q.reconstructedHistory S hS y).freshTargetSlots i g) :
    ∃ stop, S g (Q.target i g.val h) = some (i.succ, stop) := by
  let p := Q.target i g.val h
  have hactiveTarget : i.succ ∈ Q.activeVisits g p :=
    Q.target_activeVisit i g h
  have hfreshParts :
      ¬ (A.pattern (Q.pattern i)).shared g.val h ∧ h ∉ Q.promotionSlots S i g := by
    have hparts := (Finset.mem_filter.mp hfresh).2
    simpa [ResiduePath.reconstructedHistory, ResiduePath.reconstructedTransferChoice] using hparts
  rcases hs : S g p with _ | ⟨birth, stop⟩
  · have hnone : Q.activeVisits g p = ∅ := by
      simpa [ResiduePath.spanValid, hs] using hS g p
    simp [hnone] at hactiveTarget
  · have hspan : Q.spanValid g p (some (birth, stop)) := by
      simpa [hs] using hS g p
    have hbirth_le := (hspan.2.2.1 i.succ hactiveTarget).1
    by_cases hb : birth = i.succ
    · exact ⟨stop, by simp [hb]⟩
    · have hbirth_le_i : birth ≤ i.castSucc := by
        have hleVal : birth.val ≤ i.succ.val := Fin.le_iff_val_le_val.mp hbirth_le
        have hneVal : birth.val ≠ i.succ.val := fun he => hb (Fin.ext he)
        change birth.val ≤ i.val
        simp only [Fin.val_succ] at hleVal hneVal
        omega
      by_cases hactive : i.castSucc ∈ Q.activeVisits g p
      · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hactive).2
        let j : Fin (J + F.ell) := (Q.sourcePerm i g.val).symm j₀
        have hsource : Q.source i g.val j = p := by
          dsimp [j]
          simp [Erdos821.S2Core.ResiduePath.source, PrimeGroups.act, hj₀]
        let κ : ℤ := if Erdos821.S2Core.edgeForward i then A.k else -A.k
        let D : ℕ := (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i)
        have hstep : Q.step i = κ * (D : ℤ) := by
          dsimp [κ, D, Erdos821.S2Core.ResiduePath.step, Erdos821.S2Core.edgeDelta]
          split <;> ring
        have hkκ : ¬ (p.val : ℤ) ∣ κ := by
          dsimp [κ]
          by_cases hf : Erdos821.S2Core.edgeForward i
          · simpa [hf] using hk g p
          · simpa [hf] using hk g p
        have hsource_hit := Q.span_active_hit S hS i.castSucc g p hactive
        have htarget_hit := Q.span_active_hit S hS i.succ g p hactiveTarget
        have hsource_dvd : (p.val : ℤ) ∣
            Q.offset i.castSucc - Q.spanAnchor (S g p) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsource_hit
        have htarget_dvd : (p.val : ℤ) ∣
            Q.offset i.succ - Q.spanAnchor (S g p) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htarget_hit
        have hdisplacement :
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) =
              Q.offset i.succ - Q.spanAnchor (S g p) := by
          rw [residuePath_offset_succ, hstep]
          ring
        have htarget_dvd' : (p.val : ℤ) ∣
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) := by
          rw [hdisplacement]
          exact htarget_dvd
        have hsource_dvd' : ((Q.source i g.val j).val : ℤ) ∣
            Q.offset i.castSucc - Q.spanAnchor (S g p) := by
          simpa [hsource] using hsource_dvd
        have htarget_dvd'' : ((Q.source i g.val j).val : ℤ) ∣
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) := by
          simpa [hsource] using htarget_dvd'
        have hkSource : ¬ ((Q.source i g.val j).val : ℤ) ∣ κ := by
          simpa [hsource] using hkκ
        have hshared := active_both_shared (A.pattern (Q.pattern i))
          (Q.source i) (Q.target i) (Q.free i)
          (fun g₀ => Q.source_injective hQ i g₀)
          (fun g₀ => Q.target_injective hQ i g₀)
          (hQ.2 i).1 (hQ.2 i).2 g.val j h (by simpa [p] using hsource)
          (Q.offset i.castSucc - Q.spanAnchor (S g p)) κ
          hsource_dvd' htarget_dvd'' hkSource
        exact (hfreshParts.1 hshared.2.1).elim
      · have hstop : i.castSucc < stop := by
          have hle : i.succ ≤ stop := (hspan.2.2.1 i.succ hactiveTarget).2
          change i.val < stop.val
          have hleVal : i.succ.val ≤ stop.val := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_succ] at hleVal
          omega
        have hpendingSpan : Q.pendingAfter g p (S g p) i.castSucc := by
          rw [hs]
          exact ⟨hbirth_le_i, hstop, hactive⟩
        have hpending : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpendingSpan⟩
        have hpromotion : h ∈ Q.promotionSlots S i g := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ h, hfreshParts.1, hpending⟩
        exact (hfreshParts.2 hpromotion).elim
theorem ghostBatchLabels_injective
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  let ps := Q.ghostBirthPrimes S i g
  let idx : Fin ps.card → Fin ps.toList.length := fun h =>
    ⟨h.val, by simp⟩
  have hnodup : ps.toList.Nodup := Finset.nodup_toList ps
  intro h k he
  have hvalues : (ps.toList.get (idx h)).val = (ps.toList.get (idx k)).val :=
    congrArg Subtype.val he
  have hget : ps.toList.get (idx h) = ps.toList.get (idx k) := Subtype.ext hvalues
  have hidx : idx h = idx k := hnodup.get_inj_iff.mp hget
  apply Fin.ext
  simpa [idx] using congrArg Fin.val hidx
def ghostAddress (B: ℕ): Erdos821.S2Core.BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True
def addressVisit (B: ℕ): Erdos821.S2Core.BirthAddress P (J + F.ell) n B → Fin (n + 1)
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => i.succ
  | .inr (.inr (i, _, _)) => i
def addressPrime (Q: Erdos821.S2Core.ResiduePath A n) (S: LifespanAssignment P n)
    (B : ℕ) : Erdos821.S2Core.BirthAddress P (J + F.ell) n B → Option (Σ g : P.BigGroup, P.Prime g.val)
  | .inl (g, h) => some ⟨g, Q.labels 0 g.val h⟩
  | .inr (.inl (i, g, h)) => some ⟨g, Q.target i g.val h⟩
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < (Q.ghostBirthPrimes S i g).card then
        some ⟨g, Q.ghostBatchLabels S i g ⟨h.val, hh⟩⟩
      else none
theorem address_birth_classification
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (B : ℕ)
    (a : Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    (ha : (Q.reconstructedHistory S hS y).addressPerformed B a) :
    ∃ g : P.BigGroup, ∃ p : P.Prime g.val, ∃ b : Fin (n + 1),
      addressPrime Q S B a = some ⟨g, p⟩ ∧
      (Q.reconstructedHistory S hS y).addressValue B a = p.val ∧
      (∃ stop, S g p = some (b, stop)) ∧
      b = addressVisit (P := P) (J := J) (F := F) (n := n) B a ∧
      (ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
        b ∉ Q.activeVisits g p) := by
  cases a with
  | inl addr =>
      rcases addr with ⟨g, h⟩
      let p := Q.labels 0 g.val h
      have hactive : (0 : Fin (n + 1)) ∈ Q.activeVisits g p := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩
      obtain ⟨stop, hspan⟩ := initial_birth_at_zero Q S hS g h
      refine ⟨g, p, 0, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
      · rfl
      · rfl
      · simp [ghostAddress, hactive]
  | inr rest =>
      cases rest with
      | inl addr =>
          rcases addr with ⟨i, g, h⟩
          have hfresh : h ∈ (Q.reconstructedHistory S hS y).freshTargetSlots i g := by
            simpa [Erdos821.S2Core.MemoryHistory.addressPerformed] using ha
          obtain ⟨stop, hspan⟩ := fresh_birth_at_target Q S hQ hS hk y i g h hfresh
          let p := Q.target i g.val h
          have hactive : i.succ ∈ Q.activeVisits g p := Q.target_activeVisit i g h
          refine ⟨g, p, i.succ, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
          · rfl
          · simp [Erdos821.S2Core.MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              Erdos821.S2Core.ResiduePath.target, ResiduePath.stateBefore, Erdos821.S2Core.permuteActive,
              PrimeGroups.act, p]
          · simp [ghostAddress, hactive]
      | inr addr =>
          rcases addr with ⟨i, g, h⟩
          have hbatch : h.val <
              (((Q.reconstructedHistory S hS y).ghost i).2.1 g).val := by
            simpa [Erdos821.S2Core.MemoryHistory.addressPerformed] using ha
          have hindex : h.val < (Q.ghostBirthPrimes S i g).card := by
            simpa [ResiduePath.reconstructedHistory,
              ResiduePath.reconstructedGhostChoice] using hbatch
          let p := Q.ghostBatchLabels S i g ⟨h.val, hindex⟩
          have hmem : p ∈ Q.ghostBirthPrimes S i g := by
            dsimp [p, ResiduePath.ghostBatchLabels]
            exact Finset.mem_toList.mp (List.get_mem _ _)
          have hborn : Q.ghostBirthAt g p (S g p) i := (Finset.mem_filter.mp hmem).2
          rcases hs : S g p with _ | ⟨birth, stop⟩
          · simp [ResiduePath.ghostBirthAt, hs] at hborn
          · have hborn' : birth = i ∧ i ∉ Q.activeVisits g p := by
              simpa [hs, ResiduePath.ghostBirthAt] using hborn
            rcases hborn' with ⟨hbirth, hnotactive⟩
            have hs' : S g p = some (i, stop) := by
              rw [hs, hbirth]
            have hvalue :
                (Q.reconstructedHistory S hS y).addressValue B
                  (.inr (.inr (i, g, h))) = p.val := by
              simp [Erdos821.S2Core.MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                ResiduePath.reconstructedGhostChoice, hindex, p,
                ResiduePath.ghostBatchLabels]
            exact ⟨g, p, i, by simp [addressPrime, hindex, p], hvalue,
              ⟨stop, hs'⟩, rfl, by simp [ghostAddress, hnotactive]⟩
theorem performed_address_value_injective
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (B : ℕ) :
    Set.InjOn (fun a =>
      (Q.reconstructedHistory S hS y).addressValue B a)
      (Finset.univ.filter ((Q.reconstructedHistory S hS y).addressPerformed B)) := by
  let H := Q.reconstructedHistory S hS y
  intro a ha b hb hab
  have haPerf : H.addressPerformed B a := (Finset.mem_filter.mp ha).2
  have hbPerf : H.addressPerformed B b := (Finset.mem_filter.mp hb).2
  obtain ⟨ga, pa, ba, hprimeA, hvalA, hspanA, hvisitA, hghostA⟩ :=
    address_birth_classification Q S hQ hS hk y B a (by simpa [H] using haPerf)
  obtain ⟨gb, pb, bb, hprimeB, hvalB, hspanB, hvisitB, hghostB⟩ :=
    address_birth_classification Q S hQ hS hk y B b (by simpa [H] using hbPerf)
  have hval : pa.val = pb.val := by
    calc
      pa.val = H.addressValue B a := hvalA.symm
      _ = H.addressValue B b := hab
      _ = pb.val := hvalB
  have hgroups : ga = gb := by
    apply Subtype.ext
    exact prime_group_eq pa pb hval
  subst gb
  have hprimes : pa = pb := Subtype.ext hval
  subst pb
  have hspanA' := hspanA
  have hspanB' := hspanB
  rcases hspanA' with ⟨sa, hsa⟩
  rcases hspanB' with ⟨sb, hsb⟩
  have hpair : (ba, sa) = (bb, sb) := Option.some.inj (hsa.symm.trans hsb)
  have hbirth : ba = bb := congrArg Prod.fst hpair
  have hvisitEq : addressVisit (P := P) (J := J) (F := F) (n := n) B a =
      addressVisit (P := P) (J := J) (F := F) (n := n) B b := by
    calc
      _ = ba := hvisitA.symm
      _ = bb := hbirth
      _ = _ := hvisitB
  have hsameGhost : ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
      ghostAddress (P := P) (J := J) (F := F) (n := n) B b := by
    calc
      _ ↔ ba ∉ Q.activeVisits ga pa := hghostA
      _ ↔ bb ∉ Q.activeVisits ga pa := by rw [hbirth]
      _ ↔ _ := hghostB.symm
  have hprimeAddress : addressPrime Q S B a = addressPrime Q S B b :=
    hprimeA.trans hprimeB.symm
  cases a with
  | inl xa =>
      rcases xa with ⟨ga', haSlot⟩
      cases b with
      | inl xb =>
          rcases xb with ⟨gb', hbSlot⟩
          have hraw : (Q.labels 0 ga'.val haSlot).val =
              (Q.labels 0 gb'.val hbSlot).val := by
            simpa [H, Erdos821.S2Core.MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              ResiduePath.stateBefore] using hab
          have hgroup : ga' = gb' := by
            apply Subtype.ext
            exact prime_group_eq (Q.labels 0 ga'.val haSlot)
              (Q.labels 0 gb'.val hbSlot) hraw
          subst gb'
          have hlabels : Q.labels 0 ga'.val haSlot = Q.labels 0 ga'.val hbSlot :=
            Subtype.ext hraw
          have hslot := (hQ.1 0 ga'.val) hlabels
          subst hbSlot
          rfl
      | inr rb =>
          cases rb with
          | inl xb =>
              rcases xb with ⟨i, gb', hbSlot⟩
              have htime := hvisitEq
              change (0 : Fin (n + 1)) = i.succ at htime
              have hfalse : False := by
                have hv := congrArg Fin.val htime
                simp only [Fin.val_zero, Fin.val_succ] at hv
                omega
              exact hfalse.elim
          | inr xb =>
              have hf : False := by simp [ghostAddress] at hsameGhost
              exact hf.elim
  | inr ra =>
      cases ra with
      | inl xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              rcases xb with ⟨gb', hbSlot⟩
              have htime := hvisitEq
              change (i.succ : Fin (n + 1)) = 0 at htime
              have hfalse : False := by
                have hv := congrArg Fin.val htime
                simp only [Fin.val_zero, Fin.val_succ] at hv
                omega
              exact hfalse.elim
          | inr rb =>
              cases rb with
              | inl xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  have htime := hvisitEq
                  simp [addressVisit] at htime
                  have hij : i = j := by
                    apply Fin.ext
                    have hv := congrArg Fin.val htime
                    simpa only [Fin.val_succ] using hv
                  have hraw : (Q.target i ga'.val haSlot).val =
                      (Q.target j gb'.val hbSlot).val := by
                    simpa [H, Erdos821.S2Core.MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.stateBefore, Erdos821.S2Core.ResiduePath.target, Erdos821.S2Core.permuteActive,
                      PrimeGroups.act] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq (Q.target i ga'.val haSlot)
                      (Q.target j gb'.val hbSlot) hraw
                  subst gb'
                  subst j
                  have hlabels : Q.target i ga'.val haSlot = Q.target i ga'.val hbSlot :=
                    Subtype.ext hraw
                  have hslot := Q.target_injective hQ i ga'.val hlabels
                  subst hbSlot
                  rfl
              | inr xb =>
                  have hf : False := by simp [ghostAddress] at hsameGhost
                  exact hf.elim
      | inr xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              have hf : False := by simpa [ghostAddress] using hsameGhost.symm
              exact hf.elim
          | inr rb =>
              cases rb with
              | inl xb =>
                  have hf : False := by simpa [ghostAddress] using hsameGhost.symm
                  exact hf.elim
              | inr xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  have htime := hvisitEq
                  simp [addressVisit] at htime
                  have hij : i = j := htime
                  have hindexA : haSlot.val < (Q.ghostBirthPrimes S i ga').card := by
                    simpa [H, Erdos821.S2Core.MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using haPerf
                  have hindexB : hbSlot.val < (Q.ghostBirthPrimes S j gb').card := by
                    simpa [H, Erdos821.S2Core.MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using hbPerf
                  have hraw :
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩).val =
                        (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩).val := by
                    simpa [H, Erdos821.S2Core.MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.reconstructedGhostChoice, hindexA, hindexB,
                      ResiduePath.ghostBatchLabels] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩)
                      (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩) hraw
                  subst gb'
                  subst j
                  have hlabels : Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩ =
                      Q.ghostBatchLabels S i ga' ⟨hbSlot.val, hindexB⟩ := Subtype.ext hraw
                  have hslots := ghostBatchLabels_injective Q S i ga' hlabels
                  have hslot : haSlot = hbSlot := by
                    apply Fin.ext
                    simpa using congrArg Fin.val hslots
                  subst hbSlot
                  rfl
end Erdos821.P3Birth
namespace Erdos821.S2Core
theorem SpanBirthTask_proof: SpanBirthTask := by
  intro F P J m n A Q S hQ hS hk y
  let H := Q.reconstructedHistory S hS y
  let B := Erdos821.P3Birth.MemoryHistory.birthCutoff H
  have htruncated : H.Truncated B := by
    exact Erdos821.P3Birth.MemoryHistory.birthCutoff_truncated H
  rw [H.distinctBirths_iff_addresses B htruncated]
  exact Erdos821.P3Birth.performed_address_value_injective Q S hQ hS hk y B
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Gw
open Erdos821.S2Core
open Erdos821.S2Core.ResiduePath
open Erdos821.Blueprint.Graph hiding ghostChoiceWeight zeroMemoryIndices
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
variable {A: Model F P J m}
namespace ResiduePath
variable {Q: Erdos821.S2Core.ResiduePath A n}
def pendingZeroPrimes (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Q.pendingBeforePrimes S i g |>.filter
    (fun p => ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0)
def survivingZeroHitPrimes (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p =>
    Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0)
theorem pendingBefore_stop_or_after (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingBefore g p (S g p) i) :
    Q.ghostStopAt g p (S g p) i ∨ Q.pendingAfter g p (S g p) i := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    have hf : False := by
      simp only [Erdos821.S2Core.ResiduePath.pendingBefore] at h
    exact hf.elim
  · rw [he] at h
    simp only [Erdos821.S2Core.ResiduePath.pendingBefore] at h
    rcases h with ⟨hb, hs, ha⟩
    by_cases hstop : stop = i
    · left
      exact ⟨hstop, ha⟩
    · right
      refine ⟨le_of_lt hb, ?_, ha⟩
      have : i.val < stop.val := by omega
      exact Fin.lt_def.mpr this
theorem stop_hits_disjoint (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) :
    Disjoint (Q.ghostStopPrimes S i g)
      (survivingZeroHitPrimes (Q := Q) S i g) := by
  apply Finset.disjoint_left.mpr
  intro p hp hh
  have hs := (Finset.mem_filter.mp hp).2
  have hh' := (Finset.mem_filter.mp hh).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    have hf : False := by simp only [ghostStopAt] at hs
    exact hf.elim
  · rw [he] at hs hh'
    simp only [ghostStopAt, pendingAfter] at hs hh'
    obtain ⟨rfl, _⟩ := hs
    omega
theorem pendingZeroPrimes_eq_stop_union_hits
    (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
      pendingZeroPrimes (Q := Q) S i g =
      Q.ghostStopPrimes S i g ∪ survivingZeroHitPrimes (Q := Q) S i g := by
  ext p
  constructor
  · intro hp
    simp only [pendingZeroPrimes, Finset.mem_filter] at hp
    have hbefore := hp.1
    have hzero := hp.2
    have hbefore' : Q.pendingBefore g p (S g p) i := by
      simpa only [pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ, true_and] using hbefore
    rcases pendingBefore_stop_or_after (Q := Q) S i g p hbefore' with hs | ha
    · apply Finset.mem_union.mpr
      left
      change p ∈ Finset.univ.filter
        (fun q : P.Prime g.val => Q.ghostStopAt g q (S g q) i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hs⟩
    · apply Finset.mem_union.mpr
      right
      change p ∈ Finset.univ.filter
        (fun q : P.Prime g.val =>
          Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
            ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨hbefore', ha, hzero⟩⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hs | hh
    · have hs' : p ∈ Q.ghostStopPrimes S i g := hs
      have hbefore := Q.ghostStopPrimes_subset S hS i g hs'
      have hzero := Q.ghostStop_residue_zero S hS i g p hs'
      simp only [pendingZeroPrimes, Finset.mem_filter]
      exact ⟨hbefore, hzero⟩
    · have hh' := (Finset.mem_filter.mp hh).2
      simp only [pendingZeroPrimes, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'.1⟩, hh'.2.2⟩
theorem zeroMemoryIndices_card_eq_pendingZeroPrimes
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    (Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card =
      (pendingZeroPrimes (Q := Q) S i g).card := by
  rw [zeroMemoryIndices_card, Q.memoryBefore_eq_map]
  simp only [Multiset.filter_map, Multiset.card_map]
  rfl
theorem ghostBatchLabels_prod (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) (f : P.Prime g.val → ℝ) :
    (∏ h : Fin (Q.ghostBirthPrimes S i g).card, f (Q.ghostBatchLabels S i g h)) =
      ∏ p ∈ Q.ghostBirthPrimes S i g, f p := by
  calc
    _ = ((List.ofFn (Q.ghostBatchLabels S i g)).map f).prod := by
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    _ = ((Q.ghostBirthPrimes S i g).toList.map f).prod := by
      rw [Q.ghostBatchLabels_enumeration]
    _ = ∏ p ∈ Q.ghostBirthPrimes S i g, f p :=
      Finset.prod_map_toList _ _
end ResiduePath
theorem mul_self_inv_factor (a b: ℝ) (ha: a ≠ 0) :
    a * (a * b)⁻¹ = b⁻¹ := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [ha, hb]
theorem value_mul_tiltedMu (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (g : P.Group) (p : P.Prime g) (hV : P.V g ≠ 0) :
    P.V g * tiltedMu F P n g p = (p.val * baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  simpa only [mul_assoc] using
    mul_self_inv_factor (P.V g) (p.val * baselinePrime F n p.val) hV
theorem groupGhostWeight_factor
    (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hV : ∀ g, P.V g ≠ 0) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
        visitQ F.q n i ^
          ((Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card -
            (Q.ghostTerminationIndices S i g).card) *
        ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
        (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
        (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
          tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) *
        (Q.ghostBirthPrimes S i g).card.factorial =
      ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  classical
  let B := Q.ghostBirthPrimes S i g
  let T := Q.ghostStopPrimes S i g
  let R := ResiduePath.survivingZeroHitPrimes (Q := Q) S i g
  have hpart := ResiduePath.pendingZeroPrimes_eq_stop_union_hits (Q := Q) S hS i g
  have hdis := ResiduePath.stop_hits_disjoint (Q := Q) S i g
  have hZcard :
      (Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card = T.card + R.card := by
    rw [ResiduePath.zeroMemoryIndices_card_eq_pendingZeroPrimes (Q := Q) S i g, hpart]
    exact Finset.card_union_of_disjoint hdis
  have hterm : (Q.ghostTerminationIndices S i g).card = T.card := by
    have hdeleted := congrArg Multiset.card (Q.ghostDeleted_eq_map S i g)
    simp only [deleteMemoryIndices_eq_map, Multiset.card_map] at hdeleted
    change (Finset.univ \ Q.ghostTerminationIndices S i g).card =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).card at hdeleted
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Q.ghostStopPrimes_subset S hS i g)] at hdeleted
    have hUniv :
        (Finset.univ : Finset (Fin (Q.memoryBefore S i g).card)).card =
          (Q.memoryBefore S i g).card := by simp
    rw [hUniv] at hdeleted
    have hmem := Q.memoryBefore_card S i g
    have htermLE' :=
      Finset.card_le_card (Finset.subset_univ (Q.ghostTerminationIndices S i g))
    have htermLE :
        (Q.ghostTerminationIndices S i g).card ≤ (Q.memoryBefore S i g).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using htermLE'
    have hstopLE :
        (Q.ghostStopPrimes S i g).card ≤ (Q.pendingBeforePrimes S i g).card :=
      Finset.card_le_card (Q.ghostStopPrimes_subset S hS i g)
    have hsub :
        (Q.pendingBeforePrimes S i g).card -
            (Q.ghostTerminationIndices S i g).card =
          (Q.pendingBeforePrimes S i g).card - T.card := by
      have hmemsub := congrArg
        (fun k : ℕ => k - (Q.ghostTerminationIndices S i g).card) hmem
      exact hmemsub.symm.trans hdeleted
    have htermLEBefore :
        (Q.ghostTerminationIndices S i g).card ≤ (Q.pendingBeforePrimes S i g).card := by
      omega
    let t : ℕ := (Q.ghostTerminationIndices S i g).card
    let s : ℕ := T.card
    have hsub' :
        (Q.pendingBeforePrimes S i g).card - t =
          (Q.pendingBeforePrimes S i g).card - s := by
      simpa [t, s] using hsub
    have ht' : t ≤ (Q.pendingBeforePrimes S i g).card := by
      simpa [t] using htermLEBefore
    have hs' : s ≤ (Q.pendingBeforePrimes S i g).card := by
      simpa [s] using hstopLE
    have hts : t = s := by omega
    simpa [t, s] using hts
  have hexponent :
      (Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card -
          (Q.ghostTerminationIndices S i g).card = R.card := by
    rw [hZcard]
    rw [hterm]
    omega
  have hfact : (B.card.factorial : ℝ) ≠ 0 := by
    have hpNat : 0 < Nat.factorial B.card := Nat.factorial_pos _
    exact_mod_cast (Nat.ne_of_gt hpNat)
  have hbirth :
      (-eta F n i * P.V g.val) ^ B.card *
          (∏ h : Fin B.card, tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) =
        ∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹) := by
    calc
      _ = ∏ h : Fin B.card,
            (-eta F n i * P.V g.val) *
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) := by
        simpa [B] using
          (Finset.pow_card_mul_prod (s := Finset.univ)
            (b := -eta F n i * P.V g.val)
            (f := fun h : Fin B.card =>
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)))
      _ = ∏ h : Fin B.card,
            (-eta F n i *
              ((Q.ghostBatchLabels S i g h).val *
                baselinePrime F n (Q.ghostBatchLabels S i g h).val)⁻¹) := by
        apply Finset.prod_congr rfl
        intro h hh
        rw [show (-eta F n i * P.V g.val) *
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) =
            (-eta F n i) *
              (P.V g.val * tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) by ring]
        rw [value_mul_tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) (hV g)]
      _ = ∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹) := by
        exact ResiduePath.ghostBatchLabels_prod (Q := Q) S i g
          (fun p => -eta F n i * (p.val * baselinePrime F n p.val)⁻¹)
  have hstop : ∏ p ∈ T, (-eta F n i) = (-eta F n i) ^ T.card := by
    rw [Finset.prod_const]
  have hhit : ∏ p ∈ R, visitQ F.q n i = visitQ F.q n i ^ R.card := by
    rw [Finset.prod_const]
  have hfactor :
      (∏ p : P.Prime g.val,
        Q.spanGhostFactor S i g p) =
        (∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹)) *
          (∏ p ∈ T, (-eta F n i)) *
          (∏ p ∈ R, visitQ F.q n i) := by
    calc
      _ = ∏ p : P.Prime g.val,
          (if p ∈ B then -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ else 1) *
          (if p ∈ T then -eta F n i else 1) *
          (if p ∈ R then visitQ F.q n i else 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hB : p ∈ B ↔ Q.ghostBirthAt g p (S g p) i := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val => Q.ghostBirthAt g q (S g q) i) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hT : p ∈ T ↔ Q.ghostStopAt g p (S g p) i := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val => Q.ghostStopAt g q (S g q) i) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hR :
            p ∈ R ↔ Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
              ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val =>
              Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
                ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Erdos821.S2Core.ResiduePath.spanGhostFactor, ← hB, ← hT, ← hR]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  calc
    _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
          (∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹)) := by
      rw [hexponent, hterm]
      calc
        _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
              (((B.card.factorial : ℝ)⁻¹ * (B.card.factorial : ℝ)) *
                ((-eta F n i * P.V g.val) ^ B.card *
                  (∏ h : Fin B.card,
                    tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)))) := by
          ring
        _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
              ((-eta F n i * P.V g.val) ^ B.card *
                (∏ h : Fin B.card,
                  tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) := by
          rw [inv_mul_cancel₀ hfact, one_mul]
        _ = _ := by rw [hbirth]
    _ = ∏ p : P.Prime g.val,
          Q.spanGhostFactor S i g p := by
      rw [← hstop, ← hhit, hfactor]
      ring
theorem SpanGhostWeightTask_proof: Erdos821.S2Core.SpanGhostWeightTask := by
  intro F P J m n A Q S hV hS y i
  classical
  have hweight :
      Erdos821.S2Core.ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) =
        ∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) := by
    unfold Erdos821.S2Core.ghostChoiceWeight
    apply Finset.prod_congr rfl
    intro g hg
    simp only [Erdos821.S2Core.ResiduePath.reconstructedGhostChoice,
      Erdos821.S2Core.ResiduePath.stateBefore, div_one, one_pow]; rfl
  calc
    _ = (∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) *
          ((∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S i g).card.factorial) : ℝ) := by
      rw [hweight]
    _ = ∏ g : P.BigGroup,
          (((-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((Erdos821.S2Core.zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) *
            (Q.ghostBirthPrimes S i g).card.factorial) := by
      exact Finset.prod_mul_distrib.symm
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
      apply Finset.prod_congr rfl
      intro g hg
      exact groupGhostWeight_factor F P J m n A Q S hV hS i g
end Erdos821.P3Gw
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
structure Data (K : ℕ) where
  a : Fin K → ℝ
  γ : ℝ
  Hm : ℝ
  Hn : ℝ
  F : ℕ → ℂ
  α : ℕ → ℂ
  β : ℕ → ℂ
namespace Data
variable {K: ℕ} (d: Data K)
def X: ℝ := d.Hm * d.Hn
def mRange: Finset ℕ := Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊
def nRange: Finset ℕ := Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊
def labels (x: ℝ): Finset (Fin K → ℕ) := Fintype.piFinset fun i => band x (d.a i)
def bandMass (x: ℝ): ℝ := ∏ i, harmonicMass (band x (d.a i))
end Data
variable {K: ℕ}
structure Admissible (C CX alo ahi g x : ℝ) (d : Data K) : Prop where
  window : ∀ i, alo ≤ d.a i ∧ d.a i ≤ ahi
  gap : ∀ i j : Fin K, i < j → d.a i + g ≤ d.a j
  γ_ge : Real.log x ^ (-(1 / 100 : ℝ)) ≤ d.γ
  Hm_ge : x ^ d.γ ≤ d.Hm
  Hn_ge : x ^ d.γ ≤ d.Hn
  X_ge : x / CX ≤ d.Hm * d.Hn
  X_le : d.Hm * d.Hn ≤ CX * x
  F_le : ∀ h, ‖d.F h‖ ≤ 1
  F_inv : ∀ i h, ∀ p ∈ band x (d.a i), d.F (p * h) = d.F h
  α_supp : ∀ m, d.α m ≠ 0 →
    d.Hm ≤ m ∧ (m : ℝ) ≤ 2 * d.Hm ∧ IsRough x m ∧ ‖d.α m‖ ≤ Real.log x ^ C
  β_supp : ∀ n, d.β n ≠ 0 →
    d.Hn ≤ n ∧ (n : ℝ) ≤ 2 * d.Hn ∧ IsRough x n ∧ ‖d.β n‖ ≤ Real.log x ^ C
def TwistBound (A₀ B A c₄ x: ℝ) (d: Data K): Prop :=
  ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ A₀ → ∀ (χ : DirichletCharacter ℂ k) (t : ℝ),
    |t| ≤ 2 * (d.Hm * d.Hn) * Real.log x ^ B →
    ‖(d.Hm : ℂ)⁻¹ * ∑ m ∈ Finset.Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊,
        d.α m * χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ c₄ * Real.log x ^ (-A)
def KernelBound (B cG x: ℝ) (d: Data K): Prop :=
  ∀ Δ : ℝ, 1 ≤ |Δ| → |Δ| ≤ 4 * (d.Hm * d.Hn) * Real.log x ^ B + 2 →
    d.Hn⁻¹ * ‖∑ n ∈ Finset.Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊, (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
      cG * (|Δ|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))
def bandCount (x: ℝ) (d: Data K) (n: ℕ): ℕ := ∑ i, primeCount (band x (d.a i)) n
def typeIISum (q x: ℝ) (d: Data K): ℂ :=
  ∑ m ∈ Finset.Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊, ∑ n ∈ Finset.Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊,
    d.α m * d.β n * d.F (m * n - 1) *
      markedWeight Finset.univ q (fun i => band x (d.a i)) (m * n - 1)
def squarePrec (Dstar: ℝ): ℝ := 2 * Dstar + 2
def momentPrec (Dstar C: ℝ): ℝ := squarePrec Dstar + 4 * C + 2
def edgePrec (Dstar C: ℝ): ℝ := momentPrec Dstar C + 4
def arcExp (Dstar C: ℝ): ℝ := edgePrec Dstar C + 1
def bandThreshold (Dstar C: ℝ): ℕ := ⌈200 * (edgePrec Dstar C + 3)⌉₊
theorem one_le_bandThreshold {Dstar C: ℝ} (hD: 0 < Dstar) (hC: 0 < C) :
    1 ≤ bandThreshold Dstar C := by
  unfold bandThreshold edgePrec momentPrec squarePrec
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
def majorPrec (Dstar: ℝ): ℝ := squarePrec Dstar + 1
def meanExp (C: ℝ): ℝ := 4 * C + 4
def freqExp (Dstar C: ℝ): ℝ := majorPrec Dstar + 13 * arcExp Dstar C + meanExp C
def energyExp (Dstar C: ℝ): ℝ :=
  4 * (majorPrec Dstar + 13 * arcExp Dstar C) + 3 * meanExp C + freqExp Dstar C
def isolatedExp (Dstar C: ℝ): ℝ := energyExp Dstar C + 4 * arcExp Dstar C + 4
def sparseExp (Dstar C: ℝ): ℝ := (isolatedExp Dstar C + meanExp C + freqExp Dstar C + 2) / 2
def twistExp (Dstar C: ℝ): ℝ := (isolatedExp Dstar C + 2 * C + 4) / 2
def dyadicBump (y: ℝ): ℝ := smoothTransition (y - 1) - smoothTransition (y / 2 - 1)
def plateau (t: ℝ): ℝ := smoothTransition (5 - |t|)
def arcIntegral (A₀ x Y: ℝ) (n: ℤ): ℂ :=
  ∑ k ∈ Icc 1 ⌊Real.log x ^ A₀⌋₊, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    ∫ θ in (-(2 * Real.log x ^ A₀ / Y))..(2 * Real.log x ^ A₀ / Y),
      Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ))
def majorWeight (A₀ x Y: ℝ) (t a b: ℤ): ℂ :=
  (plateau (t / Y) : ℂ) * arcIntegral A₀ x Y (t - b + a)
open scoped Classical in
def cauchySquare (x: ℝ) (d: Data K) (Y: ℝ): ℂ :=
  ((d.bandMass x)⁻¹ ^ 2 : ℝ) *
    ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
      (dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) *
        ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          if ∃ h, 1 ≤ h ∧ m * n - 1 = (∏ i, p i) * h ∧ r * s - 1 = (∏ i, p' i) * h then
            d.α m * star (d.α r) * d.β n * star (d.β s)
          else 0
def majorSquare (A₀ x: ℝ) (d: Data K) (Y: ℝ): ℂ :=
  ((d.bandMass x)⁻¹ ^ 2 : ℝ) *
    ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
      (dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) *
        ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          d.α m * star (d.α r) * d.β n * star (d.β s) *
            majorWeight A₀ x Y
              ((∏ i, p' i : ℕ) * m * n - (∏ i, p i : ℕ) * r * s) (∏ i, p i : ℕ) (∏ i, p' i : ℕ)
end Erdos408.OneSided
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open Erdos821.Blueprint.Graph
open scoped Classical
namespace Erdos821.P3Core
lemma exp_nat_pow_eq (y: ℝ) (n: ℕ) :
    Real.exp y ^ n = Real.exp ((n : ℝ) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
lemma one_half_pow_eq_exp (n: ℕ) :
    (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
  have hhalf : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  calc
    (1 / 2 : ℝ) ^ n = Real.exp (-Real.log 2) ^ n := by rw [hhalf]
    _ = Real.exp ((n : ℝ) * (-Real.log 2)) := exp_nat_pow_eq (-Real.log 2) n
    _ = Real.exp (-(n : ℝ) * Real.log 2) := by congr 1; ring
lemma stirlingSeq_lower_one (n: ℕ): 1 ≤ Stirling.stirlingSeq (n + 1) := by
  have hlog := Stirling.log_stirlingSeq_bounded_by_constant n
  have hconst : 0 < 1 - (1 : ℝ) / 12 - Real.log 2 / 2 := by
    have hlog2 : Real.log 2 < 1 := by
      have hh := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) ≠ 1 by norm_num)
      norm_num at hh ⊢
      linarith
    nlinarith
  have hlog' : 0 ≤ Real.log (Stirling.stirlingSeq (n + 1)) := by linarith
  have hpos := Stirling.stirlingSeq'_pos n
  have hexp := Real.exp_le_exp.mpr hlog'
  simpa [Real.exp_log hpos] using hexp
lemma factorial_ge_rpow_div_exp (n: ℕ) (hn: 0 < n) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hncast : (0 : ℝ) < n := by exact_mod_cast hn
  have hnge : (1 : ℝ) ≤ n := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hseq : 1 ≤ Stirling.stirlingSeq n := by
    have hseq0 := stirlingSeq_lower_one (n - 1)
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub] at hseq0
    exact hseq0
  unfold Stirling.stirlingSeq at hseq
  have hden : 0 < Real.sqrt (2 * (n : ℝ)) *
      ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfac := (le_div_iff₀ hden).mp hseq
  have hroot : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.one_le_sqrt.mpr
    nlinarith
  have hfac' : Real.sqrt (2 * (n : ℝ)) *
      ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    simpa using hfac
  have hpow0 : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
  calc
    ((n : ℝ) / Real.exp 1) ^ n = 1 * ((n : ℝ) / Real.exp 1) ^ n := by ring
    _ ≤ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n :=
      mul_le_mul_of_nonneg_right hroot hpow0
    _ ≤ (n.factorial : ℝ) := hfac'
lemma factorial_tail_small_of_linear_degree {lambdaTot: ℝ} (hlambda: 0 ≤ lambdaTot)
    (n : ℕ) (hn : 0 < n)
    (hratio : Real.exp 1 * lambdaTot / (n : ℝ) ≤ 1 / 2) :
    lambdaTot ^ n / (n.factorial : ℝ) ≤ (1 / 2) ^ n := by
  have hfac := factorial_ge_rpow_div_exp n hn
  have hden : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hnum : 0 ≤ lambdaTot ^ n := by positivity
  have hncast : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc
    lambdaTot ^ n / (n.factorial : ℝ) ≤
        lambdaTot ^ n / ((n : ℝ) / Real.exp 1) ^ n :=
      div_le_div_of_nonneg_left hnum hden hfac
    _ = (Real.exp 1 * lambdaTot / (n : ℝ)) ^ n := by
      calc
        lambdaTot ^ n / ((n : ℝ) / Real.exp 1) ^ n =
            lambdaTot ^ n / ((n : ℝ) ^ n / (Real.exp 1) ^ n) := by rw [div_pow]
        _ = ((Real.exp 1) ^ n * lambdaTot ^ n) / (n : ℝ) ^ n := by
              field_simp [hncast, he]
        _ = (Real.exp 1 * lambdaTot) ^ n / (n : ℝ) ^ n := by rw [← mul_pow]
        _ = (Real.exp 1 * lambdaTot / (n : ℝ)) ^ n := by rw [div_pow]
    _ ≤ (1 / 2) ^ n := by gcongr
lemma card_biUnion_le_sum_card {α β: Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) :
    (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (Finset.card_union_le (t a) (s.biUnion t)).trans
        (Nat.add_le_add_left ih _)
lemma groupPrime_upper_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) (p : P.GroupPrime) :
    (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
  have hmem : p.val ∈ Finset.univ.biUnion P.primes := by
    simpa [PrimeGroups.allPrimes] using p.property
  rcases Finset.mem_biUnion.mp hmem with ⟨g, hg, hpg⟩
  rcases hP with ⟨_, _, _, _, _, hprime⟩
  have hp := hprime g p.val hpg
  cases hb : P.big g with
  | true =>
      simp [hb] at hp
      exact hp.2
  | false =>
      simp [hb] at hp
      have hbd : F.b ≤ F.d := le_of_lt (lt_trans F.bc F.cd)
      have hpow : (L x) ^ F.b ≤ (L x) ^ F.d :=
        Real.rpow_le_rpow_of_exponent_le hL hbd
      exact hp.2.trans (Real.exp_le_exp.mpr hpow)
lemma visitQ_bounds {F: FixedData} (n: ℕ) (i: Fin (n + 1)) :
    0 ≤ visitQ F.q n i ∧ visitQ F.q n i ≤ 1 := by
  unfold visitQ
  by_cases hi : i.val = 0 ∨ i.val = n
  · rw [ite_eq_left hi]
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr F.q_lt.le⟩
  · rw [ite_eq_right hi]
    exact ⟨F.q_pos.le, F.q_lt.le⟩
end Erdos821.P3Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
