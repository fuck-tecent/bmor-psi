import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExpandedRangeReplay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantArchimedean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotReversal.realPivot {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : ℝ) : ℝ :=
  ((s.leftFrequency : ℝ) * (MovingSlotReversal.naturalProduct value s.rightSlots : ℝ) * XR -
    (s.rightFrequency : ℝ) * (MovingSlotReversal.naturalProduct value s.leftSlots : ℝ) * XL) /
    ((s.rootFrequency : ℝ) * (MovingSlotReversal.naturalProduct value s.compensationSlots : ℝ))

theorem MovingSlotReversal.realPivot_eq {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : ℕ)
    (hs : s.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value s.compensationSlots ≠ 0)
    (h : s.IntegralAt value (XL, XR)) :
    s.realPivot value XL XR = (s.naturalPivot value XL XR : ℝ) := by
  have he := congrArg (fun z : ℤ => (z : ℝ)) h.2
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at he
  unfold realPivot
  apply (div_eq_iff (mul_ne_zero (Int.cast_ne_zero.mpr hs) (Nat.cast_ne_zero.mpr hu))).mpr
  nlinarith only [he]

noncomputable def MovingSlotReversal.pivotPolynomial {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (((s.rootFrequency : ℝ) *
      (MovingSlotReversal.naturalProduct value s.compensationSlots : ℝ))⁻¹) *
    (Polynomial.C ((s.leftFrequency : ℝ) *
        (MovingSlotReversal.naturalProduct value s.rightSlots : ℝ)) * XR -
      Polynomial.C ((s.rightFrequency : ℝ) *
        (MovingSlotReversal.naturalProduct value s.leftSlots : ℝ)) * XL)

theorem MovingSlotReversal.pivotPolynomial_eval {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : Polynomial ℝ) (z : ℝ) :
    (s.pivotPolynomial value XL XR).eval z = s.realPivot value (XL.eval z) (XR.eval z) := by
  simp only [pivotPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    realPivot, div_eq_mul_inv]
  ring

theorem MovingSlotReversal.pivotPolynomial_degree {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : Polynomial ℝ) (d : ℕ)
    (hL : XL.natDegree ≤ d) (hR : XR.natDegree ≤ d) :
    (s.pivotPolynomial value XL XR).natDegree ≤ d := by
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using hR)
  · exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using hL)


def MovingSlotData.leafModuli {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → TreeLeafIndex n → ℕ
  | _, .leaf _ regular, XL, XR, _ => XL * XR * MovingSlotReversal.naturalProduct value regular
  | _, .node s CL CR u left right, XL, XR, i =>
      let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
      match i with
      | .inl i => left.leafModuli value p XL i
      | .inr i => right.leafModuli value p XR i


noncomputable def MovingSlotData.leafPolynomials {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ →
      TreeLeafIndex n → Polynomial ℝ
  | _, .leaf _ regular, XL, XR, _ =>
      XL * XR * Polynomial.C (MovingSlotReversal.naturalProduct value regular : ℝ)
  | _, .node s CL CR u left right, XL, XR, i =>
      let p := (MovingSlotData.step s CL CR u left right false).pivotPolynomial value XL XR
      match i with
      | .inl i => left.leafPolynomials value p XL i
      | .inr i => right.leafPolynomials value p XR i

theorem MovingSlotData.leafPolynomials_degree {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : Polynomial ℝ) (d : ℕ)
    (hL : XL.natDegree ≤ d) (hR : XR.natDegree ≤ d) (i : TreeLeafIndex n) :
    (T.leafPolynomials value XL XR i).natDegree ≤ 2 * d := by
  induction T generalizing XL XR with
  | leaf s regular =>
    apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C, add_zero]
    exact Polynomial.natDegree_mul_le.trans (by omega)
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).pivotPolynomial_degree
      value XL XR d hL hR
    cases i with
    | inl i => exact ihL _ _ hp hL i
    | inr i => exact ihR _ _ hp hR i

theorem MovingSlotReversal.naturalProduct_ne_zero {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (slots : List σ) :
    naturalProduct value slots ≠ 0 := by
  induction slots with
  | nil => simp [naturalProduct]
  | cons i slots ih =>
    simpa only [naturalProduct, List.map_cons, List.prod_cons] using mul_ne_zero (hvalue i) ih


theorem MovingSlotData.leafPolynomials_eval {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (hI : T.Integral value XL XR)
    (L R : Polynomial ℝ) (z : ℝ) (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ))
    (i : TreeLeafIndex n) :
    (T.leafPolynomials value L R i).eval z = (T.leafModuli value XL XR i : ℝ) := by
  induction T generalizing XL XR L R with
  | leaf s regular =>
    simp only [leafPolynomials, leafModuli, Polynomial.eval_mul, Polynomial.eval_C,
      hL, hR, Nat.cast_mul]
  | node s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    have hp : (step.pivotPolynomial value L R).eval z = (step.naturalPivot value XL XR : ℝ) := by
      rw [MovingSlotReversal.pivotPolynomial_eval, hL, hR]
      exact step.realPivot_eq value XL XR hfreq.1
        (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) hI.1
    cases i with
    | inl i => exact ihL hfreq.2.1 _ _ hI.2.1 _ _ hp hL i
    | inr i => exact ihR hfreq.2.2 _ _ hI.2.2 _ _ hp hR i

theorem MovingSlotData.leftGiant_quadratic {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XR : ℝ) (i : TreeLeafIndex n) :
    (T.leafPolynomials value Polynomial.X (Polynomial.C XR) i).natDegree ≤ 2 := by
  simpa only [mul_one] using T.leafPolynomials_degree value Polynomial.X (Polynomial.C XR) 1
    (by simp) (by simp) i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFourierFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

noncomputable def movingFourierLeaf {σ : Type*} (value : σ → ℕ)
    (ψ : ℝ → ℂ) (X : ℝ) (x : MovingSlotState σ) (s : ℤ) : ℂ :=
  normalizedFourierProfile ψ s ((movingSlotModulus value x : ℝ) / X)

noncomputable def movingFourierTree {σ : Type*} (value : σ → ℕ) (ψ : ℝ → ℂ) (X : ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → ℂ
  | _, .leaf s regular, XL, XR =>
      normalizedFourierProfile ψ s
        ((XL * XR * MovingSlotReversal.naturalProduct value regular : ℕ) / X)
  | _, .node s CL CR u left right, XL, XR =>
      let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
      movingFourierTree value ψ X left p XL * star (movingFourierTree value ψ X right p XR)

noncomputable def movingPolynomialFourierTree {σ : Type*}
    (value : σ → ℕ) (ψ : ℝ → ℂ) (X z : ℝ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ → ℂ
  | _, .leaf s regular, L, R =>
      normalizedFourierProfile ψ s
        ((L * R * Polynomial.C (MovingSlotReversal.naturalProduct value regular : ℝ)).eval z / X)
  | _, .node s CL CR u left right, L, R =>
      let p := (MovingSlotData.step s CL CR u left right false).pivotPolynomial value L R
      movingPolynomialFourierTree value ψ X z left p L *
        star (movingPolynomialFourierTree value ψ X z right p R)

theorem movingPolynomialFourierTree_eq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (ψ : ℝ → ℂ) (X z : ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (hfreq : T.Frequencies (· ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR) (L R : Polynomial ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    movingPolynomialFourierTree value ψ X z T L R = movingFourierTree value ψ X T XL XR := by
  induction T generalizing XL XR L R with
  | leaf s regular =>
    simp only [movingPolynomialFourierTree, movingFourierTree, Polynomial.eval_mul,
      Polynomial.eval_C, hL, hR, Nat.cast_mul]
  | node s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    have hp : (step.pivotPolynomial value L R).eval z = (step.naturalPivot value XL XR : ℝ) := by
      rw [MovingSlotReversal.pivotPolynomial_eval, hL, hR]
      exact step.realPivot_eq value XL XR hfreq.1
        (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) hI.1
    exact congrArg₂ (fun a b : ℂ => a * star b)
      (ihL hfreq.2.1 _ _ hI.2.1 _ _ hp hL) (ihR hfreq.2.2 _ _ hI.2.2 _ _ hp hR)


theorem movingSlotWeight_fourier {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (ψ : ℝ → ℂ) (X : ℝ) {n : ℕ}
    (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t) (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => F x s * movingFourierLeaf value ψ X x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t *
        movingFourierTree value ψ X T XL XR := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR with
  | leaf s regular =>
    have hs : s = t := hT
    simp only [recursiveTransferWeight, movingFourierLeaf, movingSlotModulus,
      movingFourierTree, hs]
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
    have hp : historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
        MovingSlotReversal.naturalProduct value u = p := by
      simp only [historyPivot, sys, movingSlotSystem,
        MovingSlotState.leftProduct, MovingSlotState.rightProduct, x,
        ← hT.1, ← hT.2.1.root, ← hT.2.2.root, p,
        MovingSlotReversal.naturalPivot, MovingSlotData.step, movingGiantPivot, Nat.mul_one]
    change recursiveTransferWeight sys _ cutoff (n + 1) x t = _
    simp only [recursiveTransferWeight]
    split_ifs
    · change (cutoff x t.1 _ _ : ℂ) *
          recursiveTransferWeight sys _ cutoff n ⟨n, left, _, XL⟩ t.2.1 *
          star (recursiveTransferWeight sys _ cutoff n ⟨n, right, _, XR⟩ t.2.2) =
        ((cutoff x t.1 _ _ : ℂ) * recursiveTransferWeight sys F cutoff n ⟨n, left, _, XL⟩ t.2.1 *
          star (recursiveTransferWeight sys F cutoff n ⟨n, right, _, XR⟩ t.2.2)) * _
      rw [hp, ihL t.2.1 hT.2.1 p XL, ihR t.2.2 hT.2.2 p XR]
      change _ = _ * (movingFourierTree value ψ X left p XL * star (movingFourierTree value ψ X right p XR))
      simp only [star_mul]
      ring
    · exact (zero_mul _).symm


theorem movingSlotWeight_polynomial_fourier {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (ψ : ℝ → ℂ) (X z : ℝ) {n : ℕ}
    (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : Polynomial ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => F x s * movingFourierLeaf value ψ X x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t *
        movingPolynomialFourierTree value ψ X z T L R := by
  rw [movingSlotWeight_fourier value childBound pivotBound F extra ψ X T t hT XL XR]
  by_cases hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t = 0
  · rw [hw, zero_mul, zero_mul]
  · have hi := movingSlotWeight_nonzero_integral value childBound pivotBound F extra T t hT XL XR hw
    rw [movingPolynomialFourierTree_eq value hvalue ψ X z T hfreq XL XR hi L R hL hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFourierPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate SchwartzMap

noncomputable def movingLeafIndexEquiv (n : ℕ) : TreeLeafIndex n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (card_treeLeafIndex n)

def MovingSlotData.leafFrequencies {σ : Type*} :
    {n : ℕ} → MovingSlotData σ n → TreeLeafIndex n → ℤ
  | _, .leaf s _, _ => s
  | _, .node _ _ _ _ left _right, .inl i => left.leafFrequencies i
  | _, .node _ _ _ _ _left right, .inr i => right.leafFrequencies i

theorem movingPolynomialFourierTree_product {σ : Type*}
    (value : σ → ℕ) (ψ : ℝ → ℂ) (X z : ℝ) {n : ℕ} (T : MovingSlotData σ n)
    (L R : Polynomial ℝ) (b : Bool) :
    (∏ i : TreeLeafIndex n,
      if treeLeafTupleEquiv Bool n (transferConjugations n b) i then
        conj (normalizedFourierProfile ψ (T.leafFrequencies i)
          ((T.leafPolynomials value L R i).eval z / X))
      else normalizedFourierProfile ψ (T.leafFrequencies i)
          ((T.leafPolynomials value L R i).eval z / X)) =
      if b then conj (movingPolynomialFourierTree value ψ X z T L R)
      else movingPolynomialFourierTree value ψ X z T L R := by
  induction T generalizing L R b with
  | leaf s regular =>
    change (∏ _ : Unit, if b then conj _ else _) = _
    simp only [Fintype.prod_unique]
    rfl
  | @node n s CL CR u left right ihL ihR =>
    change (∏ i : TreeLeafIndex n ⊕ TreeLeafIndex n, _) = _
    rw [Fintype.prod_sum_type]
    change (∏ i : TreeLeafIndex n, if treeLeafTupleEquiv Bool n (transferConjugations n b) i
        then conj _ else _) *
      (∏ i : TreeLeafIndex n, if treeLeafTupleEquiv Bool n (transferConjugations n (!b)) i
        then conj _ else _) = _
    simp only [MovingSlotData.leafFrequencies, MovingSlotData.leafPolynomials]
    rw [ihL, ihR]
    cases b
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      change star _ * _ = star (_ * star _)
      rw [star_mul, star_star]
      exact mul_comm _ _

noncomputable def movingLeafNormalizedPolynomial {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X : ℝ) (i : TreeLeafIndex n) : Polynomial ℝ :=
  Polynomial.C X⁻¹ * T.leafPolynomials value L R i

theorem movingLeafNormalizedPolynomial_eval {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X z : ℝ) (i : TreeLeafIndex n) :
    (movingLeafNormalizedPolynomial value T L R X i).eval z =
      (T.leafPolynomials value L R i).eval z / X := by
  simp only [movingLeafNormalizedPolynomial, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]
  ring


noncomputable def movingFourierPolynomialFactors {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) : Fin (2 ^ n) → ClippedPolynomialFactor :=
  fun j =>
    let i := (movingLeafIndexEquiv n).symm j
    let f := fourierPolynomialFactor (movingLeafNormalizedPolynomial value T L R X i)
      ψ (T.leafFrequencies i) lo hi hlo hhi
    if treeLeafTupleEquiv Bool n (transferConjugations n false) i then f.conjugate else f

theorem movingFourierPolynomialFactors_value {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (z : ℝ)
    (hrange : ∀ i, (T.leafPolynomials value L R i).eval z / X ∈ Set.Icc lo hi) :
    smoothPolynomialWeight (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) z =
      movingPolynomialFourierTree value ψ X z T L R := by
  rw [smoothPolynomialWeight]
  have he := (movingLeafIndexEquiv n).prod_comp
    (fun j => (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi j).value z)
  rw [← he]
  have ht (i : TreeLeafIndex n) :
      (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi
        (movingLeafIndexEquiv n i)).value z =
      if treeLeafTupleEquiv Bool n (transferConjugations n false) i then
        conj (normalizedFourierProfile ψ (T.leafFrequencies i)
          ((T.leafPolynomials value L R i).eval z / X))
      else normalizedFourierProfile ψ (T.leafFrequencies i)
          ((T.leafPolynomials value L R i).eval z / X) := by
    simp only [movingFourierPolynomialFactors, Equiv.symm_apply_apply]
    have hv := ClippedPolynomialFactor.value_of_mem
      (fourierPolynomialFactor (movingLeafNormalizedPolynomial value T L R X i)
        ψ (T.leafFrequencies i) lo hi hlo hhi) z
      (by simpa only [fourierPolynomialFactor, movingLeafNormalizedPolynomial_eval] using hrange i)
    have hv' : (fourierPolynomialFactor (movingLeafNormalizedPolynomial value T L R X i)
        ψ (T.leafFrequencies i) lo hi hlo hhi).value z =
        normalizedFourierProfile ψ (T.leafFrequencies i)
          ((T.leafPolynomials value L R i).eval z / X) := by
      rw [hv]
      exact congrArg (normalizedFourierProfile ψ (T.leafFrequencies i))
        (movingLeafNormalizedPolynomial_eval value T L R X z i)
    split_ifs
    · rw [ClippedPolynomialFactor.conjugate_value]
      exact congrArg conj hv'
    · exact hv'
  simp_rw [ht]
  exact movingPolynomialFourierTree_product value ψ X z T L R false

theorem movingFourierPolynomialFactors_degree {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1) (j : Fin (2 ^ n)) :
    (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi j).polynomial.natDegree ≤ 2 := by
  have hp := T.leafPolynomials_degree value L R 1 hL hR ((movingLeafIndexEquiv n).symm j)
  have hn : (movingLeafNormalizedPolynomial value T L R X
      ((movingLeafIndexEquiv n).symm j)).natDegree ≤ 2 := by
    apply Polynomial.natDegree_mul_le.trans
    simpa only [Polynomial.natDegree_C, zero_add, mul_one] using hp
  dsimp only [movingFourierPolynomialFactors]
  split_ifs <;> exact hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFourierVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem MovingSlotData.leafFrequencies_bound {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (V : ℝ) (h : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (i : TreeLeafIndex n) : |(T.leafFrequencies i : ℝ)| ≤ V := by
  induction T with
  | leaf s regular => exact h
  | node s CL CR u left right ihL ihR =>
    cases i with
    | inl i => exact ihL h.2.1 i
    | inr i => exact ihR h.2.2 i

noncomputable def movingFourierVariationBudget (ψ : 𝓢(ℝ, ℂ))
    (V lo hi : ℝ) (n : ℕ) : ℝ :=
  (2 * SchwartzMap.seminorm ℝ 0 0 ψ +
    (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ * V) * (hi - lo)) ^ (2 ^ n)

theorem movingFourierPolynomialFactors_budget {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) :
    smoothPolynomialBudget (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) ≤
      movingFourierVariationBudget ψ V lo hi n := by
  unfold smoothPolynomialBudget movingFourierVariationBudget
  calc
    _ ≤ ∏ _j : Fin (2 ^ n),
        (2 * SchwartzMap.seminorm ℝ 0 0 ψ +
          (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ * V) * (hi - lo)) := by
      apply Finset.prod_le_prod₀
      · intro j _
        let f := movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi j
        exact add_nonneg (mul_nonneg (by norm_num) f.bound_nonneg)
          (mul_nonneg f.lip_nonneg (sub_nonneg.mpr f.lo_le_hi))
      · intro j _
        have hv := T.leafFrequencies_bound V hV ((movingLeafIndexEquiv n).symm j)
        have hd := mul_le_mul_of_nonneg_left hv (schwartz_profile_lip_nonneg ψ)
        have he := mul_le_mul_of_nonneg_right (add_le_add (le_rfl : SchwartzMap.seminorm ℝ 0 0 ψ ≤ SchwartzMap.seminorm ℝ 0 0 ψ) hd)
          (sub_nonneg.mpr hhi)
        dsimp only [movingFourierPolynomialFactors]
        split_ifs <;> exact add_le_add le_rfl he
    _ = _ := by simp


theorem movingFourierPolynomialFactors_variation {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) :
    ∃ S : Finset ℝ, S.card ≤ 2 ^ n ∧
      ∀ (u : ℕ → ℝ), Monotone u → ∀ N : ℕ,
        rootCellCode S (u 0) = rootCellCode S (u (N - 1)) →
        discreteVariation (fun j => smoothPolynomialWeight
          (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) (u j)) N ≤
            movingFourierVariationBudget ψ V lo hi n := by
  let F := movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi
  let S := polynomialRootCuts (fun i => (F i).polynomial.derivative)
  have hdeg (i : Fin (2 ^ n)) : (F i).polynomial.derivative.natDegree ≤ 1 := by
    have h := movingFourierPolynomialFactors_degree value T L R ψ X lo hi hlo hhi hL hR i
    change (F i).polynomial.natDegree ≤ 2 at h
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)
  refine ⟨S, ?_, ?_⟩
  · apply (polynomialRootCuts_card _).trans
    calc
      _ ≤ ∑ _i : Fin (2 ^ n), 1 := Finset.sum_le_sum (fun i _ => hdeg i)
      _ = 2 ^ n := by simp
  · intro u hu N hcode
    apply (smoothPolynomialWeight_variation F S _ u hu N hcode).trans
      (movingFourierPolynomialFactors_budget value T L R ψ X lo hi V hlo hhi hV)
    intro i r hr
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFourierSupported.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap


theorem movingSlotWeight_leaf_support {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (P : ℕ → ℤ → Prop)
    (hF : ∀ x s, F x s ≠ 0 → P (movingSlotModulus value x) s)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t ≠ 0) :
    ∀ i, P (T.leafModuli value XL XR i) (T.leafFrequencies i) := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR with
  | leaf s regular =>
    intro i
    have hs : s = t := hT
    subst s
    exact hF ⟨0, .leaf t regular, XL, XR⟩ t hw
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
    have hp : historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
        MovingSlotReversal.naturalProduct value u = p := by
      simp only [historyPivot, sys, movingSlotSystem, MovingSlotState.leftProduct,
        MovingSlotState.rightProduct, x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root, p,
        MovingSlotReversal.naturalPivot, MovingSlotData.step, movingGiantPivot, Nat.mul_one]
    have hvalid := recursiveTransferWeight_nonzero_valid sys F cutoff (n + 1) x t hw
    obtain ⟨Q, hQ, _, _⟩ := hvalid
    have hnode := recursiveTransferWeight_node sys F cutoff n x t Q hQ
    have hQp : Q / MovingSlotReversal.naturalProduct value u = p := by
      rw [← hQ.historyPivot_eq]
      exact hp
    have hL : recursiveTransferWeight sys F cutoff n ⟨n, left, p, XL⟩ t.2.1 ≠ 0 := by
      intro hz
      apply hw
      rw [hnode]
      change (cutoff x t.1 _ _ : ℂ) *
        recursiveTransferWeight sys F cutoff n ⟨n, left, Q / _, XL⟩ t.2.1 * _ = 0
      rw [hQp, hz, mul_zero, zero_mul]
    have hR : recursiveTransferWeight sys F cutoff n ⟨n, right, p, XR⟩ t.2.2 ≠ 0 := by
      intro hz
      apply hw
      rw [hnode]
      change _ * star (recursiveTransferWeight sys F cutoff n ⟨n, right, Q / _, XR⟩ t.2.2) = 0
      rw [hQp, hz, star_zero, mul_zero]
    intro i
    cases i with
    | inl i => exact ihL t.2.1 hT.2.1 p XL hL i
    | inr i => exact ihR t.2.2 hT.2.2 p XR hR i

noncomputable def movingWindowLeaf {σ : Type*} (value : σ → ℕ)
    (X lo hi : ℝ) (F : MovingSlotState σ → ℤ → ℂ) (x : MovingSlotState σ) (s : ℤ) : ℂ :=
  if (movingSlotModulus value x : ℝ) / X ∈ Set.Icc lo hi then F x s else 0


theorem moving_windowed_fourier_polynomial {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : Polynomial ℝ) (z : ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => movingWindowLeaf value X lo hi F x s * movingFourierLeaf value ψ X x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
        n ⟨n, T, XL, XR⟩ t *
        smoothPolynomialWeight (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) z := by
  rw [movingSlotWeight_polynomial_fourier value hvalue childBound pivotBound
    (movingWindowLeaf value X lo hi F) extra ψ X z T t hT hfreq XL XR L R hL hR]
  by_cases hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
      (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
      n ⟨n, T, XL, XR⟩ t = 0
  · rw [hw, zero_mul, zero_mul]
  · have hI := movingSlotWeight_nonzero_integral value childBound pivotBound
      (movingWindowLeaf value X lo hi F) extra T t hT XL XR hw
    have hr := movingSlotWeight_leaf_support value childBound pivotBound
      (movingWindowLeaf value X lo hi F) extra (fun M _ => (M : ℝ) / X ∈ Set.Icc lo hi)
      (fun x s hx => by
        by_contra hn
        exact hx (by simp only [movingWindowLeaf, ite_eq_right hn])) T t hT XL XR hw
    rw [movingFourierPolynomialFactors_value value T L R ψ X lo hi hlo hhi z]
    intro i
    rw [T.leafPolynomials_eval value hvalue hfreq XL XR hI L R z hL hR i]
    exact hr i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNodeGuards.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def movingNodeWord (childBound pivotBound : ℕ) : WordTransferNode Bool where
  target := false
  left := [false]
  right := [true]
  childBound := childBound
  pivotBound := pivotBound


noncomputable def movingNodeGuard (CL CR : ℕ) (s v w : ℤ) (hs : s ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) : WordTransferGuard Bool :=
  wordTransferGuard (movingNodeWord childBound pivotBound) s v w hs
    (fun b => if b then .product R (.external CR) else .product L (.external CL))


theorem movingNodeGuard_iff {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (s : ℤ) (CL CR u : List σ)
    (left right : MovingSlotData σ n) (hs : s ≠ 0) (XL XR : ℕ)
    (L R : HistoryFormula Bool) (a : Bool → ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ)) :
    (movingNodeGuard (MovingSlotReversal.naturalProduct value CL)
      (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hs
      (childBound (n + 1)) (pivotBound (n + 1)) L R).ValidAt a ↔
    ∃ P, ValidTransferNode (movingSlotSystem value childBound pivotBound)
      ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency P := by
  let d := movingNodeWord (childBound (n + 1)) (pivotBound (n + 1))
  let env : Bool → HistoryFormula Bool := fun b =>
    if b then .product R (.external (MovingSlotReversal.naturalProduct value CR))
    else .product L (.external (MovingSlotReversal.naturalProduct value CL))
  let x : Bool → ℕ := fun b => if b then XR * MovingSlotReversal.naturalProduct value CR
    else XL * MovingSlotReversal.naturalProduct value CL
  have henv (b : Bool) : (env b).value (fun j => (a j : ℚ)) = (x b : ℚ) := by
    cases b <;> simp only [env, x, Bool.false_eq_true, ite_false, ite_true,
      HistoryFormula.value_product, HistoryFormula.value_external, hL, hR,
      Nat.cast_mul, Int.cast_natCast]
  have hh := wordTransferGuard_iff d (.leaf []) (.leaf []) s left.frequency right.frequency hs env a x henv
  change (wordTransferGuard d s left.frequency right.frequency hs env).ValidAt a ↔ _
  rw [hh]
  apply exists_congr
  intro P
  have hpL : wordTransferLeft ((WordTransferTemplate.node d (.leaf []) (.leaf [])).state x) =
      XL * MovingSlotReversal.naturalProduct value CL := by simp [wordTransferLeft, WordTransferTemplate.state, d, movingNodeWord, x]
  have hpR : wordTransferRight ((WordTransferTemplate.node d (.leaf []) (.leaf [])).state x) =
      XR * MovingSlotReversal.naturalProduct value CR := by simp [wordTransferRight, WordTransferTemplate.state, d, movingNodeWord, x]
  constructor <;> intro h
  · exact ⟨h.root_ne_zero, by simpa only [wordTransferSystem, hpR, movingSlotSystem, MovingSlotState.rightProduct] using h.root_unit,
      by simpa only [wordTransferSystem, hpL, hpR, movingSlotSystem, MovingSlotState.leftProduct, MovingSlotState.rightProduct] using h.relation,
      h.pivot_pos, h.pivot_bound, h.left_bound, h.right_bound,
      by simpa only [wordTransferSystem, hpR, movingSlotSystem, MovingSlotState.rightProduct, wordTransferPivotBound, wordTransferChildBound, WordTransferTemplate.state, d, movingNodeWord, wordTransferRight, x, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.true_eq, ite_true, Nat.mul_one] using h.range_gap, h.pivot_unit⟩
  · exact ⟨h.root_ne_zero, by simpa only [wordTransferSystem, hpR, movingSlotSystem, MovingSlotState.rightProduct] using h.root_unit,
      by simpa only [wordTransferSystem, hpL, hpR, movingSlotSystem, MovingSlotState.leftProduct, MovingSlotState.rightProduct] using h.relation,
      h.pivot_pos, h.pivot_bound, h.left_bound, h.right_bound,
      by simpa only [wordTransferSystem, hpR, movingSlotSystem, MovingSlotState.rightProduct, wordTransferPivotBound, wordTransferChildBound, WordTransferTemplate.state, d, movingNodeWord, wordTransferRight, x, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.true_eq, ite_true, Nat.mul_one] using h.range_gap, h.pivot_unit⟩


theorem movingNodeGuard_polynomials {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (s : ℤ) (CL CR u : List σ)
    (left right : MovingSlotData σ n) (hs : s ≠ 0) (XL XR : ℕ)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (coord : Bool) (z : ℤ)
    (hL : L.value (fun b => (Function.update a coord z b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (Function.update a coord z b : ℚ)) = (XR : ℚ)) :
    let g := movingNodeGuard (MovingSlotReversal.naturalProduct value CL)
      (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hs
      (childBound (n + 1)) (pivotBound (n + 1)) L R
    (g.residueAt (Function.update a coord z) ∧ g.frequencyBounds ∧
      ∀ j, 0 ≤ (g.polynomials a coord j).eval (z : ℝ)) ↔
    ∃ P, ValidTransferNode (movingSlotSystem value childBound pivotBound)
      ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency P := by
  let g := movingNodeGuard (MovingSlotReversal.naturalProduct value CL)
    (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hs
    (childBound (n + 1)) (pivotBound (n + 1)) L R
  have hh := movingNodeGuard_iff value childBound pivotBound s CL CR u left right hs XL XR L R
    (Function.update a coord z) hL hR
  have hp := (g.validAt_polynomials a coord z).symm
  have hu : @Function.update Bool (fun _ => ℤ) instDecidableEqBool a coord z =
      @Function.update Bool (fun _ => ℤ) (fun x y => Classical.propDecidable (x = y)) a coord z := by
    funext b
    by_cases hb : b = coord <;> simp [Function.update, hb]
  rw [← hu] at hp
  exact hp.trans hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantFormulas.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotReversal.giantFormula {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) : HistoryFormula Bool :=
  .solve (.product L (.external (MovingSlotReversal.naturalProduct value step.leftSlots)))
    (.product R (.external (MovingSlotReversal.naturalProduct value step.rightSlots)))
    step.leftFrequency step.rightFrequency
    (step.rootFrequency * (MovingSlotReversal.naturalProduct value step.compensationSlots : ℤ))
    (mul_ne_zero hs (Int.natCast_ne_zero.mpr hu))


theorem MovingSlotReversal.giantFormula_value {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (XL XR : ℕ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ))
    (hI : step.IntegralAt value (XL, XR)) :
    (step.giantFormula value hs hu L R).value (fun b => (a b : ℚ)) =
      (step.naturalPivot value XL XR : ℚ) := by
  have he := congrArg (fun z : ℤ => (z : ℚ)) hI.2
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at he
  simp only [giantFormula, HistoryFormula.value_solve, HistoryFormula.value_product,
    HistoryFormula.value_external, hL, hR, Int.cast_mul, Int.cast_natCast]
  apply (div_eq_iff (mul_ne_zero (Int.cast_ne_zero.mpr hs) (Nat.cast_ne_zero.mpr hu))).mpr
  nlinarith only [he]

theorem MovingSlotReversal.giantFormula_integral {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (XL XR : ℕ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ))
    (hI : step.IntegralAt value (XL, XR)) :
    (step.giantFormula value hs hu L R).IntegralAt a := by
  refine ⟨(step.naturalPivot value XL XR : ℤ), ?_⟩
  simpa only [Int.cast_natCast] using step.giantFormula_value value hs hu L R a XL XR hL hR hI


theorem rational_nat_div_integral_iff (P u : ℕ) (hu : u ≠ 0) :
    (∃ z : ℤ, (P : ℚ) / u = (z : ℚ)) ↔ u ∣ P := by
  constructor
  · rintro ⟨z, hz⟩
    have he := (div_eq_iff (Nat.cast_ne_zero.mpr hu)).mp hz
    have hi : (P : ℤ) = z * (u : ℤ) := by exact_mod_cast he
    have hd : (u : ℤ) ∣ (P : ℤ) := ⟨z, by simpa only [mul_comm] using hi⟩
    exact Int.natCast_dvd_natCast.mp hd
  · rintro ⟨z, rfl⟩
    refine ⟨(z : ℤ), ?_⟩
    simp only [Nat.cast_mul, Int.cast_natCast]
    exact mul_div_cancel_left₀ (z : ℚ) (Nat.cast_ne_zero.mpr hu)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFormulaNodes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

structure MovingFormulaNode where
  guard : WordTransferGuard Bool
  newGiant : HistoryFormula Bool

noncomputable def MovingSlotData.formulaNodes {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) :
    {n : ℕ} → (T : MovingSlotData σ n) → T.Frequencies (· ≠ 0) →
      HistoryFormula Bool → HistoryFormula Bool → List MovingFormulaNode
  | _, .leaf _ _, _, _, _ => []
  | n + 1, .node s CL CR u left right, hf, L, R =>
      let step := MovingSlotData.step s CL CR u left right false
      let P := step.giantFormula value hf.1
        (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) L R
      { guard := movingNodeGuard (MovingSlotReversal.naturalProduct value CL)
          (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hf.1
          (childBound (n + 1)) (pivotBound (n + 1)) L R
        newGiant := P } ::
        (left.formulaNodes value hvalue childBound pivotBound hf.2.1 P L ++
          right.formulaNodes value hvalue childBound pivotBound hf.2.2 P R)

theorem MovingSlotData.formulaNodes_length {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (L R : HistoryFormula Bool) :
    (T.formulaNodes value hvalue childBound pivotBound hf L R).length = 2 ^ n - 1 := by
  induction T generalizing L R with
  | leaf s regular => rfl
  | @node n s CL CR u left right ihL ihR =>
    simp only [formulaNodes, List.length_cons, List.length_append, ihL, ihR, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega


theorem movingSlotWeight_formulaNodes {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : HistoryFormula Bool) (a : Bool → ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ))
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t ≠ 0) :
    ∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R,
      f.guard.ValidAt a ∧ f.newGiant.IntegralAt a := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR L R with
  | leaf s regular => simp [MovingSlotData.formulaNodes]
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    let step := MovingSlotData.step s CL CR u left right false
    let p := step.naturalPivot value XL XR
    let G := step.giantFormula value hf.1
      (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) L R
    have hI := movingSlotWeight_nonzero_integral value childBound pivotBound F extra
      (.node s CL CR u left right) t hT XL XR hw
    have hG : G.value (fun b => (a b : ℚ)) = (p : ℚ) :=
      step.giantFormula_value value hf.1 (MovingSlotReversal.naturalProduct_ne_zero value hvalue u)
        L R a XL XR hL hR hI.1
    have hGI : G.IntegralAt a := ⟨(p : ℤ), by simpa only [Int.cast_natCast] using hG⟩
    obtain ⟨Q, hQ, _, _⟩ := recursiveTransferWeight_nonzero_valid sys F cutoff (n + 1) x t hw
    have hQ' : ValidTransferNode sys x s left.frequency right.frequency Q := by
      simpa only [← hT.1, ← hT.2.1.root, ← hT.2.2.root] using hQ
    have hg := (movingNodeGuard_iff value childBound pivotBound s CL CR u left right hf.1
      XL XR L R a hL hR).mpr ⟨Q, hQ'⟩
    have hQp : Q / MovingSlotReversal.naturalProduct value u = p := by
      rw [← hQ.historyPivot_eq]
      simp only [historyPivot, sys, movingSlotSystem, MovingSlotState.leftProduct,
        MovingSlotState.rightProduct, x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root,
        p, step, MovingSlotReversal.naturalPivot, MovingSlotData.step, movingGiantPivot, Nat.mul_one]
    have hnode := recursiveTransferWeight_node sys F cutoff n x t Q hQ
    have hnL : recursiveTransferWeight sys F cutoff n ⟨n, left, p, XL⟩ t.2.1 ≠ 0 := by
      intro hz
      apply hw
      rw [hnode]
      change (cutoff x t.1 _ _ : ℂ) * recursiveTransferWeight sys F cutoff n
        ⟨n, left, Q / _, XL⟩ t.2.1 * _ = 0
      rw [hQp, hz, mul_zero, zero_mul]
    have hnR : recursiveTransferWeight sys F cutoff n ⟨n, right, p, XR⟩ t.2.2 ≠ 0 := by
      intro hz
      apply hw
      rw [hnode]
      change _ * star (recursiveTransferWeight sys F cutoff n ⟨n, right, Q / _, XR⟩ t.2.2) = 0
      rw [hQp, hz, star_zero, mul_zero]
    have hl := ihL t.2.1 hT.2.1 hf.2.1 p XL G L hG hL hnL
    have hr := ihR t.2.2 hT.2.2 hf.2.2 p XR G R hG hR hnR
    intro f hmem
    rcases List.mem_cons.mp hmem with h | h
    · subst f
      exact ⟨hg, hGI⟩
    · rcases List.mem_append.mp h with h | h
      · exact hl f h
      · exact hr f h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingArithmeticSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem MovingSlotReversal.giantFormula_of_composite {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (XL XR Q : ℕ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ))
    (hQ : step.leftFrequency * ((XR * MovingSlotReversal.naturalProduct value step.rightSlots : ℕ) : ℤ) -
      step.rightFrequency * ((XL * MovingSlotReversal.naturalProduct value step.leftSlots : ℕ) : ℤ) =
        step.rootFrequency * (Q : ℤ)) :
    (step.giantFormula value hs hu L R).value (fun b => (a b : ℚ)) =
      (Q : ℚ) / MovingSlotReversal.naturalProduct value step.compensationSlots := by
  have he := congrArg (fun z : ℤ => (z : ℚ)) hQ
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at he
  simp only [giantFormula, HistoryFormula.value_solve, HistoryFormula.value_product,
    HistoryFormula.value_external, hL, hR, Int.cast_mul, Int.cast_natCast]
  rw [he]
  field_simp


def MovingSlotData.ArithmeticSupport {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → Prop
  | _, .leaf _ _, _, _ => True
  | n + 1, .node s CL CR u left right, XL, XR =>
      ∃ Q : ℕ, ValidTransferNode (movingSlotSystem value childBound pivotBound)
          ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency Q ∧
        MovingSlotReversal.naturalProduct value u ∣ Q ∧
        left.ArithmeticSupport value childBound pivotBound (Q / MovingSlotReversal.naturalProduct value u) XL ∧
        right.ArithmeticSupport value childBound pivotBound (Q / MovingSlotReversal.naturalProduct value u) XR


theorem MovingSlotData.formulaNodes_iff {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ)
    (L R : HistoryFormula Bool) (a : Bool → ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (XL : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (XR : ℚ)) :
    (∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R,
      f.guard.ValidAt a ∧ f.newGiant.IntegralAt a) ↔
      T.ArithmeticSupport value childBound pivotBound XL XR := by
  induction T generalizing XL XR L R with
  | leaf s regular => simp [formulaNodes, ArithmeticSupport]
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    let U := MovingSlotReversal.naturalProduct value u
    have hU : U ≠ 0 := MovingSlotReversal.naturalProduct_ne_zero value hvalue u
    let G := step.giantFormula value hf.1 hU L R
    let g := movingNodeGuard (MovingSlotReversal.naturalProduct value CL)
      (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hf.1
      (childBound (n + 1)) (pivotBound (n + 1)) L R
    have hg := movingNodeGuard_iff value childBound pivotBound s CL CR u left right hf.1 XL XR L R a hL hR
    have hformula (Q : ℕ)
        (hQ : ValidTransferNode (movingSlotSystem value childBound pivotBound)
          ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency Q) :
        G.value (fun b => (a b : ℚ)) = (Q : ℚ) / U := by
      apply step.giantFormula_of_composite value hf.1 hU L R a XL XR Q hL hR
      exact hQ.relation
    have hGint (Q : ℕ)
        (hQ : ValidTransferNode (movingSlotSystem value childBound pivotBound)
          ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency Q) :
        G.IntegralAt a ↔ U ∣ Q := by
      simp only [HistoryFormula.IntegralAt, hformula Q hQ]
      exact rational_nat_div_integral_iff Q U hU
    have hGvalue (Q : ℕ)
        (hQ : ValidTransferNode (movingSlotSystem value childBound pivotBound)
          ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency Q)
        (hdiv : U ∣ Q) : G.value (fun b => (a b : ℚ)) = (Q / U : ℕ) := by
      rw [hformula Q hQ]
      calc
        (Q : ℚ) / U = ((U * (Q / U) : ℕ) : ℚ) / U :=
          congrArg (fun z : ℕ => (z : ℚ) / U) (Nat.mul_div_cancel' hdiv).symm
        _ = _ := by
          rw [Nat.cast_mul]
          exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hU)
    change (∀ f ∈ ({ guard := g, newGiant := G } ::
      (left.formulaNodes value hvalue childBound pivotBound hf.2.1 G L ++
        right.formulaNodes value hvalue childBound pivotBound hf.2.2 G R) : List MovingFormulaNode),
      f.guard.ValidAt a ∧ f.newGiant.IntegralAt a) ↔ _
    constructor
    · intro hall
      have hroot := hall ⟨g, G⟩ (by simp)
      obtain ⟨Q, hQ⟩ := hg.mp hroot.1
      have hd := (hGint Q hQ).mp hroot.2
      have hv := hGvalue Q hQ hd
      refine ⟨Q, hQ, hd, ?_, ?_⟩
      · apply (ihL hf.2.1 (Q / U) XL G L hv hL).mp
        intro f hmem
        exact hall f (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))
      · apply (ihR hf.2.2 (Q / U) XR G R hv hR).mp
        intro f hmem
        exact hall f (List.mem_cons_of_mem _ (List.mem_append_right _ hmem))
    · rintro ⟨Q, hQ, hd, hl, hr⟩
      have hv := hGvalue Q hQ hd
      have hleft := (ihL hf.2.1 (Q / U) XL G L hv hL).mpr hl
      have hright := (ihR hf.2.2 (Q / U) XR G R hv hR).mpr hr
      intro f hmem
      rcases List.mem_cons.mp hmem with h | h
      · subst f
        exact ⟨hg.mpr ⟨Q, hQ⟩, (hGint Q hQ).mpr hd⟩
      · rcases List.mem_append.mp h with h | h
        · exact hleft f h
        · exact hright f h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingResidueTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def MovingFormulaNode.testFormulas (f : MovingFormulaNode) : Fin 3 → HistoryFormula Bool :=
  ![f.guard.pivot, f.guard.rightProduct, f.newGiant]

def MovingFormulaNode.testModuli (f : MovingFormulaNode) : Fin 3 → ℕ :=
  ![f.guard.right.natAbs, f.guard.root.natAbs, 1]

noncomputable def MovingFormulaNode.residueTests (f : MovingFormulaNode) (a : Bool → ℤ) : Prop :=
  ∀ j, smallDivisionTest
    (MvPolynomial.eval₂Hom (RingHom.id ℤ) a (f.testFormulas j).cleared.numerator)
    (f.testFormulas j).cleared.denominator (f.testModuli j)

theorem formula_integral_small_test (F : HistoryFormula Bool) (a : Bool → ℤ) :
    F.IntegralAt a ↔ smallDivisionTest
      (MvPolynomial.eval₂Hom (RingHom.id ℤ) a F.cleared.numerator) F.cleared.denominator 1 := by
  rw [F.integralAt_iff]
  have hu (z : ℤ) : IsUnit (z : ZMod 1) := by
    rw [Subsingleton.elim (z : ZMod 1) 1]
    exact isUnit_one
  simp only [smallDivisionTest, hu, and_true]

theorem MovingFormulaNode.residueTests_iff (f : MovingFormulaNode) (a : Bool → ℤ) :
    f.residueTests a ↔ f.guard.residueAt a ∧ f.newGiant.IntegralAt a := by
  simp only [residueTests, testFormulas, testModuli, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    Fin.forall_fin_zero, and_true, WordTransferGuard.residueAt, ← formula_integral_small_test,
    and_assoc]


noncomputable def MovingFormulaNode.residuePeriod (f : MovingFormulaNode) : ℕ :=
  ∏ j : Fin 3, (f.testFormulas j).cleared.denominator.natAbs * f.testModuli j

theorem MovingFormulaNode.residuePeriod_pos (f : MovingFormulaNode)
    (hw : f.guard.right ≠ 0) (hs : f.guard.root ≠ 0) : 0 < f.residuePeriod := by
  apply Finset.prod_pos
  intro j _
  apply Nat.mul_pos (Int.natAbs_pos.mpr (f.testFormulas j).cleared.denominator_ne_zero)
  fin_cases j
  · exact Int.natAbs_pos.mpr hw
  · exact Int.natAbs_pos.mpr hs
  · exact Nat.zero_lt_one

theorem MovingFormulaNode.test_period_dvd (f : MovingFormulaNode) (j : Fin 3) :
    (f.testFormulas j).cleared.denominator * (f.testModuli j : ℤ) ∣ (f.residuePeriod : ℤ) := by
  apply Int.dvd_natCast.mpr
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact Finset.dvd_prod_of_mem (fun j : Fin 3 =>
    (f.testFormulas j).cleared.denominator.natAbs * f.testModuli j) (Finset.mem_univ j)

theorem MovingFormulaNode.residueTests_modEq (f : MovingFormulaNode)
    (a b : Bool → ℤ) (h : ∀ i, a i ≡ b i [ZMOD f.residuePeriod]) :
    f.residueTests a ↔ f.residueTests b := by
  apply forall_congr'
  intro j
  exact cleared_history_test_residue_invariant (f.testFormulas j).cleared.numerator
    a b f.residuePeriod (f.testFormulas j).cleared.denominator (f.testModuli j)
    (f.testFormulas j).cleared.denominator_ne_zero (f.test_period_dvd j) h

noncomputable def movingGiantUpdate (a : Bool → ℤ) (coord : Bool) (z : ℤ) : Bool → ℤ :=
  @Function.update Bool (fun _ => ℤ) (fun x y => Classical.propDecidable (x = y)) a coord z


theorem MovingFormulaNode.holds_polynomials (f : MovingFormulaNode)
    (a : Bool → ℤ) (coord : Bool) (z : ℤ) :
    (f.guard.ValidAt (movingGiantUpdate a coord z) ∧ f.newGiant.IntegralAt (movingGiantUpdate a coord z)) ↔
      f.residueTests (movingGiantUpdate a coord z) ∧ f.guard.frequencyBounds ∧
        ∀ j, 0 ≤ (f.guard.polynomials a coord j).eval (z : ℝ) := by
  rw [residueTests_iff]
  have hg := f.guard.validAt_polynomials a coord z
  change (f.guard.ValidAt _ ∧ _) ↔ _
  rw [show f.guard.ValidAt (movingGiantUpdate a coord z) ↔
    f.guard.residueAt (movingGiantUpdate a coord z) ∧ f.guard.frequencyBounds ∧
      ∀ j, 0 ≤ (f.guard.polynomials a coord j).eval (z : ℝ) from hg]
  tauto

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingArithmeticPeriod (nodes : List MovingFormulaNode) : ℕ :=
  (nodes.map MovingFormulaNode.residuePeriod).prod

noncomputable def movingArithmeticRootCuts (nodes : List MovingFormulaNode)
    (a : Bool → ℤ) (coord : Bool) : Finset ℝ :=
  nodes.toFinset.biUnion fun f => polynomialRootCuts (f.guard.polynomials a coord)

theorem movingArithmeticPeriod_pos (nodes : List MovingFormulaNode)
    (hfreq : ∀ f ∈ nodes, f.guard.right ≠ 0 ∧ f.guard.root ≠ 0) :
    0 < movingArithmeticPeriod nodes := by
  induction nodes with
  | nil => simp [movingArithmeticPeriod]
  | cons f nodes ih =>
    have hf := hfreq f (by simp)
    have hn := ih (fun g hg => hfreq g (List.mem_cons_of_mem _ hg))
    exact Nat.mul_pos (f.residuePeriod_pos hf.1 hf.2) hn

theorem movingArithmeticPeriod_dvd (nodes : List MovingFormulaNode)
    (f : MovingFormulaNode) (hf : f ∈ nodes) : f.residuePeriod ∣ movingArithmeticPeriod nodes :=
  List.dvd_prod (List.mem_map.mpr ⟨f, hf, rfl⟩)

theorem movingArithmeticRootCuts_mem (nodes : List MovingFormulaNode)
    (a : Bool → ℤ) (coord : Bool) (f : MovingFormulaNode) (hf : f ∈ nodes)
    (j : Fin 3) (x : ℝ) (hx : x ∈ (f.guard.polynomials a coord j).roots) :
    x ∈ movingArithmeticRootCuts nodes a coord := by
  apply Finset.mem_biUnion.mpr
  refine ⟨f, List.mem_toFinset.mpr hf, ?_⟩
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hx⟩

theorem movingArithmeticRootCuts_card (nodes : List MovingFormulaNode)
    (a : Bool → ℤ) (coord : Bool) :
    (movingArithmeticRootCuts nodes a coord).card ≤
      ∑ f ∈ nodes.toFinset, ∑ j : Fin 3, (f.guard.polynomials a coord j).natDegree := by
  apply (Finset.card_biUnion_le).trans
  exact Finset.sum_le_sum (fun f _ => polynomialRootCuts_card (f.guard.polynomials a coord))


theorem movingFormulaNodes_holds_invariant (nodes : List MovingFormulaNode)
    (a : Bool → ℤ) (coord : Bool) (z w : ℤ)
    (hres : ∀ i, movingGiantUpdate a coord z i ≡ movingGiantUpdate a coord w i
      [ZMOD movingArithmeticPeriod nodes])
    (hcell : rootCellCode (movingArithmeticRootCuts nodes a coord) (z : ℝ) =
      rootCellCode (movingArithmeticRootCuts nodes a coord) (w : ℝ)) :
    (∀ f ∈ nodes, f.guard.ValidAt (movingGiantUpdate a coord z) ∧
      f.newGiant.IntegralAt (movingGiantUpdate a coord z)) ↔
    (∀ f ∈ nodes, f.guard.ValidAt (movingGiantUpdate a coord w) ∧
      f.newGiant.IntegralAt (movingGiantUpdate a coord w)) := by
  apply forall_congr'
  intro f
  apply imp_congr_right
  intro hf
  rw [f.holds_polynomials, f.holds_polynomials]
  have hres' := f.residueTests_modEq (movingGiantUpdate a coord z) (movingGiantUpdate a coord w)
    (fun i => (hres i).of_dvd (by exact_mod_cast movingArithmeticPeriod_dvd nodes f hf))
  apply and_congr hres'
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  exact polynomial_nonneg_iff_of_root_cell (f.guard.polynomials a coord j)
    (movingArithmeticRootCuts nodes a coord)
    (movingArithmeticRootCuts_mem nodes a coord f hf j) hcell

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTopCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem MovingSlotData.formulaNodes_frequencies {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (L R : HistoryFormula Bool) :
    ∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R,
      f.guard.right ≠ 0 ∧ f.guard.root ≠ 0 := by
  induction T generalizing L R with
  | leaf s regular => simp [formulaNodes]
  | node s CL CR u left right ihL ihR =>
    intro f hmem
    rcases List.mem_cons.mp hmem with h | h
    · subst f
      exact ⟨hf.2.2.root, hf.1⟩
    · rcases List.mem_append.mp h with h | h
      · exact ihL hf.2.1 _ _ f h
      · exact ihR hf.2.2 _ _ f h

def topGiantInput (XL XR : ℕ) (b : Bool) : ℤ := if b then XR else XL

noncomputable def movingTopPeriod {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) : ℕ :=
  movingArithmeticPeriod (T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true))

theorem movingTopPeriod_pos {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) :
    0 < movingTopPeriod value hvalue childBound pivotBound T hf :=
  movingArithmeticPeriod_pos _ (T.formulaNodes_frequencies value hvalue childBound pivotBound hf _ _)

noncomputable def movingTopRootCuts {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR : ℕ) : Finset ℝ :=
  movingArithmeticRootCuts
    (T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true))
    (topGiantInput 0 XR) false


theorem moving_top_support_cells {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL YL XR : ℕ)
    (hres : (XL : ℤ) ≡ (YL : ℤ) [ZMOD movingTopPeriod value hvalue childBound pivotBound T hf])
    (hcell : rootCellCode (movingTopRootCuts value hvalue childBound pivotBound T hf XR) (XL : ℝ) =
      rootCellCode (movingTopRootCuts value hvalue childBound pivotBound T hf XR) (YL : ℝ)) :
    T.ArithmeticSupport value childBound pivotBound XL XR ↔
      T.ArithmeticSupport value childBound pivotBound YL XR := by
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  let a := topGiantInput 0 XR
  have hin (Z : ℕ) : movingGiantUpdate a false (Z : ℤ) = topGiantInput Z XR := by
    funext b
    cases b <;> simp [movingGiantUpdate, Function.update, a, topGiantInput]
  have hmod : ∀ i, movingGiantUpdate a false (XL : ℤ) i ≡
      movingGiantUpdate a false (YL : ℤ) i [ZMOD movingArithmeticPeriod nodes] := by
    intro i
    rw [hin, hin]
    cases i
    · exact hres
    · exact Int.ModEq.refl _
  have hh := movingFormulaNodes_holds_invariant nodes a false XL YL hmod hcell
  rw [hin, hin] at hh
  have hleft := T.formulaNodes_iff value hvalue childBound pivotBound hf XL XR
    (.prime false) (.prime true) (topGiantInput XL XR)
    (by simp [topGiantInput]) (by simp [topGiantInput])
  have hright := T.formulaNodes_iff value hvalue childBound pivotBound hf YL XR
    (.prime false) (.prime true) (topGiantInput YL XR)
    (by simp [topGiantInput]) (by simp [topGiantInput])
  exact hleft.symm.trans (hh.trans hright)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDenominators.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem MovingSlotReversal.giantFormula_denominator {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) :
    (step.giantFormula value hs hu L R).cleared.denominator =
      step.rootFrequency * (MovingSlotReversal.naturalProduct value step.compensationSlots : ℤ) *
        L.cleared.denominator * R.cleared.denominator := by
  simp only [giantFormula, HistoryFormula.cleared, ClearedHistoryValue.pivot,
    ClearedHistoryValue.prod, ClearedHistoryValue.constant, Fintype.prod_bool,
    Bool.false_eq_true, ite_false, ite_true, mul_one]

theorem movingNodeGuard_denominators (CL CR : ℕ) (s v w : ℤ) (hs : s ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) :
    (movingNodeGuard CL CR s v w hs childBound pivotBound L R).pivot.cleared.denominator =
        s * L.cleared.denominator * R.cleared.denominator ∧
      (movingNodeGuard CL CR s v w hs childBound pivotBound L R).rightProduct.cleared.denominator =
        R.cleared.denominator := by
  simp [movingNodeGuard, wordTransferGuard, wordTransferStep, movingNodeWord,
    HistoryPivotStep.formula, HistoryFormula.bind, HistoryFormula.listProduct,
    HistoryFormula.cleared, ClearedHistoryValue.pivot, ClearedHistoryValue.prod,
    ClearedHistoryValue.constant]


theorem movingNode_residuePeriod {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) :
    ({ guard := movingNodeGuard (MovingSlotReversal.naturalProduct value step.leftSlots)
          (MovingSlotReversal.naturalProduct value step.rightSlots)
          step.rootFrequency step.leftFrequency step.rightFrequency hs childBound pivotBound L R
       newGiant := step.giantFormula value hs hu L R } : MovingFormulaNode).residuePeriod =
      step.rootFrequency.natAbs ^ 3 * step.rightFrequency.natAbs *
        MovingSlotReversal.naturalProduct value step.compensationSlots *
        L.cleared.denominator.natAbs ^ 2 * R.cleared.denominator.natAbs ^ 3 := by
  have hg := movingNodeGuard_denominators (MovingSlotReversal.naturalProduct value step.leftSlots)
    (MovingSlotReversal.naturalProduct value step.rightSlots) step.rootFrequency
    step.leftFrequency step.rightFrequency hs childBound pivotBound L R
  simp only [MovingFormulaNode.residuePeriod, MovingFormulaNode.testFormulas,
    MovingFormulaNode.testModuli, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.prod_univ_zero, mul_one]
  rw [hg.1, hg.2, step.giantFormula_denominator value hs hu L R]
  simp only [movingNodeGuard, wordTransferGuard, Int.natAbs_mul, Int.natAbs_natCast]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPeriodBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def MovingSlotData.CompensationBound {σ : Type*} (value : σ → ℕ) (B : ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ _ _ u left right =>
      MovingSlotReversal.naturalProduct value u ≤ B ∧
        left.CompensationBound value B ∧ right.CompensationBound value B

def movingPeriodExponent (n d : ℕ) : ℕ := 2 * (4 ^ n - 1) * (d + 2)

theorem movingPeriodExponent_step (n d : ℕ) :
    5 * d + 5 + 2 * movingPeriodExponent n (2 * d + 2) ≤ movingPeriodExponent (n + 1) d := by
  have ht : 4 ^ (n + 1) - 1 = 4 * (4 ^ n - 1) + 3 := by
    have hp : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega
  unfold movingPeriodExponent
  rw [ht]
  nlinarith

theorem MovingSlotReversal.giantFormula_denominator_bound {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (B d : ℕ)
    (hS : step.rootFrequency.natAbs ≤ B)
    (hU : MovingSlotReversal.naturalProduct value step.compensationSlots ≤ B)
    (hL : L.cleared.denominator.natAbs ≤ B ^ d) (hR : R.cleared.denominator.natAbs ≤ B ^ d) :
    (step.giantFormula value hs hu L R).cleared.denominator.natAbs ≤ B ^ (2 * d + 2) := by
  rw [step.giantFormula_denominator value hs hu L R]
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ B * B * B ^ d * B ^ d := by gcongr
    _ = B ^ 2 * (B ^ d * B ^ d) := by ring
    _ = B ^ (2 + (d + d)) := by rw [← pow_add, ← pow_add]
    _ = _ := by congr 1; omega

theorem movingNode_residuePeriod_bound {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) (B d : ℕ)
    (hS : step.rootFrequency.natAbs ≤ B) (hW : step.rightFrequency.natAbs ≤ B)
    (hU : MovingSlotReversal.naturalProduct value step.compensationSlots ≤ B)
    (hL : L.cleared.denominator.natAbs ≤ B ^ d) (hR : R.cleared.denominator.natAbs ≤ B ^ d) :
    ({ guard := movingNodeGuard (MovingSlotReversal.naturalProduct value step.leftSlots)
          (MovingSlotReversal.naturalProduct value step.rightSlots)
          step.rootFrequency step.leftFrequency step.rightFrequency hs childBound pivotBound L R
       newGiant := step.giantFormula value hs hu L R } : MovingFormulaNode).residuePeriod ≤ B ^ (5 * d + 5) := by
  rw [movingNode_residuePeriod]
  calc
    _ ≤ B ^ 3 * B * B * (B ^ d) ^ 2 * (B ^ d) ^ 3 := by gcongr
    _ = _ := by simp only [← pow_mul, ← pow_add, ← pow_succ]; congr 1; omega


theorem MovingSlotData.formulaNodes_period_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (L R : HistoryFormula Bool)
    (B d : ℕ) (hB : 1 ≤ B) (hfreq : T.Frequencies (fun s => s.natAbs ≤ B))
    (hcomp : T.CompensationBound value B)
    (hL : L.cleared.denominator.natAbs ≤ B ^ d) (hR : R.cleared.denominator.natAbs ≤ B ^ d) :
    movingArithmeticPeriod (T.formulaNodes value hvalue childBound pivotBound hf L R) ≤
      B ^ movingPeriodExponent n d := by
  induction T generalizing L R d with
  | leaf s regular => simp [formulaNodes, movingArithmeticPeriod, movingPeriodExponent]
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    let hu := MovingSlotReversal.naturalProduct_ne_zero value hvalue u
    let G := step.giantFormula value hf.1 hu L R
    have hG := step.giantFormula_denominator_bound value hf.1 hu L R B d hfreq.1 hcomp.1 hL hR
    have hd : d ≤ 2 * d + 2 := by omega
    have hL' := hL.trans (Nat.pow_le_pow_right hB hd)
    have hR' := hR.trans (Nat.pow_le_pow_right hB hd)
    have hl := ihL hf.2.1 G L (2 * d + 2) hfreq.2.1 hcomp.2.1 hG hL'
    have hr := ihR hf.2.2 G R (2 * d + 2) hfreq.2.2 hcomp.2.2 hG hR'
    have hhead := movingNode_residuePeriod_bound step value hf.1 hu
      (childBound (n + 1)) (pivotBound (n + 1)) L R B d hfreq.1 hfreq.2.2.root hcomp.1 hL hR
    simp only [MovingSlotData.formulaNodes, movingArithmeticPeriod, List.map_cons,
      List.map_append, List.prod_cons, List.prod_append]
    calc
      _ ≤ B ^ (5 * d + 5) *
          (B ^ movingPeriodExponent n (2 * d + 2) * B ^ movingPeriodExponent n (2 * d + 2)) :=
        Nat.mul_le_mul hhead (Nat.mul_le_mul hl hr)
      _ = B ^ (5 * d + 5 + 2 * movingPeriodExponent n (2 * d + 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right hB (movingPeriodExponent_step n d)

theorem movingTopPeriod_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (B : ℕ) (hB : 1 ≤ B)
    (hfreq : T.Frequencies (fun s => s.natAbs ≤ B)) (hcomp : T.CompensationBound value B) :
    movingTopPeriod value hvalue childBound pivotBound T hf ≤ B ^ (4 * (4 ^ n - 1)) := by
  have h := T.formulaNodes_period_bound value hvalue childBound pivotBound hf (.prime false) (.prime true)
    B 0 hB hfreq hcomp (by simp [HistoryFormula.cleared, ClearedHistoryValue.ofVariable])
    (by simp [HistoryFormula.cleared, ClearedHistoryValue.ofVariable])
  have he : movingPeriodExponent n 0 = 4 * (4 ^ n - 1) := by
    unfold movingPeriodExponent
    ring
  simpa only [movingTopPeriod, he] using h

end Ostmann

end OAI

end
