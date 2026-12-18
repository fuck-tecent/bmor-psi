import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAuxiliaryUnits
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalGiantWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAuxiliaryPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingSignedAuxiliaryUnits {σ : Type*} (value : σ → ℕ) (outside : List ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, T@(.leaf _ _), XL, XR => movingAuxiliaryLocalUnits outside T XL XR
  | _, T@(.node s CL CR U left right), XL, XR =>
      let p := (MovingSlotData.step s CL CR U left right false).signedPivot value XL XR
      movingAuxiliaryLocalUnits outside T XL XR ∧
        movingSignedAuxiliaryUnits value outside left p XL ∧ movingSignedAuxiliaryUnits value outside right p XR

def movingAuxiliaryUnitPeriod {σ : Type*} (value : σ → ℕ) (outside : List ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ
  | _, T@(.leaf _ _) => T.frequencyProduct * outside.prod
  | _, T@(.node s _ _ U left right) =>
      (T.frequencyProduct * outside.prod) * (s * (MovingSlotReversal.naturalProduct value U : ℤ)) *
        movingAuxiliaryUnitPeriod value outside left * movingAuxiliaryUnitPeriod value outside right

theorem movingSignedAuxiliaryUnits_nat {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (hI : T.Integral value XL XR) :
    movingSignedAuxiliaryUnits value outside T XL XR ↔ movingAuxiliaryUnits value outside T XL XR := by
  induction T generalizing XL XR with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedAuxiliaryUnits, movingAuxiliaryUnits,
      (MovingSlotData.step s CL CR U left right false).signedPivot_nat value hvalue hf.1 XL XR hI.1,
      ihL hf.2.1 _ _ hI.2.1, ihR hf.2.2 _ _ hI.2.2]

theorem movingAuxiliaryLocalUnits_modEq {σ : Type*} (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD T.frequencyProduct * outside.prod])
    (hR : XR ≡ YR [ZMOD T.frequencyProduct * outside.prod]) :
    movingAuxiliaryLocalUnits outside T XL XR ↔ movingAuxiliaryLocalUnits outside T YL YR := by
  unfold movingAuxiliaryLocalUnits
  rw [int_modEq_isCoprime_iff (hL.of_dvd (dvd_mul_right _ _)),
    int_modEq_isCoprime_iff (hR.of_dvd (dvd_mul_right _ _)),
    int_modEq_isCoprime_iff (hL.of_dvd (dvd_mul_left _ _)),
    int_modEq_isCoprime_iff (hR.of_dvd (dvd_mul_left _ _))]

theorem movingSignedAuxiliaryUnits_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD movingAuxiliaryUnitPeriod value outside T])
    (hR : XR ≡ YR [ZMOD movingAuxiliaryUnitPeriod value outside T]) :
    movingSignedAuxiliaryUnits value outside T XL XR ↔ movingSignedAuxiliaryUnits value outside T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular => exact movingAuxiliaryLocalUnits_modEq outside _ _ _ _ _ hL hR
  | node s CL CR U left right ihL ihR =>
    let T := MovingSlotData.node s CL CR U left right
    let a := T.frequencyProduct * (outside.prod : ℤ)
    let c := s * (MovingSlotReversal.naturalProduct value U : ℤ)
    let dl := movingAuxiliaryUnitPeriod value outside left
    let dr := movingAuxiliaryUnitPeriod value outside right
    have hd : movingAuxiliaryUnitPeriod value outside T = a * c * dl * dr := rfl
    have hl : movingAuxiliaryLocalUnits outside T XL XR ↔ movingAuxiliaryLocalUnits outside T YL YR :=
      movingAuxiliaryLocalUnits_modEq outside T XL XR YL YR
        (hL.of_dvd ⟨c * dl * dr, by rw [hd]; ring⟩)
        (hR.of_dvd ⟨c * dl * dr, by rw [hd]; ring⟩)
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.signedPivot value XL XR
    let r := step.signedPivot value YL YR
    have hp : p ≡ r [ZMOD a * dl * dr] :=
      step.signedPivot_modEq value hvalue hf.1 XL XR YL YR _
        (hL.of_dvd ⟨1, by change a * c * dl * dr = c * (a * dl * dr) * 1; ring⟩)
        (hR.of_dvd ⟨1, by change a * c * dl * dr = c * (a * dl * dr) * 1; ring⟩)
    exact and_congr hl (and_congr
      (ihL hf.2.1 p XL r YL (hp.of_dvd ⟨a * dr, by ring⟩)
        (hL.of_dvd ⟨a * c * dr, by rw [hd]; ring⟩))
      (ihR hf.2.2 p XR r YR (hp.of_dvd ⟨a * dl, by ring⟩)
        (hR.of_dvd ⟨a * c * dl, by rw [hd]; ring⟩)))

theorem movingAuxiliaryUnitPeriod_dvd_full {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) :
    movingAuxiliaryUnitPeriod value outside T ∣ movingGiantUnitPeriod value outside T := by
  induction T with
  | leaf s regular =>
    refine ⟨MovingSlotReversal.naturalProduct value regular, ?_⟩
    simp only [movingAuxiliaryUnitPeriod, movingGiantUnitPeriod, MovingSlotData.regularSlots]
    ring
  | node s CL CR U left right ihL ihR =>
    have hlocal : (MovingSlotData.node s CL CR U left right).frequencyProduct * (outside.prod : ℤ) ∣
        (MovingSlotData.node s CL CR U left right).frequencyProduct *
          (MovingSlotReversal.naturalProduct value (CL ++ CR) : ℤ) * outside.prod :=
      ⟨MovingSlotReversal.naturalProduct value (CL ++ CR), by ring⟩
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hlocal (dvd_refl _)) ihL) ihR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotReversal.signedNumerator {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (XL XR : ℤ) : ℤ :=
  s.leftFrequency * (XR * (naturalProduct value s.rightSlots : ℤ)) -
    s.rightFrequency * (XL * (naturalProduct value s.leftSlots : ℤ))

def MovingSlotReversal.frequencyPivot {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (R : ℤ) (k : ℕ) (XL XR : ℤ) : ℤ :=
  (s.signedNumerator value XL XR / s.rootFrequency) *
    Int.gcdA (naturalProduct value s.compensationSlots : ℤ) (R ^ k)

theorem coprime_bezout_inverse_modEq (u R : ℤ) (hu : IsCoprime u R) (k : ℕ) :
    u * Int.gcdA u (R ^ k) ≡ 1 [ZMOD R ^ k] := by
  have h := Int.gcd_eq_gcd_ab u (R ^ k)
  have hg : Int.gcd u (R ^ k) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu.pow_right
  rw [hg] at h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨Int.gcdB u (R ^ k), ?_⟩
  linear_combination h

theorem MovingSlotReversal.signedNumerator_modEq {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (XL XR YL YR M : ℤ)
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    s.signedNumerator value XL XR ≡ s.signedNumerator value YL YR [ZMOD M] :=
  ((hR.mul_right _).mul_left _).sub ((hL.mul_right _).mul_left _)

theorem MovingSlotReversal.frequencyPivot_modEq {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (R : ℤ) (k : ℕ) (hs : s.rootFrequency ≠ 0)
    (hsR : s.rootFrequency ∣ R) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD R ^ (k + 1)]) (hR : XR ≡ YR [ZMOD R ^ (k + 1)]) :
    s.frequencyPivot value R k XL XR ≡ s.frequencyPivot value R k YL YR [ZMOD R ^ k] := by
  have hd : s.rootFrequency * R ^ k ∣ R ^ (k + 1) := by
    simpa only [pow_succ, mul_comm] using mul_dvd_mul hsR (dvd_refl (R ^ k))
  exact (int_modEq_ediv _ _ _ _ hs
    ((s.signedNumerator_modEq value XL XR YL YR _ hL hR).of_dvd hd)).mul_right _

theorem MovingSlotReversal.frequencyPivot_nat_modEq {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (R : ℤ) (k : ℕ) (hs : s.rootFrequency ≠ 0)
    (hu : IsCoprime (naturalProduct value s.compensationSlots : ℤ) R)
    (XL XR : ℕ) (hI : s.IntegralAt value (XL, XR)) :
    s.frequencyPivot value R k XL XR ≡ (s.naturalPivot value XL XR : ℤ) [ZMOD R ^ k] := by
  have hn : s.signedNumerator value XL XR = s.rootFrequency *
      ((naturalProduct value s.compensationSlots : ℤ) * s.naturalPivot value XL XR) := by
    simpa only [signedNumerator, Nat.cast_mul] using hI.2
  unfold frequencyPivot
  rw [hn, Int.mul_ediv_cancel_left _ hs]
  have h := (coprime_bezout_inverse_modEq _ R hu k).mul_right
    (s.naturalPivot value XL XR : ℤ)
  simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using h

def movingFrequencyLocalUnits {σ : Type*} {n : ℕ} (T : MovingSlotData σ n)
    (XL XR : ℤ) : Prop :=
  IsCoprime XL T.frequencyProduct ∧ IsCoprime XR T.frequencyProduct

def movingFrequencyGate {σ : Type*} (value : σ → ℕ) (R : ℤ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, T@(.leaf _ _), XL, XR => movingFrequencyLocalUnits T XL XR
  | n + 1, T@(.node s CL CR U left right), XL, XR =>
      let step := MovingSlotData.step s CL CR U left right false
      let p := step.frequencyPivot value R (n + 1) XL XR
      movingFrequencyLocalUnits T XL XR ∧ s ∣ step.signedNumerator value XL XR ∧
        movingFrequencyGate value R left p XL ∧ movingFrequencyGate value R right p XR

theorem movingFrequencyLocalUnits_modEq {σ : Type*} {n : ℕ} (T : MovingSlotData σ n)
    (XL XR YL YR M : ℤ) (hM : T.frequencyProduct ∣ M)
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    movingFrequencyLocalUnits T XL XR ↔ movingFrequencyLocalUnits T YL YR := by
  exact and_congr (int_modEq_isCoprime_iff (hL.of_dvd hM))
    (int_modEq_isCoprime_iff (hR.of_dvd hM))

theorem MovingSlotData.frequencyProduct_node_dvd {σ : Type*} {n : ℕ}
    (s : ℤ) (CL CR U : List σ) (left right : MovingSlotData σ n) (R : ℤ)
    (h : (MovingSlotData.node s CL CR U left right).frequencyProduct ∣ R) :
    s ∣ R ∧ left.frequencyProduct ∣ R ∧ right.frequencyProduct ∣ R := by
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_trans ⟨left.frequencyProduct * right.frequencyProduct, by
      simp only [frequencyProduct]; ring⟩ h
  · exact dvd_trans ⟨s * right.frequencyProduct, by
      simp only [frequencyProduct]; ring⟩ h
  · exact (dvd_mul_left _ _).trans h


theorem movingFrequencyGate_modEq {σ : Type*} (value : σ → ℕ) (R : ℤ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (hR : T.frequencyProduct ∣ R) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD R ^ (n + 1)]) (hRight : XR ≡ YR [ZMOD R ^ (n + 1)]) :
    movingFrequencyGate value R T XL XR ↔ movingFrequencyGate value R T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular =>
    exact movingFrequencyLocalUnits_modEq _ _ _ _ _ _
      (by simpa using hR) hL hRight
  | @node n s CL CR U left right ihL ihR =>
    have hd := MovingSlotData.frequencyProduct_node_dvd s CL CR U left right R hR
    have hp := (MovingSlotData.step s CL CR U left right false).frequencyPivot_modEq
      value R (n + 1) hf.1 hd.1 XL XR YL YR hL hRight
    have hpow : R ∣ R ^ (n + 1 + 1) := dvd_pow_self R (by omega)
    have hnum := (MovingSlotData.step s CL CR U left right false).signedNumerator_modEq
      value XL XR YL YR _ hL hRight
    have hdiv : s ∣ (MovingSlotData.step s CL CR U left right false).signedNumerator value XL XR ↔
        s ∣ (MovingSlotData.step s CL CR U left right false).signedNumerator value YL YR :=
      (hnum.of_dvd (hd.1.trans hpow)).dvd_iff
    have hlocal := movingFrequencyLocalUnits_modEq
      (MovingSlotData.node s CL CR U left right) XL XR YL YR _ (hR.trans hpow) hL hRight
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    exact and_congr hlocal (and_congr hdiv (and_congr
      (ihL hf.2.1 hd.2.1 _ _ _ _ hp (hL.of_dvd (pow_dvd_pow R (by omega))))
      (ihR hf.2.2 hd.2.2 _ _ _ _ hp (hRight.of_dvd (pow_dvd_pow R (by omega))))))

theorem movingNaturalProduct_coprime {σ : Type*} (value : σ → ℕ) (slots : List σ)
    (R : ℤ) (h : ∀ i ∈ slots, IsCoprime (value i : ℤ) R) :
    IsCoprime (MovingSlotReversal.naturalProduct value slots : ℤ) R := by
  induction slots with
  | nil => simpa [MovingSlotReversal.naturalProduct] using (isCoprime_one_left (x := R))
  | cons i slots ih =>
    simpa only [MovingSlotReversal.naturalProduct, List.map_cons, List.prod_cons, Nat.cast_mul] using
      (h i List.mem_cons_self).mul_left (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))


theorem movingFrequencyGate_nat_iff {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) R)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (hR : T.frequencyProduct ∣ R) (XL XR : ℕ) (hI : T.Integral value XL XR) :
    movingFrequencyGate value R T XL XR ↔ movingAuxiliaryUnits value [] T XL XR := by
  induction T generalizing XL XR with
  | leaf s regular =>
    simp only [movingFrequencyGate, movingFrequencyLocalUnits, movingAuxiliaryUnits,
      movingAuxiliaryLocalUnits, List.prod_nil, Nat.cast_one, isCoprime_one_right, and_true]
  | @node n s CL CR U left right ihL ihR =>
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.naturalPivot value XL XR
    let r := step.frequencyPivot value R (n + 1) XL XR
    have hd := MovingSlotData.frequencyProduct_node_dvd s CL CR U left right R hR
    have hp : r ≡ (p : ℤ) [ZMOD R ^ (n + 1)] :=
      step.frequencyPivot_nat_modEq value R (n + 1) hf.1
        (movingNaturalProduct_coprime value U R (fun i _ => hsmall i)) XL XR hI.1
    have hl := movingFrequencyGate_modEq value R left hf.2.1 hd.2.1 r XL p XL hp (Int.ModEq.refl _)
    have hr := movingFrequencyGate_modEq value R right hf.2.2 hd.2.2 r XR p XR hp (Int.ModEq.refl _)
    have hn : s ∣ step.signedNumerator value XL XR := by
      have h := hI.1.2
      exact ⟨_, by simpa only [step, MovingSlotReversal.signedNumerator,
        MovingSlotData.step, Nat.cast_mul] using h⟩
    change (movingFrequencyLocalUnits _ _ _ ∧ s ∣ step.signedNumerator value XL XR ∧
      movingFrequencyGate value R left r XL ∧ movingFrequencyGate value R right r XR) ↔ _
    rw [hl, hr, ihL hf.2.1 hd.2.1 p XL hI.2.1, ihR hf.2.2 hd.2.2 p XR hI.2.2]
    simp only [movingAuxiliaryUnits, movingAuxiliaryLocalUnits, movingFrequencyLocalUnits,
      List.prod_nil, Nat.cast_one, isCoprime_one_right, and_true, hn, true_and]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLineComposition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def PolynomialGiantRows.evalNumerator {σ R : Type*} [CommRing R]
    (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* R) (x y : R) : R × R :=
  (φ T.rows.a * x + φ T.rows.b * y, φ T.rows.c * x + φ T.rows.d * y)

theorem PolynomialGiantRows.evalNumerator_movingReverse {σ R : Type*} [CommRing R]
    (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* R)
    (left : Bool) (v w u : MvPolynomial σ ℤ) (x y : R) :
    (T.movingReverse left v w u).evalNumerator φ x y =
      (φ v * (T.evalNumerator φ x y).2 - φ w * (T.evalNumerator φ x y).1,
        φ u * (if left then (T.evalNumerator φ x y).1 else (T.evalNumerator φ x y).2)) := by
  cases left <;> apply Prod.ext <;>
    simp only [evalNumerator, movingReverse, reverse, swap, GiantRows.swap,
      Bool.false_eq_true, ite_false, ite_true, map_mul, map_sub] <;> ring

theorem movingPolynomialAncestors_append_eval {σ R : Type*} [CommRing R]
    (φ : MvPolynomial σ ℤ →+* R) (a b : List (PolynomialReversal σ)) (x y : R) :
    (movingPolynomialAncestors (a ++ b)).evalNumerator φ x y =
      (movingPolynomialAncestors a).evalNumerator φ
        ((movingPolynomialAncestors b).evalNumerator φ x y).1
        ((movingPolynomialAncestors b).evalNumerator φ x y).2 := by
  induction a with
  | nil => simp [movingPolynomialAncestors, PolynomialGiantRows.evalNumerator,
      PolynomialGiantRows.identity, GiantRows.identity]
  | cons s a ih =>
    simp only [List.cons_append, movingPolynomialAncestors,
      PolynomialGiantRows.evalNumerator_movingReverse, ih]

theorem PolynomialGiantRows.evalNumerator_smul {σ R : Type*} [CommRing R]
    (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* R) (c x y : R) :
    T.evalNumerator φ (c * x) (c * y) =
      (c * (T.evalNumerator φ x y).1, c * (T.evalNumerator φ x y).2) := by
  apply Prod.ext <;> simp only [evalNumerator] <;> ring

theorem movingSlotLine_eval {σ R : Type*} [CommRing R]
    (φ : MvPolynomial σ ℤ →+* R) (path : List (MovingSlotReversal σ))
    (s : MovingSlotReversal σ) (x y : R) :
    φ (movingSlotLine path s).a * x + φ (movingSlotLine path s).b * y =
      φ s.polynomial.v * ((movingPolynomialAncestors
        (path.map MovingSlotReversal.polynomial)).evalNumerator φ x y).2 -
      φ s.polynomial.w * ((movingPolynomialAncestors
        (path.map MovingSlotReversal.polynomial)).evalNumerator φ x y).1 := by
  simp only [movingSlotLine, movingHistoryLine, PolynomialGiantRows.numeratorLine,
    PolynomialGiantRows.evalNumerator, map_mul, map_sub]
  ring


theorem movingSlotLine_append_singleton {σ R : Type*} [CommRing R]
    (φ : MvPolynomial σ ℤ →+* R) (path : List (MovingSlotReversal σ))
    (current root : MovingSlotReversal σ) (x y p : R)
    (hroot : φ root.polynomial.v * y - φ root.polynomial.w * x = φ root.polynomial.u * p) :
    φ (movingSlotLine (path ++ [root]) current).a * x +
        φ (movingSlotLine (path ++ [root]) current).b * y =
      φ root.polynomial.u * (φ (movingSlotLine path current).a * p +
        φ (movingSlotLine path current).b * (if root.left then x else y)) := by
  rw [movingSlotLine_eval, movingSlotLine_eval, List.map_append,
    movingPolynomialAncestors_append_eval]
  have he : (movingPolynomialAncestors ([root].map MovingSlotReversal.polynomial)).evalNumerator φ x y =
      (φ root.polynomial.u * p, φ root.polynomial.u * (if root.left then x else y)) := by
    rw [List.map_cons, List.map_nil, movingPolynomialAncestors,
      PolynomialGiantRows.evalNumerator_movingReverse]
    simp only [MovingSlotReversal.polynomial] at hroot
    simp only [movingPolynomialAncestors, PolynomialGiantRows.evalNumerator,
      PolynomialGiantRows.identity, GiantRows.identity, map_one, map_zero,
      one_mul, zero_mul, add_zero, zero_add, MovingSlotReversal.polynomial, hroot]
  rw [he, PolynomialGiantRows.evalNumerator_smul]
  simp only
  ring

theorem movingSlotLine_append_singleton_zero_iff {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current root : MovingSlotReversal σ) (x y p : ℤ)
    (hroot : root.signedNumerator value x y =
      root.rootFrequency * (MovingSlotReversal.naturalProduct value root.compensationSlots : ℤ) * p)
    (hu : MovingSlotReversal.naturalReduction q value root.polynomial.u ≠ 0) :
    let φ := MovingSlotReversal.naturalReduction q value
    φ (movingSlotLine (path ++ [root]) current).a * (x : ZMod q) +
        φ (movingSlotLine (path ++ [root]) current).b * (y : ZMod q) = 0 ↔
      φ (movingSlotLine path current).a * (p : ZMod q) +
        φ (movingSlotLine path current).b * ((if root.left then x else y : ℤ) : ZMod q) = 0 := by
  have hc := congrArg (fun z : ℤ => (z : ZMod q)) hroot
  simp only [MovingSlotReversal.signedNumerator, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast] at hc
  have hh : MovingSlotReversal.naturalReduction q value root.polynomial.v * (y : ZMod q) -
      MovingSlotReversal.naturalReduction q value root.polynomial.w * (x : ZMod q) =
      MovingSlotReversal.naturalReduction q value root.polynomial.u * (p : ZMod q) := by
    simp only [MovingSlotReversal.naturalReduction, MovingSlotReversal.polynomial,
      MovingSlotReversal.coefficient_nat_eval]
    linear_combination hc
  have he := movingSlotLine_append_singleton (MovingSlotReversal.naturalReduction q value)
    path current root (x : ZMod q) (y : ZMod q) (p : ZMod q) hh
  dsimp only
  rw [he, mul_eq_zero, or_iff_right hu]
  cases root.left <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeLineGate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingPrimeLineSupport {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) : Prop :=
  ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
    let φ := MovingSlotReversal.naturalReduction (value i) value
    φ (movingSlotLine o.path o.current).a * (x : ZMod (value i)) +
      φ (movingSlotLine o.path o.current).b * (y : ZMod (value i)) = 0

theorem movingPrimeLineSupport_leaf {σ : Type*} (value : σ → ℕ)
    (s : ℤ) (C : List σ) (x y : ℤ) :
    movingPrimeLineSupport value (.leaf s C) x y := by
  simp [movingPrimeLineSupport, MovingSlotData.occurrences]

theorem movingPrimeLineSupport_root {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (s : ℤ) (CL CR U : List σ) (left right : MovingSlotData σ n) (x y : ℤ)
    (h : movingPrimeLineSupport value (.node s CL CR U left right) x y) :
    ∀ i ∈ U, (value i : ℤ) ∣
      (MovingSlotData.step s CL CR U left right false).signedNumerator value x y := by
  intro i hi
  have he := h ⟨n + 1, MovingSlotData.step s CL CR U left right false, []⟩
    List.mem_cons_self i hi
  have hh : ((MovingSlotData.step s CL CR U left right false).signedNumerator value x y :
      ZMod (value i)) = 0 := by
    dsimp only at he
    rw [movingSlotLine_eval] at he
    simpa only [MovingSlotReversal.naturalReduction, MovingSlotReversal.signedNumerator,
      MovingSlotReversal.polynomial, MovingSlotReversal.coefficient_nat_eval,
      PolynomialGiantRows.evalNumerator, movingPolynomialAncestors, List.map_nil,
      PolynomialGiantRows.identity, GiantRows.identity, map_one, map_zero, one_mul,
      zero_mul, mul_zero, mul_one, add_zero, zero_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      mul_assoc, mul_comm, mul_left_comm] using he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh


theorem movingPrimeLineSupport_node {σ : Type*} (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) {n : ℕ}
    (s : ℤ) (CL CR U : List σ) (left right : MovingSlotData σ n) (x y p : ℤ)
    (hrel : (MovingSlotData.step s CL CR U left right false).signedNumerator value x y =
      s * (MovingSlotReversal.naturalProduct value U : ℤ) * p)
    (hUL : ∀ o ∈ left.occurrences, ∀ i ∈ o.current.compensationSlots,
      MovingSlotReversal.naturalReduction (value i) value
        (MovingSlotData.step s CL CR U left right true).polynomial.u ≠ 0)
    (hUR : ∀ o ∈ right.occurrences, ∀ i ∈ o.current.compensationSlots,
      MovingSlotReversal.naturalReduction (value i) value
        (MovingSlotData.step s CL CR U left right false).polynomial.u ≠ 0) :
    movingPrimeLineSupport value (.node s CL CR U left right) x y ↔
      (∀ i ∈ U, (value i : ℤ) ∣
        (MovingSlotData.step s CL CR U left right false).signedNumerator value x y) ∧
      movingPrimeLineSupport value left p x ∧ movingPrimeLineSupport value right p y := by
  let step := MovingSlotData.step s CL CR U left right
  have hleft (o : MovingSlotOccurrence σ) (ho : o ∈ left.occurrences)
      (i : σ) (hi : i ∈ o.current.compensationSlots) :
      let φ := MovingSlotReversal.naturalReduction (value i) value
      φ (movingSlotLine (o.path ++ [step true]) o.current).a * (x : ZMod (value i)) +
          φ (movingSlotLine (o.path ++ [step true]) o.current).b * (y : ZMod (value i)) = 0 ↔
        φ (movingSlotLine o.path o.current).a * (p : ZMod (value i)) +
          φ (movingSlotLine o.path o.current).b * (x : ZMod (value i)) = 0 := by
    let : Fact (value i).Prime := ⟨hprime i⟩
    exact movingSlotLine_append_singleton_zero_iff value o.path o.current (step true)
      x y p hrel (hUL o ho i hi)
  have hright (o : MovingSlotOccurrence σ) (ho : o ∈ right.occurrences)
      (i : σ) (hi : i ∈ o.current.compensationSlots) :
      let φ := MovingSlotReversal.naturalReduction (value i) value
      φ (movingSlotLine (o.path ++ [step false]) o.current).a * (x : ZMod (value i)) +
          φ (movingSlotLine (o.path ++ [step false]) o.current).b * (y : ZMod (value i)) = 0 ↔
        φ (movingSlotLine o.path o.current).a * (p : ZMod (value i)) +
          φ (movingSlotLine o.path o.current).b * (y : ZMod (value i)) = 0 := by
    let : Fact (value i).Prime := ⟨hprime i⟩
    exact movingSlotLine_append_singleton_zero_iff value o.path o.current (step false)
      x y p hrel (hUR o ho i hi)
  constructor
  · intro h
    refine ⟨movingPrimeLineSupport_root value s CL CR U left right x y h, ?_, ?_⟩
    · intro o ho i hi
      apply (hleft o ho i hi).mp
      exact h (o.extend (step true)) (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))) i hi
    · intro o ho i hi
      apply (hright o ho i hi).mp
      exact h (o.extend (step false)) (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))) i hi
  · rintro ⟨hroot, hL, hR⟩ o ho i hi
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (value i)).mpr (hroot i hi)
      dsimp only
      rw [movingSlotLine_eval]
      simpa only [MovingSlotReversal.naturalReduction, MovingSlotReversal.signedNumerator,
        MovingSlotReversal.polynomial, MovingSlotReversal.coefficient_nat_eval,
        PolynomialGiantRows.evalNumerator, movingPolynomialAncestors, List.map_nil,
        PolynomialGiantRows.identity, GiantRows.identity, map_one, map_zero, one_mul,
        zero_mul, mul_zero, mul_one, add_zero, zero_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        mul_assoc, mul_comm, mul_left_comm] using hz
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        exact (hleft o' ho' i hi).mpr (hL o' ho' i hi)
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        exact (hright o' ho' i hi).mpr (hR o' ho' i hi)

theorem MovingSlotData.compensation_ancestor_unit {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hf : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (o : MovingSlotOccurrence σ) (ho : o ∈ T.occurrences)
    (i : σ) (hi : i ∈ o.current.compensationSlots) :
    ∀ root ∈ o.path,
      MovingSlotReversal.naturalReduction (value i) value root.polynomial.u ≠ 0 := by
  have h := T.occurrence_units_of_prime_types tier value hprime hdisjoint hlevels o ho i
    (T.occurrence_compensation_level tier hlevels o ho i hi) (hf i)
  exact fun root hr => (h.1 root hr).2.2

theorem movingPrimeLineSupport_node_of_levels {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (s : ℤ) (CL CR U : List σ) (left right : MovingSlotData σ n)
    (hlevels : (MovingSlotData.node s CL CR U left right).Levels tier)
    (hf : ∀ i, (MovingSlotData.node s CL CR U left right).Frequencies
      (fun f => (f : ZMod (value i)) ≠ 0)) (x y p : ℤ)
    (hrel : (MovingSlotData.step s CL CR U left right false).signedNumerator value x y =
      s * (MovingSlotReversal.naturalProduct value U : ℤ) * p) :
    movingPrimeLineSupport value (.node s CL CR U left right) x y ↔
      (∀ i ∈ U, (value i : ℤ) ∣
        (MovingSlotData.step s CL CR U left right false).signedNumerator value x y) ∧
      movingPrimeLineSupport value left p x ∧ movingPrimeLineSupport value right p y := by
  apply movingPrimeLineSupport_node value hprime s CL CR U left right x y p hrel
  · intro o ho i hi
    exact (MovingSlotData.node s CL CR U left right).compensation_ancestor_unit
      tier value hprime hdisjoint hlevels hf (o.extend (MovingSlotData.step s CL CR U left right true))
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)))
      i hi _ (by simp [MovingSlotOccurrence.extend])
  · intro o ho i hi
    exact (MovingSlotData.node s CL CR U left right).compensation_ancestor_unit
      tier value hprime hdisjoint hlevels hf (o.extend (MovingSlotData.step s CL CR U left right false))
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)))
      i hi _ (by simp [MovingSlotOccurrence.extend])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIntegralFrequencySplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotReversal.SignedIntegralAt {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (x y : ℤ) : Prop :=
  s.signedNumerator value x y =
    s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ) * s.signedPivot value x y

def MovingSlotData.SignedIntegral {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, .leaf _ _, _, _ => True
  | _, .node s CL CR U left right, x, y =>
      let step := MovingSlotData.step s CL CR U left right false
      let p := step.signedPivot value x y
      step.SignedIntegralAt value x y ∧ left.SignedIntegral value p x ∧ right.SignedIntegral value p y

def movingSignedFrequencyUnits {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, T@(.leaf _ _), x, y => movingFrequencyLocalUnits T x y
  | _, T@(.node s CL CR U left right), x, y =>
      let p := (MovingSlotData.step s CL CR U left right false).signedPivot value x y
      movingFrequencyLocalUnits T x y ∧
        movingSignedFrequencyUnits value left p x ∧ movingSignedFrequencyUnits value right p y

theorem movingSignedFrequencyUnits_auxiliary {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) :
    movingSignedFrequencyUnits value T x y ↔ movingSignedAuxiliaryUnits value [] T x y := by
  induction T generalizing x y with
  | leaf => simp only [movingSignedFrequencyUnits, movingSignedAuxiliaryUnits,
      movingFrequencyLocalUnits, movingAuxiliaryLocalUnits, List.prod_nil, Nat.cast_one,
      isCoprime_one_right, and_true]
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedFrequencyUnits, movingSignedAuxiliaryUnits,
      movingFrequencyLocalUnits, movingAuxiliaryLocalUnits, List.prod_nil, Nat.cast_one,
      isCoprime_one_right, and_true, ihL, ihR]

theorem MovingSlotReversal.frequencyPivot_signed_modEq {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (R : ℤ) (k : ℕ)
    (hs : s.rootFrequency ≠ 0)
    (hu : IsCoprime (naturalProduct value s.compensationSlots : ℤ) R)
    (x y : ℤ) (hI : s.SignedIntegralAt value x y) :
    s.frequencyPivot value R k x y ≡ s.signedPivot value x y [ZMOD R ^ k] := by
  unfold frequencyPivot
  rw [show s.signedNumerator value x y = s.rootFrequency *
      ((naturalProduct value s.compensationSlots : ℤ) * s.signedPivot value x y) by
    simpa only [SignedIntegralAt, mul_assoc] using hI]
  rw [Int.mul_ediv_cancel_left _ hs]
  simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
    (coprime_bezout_inverse_modEq _ R hu k).mul_right (s.signedPivot value x y)

theorem pairwise_coprime_list_prod_int_dvd_iff (U : List ℕ)
    (hU : U.Pairwise Nat.Coprime) (N : ℤ) :
    (U.prod : ℤ) ∣ N ↔ ∀ b ∈ U, (b : ℤ) ∣ N := by
  simp only [Int.natCast_dvd, pairwise_coprime_list_prod_dvd_iff U hU]

theorem MovingSlotReversal.signedIntegral_of_prime_lines {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (R : ℤ)
    (hsR : s.rootFrequency ∣ R)
    (hu : IsCoprime (naturalProduct value s.compensationSlots : ℤ) R)
    (hp : (s.compensationSlots.map value).Pairwise Nat.Coprime) (x y : ℤ)
    (hs : s.rootFrequency ∣ s.signedNumerator value x y)
    (hlines : ∀ i ∈ s.compensationSlots, (value i : ℤ) ∣ s.signedNumerator value x y) :
    s.SignedIntegralAt value x y := by
  have hU : (naturalProduct value s.compensationSlots : ℤ) ∣ s.signedNumerator value x y := by
    apply (pairwise_coprime_list_prod_int_dvd_iff _ hp _).mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact hlines i hi
  have hc : IsCoprime s.rootFrequency (naturalProduct value s.compensationSlots : ℤ) :=
    (hu.of_isCoprime_of_dvd_right hsR).symm
  have hd := hc.mul_dvd hs hU
  exact (Int.mul_ediv_cancel' hd).symm


theorem moving_frequency_internal_split {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j) (R : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) R)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hf : T.Frequencies (· ≠ 0))
    (hfmod : ∀ i, T.Frequencies (fun f => (f : ZMod (value i)) ≠ 0))
    (hR : T.frequencyProduct ∣ R) (hdistinct : T.CompensationDistinct value) (x y : ℤ) :
    movingFrequencyGate value R T x y ∧ movingPrimeLineSupport value T x y ↔
      T.SignedIntegral value x y ∧ movingSignedFrequencyUnits value T x y := by
  induction T generalizing x y with
  | leaf s C =>
    simp only [movingFrequencyGate, MovingSlotData.SignedIntegral, movingSignedFrequencyUnits,
      movingPrimeLineSupport, MovingSlotData.occurrences, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, true_and]
  | @node n s CL CR U left right ihL ihR =>
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.signedPivot value x y
    let r := step.frequencyPivot value R (n + 1) x y
    have hd := MovingSlotData.frequencyProduct_node_dvd s CL CR U left right R hR
    have hU : IsCoprime (MovingSlotReversal.naturalProduct value U : ℤ) R :=
      movingNaturalProduct_coprime value U R (fun i _ => hsmall i)
    have hstep (hI : step.SignedIntegralAt value x y) :
        movingFrequencyGate value R left r x ↔ movingFrequencyGate value R left p x := by
      exact movingFrequencyGate_modEq value R left hf.2.1 hd.2.1 r x p x
        (step.frequencyPivot_signed_modEq value R (n + 1) hf.1 hU x y hI) (Int.ModEq.refl _)
    have hstepR (hI : step.SignedIntegralAt value x y) :
        movingFrequencyGate value R right r y ↔ movingFrequencyGate value R right p y := by
      exact movingFrequencyGate_modEq value R right hf.2.2 hd.2.2 r y p y
        (step.frequencyPivot_signed_modEq value R (n + 1) hf.1 hU x y hI) (Int.ModEq.refl _)
    have hline (hI : step.SignedIntegralAt value x y) :=
      movingPrimeLineSupport_node_of_levels tier value hprime hdisjoint s CL CR U left right
        hlevels hfmod x y p hI
    have hl := ihL hlevels.2.2.2.1 hf.2.1 (fun i => (hfmod i).2.1) hd.2.1 hdistinct.2.1 p x
    have hr := ihR hlevels.2.2.2.2 hf.2.2 (fun i => (hfmod i).2.2) hd.2.2 hdistinct.2.2 p y
    constructor
    · rintro ⟨hfreq, hlines⟩
      have hroot := movingPrimeLineSupport_root value s CL CR U left right x y hlines
      have hI : step.SignedIntegralAt value x y :=
        step.signedIntegral_of_prime_lines value R hd.1 hU hdistinct.1 x y hfreq.2.1 hroot
      have hlines' := (hline hI).mp hlines
      have hL := hl.mp ⟨(hstep hI).mp hfreq.2.2.1, hlines'.2.1⟩
      have hR := hr.mp ⟨(hstepR hI).mp hfreq.2.2.2, hlines'.2.2⟩
      exact ⟨⟨hI, hL.1, hR.1⟩, hfreq.1, hL.2, hR.2⟩
    · rintro ⟨⟨hI, hIL, hIR⟩, hunit, hUL, hUR⟩
      have hL := hl.mpr ⟨hIL, hUL⟩
      have hR := hr.mpr ⟨hIR, hUR⟩
      have hdiv : s ∣ step.signedNumerator value x y :=
        ⟨_, by simpa only [MovingSlotReversal.SignedIntegralAt, step,
          MovingSlotData.step, mul_assoc] using hI⟩
      have hroot : ∀ i ∈ U, (value i : ℤ) ∣ step.signedNumerator value x y := by
        intro i hi
        have hp : value i ∣ MovingSlotReversal.naturalProduct value U :=
          List.dvd_prod (List.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hI]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp) _) _
      exact ⟨⟨hunit, hdiv, (hstep hI).mpr hL.1, (hstepR hI).mpr hR.1⟩,
        (hline hI).mpr ⟨hroot, hL.2, hR.2⟩⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSignedFormulas.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem rational_int_div_integral_iff (N D : ℤ) (hD : D ≠ 0) :
    (∃ z : ℤ, (N : ℚ) / D = z) ↔ D ∣ N := by
  constructor
  · rintro ⟨z, hz⟩
    have he := (div_eq_iff (Int.cast_ne_zero.mpr hD)).mp hz
    have hi : N = z * D := by exact_mod_cast he
    exact ⟨z, by simpa only [mul_comm] using hi⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [Int.cast_mul]
    exact mul_div_cancel_left₀ (z : ℚ) (Int.cast_ne_zero.mpr hD)

theorem MovingSlotReversal.giantFormula_signed_value {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ)) :
    (step.giantFormula value hs hu L R).value (fun b => (a b : ℚ)) =
      (step.signedNumerator value x y : ℚ) /
        (step.rootFrequency * (naturalProduct value step.compensationSlots : ℤ)) := by
  simp only [giantFormula, HistoryFormula.value_solve, HistoryFormula.value_product,
    HistoryFormula.value_external, hL, hR, signedNumerator, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast]

theorem MovingSlotReversal.giantFormula_signed_integral_iff {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ)) :
    (step.giantFormula value hs hu L R).IntegralAt a ↔ step.SignedIntegralAt value x y := by
  change (∃ z : ℤ, (step.giantFormula value hs hu L R).value _ = (z : ℚ)) ↔ _
  rw [step.giantFormula_signed_value value hs hu L R a x y hL hR]
  simp only [← Int.cast_mul]
  rw [rational_int_div_integral_iff _ _ (mul_ne_zero hs (Int.natCast_ne_zero.mpr hu))]
  change _ ∣ _ ↔ _ = _
  constructor
  · intro hd
    exact (Int.mul_ediv_cancel' hd).symm
  · intro h
    exact ⟨step.signedPivot value x y, h⟩

theorem MovingSlotReversal.giantFormula_of_signed_integral {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (hs : step.rootFrequency ≠ 0)
    (hu : naturalProduct value step.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ))
    (hI : step.SignedIntegralAt value x y) :
    (step.giantFormula value hs hu L R).value (fun b => (a b : ℚ)) =
      (step.signedPivot value x y : ℚ) := by
  rw [step.giantFormula_signed_value value hs hu L R a x y hL hR, hI]
  push_cast
  field_simp


theorem MovingSlotData.formulaNodes_signed_integral_iff {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ)) :
    (∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R, f.newGiant.IntegralAt a) ↔
      T.SignedIntegral value x y := by
  induction T generalizing L R x y with
  | leaf => simp [formulaNodes, SignedIntegral]
  | @node n s CL CR U left right ihL ihR =>
    let step := MovingSlotData.step s CL CR U left right false
    have hU := MovingSlotReversal.naturalProduct_ne_zero value hvalue U
    let G := step.giantFormula value hf.1 hU L R
    have hroot := step.giantFormula_signed_integral_iff value hf.1 hU L R a x y hL hR
    simp only [formulaNodes, List.forall_mem_cons, List.forall_mem_append]
    change (G.IntegralAt a ∧ (∀ f ∈ left.formulaNodes value hvalue childBound pivotBound hf.2.1 G L,
      f.newGiant.IntegralAt a) ∧ (∀ f ∈ right.formulaNodes value hvalue childBound pivotBound hf.2.2 G R,
      f.newGiant.IntegralAt a)) ↔ _
    constructor
    · rintro ⟨hG, hl, hr⟩
      have hI := hroot.mp hG
      have hval := step.giantFormula_of_signed_integral value hf.1 hU L R a x y hL hR hI
      exact ⟨hI, (ihL hf.2.1 G L _ _ hval hL).mp hl, (ihR hf.2.2 G R _ _ hval hR).mp hr⟩
    · rintro ⟨hI, hl, hr⟩
      have hval := step.giantFormula_of_signed_integral value hf.1 hU L R a x y hL hR hI
      exact ⟨hroot.mpr hI, (ihL hf.2.1 G L _ _ hval hL).mpr hl, (ihR hf.2.2 G R _ _ hval hR).mpr hr⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyFormulaGate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingNodeGuard_signed_values {σ : Type*}
    (value : σ → ℕ) (step : MovingSlotReversal σ) (hs : step.rootFrequency ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ)) :
    let g := movingNodeGuard (MovingSlotReversal.naturalProduct value step.leftSlots)
      (MovingSlotReversal.naturalProduct value step.rightSlots)
      step.rootFrequency step.leftFrequency step.rightFrequency hs childBound pivotBound L R
    g.pivot.value (fun b => (a b : ℚ)) =
        (step.signedNumerator value x y : ℚ) / step.rootFrequency ∧
      g.rightProduct.value (fun b => (a b : ℚ)) =
        ((y * MovingSlotReversal.naturalProduct value step.rightSlots : ℤ) : ℚ) := by
  dsimp only
  simp only [movingNodeGuard, wordTransferGuard, wordTransferStep, HistoryPivotStep.formula,
    movingNodeWord, HistoryFormula.value_bind, HistoryFormula.value_solve,
    HistoryFormula.value_listProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, HistoryFormula.value_prime, Bool.false_eq_true, ite_false, ite_true,
    HistoryFormula.value_product, HistoryFormula.value_external, hL, hR,
    MovingSlotReversal.signedNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    mul_one, and_self]

theorem movingNodeGuard_residue_of_signedIntegral {σ : Type*}
    (value : σ → ℕ) (step : MovingSlotReversal σ) (hs : step.rootFrequency ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ))
    (hI : step.SignedIntegralAt value x y)
    (hroot : IsCoprime step.rootFrequency
      (y * MovingSlotReversal.naturalProduct value step.rightSlots : ℤ))
    (hpivot : IsCoprime step.rightFrequency
      ((MovingSlotReversal.naturalProduct value step.compensationSlots : ℤ) * step.signedPivot value x y)) :
    (movingNodeGuard (MovingSlotReversal.naturalProduct value step.leftSlots)
      (MovingSlotReversal.naturalProduct value step.rightSlots)
      step.rootFrequency step.leftFrequency step.rightFrequency hs childBound pivotBound L R).residueAt a := by
  let g := movingNodeGuard (MovingSlotReversal.naturalProduct value step.leftSlots)
    (MovingSlotReversal.naturalProduct value step.rightSlots)
    step.rootFrequency step.leftFrequency step.rightFrequency hs childBound pivotBound L R
  have hv := movingNodeGuard_signed_values value step hs childBound pivotBound L R a x y hL hR
  have hP : g.pivot.value (fun b => (a b : ℚ)) =
      (((MovingSlotReversal.naturalProduct value step.compensationSlots : ℤ) * step.signedPivot value x y : ℤ) : ℚ) := by
    rw [hv.1, hI]
    push_cast
    field_simp
  change g.residueAt a
  unfold WordTransferGuard.residueAt
  rw [g.pivot.smallDivisionTest_of_value a _ hP,
    g.rightProduct.smallDivisionTest_of_value a _ hv.2]
  constructor
  · change IsUnit (((MovingSlotReversal.naturalProduct value step.compensationSlots : ℤ) *
      step.signedPivot value x y : ℤ) : ZMod step.rightFrequency.natAbs)
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, Int.natCast_natAbs, IsCoprime.abs_left_iff]
  · change IsUnit ((y * (MovingSlotReversal.naturalProduct value step.rightSlots : ℤ) : ℤ) :
      ZMod step.rootFrequency.natAbs)
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, Int.natCast_natAbs, IsCoprime.abs_left_iff]

theorem movingSignedFrequencyUnits_local {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ)
    (h : movingSignedFrequencyUnits value T x y) : movingFrequencyLocalUnits T x y := by
  cases T with
  | leaf => exact h
  | node => exact h.1

theorem MovingSlotData.formulaNodes_residue_of_signedIntegral {σ : Type*}
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun f => IsCoprime f (value i : ℤ)))
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ))
    (hI : T.SignedIntegral value x y) (hunit : movingSignedFrequencyUnits value T x y) :
    ∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R, f.residueTests a := by
  induction T generalizing L R x y with
  | leaf => simp [formulaNodes]
  | @node n s CL CR U left right ihL ihR =>
    let step := MovingSlotData.step s CL CR U left right false
    have hU := MovingSlotReversal.naturalProduct_ne_zero value hvalue U
    let G := step.giantFormula value hf.1 hU L R
    have hG := step.giantFormula_of_signed_integral value hf.1 hU L R a x y hL hR hI.1
    have hroot : IsCoprime s (y * (MovingSlotReversal.naturalProduct value CR : ℤ)) := by
      apply IsCoprime.mul_right
      · exact ((MovingSlotData.node s CL CR U left right).frequencies_isCoprime y |>.mpr hunit.1.2).root.symm
      · exact (movingNaturalProduct_coprime value CR s
          (fun i _ => (hsmall i).root.symm)).symm
    have hpivot : IsCoprime right.frequency
        ((MovingSlotReversal.naturalProduct value U : ℤ) * step.signedPivot value x y) := by
      apply IsCoprime.mul_right
      · exact (movingNaturalProduct_coprime value U right.frequency
          (fun i _ => (hsmall i).2.2.root.symm)).symm
      · exact ((right.frequencies_isCoprime (step.signedPivot value x y)).mpr
          (movingSignedFrequencyUnits_local value right _ _ hunit.2.2).1).root.symm
    have hguard := movingNodeGuard_residue_of_signedIntegral value step hf.1
      (childBound (n + 1)) (pivotBound (n + 1)) L R a x y hL hR hI.1 hroot hpivot
    have hl := ihL hf.2.1 (fun i => (hsmall i).2.1) G L _ _ hG hL hI.2.1 hunit.2.1
    have hr := ihR hf.2.2 (fun i => (hsmall i).2.2) G R _ _ hG hR hI.2.2 hunit.2.2
    intro f hmem
    rcases List.mem_cons.mp hmem with hmem | hmem
    · subst f
      exact (MovingFormulaNode.residueTests_iff _ a).mpr
        ⟨hguard, step.giantFormula_signed_integral_iff value hf.1 hU L R a x y hL hR |>.mpr hI.1⟩
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact hl f hmem
      · exact hr f hmem

theorem moving_formula_residue_frequency_internal_iff {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j) (R₀ : ℤ)
    (hsmallR : ∀ i, IsCoprime (value i : ℤ) R₀)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun f => IsCoprime f (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun f => (f : ZMod (value i)) ≠ 0))
    (hR₀ : T.frequencyProduct ∣ R₀) (hdistinct : T.CompensationDistinct value)
    (L R : HistoryFormula Bool) (a : Bool → ℤ) (x y : ℤ)
    (hL : L.value (fun b => (a b : ℚ)) = (x : ℚ))
    (hR : R.value (fun b => (a b : ℚ)) = (y : ℚ)) :
    let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound hf L R
    movingResidueGate nodes a ∧ movingSignedFrequencyUnits value T x y ↔
      (∀ f ∈ nodes, f.guard.frequencyBounds) ∧
        movingFrequencyGate value R₀ T x y ∧ movingPrimeLineSupport value T x y := by
  let hvalue := fun i => (hprime i).ne_zero
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf L R
  have hint := T.formulaNodes_signed_integral_iff value hvalue childBound pivotBound hf L R a x y hL hR
  have hsplit := moving_frequency_internal_split tier value hprime hdisjoint R₀ hsmallR
    T hlevels hf hfmod hR₀ hdistinct x y
  change (movingResidueGate nodes a ∧ _) ↔ (∀ f ∈ nodes, _) ∧ _ ∧ _
  constructor
  · rintro ⟨hres, hunit⟩
    have hI : T.SignedIntegral value x y := hint.mp (fun f hf =>
      (f.residueTests_iff a).mp (hres f hf).1 |>.2)
    exact ⟨fun f hf => (hres f hf).2, hsplit.mpr ⟨hI, hunit⟩⟩
  · rintro ⟨hb, hg, hl⟩
    obtain ⟨hI, hunit⟩ := hsplit.mp ⟨hg, hl⟩
    have htests := T.formulaNodes_residue_of_signedIntegral value hvalue childBound pivotBound
      hf hsmall L R a x y hL hR hI hunit
    exact ⟨fun f hf => ⟨htests f hf, hb f hf⟩, hunit⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingModularSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotReversal.modularPivot {σ : Type*} (step : MovingSlotReversal σ)
    (value : σ → ℕ) (q : ℕ) [Fact q.Prime] (x y : ZMod q) : ZMod q :=
  ((step.leftFrequency : ZMod q) * (y * MovingSlotReversal.naturalProduct value step.rightSlots) -
    (step.rightFrequency : ZMod q) * (x * MovingSlotReversal.naturalProduct value step.leftSlots)) /
      ((step.rootFrequency : ZMod q) * MovingSlotReversal.naturalProduct value step.compensationSlots)

def MovingSlotData.ModularDenominators {σ : Type*} (value : σ → ℕ) (q : ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node s _ _ U left right =>
      (s : ZMod q) ≠ 0 ∧ (MovingSlotReversal.naturalProduct value U : ZMod q) ≠ 0 ∧
        left.ModularDenominators value q ∧ right.ModularDenominators value q

theorem MovingSlotData.modularDenominators_of_units {σ : Type*}
    (value : σ → ℕ) (q : ℕ) [Fact q.Prime] (hvalue : ∀ i, (value i : ZMod q) ≠ 0)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (fun s => (s : ZMod q) ≠ 0)) :
    T.ModularDenominators value q := by
  induction T with
  | leaf => trivial
  | node s CL CR U left right ihL ihR =>
    refine ⟨hf.1, ?_, ihL hf.2.1, ihR hf.2.2⟩
    have hp : (U.map fun i => (value i : ZMod q)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hz
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hz
      exact hvalue i hi
    simpa only [MovingSlotReversal.naturalProduct, Nat.cast_list_prod,
      List.map_map, Function.comp_def] using hp

theorem MovingSlotReversal.modularPivot_of_signedIntegral {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ) (q : ℕ) [Fact q.Prime]
    (hs : (step.rootFrequency : ZMod q) ≠ 0)
    (hu : (MovingSlotReversal.naturalProduct value step.compensationSlots : ZMod q) ≠ 0)
    (x y : ℤ) (hI : step.SignedIntegralAt value x y) :
    step.modularPivot value q x y = (step.signedPivot value x y : ZMod q) := by
  have he := congrArg (fun z : ℤ => (z : ZMod q)) hI
  simp only [MovingSlotReversal.signedNumerator,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  unfold modularPivot
  apply (div_eq_iff (mul_ne_zero hs hu)).mpr
  linear_combination he

noncomputable def movingModularSpectator {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : (ZMod q)ˣ) :
    {n : ℕ} → MovingSlotData σ n → ZMod q → ZMod q → ℂ
  | _, .leaf s regular, x, y =>
      g ((s : ZMod q) / ((D : ZMod q) * (x * y * MovingSlotReversal.naturalProduct value regular)))
  | _, .node s CL CR U left right, x, y =>
      let p := (MovingSlotData.step s CL CR U left right false).modularPivot value q x y
      if p = 0 then 0 else
        movingModularSpectator value q g D left p x * star (movingModularSpectator value q g D right p y)

theorem movingSignedSpectator_eq_modular {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (hden : T.ModularDenominators value q)
    (x y : ℤ) (hI : T.SignedIntegral value x y) :
    movingSignedSpectator value g D T x y = movingModularSpectator value q g D T x y := by
  induction T generalizing x y with
  | leaf => simp only [movingSignedSpectator, movingModularSpectator, Int.cast_mul, Int.cast_natCast]
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedSpectator, movingModularSpectator,
      (MovingSlotData.step s CL CR U left right false).modularPivot_of_signedIntegral
        value q hden.1 hden.2.1 x y hI.1]
    split_ifs
    · rfl
    · rw [ihL hden.2.2.1 _ _ hI.2.1, ihR hden.2.2.2 _ _ hI.2.2]

theorem movingModularSpectator_norm {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ z, ‖g z‖ ≤ B)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ZMod q) :
    ‖movingModularSpectator value q g D T x y‖ ≤ B ^ (2 ^ n) := by
  induction T generalizing x y with
  | leaf => simpa only [movingModularSpectator, pow_zero, pow_one] using hg _
  | @node n s CL CR U left right ihL ihR =>
    rw [movingModularSpectator]
    split_ifs
    · simpa only [norm_zero] using pow_nonneg hB (2 ^ (n + 1))
    · rw [norm_mul, norm_star]
      calc
        _ ≤ B ^ (2 ^ n) * B ^ (2 ^ n) :=
          mul_le_mul (ihL _ _) (ihR _ _) (norm_nonneg _) (pow_nonneg hB _)
        _ = B ^ (2 ^ (n + 1)) := by rw [← pow_add, pow_succ]; congr 1; omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOutsideResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def movingSignedOutsideUnits {σ : Type*} (value : σ → ℕ) (M : ℤ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, .leaf _ _, x, y => IsCoprime x M ∧ IsCoprime y M
  | _, .node s CL CR U left right, x, y =>
      let p := (MovingSlotData.step s CL CR U left right false).signedPivot value x y
      (IsCoprime x M ∧ IsCoprime y M) ∧
        movingSignedOutsideUnits value M left p x ∧ movingSignedOutsideUnits value M right p y

theorem movingSignedAuxiliaryUnits_split {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) :
    movingSignedAuxiliaryUnits value outside T x y ↔
      movingSignedFrequencyUnits value T x y ∧ movingSignedOutsideUnits value outside.prod T x y := by
  induction T generalizing x y with
  | leaf =>
    simp only [movingSignedAuxiliaryUnits, movingSignedFrequencyUnits,
      movingSignedOutsideUnits, movingAuxiliaryLocalUnits, movingFrequencyLocalUnits]
    tauto
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedAuxiliaryUnits, movingSignedFrequencyUnits,
      movingSignedOutsideUnits, movingAuxiliaryLocalUnits, movingFrequencyLocalUnits, ihL, ihR]
    tauto

def movingModularGiantUnits {σ : Type*} (value : σ → ℕ) (q : ℕ) [Fact q.Prime] :
    {n : ℕ} → MovingSlotData σ n → ZMod q → ZMod q → Prop
  | _, .leaf _ _, x, y => x ≠ 0 ∧ y ≠ 0
  | _, .node s CL CR U left right, x, y =>
      let p := (MovingSlotData.step s CL CR U left right false).modularPivot value q x y
      (x ≠ 0 ∧ y ≠ 0) ∧
        movingModularGiantUnits value q left p x ∧ movingModularGiantUnits value q right p y

theorem movingModularGiantUnits_local {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] {n : ℕ} (T : MovingSlotData σ n) (x y : ZMod q)
    (h : movingModularGiantUnits value q T x y) : x ≠ 0 ∧ y ≠ 0 := by
  cases T with
  | leaf => exact h
  | node => exact h.1

theorem movingSignedOutsideUnits_modular {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] {n : ℕ} (T : MovingSlotData σ n)
    (hden : T.ModularDenominators value q) (x y : ℤ) (hI : T.SignedIntegral value x y) :
    movingSignedOutsideUnits value q T x y ↔ movingModularGiantUnits value q T x y := by
  have hlocal (z : ℤ) : IsCoprime z (q : ℤ) ↔ (z : ZMod q) ≠ 0 := by
    rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime, isUnit_iff_ne_zero]
  induction T generalizing x y with
  | leaf => exact and_congr (hlocal x) (hlocal y)
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedOutsideUnits, movingModularGiantUnits,
      (MovingSlotData.step s CL CR U left right false).modularPivot_of_signedIntegral
        value q hden.1 hden.2.1 x y hI.1, hlocal,
      ihL hden.2.2.1 _ _ hI.2.1, ihR hden.2.2.2 _ _ hI.2.2]


theorem movingModularSpectator_nonzero_units {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (hg0 : g 0 = 0)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ZMod q)
    (h : movingModularSpectator value q g D T x y ≠ 0) :
    movingModularGiantUnits value q T x y := by
  induction T generalizing x y with
  | leaf s C =>
    constructor
    · intro hx
      exact h (by simp [movingModularSpectator, hx, hg0])
    · intro hy
      exact h (by simp [movingModularSpectator, hy, hg0])
  | node s CL CR U left right ihL ihR =>
    let p := (MovingSlotData.step s CL CR U left right false).modularPivot value q x y
    have hp : p ≠ 0 := by
      intro hp
      exact h (by simp only [movingModularSpectator, p, hp, ite_true])
    have hm : movingModularSpectator value q g D left p x *
        star (movingModularSpectator value q g D right p y) ≠ 0 := by
      simpa only [movingModularSpectator, show
        (MovingSlotData.step s CL CR U left right false).modularPivot value q x y ≠ 0 from hp,
        ite_false] using h
    have hl := ihL p x (mul_ne_zero_iff.mp hm).1
    have hr := ihR p y (by
      intro hz
      exact (mul_ne_zero_iff.mp hm).2 (by rw [hz, star_zero]))
    exact ⟨⟨(movingModularGiantUnits_local value q left p x hl).2,
      (movingModularGiantUnits_local value q right p y hr).2⟩, hl, hr⟩

theorem movingSignedOutsideUnits_mul {σ : Type*} (value : σ → ℕ) (M N : ℤ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) :
    movingSignedOutsideUnits value (M * N) T x y ↔
      movingSignedOutsideUnits value M T x y ∧ movingSignedOutsideUnits value N T x y := by
  induction T generalizing x y with
  | leaf => simp only [movingSignedOutsideUnits, IsCoprime.mul_right_iff]; tauto
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedOutsideUnits, IsCoprime.mul_right_iff, ihL, ihR]
    tauto

theorem movingSignedOutsideUnits_one {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) : movingSignedOutsideUnits value 1 T x y := by
  induction T generalizing x y with
  | leaf => exact ⟨isCoprime_one_right, isCoprime_one_right⟩
  | node s CL CR U left right ihL ihR =>
    exact ⟨⟨isCoprime_one_right, isCoprime_one_right⟩, ihL _ _, ihR _ _⟩

theorem movingSignedOutsideUnits_list {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ℤ) :
    movingSignedOutsideUnits value (outside.prod : ℤ) T x y ↔
      ∀ q ∈ outside, movingSignedOutsideUnits value (q : ℤ) T x y := by
  induction outside with
  | nil => simp only [List.prod_nil, Nat.cast_one, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, iff_true]; exact movingSignedOutsideUnits_one value T x y
  | cons q outside ih =>
    simp only [List.prod_cons, Nat.cast_mul, movingSignedOutsideUnits_mul, ih,
      List.forall_mem_cons]

theorem movingModularSpectatorProduct_outside_units {σ I : Type*}
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hg0 : ∀ i ∈ S, g i 0 = 0) (outside : List ℕ)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p)
    {n : ℕ} (T : MovingSlotData σ n) (hden : ∀ i ∈ S, T.ModularDenominators value (q i))
    (x y : ℤ) (hI : T.SignedIntegral value x y)
    (hz : (∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T x y) ≠ 0) :
    movingSignedOutsideUnits value (outside.prod : ℤ) T x y := by
  apply (movingSignedOutsideUnits_list value outside T x y).mpr
  intro p hp
  obtain ⟨i, hi, rfl⟩ := hcover p hp
  apply (movingSignedOutsideUnits_modular value (q i) T (hden i hi) x y hI).mpr
  apply movingModularSpectator_nonzero_units value (q i) (g i) (D i) (hg0 i hi) T x y
  exact (Finset.prod_ne_zero_iff.mp hz) i hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRecursiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingLocalSupport {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (x : MovingSlotState σ) : Prop :=
  (x.data.currentSlots value x.leftGiant x.rightGiant ++ outside).Pairwise Nat.Coprime ∧
    movingLocalGiantUnits value outside x.data x.leftGiant x.rightGiant

noncomputable def movingGuardedLeaf {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (x : MovingSlotState σ) (s : ℤ) : ℂ :=
  if movingLocalSupport value outside x then F x s else 0

noncomputable def movingGuardedExtra {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) : ℝ :=
  if movingLocalSupport value outside x then E x s v w else 0

theorem movingFullSupport_node {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (s : ℤ) (CL CR u : List σ) (l r : MovingSlotData σ n) (XL XR : ℕ) :
    let T := MovingSlotData.node s CL CR u l r
    let p := (MovingSlotData.step s CL CR u l r false).naturalPivot value XL XR
    movingFullSupport value outside T XL XR ↔
      movingLocalSupport value outside ⟨n + 1, T, XL, XR⟩ ∧
      movingFullSupport value outside l p XL ∧ movingFullSupport value outside r p XR := by
  simp only [movingFullSupport, movingLocalSupport, movingFullOutsidePairwise, movingNaturalGiantUnits]
  tauto

theorem movingSlotCutoff_guarded {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) :
    movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E) x s v w =
      if movingLocalSupport value outside x then
        movingSlotCutoff value childBound pivotBound E x s v w else 0 := by
  unfold movingSlotCutoff movingGuardedExtra
  split_ifs <;> rfl


theorem movingSupportedWeight_recursive {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
      (movingGuardedLeaf value outside F)
      (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E))
      n ⟨n, T, XL, XR⟩ t =
        movingSupportedWeight value outside T XL XR
          (recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
            (movingSlotCutoff value childBound pivotBound E) n ⟨n, T, XL, XR⟩ t) := by
  let sys := movingSlotSystem value childBound pivotBound
  let cut := movingSlotCutoff value childBound pivotBound E
  let cutg := movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E)
  induction T generalizing XL XR with
  | leaf s regular => rfl
  | @node n s CL CR u l r hl hr =>
      let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u l r, XL, XR⟩
      let P := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      let p := (MovingSlotData.step s CL CR u l r false).naturalPivot value XL XR
      have hp : P / MovingSlotReversal.naturalProduct value u = p := by
        simp only [P, p, historyPivot, sys, movingSlotSystem, x, MovingSlotState.leftProduct,
          MovingSlotState.rightProduct, MovingSlotReversal.naturalPivot, MovingSlotData.step,
          movingGiantPivot, Nat.mul_one, ← hT.1, ← hT.2.1.root, ← hT.2.2.root]
      by_cases hv : ValidTransferNode sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
      · rw [recursiveTransferWeight_node sys _ cutg n x t P hv]
        change (cutg x t.1 _ _ : ℂ) *
            recursiveTransferWeight sys _ cutg n ⟨n, l, P / MovingSlotReversal.naturalProduct value u, XL⟩ t.2.1 *
            star (recursiveTransferWeight sys _ cutg n ⟨n, r, P / MovingSlotReversal.naturalProduct value u, XR⟩ t.2.2) = _
        rw [hp, hl t.2.1 hT.2.1 p XL, hr t.2.2 hT.2.2 p XR]
        have hg := movingSlotCutoff_guarded value outside childBound pivotBound E x
          t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
        change cutg x t.1 _ _ = if movingLocalSupport value outside x then cut x t.1 _ _ else 0 at hg
        rw [hg]
        unfold movingSupportedWeight
        have hs := movingFullSupport_node value outside s CL CR u l r XL XR
        dsimp only at hs
        rw [hs]
        rw [recursiveTransferWeight_node sys F cut n x t P hv]
        have hleft : sys.leftState x P =
            ⟨n, l, P / MovingSlotReversal.naturalProduct value u, XL⟩ := rfl
        have hright : sys.rightState x P =
            ⟨n, r, P / MovingSlotReversal.naturalProduct value u, XR⟩ := rfl
        rw [hleft, hright, hp]
        by_cases hA : movingLocalSupport value outside x <;>
          by_cases hB : movingFullSupport value outside l p XL <;>
          by_cases hC : movingFullSupport value outside r p XR
        all_goals dsimp only [x, p] at hA hB hC ⊢
        all_goals simp only [hA, hB, hC, and_true, and_false,
          ite_true, ite_false, Complex.ofReal_zero, zero_mul, mul_zero, star_zero]
        rfl
      · have hz₁ : recursiveTransferWeight sys (movingGuardedLeaf value outside F) cutg
            (n + 1) x t = 0 := by simp only [recursiveTransferWeight, P, hv, ite_false]
        have hz₂ : recursiveTransferWeight sys F cut (n + 1) x t = 0 := by
          simp only [recursiveTransferWeight, P, hv, ite_false]
        rw [hz₁, hz₂]
        unfold movingSupportedWeight
        split_ifs <;> rfl

theorem movingFrequencySkeleton_frequencyTree (σ : Type*) (n : ℕ)
    (t : FrequencyTree ℤ n) :
    (movingFrequencySkeleton σ n t).frequencyTree = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [movingFrequencySkeleton, MovingSlotData.frequencyTree, ih] <;> rfl

theorem MovingSlotData.skeleton_frequencyProduct {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) :
    (movingFrequencySkeleton σ n T.frequencyTree).frequencyProduct = T.frequencyProduct := by
  induction T with
  | leaf => rfl
  | node s CL CR u l r hl hr =>
    simp only [MovingSlotData.frequencyTree, movingFrequencySkeleton, frequencyProduct, hl, hr]

theorem MovingSlotData.rootData_regularSlots {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) : T.rootData.regularSlots = T.regularSlots := by
  cases T <;> rfl

theorem MovingSlotData.rootData_frequencyProduct {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) : T.rootData.frequencyProduct = T.frequencyProduct := by
  cases T with
  | leaf => rfl
  | node s CL CR u l r =>
    simp only [rootData, frequencyProduct, skeleton_frequencyProduct]

theorem MovingSlotData.rootData_idempotent {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) : T.rootData.rootData = T.rootData := by
  cases T with
  | leaf => rfl
  | node s CL CR u l r =>
    simp only [rootData, movingFrequencySkeleton_frequencyTree]

theorem movingLocalSupport_rootData {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (x : MovingSlotState σ) :
    movingLocalSupport value outside ⟨x.depth, x.data.rootData, x.leftGiant, x.rightGiant⟩ ↔
      movingLocalSupport value outside x := by
  simp only [movingLocalSupport, MovingSlotData.currentSlots, movingLocalGiantUnits,
    MovingSlotData.rootData_regularSlots, MovingSlotData.rootData_frequencyProduct]

theorem movingLocalExtra_guarded {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) :
    movingLocalExtra (movingGuardedExtra value outside (movingLocalExtra E)) =
      movingGuardedExtra value outside (movingLocalExtra E) := by
  funext x s v w
  simp only [movingLocalExtra, movingGuardedExtra, movingLocalSupport_rootData,
    MovingSlotData.rootData_idempotent]


theorem movingSampledWeight_supported {σ : Type*} [Fintype σ] (value : σ → ℕ)
    (outside : List ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) :
    movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F)
      (movingGuardedExtra value outside (movingLocalExtra E)) n t small bulk XL XR =
      ∑ a : MovingSampleSlots σ n, (movingSamplesPrior μ a : ℂ) *
        movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
          (recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
            (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
            ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t) := by
  unfold movingSampledWeight
  rw [movingLocalExtra_guarded]
  apply Finset.sum_congr rfl
  intro a _
  rw [movingSupportedWeight_recursive value outside childBound pivotBound F (movingLocalExtra E)
    _ t (buildMovingSlotData_follows n t small bulk a)]

end Ostmann

end OAI

end
