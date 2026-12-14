import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle020
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024

section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre.MarkBox

def spacingPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1≠p.2)

def slopeFactor (T : ℕ) (q : ℕ × ℕ) : ℝ := ((q.1:ℝ)-q.2)*T

def spacingPairTest (T : ℕ) (c d A B m Δ : ℝ) (q : ℕ × ℕ) (r : ℝ) : Bool :=
  let C := slopeFactor T q*c
  let D := slopeFactor T q*d
  rhoWindow (windowWitnesses C D m Δ) C D A B Δ true r

theorem spacingPairTest_iff {T : ℕ} {c d A B m Δ r : ℝ}
    (hm : 0 < m) (hτ : m≤A+B*r) (hr : r∈Icc (0:ℝ) 1) (q : ℕ × ℕ) :
    spacingPairTest T c d A B m Δ q r = true ↔
      ∃ k : ℤ, |(q.1:ℝ)*T*fracLine c d A B r-
        (q.2:ℝ)*T*fracLine c d A B r-(k:ℝ)| < Δ := by
  unfold spacingPairTest
  dsimp only
  rw [windowWitnesses_iff hm hτ hr true]
  simp only [ite_true]
  have he :
      fracLine (slopeFactor T q*c) (slopeFactor T q*d) A B r =
      (q.1:ℝ)*T*fracLine c d A B r-(q.2:ℝ)*T*fracLine c d A B r := by
    unfold fracLine slopeFactor
    rw [show (((q.1:ℝ)-q.2)*T*c+((q.1:ℝ)-q.2)*T*d*r) =
      (q.1:ℝ)*T*(c+d*r)-(q.2:ℝ)*T*(c+d*r) by ring,sub_div,mul_div_assoc,mul_div_assoc]
  simp only [he]

def spacingWindow (keys : Finset ℕ) (T : ℕ) (c d A B m Δ r : ℝ) : Bool := by
  classical
  exact decide (∃ q ∈ spacingPairs keys, spacingPairTest T c d A B m Δ q r = true)

theorem spacingWindow_iff {keys : Finset ℕ} {T : ℕ} {c d A B m Δ r : ℝ}
    (hm : 0 < m) (hτ : m≤A+B*r) (hr : r∈Icc (0:ℝ) 1) :
    spacingWindow keys T c d A B m Δ r = true ↔
      ¬ spaced keys T (fracLine c d A B r) Δ := by
  classical
  unfold spacingWindow spaced spacingPairs
  simp only [decide_eq_true_eq,Finset.mem_filter,Finset.mem_product]
  push Not
  constructor
  · rintro ⟨⟨i,j⟩,⟨⟨hi,hj⟩,hne⟩,ht⟩
    have hh := (spacingPairTest_iff hm hτ hr (i,j)).mp ht
    exact ⟨i,hi,j,hj,hne,hh⟩
  · rintro ⟨i,hi,j,hj,hne,hh⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hne⟩,(spacingPairTest_iff hm hτ hr _).mpr hh⟩

def spacingWindowCost (keys : Finset ℕ) (T : ℕ) (c d m Δ : ℝ) : ℝ :=
  ∑ q ∈ spacingPairs keys,
    (4*((|slopeFactor T q*c|+|slopeFactor T q*d|)/m+Δ)+2)

theorem spacingWindow_BV (keys : Finset ℕ) (T : ℕ) (c d A B m Δ : ℝ)
    (hm : 0 < m) (hΔ : 0≤Δ) :
    eVariationOn (fun r => bitReal (spacingWindow keys T c d A B m Δ r)) (Icc (0:ℝ) 1)
      ≤ ENNReal.ofReal (spacingWindowCost keys T c d m Δ) := by
  classical
  let S := spacingPairs keys
  let cost (q : ℕ×ℕ) := 4*((|slopeFactor T q*c|+|slopeFactor T q*d|)/m+Δ)+2
  have hn (q : ℕ×ℕ) : 0 ≤ cost q := by dsimp [cost]; positivity
  have hd (x y : ℝ) (h : ∀ i ∈ S, spacingPairTest T c d A B m Δ i x =
      spacingPairTest T c d A B m Δ i y) :
      spacingWindow keys T c d A B m Δ x = spacingWindow keys T c d A B m Δ y := by
    apply Bool.eq_iff_iff.mpr
    simp only [spacingWindow,decide_eq_true_eq]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [h i hi]
  refine (finite_gate_variation S (spacingPairTest T c d A B m Δ)
    (spacingWindow keys T c d A B m Δ) (Icc 0 1) (fun x _ y _ h => hd x y h)).trans ?_
  unfold spacingWindowCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => hn q)]
  apply Finset.sum_le_sum
  intro q hq
  exact actual_witness_variation hm hΔ true

theorem spacingWindow_measurable (keys : Finset ℕ) (T : ℕ) (c d A B m Δ : ℝ) :
    Measurable (spacingWindow keys T c d A B m Δ) := by
  classical
  let tests (q : ↥(spacingPairs keys)) := spacingPairTest T c d A B m Δ q.val
  let f (v : ↥(spacingPairs keys) → Bool) := decide (∃ q, v q=true)
  have hm (q : ↥(spacingPairs keys)) : Measurable (tests q) := rhoWindow_measurable _ _ _ _ _ _ _
  have h : spacingWindow keys T c d A B m Δ = fun r => f (fun q => tests q r) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [spacingWindow,f,tests,Subtype.exists]
  rw [h]
  exact measurable_fin_aggregate tests f hm




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J : ℕ}

def massWindow (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ)
    (c d A B low Δ r : ℝ) : ℝ := by
  classical
  exact ∑ t ∈ (m.arrSpace Iᶜ).filter (fun t =>
    spacingWindow (keySet L Z) (∏ i, t i) c d A B low Δ r = true), arrW μ t

theorem massWindow_eq (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ)
    {c d A B low Δ r : ℝ} (hl : 0<low) (hτ : low≤A+B*r) (hr : r∈Icc (0:ℝ) 1) :
    massWindow m μ L I Z c d A B low Δ r =
      m.badMass μ L I Z (fracLine c d A B r) Δ := by
  unfold massWindow badMass
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => spacingWindow_iff hl hτ hr)

def massWindowGate (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ)
    (c d A B low Δ ε r : ℝ) : Bool :=
  decide (massWindow m μ L I Z c d A B low Δ r ≤ ε)

def massWindowCost (m : MarkBox K) (L : Fin K → Fin (J+1) → ℕ)
    (I : Finset (Fin K)) (Z : ℕ) (c d low Δ : ℝ) : ℝ :=
  ∑ t ∈ m.arrSpace Iᶜ, spacingWindowCost (keySet L Z) (∏ i, t i) c d low Δ

theorem massWindowGate_BV (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ)
    (c d A B low Δ ε : ℝ) (hlo : 0<low) (hΔ : 0≤Δ) :
    eVariationOn (fun r => bitReal (massWindowGate m μ L I Z c d A B low Δ ε r))
      (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (massWindowCost m L I Z c d low Δ) := by
  classical
  let S := m.arrSpace Iᶜ
  let test (t : ↥Iᶜ → ℕ) := spacingWindow (keySet L Z) (∏ i, t i) c d A B low Δ
  have hdet (x y : ℝ) (ht : ∀ t ∈ S, test t x = test t y) :
      massWindowGate m μ L I Z c d A B low Δ ε x=massWindowGate m μ L I Z c d A B low Δ ε y := by
    have he : S.filter (fun t => test t x=true)=S.filter (fun t => test t y=true) := by
      ext t
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hs => by rw [ht t hs])
    unfold massWindowGate massWindow
    change decide ((∑ t ∈ S.filter (fun t => test t x=true), arrW μ t) ≤ ε) = _
    rw [he]
  refine (finite_gate_variation S test (massWindowGate m μ L I Z c d A B low Δ ε)
    (Icc 0 1) (fun x _ y _ h => hdet x y h)).trans ?_
  unfold massWindowCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => by unfold spacingWindowCost; positivity)]
  exact Finset.sum_le_sum (fun t _ => spacingWindow_BV _ _ _ _ _ _ _ _ hlo hΔ)

theorem massWindowGate_measurable (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (I : Finset (Fin K)) (Z : ℕ)
    (c d A B low Δ ε : ℝ) :
    Measurable (massWindowGate m μ L I Z c d A B low Δ ε) := by
  classical
  let S := m.arrSpace Iᶜ
  let test (t : S) := spacingWindow (keySet L Z) (∏ i, t.val i) c d A B low Δ
  let F (v : S → Bool) := decide ((∑ t : S, if v t then arrW μ t.val else 0) ≤ ε)
  have he : massWindowGate m μ L I Z c d A B low Δ ε = fun r => F (fun t => test t r) := by
    funext r
    unfold massWindowGate massWindow F
    rw [Finset.sum_filter]
    congr 2
    rw [← Finset.sum_attach S]
    rfl
  rw [he]
  exact measurable_fin_aggregate test F (fun t => spacingWindow_measurable ..)




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

abbrev GoodIndex (n K : ℕ) := Fin (n+1) × {I : Finset (Fin K) // I.Nonempty}

def codeGateTest (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) (i : GoodIndex n K) (r : ℝ) : Bool :=
  let v := vertex c i.1
  let w := smallCompanion v
  let I := i.2.val
  let p := I.max' i.2.property
  massWindowGate m μ (listAt c i.1) I (Z p) w.1 w.2 v.1 v.2 low (Δ p) (ε p) r

def codeGoodMask (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low r : ℝ) : Bool := by
  classical
  exact decide (∀ i : GoodIndex n K, codeGateTest m μ Z Δ ε c low i r = true)

def codeGoodCost (m : MarkBox K) (Z : Fin K → ℕ)
    (Δ : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) : ℝ :=
  ∑ i : GoodIndex n K,
    let w := smallCompanion (vertex c i.1)
    let I := i.2.val
    let p := I.max' i.2.property
    massWindowCost m (listAt c i.1) I (Z p) w.1 w.2 low (Δ p)

theorem codeGoodCost_nonneg (m : MarkBox K) (Z : Fin K → ℕ)
    (Δ : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) (hlo : 0<low) (hΔ : ∀ i, 0≤Δ i) :
    0 ≤ codeGoodCost m Z Δ c low := by
  unfold codeGoodCost
  apply Finset.sum_nonneg
  intro i hi
  have hDi := hΔ (i.2.val.max' i.2.property)
  dsimp only
  unfold massWindowCost spacingWindowCost
  positivity

theorem codeGoodMask_BV (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) (hlo : 0<low) (hΔ : ∀ i, 0≤Δ i) :
    eVariationOn (fun r => bitReal (codeGoodMask m μ Z Δ ε c low r)) (Icc (0:ℝ) 1)
      ≤ ENNReal.ofReal (codeGoodCost m Z Δ c low) := by
  classical
  let T := codeGateTest m μ Z Δ ε c low
  have hdet (x y : ℝ) (h : ∀ i : GoodIndex n K, T i x=T i y) :
      codeGoodMask m μ Z Δ ε c low x=codeGoodMask m μ Z Δ ε c low y := by
    apply Bool.eq_iff_iff.mpr
    unfold codeGoodMask
    simp only [decide_eq_true_eq]
    apply forall_congr'
    intro i
    exact (congrArg (·=true) (h i)).to_iff
  refine (finite_gate_variation (univ : Finset (GoodIndex n K)) T
    (codeGoodMask m μ Z Δ ε c low) (Icc 0 1) (fun x _ y _ h =>
      hdet x y (fun i => h i (mem_univ _)))).trans ?_
  unfold codeGoodCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
    have hDi := hΔ (i.2.val.max' i.2.property)
    dsimp only
    unfold massWindowCost spacingWindowCost
    positivity)]
  exact Finset.sum_le_sum (fun i _ => massWindowGate_BV _ _ _ _ _ _ _ _ _ _ _ _ hlo (hΔ _))

theorem codeGoodMask_measurable (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) :
    Measurable (codeGoodMask m μ Z Δ ε c low) := by
  classical
  exact measurable_fin_aggregate (codeGateTest m μ Z Δ ε c low)
    (fun a => decide (∀ i : GoodIndex n K, a i=true)) (fun i => massWindowGate_measurable ..)

theorem codeGoodMask_iff (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low r : ℝ) (hr : r∈Icc (0:ℝ) 1)
    (hlo : 0<low) (hτ : ∀ j≤n, low≤tau r (vertex c j)) :
    codeGoodMask m μ Z Δ ε c low r=true ↔
      ∀ (j : Fin (n+1)) (I : {I : Finset (Fin K) // I.Nonempty}),
        let p := I.val.max' I.property
        m.badMass μ (listAt c j) I.val (Z p) (rhoSmall r (vertex c j)) (Δ p) ≤ ε p := by
  classical
  unfold codeGoodMask
  simp only [decide_eq_true_eq,Prod.forall]
  refine forall_congr' fun j => forall_congr' fun I => ?_
  dsimp [codeGateTest,massWindowGate]
  simp only [decide_eq_true_eq]
  rw [massWindow_eq m μ _ _ _ hlo (by
    simpa [tau,shearTau,mul_comm] using hτ j (Nat.le_of_lt_succ j.isLt)) hr]
  simp [fracLine,rhoSmall,tau,mul_comm]




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def firstResidueTest (a : ℕ) (c d A B low δ r : ℝ) : Bool :=
  let X := (a:ℝ)*c
  let Y := (a:ℝ)*d
  rhoWindow (windowWitnesses X Y low δ) X Y A B δ false r

theorem firstResidueTest_iff {a : ℕ} {c d A B low δ r : ℝ}
    (hlo : 0 < low) (ht : low ≤ A+B*r) (hr : r ∈ Icc (0:ℝ) 1) :
    firstResidueTest a c d A B low δ r = true ↔
      ∃ k : ℤ, |(a:ℝ)*fracLine c d A B r-(k:ℝ)| ≤ δ := by
  unfold firstResidueTest
  dsimp only
  rw [windowWitnesses_iff hlo ht hr false]
  simp only [Bool.false_eq_true,ite_false]
  have he : fracLine ((a:ℝ)*c) ((a:ℝ)*d) A B r = (a:ℝ)*fracLine c d A B r := by
    unfold fracLine
    simp only [div_eq_mul_inv]
    ring
  rw [he]

def firstWindow (multipliers : Finset ℕ) (c d A B low δ r : ℝ) : Bool :=
  decide (∀ a ∈ multipliers, firstResidueTest a c d A B low δ r = false)

theorem firstWindow_iff {multipliers : Finset ℕ} {c d A B low δ r : ℝ}
    (hm : 0 < low) (ht : low ≤ A+B*r) (hr : r ∈ Icc (0:ℝ) 1) :
    firstWindow multipliers c d A B low δ r = true ↔
      ∀ a ∈ multipliers, ∀ k : ℤ, δ < |(a:ℝ)*fracLine c d A B r-(k:ℝ)| := by
  unfold firstWindow
  simp only [decide_eq_true_eq,← Bool.not_eq_true,firstResidueTest_iff hm ht hr]
  push Not
  rfl

def firstWindowCost (A : Finset ℕ) (c d low δ : ℝ) : ℝ :=
  ∑ a ∈ A, (4*((|(a:ℝ)*c|+|(a:ℝ)*d|)/low+δ)+2)

theorem firstWindowCost_nonneg (A : Finset ℕ) (c d : ℝ) {low δ : ℝ}
    (hm : 0 < low) (hδ : 0 ≤ δ) : 0 ≤ firstWindowCost A c d low δ := by
  unfold firstWindowCost
  apply Finset.sum_nonneg
  intro a _
  positivity

theorem firstWindow_BV (S : Finset ℕ) (c d A B low δ : ℝ)
    (hm : 0 < low) (hδ : 0 ≤ δ) :
    eVariationOn (fun r => bitReal (firstWindow S c d A B low δ r)) (Icc (0:ℝ) 1) ≤
      ENNReal.ofReal (firstWindowCost S c d low δ) := by
  have hd (x y : ℝ) (h : ∀ a ∈ S,
      firstResidueTest a c d A B low δ x = firstResidueTest a c d A B low δ y) :
      firstWindow S c d A B low δ x = firstWindow S c d A B low δ y := by
    apply Bool.eq_iff_iff.mpr
    simp only [firstWindow,decide_eq_true_eq]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    rw [h a ha]
  refine (finite_gate_variation S (fun a => firstResidueTest a c d A B low δ)
    (firstWindow S c d A B low δ) (Icc 0 1) (fun x _ y _ h => hd x y h)).trans ?_
  let C (a : ℕ) : ℝ := 4*((|(a:ℝ)*c|+|(a:ℝ)*d|)/low+δ)+2
  have hn (a : ℕ) (_ : a ∈ S) : 0 ≤ C a := by dsimp [C]; positivity
  change _ ≤ ENNReal.ofReal (∑ a ∈ S, C a)
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  exact sum_le_sum (fun a _ => actual_witness_variation hm hδ false)

theorem firstWindow_measurable (S : Finset ℕ) (c d A B low δ : ℝ) :
    Measurable (firstWindow S c d A B low δ) := by
  let t (a : ↥S) := firstResidueTest a.val c d A B low δ
  let f (v : ↥S → Bool) := decide (∀ a, v a=false)
  have hm (a : ↥S) : Measurable (t a) := rhoWindow_measurable _ _ _ _ _ _ _
  have h : firstWindow S c d A B low δ = fun r => f (fun q => t q r) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [firstWindow,f,t,Subtype.forall]
  rw [h]
  exact measurable_fin_aggregate t f hm

variable {n W K J P : ℕ}

def codeFirstTest (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point)
    (low : ℝ) (j : Fin (n+1)) (r : ℝ) : Bool :=
  let z := vertex c j
  firstWindow (firstMultipliers (listAt c j) m.v1Level)
    (w j).1 (w j).2 z.1 z.2 low m.v1Width r

def codeFirstMask (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point) (low r : ℝ) :
    Bool := decide (∀ j : Fin (n+1), codeFirstTest m c w low j r = true)

def codeFirstCost (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point) (low : ℝ) : ℝ :=
  ∑ j : Fin (n+1), firstWindowCost (firstMultipliers (listAt c j) m.v1Level)
    (w j).1 (w j).2 low m.v1Width

theorem codeFirstCost_nonneg (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point)
    {low : ℝ} (hlo : 0 < low) : 0 ≤ codeFirstCost m c w low :=
  sum_nonneg fun j _ => firstWindowCost_nonneg _ _ _ hlo m.v1Width_pos.le

theorem codeFirstMask_BV (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point)
    {low : ℝ} (hlo : 0 < low) :
    eVariationOn (fun r => bitReal (codeFirstMask m c w low r)) (Icc (0:ℝ) 1) ≤
      ENNReal.ofReal (codeFirstCost m c w low) := by
  let T := codeFirstTest m c w low
  have hdet (x y : ℝ) (h : ∀ j, T j x = T j y) :
      codeFirstMask m c w low x = codeFirstMask m c w low y := by
    apply Bool.eq_iff_iff.mpr
    unfold codeFirstMask
    simp only [decide_eq_true_eq]
    apply forall_congr'
    intro j
    exact (congrArg (·=true) (h j)).to_iff
  refine (finite_gate_variation univ T (codeFirstMask m c w low) (Icc 0 1)
    (fun x _ y _ h => hdet x y (fun j => h j (mem_univ _)))).trans ?_
  unfold codeFirstCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => firstWindowCost_nonneg _ _ _ hlo m.v1Width_pos.le)]
  exact sum_le_sum (fun j _ => firstWindow_BV _ _ _ _ _ _ _ hlo m.v1Width_pos.le)

theorem codeFirstMask_measurable (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point)
    (low : ℝ) : Measurable (codeFirstMask m c w low) :=
  measurable_fin_aggregate (codeFirstTest m c w low)
    (fun a => decide (∀ i : Fin (n+1), a i=true)) (fun i => firstWindow_measurable ..)

theorem codeFirstMask_iff (m : MarkBox K) (c : (Code n W K (J+1) P)) (w : Fin (n+1) → Point)
    {low r : ℝ} (hlo : 0 < low) (hr : r ∈ Icc (0:ℝ) 1)
    (hτ : ∀ j ≤ n, low ≤ tau r (vertex c j)) :
    codeFirstMask m c w low r = true ↔
      ∀ j : Fin (n+1), ∀ a ∈ firstMultipliers (listAt c j) m.v1Level, ∀ k : ℤ,
        m.v1Width < |(a:ℝ)*(tau r (w j)/tau r (vertex c j))-(k:ℝ)| := by
  unfold codeFirstMask
  simp only [decide_eq_true_eq]
  refine forall_congr' fun j => ?_
  unfold codeFirstTest
  dsimp only
  rw [firstWindow_iff hlo (by
    simpa [tau,mul_comm] using hτ j (Nat.le_of_lt_succ j.isLt)) hr]
  simp [fracLine,tau,mul_comm]




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.BV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

def vertexRealA (c : (Code n W K (J+1) P)) (j : ℕ) : ℝ := (vertex c j).1
def vertexRealB (c : (Code n W K (J+1) P)) (j : ℕ) : ℝ := (vertex c j).2
def vertexRealG (c : (Code n W K (J+1) P)) (j : ℕ) : ℝ := denom c j

theorem placed_eq_physical {U V : ℝ} (hU:U≠0) (hV:V≠0) {z:RootRows}
    (hu:0<z.1.1) (hd:unitRow (start z) (complement z)) (w:Point) :
    placed U V (z.1.1/U) (z.2.1/V) (z.1.2/(z.1.1:ℝ)) (w.1,w.2) 0 =
      (place (start z) (complement z) w).1 ∧
    placed U V (z.1.1/U) (z.2.1/V) (z.1.2/(z.1.1:ℝ)) (w.1,w.2) 1 =
      (place (start z) (complement z) w).2 := by
  have hdet : (z.1.1:ℝ)*(z.2.2:ℝ)-(z.1.2:ℝ)*z.2.1=1 := by
    exact_mod_cast (unitRow_iff_arithmetic z).mp hd
  simpa only [place,start,complement,Int.cast_add,Int.cast_mul,Int.cast_natCast] using
    realRoot_exact_arithmetic hU hV (by exact_mod_cast hu.ne') hdet (w.1,w.2)

private theorem cast_exact_div {x : ℤ} {a : ℕ} (ha : 0<a) (h : (a:ℤ)∣x) :
    ((x/(a:ℤ):ℤ):ℝ)=(x:ℝ)/(a:ℝ) := by
  apply (eq_div_iff (by exact_mod_cast ha.ne' : (a:ℝ)≠0)).mpr
  exact_mod_cast Int.ediv_mul_cancel h

theorem grid_literalAngle (c : (Code n W K (J+1) P)) {U V : ℝ} (hU:0<U) (hV:0<V)
    (hprime : ∀ p ∈ alphabet c,p.Prime) {z:RootRows} (hz:z ∈ physicalRoots U V 1 16 1 2 c) :
    literalAngle (range n) (vertexRealA c) (vertexRealB c) (vertexRealG c)
      U V (z.1.1/U) (z.2.1/V) (z.1.2/(z.1.1:ℝ)) = realAngle c z := by
  obtain ⟨hp,hdvd⟩ := mem_physicalRoots.mp hz
  obtain ⟨hp',_,_,hd⟩ := (mem_plainRoots hV z).mp hp
  have hc (j : ℕ) := placed_eq_physical hU.ne' hV.ne' hp'.1 hd (vertex c j)
  rw [realAngle_eq_integerAngle hprime hdvd]
  unfold literalAngle integerAngle
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [Int.cast_sub,Int.cast_mul]
  rw [cast_exact_div (denom_pos c j) (denom_dvd_pos hprime hdvd hj'.le),
      cast_exact_div (denom_pos c (j+1)) (denom_dvd_pos hprime hdvd hj'),
      vertexRealG,vertexRealG]
  simp only [vertexRealA,vertexRealB,hc j,hc (j+1),posAt]
  ring

theorem complement_horizontal_translate (p w w' : Point)
    (hd : unitRow p w) (hd' : unitRow p w') (h0 : p.1 ≠ 0) :
    ∃ k:ℤ, (w'.1:ℝ)/(p.1:ℝ)=(w.1:ℝ)/(p.1:ℝ)+(k:ℝ) := by
  let k : ℤ := w'.1*w.2-w'.2*w.1
  refine ⟨k,?_⟩
  have he : w'.1=w.1+k*p.1 := by
    unfold unitRow at hd hd'
    dsimp only [k]
    linear_combination -w'.1*hd + w.1*hd'
  rw [he,Int.cast_add,Int.cast_mul,add_div,mul_div_cancel_right₀ _ (by exact_mod_cast h0)]

theorem spacingGate_single (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (p w : Point) (hp : p.1≠0) (hw : unitRow p w)
    (L : Fin K → Fin (J+1) → ℕ) :
    m.spacingGate μ Z Δ ε (p,L) ↔
      ∀ I : Finset (Fin K), ∀ hi : I.Nonempty,
        m.badMass μ L I (Z (I.max' hi)) ((w.1:ℝ)/p.1) (Δ (I.max' hi)) ≤ ε (I.max' hi) := by
  constructor
  · intro h
    exact h w hw
  · intro h w' hw' I hi
    obtain ⟨k,hk⟩ := complement_horizontal_translate p w w' hw hw' hp
    change m.badMass μ L I (Z (I.max' hi)) ((w'.1:ℝ)/p.1) (Δ (I.max' hi)) ≤ _
    rw [hk,badMass_translate]
    exact h I hi



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.BV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

theorem grid_tau {z : RootRows} (hu : 0<z.1.1) (v : Point) :
    tau ((z.1.2:ℝ)/(z.1.1:ℝ)) v = ((place (start z) (complement z) v).1:ℝ)/(z.1.1:ℝ) := by
  have hu' : (z.1.1:ℝ)≠0 := by exact_mod_cast hu.ne'
  simp only [tau,place,start,complement,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  field_simp

theorem grid_rhoSmall {z : RootRows} (hu : 0<z.1.1) (v : Point) :
    rhoSmall ((z.1.2:ℝ)/(z.1.1:ℝ)) v =
      ((place (start z) (complement z) (smallCompanion v)).1:ℝ) /
        ((place (start z) (complement z) v).1:ℝ) := by
  have hu' : (z.1.1:ℝ)≠0 := by exact_mod_cast hu.ne'
  rw [rhoSmall,grid_tau hu,grid_tau hu,div_div_div_cancel_right₀ hu']

theorem grid_norm_box {z : RootRows} {U V:ℝ} (hU : 0<U) (hV : 0<V)
    (hu : 0<z.1.1) (hd : unitRow (start z) (complement z)) (v : Point) :
    (sx v.1 v.2 ((z.1.2:ℝ)/(z.1.1:ℝ)) ((z.1.1:ℝ)/U) ∈ Icc (1:ℝ) 16 ∧
     sy (U*V) ((z.2.1:ℝ)/V) v.1 v.2 ((z.1.2:ℝ)/(z.1.1:ℝ)) ((z.1.1:ℝ)/U) ∈ Icc (1:ℝ) 2) ↔
    (U≤((place (start z) (complement z) v).1:ℝ) ∧ ((place (start z) (complement z) v).1:ℝ)≤16*U) ∧
    (V≤((place (start z) (complement z) v).2:ℝ) ∧ ((place (start z) (complement z) v).2:ℝ)≤2*V) := by
  have he := placed_eq_physical hU.ne' hV.ne' hu hd v
  rw [placed_x] at he
  rw [placed_y hV.ne'] at he
  rw [←he.1,←he.2]
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨⟨ha,hb⟩,⟨hc,hd'⟩⟩
  · exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left ha hU.le],
      by nlinarith [mul_le_mul_of_nonneg_left hb hU.le]⟩,
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hc hV.le],
      by nlinarith [mul_le_mul_of_nonneg_left hd' hV.le]⟩⟩
  · exact ⟨⟨(le_mul_iff_one_le_right hU).mp ha,
      (le_of_mul_le_mul_left (by simpa only [mul_comm (16:ℝ)] using hb) hU)⟩,
      ⟨(le_mul_iff_one_le_right hV).mp hc,
      (le_of_mul_le_mul_left (by simpa only [mul_comm (2:ℝ)] using hd') hV)⟩⟩

theorem grid_tau_box {z : RootRows} {U : ℝ} (_hU : 0<U) (hu : 0<z.1.1)
    (ha : U≤(z.1.1:ℝ)) (hb : (z.1.1:ℝ)≤16*U) {v : Point}
    (hlo : U≤((place (start z) (complement z) v).1:ℝ))
    (hhi : ((place (start z) (complement z) v).1:ℝ)≤16*U) :
    tau ((z.1.2:ℝ)/(z.1.1:ℝ)) v ∈ Icc (1/16:ℝ) 16 := by
  have hu' : (0:ℝ)<(z.1.1:ℝ) := by exact_mod_cast hu
  rw [grid_tau hu]
  exact ⟨(le_div_iff₀ hu').mpr (by linarith),(div_le_iff₀ hu').mpr (by linarith)⟩

theorem codeGoodMask_grid (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) {z : RootRows} {low : ℝ}
    (hlo : 0<low) (hu : 0<z.1.1) (hc : z.1.2<z.1.1)
    (hd : unitRow (start z) (complement z))
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hτ : ∀ j≤n, low≤tau ((z.1.2:ℝ)/(z.1.1:ℝ)) (vertex c j)) :
    codeGoodMask m μ Z Δ ε c low ((z.1.2:ℝ)/(z.1.1:ℝ)) = true ↔
      ∀ j≤n, m.spacingGate μ Z Δ ε (posAt c z j,listAt c j) := by
  have hu' : (0:ℝ)<(z.1.1:ℝ) := by exact_mod_cast hu
  have hr : ((z.1.2:ℝ)/(z.1.1:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hu').mpr (by exact_mod_cast hc.le)⟩
  rw [codeGoodMask_iff m μ Z Δ ε c low _ hr hlo hτ]
  simp_rw [grid_rhoSmall hu,Subtype.forall]
  have hp (j : ℕ) (hj : j≤n) : (posAt c z j).1≠0 := by
    have hh := hτ j hj
    rw [grid_tau hu] at hh
    have hpos := (lt_div_iff₀ hu').mp (hlo.trans_le hh)
    change (place (start z) (complement z) (vertex c j)).1 ≠ 0
    exact_mod_cast (show ((place (start z) (complement z) (vertex c j)).1:ℝ)≠0 from (show (0:ℝ)<_ by simpa using hpos).ne')
  have hw (j : ℕ) (hj:j≤n) :
      unitRow (posAt c z j) (place (start z) (complement z) (smallCompanion (vertex c j))) := by
    change crossV _ _=1
    rw [posAt,place_cross hd]
    exact (smallCompanion_spec (hprim j hj)).1
  constructor
  · intro h j hj
    exact (spacingGate_single m μ Z Δ ε _ _ (hp j hj) (hw j hj) _).mpr
      (h ⟨j,Nat.lt_succ_of_le hj⟩)
  · intro h j
    exact (spacingGate_single m μ Z Δ ε _ _ (hp j (Nat.le_of_lt_succ j.isLt))
      (hw j (Nat.le_of_lt_succ j.isLt)) _).mp (h j (Nat.le_of_lt_succ j.isLt))



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.BV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

def v1CodeMask (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low r : ℝ) : Bool :=
  codeFirstMask m c (fun j => smallCompanion (vertex c j)) low r &&
    codeGoodMask m μ Z Δ ε c low r

def v1CodeCost (m : MarkBox K) (Z : Fin K → ℕ)
    (Δ : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) : ℝ :=
  codeFirstCost m c (fun j => smallCompanion (vertex c j)) low + codeGoodCost m Z Δ c low

theorem v1CodeCost_nonneg (m : MarkBox K) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (c : (Code n W K (J+1) P)) {low : ℝ} (hlo : 0 < low) (hΔ : ∀ i, 0 ≤ Δ i) :
    0 ≤ v1CodeCost m Z Δ c low :=
  (add_nonneg) (codeFirstCost_nonneg _ _ _ hlo) (codeGoodCost_nonneg _ _ _ _ _ hlo hΔ)

theorem v1CodeMask_BV (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ)
    (hlo : 0 < low) (hΔ : ∀ i, 0 ≤ Δ i) :
    eVariationOn (fun r => bitReal (v1CodeMask m μ Z Δ ε c low r)) (Set.Icc (0:ℝ) 1) ≤
      ENNReal.ofReal (v1CodeCost m Z Δ c low) := by
  let f := codeFirstMask m c (fun j => smallCompanion (vertex c j)) low
  let g := codeGoodMask m μ Z Δ ε c low
  let test (b : Bool) (r : ℝ) : Bool := if b then f r else g r
  have hdet (x y : ℝ) (h : ∀ b ∈ (univ : Finset Bool), test b x = test b y) :
      v1CodeMask m μ Z Δ ε c low x = v1CodeMask m μ Z Δ ε c low y := by
    change (f x && g x) = (f y && g y)
    have hf : f x = f y := by simpa only [test,ite_true] using h true (mem_univ true)
    have hg : g x = g y := by simpa only [test,Bool.false_eq_true,ite_false] using h false (mem_univ false)
    rw [hf,hg]
  refine (finite_gate_variation univ test (v1CodeMask m μ Z Δ ε c low) (Icc 0 1)
    (fun x _ y _ h => hdet x y h)).trans ?_
  rw [Fintype.sum_bool]
  simp only [test,Bool.false_eq_true,ite_false,ite_true]
  unfold v1CodeCost
  rw [ENNReal.ofReal_add (codeFirstCost_nonneg _ _ _ hlo) (codeGoodCost_nonneg _ _ _ _ _ hlo hΔ)]
  exact add_le_add (codeFirstMask_BV m c _ hlo) (codeGoodMask_BV m μ Z Δ ε c low hlo hΔ)

theorem v1CodeMask_measurable (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (low : ℝ) :
    Measurable (v1CodeMask m μ Z Δ ε c low) := by
  unfold v1CodeMask
  exact measurable_of_finite (f := fun p : Bool×Bool => p.1 && p.2) |>.comp
    ((codeFirstMask_measurable m c _ low).prodMk (codeGoodMask_measurable m μ Z Δ ε c low))

set_option maxHeartbeats 1200000 in
theorem codeFirstMask_grid (m : MarkBox K) (c : (Code n W K (J+1) P)) {z : RootRows} {low : ℝ}
    (hlo : 0<low) (hu : 0<z.1.1) (hc : z.1.2<z.1.1)
    (hd : unitRow (start z) (complement z))
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hτ : ∀ j≤n, low≤tau ((z.1.2:ℝ)/(z.1.1:ℝ)) (vertex c j)) :
    codeFirstMask m c (fun j => smallCompanion (vertex c j)) low
      ((z.1.2:ℝ)/(z.1.1:ℝ)) = true ↔
      ∀ j≤n, firstGate m.v1Level m.v1Width (posAt c z j,listAt c j) := by
  have hu' : (0:ℝ)<(z.1.1:ℝ) := by exact_mod_cast hu
  have hr : ((z.1.2:ℝ)/(z.1.1:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hu').mpr (by exact_mod_cast hc.le)⟩
  rw [codeFirstMask_iff m c _ hlo hr hτ]
  change (∀ j : Fin (n+1), ∀ a ∈ firstMultipliers (listAt c j) m.v1Level, ∀ k : ℤ,
    m.v1Width < |(a:ℝ)*rhoSmall ((z.1.2:ℝ)/(z.1.1:ℝ)) (vertex c j)-(k:ℝ)|) ↔ _
  simp_rw [grid_rhoSmall hu]
  have hp (j : ℕ) (hj : j≤n) : 0 < (posAt c z j).1 := by
    have hh := hτ j hj
    rw [grid_tau hu] at hh
    have hpos := (le_div_iff₀ hu').mp hh
    change 0 < (place (start z) (complement z) (vertex c j)).1
    exact_mod_cast (show 0 < ((place (start z) (complement z) (vertex c j)).1:ℝ) from
      (mul_pos hlo hu').trans_le hpos)
  have hw (j : ℕ) (hj:j≤n) :
      unitRow (posAt c z j) (place (start z) (complement z) (smallCompanion (vertex c j))) := by
    change crossV _ _=1
    rw [posAt,place_cross hd]
    exact (smallCompanion_spec (hprim j hj)).1
  constructor
  · intro h j hj
    let x : PhysicalState K J := (posAt c z j,listAt c j)
    let w : Point := place (start z) (complement z) (smallCompanion (vertex c j))
    have hs : unitRow x.1 w := hw j hj
    have hx : 0 < x.1.1 := hp j hj
    change firstGate m.v1Level m.v1Width x
    rw [firstGate_eval m.v1Level m.v1Width (x:=x) (w:=w) hs hx]
    exact h ⟨j,Nat.lt_succ_of_le hj⟩
  · intro h j
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    let x : PhysicalState K J := (posAt c z j.val,listAt c j.val)
    let w : Point := place (start z) (complement z) (smallCompanion (vertex c j.val))
    have hs : unitRow x.1 w := hw j.val hj
    have hx : 0 < x.1.1 := hp j.val hj
    have hh : firstGate m.v1Level m.v1Width x := h j.val hj
    rw [firstGate_eval m.v1Level m.v1Width (x:=x) (w:=w) hs hx] at hh
    exact hh

theorem v1CodeMask_grid (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) {z : RootRows} {low : ℝ}
    (hlo : 0<low) (hu : 0<z.1.1) (hc : z.1.2<z.1.1)
    (hd : unitRow (start z) (complement z))
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hτ : ∀ j≤n, low≤tau ((z.1.2:ℝ)/(z.1.1:ℝ)) (vertex c j)) :
    v1CodeMask m μ Z Δ ε c low ((z.1.2:ℝ)/(z.1.1:ℝ)) = true ↔
      ∀ j≤n, m.v1LocalGate μ Z Δ ε (posAt c z j,listAt c j) := by
  rw [v1CodeMask,Bool.and_eq_true,codeFirstMask_grid m c hlo hu hc hd hprim hτ,
    codeGoodMask_grid m μ Z Δ ε c hlo hu hc hd hprim hτ]
  constructor
  · rintro ⟨h,g⟩ j hj
    exact ⟨h j hj,g j hj⟩
  · intro h
    exact ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩




end SmoothPred.V2.PhaseBV
end

end


section
namespace SmoothPred.V5
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.CResidual.C4 SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ}




theorem goodSlope_of_first_family (m : MarkBox K) (l : SourceList K J)
    (pick : Fin K → Fin (J+1)) (ρ : ℝ) (hprod : 0 < sharedKey l pick)
    (h : ∀ a ∈ firstMultipliers l m.v1Level, ∀ k : ℤ,
      m.v1Width < |(a:ℝ)*ρ-(k:ℝ)|) :
    GoodSlope ((sharedKey l pick:ℝ)*ρ) (m.B:ℝ) := by
  intro q hq hq' k
  have hq'' : q ≤ m.v1Level := by
    unfold v1Level
    exact Nat.le_floor hq'
  have hmem : q*sharedKey l pick ∈ firstMultipliers l m.v1Level := by
    unfold firstMultipliers
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨(q,pick),mem_product.mpr ⟨mem_Icc.mpr ⟨hq,hq''⟩,mem_univ _⟩,rfl⟩,
      Nat.mul_pos hq hprod⟩
  simpa only [v1Width,Nat.cast_mul,mul_assoc] using h _ hmem k

theorem code_v1_goodSlope {n W P : ℕ} (m : MarkBox K)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (c : D5.Code n W K (J+1) P) {low ρ : ℝ} (hlo : 0 < low) (hr : ρ ∈ Set.Icc 0 1)
    (hτ : ∀ j ≤ n, low ≤ tau ρ (vertex c j))
    (hmask : v1CodeMask m μ Z Δ ε c low ρ = true)
    (j : Fin (n+1)) (pick : Fin K → Fin (J+1)) (hprod : 0 < sharedKey (listAt c j) pick) :
    GoodSlope ((sharedKey (listAt c j) pick:ℝ)*
      (tau ρ (smallCompanion (vertex c j))/tau ρ (vertex c j))) (m.B:ℝ) := by
  rw [v1CodeMask,Bool.and_eq_true] at hmask
  have hmask' := hmask.1
  exact goodSlope_of_first_family m (listAt c j) pick _ hprod
    ((codeFirstMask_iff m c (fun i => smallCompanion (vertex c i)) hlo hr hτ).mp hmask' j)

theorem physical_v1_goodSlope (m : MarkBox K) (x : PhysicalState K J)
    {w : Point} (hw : unitRow x.1 w) (hx : 0 < x.1.1)
    (pick : Fin K → Fin (J+1)) (hprod : 0 < sharedKey x.2 pick)
    (hgate : firstGate m.v1Level m.v1Width x) :
    GoodSlope ((sharedKey x.2 pick:ℝ)*((w.1:ℝ)/x.1.1)) (m.B:ℝ) :=
  goodSlope_of_first_family m x.2 pick _ hprod
    ((firstGate_eval m.v1Level m.v1Width hw hx).mp hgate)

theorem cross_slope {ρ : ℝ} {z p : Point} (hz : 0 < tau ρ z) (hp : 0 < tau ρ p) :
    (crossV z p:ℝ) = tau ρ z*tau ρ p*((p.2:ℝ)/tau ρ p-(z.2:ℝ)/tau ρ z) := by
  rw [mul_sub]
  have h1 : tau ρ z*tau ρ p*((p.2:ℝ)/tau ρ p) = tau ρ z*(p.2:ℝ) := by
    field_simp [hp.ne']
  have h2 : tau ρ z*tau ρ p*((z.2:ℝ)/tau ρ z) = tau ρ p*(z.2:ℝ) := by
    field_simp [hz.ne']
  rw [h1,h2]
  unfold tau crossV
  push_cast
  ring

private theorem slope_block_bounds {B G ρ : ℝ} {D : ℤ} {z p : Point}
    (_hB : 0 < B) (hG : 1 ≤ G) (_hD : 0 < D)
    (hz : tau ρ z ∈ Set.Icc (1/16) 16) (hp : tau ρ p ∈ Set.Icc (1/16) 16)
    (hclose : |(p.2:ℝ)/tau ρ p-(z.2:ℝ)/tau ρ z| ≤ (D:ℝ)*B*G) :
    |(crossV z p:ℝ)| ≤ (D:ℝ)*B*(256*G) ∧ |tau ρ p/tau ρ z| ≤ 256*G := by
  have hz' : 0 < tau ρ z := (by norm_num : (0:ℝ)<1/16).trans_le hz.1
  have hp' : 0 < tau ρ p := (by norm_num : (0:ℝ)<1/16).trans_le hp.1
  constructor
  · rw [cross_slope hz' hp',abs_mul,abs_of_pos (mul_pos hz' hp')]
    have hC : tau ρ z*tau ρ p ≤ 256 := by
      exact (mul_le_mul hz.2 hp.2 hp'.le (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul hC hclose (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [abs_of_nonneg (div_nonneg hp'.le hz'.le)]
    apply (div_le_iff₀ hz').mpr
    have h := mul_le_mul (show (256:ℝ)≤256*G by linarith) hz.1
      (by norm_num) (by positivity : 0≤256 * G)
    linarith only [h,hp.2]




theorem c4_box_of_code_v1 {n W P : ℕ} (m : MarkBox K)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (c : D5.Code n W K (J+1) P) {ρ G : ℝ} (hr : ρ ∈ Set.Icc 0 1)
    (hτ : ∀ j ≤ n, tau ρ (vertex c j) ∈ Set.Icc (1/16) 16)
    (hmask : v1CodeMask m μ Z Δ ε c (1/16) ρ = true)
    (hB : 32 ≤ m.B) (hG : 1 ≤ G)
    (j : Fin (n+1)) (hprim : IsCoprime (vertex c j).1 (vertex c j).2)
    (pick : Fin K → Fin (J+1)) (hprod : 0 < sharedKey (listAt c j) pick) :
    let D : ℤ := sharedKey (listAt c j) pick
    let z := vertex c j
    ∃ (u v : Point) (r s : ℝ),
      L5Kernel.det u v = D ∧ Shape (m.B:ℝ) (12*(256*G)^2) r s ∧
      (∀ p : Point, D ∣ crossV z p → tau ρ p ∈ Set.Icc (1/16) 16 →
        |(p.2:ℝ)/tau ρ p-(z.2:ℝ)/tau ρ z| ≤ (D:ℝ)*(m.B:ℝ)*G →
        Placed u v p r s) ∧
      (∃ a b : ℝ, |a| ≤ 6*(256*G) ∧ |b| ≤ 6*(256*G) ∧ ∀ t : Point,
        tau ρ (frame u v t)/tau ρ z = a*((t.1:ℝ)/r)+b*((t.2:ℝ)/s)) := by
  dsimp only
  let z := vertex c j
  let w := smallCompanion z
  let D : ℤ := sharedKey (listAt c j) pick
  have hB' : (32:ℝ) ≤ m.B := by exact_mod_cast hB
  have hD : 0 < D := Int.natCast_pos.mpr hprod
  have hz : tau ρ z ∈ Set.Icc (1/16) 16 := hτ _ (Nat.le_of_lt_succ j.isLt)
  have hgood := code_v1_goodSlope m μ Z Δ ε c (by norm_num) hr
    (fun i hi => (hτ i hi).1) hmask j pick hprod
  obtain ⟨u,v,r,s,hd,hs,hplace,hlinear⟩ := c4_physical_box hB' (by linarith : 1≤256*G)
    hD (smallCompanion_spec hprim).1 ((by norm_num : (0:ℝ)<1/16).trans_le hz.1)
    (show GoodSlope ((D:ℝ)*(tau ρ w/tau ρ z)) m.B from by simpa only [D,Int.cast_natCast] using hgood)
  refine ⟨u,v,r,s,hd,hs,?_,hlinear⟩
  intro p hdiv hp hclose
  have hh := slope_block_bounds (by linarith : (0:ℝ) < m.B) hG hD hz hp hclose
  exact hplace p hdiv hh.1 hh.2



end
end SmoothPred.V5

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Count SmoothPred.V2.BV SmoothPred.V5

private theorem intervalIntegrable_of_measurable_bounded {f : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hm : Measurable f) (hM : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht => hM t ⟨ht.1.le,ht.2⟩

private theorem measurable_intervalMean {X : Type*} [MeasurableSpace X]
    {G : X → ℝ → ℂ} {g h : ℝ} (hgh : g ≤ h)
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun x => ∫ t in g..h, G x t) := by
  simpa only [intervalIntegral.integral_of_le hgh] using
    (hG.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc g h))).measurable

private theorem measurable_tMean {F : ℝ → ℝ → ℝ → ℂ} {g h : ℝ}
    (hgh : g ≤ h) (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    Measurable (Function.uncurry (tMean g h F)) := by
  have hh : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.2 p.1.2) :=
    hF.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2,p.1.2)) by fun_prop)
  exact measurable_intervalMean (g := g) (h := h) (G := fun (p : ℝ × ℝ) t => F p.1 t p.2) hgh hh



structure BoxIntegrable (a b g h : ℝ) (F : ℝ → ℝ → ℝ → ℂ) : Prop where
  inner : ∀ s ∈ Icc a b, ∀ ρ ∈ Icc (0:ℝ) 1,
    IntervalIntegrable (fun t => F s t ρ) volume g h
  middle : ∀ s ∈ Icc a b, IntervalIntegrable (tMean g h F s) volume 0 1
  outer : IntervalIntegrable (rhoMean (tMean g h F)) volume a b

theorem boxIntegrable_bounded {a b g h M : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hab : a ≤ b) (hgh : g ≤ h) (hM : 0 ≤ M)
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, ‖F s t ρ‖ ≤ M) :
    BoxIntegrable a b g h F := by
  have hTρ (s : ℝ) (hs : s ∈ Icc a b) (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun t => F s t ρ) volume g h :=
    intervalIntegrable_of_measurable_bounded hgh
      (hF.comp (show Measurable (fun t : ℝ => (s,t,ρ)) by fun_prop))
      (fun t ht => hbound s hs t ht ρ hρ)
  have hTbound (s : ℝ) (hs : s ∈ Icc a b) (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
      ‖tMean g h F s ρ‖ ≤ M*(h-g) := by
    unfold tMean
    have hm (t : ℝ) (ht : t ∈ Ι g h) : ‖F s t ρ‖ ≤ M := by
      rw [Set.uIoc_of_le hgh] at ht
      exact hbound s hs t ⟨ht.1.le,ht.2⟩ ρ hρ
    simpa only [abs_of_nonneg (sub_nonneg.mpr hgh)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hm
  have hTmeas := measurable_tMean hgh hF
  have hR (s : ℝ) (hs : s ∈ Icc a b) :
      IntervalIntegrable (tMean g h F s) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (by norm_num)
      (hTmeas.comp (show Measurable (fun r : ℝ => (s,r)) by fun_prop))
      (fun r hr => hTbound s hs r hr)
  have hRbound (s : ℝ) (hs : s ∈ Icc a b) :
      ‖rhoMean (tMean g h F) s‖ ≤ M*(h-g) := by
    unfold rhoMean
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=M*(h-g)) (f:=tMean g h F s)
      (fun r hr => hTbound s hs r (by
        rw [Set.uIoc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)] at hr
        exact ⟨hr.1.le,hr.2⟩))
    simpa using hh
  exact ⟨hTρ,hR,intervalIntegrable_of_measurable_bounded hab
    (measurable_intervalMean (by norm_num) hTmeas) hRbound⟩

theorem integralPath_congr {a b g h : ℝ} (hab : a ≤ b) (hgh : g ≤ h)
    {F G : ℝ → ℝ → ℝ → ℂ}
    (he : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, F s t ρ = G s t ρ) :
    integralPath a b g h F = integralPath a b g h G := by
  unfold integralPath
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  intro s hs
  unfold rhoMean
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  intro r hr
  unfold tMean
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hgh]
  intro t ht
  exact he s hs t ht r hr

theorem integralPath_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ → ℝ → ℂ)
    {a b g h : ℝ} (hab : a ≤ b) (hgh : g ≤ h)
    (hF : ∀ i ∈ S, BoxIntegrable a b g h (f i)) :
    integralPath a b g h (fun s t r => ∑ i ∈ S, f i s t r) =
      ∑ i ∈ S, integralPath a b g h (f i) := by
  unfold integralPath
  rw [← intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).outer)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  intro s hs
  unfold rhoMean
  change (∫ r in (0:ℝ)..1, tMean g h (fun s t r => ∑ i ∈ S, f i s t r) s r) =
    ∑ i ∈ S, ∫ r in (0:ℝ)..1, tMean g h (f i) s r
  rw [← intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).middle s hs)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  intro r hr
  unfold tMean
  exact intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).inner s hs r hr)

theorem integralPath_const_smul {a b g h : ℝ} (w : ℝ) (F : ℝ → ℝ → ℝ → ℂ) :
    integralPath a b g h (fun s t r => w • F s t r) = w • integralPath a b g h F := by
  unfold integralPath rhoMean tMean
  simp_rw [intervalIntegral.integral_smul]

theorem integralPath_const_mul {a b g h : ℝ} (w : ℂ) (F : ℝ → ℝ → ℝ → ℂ) :
    integralPath a b g h (fun s t r => w * F s t r) = w * integralPath a b g h F := by
  unfold integralPath rhoMean tMean
  simp_rw [intervalIntegral.integral_const_mul]

variable {n R K J P q : ℕ} [NeZero q]

theorem integralPath_drawnContribution (a b g h : ℝ) (c : (D5.Code n R K (J+1) P)) (draw : Draw P)
    (z : ℂ) (F : ℝ → ℝ → ℝ → ℂ) :
    integralPath a b g h (fun s t r => drawnContribution c draw (z * F s t r)) =
      drawnContribution c draw (z * integralPath a b g h F) := by
  classical
  by_cases hA : lineDrawAllows c draw
  · simp only [drawnContribution,hA,ite_true]
    rw [integralPath_const_smul,integralPath_const_mul]
  · simp [drawnContribution,hA,integralPath,rhoMean,tMean]

set_option maxHeartbeats 4000000 in



theorem signed_model_eq_integrated_moment (hR : 1 ≤ R) (hn : 0 < n)
    (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (hBands : ∀ i p, p ∈ Bands i → p.Prime)
    (hDisj : ∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (ν : Fin K → ℝ) (d β U V : ℝ) (a : ℤ) (ξ : ℕ → ℂ)
    (F : (D5.Code n R K (J+1) P) → ℝ → ℝ → ℝ → ℂ)
    (hMeas : ∀ c ∈ compatibleCodes Bands (slotEdge box shared),
      Measurable (fun p : ℝ × ℝ × ℝ => F c p.1 p.2.1 p.2.2))
    (hEval : ∀ c ∈ compatibleCodes Bands (slotEdge box shared),
      ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
        F c s t ρ = modelTest gate U V β c s t ρ) :
    (∑ c ∈ compatibleCodes Bands (slotEdge box shared), ∑ γ : (DetOneRows (ZMod q)),
        coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ * modelAtom 1 16 1 2 q c (F c)) =
      modAverageFactor q • (∑ γ : (DetOneRows (ZMod q)), ∑ draw : Draw P,
        lineDrawMass (tagSize (P:=P)) • integralPath 1 16 1 2 (fun s t ρ =>
          modelMoment n R Bands box shared gate draw ν d β U V s t ρ a ξ γ)) := by
  classical
  let C : Finset (D5.Code n R K (J+1) P) := codes Bands (slotEdge box shared)
  let coeff (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) := coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ
  rw [signed_model_eq_expected Bands (slotEdge box shared) hn hBands ν d ξ
    (modularPhase a) (fun _ _ => 1) (fun c _ => F c) 1 16 1 2]
  apply congrArg (fun z : ℂ => modAverageFactor q • z)
  apply Finset.sum_congr rfl
  intro γ hγ
  apply Finset.sum_congr rfl
  intro draw hdraw
  let term (c : (D5.Code n R K (J+1) P)) (s t r : ℝ) := drawnContribution c draw (coeff c γ * F c s t r)
  have hTerm (c : (D5.Code n R K (J+1) P)) (hc : c ∈ C) : BoxIntegrable 1 16 1 2 (term c) := by
    by_cases hL : lineDrawAllows c draw
    · have hcL := (mem_codes _ _ _).mp hc
      have hap := alphabet_satisfies hn hcL.slots hBands
      have hcC : c ∈ compatibleCodes Bands (slotEdge box shared) :=
        mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
      apply boxIntegrable_bounded (M:=‖lineDrawMass (tagSize (P:=P))‖*‖coeff c γ‖)
        (by norm_num) (by norm_num) (by positivity)
      · unfold term
        simp only [drawnContribution,hL,ite_true,Complex.real_smul]
        exact ((hMeas c hcC).const_mul _).const_mul _
      · intro s hs t ht ρ hρ
        unfold term
        simp only [drawnContribution,hL,ite_true,norm_smul,norm_mul]
        rw [hEval c hcC s hs t ht ρ hρ]
        have hNorm := modelTest_norm_le_one gate U V β c s t ρ
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hNorm
    · have hzero : term c = fun _ _ _ => 0 := by funext s t r; simp [term,drawnContribution,hL]
      rw [hzero]
      apply boxIntegrable_bounded (M:=0) (by norm_num) (by norm_num) le_rfl
      · exact measurable_const
      · simp
  calc
    _ = ∑ c ∈ C, integralPath 1 16 1 2 (term c) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact (integralPath_drawnContribution 1 16 1 2 c draw (coeff c γ) (F c)).symm
    _ = integralPath 1 16 1 2 (fun s t r => ∑ c ∈ C, term c s t r) :=
      (integralPath_finset_sum C term (by norm_num) (by norm_num) hTerm).symm
    _ = _ := by
      rw [← integralPath_const_smul]
      apply integralPath_congr (by norm_num) (by norm_num)
      intro s hs t ht ρ hρ
      rw [modelMoment_draw_eq hR Bands box shared hDisj gate draw ν d β U V s t ρ a ξ γ]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases hL : lineDrawAllows c draw
      · have hcL := (mem_codes _ _ _).mp hc
        have hap := alphabet_satisfies hn hcL.slots hBands
        have hcC := mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
        change drawnContribution c draw (coeff c γ * F c s t ρ) = _
        rw [hEval c hcC s hs t ht ρ hρ]
      · simp [term,drawnContribution,hL]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V5 Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J P : ℕ}

def supportedDrawMatrix (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) : (Matrix (ι × Draw P) (ι × Draw P) ℂ) :=
  heldBlock (P:=P) u * drawDiagonal (P:=P) A * heldBlock (P:=P) u

def transportedDrawMatrix (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) : (Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × (Finset (PrimeTag P)) × Draw P) ℂ) :=
  maskEmbed (P:=P) u * drawDiagonal (P:=P) A * (maskEmbed (P:=P) u)ᴴ

theorem heldBlock_idempotent (u : ι → (D5.PhysicalState K J)) :
    (heldBlock (P:=P) u) * heldBlock (P:=P) u = heldBlock (P:=P) u := by
  calc
    _ = (maskEmbed (P:=P) u)ᴴ * maskEmbed (P:=P) u * heldBlock (P:=P) u := by rw [maskEmbed_gram]
    _ = (maskEmbed (P:=P) u)ᴴ * (maskEmbed (P:=P) u * heldBlock (P:=P) u) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [maskEmbed_mul_heldBlock,maskEmbed_gram]

theorem heldBlock_mul_supportedDrawMatrix (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) :
    heldBlock (P:=P) u * supportedDrawMatrix (P:=P) u A = supportedDrawMatrix (P:=P) u A := by
  unfold supportedDrawMatrix
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,heldBlock_idempotent]

theorem maskEmbed_power (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (n : ℕ) :
    (transportedDrawMatrix (P:=P) u A)^n * maskEmbed (P:=P) u =
      maskEmbed (P:=P) u * (supportedDrawMatrix (P:=P) u A)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,← Matrix.mul_assoc]
    have h := maskEmbed_intertwine (P:=P) u A
    unfold transportedDrawMatrix supportedDrawMatrix
    rw [h]

theorem heldBlock_mulVec_pow (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (n : ℕ)
    {y : (ι × Draw P) → ℂ} (hy : heldBlock (P:=P) u *ᵥ y=y) :
    heldBlock (P:=P) u *ᵥ ((supportedDrawMatrix (P:=P) u A)^n *ᵥ y) =
      (supportedDrawMatrix (P:=P) u A)^n *ᵥ y := by
  cases n with
  | zero => simpa using hy
  | succ n =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec _ (heldBlock (P:=P) u) (supportedDrawMatrix (P:=P) u A),heldBlock_mul_supportedDrawMatrix]



theorem maskEmbed_moment (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (n : ℕ)
    {x : (ι × Draw P) → ℂ} (hx : heldBlock (P:=P) u *ᵥ x=x) :
    star (maskEmbed (P:=P) u *ᵥ x) ⬝ᵥ ((transportedDrawMatrix (P:=P) u A)^n *ᵥ (maskEmbed (P:=P) u *ᵥ x)) =
      star x ⬝ᵥ ((supportedDrawMatrix (P:=P) u A)^n *ᵥ x) := by
  rw [Matrix.mulVec_mulVec,maskEmbed_power,← Matrix.mulVec_mulVec]
  exact maskEmbed_inner u x _ (heldBlock_mulVec_pow u A n hx)

private theorem heldBlock_eq_diagonal (u : ι → (D5.PhysicalState K J)) :
    heldBlock (P:=P) u = Matrix.diagonal (fun x : (ι × Draw P) => if lineHit x.2 (u x.1) then 1 else 0) := by
  ext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases hij : i=j <;> by_cases hab : a=b
  · subst j
    subst b
    simp [heldBlock,heldProjection]
  · subst j
    simp [heldBlock,heldProjection,Matrix.diagonal_apply,hab]
  · subst b
    simp [heldBlock,heldProjection,Matrix.diagonal_apply,hij]
  · simp [heldBlock,heldProjection,Matrix.diagonal_apply,hij,hab]

theorem heldBlock_mulVec (u : ι → (D5.PhysicalState K J)) (v : (ι × Draw P) → ℂ) (i : (ι × Draw P)) :
    (heldBlock u *ᵥ v) i = if lineHit i.2 (u i.1) then v i else 0 := by
  rw [heldBlock_eq_diagonal,Matrix.mulVec_diagonal]
  by_cases h : lineHit i.2 (u i.1) <;> simp [h]



theorem supportedDrawMatrix_apply (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (i j : (ι × Draw P)) :
    supportedDrawMatrix u A i j =
      if i.2=j.2 ∧ lineHit i.2 (u i.1) ∧ lineHit j.2 (u j.1) then A i.1 j.1 else 0 := by
  unfold supportedDrawMatrix
  rw [heldBlock_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : i.2=j.2 <;> by_cases h2 : lineHit i.2 (u i.1) <;>
    by_cases h3 : lineHit j.2 (u j.1) <;> simp [drawDiagonal,h1,h2,h3]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 Matrix

variable {K J P : ℕ}

def baseModelStates (R : ℕ) (gate : (D5.PhysicalState K J) → Prop) : Finset (D5.PhysicalState K J) :=
  (boxedStates R P K J).filter (fun s => IsCoprime s.1.1 s.1.2 ∧ gate s)

theorem modelStates_filter_base (R : ℕ) (gate : (D5.PhysicalState K J) → Prop) (draw : Draw P) :
    modelStates R gate draw = (baseModelStates (P:=P) R gate).filter (lineHit draw) := by
  ext s
  simp [modelStates,baseModelStates,and_assoc]

def liftHeld {S : Finset (D5.PhysicalState K J)} (f : Draw P → (D5.PhysicalState K J) → ℂ) : S × Draw P → ℂ :=
  fun x => if lineHit x.2 x.1.val then f x.2 x.1.val else 0

set_option maxHeartbeats 3000000 in
theorem supportedDrawMatrix_liftHeld
    (S : Finset (D5.PhysicalState K J)) (A : (D5.PhysicalState K J) → (D5.PhysicalState K J) → ℂ)
    (f : Draw P → (D5.PhysicalState K J) → ℂ) :
    (supportedDrawMatrix (P:=P) (fun x : S => x.val) (fun x y : S => A x.val y.val)) *ᵥ liftHeld f =
      liftHeld (fun draw => D7.applyKernel (S.filter (lineHit draw)) A (f draw)) := by
  funext x
  rcases x with ⟨i,a⟩
  unfold Matrix.mulVec dotProduct liftHeld D7.applyKernel
  rw [Fintype.sum_prod_type]
  change (∑ j : S, ∑ b : Draw P,
      supportedDrawMatrix (fun x : S => x.val) (fun x y : S => A x.val y.val) (i,a) (j,b) *
        (if lineHit b j.val then f b j.val else 0)) =
    if lineHit a i.val then ∑ t ∈ S.filter (lineHit a), A i.val t * f a t else 0
  by_cases hi : lineHit a i.val
  · rw [ite_eq_left hi,Finset.sum_filter]
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro j hj
    have hsum : (∑ b : Draw P,
        supportedDrawMatrix (fun x : S => x.val) (fun x y : S => A x.val y.val) (i,a) (j,b) *
          (if lineHit b j.val then f b j.val else 0)) =
        ∑ b : Draw P, if a=b then
          (if lineHit a j.val then A i.val j.val * f a j.val else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [supportedDrawMatrix_apply]
      by_cases hab : a=b
      · subst b
        by_cases h' : lineHit a j.val <;> simp [hi,h']
      · simp [hab]
    rw [hsum,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro b hb
    rw [supportedDrawMatrix_apply]
    simp [hi]

theorem supportedDrawMatrix_pow_liftHeld
    (S : Finset (D5.PhysicalState K J)) (A : (D5.PhysicalState K J) → (D5.PhysicalState K J) → ℂ)
    (f : Draw P → (D5.PhysicalState K J) → ℂ) (n : ℕ) :
    (supportedDrawMatrix (P:=P) (fun x : S => x.val) (fun x y : S => A x.val y.val))^n *ᵥ liftHeld f =
      liftHeld (fun draw => ((D7.applyKernel (S.filter (lineHit draw)) A)^[n]) (f draw)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,supportedDrawMatrix_liftHeld]
    simp only [Function.iterate_succ_apply']

theorem heldBlock_liftHeld (S : Finset (D5.PhysicalState K J)) (f : Draw P → (D5.PhysicalState K J) → ℂ) :
    heldBlock (P:=P) (fun x : S => x.val) *ᵥ liftHeld f = liftHeld f := by
  funext x
  rw [heldBlock_mulVec]
  by_cases h : lineHit x.2 x.1.val <;> simp [liftHeld,h]

private theorem draw_sqrt_sq (P : ℕ) :
    ((Real.sqrt (lineDrawMass (tagSize (P:=P))))^2) = lineDrawMass (tagSize (P:=P)) :=
  Real.sq_sqrt (by unfold lineDrawMass; positivity)

theorem heldLift_inner_eq_lineAverage (S : Finset (D5.PhysicalState K J))
    (f g : Draw P → (D5.PhysicalState K J) → ℂ) (w : ℝ) :
    (w:ℂ) *
      (star (liftHeld (S:=S) (fun a s => (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ)*f a s)) ⬝ᵥ
        liftHeld (S:=S) (fun a s => (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ)*g a s)) =
    ∑ a : Draw P, (lineDrawMass (tagSize (P:=P)):ℂ) *
        D7.wpair (S.filter (lineHit a)) (fun _ => w) (f a) (g a) := by
  let τ := Real.sqrt (lineDrawMass (tagSize (P:=P)))
  let μ := lineDrawMass (tagSize (P:=P))
  unfold dotProduct D7.wpair
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_filter,← Finset.sum_coe_sort S,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hSqrt : (τ:ℂ)*(τ:ℂ) = (μ:ℂ) := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast (show τ*τ = μ by simpa only [pow_two] using draw_sqrt_sq P)
  by_cases h : lineHit a s.val
  · simp only [liftHeld,h,ite_true,Pi.star_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
    change (w:ℂ)*(((τ:ℂ)*star (f a s.val))*((τ:ℂ)*g a s.val)) =
      (μ:ℂ)*((w:ℂ)*star (f a s.val)*g a s.val)
    rw [show ((τ:ℂ)*star (f a s.val))*((τ:ℂ)*g a s.val) =
        ((τ:ℂ)*(τ:ℂ))*(star (f a s.val)*g a s.val) by ring,hSqrt]
    ring
  · simp [liftHeld,h]


theorem line_average_eq_supported_moment
    (R : ℕ) (gate : (D5.PhysicalState K J) → Prop) (A : (D5.PhysicalState K J) → (D5.PhysicalState K J) → ℂ)
    (w : ℝ) (v : (D5.PhysicalState K J) → ℂ) (n : ℕ) :
    let S := baseModelStates (P:=P) R gate
    let μ := lineDrawMass (tagSize (P:=P))
    let f : S × Draw P → ℂ := liftHeld (fun _ s => (Real.sqrt μ:ℂ)*v s)
    (∑ a : Draw P, (μ:ℂ) *
      D7.wpair (modelStates R gate a) (fun _ => w) v
        (((D7.applyKernel (modelStates R gate a) A)^[n]) v)) =
    (w:ℂ) * (star f ⬝ᵥ
      ((supportedDrawMatrix (fun x : S => x.val) (fun x y : S => A x.val y.val))^n *ᵥ f)) := by
  dsimp only
  rw [supportedDrawMatrix_pow_liftHeld]

  have hIter (S : Finset (D5.PhysicalState K J)) (z : ℂ) (n : ℕ) :
      ((D7.applyKernel S A)^[n]) (fun s => z*v s) =
      fun s => z*(((D7.applyKernel S A)^[n]) v) s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext s
      rw [Function.iterate_succ_apply']
      unfold D7.applyKernel
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hIter]
  rw [heldLift_inner_eq_lineAverage]
  simp only [modelStates_filter_base]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count Matrix
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

abbrev MaskedPoint (S : Finset (D5.PhysicalState K J)) (P : ℕ) :=
  S × Finset (PrimeTag P) × Draw P

def ofMaskedPoint {S : Finset (D5.PhysicalState K J)} (x : MaskedPoint S P) : RegisterState K J P :=
  (x.1.val,x.2)

theorem endpointTensor_eq_sqrtMass (u : (D5.PhysicalState K J)) (l : Draw P) :
    tensorVector (endpointFactor tagSize (stateTags u P) (fun p => tagLine p u.1)) l =
      if lineHit l u then (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ) else 0 := by
  have hL : lineHit l u ↔ ∀ p ∈ stateTags u P, l p = tagLine p u.1 := by
    simp only [lineHit,stateTags,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold tensorVector
  by_cases h : lineHit l u
  · rw [ite_eq_left h]
    have hF (p : PrimeTag P) :
        endpointFactor tagSize (stateTags u P) (fun p => tagLine p u.1) p (l p) =
          V3.constantCoordinate (tagSize p) (l p) := by
      unfold endpointFactor
      by_cases hp : p ∈ stateTags u P
      · simp only [hp,ite_true,hL.mp h p hp]
      · simp only [hp,ite_false]
    simp_rw [hF,V3.constantCoordinate,← Real.sqrt_inv]
    rw [← Complex.ofReal_prod,← Real.sqrt_prod Finset.univ (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨p,hp,hbad⟩ : ∃ p ∈ stateTags u P, l p ≠ tagLine p u.1 := by
      by_contra! hf
      exact h (hL.mpr hf)
    exact Finset.prod_eq_zero (Finset.mem_univ p)
      (by simp only [endpointFactor,hp,ite_true,hbad,ite_false])

theorem maskEmbed_lifted_root_eq_registeredInitial (S : Finset (D5.PhysicalState K J)) :
    (maskEmbed (P:=P) (fun x : S => x.val)) *ᵥ
      liftHeld (fun _ s => (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ) *
        D7.positionIndicator Prod.fst (1,0) s) =
    fun x : MaskedPoint S P => registeredInitial (ofMaskedPoint x) := by
  funext y
  rcases y with ⟨i,E,a⟩
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ j : S, ∑ b : Draw P, maskEmbed (fun x : S => x.val) (i,E,a) (j,b) *
        liftHeld (fun _ s => (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ) *
          D7.positionIndicator Prod.fst (1,0) s) (j,b)) =
      ∑ j : S, if j=i then (∑ b : Draw P, stateMask i.val E a b *
        liftHeld (fun _ s => (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ) *
          D7.positionIndicator Prod.fst (1,0) s) (i,b)) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j=i
    · subst j
      simp [maskEmbed]
    · simp [maskEmbed,h,Ne.symm h]
  rw [hsum,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  unfold registeredInitial ofMaskedPoint
  by_cases hi : i.val.1=(1,0)
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro b hb
    rw [endpointTensor_eq_sqrtMass]
    simp [liftHeld,D7.positionIndicator,hi]
  · rw [ite_eq_right hi]
    simp [liftHeld,D7.positionIndicator,hi]

private theorem iterate_univ_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (n : ℕ) :
    ((D7.applyKernel (Finset.univ : Finset ι) (fun x y => A x y))^[n]) v = A^n *ᵥ v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ',← Matrix.mulVec_mulVec]; rfl

private theorem univ_wpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (x y : ι → ℂ) :
    D7.wpair (Finset.univ : Finset ι) (fun _ => w) x y =
      (w:ℂ)*(star x ⬝ᵥ y) := by
  unfold D7.wpair dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.star_apply,mul_assoc]

private theorem transport_wpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (w : ℝ) (N : ℕ)
    (f : ι × Draw P → ℂ) (hf : heldBlock u *ᵥ f=f) :
    let g := maskEmbed u *ᵥ f
    (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) =
      D7.wpair (univ : Finset (ι × Finset (PrimeTag P) × Draw P))
        (fun _ => w) g (((D7.applyKernel univ (transportedDrawMatrix u A))^[N]) g) := by
  dsimp only
  rw [univ_wpair,iterate_univ_matrix]
  have h : (star (maskEmbed u *ᵥ f) ⬝ᵥ
      ((transportedDrawMatrix u A)^N *ᵥ (maskEmbed u *ᵥ f))) =
      (star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) :=
    maskEmbed_moment u A N hf
  exact congrArg (fun z : ℂ => (w:ℂ)*z) h.symm

private theorem transport_wpair_dec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (de : DecidableEq (ι × Draw P))
    (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (w : ℝ) (N : ℕ)
    (f : ι × Draw P → ℂ) (hf : heldBlock u *ᵥ f=f) :
    letI : DecidableEq (ι × Draw P) := de
    let g := maskEmbed u *ᵥ f
    (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) =
      D7.wpair (univ : Finset (ι × Finset (PrimeTag P) × Draw P))
        (fun _ => w) g (((D7.applyKernel univ (transportedDrawMatrix u A))^[N]) g) := by
  have hde : de = instDecidableEqProd := Subsingleton.elim _ _
  subst de
  exact transport_wpair u A w N f hf

set_option maxHeartbeats 700000 in
theorem markbox_lineAverage_eq_registered
    (m : MarkBox K) (d R N : ℕ)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (ν : Fin K → ℝ)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    let S := baseModelStates (P:=P) R (gate s t ρ)
    let T (x y : MaskedPoint S P) :=
      registeredKernel m d ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y)
    let v (x : MaskedPoint S P) := registeredInitial (ofMaskedPoint x)
    (∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
      modelMoment N R m.bands m.markGate (padGate d) gate draw ν d β U V s t ρ a ξ γ) =
      D7.wpair (univ : Finset (MaskedPoint S P)) (fun _ => statePrefactor ν J) v
        (((D7.applyKernel univ T)^[N]) v) := by
  dsimp only
  let S := baseModelStates (P:=P) R (gate s t ρ)
  let U₀ (x : S) := x.val
  let A := modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ
  let w := statePrefactor ν J
  let g : (D5.PhysicalState K J) → ℂ := D7.positionIndicator Prod.fst (1,0)
  let f : S × Draw P → ℂ := liftHeld (fun _ u =>
    (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ)*g u)
  let B (x y : S) := A x.val y.val
  let T : Matrix (MaskedPoint S P) (MaskedPoint S P) ℂ := transportedDrawMatrix U₀ B
  let v : MaskedPoint S P → ℂ := fun x => registeredInitial (ofMaskedPoint x)
  have hT (x y : MaskedPoint S P) :
      T x y = registeredKernel m d ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y) :=
    maskEmbed_transport_apply U₀ B x y
  have hv : maskEmbed U₀ *ᵥ f=v := maskEmbed_lifted_root_eq_registeredInitial S
  have hc : heldBlock U₀ *ᵥ f=f := heldBlock_liftHeld S _
  have h₁ := line_average_eq_supported_moment (P:=P) R (gate s t ρ) A w g N
  have hT' :
      (fun x y : MaskedPoint S P => registeredKernel m d ν β U V s t ρ a ξ γ
        (ofMaskedPoint x) (ofMaskedPoint y)) = (fun x y => T x y) :=
    funext fun x => funext fun y => (hT x y).symm
  simp only [Complex.real_smul,modelMoment]
  rw [h₁,hT']
  change (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix U₀ B)^N *ᵥ f)) =
    D7.wpair univ (fun _ => w) v (((D7.applyKernel univ (fun x y => T x y))^[N]) v)
  rw [← hv]
  have hx := transport_wpair_dec (P:=P) (fun a b => Classical.propDecidable (a=b)) U₀ B w N f hc
  dsimp only [T] at hx ⊢
  with_reducible exact hx

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count Matrix
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

theorem registeredKernel_star (m : MarkBox K) (d : ℕ) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (x y : RegisterState K J P) :
    registeredKernel m d ν β U V s t ρ a ξ γ x y =
      star (registeredKernel m d ν β U V s t ρ a ξ γ y x) := by
  have hA := markbox_modelMat_star m (d:=d) hP ν β U V s t ρ a ξ γ x.1 y.1
  have hB : ((stateMask y.1 y.2.1 * stateMask x.1 x.2.1)ᴴ :
        Matrix (Draw P) (Draw P) ℂ) = stateMask x.1 x.2.1 * stateMask y.1 y.2.1 := by
    rw [Matrix.conjTranspose_mul,stateMask_conjTranspose,stateMask_conjTranspose]
  have h' := congrArg (fun A : Matrix (Draw P) (Draw P) ℂ => A x.2.2 y.2.2) hB
  unfold registeredKernel
  rw [star_mul',← hA]
  change _ = _ * ((stateMask y.1 y.2.1 * stateMask x.1 x.2.1)ᴴ :
    Matrix (Draw P) (Draw P) ℂ) x.2.2 y.2.2
  rw [h']

private theorem wpair_self_energy {S : Type*} (A : Finset S) (w : ℝ) (v : S → ℂ) :
    D7.wpair A (fun _ => w) v v = (D7.energy A (fun _ => w) v:ℂ) := by
  unfold D7.wpair D7.energy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq]
  simp only [Complex.star_def,mul_assoc]
  rw [mul_comm (starRingEnd ℂ (v a))]
  exact congrArg (fun z : ℂ => (w:ℂ)*z) (Complex.mul_conj (v a))

private theorem weighted_energy_eq {S : Type*} (A : Finset S) (w : ℝ) (v : S → ℂ) :
    D7.energy A (fun _ => w) v = w*V5.energy A v := by
  simp only [D7.energy,V5.energy,Finset.mul_sum]

theorem markbox_registered_initial_mass_le_one
    (m : MarkBox K) (hD : m.disjoint) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (hν : ∀ i, 0 < ν i)
    (hNorm : ∀ i, ∑ p ∈ m.s i, ((p:ℝ)*ν i)⁻¹=1)
    (d R : ℕ) (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    let S := baseModelStates (P:=P) R (supportedGate m.bands gate s t ρ)
    statePrefactor ν J * V5.energy (univ : Finset (MaskedPoint S P))
      (fun x => registeredInitial (ofMaskedPoint x)) ≤ 1 := by
  have hAvg := markbox_initial_energy_average_le_one m hD hP ν hν hNorm R gate s t ρ
  have h := markbox_lineAverage_eq_registered (P:=P) m d R 0 (supportedGate m.bands gate) ν
    β U V s t ρ a ξ γ
  dsimp only at h ⊢
  simp only [modelMoment,Function.iterate_zero,id_eq,wpair_self_energy,Complex.real_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,weighted_energy_eq] at h
  have he := congrArg Complex.re h
  simp only [Complex.ofReal_re] at he
  simp only [weighted_energy_eq] at hAvg
  exact he ▸ hAvg

set_option maxHeartbeats 3500000 in
theorem markbox_modelMoment_exact_rank_cut
    (m : MarkBox K) (d R H : ℕ) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (ν : Fin K → ℝ)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    let S := baseModelStates (P:=P) H (gate s t ρ)
    let T (x y : MaskedPoint S P) :=
      registeredKernel m d ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y)
    let rank (x : MaskedPoint S P) := registerRank (ofMaskedPoint x)
    let v (x : MaskedPoint S P) := registeredInitial (ofMaskedPoint x)
    (∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
      modelMoment (2*R) H m.bands m.markGate (padGate d) gate draw ν d β U V s t ρ a ξ γ) =
      ((statePrefactor ν J * V5.energy (univ : Finset (MaskedPoint S P))
        (V3.iter univ (V3.cutKernel rank (R*K) T) v R)):ℂ) := by
  dsimp only
  rw [markbox_lineAverage_eq_registered m d H (2*R) gate ν β U V s t ρ a ξ γ]
  rw [← Complex.ofReal_mul]
  apply even_moment_exact_rank_cut
  · intro x hx y hy
    exact registeredKernel_star m d hP ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y)
  · intro x hx y hy hne
    exact registeredKernel_rank_le m d ν β U V s t ρ a ξ γ hne
  · intro x hx hpos
    exact registeredInitial_rank_zero ({ofMaskedPoint x}:Finset (RegisterState K J P))
      (ofMaskedPoint x) (Finset.mem_singleton_self _) hpos

end SmoothPred.V2.Intrinsic
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count SmoothPred.V4
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

set_option maxHeartbeats 1000000 in
theorem markbox_supported_moment_norm_le
    (m : MarkBox K) (hD : m.disjoint) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (hν : ∀ i, 0 < ν i)
    (hNorm : ∀ i, ∑ p ∈ m.s i, ((p:ℝ)*ν i)⁻¹=1)
    (d R H : ℕ) (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    {ε : ℝ}
    (hε : ‖goodMiddle (P:=P)
      (S:=baseModelStates (P:=P) H (supportedGate m.bands gate s t ρ)) (H:=R*K)
      m d ν β U V s t ρ a ξ γ‖ ≤ ε) :
    ‖∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
      modelMoment (2*R) H m.bands m.markGate (padGate d)
      (supportedGate m.bands gate) draw ν d β U V s t ρ a ξ γ‖ ≤ ε^(2*R) := by
  let S := baseModelStates (P:=P) H (supportedGate m.bands gate s t ρ)
  let T (x y : MaskedPoint S P) :=
    registeredKernel m d ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y)
  let v (x : MaskedPoint S P) := registeredInitial (ofMaskedPoint x)
  have hmass : 0 ≤ statePrefactor ν J := by
    unfold statePrefactor
    exact prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (hν i).le) _)
  have hinit : statePrefactor ν J * V5.energy univ v ≤ 1 :=
    markbox_registered_initial_mass_le_one m hD hP ν hν hNorm d H gate β U V s t ρ a ξ γ
  rw [markbox_lineAverage_eq_registered (P:=P) m d H (2*R) (supportedGate m.bands gate)
    ν β U V s t ρ a ξ γ]
  exact model_moment_norm_le (univ : Finset (MaskedPoint S P)) T rankAt K R
    (statePrefactor ν J) ε v hmass ((norm_nonneg _).trans hε)
    (fun x _ y _ => registeredKernel_star m d hP ν β U V s t ρ a ξ γ (ofMaskedPoint x) (ofMaskedPoint y))
    (fun _ _ _ _ hn => registeredKernel_rank_le m d ν β U V s t ρ a ξ γ hn)
    (fun x _ hx => registeredInitial_rank_zero ({ofMaskedPoint x}:Finset (RegisterState K J P))
      (ofMaskedPoint x) (Finset.mem_singleton_self _) hx)
    hinit
    (fun x => good_middle_energy S (R*K) m d ν β U V s t ρ a ξ γ hε x)

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Count SmoothPred.V2.BV SmoothPred.V5

variable {n R K J P q : ℕ} [NeZero q]

theorem integralPath_norm_le_box {F : ℝ → ℝ → ℝ → ℂ} {M : ℝ}
    (hM : ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
     ‖F s t ρ‖ ≤ M) : ‖integralPath 1 16 1 2 F‖ ≤ 15*M := by
  have Ht (s : ℝ) (hs : s ∈ Icc (1:ℝ) 16) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖tMean 1 2 F s r‖≤M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(1:ℝ)) (b:=2) (C:=M) (f:=fun t => F s t r)
      (fun t ht => hM s hs t (uIoc_subset_uIcc ht) r hr)
    norm_num [tMean] at h ⊢
    exact h
  have Hr (s : ℝ) (hs : s ∈ Icc (1:ℝ) 16) :
      ‖rhoMean (tMean 1 2 F) s‖≤M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=M) (f:=tMean 1 2 F s)
      (fun r hr => Ht s hs r (uIoc_subset_uIcc hr))
    norm_num [rhoMean] at h ⊢
    exact h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(1:ℝ)) (b:=16) (C:=M) (f:=rhoMean (tMean 1 2 F))
    (fun s hs => Hr s (uIoc_subset_uIcc hs))
  norm_num [integralPath] at h ⊢
  simpa only [mul_comm] using h

private theorem sum_dc {X Y : Type*} [Fintype X] (C : Finset Y) (f : X × Y → ℂ) :
    (∑ i ∈ (univ : Finset X).product C, f i) = ∑ x : X, ∑ y ∈ C, f (x,y) :=
  Finset.sum_product ..

set_option maxHeartbeats 4000000 in
theorem signed_model_eq_integral_of_lineAverage (hR : 1 ≤ R) (hn : 0 < n)
    (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (hBands : ∀ i p, p ∈ Bands i → p.Prime)
    (hDisj : ∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (ν : Fin K → ℝ) (d β U V : ℝ) (a : ℤ) (ξ : ℕ → ℂ)
    (F : (D5.Code n R K (J+1) P) → ℝ → ℝ → ℝ → ℂ)
    (hMeas : ∀ c ∈ compatibleCodes Bands (slotEdge box shared),
      Measurable (fun p : ℝ × ℝ × ℝ => F c p.1 p.2.1 p.2.2))
    (hEval : ∀ c ∈ compatibleCodes Bands (slotEdge box shared),
      ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
        F c s t ρ = modelTest gate U V β c s t ρ) :
    (∑ c ∈ compatibleCodes Bands (slotEdge box shared), ∑ γ : (DetOneRows (ZMod q)),
        coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ * modelAtom 1 16 1 2 q c (F c)) =
      modAverageFactor q • (∑ γ : (DetOneRows (ZMod q)), integralPath 1 16 1 2 (fun s t ρ =>
        ∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
          modelMoment n R Bands box shared (supportedGate Bands gate) draw ν d β U V s t ρ a ξ γ)) := by
  classical
  let C : Finset (D5.Code n R K (J+1) P) := codes Bands (slotEdge box shared)
  let coeff (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) := coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ
  rw [signed_model_eq_expected Bands (slotEdge box shared) hn hBands ν d ξ
    (modularPhase a) (fun _ _ => 1) (fun c _ => F c) 1 16 1 2]
  apply congrArg (fun z : ℂ => modAverageFactor q • z)
  apply Finset.sum_congr rfl
  intro γ hγ
  let term (i : Draw P × (D5.Code n R K (J+1) P)) (s t r : ℝ) :=
    drawnContribution i.2 i.1 (coeff i.2 γ * F i.2 s t r)
  let DC := (univ : Finset (Draw P)).product C
  have hTerm (i : Draw P × (D5.Code n R K (J+1) P)) (hi : i ∈ DC) : BoxIntegrable 1 16 1 2 (term i) := by
    rcases i with ⟨draw,c⟩
    have hc := (Finset.mem_product.mp hi).2
    by_cases hL : lineDrawAllows c draw
    · have hcL := (mem_codes _ _ _).mp hc
      have hap := alphabet_satisfies hn hcL.slots hBands
      have hcC : c ∈ compatibleCodes Bands (slotEdge box shared) :=
        mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
      apply boxIntegrable_bounded (M:=‖lineDrawMass (tagSize (P:=P))‖*‖coeff c γ‖)
        (by norm_num) (by norm_num) (by positivity)
      · unfold term
        simp only [drawnContribution,hL,ite_true,Complex.real_smul]
        exact ((hMeas c hcC).const_mul _).const_mul _
      · intro s hs t ht ρ hρ
        unfold term
        simp only [drawnContribution,hL,ite_true,norm_smul,norm_mul]
        rw [hEval c hcC s hs t ht ρ hρ,← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (modelTest_norm_le_one gate U V β c s t ρ)
    · have hzero : term (draw,c) = fun _ _ _ => 0 := by funext s t r; simp [term,drawnContribution,hL]
      rw [hzero]
      apply boxIntegrable_bounded (M:=0) (by norm_num) (by norm_num) le_rfl
      · exact measurable_const
      · simp
  calc
    _ = ∑ i ∈ DC, integralPath 1 16 1 2 (term i) := by
      rw [show DC = Finset.univ.product C from rfl,sum_dc C (fun i => integralPath 1 16 1 2 (term i))]
      apply Finset.sum_congr rfl
      intro draw hdraw
      apply Finset.sum_congr rfl
      intro c hc
      exact (integralPath_drawnContribution 1 16 1 2 c draw (coeff c γ) (F c)).symm
    _ = integralPath 1 16 1 2 (fun s t r => ∑ i ∈ DC, term i s t r) :=
      (integralPath_finset_sum DC term (by norm_num) (by norm_num) hTerm).symm
    _ = _ := by
      apply integralPath_congr (by norm_num) (by norm_num)
      intro s hs t ht ρ hρ
      rw [show DC = Finset.univ.product C from rfl,sum_dc C (fun i => term i s t ρ)]
      apply Finset.sum_congr rfl
      intro draw hdraw
      rw [modelMoment_draw_eq hR Bands box shared hDisj (supportedGate Bands gate) draw ν d β U V s t ρ a ξ γ]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases hL : lineDrawAllows c draw
      · have hcL := (mem_codes _ _ _).mp hc
        have hap := alphabet_satisfies hn hcL.slots hBands
        have hcC : c ∈ compatibleCodes Bands (slotEdge box shared) :=
          mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
        change drawnContribution c draw (coeff c γ * F c s t ρ) = _
        rw [hEval c hcC s hs t ht ρ hρ,
          supportedGate_modelTest_eq hn hcL.slots gate U V β s t ρ]
      · simp [term,drawnContribution,hL]

end SmoothPred.V2.Intrinsic
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV
open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.BV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

def physicalRectangle (U V : ℝ) (p : Point) : Prop :=
  (U≤(p.1:ℝ) ∧ (p.1:ℝ)≤16*U) ∧ (V≤(p.2:ℝ) ∧ (p.2:ℝ)≤2*V)

def codeF (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (U V β : ℝ) (aux : ℝ → Bool) : ℝ → ℝ → ℝ → ℂ :=
  rawRootF (range (n+1)) (range n) (vertexRealA c) (vertexRealB c) (vertexRealG c)
    (U*V) (2*Real.pi*β*U*V) 1 16 1 2 (1/16) 16
    (fun r => codeGoodMask m μ Z Δ ε c (1/16) r && aux r)

set_option maxHeartbeats 1000000 in



theorem codeF_gridEvaluation (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) {U V β : ℝ} (hU : 0<U) (hV : 0<V)
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c,p.Prime) (states : Finset (PhysicalState K J)) (aux : ℝ → Bool)
    (hexact : ∀ z ∈ physicalRoots U V 1 16 1 2 c,
      present states c z ↔
      (∀ j≤n, physicalRectangle U V (posAt c z j) ∧
        m.spacingGate μ Z Δ ε (posAt c z j,listAt c j)) ∧ aux ((z.1.2:ℝ)/(z.1.1:ℝ))=true) :
    GridEvaluation states U V β c (codeF m μ Z Δ ε c U V β aux) := by
  classical
  intro z hz
  obtain ⟨hp,hdvd⟩ := mem_physicalRoots.mp hz
  obtain ⟨⟨hu,hub,hua,hc,_⟩,_,_,hd⟩ := (mem_plainRoots hV z).mp hp
  let r : ℝ := (z.1.2:ℝ)/(z.1.1:ℝ)
  let s : ℝ := (z.1.1:ℝ)/U
  let t : ℝ := (z.2.1:ℝ)/V
  let a := vertexRealA c
  let b := vertexRealB c
  let G := vertexRealG c
  let xflag := fun r => codeGoodMask m μ Z Δ ε c (1/16) r && aux r
  have hB j := grid_norm_box hU hV hu hd (vertex c j)
  have htau (j : ℕ) (hbox : physicalRectangle U V (posAt c z j)) :
      tau r (vertex c j) ∈ Icc (1/16:ℝ) 16 := by
    have hu16 : (z.1.1:ℝ) ≤ 16*U := by
      have hh := (Nat.cast_le.mpr hub).trans (Nat.floor_le (show 0≤U*16 by positivity))
      linarith
    exact grid_tau_box hU hu (by simpa using hua) hu16 hbox.1.1 hbox.1.2
  have htau_id (j : ℕ) : shearTau (a j) (b j) r = tau r (vertex c j) := by
    simp [a,b,vertexRealA,vertexRealB,shearTau,tau]
  have hgate : rawRootGate (range (n+1)) a b (U*V) 1 16 1 2 (1/16) 16 xflag s t r = true
      ↔ present states c z := by
    rw [hexact z hz]
    simp only [rawRootGate,decide_eq_true_eq,xflag,Bool.and_eq_true,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hGood,haux⟩,hbox⟩
      have hg (j : ℕ) (hj : j≤n) : (1/16:ℝ)≤tau r (vertex c j) := by
        rw [←htau_id]
        exact (hbox j hj).2.2.1
      have hspacing := (codeGoodMask_grid m μ Z Δ ε c (by norm_num) hu hc hd hprim hg).mp hGood
      refine ⟨fun j hj => ⟨(hB j).mp ⟨(hbox j hj).1,(hbox j hj).2.1⟩,hspacing j hj⟩,haux⟩
    · rintro ⟨hbox,haux⟩
      have hg (j : ℕ) (hj : j≤n) : (1/16:ℝ)≤tau r (vertex c j) := (htau j (hbox j hj).1).1
      have hGood := (codeGoodMask_grid m μ Z Δ ε c (by norm_num) hu hc hd hprim hg).mpr
        (fun j hj => (hbox j hj).2)
      refine ⟨⟨hGood,haux⟩,fun j hj => ?_⟩
      have he := (hB j).mpr (hbox j hj).1
      exact ⟨he.1,he.2,by rw [htau_id]; exact htau j (hbox j hj).1⟩
  unfold tSection codeF rawRootF
  change (if rawRootGate _ a b (U*V) 1 16 1 2 (1/16) 16 xflag s t r then
    phase 1 0 (signedRootAngle (range n) a b G (U*V) (2*Real.pi*β*U*V) s t r) else 0)=_
  rw [same_real_phase (range n) a b G hV.ne']
  change (if _ then _ else _) = _
  rw [grid_literalAngle c hU hV hprime hz]
  exact if_congr hgate rfl rfl


end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SmoothPred.V2.PhaseBV
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

def realV1Rectangle (U V s t ρ : ℝ) (u : Point) : Prop :=
  sx u.1 u.2 ρ s ∈ Icc (1:ℝ) 16 ∧
  sy (U*V) t u.1 u.2 ρ s ∈ Icc (1:ℝ) 2 ∧
  tau ρ u ∈ Icc (1/16:ℝ) 16

def realV1First (m : MarkBox K) (ρ : ℝ) (u : (PhysicalState K J)) : Prop :=
  ∀ a ∈ firstMultipliers u.2 m.v1Level, ∀ k : ℤ,
    m.v1Width < |(a:ℝ)*rhoSmall ρ u.1-(k:ℝ)|

def realV1Second (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (ρ : ℝ) (u : (PhysicalState K J)) : Prop :=
  ∀ I : {I : Finset (Fin K) // I.Nonempty},
    let p := I.val.max' I.property
    m.badMass μ u.2 I.val (Z p) (rhoSmall ρ u.1) (Δ p) ≤ ε p

def realV1Gate (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (U V s t ρ : ℝ) (u : (PhysicalState K J)) : Prop :=
  realV1Rectangle U V s t ρ u.1 ∧ realV1First m ρ u ∧ realV1Second m μ Z Δ ε ρ u

private theorem realRectangle_code (c : (Code n W K (J+1) P)) (U V s t ρ : ℝ) (j : ℕ) :
    (sx (vertexRealA c j) (vertexRealB c j) ρ s ∈ Icc (1:ℝ) 16 ∧
      sy (U*V) t (vertexRealA c j) (vertexRealB c j) ρ s ∈ Icc (1:ℝ) 2 ∧
      shearTau (vertexRealA c j) (vertexRealB c j) ρ ∈ Icc (1/16:ℝ) 16) ↔
      realV1Rectangle U V s t ρ (vertex c j) := by
  simp only [realV1Rectangle,vertexRealA,vertexRealB,shearTau,tau]

theorem v1RawRootGate_eq_localPaths (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P))
    (U V s t ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    rawRootGate (range (n+1)) (vertexRealA c) (vertexRealB c)
      (U*V) 1 16 1 2 (1/16) 16
      (fun r => codeGoodMask m μ Z Δ ε c (1/16) r && v1CodeMask m μ Z Δ ε c (1/16) r)
      s t ρ = true ↔
    localPathGate (realV1Gate m μ Z Δ ε U V s t ρ) c := by
  simp only [rawRootGate,decide_eq_true_eq,Bool.and_eq_true,v1CodeMask,Finset.mem_range,
    Nat.lt_succ_iff,realRectangle_code,localPathGate]
  constructor
  · rintro ⟨⟨h₂,h₁,h₂'⟩,hB⟩ j hj
    have hτ (k : ℕ) (hk : k ≤ n) := (hB k hk).2.2.1
    have hg₁ := (codeFirstMask_iff m c (fun i => smallCompanion (vertex c i))
      (by norm_num : (0:ℝ)<1/16) hρ hτ).mp h₁
    have hg₂ := (codeGoodMask_iff m μ Z Δ ε c (1/16) ρ hρ (by norm_num) hτ).mp h₂
    exact ⟨hB j hj,hg₁ ⟨j,Nat.lt_succ_of_le hj⟩,hg₂ ⟨j,Nat.lt_succ_of_le hj⟩⟩
  · intro h
    have hτ (k : ℕ) (hk : k ≤ n) := (h k hk).1.2.2.1
    have ha := (codeFirstMask_iff m c (fun i => smallCompanion (vertex c i))
      (by norm_num : (0:ℝ)<1/16) hρ hτ).mpr
      (fun j => (h j (Nat.le_of_lt_succ j.isLt)).2.1)
    have hb := (codeGoodMask_iff m μ Z Δ ε c (1/16) ρ hρ (by norm_num) hτ).mpr
      (fun j => (h j (Nat.le_of_lt_succ j.isLt)).2.2)
    exact ⟨⟨hb,ha,hb⟩,fun j hj => (h j hj).1⟩

theorem v1CodeF_eq_realModel (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P))
    {U V : ℝ} (hV : V ≠ 0) (β s t ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    codeF m μ Z Δ ε c U V β (v1CodeMask m μ Z Δ ε c (1/16)) s t ρ =
      modelTest (realV1Gate m μ Z Δ ε U V) U V β c s t ρ := by
  unfold codeF rawRootF modelTest
  rw [same_real_phase _ _ _ _ hV]
  exact if_congr (v1RawRootGate_eq_localPaths m μ Z Δ ε c U V s t ρ hρ) rfl rfl

theorem v1CodeF_measurable (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) (U V β : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      codeF m μ Z Δ ε c U V β (v1CodeMask m μ Z Δ ε c (1/16)) p.1 p.2.1 p.2.2) := by
  unfold codeF
  apply rawRootF_measurable
  exact (measurable_of_finite (f := fun p : Bool×Bool => p.1 && p.2)).comp
    ((codeGoodMask_measurable m μ Z Δ ε c (1/16)).prodMk
      (v1CodeMask_measurable m μ Z Δ ε c (1/16)))

end SmoothPred.V2.PhaseBV
end

end


section
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV
open SmoothPred.V5 SmoothPred.CResidual.C4
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P : ℕ} {m : MarkBox K}

def slopeCoordinate (ρ : ℝ) (p : Point) : ℝ := (p.2:ℝ)/tau ρ p

def slopeCell (H ρ : ℝ) (p : Point) : ℤ := ⌊slopeCoordinate ρ p/H⌋

theorem slopeCell_neighbor {H ρ : ℝ} (hH : 0 < H) {u v : Point}
    (hu : 1/16 ≤ tau ρ u) (hv : 1/16 ≤ tau ρ v)
    (hd : |(crossV u v:ℝ)| ≤ H) : |slopeCell H ρ v-slopeCell H ρ u|≤257 := by
  have hu' : 0 < tau ρ u := (by norm_num : (0:ℝ)<1/16).trans_le hu
  have hv' : 0 < tau ρ v := (by norm_num : (0:ℝ)<1/16).trans_le hv
  have hpos : 0 < tau ρ u*tau ρ v := mul_pos hu' hv'
  have h₁ : (1/256:ℝ) ≤ tau ρ u*tau ρ v := by
    exact (mul_le_mul hu hv (by norm_num) hu'.le).trans_eq' (by norm_num)
  have hh : |slopeCoordinate ρ v-slopeCoordinate ρ u| ≤ 256*H := by
    rw [cross_slope hu' hv',abs_mul,abs_of_pos hpos] at hd
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ H := hd
      _ ≤ (tau ρ u*tau ρ v)*(256*H) := by
        have hmul := mul_le_mul_of_nonneg_right h₁ (show 0≤256*H by positivity)
        linarith only [hmul]
  have hab : |slopeCoordinate ρ v/H-slopeCoordinate ρ u/H| ≤ 256 := by
    rw [← sub_div,abs_div,abs_of_pos hH]
    exact (div_le_iff₀ hH).mpr hh
  apply abs_le.mpr
  have hf₁ := Int.floor_le (slopeCoordinate ρ u/H)
  have hf₂ := Int.floor_le (slopeCoordinate ρ v/H)
  have hg₁ := Int.lt_floor_add_one (slopeCoordinate ρ u/H)
  have hg₂ := Int.lt_floor_add_one (slopeCoordinate ρ v/H)
  have hd' := abs_le.mp hab
  constructor
  · exact_mod_cast (show (-257:ℝ) ≤ ((slopeCell H ρ v:ℤ):ℝ)-((slopeCell H ρ u:ℤ):ℝ) by
      unfold slopeCell; linarith)
  · exact_mod_cast (show ((slopeCell H ρ v:ℤ):ℝ)-((slopeCell H ρ u:ℤ):ℝ)≤(257:ℝ) by
      unfold slopeCell; linarith)

theorem slopeCell_distance {H ρ : ℝ} (hH : 0 < H) {u v : Point}
    (hneigh : |slopeCell H ρ v-slopeCell H ρ u|≤257) :
    |slopeCoordinate ρ v-slopeCoordinate ρ u| ≤ 258*H := by
  have hf₁ := Int.floor_le (slopeCoordinate ρ u/H)
  have hf₂ := Int.floor_le (slopeCoordinate ρ v/H)
  have hg₁ := Int.lt_floor_add_one (slopeCoordinate ρ u/H)
  have hg₂ := Int.lt_floor_add_one (slopeCoordinate ρ v/H)
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hneigh
  have hd₁' : (-257:ℝ) ≤ ((slopeCell H ρ v:ℤ):ℝ)-((slopeCell H ρ u:ℤ):ℝ) := by exact_mod_cast hd₁
  have hd₂' : ((slopeCell H ρ v:ℤ):ℝ)-((slopeCell H ρ u:ℤ):ℝ) ≤ (257:ℝ) := by exact_mod_cast hd₂
  unfold slopeCell at hd₁' hd₂'
  have hb : |slopeCoordinate ρ v/H-slopeCoordinate ρ u/H| ≤ 258 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sub_div,abs_div,abs_of_pos hH] at hb
  exact (div_le_iff₀ hH).mp hb

def keptValue (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) (x : Fin K × Fin J) : ℕ :=
  u.2 x.1 ((pick x.1).succAbove x.2)

theorem sharedKey_prod (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) :
    sharedKey u.2 pick = ∏ x : Fin K × Fin J, keptValue pick u x := by
  rw [Fintype.prod_prod_type]
  rfl

theorem sharedKey_positive (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) (hu : slotListOK m.bands u.2) :
    0 < sharedKey u.2 pick := by
  rw [sharedKey_prod]
  exact prod_pos fun x _ => (m.hp _ _ ((hu x.1).2 _)).pos

theorem keptValue_inj (hd : m.disjoint) (pick : ((Fin K → Fin (J+1)))) {u : (PhysicalState K J)}
    (hu : slotListOK m.bands u.2) : Function.Injective (keptValue pick u) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  have h' : u.2 i ((pick i).succAbove j) = u.2 a ((pick a).succAbove b) := h
  have hx : i=a := hd _ _ _ ((hu i).2 _) (h'.symm ▸ ((hu a).2 _))
  subst a
  exact Prod.ext rfl (Fin.succAbove_right_injective ((hu i).1 h'))

theorem retained_product_dvd (hd : m.disjoint) (pick : ((Fin K → Fin (J+1))))
    {u v : (PhysicalState K J)} {E F : Finset (PrimeTag P)} {a b : Draw P}
    (hu : slotListOK m.bands u.2) (hP : ∀ i p, p ∈ m.s i → p≤P)
    (hpu : IsCoprime u.1.1 u.1.2) (hpv : IsCoprime v.1.1 v.1.2)
    (he : emptyKey pick u E a=emptyKey pick v F b) :
    (sharedKey u.2 pick:ℤ) ∣ crossV u.1 v.1 := by
  rw [sharedKey_prod,Nat.cast_prod]
  let Q (x : Fin K × Fin J) := keptValue pick u x
  have hQ (x : Fin K × Fin J) : Q x ∈ m.s x.1 := (hu x.1).2 _
  have hqi := keptValue_inj hd pick hu
  apply Fintype.prod_dvd_of_coprime
  · intro x y hxy
    have hne : Q x ≠ Q y := fun h => hxy (hqi h)
    change IsCoprime (Q x:ℤ) (Q y:ℤ)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (m.hp _ _ (hQ x)).coprime_iff_not_dvd.mpr fun hh =>
      hne ((Nat.prime_dvd_prime_iff_eq (m.hp _ _ (hQ x)) (m.hp _ _ (hQ y))).mp hh)
  · intro x
    let p := tagOf (Q x) (hP _ _ (hQ x)) (m.hp _ _ (hQ x))
    have hp : p ∈ retainedTags pick u :=
      mem_filter.mpr ⟨mem_univ _,x.1,(pick x.1).succAbove x.2,
        Fin.succAbove_ne _ _,rfl⟩
    have heL := retainedTag_iff (congrArg Prod.fst he) p
    have hp' : p ∈ retainedTags pick v := heL.mp hp
    have hkl := congrFun (congrArg (fun t : EmptyKey K J P => t.2.2.2) he) p
    simp only [emptyKey,retainedLines,hp,hp',ite_true] at hkl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((tagLine_eq_iff p hpu hpv).mp hkl)

theorem sharedKey_eq_slot {d : ℕ} {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    d ≤ sharedKey u.2 (choicePick k) ∧ sharedKey u.2 (choicePick k)<2*d :=
  (PhysicalWalk.mem_admissibleChoices.mp hk).2.2.2.2.2.1

theorem explicit_lattice_chart {B Z ρ : ℝ} {D : ℤ} {z w : Point}
    (hB : 32 ≤ B) (hZ : 1 ≤ Z) (hD : 0 < D) (hw : unitRow z w)
    (hz : 0 < tau ρ z) (hgood : GoodSlope ((D:ℝ)*(tau ρ w/tau ρ z)) B) :
    ∃ (u v : Point) (A₁ A₂ : ℝ),
      L5Kernel.det u v = D ∧ A₁*A₂=B ∧ B^((1:ℝ)/10)≤A₁ ∧ B^((1:ℝ)/10)≤A₂ ∧
      (∀ p : Point, D ∣ crossV z p → |(crossV z p:ℝ)| ≤ (D:ℝ)*B*Z → |tau ρ p/tau ρ z| ≤ Z →
        ∃ h : Point, p=place u v h ∧ |(h.1:ℝ)|≤6*Z*A₁ ∧ |(h.2:ℝ)|≤2*Z*A₂) ∧
      (∃ l₁ l₂ : ℝ, |l₁|≤1 ∧ |l₂|≤3 ∧ ∀ h : Point,
        tau ρ (place u v h)/tau ρ z = l₁*((h.1:ℝ)/A₁)+l₂*((h.2:ℝ)/A₂)) := by
  let σ := (D:ℝ)*(tau ρ w/tau ρ z)
  obtain ⟨R⟩ := exists_rectBasis σ B hB hgood
  let W := timesPoint D w
  let u := place z W R.a
  let v := place z W R.b
  have hB0 : 0<B := by linarith
  refine ⟨u,v,R.A1,R.A2,?_,R.area,R.lo1,R.lo2,?_,?_⟩
  · change L5Kernel.det (frame z W R.a) (frame z W R.b) = D
    rw [frame_det,show L5Kernel.det z W = D from shared_cross hw D,
      show L5Kernel.det R.a R.b = 1 from R.unit,mul_one]
  · intro p hdiv hdet hhor
    obtain ⟨a,he,hj⟩ := shared_coords hw hdiv
    have hposD : (0:ℝ) < D := Int.cast_pos.mpr hD
    have hX : |latX σ a| ≤ Z := by rwa [he,shared_tau ρ z w a D hz] at hhor
    have hY : |latY B a| ≤ Z := by
      rw [latY,abs_div,abs_of_pos hB0]
      apply (div_le_iff₀ hB0).mpr
      have hj' : (crossV z p:ℝ) = (D:ℝ)*(a.2:ℝ) := by exact_mod_cast hj
      rw [hj',abs_mul,abs_of_pos hposD,mul_assoc] at hdet
      exact (le_of_mul_le_mul_left hdet hposD).trans_eq (mul_comm _ _)
    obtain ⟨t,ht,ht₁,ht₂⟩ := R.coordinates hB0 a (max_le hX hY)
    refine ⟨t,?_,ht₁,ht₂⟩
    change p = place u v t
    rw [he,ht,place_compose]
  · obtain ⟨a,b,ha',hb',hlin⟩ := R.linear_form hB0
    refine ⟨a,b,ha',hb',?_⟩
    intro t
    change tau ρ (place (place z W R.a) (place z W R.b) t)/tau ρ z = _
    rw [← place_compose,shared_tau ρ z w (place R.a R.b t) D hz,hlin]

end SmoothPred.V4.Actual
end

end
