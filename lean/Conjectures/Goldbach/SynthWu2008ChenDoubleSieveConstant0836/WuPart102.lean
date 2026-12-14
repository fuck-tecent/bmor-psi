import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart101

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: W02Transfer

noncomputable section

namespace WuTarget.W02

open Real Set NodeExtension

open scoped BigOperators

def gridIndices (j : Fin 21) : Finset ℕ :=
  Finset.Icc (max 3 (j.val + 1 - 9)) 29

def directNode (i : ℕ) (k : Fin 9) : ℝ :=
  if h : 2 ≤ i ∧ i ≤ 10 then nodeBasis k ⟨i - 2, by omega⟩ else 0

def sigmaNode (i : ℕ) : ℝ :=
  if 2 ≤ i ∧ i ≤ 10 then 0 else log (4 / (rNode i - 1))

def tailNode (i : ℕ) (k : Fin 9) : ℝ :=
  if 2 ≤ i ∧ i ≤ 10 then 0 else tailIntegral (rNode i) k

def paidNode (i : ℕ) (k : Fin 9) : ℝ :=
  if h : 2 ≤ i ∧ i ≤ 10 then nodeBasis k ⟨i - 2, by omega⟩
  else tailCell (rNode i) k

def directMatrix (j : Fin 21) (k : Fin 9) : ℝ :=
  nodeBasis k 0 * log (rNode (gridStart (j.val + 1)) / (rNode (j.val + 1) - 1)) +
    ∑ i ∈ gridIndices j, directNode i k * log (rNode i / rNode (i - 1))

def sigmaWeight (j : Fin 21) : ℝ :=
  ∑ i ∈ gridIndices j, sigmaNode i * log (rNode i / rNode (i - 1))

def tailMatrix (j : Fin 21) (k : Fin 9) : ℝ :=
  ∑ i ∈ gridIndices j, tailNode i k * log (rNode i / rNode (i - 1))

def rationalMatrix (j : Fin 21) (k : Fin 9) : ℝ :=
  nodeBasis k 0 * logLower (rNode (j.val + 1) - 1) (rNode (gridStart (j.val + 1))) +
    ∑ i ∈ gridIndices j, paidNode i k * logLower (rNode (i - 1)) (rNode i)

theorem grid_mem_bounds {j : Fin 21} {i : ℕ} (hi : i ∈ gridIndices j) :
    2 ≤ i ∧ i ≤ 29 := by
  have hh := Finset.mem_Icc.mp hi
  constructor <;> omega

theorem extended_bounds {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29)
    (h : ¬ (2 ≤ i ∧ i ≤ 10)) : 3 ≤ rNode i ∧ rNode i ≤ 5 := by
  have hh := rNode_mono (show 10 ≤ i by omega)
  norm_num [rNode] at hh
  exact ⟨hh, (rNode_bounds hi29).2⟩

theorem extended_basis_decomposition {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) (k : Fin 9) :
    extendedNode (nodeBasis k) i =
      directNode i k + aProfile (nineProfile (nodeBasis k)) * sigmaNode i + tailNode i k := by
  by_cases h : 2 ≤ i ∧ i ≤ 10
  · simp [extendedNode, directNode, sigmaNode, tailNode, h]
  · have hb := extended_bounds hi hi29 h
    simp only [extendedNode, directNode, sigmaNode, tailNode, dite_eq_right h, ite_eq_right h, zero_add]
    exact eProfile_basis_decomposition hb.1 hb.2 k

theorem transferMatrix_decomposition (j : Fin 21) (k : Fin 9) :
    transferMatrix j k =
      directMatrix j k + aProfile (nineProfile (nodeBasis k)) * sigmaWeight j + tailMatrix j k := by
  unfold transferMatrix originalTransfer directMatrix sigmaWeight tailMatrix
  change _ + (∑ i ∈ gridIndices j, _) = _
  have he : (∑ i ∈ gridIndices j, extendedNode (nodeBasis k) i *
      log (rNode i / rNode (i - 1))) =
      ∑ i ∈ gridIndices j,
        (directNode i k + aProfile (nineProfile (nodeBasis k)) * sigmaNode i + tailNode i k) *
          log (rNode i / rNode (i - 1)) := by
    apply Finset.sum_congr rfl
    intro i hit
    rw [extended_basis_decomposition (grid_mem_bounds hit).1 (grid_mem_bounds hit).2]
  rw [he]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [gridStart, add_assoc]

theorem paidNode_nonneg {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) (k : Fin 9) :
    0 ≤ paidNode i k := by
  unfold paidNode
  split_ifs with h
  · exact nodeBasis_nonneg k _
  · exact tailCell_nonneg (extended_bounds hi hi29 h).1 k

theorem paidNode_le_direct_tail {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) (k : Fin 9) :
    paidNode i k ≤ directNode i k + tailNode i k := by
  by_cases h : 2 ≤ i ∧ i ≤ 10
  · simp [paidNode, directNode, tailNode, h]
  · have hb := extended_bounds hi hi29 h
    simpa only [paidNode, directNode, tailNode, dite_eq_right h, ite_eq_right h, zero_add,
      ← logMoment_basis_eq hb.1 hb.2] using tailCell_le_logMoment hb.1 hb.2 k

theorem sigmaWeight_nonneg (j : Fin 21) : 0 ≤ sigmaWeight j := by
  apply Finset.sum_nonneg
  intro i hit
  have hb := grid_mem_bounds hit
  apply mul_nonneg
  · unfold sigmaNode
    split_ifs with h
    · exact le_rfl
    · have he := extended_bounds hb.1 hb.2 h
      exact log_nonneg ((one_le_div (by linarith : 0 < rNode i - 1)).mpr (by linarith))
  · exact log_nonneg ((one_le_div (rNode_pos _)).mpr (rNode_mono (by omega)))

theorem rationalMatrix_nonneg (j : Fin 21) (k : Fin 9) : 0 ≤ rationalMatrix j k := by
  have hb := start_bounds (j := j.val + 1) (by omega) (by omega)
  apply add_nonneg
  · exact mul_nonneg (nodeBasis_nonneg k 0)
      (logLower_nonneg (by linarith : 0 < rNode (j.val + 1) - 1) hb.2.2.2)
  · apply Finset.sum_nonneg
    intro i hit
    exact mul_nonneg (paidNode_nonneg (grid_mem_bounds hit).1 (grid_mem_bounds hit).2 k)
      (logLower_nonneg (rNode_pos _) (rNode_mono (by omega)))

theorem rationalMatrix_le_direct_tail (j : Fin 21) (k : Fin 9) :
    rationalMatrix j k ≤ directMatrix j k + tailMatrix j k := by
  have hb := start_bounds (j := j.val + 1) (by omega) (by omega)
  unfold rationalMatrix directMatrix tailMatrix
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (logLower_le (by linarith : 0 < rNode (j.val + 1) - 1) hb.2.2.2) (nodeBasis_nonneg k 0)
  · apply Finset.sum_le_sum
    intro i hit
    rw [← add_mul]
    exact mul_le_mul (paidNode_le_direct_tail (grid_mem_bounds hit).1 (grid_mem_bounds hit).2 k)
      (logLower_le (rNode_pos _) (rNode_mono (by omega)))
      (logLower_nonneg (rNode_pos _) (rNode_mono (by omega)))
      ((paidNode_nonneg (grid_mem_bounds hit).1 (grid_mem_bounds hit).2 k).trans
        (paidNode_le_direct_tail (grid_mem_bounds hit).1 (grid_mem_bounds hit).2 k))

theorem rationalMatrix_lower_keeps_sigma (j : Fin 21) (k : Fin 9) :
    rationalMatrix j k + aProfile (nineProfile (nodeBasis k)) * sigmaWeight j ≤
      transferMatrix j k := by
  rw [transferMatrix_decomposition]
  linarith only [rationalMatrix_le_direct_tail j k]

end WuTarget.W02

end

end

section

-- Source: W02Rational

namespace WuTarget.W02

open NodeExtension ActualNineFeedback

open scoped BigOperators

def qNode (i : ℕ) : ℚ := 2 + (i : ℚ) / 10

def qUpper (k : Fin 9) : ℚ := (22 + (k.val : ℚ)) / 10

def qLeft (k : Fin 9) : ℚ := if k.val = 0 then 1 else (21 + (k.val : ℚ)) / 10

def qTail (S : ℚ) (k : Fin 9) : ℚ :=
  let a := max (qLeft k) (S - 2)
  let b := qUpper k
  if a ≤ b then (b - a) * (a + b - 2 * (S - 2)) / (2 * b * (b + 1)) else 0

def qPaid (i : ℕ) (k : Fin 9) : ℚ :=
  if 2 ≤ i ∧ i ≤ 10 then (if i - 2 = k.val then 1 else 0) else qTail (qNode i) k

def qLogLower (a b : ℚ) : ℚ := (b - a) / b

def qMatrix (j : Fin 21) (k : Fin 9) : ℚ :=
  (if k.val = 0 then 1 else 0) *
      qLogLower (qNode (j.val + 1) - 1) (qNode (gridStart (j.val + 1))) +
    ∑ i ∈ gridIndices j, qPaid i k * qLogLower (qNode (i - 1)) (qNode i)

def qV8 : Fin 9 → ℚ :=
  ![8039587/500000000, 7748071/500000000, 14133223/1000000000,
    12015063/1000000000, 2111073/200000000, 79677/10000000,
    5286731/1000000000, 129933/40000000, 1412473/500000000]

def qOutput (j : Fin 21) : ℚ := ∑ k : Fin 9, qMatrix j k * qV8 k

theorem qNode_cast (i : ℕ) : (qNode i : ℝ) = rNode i := by
  simp [qNode, rNode]

theorem qUpper_cast (k : Fin 9) : (qUpper k : ℝ) = upperNode k := by
  simp [qUpper, upperNode]

theorem qLeft_cast (k : Fin 9) : (qLeft k : ℝ) = upperLeft k := by
  by_cases hk : k.val = 0 <;> simp [qLeft, upperLeft, hk]

theorem qTail_cast (S : ℚ) (k : Fin 9) : (qTail S k : ℝ) = tailCell S k := by
  unfold qTail tailCell tailLeft Wu04Bypass.cell
  have he : max (qLeft k) (S - 2) ≤ qUpper k ↔
      max (upperLeft k) ((S : ℝ) - 2) ≤ upperNode k := by
    rw [← qLeft_cast, ← qUpper_cast]
    exact_mod_cast Iff.rfl
  by_cases h : max (qLeft k) (S - 2) ≤ qUpper k
  · simp only [ite_eq_left h, ite_eq_left (he.mp h)]
    push_cast
    rw [qLeft_cast, qUpper_cast]
  · simp only [ite_eq_right h, ite_eq_right (mt he.mpr h), Rat.cast_zero]

theorem qPaid_cast (i : ℕ) (k : Fin 9) : (qPaid i k : ℝ) = paidNode i k := by
  by_cases h : 2 ≤ i ∧ i ≤ 10
  · simp only [qPaid, paidNode, ite_eq_left h, dite_eq_left h, nodeBasis]
    have he : (⟨i - 2, by omega⟩ : Fin 9) = k ↔ i - 2 = k.val := Fin.ext_iff
    by_cases hk : i - 2 = k.val <;> simp [he, hk]
  · simp [qPaid, paidNode, h, qTail_cast, qNode_cast]

theorem qLogLower_cast (a b : ℚ) : (qLogLower a b : ℝ) = logLower a b := by
  simp [qLogLower, logLower]

theorem qMatrix_cast (j : Fin 21) (k : Fin 9) : (qMatrix j k : ℝ) = rationalMatrix j k := by
  unfold qMatrix rationalMatrix
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, qLogLower_cast, qPaid_cast,
    Rat.cast_sub, Rat.cast_one, qNode_cast]
  have he : (0 : Fin 9) = k ↔ k.val = 0 := by
    rw [eq_comm, Fin.ext_iff]
    rfl
  by_cases hk : k.val = 0 <;> simp [nodeBasis, he, hk]

theorem qV8_cast (k : Fin 9) : (qV8 k : ℝ) = Wu04Bypass.v8 k := by
  fin_cases k <;> norm_num [qV8, Wu04Bypass.v8]

theorem qOutput_cast (j : Fin 21) :
    (qOutput j : ℝ) = matrixApply rationalMatrix Wu04Bypass.v8 j := by
  simp [qOutput, matrixApply, qMatrix_cast, qV8_cast]

theorem apply_lower_keeps_sigma {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) (j : Fin 21) :
    matrixApply rationalMatrix z j + aProfile (nineProfile z) * sigmaWeight j ≤
      matrixApply transferMatrix z j := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_right (rationalMatrix_lower_keeps_sigma j k) (hz k))
  rw [aProfile_expansion]
  simp only [matrixApply, add_mul, Finset.sum_add_distrib, Finset.sum_mul] at hh ⊢
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh

end WuTarget.W02

end

section

-- Source: W02Output0

namespace WuTarget.W02

theorem output0 : (11285954 : ℚ) / 1000000000 ≤ qOutput 0 := by
  decide +kernel

end WuTarget.W02

end

section

-- Source: W02Certified

namespace WuTarget.W02

open NodeExtension ActualNineFeedback

def lowerNumerators : Fin 21 → ℕ :=
  ![11285954, 10555082, 9824211, 9093339, 8362468, 7631596, 6900724,
    6169853, 5438981, 4708110, 3977238, 3246367, 2572621, 1983737,
    1503135, 1097159, 802059, 613247, 501236, 407071, 327026]

def lowerVector (j : Fin 21) : ℚ := (lowerNumerators j : ℚ) / 1000000000

theorem output_lower (j : Fin 21) : lowerVector j ≤ qOutput j := by
  fin_cases j
  · exact output0
  all_goals decide +kernel

theorem lowerVector_pos (j : Fin 21) : 0 < lowerVector j := by
  fin_cases j <;> norm_num [lowerVector, lowerNumerators]

end WuTarget.W02

end

section

-- Source: W02AcceptedGain

noncomputable section

namespace WuTarget.W02Accepted

open Wu2008DoubleSieve ActualNineFeedback NodeExtension DirectFiniteF6

def enhancedNodes (j : Fin 21) : ℝ :=
  matrixApply W02.rationalMatrix W04Accepted.enhanced j +
    aProfile (nineProfile W04Accepted.enhanced) * W02.sigmaWeight j

theorem sigma_nonneg : 0 ≤ aProfile (nineProfile W04Accepted.enhanced) :=
  (profiles_nonneg (fun t _ => nineProfile_nonneg W04Accepted.enhanced_nonneg t)).1

theorem table_le_enhancedNodes (j : Fin 21) :
    (W02.lowerVector j : ℝ) ≤ enhancedNodes j := by
  have h : (W02.lowerVector j : ℝ) ≤ (W02.qOutput j : ℝ) := by
    exact_mod_cast W02.output_lower j
  rw [W02.qOutput_cast] at h
  have hm := matrixApply_mono W02.rationalMatrix_nonneg W04Accepted.old_le_enhanced j
  exact (h.trans hm).trans
    (le_add_of_nonneg_right (mul_nonneg sigma_nonneg (W02.sigmaWeight_nonneg j)))

theorem enhancedNodes_le_transfer (j : Fin 21) :
    enhancedNodes j ≤ matrixApply transferMatrix W04Accepted.enhanced j :=
  W02.apply_lower_keeps_sigma W04Accepted.enhanced_nonneg j

def nodeGain : ℝ := Gamma enhancedNodes 0

theorem tableGain_le_nodeGain :
    Gamma (fun j => (W02.lowerVector j : ℝ)) 0 ≤ nodeGain :=
  Gamma_mono table_le_enhancedNodes le_rfl

theorem nodeGain_le_full : nodeGain ≤ W01.lowGain W04Accepted.enhanced :=
  Gamma_mono enhancedNodes_le_transfer le_rfl

end WuTarget.W02Accepted

end

end

section

-- Source: W11CreditAcceptedBudget

noncomputable section

namespace WuTarget.W11CreditAccepted

open Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

def paymentSlack : ℝ := (W11Credit.payment-1357218/1000000)/4

theorem paymentSlack_pos : 0 < paymentSlack :=
  div_pos (sub_pos.mpr W11Credit.payment_bounds.1) (by norm_num)

def remainingCoefficient : ℝ :=
  (sixthMain-original10-original11+W02Accepted.nodeGain)/4 +
    W14Accepted.retainedSlack + W12Accepted.debitSlack + paymentSlack

def paidCoefficient : ℝ := remainingCoefficient + 50659/800000

theorem paid_exact : paidCoefficient =
    (W11Credit.payment+sixthMain-original10-original11+W02Accepted.nodeGain)/4 +
      W14Accepted.retainedSlack + W12Accepted.debitSlack +
      535927/200000+2493/4000000-2956239/1000000 := by
  unfold paidCoefficient remainingCoefficient paymentSlack
  ring

theorem payment_le_selected : W11Credit.payment ≤ W11Accepted.selectedCredit :=
  W11Credit.payment_le_credit.trans W11Accepted.correlated_credit_le

theorem paid_le_previous : paidCoefficient ≤ W12Accepted.paidCoefficient W04Accepted.enhanced := by
  rw [paid_exact]
  unfold W12Accepted.paidCoefficient W12Accepted.remainingCoefficient W12Accepted.otherCoefficient
  linarith only [payment_le_selected, W02Accepted.nodeGain_le_full]

theorem paid_lt_actual : paidCoefficient < W01.ordinaryCoefficient W04Accepted.enhanced :=
  paid_le_previous.trans_lt (W12Accepted.paid_lt_actual W04Accepted.enhanced)

theorem ordinary_P2_paid {ε dmax : ℝ} (hε : 0 < ε) (hdmax : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < dmax ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (paidCoefficient-ε)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) :=
  ParentScalarCount.from_enhanced paid_lt_actual.le hε hdmax

end WuTarget.W11CreditAccepted

end

end

section

-- Source: WE10FourMajorData

noncomputable section

open Real Wu2008DoubleSieve FourRoughClosedMass

namespace WuTarget.E10FourMajor

def z0 : ℝ := (alpha+3*beta)/4

def slope : ℝ := z0/(lam-z0)

def crossCap : ℝ :=
  SharpLogRecurrence.upperLog ((lam-z0)/beta)-
    slope*SharpLogRecurrence.lowerLog (beta/z0)

def recipCoeff (i : Fin 5) : ℝ :=
  ![1/beta,1/beta,1/(2*beta),1/(6*beta),1/(24*alpha)] i

def capTerm (i : Fin 5) : ℝ :=
  (4/7)*recipCoeff i*
    (crossCap*W13Tight.momentUpper (i.val+2)/(i.val+2 : ℝ)+
      (1+slope)*W13Tight.momentUpper (i.val+3)/(2*(i.val+3 : ℝ)))

def pairCap : ℝ := ∑ i : Fin 5, capTerm i

theorem fixed_geometry_major :
    0 < alpha ∧ alpha ≤ beta ∧ alpha ≤ z0 ∧ z0 ≤ beta ∧
    beta ≤ lam-beta ∧ 0 < beta ∧ 0 < z0 ∧ 0 < lam-z0 := by
  norm_num [alpha,beta,lam,z0,truncatedSixthLowerAlpha,
    truncatedSixthLowerBeta,truncatedSixthLowerLambda]

theorem slope_pos : 0 < slope := by
  unfold slope
  exact div_pos fixed_geometry_major.2.2.2.2.2.2.1
    fixed_geometry_major.2.2.2.2.2.2.2

theorem crossCap_pos : 0 < crossCap := by
  norm_num [crossCap,slope,z0,SharpLogRecurrence.upperLog,SharpLogRecurrence.lowerLog,
    alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda]

theorem recipCoeff_pos (i : Fin 5) : 0 < recipCoeff i := by
  fin_cases i <;>
    norm_num [recipCoeff,alpha,beta,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

theorem pairCap_lt_target : pairCap < (7/10 : ℝ) := by
  norm_num [pairCap,capTerm,Fin.sum_univ_succ,recipCoeff,crossCap,slope,z0,
    W13Tight.momentUpper,W13Tight.discount,W13Tight.primitive,
    W13.h,W13.d,W13.k,W13.cut,FourLogAffine.u,
    SharpLogRecurrence.upperLog,SharpLogRecurrence.lowerLog,
    alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda]

end WuTarget.E10FourMajor

end

end

section

-- Source: WE10FourMajorEnvelopes

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass ClassicalLogFourBounds

namespace WuTarget.E10FourMajor

theorem anchored_nonneg {f g : ℝ → ℝ} {L s : ℝ} (hs : s ∈ Icc 0 L)
    (hf : f 0 = 0) (hd : ∀ x ∈ Icc 0 L, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc 0 L, 0 ≤ g x) : 0 ≤ f s := by
  have hm : MonotoneOn f (Icc 0 L) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  have h := hm ⟨le_refl 0,hs.1.trans hs.2⟩ hs hs.1
  rwa [hf] at h

set_option maxHeartbeats 2000000 in

theorem exp_cubic_remainder {B L s : ℝ} (hs : s ∈ Icc 0 L)
    (hB : exp L ≤ B) :
    exp s ≤ 1+s+s^2/2+s^3/6+B*s^4/24 := by
  have h0 (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ B-exp x :=
    sub_nonneg.mpr ((exp_le_exp.mpr hx.2).trans hB)
  have h1 (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ 1+B*x-exp x := by
    apply anchored_nonneg (f := fun x => 1+B*x-exp x) hx (by simp)
      (fun y _ => ?_) h0
    convert ((hasDerivAt_const y (1 : ℝ)).add
      ((hasDerivAt_id y).const_mul B)).sub (hasDerivAt_exp y) using 1 <;>
      first | rfl | ring
  have h2 (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ 1+x+B*x^2/2-exp x := by
    apply anchored_nonneg (f := fun x => 1+x+B*x^2/2-exp x) hx (by simp)
      (fun y _ => ?_) h1
    convert (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).const_mul B |>.div_const 2)).sub
        (hasDerivAt_exp y) using 1 <;> first | rfl | (dsimp; ring)
  have h3 (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ 1+x+x^2/2+B*x^3/6-exp x := by
    apply anchored_nonneg (f := fun x => 1+x+x^2/2+B*x^3/6-exp x) hx (by simp)
      (fun y _ => ?_) h2
    convert ((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 3).const_mul B |>.div_const 6)).sub
        (hasDerivAt_exp y) using 1 <;> first | rfl | (dsimp; ring)
  have h4 : 0 ≤ 1+s+s^2/2+s^3/6+B*s^4/24-exp s := by
    apply anchored_nonneg (f := fun x => 1+x+x^2/2+x^3/6+B*x^4/24-exp x) hs (by simp)
      (fun y _ => ?_) h3
    convert (((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 3).div_const 6)).add
      (((hasDerivAt_id y).pow 4).const_mul B |>.div_const 24)).sub
        (hasDerivAt_exp y) using 1 <;> first | rfl | (dsimp; ring)
  linarith only [h4]

def reciprocalCap (y : ℝ) : ℝ :=
  ∑ i : Fin 5, recipCoeff i*(FourLogAffine.ell y)^i.val

theorem reciprocal_upper {y : ℝ} (hy : y ∈ Icc alpha beta) :
    1/y ≤ reciprocalCap y := by
  have ha := fixed_geometry_major.1
  have hb := fixed_geometry_major.2.2.2.2.2.1
  have hy0 := ha.trans_le hy.1
  have hs : FourLogAffine.ell y ∈ Icc 0 tailLog := by
    refine ⟨FourLogAffine.ell_nonneg hy.1 hy.2,?_⟩
    unfold FourLogAffine.ell tailLog
    linarith only [log_le_log ha hy.1]
  have heL : exp tailLog = beta/alpha := by
    rw [tailLog,exp_sub,exp_log hb,exp_log ha]
  have hey : exp (FourLogAffine.ell y) = beta/y := by
    rw [FourLogAffine.ell,exp_sub,exp_log hb,exp_log hy0]
  have ht := exp_cubic_remainder hs heL.le
  rw [hey] at ht
  have hp := div_le_div_of_nonneg_right ht hb.le
  have hlhs : beta/y/beta = 1/y := by field_simp
  rw [hlhs] at hp
  unfold reciprocalCap
  simp only [Fin.sum_univ_succ,recipCoeff,Fin.val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.coe_ofNat_eq_mod]
  norm_num only [pow_zero,pow_one]
  convert hp using 1 <;> first | rfl | (field_simp; ring)

theorem cross_tangent {z : ℝ} (hz : z ∈ Icc alpha beta) :
    log (lam-z)-log beta ≤ crossCap+slope*FourLogAffine.ell z := by
  have hb := fixed_geometry_major.2.2.2.2.2.1
  have hz0 := fixed_geometry_major.1.trans_le hz.1
  have hbase := fixed_geometry_major.2.2.2.2.2.2.1
  have hden := fixed_geometry_major.2.2.2.2.2.2.2
  have hlz : 0 < lam-z := by
    linarith only [fixed_geometry_major.2.2.2.2.1,hz.2,hb]
  have ht := log_le_sub_one_of_pos (div_pos hlz hden)
  rw [log_div hlz.ne' hden.ne'] at ht
  have ht' : log (lam-z)-log (lam-z0) ≤ (z0-z)/(lam-z0) := by
    convert ht using 1
    field_simp
    ring
  have hzlog := log_le_sub_one_of_pos (div_pos hz0 hbase)
  rw [log_div hz0.ne' hbase.ne'] at hzlog
  have hm := mul_le_mul_of_nonneg_left hzlog slope_pos.le
  have hid : slope*(z/z0-1) = (z-z0)/(lam-z0) := by
    unfold slope
    field_simp
  rw [hid] at hm
  have htangent :
      log (lam-z)-log beta ≤
        log ((lam-z0)/beta)-slope*log (beta/z0)+slope*FourLogAffine.ell z := by
    rw [log_div hden.ne' hb.ne',log_div hb.ne' hbase.ne']
    unfold FourLogAffine.ell
    ring_nf at ht' hm ⊢
    linarith only [ht',hm]
  have hbc : (1 : ℝ) ≤ (lam-z0)/beta := by
    apply (le_div_iff₀ hb).mpr
    linarith only [fixed_geometry_major.2.2.2.1,fixed_geometry_major.2.2.2.2.1]
  have hzb : (1 : ℝ) ≤ beta/z0 :=
    (le_div_iff₀ hbase).mpr (by simpa using fixed_geometry_major.2.2.2.1)
  have hu := SharpLogRecurrence.log_upper hbc
  have hl := mul_le_mul_of_nonneg_left (SharpLogRecurrence.log_lower hzb) slope_pos.le
  unfold crossCap
  linarith only [htangent,hu,hl]

end WuTarget.E10FourMajor

end

end

section

-- Source: WE10FourMajorInner

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass ClassicalLogFourBounds

namespace WuTarget.E10FourMajor

theorem kernel_upper {x y z t : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hz : alpha ≤ z) (ht : alpha ≤ t) :
    regularKernel x y z t ≤ (4/7)/(x*y^2*z*t) := by
  have ha := fixed_geometry_major.1
  have hx0 := ha.trans_le hx
  have hy0 := ha.trans_le hy
  have hz0 := ha.trans_le hz
  have ht0 := ha.trans_le ht
  have h := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (show (7/4 : ℝ) ≤ max 2 (parameter x y z t) from
      le_trans (by norm_num) (le_max_left _ _))
  have he : regularKernel x y z t =
      LiLiuPrereqBuchstab.buchstab (max 2 (parameter x y z t))/(x*y^2*z*t) := by
    simp only [regularKernel,clip,max_eq_right hx,max_eq_right hy,
      max_eq_right hz,max_eq_right ht]
  rw [he]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem inner10_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hz : z ∈ Icc alpha beta) :
    regularInner10 x y z ≤ (4/7)/(x*y^2*z)*FourLogAffine.ell z := by
  have h := integral_le_log_tail (f := fun t => regularKernel x y z t)
    (C := (4/7)/(x*y^2*z))
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    (fixed_geometry_major.1.trans_le hz.1) hz.2 0 (fun t ht => by
      simpa only [pow_zero,mul_one,div_div,mul_assoc] using
        kernel_upper hx hy hz.1 (hz.1.trans ht.1))
  simpa only [regularInner10,FourLogAffine.ell,Nat.cast_zero,zero_add,pow_one,div_one] using h

theorem inner11_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hz : z ∈ Icc alpha beta) :
    regularInner11 x y z ≤
      (4/7)/(x*y^2*z)*(crossCap+slope*FourLogAffine.ell z) := by
  have ha := fixed_geometry_major.1
  have hb := fixed_geometry_major.2.2.2.2.2.1
  have ho : beta ≤ lam-z := by
    linarith only [hz.2,fixed_geometry_major.2.2.2.2.1]
  have h := integral_le_log_tail (f := fun t => regularKernel x y z t)
    (C := (4/7)/(x*y^2*z))
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    hb ho 0 (fun t ht => by
      simpa only [pow_zero,mul_one,div_div,mul_assoc] using
        kernel_upper hx hy hz.1 (fixed_geometry_major.2.1.trans ht.1))
  change regularInner11 x y z ≤ _ at h
  norm_num only [Nat.cast_zero,zero_add,pow_one,div_one] at h
  have hc : 0 ≤ (4/7)/(x*y^2*z) := by
    have hx0 := ha.trans_le hx
    have hy0 := ha.trans_le hy
    have hz0 := ha.trans_le hz.1
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left (cross_tangent hz) hc)

theorem middle_pair_upper {x y : ℝ} (hx : alpha ≤ x) (hy : y ∈ Icc alpha beta) :
    regularMiddle10 x y+regularMiddle11 x y ≤
      (4/7)/(x*y^2)*
        (crossCap*FourLogAffine.ell y+(1+slope)*FourLogAffine.ell y^2/2) := by
  have hi10 := (regularInner10_continuous.comp
    (f := fun z : ℝ => (x,y,z)) (by fun_prop)).intervalIntegrable (μ := volume) y beta
  have hi11 := (regularInner11_continuous.comp
    (f := fun z : ℝ => (x,y,z)) (by fun_prop)).intervalIntegrable (μ := volume) y beta
  change IntervalIntegrable (fun z => regularInner10 x y z) volume y beta at hi10
  change IntervalIntegrable (fun z => regularInner11 x y z) volume y beta at hi11
  have hi := FourLogAffine.integral_le_two_tails
    (f := fun z => regularInner10 x y z+regularInner11 x y z)
    (C := (4/7)*crossCap/(x*y^2)) (D := (4/7)*(1+slope)/(x*y^2))
    ((regularInner10_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop)).add
      (regularInner11_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop)))
    (fixed_geometry_major.1.trans_le hy.1) hy.2 0 1 (fun z hz => by
      have h10 := inner10_upper hx hy.1 ⟨hy.1.trans hz.1,hz.2⟩
      have h11 := inner11_upper hx hy.1 ⟨hy.1.trans hz.1,hz.2⟩
      have hs := add_le_add h10 h11
      convert hs using 1; (simp only [pow_zero,pow_one,FourLogAffine.ell]; ring))
  rw [intervalIntegral.integral_add hi10 hi11] at hi
  change regularMiddle10 x y+regularMiddle11 x y ≤ _ at hi
  convert hi using 1
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,one_add_one_eq_two,pow_one,div_one]
  unfold FourLogAffine.ell
  ring

end WuTarget.E10FourMajor

end

end

section

-- Source: WE10FourMajorOuter

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass ClassicalLogFourBounds

namespace WuTarget.E10FourMajor

def middleTerm (i : Fin 5) (x y : ℝ) : ℝ :=
  (4/7)*recipCoeff i/x*
    (crossCap*(FourLogAffine.ell y)^(i.val+1)/y+
      (1+slope)*(FourLogAffine.ell y)^(i.val+2)/(2*y))

def coefA (i : Fin 5) : ℝ := (4/7)*recipCoeff i*crossCap/(i.val+2 : ℝ)

def coefB (i : Fin 5) : ℝ := (4/7)*recipCoeff i*(1+slope)/(2*(i.val+3 : ℝ))

def profileTerm (i : Fin 5) (x : ℝ) : ℝ :=
  coefA i*W13.tail (i.val+2) x+coefB i*W13.tail (i.val+3) x

def profile (x : ℝ) : ℝ := ∑ i : Fin 5, profileTerm i x

theorem coefficients_pos (i : Fin 5) : 0 < coefA i ∧ 0 < coefB i := by
  have hc := recipCoeff_pos i
  have hcross := crossCap_pos
  have hs := slope_pos
  unfold coefA coefB
  constructor <;> positivity

theorem middle_sum_identity (x y : ℝ) :
    (∑ i : Fin 5, middleTerm i x y) =
      (4/7)/(x*y)*reciprocalCap y*
        (crossCap*FourLogAffine.ell y+(1+slope)*FourLogAffine.ell y^2/2) := by
  unfold reciprocalCap
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold middleTerm
  simp only [pow_add,pow_one]
  ring

theorem middle_le_sum {x y : ℝ} (hx : alpha ≤ x) (hy : y ∈ Icc alpha beta) :
    regularMiddle10 x y+regularMiddle11 x y ≤ ∑ i : Fin 5, middleTerm i x y := by
  rw [middle_sum_identity]
  have ha := fixed_geometry_major.1
  have hx0 := ha.trans_le hx
  have hy0 := ha.trans_le hy.1
  have hell := FourLogAffine.ell_nonneg hy.1 hy.2
  have hs := slope_pos
  have hc := crossCap_pos
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reciprocal_upper hy)
      (show 0 ≤ (4/7)/(x*y) by positivity))
    (show 0 ≤ crossCap*FourLogAffine.ell y+
      (1+slope)*FourLogAffine.ell y^2/2 by positivity)
  have hi := middle_pair_upper hx hy
  apply hi.trans
  convert hp using 1
  ring

theorem middleTerm_eq (i : Fin 5) (x y : ℝ) :
    middleTerm i x y =
      ((4/7)*recipCoeff i*crossCap/x)*(log beta-log y)^(i.val+1)/y+
      ((4/7)*recipCoeff i*(1+slope)/(2*x))*(log beta-log y)^(i.val+2)/y := by
  unfold middleTerm FourLogAffine.ell
  ring

theorem middleTerm_integrable (i : Fin 5) {x : ℝ} (hx : 0 < x) (hxb : x ≤ beta) :
    IntervalIntegrable (middleTerm i x) volume x beta := by
  have he := funext (middleTerm_eq i x)
  rw [he]
  exact (FourLogAffine.tail_integrable hx hxb (i.val+1)).add
    (FourLogAffine.tail_integrable hx hxb (i.val+2))

theorem middleTerm_integral (i : Fin 5) {x : ℝ} (hx : 0 < x) (hxb : x ≤ beta) :
    (∫ y in x..beta, middleTerm i x y) = profileTerm i x := by
  rw [funext (middleTerm_eq i x)]
  rw [FourLogAffine.integral_two_tails hx hxb (i.val+1) (i.val+2)]
  unfold profileTerm coefA coefB W13.tail
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show i.val+1+1 = i.val+2 by omega,show i.val+2+1 = i.val+3 by omega]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem outer_pair_upper {x : ℝ} (hx : x ∈ Icc alpha beta) :
    regularOuter10 x+regularOuter11 x ≤ profile x := by
  have hx0 := fixed_geometry_major.1.trans_le hx.1
  have hi10 := (regularMiddle10_continuous.comp
    (f := fun y : ℝ => (x,y)) (by fun_prop)).intervalIntegrable (μ := volume) x beta
  have hi11 := (regularMiddle11_continuous.comp
    (f := fun y : ℝ => (x,y)) (by fun_prop)).intervalIntegrable (μ := volume) x beta
  change IntervalIntegrable (fun y => regularMiddle10 x y) volume x beta at hi10
  change IntervalIntegrable (fun y => regularMiddle11 x y) volume x beta at hi11
  have his : IntervalIntegrable (fun y => ∑ i : Fin 5, middleTerm i x y) volume x beta :=
    IntervalIntegrable.sum Finset.univ (fun i _ => middleTerm_integrable i hx0 hx.2)
  have hi := intervalIntegral.integral_mono_on hx.2 (hi10.add hi11) his
    (fun y hy => middle_le_sum hx.1 ⟨hx.1.trans hy.1,hy.2⟩)
  rw [intervalIntegral.integral_add hi10 hi11,
    intervalIntegral.integral_finsetSum (fun i _ => middleTerm_integrable i hx0 hx.2)] at hi
  change regularOuter10 x+regularOuter11 x ≤ _ at hi
  simp_rw [middleTerm_integral _ hx0 hx.2] at hi
  exact hi

end WuTarget.E10FourMajor

end

end

section

-- Source: WE10FourMajorWeighted

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve Wu08OriginalFourWeights

open FourRoughClosedMass WuTarget.W13

namespace WuTarget.E10FourMajor

def momentTerm (i : Fin 5) : ℝ :=
  coefA i*moment (i.val+2)+coefB i*moment (i.val+3)

theorem profileTerm_integrable (i : Fin 5) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (profileTerm i) volume a b :=
  ((tail_continuousOn (i.val+2) ha hab).intervalIntegrable.const_mul (coefA i)).add
    ((tail_continuousOn (i.val+3) ha hab).intervalIntegrable.const_mul (coefB i))

theorem profile_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable profile volume a b :=
  IntervalIntegrable.sum Finset.univ (fun i _ => profileTerm_integrable i ha hab)

theorem weighted_profileTerm_integrable (i : Fin 5) :
    IntervalIntegrable (fun x => profileTerm i x/(1-x)) volume alpha cut := by
  convert ((weighted_tail_integrable (i.val+2)).const_mul (coefA i)).add
    ((weighted_tail_integrable (i.val+3)).const_mul (coefB i)) using 1
  funext x
  unfold profileTerm
  ring

theorem weighted_profile_integrable :
    IntervalIntegrable (fun x => profile x/(1-x)) volume alpha cut := by
  have he : (fun x => profile x/(1-x)) =
      (fun x => ∑ i : Fin 5, profileTerm i x/(1-x)) := by
    funext x
    simp only [profile,Finset.sum_div]
  rw [he]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => weighted_profileTerm_integrable i)

theorem profile_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, profile x) =
      ∑ i : Fin 5, (coefA i*(∫ x in a..b, tail (i.val+2) x)+
        coefB i*(∫ x in a..b, tail (i.val+3) x)) := by
  unfold profile
  rw [intervalIntegral.integral_finsetSum (fun i _ => profileTerm_integrable i ha hab)]
  apply Finset.sum_congr rfl
  intro i _
  unfold profileTerm
  rw [intervalIntegral.integral_add
    ((tail_continuousOn (i.val+2) ha hab).intervalIntegrable.const_mul (coefA i))
    ((tail_continuousOn (i.val+3) ha hab).intervalIntegrable.const_mul (coefB i))]
  simp only [intervalIntegral.integral_const_mul]

theorem weighted_profile_integral :
    (∫ x in alpha..cut, profile x/(1-x)) =
      ∑ i : Fin 5, (coefA i*(∫ x in alpha..cut, tail (i.val+2) x/(1-x))+
        coefB i*(∫ x in alpha..cut, tail (i.val+3) x/(1-x))) := by
  have he : (fun x => profile x/(1-x)) =
      (fun x => ∑ i : Fin 5, profileTerm i x/(1-x)) := by
    funext x
    simp only [profile,Finset.sum_div]
  rw [he,intervalIntegral.integral_finsetSum (fun i _ => weighted_profileTerm_integrable i)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun x => profileTerm i x/(1-x)) =
      (fun x => coefA i*(tail (i.val+2) x/(1-x))+
        coefB i*(tail (i.val+3) x/(1-x))) := by
    funext x
    unfold profileTerm
    ring
  rw [hi,intervalIntegral.integral_add
    ((weighted_tail_integrable (i.val+2)).const_mul (coefA i))
    ((weighted_tail_integrable (i.val+3)).const_mul (coefB i))]
  simp only [intervalIntegral.integral_const_mul]

theorem weighted_amount_identity :
    (36/5)*(∫ x in alpha..cut, profile x/(1-x))+
      8*(∫ x in cut..beta, profile x) = ∑ i : Fin 5, momentTerm i := by
  rw [weighted_profile_integral,
    profile_integral (geometry.1.trans_le geometry.2.1) geometry.2.2.1,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold momentTerm moment
  ring

theorem original_pair_le_moments :
    original10+original11 ≤ ∑ i : Fin 5, momentTerm i := by
  have hs10 := weighted_integrable regularOuter10_continuous
  have hs11 := weighted_integrable regularOuter11_continuous
  change IntervalIntegrable (fun x => regularOuter10 x/(1-x)) volume alpha cut at hs10
  change IntervalIntegrable (fun x => regularOuter11 x/(1-x)) volume alpha cut at hs11
  have hl10 := regularOuter10_continuous.intervalIntegrable (μ := volume) cut beta
  have hl11 := regularOuter11_continuous.intervalIntegrable (μ := volume) cut beta
  have hs := intervalIntegral.integral_mono_on geometry.2.1
    (hs10.add hs11) weighted_profile_integrable (fun x hx => by
      have hden : 0 ≤ 1-x := by linarith only [hx.2,geometry.2.2.2]
      simpa only [add_div] using div_le_div_of_nonneg_right
        (outer_pair_upper ⟨hx.1,hx.2.trans geometry.2.2.1⟩) hden)
  have hl := intervalIntegral.integral_mono_on geometry.2.2.1
    (hl10.add hl11)
    (profile_integrable (geometry.1.trans_le geometry.2.1) geometry.2.2.1)
    (fun x hx => outer_pair_upper ⟨geometry.2.1.trans hx.1,hx.2⟩)
  rw [intervalIntegral.integral_add hs10 hs11] at hs
  rw [intervalIntegral.integral_add hl10 hl11] at hl
  rw [← weighted_amount_identity]
  unfold original10 original11 original
  dsimp only [cut] at hs hl ⊢
  linarith only [hs,hl]

theorem momentTerm_upper (i : Fin 5) : momentTerm i ≤ capTerm i := by
  have ha := mul_le_mul_of_nonneg_left (W13Tight.moment_upper (i.val+2))
    (coefficients_pos i).1.le
  have hb := mul_le_mul_of_nonneg_left (W13Tight.moment_upper (i.val+3))
    (coefficients_pos i).2.le
  have h := add_le_add ha hb
  change momentTerm i ≤ _ at h
  convert h using 1
  unfold capTerm coefA coefB
  ring

theorem original_pair_upper : original10+original11 ≤ pairCap :=
  original_pair_le_moments.trans (Finset.sum_le_sum (fun i _ => momentTerm_upper i))

theorem original_pair_lt_target : original10+original11 < (7/10 : ℝ) :=
  original_pair_upper.trans_lt pairCap_lt_target

theorem original_pair_target : original10+original11 ≤ (7/10 : ℝ) :=
  original_pair_lt_target.le

end WuTarget.E10FourMajor

end

end

section

-- Source: WE01BaselineScalars

noncomputable section

namespace WuTarget.E01Baseline

open Wu2008DoubleSieve

open scoped BigOperators

def sixthLower : ℝ :=
  202336402660230860205404966267711845334006044343373363295235452810817151516961770444240411014965953109586026880813589365754920263743722380097518581197059530845369216115236 /
  53618170777112238448784645379855494357163896815563533107565535159387848249131615964127943452394523098369336655334487493332053030388118468085836555244767545599265443123453

theorem sixth_exact : Phase25.newSixth = sixthLower := by
  norm_num [sixthLower, Phase25.newSixth, Phase25.endpointRational,
    Phase25.kx, Phase25.qb1, Phase25.qm1, Phase25.qp1,
    Phase25.ratioz, Phase25.ratiob, Phase25.ratiom, Phase25.ratiop,
    Phase25.polez, Phase25.poleb, Phase25.polem, Phase25.polep,
    SharpMassBalance.a, SharpMassBalance.b,
    truncatedSixthLowerAlpha, truncatedSixthLowerBeta,
    SharpLogRecurrence.lowerLog, SharpLogRecurrence.upperLog]

def gammaLower : ℝ := 3565586756538117/163529108750000000

theorem gamma_exact :
    (∑ j : Fin 21, W03.paidWeights j * (W02.lowerVector j : ℝ)) = gammaLower := by
  norm_num [Fin.sum_univ_succ, W03.paidWeights, W02.lowerVector,
    W02.lowerNumerators, gammaLower]

end WuTarget.E01Baseline

end

end

section

-- Source: WE01BaselineBudget

noncomputable section

namespace WuTarget.E01Baseline

open Wu2008DoubleSieve

theorem sixth_lower : sixthLower ≤ Wu08TerminalAlignment.sixthMain := by
  rw [← sixth_exact]
  exact Phase25.actual_sixth_ge_new

theorem node_lower : gammaLower ≤ W02Accepted.nodeGain := by
  rw [← gamma_exact]
  have hw (j : Fin 21) : 0 ≤ (W02.lowerVector j : ℝ) := by
    exact_mod_cast (W02.lowerVector_pos j).le
  exact (W03.paid_weights_consumer hw).trans W02Accepted.tableGain_le_nodeGain

end WuTarget.E01Baseline

end

end
