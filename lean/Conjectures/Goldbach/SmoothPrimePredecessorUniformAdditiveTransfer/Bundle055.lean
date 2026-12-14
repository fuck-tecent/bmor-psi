import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle054

section
namespace SmoothPred.M2DetTailNorm

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2GoodGram
  SmoothPred.M2DetTailFibre SmoothPred.M2OrbitFourier SmoothPred.M6Elimination
  SmoothPred.M2GcdTails

noncomputable section

private theorem row_cauchy {X : Type*} [Fintype X] (a f : X → ℂ) :
    ‖∑ y, a y*f y‖^2 ≤ (∑ y, ‖a y‖)*(∑ y, ‖a y‖*‖f y‖^2) := by
  have h := norm_sum_le (Finset.univ : Finset X) (fun y => a y*f y)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun y _ => norm_nonneg (a y))
    (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
  intro y _
  apply le_of_eq
  ring


theorem schur_asymmetric {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hrow : ∀ x, ∑ y, ‖A x y‖ ≤ D) (hcol : ∀ y, ∑ x, ‖A x y‖ ≤ E) :
    ‖A‖ ≤ Real.sqrt (D*E) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X :=
    Matrix.toEuclideanCLM (n:=X) (𝕜:=ℂ) A
  change ‖T‖ ≤ Real.sqrt (D*E)
  have hs := Real.sqrt_nonneg (D*E)
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun f => ?_
  have hpoint (x : X) : (T f) x = ∑ y, A x y * f y :=
    congrArg (fun a : X → ℂ => a x) (Matrix.ofLp_toEuclideanCLM A f)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hD hE),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp_rw [hpoint]
  calc
    _ ≤ ∑ x, (∑ y, ‖A x y‖)*(∑ y, ‖A x y‖*‖f y‖^2) :=
      Finset.sum_le_sum fun x _ => row_cauchy (A x) f
    _ ≤ ∑ x, D*(∑ y, ‖A x y‖*‖f y‖^2) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = D*∑ y, (∑ x, ‖A x y‖)*‖f y‖^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ D*∑ y, E*‖f y‖^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) hD
    _ = _ := by rw [← Finset.mul_sum]; ring

variable {R q m : ℕ} [NeZero R] [NeZero q]

def rowGood (q G : ℕ) (h : Vec R) : Prop :=
  jointlyCoprime q h ∧ coordProductGcd q h ≤ G

instance (q G : ℕ) (h : Vec R) : Decidable (rowGood q G h) := by
  unfold rowGood jointlyCoprime
  infer_instance

def firstGate (q d : ℕ) (x l : Vec R) : Prop :=
  det (red (q:=q) x) (red l) = (d : ZMod q)

instance (q d : ℕ) (x l : Vec R) : Decidable (firstGate q d x l) := by
  unfold firstGate
  infer_instance

def endGram (q G : ℕ) (r B d : ZMod R) (x y : Vec R) : ℂ :=
  if rowGood q G x ∧ rowGood q G y then m5Gram (q:=q) r B d x y else 0

def detTailGram (q G : ℕ) (r B d : ZMod R) (x y : Vec R) : ℂ :=
  if rowGood q G x ∧ rowGood q G y ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)
  then m5Gram (q:=q) r B d x y else 0

omit [NeZero q] in
theorem endGram_split (G : ℕ) (r B d : ZMod R) (x y : Vec R) :
    endGram q G r B d x y = goodGram q G r B d x y + detTailGram q G r B d x y := by
  classical
  have hpair :
      goodPair q G x y ↔
        rowGood q G x ∧ rowGood q G y ∧ (detGcd q x y : ℝ) ≤ (G : ℝ)^4 := by
    unfold goodPair rowGood
    tauto
  by_cases h : rowGood q G x ∧ rowGood q G y
  · by_cases h' : (G : ℝ)^4 < (detGcd q x y : ℝ)
    · have hn : ¬ goodPair q G x y := fun h'' => (not_le_of_gt h') (hpair.mp h'').2.2
      simp only [endGram,goodGram,detTailGram,h,h',hn,and_self,ite_true,ite_false,zero_add]
    · have hy : goodPair q G x y := hpair.mpr ⟨h.1,h.2,le_of_not_gt h'⟩
      simp only [endGram,goodGram,detTailGram,h,hy,h',and_self,and_false,ite_true,ite_false,add_zero]
  · have hn : ¬goodPair q G x y := fun h' => h ⟨(hpair.mp h').1,(hpair.mp h').2.1⟩
    have hn' : ¬(rowGood q G x ∧ rowGood q G y ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)) :=
      fun h' => h ⟨h'.1,h'.2.1⟩
    simp only [endGram,goodGram,detTailGram,h,hn,hn',ite_false,add_zero]

omit [NeZero R] in
theorem detGcd_symm (x y : Vec R) : detGcd q x y = detGcd q y x := by
  unfold detGcd
  let a := det (red (q:=q) x) (red (q:=q) y)
  have he : det (red (q:=q) y) (red (q:=q) x) = ((- (a.val : ℤ) : ℤ) : ZMod q) := by
    rw [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold a det
    ring
  rw [he,gcd_val_intCast,Int.natAbs_neg,Int.natAbs_natCast]

omit [NeZero q] in
theorem m5Gram_star (r B d : ZMod R) (x y : Vec R) :
    star (m5Gram (q:=q) r B d x y) = m5Gram (q:=q) r B d y x := by
  unfold m5Gram
  simp only [star_div₀,star_sum,star_mul,star_star,star_natCast,star_pow]

theorem detTailGram_star (G : ℕ) (r B d : ZMod R) (x y : Vec R) :
    star (detTailGram q G r B d x y) = detTailGram q G r B d y x := by
  unfold detTailGram
  rw [← detGcd_symm x y]
  have he : (rowGood q G y ∧ rowGood q G x ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)) ↔
      (rowGood q G x ∧ rowGood q G y ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)) := by tauto
  by_cases h : rowGood q G x ∧ rowGood q G y ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)
  · simp only [h,and_self,ite_true,m5Gram_star]
  · have hn : ¬(rowGood q G y ∧ rowGood q G x ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)) :=
      fun h' => h (he.mp h')
    simp only [h,hn,ite_false,star_zero]

def badCell (q d G : ℕ) (x y l : Vec R) : ℝ :=
  if firstGate q d x l ∧ firstGate q d y l ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)
  then 1 else 0

omit [NeZero R] [NeZero q] in
theorem badCell_nonneg (d G : ℕ) (x y l : Vec R) :
    0 ≤ badCell q d G x y l := by unfold badCell; split <;> norm_num

omit [NeZero q] in
theorem m5Weight_abs (hd : q ∣ R) (r B : ZMod R) (d : ℕ) (x l : Vec R) :
    ‖m5Weight (q:=q) r B (d : ZMod R) x l‖ =
    if firstGate q d x l then (q : ℝ) else 0 := by
  unfold m5Weight firstGate
  rw [ZMod.cast_natCast hd]
  split
  · rw [norm_mul,Complex.norm_natCast,norm_wave,mul_one]
  · exact norm_zero

omit [NeZero q] in
theorem detTailGram_abs (hd : q ∣ R) (r B : ZMod R) (d G : ℕ) (x y : Vec R) :
    ‖detTailGram q G r B (d : ZMod R) x y‖ ≤
      ((q : ℝ)^2/(R : ℝ)^2)*(∑ l : Vec R, badCell q d G x y l) := by
  by_cases hp : rowGood q G x ∧ rowGood q G y ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)
  · rw [detTailGram,ite_eq_left hp,m5Gram,norm_div,norm_pow,Complex.norm_natCast,
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [norm_mul,norm_star,m5Weight_abs hd,m5Weight_abs hd]
    unfold badCell
    by_cases hx : firstGate q d x l <;> by_cases hy : firstGate q d y l <;>
      simp [hx,hy,hp.2.2,pow_two]
  · rw [detTailGram,ite_eq_right hp,norm_zero]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg (fun l _ => badCell_nonneg d G x y l))

omit [NeZero q] in
theorem badCell_partner_sum (d G : ℕ) {x l : Vec R} (hl : firstGate q d x l) :
    ∑ y : Vec R, badCell q d G x y l = ((badPartner q d G x l).card : ℝ) := by
  classical
  let P (y : Vec R) := firstGate q d y l ∧ (G : ℝ)^4 < (detGcd q x y : ℝ)
  have he (y : Vec R) : badCell q d G x y l = if P y then 1 else 0 := by simp [badCell,hl,P]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

private theorem detTail_scale (D a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b^2/(a*b)^2*((b*a^2)*(D*a^2*b)))/(a*b)^2 = D := by
  field_simp [ha,hb] <;> ring

set_option maxHeartbeats 1500000 in
theorem detTail_row_mass [NeZero m] (hR : R = m*q) (r B : ZMod R) (d G : ℕ)
    (hG : 0<G) (hd : d.gcd q ≤ G) (x : Vec R) :
    (∑ y : Vec R, ‖probabilityMatrix (detTailGram q G r B (d : ZMod R)) x y‖) ≤
      (q.divisors.card : ℝ)/(G : ℝ)^2 := by
  classical
  let D := (q.divisors.card : ℝ)/(G : ℝ)^2
  have hD : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  have hprob (y : Vec R) :
      ‖probabilityMatrix (detTailGram q G r B (d : ZMod R)) x y‖ =
        ‖detTailGram q G r B (d : ZMod R) x y‖/(R : ℝ)^2 := by
    rw [probabilityMatrix,norm_div,Complex.norm_natCast,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]
  simp_rw [hprob]
  rw [← Finset.sum_div]
  change (∑ y : Vec R, ‖detTailGram q G r B (d : ZMod R) x y‖)/(R : ℝ)^2 ≤ D
  by_cases hx : rowGood q G x
  · have hlbound (l : Vec R) : (∑ y : Vec R, badCell q d G x y l) ≤
        if firstGate q d x l then D*(m : ℝ)^2*(q : ℝ) else 0 := by
      by_cases hl : firstGate q d x l
      · rw [ite_eq_left hl,badCell_partner_sum d G hl]
        unfold D
        have hb := bad_partner_mass hR x l d G hG hd hl
        rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div] at hb
        exact hb
      · rw [ite_eq_right hl]
        have hz (y : Vec R) : badCell q d G x y l = 0 := by
          unfold badCell
          simp only [hl, false_and, if_false]
        exact le_of_eq (Finset.sum_eq_zero (fun y _ => hz y))
    have hsum : (∑ y : Vec R, ∑ l : Vec R, badCell q d G x y l) ≤
        ((q : ℝ)*(m : ℝ)^2)*(D*(m : ℝ)^2*(q : ℝ)) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ l : Vec R, if firstGate q d x l then D*(m : ℝ)^2*(q : ℝ) else 0 :=
          Finset.sum_le_sum (fun l _ => hlbound l)
        _ = _ := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul]
          have hc := det_first_gate_count hR x d hx.1
          change ((Finset.univ.filter (firstGate q d x)).card : ℝ)*(D*(m : ℝ)^2*(q : ℝ)) = _
          rw [show (Finset.univ.filter (firstGate q d x)).card = q*m^2 from hc,
            Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ (((q : ℝ)^2/(R : ℝ)^2)*(∑ y : Vec R, ∑ l : Vec R, badCell q d G x y l))/(R : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun y _ => detTailGram_abs hRq r B d G x y)
      _ ≤ (((q : ℝ)^2/(R : ℝ)^2)*(((q : ℝ)*(m : ℝ)^2)*(D*(m : ℝ)^2*(q : ℝ))))/(R : ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (div_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by
        have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right (hR ▸ NeZero.pos R)).ne'
        have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
        rw [hR,Nat.cast_mul]
        exact detTail_scale D _ _ hm hq
  · have hZ (y : Vec R) : detTailGram q G r B (d : ZMod R) x y = 0 := by
      unfold detTailGram
      rw [ite_eq_right (fun h => hx h.1)]
    simpa [hZ] using hD



theorem detTail_norm [NeZero m] (hR : R = m*q) (r B : ZMod R) (d G : ℕ)
    (hG : 0<G) (hd : d.gcd q ≤ G) :
    ‖probabilityMatrix (detTailGram q G r B (d : ZMod R))‖ ≤ (q.divisors.card : ℝ)/(G : ℝ)^2 := by
  let D := (q.divisors.card : ℝ)/(G : ℝ)^2
  have hD : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  change _ ≤ D
  rw [← Real.sqrt_sq hD, pow_two]
  apply schur_asymmetric _ D D hD hD (detTail_row_mass hR r B d G hG hd)
  intro y
  have ht (x : Vec R) : ‖probabilityMatrix (detTailGram q G r B (d : ZMod R)) x y‖ =
      ‖probabilityMatrix (detTailGram q G r B (d : ZMod R)) y x‖ := by
    unfold probabilityMatrix
    rw [← detTailGram_star G r B (d : ZMod R) y x,norm_div,norm_star,← norm_div]
  simp_rw [ht]
  exact detTail_row_mass hR r B d G hG hd y

def m5EndMatrix (q G : ℕ) (r B d : ZMod R) : Matrix (Vec R) (Vec R) ℂ :=
  probabilityMatrix (fun x y => if rowGood q G x then m5Weight (q:=q) r B d x y else 0)

omit [NeZero q] in
theorem m5EndMatrix_gram (G : ℕ) (r B d : ZMod R) :
    m5EndMatrix q G r B d * (m5EndMatrix q G r B d).conjTranspose =
      probabilityMatrix (endGram q G r B d) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,m5EndMatrix,probabilityMatrix,endGram,
    Fintype.card_prod,ZMod.card,Nat.cast_mul]
  by_cases hx : rowGood q G x <;> by_cases hy : rowGood q G y
  · simp only [hx,hy,and_self,ite_true,m5Gram,star_div₀,star_mul,star_natCast]
    simp_rw [div_mul_div_comm,← Finset.sum_div]
    rw [div_div]
    congr 1
    ring
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [hx]




theorem m5_end_norm :
    ∃ K : ℝ, 0 < K ∧ ∀ {R q m : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (r : ZMod R) (lam d G : ℕ), 0<G → (m : ℝ) ≤ G →
      (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      lam.gcd q ≤ G → d.gcd q ≤ G →
      ‖m5EndMatrix q G r ((m*lam : ℕ) : ZMod R) (d : ZMod R)‖ ≤
        Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) := by
  obtain ⟨K,hK,hGood⟩ := goodGram_norm
  refine ⟨K,hK,?_⟩
  intro R q m iR iq im hR r lam d G hG hm hGq hlam hd
  let B : ZMod R := (m*lam : ℕ)
  let A := m5EndMatrix q G r B (d : ZMod R)
  have hGram : A*A.conjTranspose = probabilityMatrix (endGram q G r B (d : ZMod R)) :=
    m5EndMatrix_gram G r B (d : ZMod R)
  have hsplit : probabilityMatrix (endGram q G r B (d : ZMod R)) =
      probabilityMatrix (goodGram q G r B (d : ZMod R)) +
      probabilityMatrix (detTailGram q G r B (d : ZMod R)) := by
    ext x y
    simp only [Matrix.add_apply,probabilityMatrix,endGram_split,add_div]
  have hA : ‖A*A.conjTranspose‖ = ‖A‖^2 := by
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self A.conjTranspose
  let D := K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2
  have hD : 0 ≤ D := by unfold D; positivity
  change ‖A‖ ≤ Real.sqrt D
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hD,← hA,hGram,hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (hGood hR r lam d G hm hGq hlam hd) (detTail_norm hR r B d G hG hd))






end
end SmoothPred.M2DetTailNorm

end


