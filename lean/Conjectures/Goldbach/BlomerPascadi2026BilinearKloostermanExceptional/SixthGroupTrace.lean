import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ProjectiveFixedPointBound
import Mathlib.Data.Nat.Factorization.Root
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordProductRows
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuadraticResidueFibers

section

open scoped Classical BigOperators MatrixGroups

namespace BlomerPascadiResearch

theorem maximal_scalar_fixed_count {q : ℕ} [NeZero q] [Fintype (RingLine (ZMod q))] (g : SL(2,ZMod q)) :
    (fixedRingLines g).card ≤ q.divisors.card^2*Nat.floorRoot 2 (q*scalarModulus g) := by
  apply projective_fixed_count
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : 0<scalarModulus g := Nat.pos_of_dvd_of_pos (scalar_modulus_dvd g) hq
  intro m hm
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,(Nat.mul_pos hq ht).ne'⟩))
    (Nat.pow_dvd_iff_dvd_floorRoot.mp hm)

theorem square_level_monotone {c d t : ℕ} (hc : 0<c) (hd : 0<d) (ht : 0<t) (hdvd : d ∣ t) :
    d*Nat.floorRoot 2 (c*t) ∣ t*Nat.floorRoot 2 (c*d) := by
  have hct := (Nat.mul_pos hc ht).ne'
  have hcd := (Nat.mul_pos hc hd).ne'
  have hfct : Nat.floorRoot 2 (c*t) ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hct⟩
  have hfcd : Nat.floorRoot 2 (c*d) ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hcd⟩
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hd.ne' hfct) (mul_ne_zero ht.ne' hfcd)).mp
  intro p
  have hdt := (Nat.factorization_le_iff_dvd hd.ne' ht.ne').mpr hdvd p
  simp only [Nat.factorization_mul hd.ne' hfct,Nat.factorization_mul ht.ne' hfcd,Nat.factorization_floorRoot,
    Nat.factorization_mul hc.ne' ht.ne',Nat.factorization_mul hc.ne' hd.ne',Finsupp.floorDiv_apply,Finsupp.add_apply,Nat.floorDiv_eq_div]
  omega

theorem square_level_le_modulus {c t : ℕ} (hc : 0<c) (ht : t ∣ c) : Nat.floorRoot 2 (c*t) ≤ c := by
  have hh : Nat.floorRoot 2 (c*t)^2 ∣ c^2 := (Nat.floorRoot_pow_dvd (a := c*t)).trans (by simpa only [pow_two] using Nat.mul_dvd_mul_left c ht)
  exact Nat.le_of_dvd hc (by simpa only [Nat.floorRoot_pow_self (by decide : 2≠0)] using Nat.pow_dvd_iff_dvd_floorRoot.mp hh)

theorem floor_ceil_split {D : ℕ} (hD : 0<D) :
    Nat.floorRoot 2 D * Nat.ceilRoot 2 D=D ∧ Nat.floorRoot 2 D ∣ Nat.ceilRoot 2 D := by
  have hF : Nat.floorRoot 2 D ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩
  have hC : Nat.ceilRoot 2 D ≠ 0 := Nat.ceilRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩
  constructor
  · apply Nat.eq_of_factorization_eq (mul_ne_zero hF hC) hD.ne'
    intro p
    simp only [Nat.factorization_mul hF hC,Finsupp.add_apply,Nat.factorization_floorRoot,Nat.factorization_ceilRoot,
      Finsupp.floorDiv_apply,Finsupp.ceilDiv_apply,Nat.floorDiv_eq_div,Nat.ceilDiv_eq_add_pred_div]
    omega
  · apply (Nat.factorization_le_iff_dvd hF hC).mp
    intro p
    simp only [Nat.factorization_floorRoot,Nat.factorization_ceilRoot,Finsupp.floorDiv_apply,Finsupp.ceilDiv_apply,
      Nat.floorDiv_eq_div,Nat.ceilDiv_eq_add_pred_div]
    omega

theorem coprime_squarefree_valuation {q D : ℕ} (hq : Squarefree q) (hc : q.Coprime D) (p : ℕ) :
    q.factorization p ≤ 1 ∧ (q.factorization p=0 ∨ D.factorization p=0) := by
  refine ⟨hq.natFactorization_le_one p,?_⟩
  by_cases hp : p.Prime
  · by_cases hd : p ∣ q
    · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd (fun h => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd h)))
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  · exact Or.inl (Nat.factorization_eq_zero_of_not_prime q hp)

theorem squarefree_full_level {q D : ℕ} (hq : Squarefree q) (hD : 0<D) (hc : q.Coprime D) :
    Nat.floorRoot 2 ((q*D)*D)=D := by
  have hqD := mul_ne_zero hq.ne_zero hD.ne'
  apply Nat.eq_of_factorization_eq (Nat.floorRoot_ne_zero.mpr ⟨by decide,mul_ne_zero hqD hD.ne'⟩) hD.ne'
  intro p
  have hp := hq.natFactorization_le_one p
  simp only [Nat.factorization_floorRoot,Nat.factorization_mul hqD hD.ne',Nat.factorization_mul hq.ne_zero hD.ne',
    Finsupp.floorDiv_apply,Finsupp.add_apply,Nat.floorDiv_eq_div]
  omega

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

def sixShuffle (z : SixShifts) : SixShifts :=
  ((z.1.2,z.1.1),(z.2.2.1,z.2.1.2),(z.2.2.2,z.2.1.1))

theorem six_shuffle_injective : Function.Injective sixShuffle := by
  let f (w : SixShifts) : SixShifts := ((w.1.2,w.1.1),(w.2.2.2,w.2.1.2),(w.2.1.1,w.2.2.1))
  exact (show Function.LeftInverse f sixShuffle from fun _ => rfl).injective

theorem six_shuffle_box {z : SixShifts} {H : ℕ} (hz : z ∈ sixBox H) : sixShuffle z ∈ sixBox H := by
  simp only [sixShuffle,sixBox,pairBox,Finset.mem_product] at *
  tauto

def forwardStep (q : ℕ) (t : ℤ) := ringInversion (ZMod q)*ringShiftElement q t
def backwardStep (q : ℕ) (t : ℤ) := (ringInversion (ZMod q))⁻¹*ringShiftElement q t

def sixGramWord (q : ℕ) (z : SixShifts) : SL(2,ZMod q) :=
  backwardStep q z.2.2.2 * forwardStep q z.2.2.1 * backwardStep q z.2.1.2 *
    forwardStep q z.2.1.1 * backwardStep q z.1.2 * forwardStep q z.1.1

def positiveSixWord (q : ℕ) (z : SixShifts) : SL(2,ZMod q) :=
  ringStep (z.2.2.2:ZMod q) * ringStep (z.2.2.1:ZMod q) * ringStep (z.2.1.2:ZMod q) *
    ringStep (z.2.1.1:ZMod q) * ringStep (z.1.2:ZMod q) * ringStep (z.1.1:ZMod q)

theorem forward_is_conjugate (q : ℕ) (t : ℤ) :
    forwardStep q t = ringInversion (ZMod q)*ringStep (t:ZMod q)*(ringInversion (ZMod q))⁻¹ := by
  have hs : ringShiftElement q t*ringInversion (ZMod q)=ringStep (t:ZMod q) := by
    simpa only [ringShiftElement,ringInversion,add_zero] using ring_translation_step (0:ZMod q) (t:ZMod q)
  rw [← hs]
  unfold forwardStep
  group

theorem backward_is_negative (q : ℕ) (t : ℤ) : (backwardStep q t).val = -(forwardStep q t).val := by
  let S := ringInversion (ZMod q)
  have hS : (S⁻¹).val = -S.val := by
    change (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod q)).adjugate = -!![0,-1;1,0]
    simp [Matrix.adjugate_fin_two_of]
  change (S⁻¹).val*(ringShiftElement q t).val = -(S.val*(ringShiftElement q t).val)
  rw [hS,neg_mul]

theorem six_gram_word_matrix (q : ℕ) (z : SixShifts) :
    (sixGramWord q z).val = -(ringInversion (ZMod q)*positiveSixWord q z*(ringInversion (ZMod q))⁻¹).val := by
  let P := forwardStep q
  have hp : P z.2.2.2*P z.2.2.1*P z.2.1.2*P z.2.1.1*P z.1.2*P z.1.1 =
      ringInversion (ZMod q)*positiveSixWord q z*(ringInversion (ZMod q))⁻¹ := by
    simp only [P,forward_is_conjugate,positiveSixWord]
    group
  rw [← hp]
  change (backwardStep q z.2.2.2).val*(P z.2.2.1).val*(backwardStep q z.2.1.2).val*
    (P z.2.1.1).val*(backwardStep q z.1.2).val*(P z.1.1).val = -(_*_*_*_*_*_)
  simp only [backward_is_negative,P,neg_mul,mul_neg,neg_neg]

theorem positive_scalar_of_gram_scalar {q : ℕ} (z : SixShifts) (h : isRingScalar (sixGramWord q z)) :
    ∃ γ : ZMod q, sixWordMatrix q (sixShuffle z)=γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
  obtain ⟨a,ha⟩ := h
  let S := ringInversion (ZMod q)
  let P := positiveSixWord q z
  have hs : isRingScalar (S*P*S⁻¹) := by
    refine ⟨-a,?_⟩
    change (ringInversion (ZMod q)*positiveSixWord q z*(ringInversion (ZMod q))⁻¹).val = (-a) • 1
    rw [neg_smul,← ha,six_gram_word_matrix,neg_neg]
  have hh := conjugate_ring_scalar S⁻¹ _ hs
  have he : S⁻¹*(S*P*S⁻¹)*(S⁻¹)⁻¹=P := by group
  rw [he] at hh
  exact hh

theorem reduce_ring_shift {c q : ℕ} (hd : q ∣ c) (t : ℤ) : modulusHom hd (ringShiftElement c t)=ringShiftElement q t := by
  apply Subtype.ext
  ext i j
  change ZMod.castHom hd (ZMod q) ((!![1,(t:ZMod c);0,1]) i j) = (!![1,(t:ZMod q);0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]

theorem reduce_ring_inversion {c q : ℕ} (hd : q ∣ c) : modulusHom hd (ringInversion (ZMod c))=ringInversion (ZMod q) := by
  apply Subtype.ext
  ext i j
  change ZMod.castHom hd (ZMod q) ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod c)) i j) =
    (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod q)) i j
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]

theorem reduce_six_gram_word {c q : ℕ} (hd : q ∣ c) (z : SixShifts) :
    modulusHom hd (sixGramWord c z)=sixGramWord q z := by
  simp only [sixGramWord,forwardStep,backwardStep,map_mul,map_inv,reduce_ring_shift,reduce_ring_inversion]

theorem gram_scalar_level {c q : ℕ} [NeZero c] (hq : q ∣ c) (z : SixShifts) (hz : q ∣ scalarModulus (sixGramWord c z)) :
    ∃ γ : ZMod q, sixWordMatrix q (sixShuffle z)=γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
  apply positive_scalar_of_gram_scalar z
  have hs := (scalar_divisibility hq (sixGramWord c z)).mpr hz
  change isRingScalar (modulusHom hq (sixGramWord c z)) at hs
  rwa [reduce_six_gram_word] at hs

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable def sixGramWeight (H : ℕ) (z : SixShifts) : ℂ :=
  (shiftPairCount H z.2.2.2 : ℂ)*shiftPairCount H z.2.2.1*shiftPairCount H z.2.1.2*
    shiftPairCount H z.2.1.1*shiftPairCount H z.1.2*shiftPairCount H z.1.1

theorem six_gram_weight_norm (H : ℕ) (z : SixShifts) : ‖sixGramWeight H z‖ ≤ (H:ℝ)^6 := by
  simp only [sixGramWeight,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (H:ℝ)*H*H*H*H*H := by gcongr <;> exact shift_pair_count_le _ _
    _ = _ := by ring

theorem group_shift_inversion (q : ℕ) (t : ℤ) : (ringShiftElement q t)⁻¹=ringShiftElement q (-t) := by
  simp only [ringShiftElement,ring_translation_neg,Int.cast_neg]

theorem group_shift_addition (q : ℕ) (i j : ℤ) : ringShiftElement q i*ringShiftElement q j=ringShiftElement q (i+j) := by
  simp only [ringShiftElement,ring_translation_add,Int.cast_add]

theorem gram_word_trace_expansion {X : Type*} [Fintype X] [DecidableEq X]
    (c H : ℕ) (R : SL(2,ZMod c) →* Matrix X X ℂ) (hstar : ∀ g, (R g).conjTranspose=R g⁻¹) :
    ((MonoidAlgebra.lift ℂ _ _ R (ringGramElement c H))^3).trace =
      ∑ z ∈ sixBox H,sixGramWeight H z*(R (sixGramWord c z)).trace := by
  let U (t : ℤ) := R (ringShiftElement c t)
  let A := translationMatrixSum U H
  let w (t : ℤ) := (shiftPairCount H t:ℂ)
  let V := ringInversion (ZMod c)
  have hi (t : ℤ) : (U t).conjTranspose=U (-t) := by simp only [U,hstar,group_shift_inversion]
  have hmul (i j : ℤ) : U i*U j=U (i+j) := by
    change R _ * R _ = R _
    rw [← map_mul,group_shift_addition]
  have h' (g : SL(2,ZMod c)) : R g*(A.conjTranspose*A)=
      ∑ t ∈ symmetricInterval H, w t • R (g*ringShiftElement c t) := by
    rw [show A.conjTranspose*A=_ from translation_sum_gram U H hi hmul,Finset.mul_sum]
    simp only [w,Matrix.mul_smul,Nat.cast_smul_eq_nsmul,map_mul,U]
  have hg := matrix_gram_element R (ringShiftElement c) V H hstar
  change ((MonoidAlgebra.lift ℂ _ _ R (ringGramElement c H))^3).trace=_
  rw [show MonoidAlgebra.lift ℂ _ _ R (ringGramElement c H)=(A*R V*A).conjTranspose*(A*R V*A) from hg,
    trace_amplified_power A (R V) 3 (translation_sum_normal U H hi hmul),hstar,h',h',sum_three_pairs_power]
  simp only [sixBox,pairBox,Finset.sum_product,sixGramWeight,sixGramWord,forwardStep,backwardStep,w,V,map_mul]

theorem regular_sixth_trace {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
    {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (π : SL(2,ZMod c) →* Q) (H : ℕ) :
    ((regularGram π H)^3).trace =
      ∑ z ∈ sixBox H, sixGramWeight H z *
        (if π (sixGramWord c z)=1 then (Fintype.card Q:ℂ)*(ringMatrixAction c (sixGramWord c z)).trace else 0) := by
  rw [regularGram,gram_word_trace_expansion _ _ _ (lifted_star π _ ring_matrix_star)]
  apply Finset.sum_congr rfl
  intro z _
  have he := congrArg (sixGramWeight H z*·) (quotient_block_trace (π (sixGramWord c z)) (ringMatrixAction c (sixGramWord c z)))
  by_cases hg : π (sixGramWord c z)=1 <;> simpa [quotientMatrixAction,hg] using he

end BlomerPascadiResearch

end
