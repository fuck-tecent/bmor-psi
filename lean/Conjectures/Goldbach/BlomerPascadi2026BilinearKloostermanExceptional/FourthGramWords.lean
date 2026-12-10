import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.OddSquarefreeMoment
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixthGroupTrace

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- A scalar level with an extra local multiplicity. The fourth trace tolerates this amplification when the extra modulus is at most the three-eighths power of the total modulus. -/
theorem amplified_scalar_level {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d], Squarefree q →
      (¬ 2 ∣ q) → d.Coprime q → 0 < H → H ^ 2 ≤ d * q →
      ∀ (γ : ZMod d), γ ^ 2 = 1 → ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ),
      (∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) → (∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ d → t ≤ ((d : ℝ) * q) ^ (3 / 8 : ℝ) →
        (t * d) * ‖scalarLevelSum q d H γ a w‖ ≤ C * ((d : ℝ) * q) ^ (15 / 8 + η) := by
  obtain ⟨C, hC, hrows⟩ := scalar_good_sum_fourth (show 0 < 4 * η by positivity)
  obtain ⟨V, hV, htau⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hη
  let K := max 1 C
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : C ≤ K ^ 4 := (le_max_right _ _).trans (le_self_pow₀ hK (by decide : (4 : ℕ) ≠ 0))
  refine ⟨K + 54 + 54 * (V + 1), by positivity, ?_⟩
  intro q d H _ _ hq ho hcop hH hsq γ hγ a w ha hw t ht htd htmajor
  let c : ℝ := (d : ℝ) * q
  let U : ℝ := c ^ (1 / 2 : ℝ)
  let R : ℝ := c ^ (15 / 8 + η)
  have hdN := Nat.pos_of_ne_zero (NeZero.ne d)
  have hqN := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hdc : (d : ℝ) ≤ c := le_mul_of_one_le_right hd0 hq1
  have hc1 : 1 ≤ c := hd1.trans hdc
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hU0 : 0 ≤ U := Real.rpow_nonneg hc.le _
  have hR : 0 ≤ R := Real.rpow_nonneg hc.le _
  have hHU : (H : ℝ) ≤ U := by
    dsimp only [U]; rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by dsimp only [c]; exact_mod_cast hsq)
  have hI : ((symmetricInterval H).card : ℝ) ≤ 3 * H := by
    rw [centered_interval_card]; push_cast
    linarith [show (1 : ℝ) ≤ H by exact_mod_cast hH]
  have hnorm (s : Finset Quadruple) (hs : s ⊆ shiftBox H) :
      ‖∑ v ∈ s, mixedWordTerm q a w v‖ ≤ s.card := by
    simpa using norm_sum_le_card_times s (mixedWordTerm q a w) 1 (fun _ hv => mixed_word_norm_le ha hw (hs hv))
  have htd0 : 0 ≤ t * d := mul_nonneg ht hd0
  change (t * d) * _ ≤ (K + 54 + 54 * (V + 1)) * R
  by_cases hsmall : d ≤ H
  · let B := scalarBadSet d H γ
    have hB : B.card ≤ 2 * (symmetricInterval H).card ^ 2 * (2 * H / d + 1) := by
      apply level_degenerate_count d H γ hγ
      intro v hv
      obtain ⟨hbox, hbad, hsc⟩ := Finset.mem_filter.mp hv
      change ¬(v.2.1 ≠ 0 ∧ v.1 + v.2.2.1 ≠ 0) at hbad
      exact ⟨hbox, by tauto, hsc⟩
    have hquot : (2 * H / d + 1) * d ≤ 3 * H := by
      rw [Nat.add_mul, Nat.one_mul]
      have h := Nat.div_mul_le_self (2 * H) d
      omega
    have hB' : (d : ℝ) * B.card ≤ 54 * (H : ℝ) ^ 3 := by
      have hb : (B.card : ℝ) ≤ 2 * ((symmetricInterval H).card : ℝ) ^ 2 * ((2 * H / d + 1 : ℕ) : ℝ) := by exact_mod_cast hB
      have hquot' : ((2 * H / d + 1 : ℕ) : ℝ) * d ≤ 3 * H := by exact_mod_cast hquot
      calc
        _ ≤ (2 * ((symmetricInterval H).card : ℝ) ^ 2) * (((2 * H / d + 1 : ℕ) : ℝ) * d) := by
          simpa [mul_comm, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hb hd0
        _ ≤ (2 * (3 * (H : ℝ)) ^ 2) * (3 * H) := by gcongr
        _ = _ := by ring
    have hexp : c ^ (4 * η) * U ^ 11 * c ^ 2 = R ^ 4 := by
      dsimp only [U, R]
      rw [← Real.rpow_mul_natCast hc.le (1 / 2) 11, ← Real.rpow_natCast c 2,
        ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_mul_natCast hc.le (15 / 8 + η) 4]
      congr 1
      push_cast; ring
    have hgood : (t * d) * ‖scalarGoodSum q d H γ a w‖ ≤ K * R := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (by linarith) hR)
      have hd49 : (t * d) ^ 4 ≤ (d : ℝ) ^ 9 := by
        calc
          _ ≤ ((d : ℝ) * d) ^ 4 := by gcongr
          _ = (d : ℝ) ^ 8 := by ring
          _ ≤ _ := pow_le_pow_right₀ hd1 (by decide)
      calc
        _ = (t * d) ^ 4 * ‖scalarGoodSum q d H γ a w‖ ^ 4 := mul_pow ..
        _ ≤ (d : ℝ) ^ 9 * ‖scalarGoodSum q d H γ a w‖ ^ 4 := by gcongr
        _ ≤ _ := hrows q d H hq ho hcop hsmall hsq γ hγ a w ha hw
        _ ≤ K ^ 4 * c ^ (4 * η) * U ^ 11 * c ^ 2 := by change C * c ^ _ * _ * c ^ 2 ≤ _; gcongr
        _ = (K * R) ^ 4 := by rw [mul_pow K R 4, ← hexp]; ring
    have hH3 : t * (H : ℝ) ^ 3 ≤ R := by
      calc
        _ ≤ c ^ (3 / 8 : ℝ) * U ^ 3 := mul_le_mul htmajor (pow_le_pow_left₀ (Nat.cast_nonneg _) hHU 3) (by positivity) (by positivity)
        _ = c ^ (3 / 8 + (1 / 2) * 3 : ℝ) := by
          dsimp only [U]; rw [← Real.rpow_mul_natCast hc.le, ← Real.rpow_add hc]; norm_num
        _ ≤ R := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have hbad : (t * d) * ‖∑ v ∈ B, mixedWordTerm q a w v‖ ≤ 54 * R := by
      calc
        _ ≤ t * ((d : ℝ) * B.card) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (hnorm B (Finset.filter_subset ..)) htd0
        _ ≤ t * (54 * (H : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hB' ht
        _ = 54 * (t * (H : ℝ) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hH3 (by norm_num)
    rw [scalar_level_split]
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (scalarGoodSum q d H γ a w)
      (∑ v ∈ B, mixedWordTerm q a w v)) htd0
    rw [mul_add] at htri
    change _ ≤ (K + 54 + 54 * (V + 1)) * R
    linarith [mul_nonneg (show 0 ≤ 54 * (V + 1) by positivity) hR]
  · let D := ⌊V * c ^ η⌋₊
    let S := (shiftBox H).filter (scalarAt d γ)
    have hce : 1 ≤ c ^ η := Real.one_le_rpow hc1 hη.le
    have hD (n : ℕ) (hn : 0 < n) (hs : n ≤ H ^ 2) : n.divisors.card ≤ D := by
      apply Nat.le_floor
      exact (htau n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by dsimp only [c]; exact_mod_cast hs.trans hsq) hη.le) hV.le)
    have hbig := large_scalar_level_count d H D (by omega) γ hγ S hD
      (fun _ hv => ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
    have hbig' : (S.card : ℝ) ≤ 18 * ((D : ℝ) + 1) * (symmetricInterval H).card := by exact_mod_cast hbig
    have hfloor : (D : ℝ) ≤ V * c ^ η := Nat.floor_le (by positivity)
    have hcoef : (D : ℝ) + 1 ≤ (V + 1) * c ^ η := by linarith
    have he : (t * c) * (c ^ η * U) ≤ R := by
      calc
        _ ≤ (c ^ (3 / 8 : ℝ) * c) * (c ^ η * U) := by gcongr
        _ = c ^ ((3 / 8 + 1) + (η + 1 / 2)) := by simp only [U, Real.rpow_add hc, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have h : (t * d) * ‖scalarLevelSum q d H γ a w‖ ≤ 54 * (V + 1) * R := by
      calc
        _ ≤ (t * d) * S.card := mul_le_mul_of_nonneg_left (hnorm S (Finset.filter_subset ..)) htd0
        _ ≤ (t * c) * (18 * (((V + 1) * c ^ η)) * (3 * U)) := by
          have hI' := hI.trans (mul_le_mul_of_nonneg_left hHU (by norm_num : (0 : ℝ) ≤ 3))
          apply mul_le_mul (mul_le_mul_of_nonneg_left hdc ht) _ (Nat.cast_nonneg _) (mul_nonneg ht hc.le)
          exact hbig'.trans (by gcongr)
        _ = (54 * (V + 1)) * ((t * c) * (c ^ η * U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    linarith [mul_nonneg (show 0 ≤ K + 54 by linarith) hR]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem scalar_at_product {d k : ℕ} (h : d.Coprime k) (α : ZMod d) (β : ZMod k) (v : Quadruple) :
    scalarAt (d*k) ((ZMod.chineseRemainder h).symm (α,β)) v ↔ scalarAt d α v ∧ scalarAt k β v := by
  let P := smallReduction d k
  let Q := largeReduction d k
  let χ := ZMod.chineseRemainder h
  have he : P.prod Q = χ.toRingHom := Subsingleton.elim _ _
  have he' (z : ZMod (d*k)) : (P z,Q z)=χ z := DFunLike.congr_fun he z
  have hi (x y : ZMod (d*k)) : x=y ↔ P x=P y ∧ Q x=Q y := by
    rw [← Prod.ext_iff (x:=(P x,Q x)) (y:=(P y,Q y)),he',he',χ.injective.eq_iff]
  let γ := χ.symm (α,β)
  have hαβ : (P γ,Q γ)=(α,β) := (he' _).trans (χ.apply_symm_apply _)
  have hα := congrArg Prod.fst hαβ
  have hβ := congrArg Prod.snd hαβ
  change P γ=α at hα
  change Q γ=β at hβ
  change (((v.1:ZMod (d*k))*v.2.1-1 = -γ) ∧ (v.2.1:ZMod (d*k))*v.2.2.1-1 = -γ ∧
    (v.1:ZMod (d*k))*v.2.1*v.2.2.1-v.1-v.2.2.1=0 ∧ (v.2.1:ZMod (d*k)) = -γ*v.2.2.2) ↔ _
  simp only [hi,map_mul,map_sub,map_one,map_intCast,map_neg,hα,hβ,map_zero]
  change _ ↔ (((v.1:ZMod d)*v.2.1-1 = -α) ∧ (v.2.1:ZMod d)*v.2.2.1-1 = -α ∧
    (v.1:ZMod d)*v.2.1*v.2.2.1-v.1-v.2.2.1=0 ∧ (v.2.1:ZMod d) = -α*v.2.2.2) ∧
    (((v.1:ZMod k)*v.2.1-1 = -β) ∧ (v.2.1:ZMod k)*v.2.2.1-1 = -β ∧
    (v.1:ZMod k)*v.2.1*v.2.2.1-v.1-v.2.2.1=0 ∧ (v.2.1:ZMod k) = -β*v.2.2.2)
  tauto

theorem scalar_root_product {d k : ℕ} (h : d.Coprime k) {β : ZMod k} (hβ : β^2=1) :
    ((ZMod.chineseRemainder h).symm (1,β))^2=1 := by
  apply (ZMod.chineseRemainder h).injective
  simp only [map_pow,RingEquiv.apply_symm_apply,map_one]
  exact Prod.ext (one_pow _) hβ

noncomputable def restrictedSubsetTerm (q k d H : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :=
  ∑ v ∈ (shiftBox H).filter (scalarAt d 1), (a (wordTriple v)*w v.2.2.2)*
    ((if scalarAt k (wordScalar v:ZMod k) v then (k:ℂ) else 0)*wordJacobi q v)

noncomputable def restrictedWordMoment (q d H : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :=
  ∑ v ∈ (shiftBox H).filter (scalarAt d 1), (a (wordTriple v)*w v.2.2.2)*
    productWordTrace q v.1 v.2.1 v.2.2.1 v.2.2.2

theorem restricted_word_expansion {q : ℕ} (hq : Squarefree q) (ho : ¬2∣q) (d H : ℕ)
    (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    restrictedWordMoment q d H a w = ∑ s ∈ q.primeFactors.powerset,
      restrictedSubsetTerm (primeProduct (q.primeFactors \ s)) (primeProduct s) d H a w := by
  simp only [restrictedWordMoment,odd_word_trace_expansion hq ho,Finset.mul_sum,restrictedSubsetTerm]
  exact Finset.sum_comm

theorem restricted_subset_roots {q k d : ℕ} [NeZero k] (h : d.Coprime k) (H : ℕ)
    (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    restrictedSubsetTerm q k d H a w = ∑ γ ∈ scalarRoots k,(k:ℂ)*
      scalarLevelSum q (d*k) H ((ZMod.chineseRemainder h).symm (1,γ)) a w := by
  classical
  simp only [restrictedSubsetTerm,scalarLevelSum,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s:=scalarRoots k)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [scalar_at_product h]
  by_cases hs : scalarAt d 1 v
  · simp only [hs,true_and,ite_true]
    calc
      _ = ((k:ℂ)*mixedWordTerm q a w v)*(if scalarAt k (wordScalar v:ZMod k) v then 1 else 0) := by
        by_cases hk : scalarAt k (wordScalar v:ZMod k) v <;> simp [hk,mixedWordTerm,wordJacobi] <;> ring
      _ = _ := by
        rw [scalar_indicator_sum v,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hk : scalarAt k γ v <;> simp [hk]
  · simp [hs]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

def positiveFourWord (q : ℕ) (z : Quadruple) : SL(2,ZMod q) :=
  ringStep (z.1:ZMod q)*ringStep (z.2.1:ZMod q)*ringStep (z.2.2.1:ZMod q)*ringStep (z.2.2.2:ZMod q)

def fourGramWord (q : ℕ) (z : Quadruple) :=
  backwardStep q z.1*forwardStep q z.2.1*backwardStep q z.2.2.1*forwardStep q z.2.2.2

theorem four_gram_conjugate (q : ℕ) (v : Quadruple) :
    fourGramWord q v=ringInversion (ZMod q)*positiveFourWord q v*(ringInversion (ZMod q))⁻¹ := by
  have hf : forwardStep q v.1*forwardStep q v.2.1*forwardStep q v.2.2.1*forwardStep q v.2.2.2=
      ringInversion (ZMod q)*positiveFourWord q v*(ringInversion (ZMod q))⁻¹ := by
    simp only [forward_is_conjugate,positiveFourWord]
    group
  rw [← hf]
  apply Subtype.ext
  change (backwardStep q v.1).val*(forwardStep q v.2.1).val*(backwardStep q v.2.2.1).val*(forwardStep q v.2.2.2).val=_
  simp only [backward_is_negative,neg_mul,mul_neg,neg_neg]
  rfl

theorem reduce_four_gram_word {c q : ℕ} (hd : q∣c) (v : Quadruple) :
    modulusHom hd (fourGramWord c v)=fourGramWord q v := by
  simp only [fourGramWord,forwardStep,backwardStep,map_mul,map_inv,reduce_ring_shift,reduce_ring_inversion]

theorem four_kernel_scalar {c d : ℕ} (hd : d∣c) (v : Quadruple) :
    (modulusHom hd).rangeRestrict (fourGramWord c v)=1 ↔ scalarAt d 1 v := by
  have hker : (modulusHom hd).rangeRestrict (fourGramWord c v)=1 ↔ modulusHom hd (fourGramWord c v)=1 := Subtype.ext_iff
  rw [hker,reduce_four_gram_word,four_gram_conjugate]
  let S := ringInversion (ZMod d)
  let W := positiveFourWord d v
  have hc : S*W*S⁻¹=1 ↔ W=1 := by
    constructor
    · intro he
      have hcancel : S⁻¹*(S*W*S⁻¹)*S=W := by group
      rw [← hcancel,he]; group
    · rintro he; rw [he]; group
  rw [hc]
  have hw : W=1 ↔ W.val = (1:ZMod d) • (1:Matrix (Fin 2) (Fin 2) (ZMod d)) := by
    rw [one_smul]
    exact Subtype.ext_iff
  rw [hw]
  exact four_step_is_scalar (1:ZMod d) (firstShifts v,(v.2.2.2:ZMod d))

def reverseQuad (v : Quadruple) : Quadruple := (v.2.2.2,v.2.2.1,v.2.1,v.1)

theorem reverse_quad_sum {A : Type*} [AddCommMonoid A] (H : ℕ) (f : Quadruple → A) :
    (∑ v∈shiftBox H,f (reverseQuad v))=∑ v∈shiftBox H,f v := by
  have hm (v : Quadruple) (hv : v∈shiftBox H) : reverseQuad v∈shiftBox H := by
    simp only [shiftBox,reverseQuad,Finset.mem_product] at *
    tauto
  exact Finset.sum_nbij' reverseQuad reverseQuad hm hm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable def fourWeight (H : ℕ) (v : Quadruple) : ℂ :=
  (shiftPairCount H v.1:ℂ)*shiftPairCount H v.2.1*shiftPairCount H v.2.2.1*shiftPairCount H v.2.2.2

theorem alternating_four_trace {X I : Type*} [Fintype X] [DecidableEq X] (s : Finset I)
    (A B : I → Matrix X X ℂ) (w : I → ℂ) :
    (((∑ i∈s,w i • A i)*(∑ j∈s,w j • B j))^2).trace =
      ∑ i∈s,∑ j∈s,∑ k∈s,∑ r∈s,(w r*w k*w j*w i)*(A r*B k*A j*B i).trace := by
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro r _
  ring

theorem gram_four_trace_expansion {X : Type*} [Fintype X] [DecidableEq X] (c H : ℕ)
    (R : SL(2,ZMod c) →* Matrix X X ℂ) (hstar : ∀ g,(R g).conjTranspose=R g⁻¹) :
    ((MonoidAlgebra.lift ℂ _ _ R (ringGramElement c H))^2).trace =
      ∑ v∈shiftBox H,fourWeight H v*(R (fourGramWord c v)).trace := by
  let U (t : ℤ) := R (ringShiftElement c t)
  let A := translationMatrixSum U H
  let w (t : ℤ) := (shiftPairCount H t:ℂ)
  let V := ringInversion (ZMod c)
  have hi (t : ℤ) : (U t).conjTranspose=U (-t) := by simp only [U,hstar,group_shift_inversion]
  have hmul (i j : ℤ) : U i*U j=U (i+j) := by
    change R _ * R _=R _
    rw [← map_mul,group_shift_addition]
  have hx (g : SL(2,ZMod c)) : R g*(A.conjTranspose*A)=∑ t∈symmetricInterval H,w t • R (g*ringShiftElement c t) := by
    rw [show A.conjTranspose*A=_ from translation_sum_gram U H hi hmul,Finset.mul_sum]
    simp only [w,Matrix.mul_smul,Nat.cast_smul_eq_nsmul,map_mul,U]
  have hg := matrix_gram_element R (ringShiftElement c) V H hstar
  rw [show MonoidAlgebra.lift ℂ _ _ R (ringGramElement c H)=(A*R V*A).conjTranspose*(A*R V*A) from hg,
    trace_amplified_power A (R V) 2 (translation_sum_normal U H hi hmul),hstar,hx,hx,alternating_four_trace,
    ← reverse_quad_sum H (fun v => fourWeight H v*(R (fourGramWord c v)).trace)]
  simp only [shiftBox,Finset.sum_product,reverseQuad,fourWeight,fourGramWord,forwardStep,backwardStep,w,V,map_mul]

end BlomerPascadiResearch

end
