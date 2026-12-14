import Conjectures.Erdos.Beal55KummerRealization

namespace Conjectures.Goldbach.Anon12Artin_aux

open Module NumberField Polynomial
open scoped NumberField Matrix

lemma radical_irred {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hlarge : n < q) :
    Irreducible ((X : ℚ[X]) ^ q - C (n : ℚ)) := by
  apply irreducible_X_pow_sub_C_of_prime hq
  intro root he
  have hnum := congrArg Rat.num he
  rw [Rat.num_pow, Rat.num_natCast] at hnum
  have hpow := congrArg Int.natAbs hnum
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hpow
  have htwo : 2 ≤ root.num.natAbs := by
    by_contra! hsmall
    interval_cases h : root.num.natAbs <;> simp [hq.ne_zero] at hpow <;> omega
  have hl := (Nat.lt_two_pow_self (n := q)).trans_le (Nat.pow_le_pow_left htwo q)
  omega

lemma radical_degree {K : Type} [Field K] [NumberField K] {n q : ℕ}
    (hn : 1 < n) (hq : q.Prime) (hlarge : n < q) {z x : K}
    (hz : IsPrimitiveRoot z q) (hx : x^q = (n : K)) : q*(q-1) ≤ finrank ℚ K := by
  have hc : q.Coprime (q-1) := hq.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-1) (by omega : q-1 < q)) hd
  refine Nat.le_of_dvd finrank_pos (hc.mul_dvd_of_dvd_of_dvd ?_ ?_)
  · have hd := BK.mindvd x
    rw [← minpoly.eq_of_irreducible_of_monic (radical_irred hn hq hlarge)
      (by simp [hx]) (monic_X_pow_sub_C _ hq.ne_zero), natDegree_X_pow_sub_C] at hd
    exact hd
  · have : NeZero (q : ℚ) := ⟨by exact_mod_cast hq.ne_zero⟩
    rw [← Nat.totient_prime hq, ← natDegree_cyclotomic _ ℚ,
      hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hq.pos)]
    exact BK.mindvd _

lemma radical_span {K : Type} [Field K] [NumberField K] {n q : ℕ}
    (hn : 1 < n) (hq : q.Prime) {z x : K} (hz : IsPrimitiveRoot z q)
    (hx : x^q = (n : K)) : BK.Good {z,x} (q*(q-1)) (n : ℝ) := by
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow hq.pos
    rw [hx]
    exact isIntegral_natCast n
  have hxgood : BK.Good {x} q (n : ℝ) := by
    refine BK.good1 (monic_X_pow_sub_C (n : ℚ) hq.ne_zero) (by simp [hx])
      (natDegree_X_pow_sub_C _) hi ?_
    intro emb exponent he
    by_cases hsmall : ‖emb x‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) hsmall).trans (by exact_mod_cast hn.le)
    refine (pow_le_pow_right₀ (le_of_not_ge hsmall) he.le).trans ?_
    rw [← norm_pow, ← map_pow, hx, map_natCast, Complex.norm_natCast]
  have hspan := BK.join (BK.goodRoot hq.pos hz) hxgood
  simpa only [Set.singleton_union, Nat.totient_prime hq, one_mul, mul_comm (q-1)] using hspan

lemma integral_discr_le {K : Type} [Field K] [NumberField K]
    (vec : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → K) (hi : ∀ row, IsIntegral ℤ (vec row))
    (hn : Algebra.discr ℚ vec ≠ 0) :
    |(NumberField.discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ vec)‖ := by
  classical
  have hint : IsIntegral ℤ ((integralBasis K).toMatrix vec).det := by
    apply IsIntegral.det
    intro row col
    rw [Module.Basis.toMatrix_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mpr
      ⟨_,(integralBasis_repr_apply K ⟨vec col,hi col⟩ row).symm⟩
  obtain ⟨det,hdet⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he := Algebra.discr_of_matrix_vecMul (integralBasis K) ((integralBasis K).toMatrix vec)
  rw [Module.Basis.toMatrix_map_vecMul,← hdet,← NumberField.coe_discr] at he
  have hd : det ≠ 0 := by
    intro h
    exact hn (by rw [he,h]; simp)
  have hd' : (1 : ℝ) ≤ |(det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd)
  change Algebra.discr ℚ vec = (det : ℚ)^2 * (NumberField.discr K : ℚ) at he
  rw [he, map_mul, map_pow, norm_mul, norm_pow, map_intCast, Complex.norm_intCast,
    map_intCast, Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hd')

lemma discr_of_span {K : Type} [Field K] [NumberField K] {gens : Set K} {degree : ℕ}
    {bound : ℝ} (hb : 0 < bound) (hspan : BK.Good gens degree bound)
    (hgen : Algebra.adjoin ℚ gens = ⊤) (hl : degree ≤ finrank ℚ K) :
    finrank ℚ K = degree ∧ |(NumberField.discr K : ℝ)| ≤
      ((finrank ℚ K : ℝ) * bound) ^ (2 * finrank ℚ K) := by
  classical
  obtain ⟨vec, hvec, hint, hsize⟩ := hspan
  rw [hgen] at hvec
  have ht : ⊤ ≤ Submodule.span ℚ (Set.range vec) := hvec.ge
  have hlin := linearIndependent_of_top_le_span_of_card_le_finrank ht (by simpa)
  have hd := (finrank_eq_card_basis (Module.Basis.mk hlin ht)).trans (Fintype.card_fin degree)
  refine ⟨hd, ?_⟩
  let indices := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card indices = finrank ℚ K := (finrank_eq_card_basis (integralBasis K)).symm
  let perm : indices ≃ Fin degree := Fintype.equivOfCardEq
    (hcard.trans (hd.trans (Fintype.card_fin degree).symm))
  let basisVec := vec ∘ perm
  have hli : LinearIndependent ℚ basisVec := hlin.comp perm perm.injective
  have hdisc : Algebra.discr ℚ basisVec ≠ 0 := by
    let basis := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hcard).ge
    rw [← show (basis : indices → K) = basisVec from Module.Basis.coe_mk _ _]
    exact Algebra.discr_not_zero_of_basis ℚ basis
  refine (integral_discr_le basisVec (fun _ => hint _) hdisc).trans ?_
  let places : indices ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (hcard.trans (AlgHom.card ℚ K ℂ).symm)
  let mat := Algebra.embeddingsMatrixReindex ℚ ℂ basisVec places
  have hm : ∀ row col, ‖mat row col‖ ≤ bound := fun row col => hsize (places col) (perm row)
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ basisVec places,
    norm_pow, mul_comm 2, pow_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (Matrix.det_le (A := mat) (abv := NormedField.toAbsoluteValue ℂ) hm).trans ?_
  rw [hcard, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (finrank ℚ K))
    (by positivity)

lemma radical_mem {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (sub : Subalgebra ℚ K) {n q : ℕ} [NeZero q] (hn : 1 < n) {z x y : K}
    (hz : IsPrimitiveRoot z q) (hx : x^q = (n : K)) (hzs : z ∈ sub) (hxs : x ∈ sub)
    (hy : (y^q-1) * (y^q-(n : K)) = 0) : y ∈ sub := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at hy
  rcases hy with hone | hroot
  · obtain ⟨exponent, _, he⟩ := hz.eq_pow_of_pow_eq_one hone
    exact he ▸ sub.pow_mem hzs exponent
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx0 : x ≠ 0 := fun he => hn0 (by rw [← hx, he, zero_pow (NeZero.ne q)])
    have hquot : (y / x)^q = 1 := by rw [div_pow, hroot, hx, div_self hn0]
    obtain ⟨exponent, _, he⟩ := hz.eq_pow_of_pow_eq_one hquot
    rw [(div_eq_iff hx0).mp he.symm]
    exact sub.mul_mem (sub.pow_mem hzs _) hxs

set_option maxHeartbeats 800000 in
lemma kummer_subfield {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hlarge : n < q) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : IsGalois ℚ K) (z x : K),
      IsPrimitiveRoot z q ∧ x^q = (n : K) ∧ Algebra.adjoin ℚ ({z,x} : Set K) = ⊤ ∧
      finrank ℚ K = q*(q-1) ∧ Real.log |(NumberField.discr K : ℝ)| ≤
        6 * finrank ℚ K * Real.log q := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z q := ⟨_, Complex.isPrimitiveRoot_exp q hq.ne_zero⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (n : ℂ) hq.pos
  let poly : ℚ[X] := (X ^ q - C 1) * (X ^ q - C (n : ℚ))
  have hpoly : poly ≠ 0 :=
    ((monic_X_pow_sub_C 1 hq.ne_zero).mul (monic_X_pow_sub_C _ hq.ne_zero)).ne_zero
  let field := IntermediateField.adjoin ℚ ({z,x} : Set ℂ)
  have hzf : z ∈ field := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hxf : x ∈ field := IntermediateField.subset_adjoin ℚ _ (by simp)
  have heq : IntermediateField.adjoin ℚ (poly.rootSet ℂ) = field := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply radical_mem field.toSubalgebra hn hz hx hzf hxf
      simpa [poly] using (mem_rootSet.mp hy).2
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet_of_ne hpoly]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [poly, hz.pow_eq_one, hx]
  let : IsSplittingField ℚ field poly := by
    rw [← heq]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ field := IsSplittingField.finiteDimensional field poly
  let : Normal ℚ field := Normal.of_isSplittingField poly
  let : IsGalois ℚ field := ⟨⟩
  let : NumberField field := ⟨⟩
  let rootUnity : field := ⟨z,hzf⟩
  let radical : field := ⟨x,hxf⟩
  have hroot : IsPrimitiveRoot rootUnity q := ⟨Subtype.ext hz.pow_eq_one,
    fun exponent he => hz.dvd_of_pow_eq_one exponent (congrArg Subtype.val he)⟩
  have hrad : radical^q = (n : field) := by
    apply Subtype.ext
    simpa [radical] using hx
  have hgen : Algebra.adjoin ℚ ({rootUnity,radical} : Set field) = ⊤ := by
    apply top_unique
    rw [← IsSplittingField.adjoin_rootSet (K := ℚ) (L := field) poly]
    apply Algebra.adjoin_le
    intro y hy
    apply radical_mem _ hn hroot hrad (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp))
    simpa [poly] using (mem_rootSet.mp hy).2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hd, hdisc⟩ := discr_of_span hn0 (radical_span hn hq hroot hrad) hgen
    (radical_degree hn hq hlarge hroot hrad)
  refine ⟨field, inferInstance, inferInstance, rootUnity, radical,
    hroot, hrad, hgen, hd, ?_⟩
  have hdim : 0 < (finrank ℚ field : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hsize : (finrank ℚ field : ℝ) * n ≤ (q : ℝ)^3 := by
    rw [hd]
    exact_mod_cast (show q*(q-1)*n ≤ q^3 by
      rw [pow_succ, pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hlarge.le)
  have hne := NumberField.discr_ne_zero field
  have hlog := Real.log_le_log (show 0 < |(NumberField.discr field : ℝ)| by positivity) hdisc
  have hlog' := Real.log_le_log (by positivity) hsize
  rw [Real.log_pow] at hlog hlog'
  push_cast at hlog hlog'
  nlinarith only [hlog, mul_le_mul_of_nonneg_left hlog' hdim.le]

lemma kummer_field {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hlarge : n < q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (z x : K),
      IsPrimitiveRoot z q ∧ x^q = (n : K) ∧ Algebra.adjoin ℚ ({z,x} : Set K) = ⊤ ∧
      finrank ℚ K = q*(q-1) ∧ Real.log |(NumberField.discr K : ℝ)| ≤
        6 * finrank ℚ K * Real.log q := by
  obtain ⟨K,hnum,hgal,z,x,hh⟩ := kummer_subfield hn hq hlarge
  exact ⟨K,inferInstance,hnum,hgal,z,x,hh⟩

end Conjectures.Goldbach.Anon12Artin_aux
