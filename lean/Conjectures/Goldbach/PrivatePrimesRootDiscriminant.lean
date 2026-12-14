import Mathlib

namespace PrivDisc
open NumberField IntermediateField Module Polynomial Finset

lemma noRat {n p : ℕ} (hp : p.Prime) (h : Odd (n.factorization p)) (q : ℚ) :
    q^2 ≠ (n : ℚ) := by
  intro eq
  have hs : IsSquare (n : ℚ) := ⟨q, by rw [← eq,pow_two]⟩
  exact Nat.not_even_iff_odd.mpr h
    (Nat.isSquare_iff_even_factorization.mp (Rat.isSquare_natCast_iff.mp hs) p hp)

lemma poly {F K : Type*} [Field F] [Field K] [Algebra F K] {x : K} {n : ℕ}
    (hx : x^2 = (n : K)) (hn : ∀ q : F, q^2 ≠ (n : F)) :
    minpoly F x = X^2 - C (n : F) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_C_of_prime Nat.prime_two hn) _ (monic_X_pow_sub_C _ (by decide))
  simp [hx]

variable {K : Type*} [Field K] [NumberField K]

lemma form (F : IntermediateField ℚ K) {x y : K} {m : ℕ} (hx : x^2 = (m : K))
    (hy : y ∈ (adjoin F ({x} : Set K))) :
    ∃ a b : K, a ∈ F ∧ b ∈ F ∧ y = a + b*x := by
  change y ∈ (adjoin F ({x} : Set K)).toSubalgebra at hy
  rw [adjoin_toSubalgebra] at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl : z = x := hz
    exact ⟨0,1,F.zero_mem,F.one_mem, by simp⟩
  | algebraMap r => exact ⟨r,0,r.property,F.zero_mem,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hu
    obtain ⟨c,d,hc,hd,rfl⟩ := hv
    exact ⟨a+c,b+d,F.add_mem ha hc,F.add_mem hb hd,by ring⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hu
    obtain ⟨c,d,hc,hd,rfl⟩ := hv
    exact ⟨a*c+b*d*m,a*d+b*c,F.add_mem (F.mul_mem ha hc)
      (F.mul_mem (F.mul_mem hb hd) (F.natCast_mem m)),
      F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc),by rw [← hx]; ring⟩

lemma descend (F : IntermediateField ℚ K) {x y : K} {m n : ℕ} (hx : x^2 = (m : K))
    (hnx : x ∉ F) (hy : y ∈ adjoin F ({x} : Set K)) (e : y^2 = (n : K)) :
    (∃ a ∈ F, a^2 = (n : K)) ∨ ∃ a ∈ F, a^2 = ((n*m : ℕ) : K) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := form F hx hy
  by_cases h : b = 0
  · exact .inl ⟨a,ha,by simpa [h] using e⟩
  by_cases k : a = 0
  · subst a
    right
    refine ⟨b*m,F.mul_mem hb (F.natCast_mem _),?_⟩
    rw [Nat.cast_mul,← e,← hx]
    ring
  exfalso
  apply hnx
  have eq : x = ((n : K) - a^2 - b^2*m)/(2*a*b) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero k) h),← e,← hx]
    ring
  rw [eq]
  exact F.div_mem (F.sub_mem (F.sub_mem (F.natCast_mem n) (show a^2 ∈ F by rw [pow_two]; exact F.mul_mem ha ha))
    (F.mul_mem (show b^2 ∈ F by rw [pow_two]; exact F.mul_mem hb hb) (F.natCast_mem m))) (F.mul_mem (F.mul_mem (by simp) ha) hb)

lemma tower (F : IntermediateField ℚ K) (E : IntermediateField F K) :
    finrank ℚ F * finrank F E = finrank ℚ E := by
  let _ : Free F E := Module.Free.of_divisionRing F E
  let _ : Free ℚ F := Module.Free.of_divisionRing ℚ F
  exact finrank_mul_finrank ℚ F E

set_option maxHeartbeats 800000 in
lemma degrees {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (priv : ∀ i, ∃ p : ℕ, p.Prime ∧ Odd ((m i).factorization p) ∧ ∀ j, j ≠ i → ¬ p ∣ m j)
    (x : Fin r → K) (hx : ∀ i, x i ^ 2 = (m i : K)) (S : Finset (Fin r)) :
    let F := adjoin ℚ (x '' (S : Set (Fin r)))
    finrank ℚ F = 2^S.card ∧
    ∀ (n p : ℕ), 0 < n → p.Prime → Odd (n.factorization p) →
      (∀ j ∈ S, ¬p ∣ m j) → ∀ y ∈ F, y^2 ≠ (n : K) := by
  induction S using Finset.induction_on with
  | empty =>
    dsimp only
    have hi : x '' (↑(∅ : Finset (Fin r)) : Set (Fin r)) = ∅ := by ext; simp
    rw [hi,adjoin_empty,card_empty,pow_zero]
    refine ⟨IntermediateField.finrank_bot (F := ℚ) (E := K), ?_⟩
    intro n p _ hp h _ y hy e
    obtain ⟨q,rfl⟩ := mem_bot.mp hy
    apply noRat hp h q
    apply (algebraMap ℚ K).injective
    simpa only [map_pow,map_natCast] using e
  | @insert i S hi ih =>
    let F := adjoin ℚ (x '' (S : Set (Fin r)))
    obtain ⟨hd,hind⟩ := ih
    obtain ⟨p,hp,ho,hp'⟩ := priv i
    have hh := hind (m i) p (hm i) hp ho fun j hj => hp' j (by rintro rfl; contradiction)
    have hn : x i ∉ F := fun h => hh _ h (hx i)
    have hnr : ∀ q : F, q^2 ≠ (m i : F) := by
      intro q he
      apply hh q q.property
      simpa using congrArg (algebraMap F K) he
    have hd' : finrank F (adjoin F ({x i} : Set K)) = 2 := by
      rw [adjoin.finrank (.of_finite F (x i)),poly (hx i) hnr,natDegree_X_pow_sub_C]
    have heq : adjoin ℚ (x '' ((↑(insert i S) : Set (Fin r)))) =
        (adjoin F ({x i} : Set K)).restrictScalars ℚ := by
      unfold F
      rw [adjoin_adjoin_left,Finset.coe_insert,Set.image_insert_eq,Set.union_singleton]
    dsimp only
    rw [heq,card_insert_of_notMem hi,pow_succ]
    constructor
    · exact (tower F (adjoin F ({x i} : Set K))).symm.trans (congrArg₂ Nat.mul hd hd')
    intro n q hpos hq hodd hdiv y hy ey
    have hrest : ∀ j ∈ S, ¬ q ∣ m j := fun j hj => hdiv j (mem_insert_of_mem hj)
    rcases descend F (hx i) hn hy ey with ⟨a,ha,ea⟩|⟨a,ha,ea⟩
    · exact hind n q hpos hq hodd hrest a ha ea
    · refine hind (n*m i) q (Nat.mul_pos hpos (hm i)) hq ?_ hrest a ha ea
      rwa [Nat.factorization_mul hpos.ne' (hm i).ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hdiv i (mem_insert_self _ _)),add_zero]

lemma compareBasis (hd : finrank ℚ K = 2) (v : Fin 2 → K) :
    ∃ d : ℚ, Algebra.discr ℚ v = d^2 * (NumberField.discr K : ℚ) := by
  classical
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis (integralBasis K),hd,Fintype.card_fin])
  let B := (integralBasis K).reindex e
  refine ⟨(B.toMatrix v).det,?_⟩
  have eq := Algebra.discr_of_matrix_vecMul B (B.toMatrix v)
  rw [Basis.toMatrix_map_vecMul] at eq
  rw [eq,coe_discr]
  unfold B
  rw [Basis.coe_reindex,Algebra.discr_reindex]

lemma discPair {x : K} {m : ℕ} (hx : x^2 = (m : K)) (hn : ∀ q : ℚ, q^2 ≠ (m : ℚ))
    (hd : finrank ℚ K = 2) : Algebra.discr ℚ ![1,x] = 4 * (m : ℚ) := by
  have ht : Algebra.trace ℚ K x = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff,poly hx hn]
    rw [nextCoeff,natDegree_X_pow_sub_C]
    norm_num [coeff_X_pow,coeff_C]
  have hu : Algebra.trace ℚ K 1 = 2 := by
    simpa [hd] using Algebra.trace_algebraMap (S := K) (1 : ℚ)
  have hm : Algebra.trace ℚ K (x*x) = 2 * (m : ℚ) := by
    rw [← pow_two,hx]
    simpa [hd,two_smul,two_mul] using Algebra.trace_algebraMap (S := K) (m : ℚ)
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply,Algebra.traceForm_apply,ht,hu,hm]
  ring

lemma primeDisc {x : K} {m p : ℕ} (hm : m ≠ 0) (hx : x^2 = (m : K))
    (hp : p.Prime) (ho : Odd (m.factorization p)) (hd : finrank ℚ K = 2) :
    p ∣ (NumberField.discr K).natAbs := by
  obtain ⟨d,he⟩ := compareBasis hd ![1,x]
  rw [discPair hx (noRat hp ho) hd] at he
  have hs : IsSquare ((m : ℤ) * NumberField.discr K) := by
    apply Rat.isSquare_intCast_iff.mp
    push_cast
    refine ⟨d * (NumberField.discr K : ℚ) / 2,?_⟩
    linear_combination (NumberField.discr K : ℚ) / 4 * he
  have ht := (Int.isSquare_iff_nonneg_even_factorization.mp hs).2 p hp
  by_contra h
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.factorization_mul hm
    (Int.natAbs_ne_zero.mpr (discr_ne_zero K)),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h,add_zero] at ht
  exact Nat.not_even_iff_odd.mpr ho ht

lemma towerDisc (F L : Type*) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] :
    (NumberField.discr F).natAbs ^ finrank F L ∣ (NumberField.discr L).natAbs := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)]
  exact dvd_mul_left _ _

lemma primePower {x : K} {m p : ℕ} (hm : m ≠ 0) (hx : x^2 = (m : K))
    (hp : p.Prime) (ho : Odd (m.factorization p)) :
    p ^ finrank ℚ K ∣ (NumberField.discr K).natAbs ^ 2 := by
  let F := adjoin ℚ ({x} : Set K)
  have hd : finrank ℚ F = 2 := by
    unfold F
    rw [adjoin.finrank (.of_finite ℚ x),poly hx (noRat hp ho),natDegree_X_pow_sub_C]
  let y : F := ⟨x,subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hy : y^2 = (m : F) := by
    apply (algebraMap F K).injective
    rw [map_pow,map_natCast]
    exact hx
  have hh := primeDisc hm hy hp ho hd
  rw [← finrank_mul_finrank ℚ F K,hd,mul_comm,pow_mul]
  exact pow_dvd_pow_of_dvd ((pow_dvd_pow_of_dvd hh _).trans (towerDisc F K)) _

lemma prodDiv {ι : Type*} (s : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (h : ∀ i ∈ s, f i ∣ N) : (∏ i ∈ s, f i) ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have he : (f i).Coprime (∏ j ∈ s, f j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hc i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    exact he.mul_dvd_of_dvd_of_dvd (h i (mem_insert_self _ _))
      (ih (fun j hj k hk => hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
        (fun j hj => h j (mem_insert_of_mem hj)))

end PrivDisc

open PrivDisc Finset
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.PrivatePrimesRootDiscriminant : (by
  classical
  exact
    ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) →
    let P := fun i => (m i).primeFactors.filter fun p =>
      Odd p ∧ Odd ((m i).factorization p) ∧ ∀ j, j ≠ i → ¬ p ∣ m j
    (∀ i, (P i).Nonempty) →
    ∀ (K : Type*) [Field K] [NumberField K] (x : Fin r → K),
      (∀ i, x i ^ 2 = (m i : K)) →
      IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Module.finrank ℚ K = 2^r ∧
      (∏ i, ∏ p ∈ P i, p)^(2^r) ≤ (NumberField.discr K).natAbs^2) := by
  classical
  intro r m hm P hP K _ _ x hx htop
  have ph : ∀ i, ∀ p ∈ P i, p.Prime ∧ p ∣ m i ∧ Odd ((m i).factorization p) ∧
      ∀ j, j ≠ i → ¬ p ∣ m j := by
    intro i p hp
    obtain ⟨h,_,ho,hj⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp h).1,(Nat.mem_primeFactors.mp h).2.1,ho,hj⟩
  have priv : ∀ i, ∃ p : ℕ, p.Prime ∧ Odd ((m i).factorization p) ∧ ∀ j, j ≠ i → ¬ p ∣ m j := by
    intro i
    obtain ⟨p,hp⟩ := hP i
    exact ⟨p,(ph i p hp).1,(ph i p hp).2.2⟩
  have degree : Module.finrank ℚ K = 2^r := by
    have h := (degrees m hm priv x hx univ).1
    rw [Finset.coe_univ,Set.image_univ,htop,IntermediateField.finrank_top',
      card_univ,Fintype.card_fin] at h
    exact h
  refine ⟨degree,?_⟩
  apply Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) _)
  rw [← degree,← prod_pow]
  apply prodDiv
  · intro i _ j _ hij
    apply Nat.Coprime.pow
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (ph i p hp).1 (ph j q hq).1).mpr
    intro he
    subst q
    exact (ph i p hp).2.2.2 j hij.symm (ph j p hq).2.1
  intro i _
  rw [← prod_pow]
  apply prodDiv
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (ph i p hp).1 (ph i q hq).1).mpr hpq)
  intro p hp
  exact primePower (hm i).ne' (hx i) (ph i p hp).1 (ph i p hp).2.2.1
