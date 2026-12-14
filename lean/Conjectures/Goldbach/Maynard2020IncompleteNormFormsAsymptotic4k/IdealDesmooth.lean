import Mathlib
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeDefs
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedGridBound
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticePlan
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharShifts
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Dilation
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Desmooth

namespace MaynardIdealVonMangoldt

open NumberField Finset UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

noncomputable def divisors (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (Ring.HasFiniteQuotients.finite_absNorm_le I.absNorm).toFinset.filter fun J => J ∣ I

theorem mem_divisors {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) : J ∈ divisors I ↔ J ∣ I := by
  classical
  change J ∈ Finset.filter _ _ ↔ _
  rw [mem_filter, Set.Finite.mem_toFinset]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hi : 0 < I.absNorm := Nat.pos_of_ne_zero (fun he => hI (Ideal.absNorm_eq_zero_iff.mp he))
  exact Nat.le_of_dvd hi (map_dvd Ideal.absNorm h)

private noncomputable def primePowerWeight (P J : Ideal (𝓞 K)) : ℝ := by
  classical
  exact if ∃ a : ℕ, 0 < a ∧ P^a = J then Real.log (P.absNorm : ℝ) else 0

noncomputable def vonMangoldt (J : Ideal (𝓞 K)) : ℝ := by
  classical
  exact ∑ P ∈ (normalizedFactors J).toFinset, primePowerWeight P J

theorem vonMangoldt_nonneg (J : Ideal (𝓞 K)) : 0 ≤ vonMangoldt J := by
  classical
  apply Finset.sum_nonneg
  intro P hp
  have hprime := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  have hnorm : 0 < P.absNorm := Nat.pos_of_ne_zero (fun he => hprime.ne_zero (Ideal.absNorm_eq_zero_iff.mp he))
  unfold primePowerWeight
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast hnorm : (1 : ℝ) ≤ P.absNorm)
  · exact le_rfl

theorem vonMangoldt_of_not_prime_pow (J : Ideal (𝓞 K)) (h : ¬ IsPrimePow J) : vonMangoldt J = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro P hp
  refine ite_eq_right ?_
  rintro ⟨k,hk,he⟩
  exact h ⟨P,k,prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp),hk,he⟩

theorem vonMangoldt_prime_pow {P : Ideal (𝓞 K)} (hP : Prime P) {a : ℕ} (ha : 0 < a) :
    vonMangoldt (P^a) = Real.log (P.absNorm : ℝ) := by
  classical
  unfold vonMangoldt
  rw [hP.irreducible.normalizedFactors_pow, normalize_eq, Multiset.toFinset_replicate]
  simp only [ha.ne', ↓reduceIte, sum_singleton]
  exact ite_eq_left ⟨a,ha,rfl⟩

private theorem pow_dvd_iff_count {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : Prime P) (a : ℕ) :
    P^a ∣ I ↔ a ≤ (normalizedFactors I).count P := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP.ne_zero) hI,
    hP.irreducible.normalizedFactors_pow, normalize_eq, ← Multiset.le_count_iff_replicate_le]

private theorem prime_absNorm_gt_one {P : Ideal (𝓞 K)} (hP : Prime P) : 1 < P.absNorm := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  refine ⟨fun h => hP.ne_zero (Ideal.absNorm_eq_zero_iff.mp h), ?_⟩
  intro h
  have he : P = 1 := (Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm
  exact hP.not_isUnit (he ▸ isUnit_one)

private theorem primePowerWeight_sum {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : Prime P) :
    ∑ J ∈ divisors I, primePowerWeight P J =
      ((normalizedFactors I).count P : ℝ) * Real.log (P.absNorm : ℝ) := by
  classical
  let c := (normalizedFactors I).count P
  have hsub : (divisors I).filter (fun J => ∃ a : ℕ, 0 < a ∧ P^a = J) =
      (Icc 1 c).image (fun a => P^a) := by
    ext J
    rw [mem_filter,mem_divisors hI,mem_image]
    constructor
    · rintro ⟨hdiv, a,ha,rfl⟩
      exact ⟨a,mem_Icc.mpr ⟨ha,(pow_dvd_iff_count hI hP a).mp hdiv⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      have h := mem_Icc.mp ha
      exact ⟨(pow_dvd_iff_count hI hP a).mpr h.2, a,h.1,rfl⟩
  have hi : Function.Injective (fun a : ℕ => P^a) := by
    intro a b h
    apply Nat.pow_right_injective (prime_absNorm_gt_one hP)
    simpa only [map_pow] using congrArg Ideal.absNorm h
  unfold primePowerWeight
  rw [← Finset.sum_filter, hsub, sum_const, Finset.card_image_of_injective _ hi, Nat.card_Icc]
  simp [c]

theorem vonMangoldt_divisor_sum {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (∑ J ∈ divisors I, vonMangoldt J) = Real.log (I.absNorm : ℝ) := by
  classical
  let S := (normalizedFactors I).toFinset
  have hrow (J : Ideal (𝓞 K)) (hJ : J ∈ divisors I) :
      vonMangoldt J = ∑ P ∈ S, primePowerWeight P J := by
    have hd := (mem_divisors hI).mp hJ
    have hj : J ≠ 0 := by
      rintro rfl
      exact hI (zero_dvd_iff.mp hd)
    apply Finset.sum_subset
    · intro P hp
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hj hI).mp hd) (Multiset.mem_toFinset.mp hp))
    · intro P hp hnot
      have hP := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
      refine ite_eq_right ?_
      rintro ⟨a,ha,rfl⟩
      apply hnot
      rw [hP.irreducible.normalizedFactors_pow, normalize_eq, Multiset.toFinset_replicate]
      simp [ha.ne']
  have hprod : ∏ P ∈ S, P^((normalizedFactors I).count P) = I :=
    (prod_multiset_count_of_subset _ _ (Finset.Subset.refl _)).symm.trans
      (associated_iff_eq.mp (prod_normalizedFactors hI))
  let φ : Ideal (𝓞 K) →* ℝ := (Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  have hN : (∏ P ∈ S, (P.absNorm : ℝ)^((normalizedFactors I).count P)) = (I.absNorm : ℝ) := by
    have h := congrArg φ hprod
    rw [map_prod] at h
    simp only [map_pow] at h
    exact h
  calc
    _ = ∑ J ∈ divisors I, ∑ P ∈ S, primePowerWeight P J := sum_congr rfl hrow
    _ = ∑ P ∈ S, ∑ J ∈ divisors I, primePowerWeight P J := sum_comm
    _ = ∑ P ∈ S, ((normalizedFactors I).count P : ℝ) * Real.log (P.absNorm : ℝ) := by
      apply sum_congr rfl
      intro P hp
      exact primePowerWeight_sum hI (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp))
    _ = _ := by
      rw [←hN, Real.log_prod]
      · simp only [Real.log_pow]
      · intro P hp
        have hprime := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (fun h => hprime.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)))

theorem vonMangoldt_le_log {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    vonMangoldt I ≤ Real.log (I.absNorm : ℝ) := by
  rw [← vonMangoldt_divisor_sum hI]
  exact Finset.single_le_sum (f := vonMangoldt) (fun J _ => vonMangoldt_nonneg J)
    ((mem_divisors hI).mpr (dvd_refl I))

noncomputable def truncatedZeta (S : Finset (Ideal (𝓞 K))) (s : ℂ) : ℂ :=
  ∑ I ∈ S, (I.absNorm : ℂ) ^ (-s)

theorem negative_deriv_truncatedZeta (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I ≠ ⊥) (s : ℂ) :
    -deriv (truncatedZeta S) s =
      ∑ I ∈ S, (∑ J ∈ divisors I, (vonMangoldt J : ℂ)) * (I.absNorm : ℂ)^(-s) := by
  classical
  have h (I : Ideal (𝓞 K)) (hi : I ∈ S) : HasDerivAt (fun z : ℂ => (I.absNorm : ℂ)^(-z))
      (-((∑ J ∈ divisors I, (vonMangoldt J : ℂ)) * (I.absNorm : ℂ)^(-s))) s := by
    have hn : I.absNorm ≠ 0 := fun he => hS I hi (Ideal.absNorm_eq_zero_iff.mp he)
    have hsum : ∑ J ∈ divisors I, (vonMangoldt J : ℂ) = Complex.log (I.absNorm : ℂ) := by
      rw [← Complex.ofReal_sum, vonMangoldt_divisor_sum (hS I hi), Complex.ofReal_log (Nat.cast_nonneg _)]
      rfl
    rw [hsum]
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
    apply (hneg.const_cpow (c := (I.absNorm : ℂ)) (Or.inl (Nat.cast_ne_zero.mpr hn))).congr_deriv
    ring
  have h' := (HasDerivAt.fun_sum h).deriv
  unfold truncatedZeta
  rw [h', ← Finset.sum_neg_distrib]
  simp only [neg_neg]

end MaynardIdealVonMangoldt

namespace MaynardIdealNormConv

open NumberField Finset MaynardIdealVonMangoldt

variable (K : Type*) [Field K] [NumberField K]

noncomputable def normFiber (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n).toFinset

theorem mem_normFiber {n : ℕ} {I : Ideal (𝓞 K)} : I ∈ normFiber K n ↔ I.absNorm=n :=
  Set.Finite.mem_toFinset _

theorem card_normFiber (n : ℕ) :
    (normFiber K n).card = Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} :=
  (Set.ncard_eq_toFinset_card _ (Ring.HasFiniteQuotients.finite_absNorm_eq n)).symm

noncomputable def idealComplement (I J : Ideal (𝓞 K)) : Ideal (𝓞 K) := by
  classical
  exact if h : J ∣ I then h.choose else ⊥

omit [NumberField K] in
theorem mul_idealComplement {I J : Ideal (𝓞 K)} (h : J ∣ I) : J * idealComplement K I J = I := by
  classical
  simp only [idealComplement, dite_eq_left h]
  exact h.choose_spec.symm

theorem idealComplement_mul {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (L : Ideal (𝓞 K)) :
    idealComplement K (J*L) J = L := by
  apply mul_left_cancel₀ (show J≠0 from hJ)
  exact mul_idealComplement K (dvd_mul_right J L)

noncomputable def idealDivisorPairs (n : ℕ) : Finset (Σ _ : Ideal (𝓞 K), Ideal (𝓞 K)) :=
  (normFiber K n).sigma divisors

noncomputable def normPairs (n : ℕ) : Finset (Σ _ : ℕ × ℕ, Ideal (𝓞 K) × Ideal (𝓞 K)) :=
  n.divisorsAntidiagonal.sigma fun ab => normFiber K ab.1 ×ˢ normFiber K ab.2

private noncomputable def distribute (z : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K)) :
    Σ _ : ℕ × ℕ, Ideal (𝓞 K) × Ideal (𝓞 K) :=
  let c := idealComplement K z.1 z.2
  ⟨(z.2.absNorm,c.absNorm),z.2,c⟩

private def recombine (v : Σ _ : ℕ × ℕ, Ideal (𝓞 K) × Ideal (𝓞 K)) :
    Σ _ : Ideal (𝓞 K), Ideal (𝓞 K) := ⟨v.2.1*v.2.2,v.2.1⟩

noncomputable def idealFactorNormEquiv {n : ℕ} (hn : 0<n) :
    ↥(idealDivisorPairs K n) ≃ ↥(normPairs K n) := by
  classical
  have hI {I : Ideal (𝓞 K)} (h : I ∈ normFiber K n) : I≠⊥ := by
    intro he
    have hnorm := (mem_normFiber K).mp h
    rw [Ideal.absNorm_eq_zero_iff.mpr he] at hnorm
    omega
  have forward (z : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K)) (hz : z ∈ idealDivisorPairs K n) :
      distribute K z ∈ normPairs K n := by
    rcases z with ⟨I,J⟩
    obtain ⟨hI',hJ⟩ := mem_sigma.mp hz
    have hdiv := (mem_divisors (hI hI')).mp hJ
    have heq := mul_idealComplement K hdiv
    apply mem_sigma.mpr
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hn.ne'⟩, mem_product.mpr ⟨(mem_normFiber K).mpr rfl,(mem_normFiber K).mpr rfl⟩⟩
    change J.absNorm * (idealComplement K I J).absNorm = n
    rw [←map_mul,heq]
    exact (mem_normFiber K).mp hI'
  have backward (v : Σ _ : ℕ × ℕ, Ideal (𝓞 K) × Ideal (𝓞 K)) (hv : v ∈ normPairs K n) :
      recombine K v ∈ idealDivisorPairs K n := by
    rcases v with ⟨⟨a,b⟩,J,L⟩
    obtain ⟨hab,hJL⟩ := mem_sigma.mp hv
    obtain ⟨hJ,hL⟩ := mem_product.mp hJL
    have hI' : J*L ∈ normFiber K n := by
      apply (mem_normFiber K).mpr
      rw [map_mul,(mem_normFiber K).mp hJ,(mem_normFiber K).mp hL]
      exact (Nat.mem_divisorsAntidiagonal.mp hab).1
    exact mem_sigma.mpr ⟨hI',(mem_divisors (hI hI')).mpr (dvd_mul_right J L)⟩
  refine ⟨fun z => ⟨_,forward z.1 z.2⟩,fun v => ⟨_,backward v.1 v.2⟩,?_,?_⟩
  · rintro ⟨⟨I,J⟩,hz⟩
    obtain ⟨hI',hJ⟩ := mem_sigma.mp hz
    apply Subtype.ext
    exact Sigma.ext (mul_idealComplement K ((mem_divisors (hI hI')).mp hJ)) (heq_of_eq rfl)
  · rintro ⟨⟨⟨a,b⟩,J,L⟩,hv⟩
    obtain ⟨hab,hJL⟩ := mem_sigma.mp hv
    obtain ⟨hJ,hL⟩ := mem_product.mp hJL
    have hjn : J.absNorm=a := (mem_normFiber K).mp hJ
    have hln : L.absNorm=b := (mem_normFiber K).mp hL
    have hJ0 : J≠⊥ := by
      intro he
      exact (Nat.ne_zero_of_mem_divisorsAntidiagonal hab).1 (hjn.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he))
    apply Subtype.ext
    simp only [distribute, recombine, idealComplement_mul K hJ0, hjn,hln]

variable {R : Type*} [Semiring R]

noncomputable def normPush (f : Ideal (𝓞 K)→R) (n : ℕ) : R := ∑ I ∈ normFiber K n, f I

noncomputable def idealConvolution (f g : Ideal (𝓞 K)→R) (I : Ideal (𝓞 K)) : R :=
  ∑ J ∈ divisors I, f J*g (idealComplement K I J)

theorem normPush_idealConvolution (f g : Ideal (𝓞 K)→R) {n : ℕ} (hn : 0<n) :
    normPush K (idealConvolution K f g) n =
      LSeries.convolution (normPush K f) (normPush K g) n := by
  classical
  let U := idealDivisorPairs K n
  let V := normPairs K n
  let w := fun z : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K) => f z.2 * g (idealComplement K z.1 z.2)
  let t := fun u : Σ _ : ℕ × ℕ, Ideal (𝓞 K) × Ideal (𝓞 K) => f u.2.1 * g u.2.2
  calc
    _ = ∑ z ∈ U, w z := Finset.sum_sigma' (normFiber K n) divisors _
    _ = ∑ z : ↥U, w z.1 := (Finset.sum_attach U w).symm
    _ = ∑ u : ↥V, t u.1 := Fintype.sum_equiv (idealFactorNormEquiv K hn) _ _ (fun _ => rfl)
    _ = ∑ u ∈ V, t u := Finset.sum_attach V t
    _ = ∑ ab ∈ n.divisorsAntidiagonal, ∑ z ∈ normFiber K ab.1 ×ˢ normFiber K ab.2, f z.1 * g z.2 :=
      Finset.sum_sigma _ _ _
    _ = _ := by
      rw [LSeries.convolution_def]
      apply Finset.sum_congr rfl
      intro ab _
      exact (Finset.sum_product _ _ _).trans (Finset.sum_mul_sum _ _ _ _).symm

theorem normPush_divisor_sum (W : Ideal (𝓞 K)→R) {n : ℕ} (hn : 0<n) :
    (∑ I ∈ normFiber K n, ∑ J ∈ divisors I, W J) =
      LSeries.convolution (normPush K W)
        (fun b => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=b} : R)) n := by
  have h := normPush_idealConvolution K W (fun _ => (1:R)) hn
  have hone : normPush K (fun _ => (1:R)) = fun b => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=b} : R) := by
    funext b
    simp [normPush,card_normFiber]
  rw [hone] at h
  simpa only [normPush, idealConvolution, mul_one] using h

end MaynardIdealNormConv

/- 根据 gfhdhytghd 的 LatticeOrbit.lean（提交 6e2fb3b1，Apache-2.0）改写。
   在固定理想 J 上按 (x) = I J 分组，每个主理想的生成元轨道有总权重 1。 -/

open NumberField CMGold MaynardIdealNormConv
open scoped Classical nonZeroDivisors

noncomputable section
namespace MaynardClassOrbit

variable {K : Type} [Field K] [NumberField K]

def classWeight (J : (Ideal (𝓞 K))⁰) (N : ℕ) (x : ↥J.val) : ℂ :=
  smWeight (fun _ => 1) (J.val.absNorm * N) x.val

def classSum (J : (Ideal (𝓞 K))⁰) (N : ℕ) : ℂ :=
  ∑ᶠ x : ↥J.val, classWeight J N x

def representative (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) :
    (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective C).choose

theorem mk_representative (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (representative K C) = C :=
  (ClassGroup.mk0_surjective C).choose_spec

def idealClass (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ else 1

theorem idealClass_eq {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ := by
  rw [idealClass, dite_eq_left hI]

def classBall (J : (Ideal (𝓞 K))⁰) (N : ℕ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K N).filter (fun I => idealClass I = (ClassGroup.mk0 J)⁻¹)

theorem mem_classBall {I J : (Ideal (𝓞 K))⁰} {N : ℕ} :
    I.val ∈ classBall J N ↔ I.val.absNorm ≤ N ∧ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := by
  have hI := nonZeroDivisors.coe_ne_zero I
  rw [classBall, Finset.mem_filter, mem_idealBall, idealClass_eq hI, and_iff_right hI]

private theorem sm_zero (K : Type) [Field K] [NumberField K] (N : ℕ) :
    smWeight (fun _ : Arch K => 1) N 0 = 0 := by
  rw [smWeight, emb_zero, shape_zero, Complex.ofReal_zero, mul_zero, zero_mul]

theorem ambient_weight_finite (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N) :
    (Function.support (smWeight (fun _ : Arch K => (1:ℂ)) N)).Finite := by
  let S := fun I : Ideal (𝓞 K) => {x : 𝓞 K | spanI x = I ∧ shape (emb x) ≠ 0}
  have hs (I : Ideal (𝓞 K)) : (S I).Finite := by
    rcases (S I).eq_empty_or_nonempty with he | ⟨z,hz⟩
    · rw [he]
      exact Set.finite_empty
    refine ((MaynardMixedShape.shape_finite z).image
      (fun u : (𝓞 K)ˣ => z * (u : 𝓞 K))).subset ?_
    intro x hx
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (show spanI z = spanI x from hz.1.trans hx.1.symm)
    refine ⟨u,?_,hu⟩
    change shape (emb (u : 𝓞 K) * emb z) ≠ 0
    rw [← emb_mul, mul_comm,hu]
    exact hx.2
  refine ((idealBall K N).finite_toSet.biUnion (t := S) (fun I _ => hs I)).subset ?_
  intro x hx
  change smWeight (fun _ => 1) N x ≠ 0 at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (sm_zero K N)
  have hn : nrm x ≤ N := by
    by_contra! h
    exact hx (by rw [smWeight, tri_of_lt hN h, Complex.ofReal_zero, zero_mul, zero_mul])
  have hshape : shape (emb x) ≠ 0 := by
    intro hz
    exact hx (by rw [smWeight,hz,Complex.ofReal_zero,mul_zero,zero_mul])
  have hi : spanI x ∈ idealBall K N :=
    mem_idealBall.mpr ⟨mt spanI_eq_zero.mp hx0, by rwa [absNorm_spanI]⟩
  exact Set.mem_iUnion₂.mpr ⟨spanI x,hi,rfl,hshape⟩

theorem classWeight_finite (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    (Function.support (classWeight J N)).Finite :=
  (ambient_weight_finite K (Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors J) hN)).preimage
    (show Function.Injective (fun x : ↥J.val => x.val) from Subtype.val_injective).injOn

def quotientIdeal (J : (Ideal (𝓞 K))⁰) (x : ↥J.val) : Ideal (𝓞 K) :=
  idealComplement K (spanI x.val) J.val

theorem quotientIdeal_mul (J : (Ideal (𝓞 K))⁰) (x : ↥J.val) :
    quotientIdeal J x * J.val = spanI x.val := by
  rw [mul_comm]
  exact mul_idealComplement K (Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem J.val).mpr x.property))

theorem quotientIdeal_eq_iff (J : (Ideal (𝓞 K))⁰) (x : ↥J.val) (I : Ideal (𝓞 K)) :
    quotientIdeal J x = I ↔ I * J.val = spanI x.val := by
  rw [← quotientIdeal_mul]
  exact ⟨fun h => h ▸ rfl, fun h => (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) h).symm⟩

theorem classWeight_eq (J : (Ideal (𝓞 K))⁰) (N : ℕ) (x : ↥J.val) :
    classWeight J N x =
      (tri N (quotientIdeal J x).absNorm : ℂ) * (shape (emb x.val) : ℂ) := by
  have hJ : 0 < (J.val.absNorm : ℝ) := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  rw [classWeight, smWeight, mul_one, ← absNorm_spanI, ← quotientIdeal_mul, map_mul,
    mul_comm (quotientIdeal J x).absNorm, tri, tri, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hJ.ne']

theorem quotientIdeal_mem (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N)
    {x : ↥J.val} (hx : classWeight J N x ≠ 0) : quotientIdeal J x ∈ classBall J N := by
  have hx₀ : x.val ≠ 0 := by
    intro hz
    apply hx
    rw [classWeight,hz,sm_zero]
  have hi : quotientIdeal J x ≠ 0 := by
    intro h
    apply hx₀
    apply spanI_eq_zero.mp
    rw [← quotientIdeal_mul,h,zero_mul]
  have hn : (quotientIdeal J x).absNorm ≤ N := by
    by_contra! h
    exact hx (by rw [classWeight_eq,tri_of_lt hN h,Complex.ofReal_zero,zero_mul])
  rw [classBall,Finset.mem_filter,mem_idealBall,idealClass_eq hi]
  exact ⟨⟨hi,hn⟩,ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x.val,hx₀,quotientIdeal_mul J x⟩⟩

private def orbitEquiv (J : (Ideal (𝓞 K))⁰) (I : Ideal (𝓞 K))
    {z : 𝓞 K} (hz : z ≠ 0) (hi : I*J.val = spanI z) :
    (𝓞 K)ˣ ≃ {x : ↥J.val // quotientIdeal J x = I} := by
  have hzJ : z ∈ J.val :=
    (Ideal.span_singleton_le_iff_mem J.val).mp (hi.symm.le.trans Ideal.mul_le_right)
  let W (u : (𝓞 K)ˣ) : ↥J.val := ⟨z * (u : 𝓞 K), J.val.mul_mem_right _ hzJ⟩
  have hW (u : (𝓞 K)ˣ) : quotientIdeal J (W u) = I := by
    rw [quotientIdeal_eq_iff,hi]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u,rfl⟩
  apply Equiv.ofBijective (fun u => ⟨W u,hW u⟩)
  constructor
  · intro u v h
    have he : z * (u : 𝓞 K) = z * (v : 𝓞 K) := congrArg (fun x => x.val.val) h
    exact Units.ext (mul_left_cancel₀ hz he)
  · intro x
    have h := hi.symm.trans ((quotientIdeal_eq_iff J x.val I).mp x.property)
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
    exact ⟨u,Subtype.ext (Subtype.ext hu)⟩

theorem class_fiber (J : (Ideal (𝓞 K))⁰) {N : ℕ} {I : Ideal (𝓞 K)}
    (hI : I ∈ classBall J N) :
    (∑' x : {x : ↥J.val // quotientIdeal J x = I}, classWeight J N x.val) =
      (tri N I.absNorm : ℂ) := by
  obtain ⟨hmem,hc⟩ := Finset.mem_filter.mp hI
  rw [idealClass_eq (mem_idealBall.mp hmem).1] at hc
  obtain ⟨z,hz,hi⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hc
  let e := orbitEquiv J I hz hi
  have hweight (u : (𝓞 K)ˣ) : classWeight J N (e u).val =
      (tri N I.absNorm : ℂ) * (shape (emb (u : 𝓞 K) * emb z) : ℂ) := by
    rw [classWeight_eq,(e u).property]
    change (tri N I.absNorm : ℂ) * (shape (emb (z * (u : 𝓞 K))) : ℂ) = _
    rw [mul_comm z,emb_mul]
  rw [← e.tsum_eq]
  simp_rw [hweight]
  rw [tsum_mul_left,← Complex.ofReal_tsum,(MaynardMixedShape.shape_hasSum hz).tsum_eq,
    Complex.ofReal_one,mul_one]

theorem classSum_eq (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    classSum J N = ∑ I ∈ classBall J N, (tri N I.absNorm : ℂ) := by
  have hf := classWeight_finite J hN
  have hsum := (summable_of_hasFiniteSupport hf).hasSum.tsum_fiberwise (quotientIdeal J)
  let W (I : Ideal (𝓞 K)) :=
    ∑' x : {x : ↥J.val // quotientIdeal J x = I}, classWeight J N x.val
  calc
    _ = ∑' x, classWeight J N x := (tsum_eq_finsum hf).symm
    _ = ∑' I, W I := hsum.tsum_eq.symm
    _ = ∑ I ∈ classBall J N, W I := by
      apply tsum_eq_sum
      intro I hI
      refine (tsum_congr (g := fun _ => (0 : ℂ)) fun x => ?_).trans tsum_zero
      by_contra hx
      exact hI (x.property ▸ quotientIdeal_mem J hN hx)
    _ = _ := Finset.sum_congr rfl fun _ hI => class_fiber J hI

theorem sum_classSum_eq_smCount (rep : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰)
    (hrep : ∀ C, ClassGroup.mk0 (rep C) = C) {N : ℕ} (hN : 1 ≤ N) :
    ∑ C, classSum (rep C) N = smCount (idealOne K) N := by
  calc
    _ = ∑ C : ClassGroup (𝓞 K), ∑ I ∈ (idealBall K N).filter
        (fun I => (idealClass I)⁻¹ = C), (tri N I.absNorm : ℂ) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [classSum_eq _ hN,classBall,hrep]
      congr 1
      ext I
      simp only [Finset.mem_filter,inv_eq_iff_eq_inv]
    _ = ∑ I ∈ idealBall K N, (tri N I.absNorm : ℂ) :=
      Finset.sum_fiberwise (idealBall K N) (fun I => (idealClass I)⁻¹)
        (fun I => (tri N I.absNorm : ℂ))
    _ = _ := by
      rw [smCount]
      apply Finset.sum_congr rfl
      intro I hI
      rw [idealOne_apply (mem_idealBall.mp hI).1,mul_one]

theorem sum_representatives (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N) :
    ∑ C, classSum (representative K C) N = smCount (idealOne K) N :=
  sum_classSum_eq_smCount (representative K) mk_representative hN

end MaynardClassOrbit
end

/- 整数伸缩沿用 gfhdhytghd 在 6e2fb3b1 的 LatticePure 与 CharShifts 方法（Apache-2.0）。
   通过理想整基把整个整数环的余类分解传到任意非零理想，再把平移差的非负和放大到整个整数环。 -/

namespace MaynardIdealGrid

open NumberField CMGold MaynardClassOrbit
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def idealCoordinates (J : (Ideal (𝓞 K))⁰) : 𝓞 K ≃ₗ[ℤ] J.val :=
  (RingOfIntegers.basis K).equiv
    (Ideal.selfBasis (RingOfIntegers.basis K) J.val (nonZeroDivisors.coe_ne_zero J)) (Equiv.refl _)

def latticeMap (J : (Ideal (𝓞 K))⁰) : 𝓞 K →ₗ[ℤ] 𝓞 K :=
  (J.val.subtype.restrictScalars ℤ).comp (idealCoordinates J).toLinearMap

theorem latticeMap_injective (J : (Ideal (𝓞 K))⁰) : Function.Injective (latticeMap J) :=
  fun _ _ h => (idealCoordinates J).injective (Subtype.ext h)

private theorem ht_sum_le {ι : Type*} (S : Finset ι) (x : ι → 𝓞 K) :
    ht (∑ i ∈ S, x i) ≤ ∑ i ∈ S, ht (x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ht_add_le _ _).trans (add_le_add le_rfl ih)

theorem exists_height_factor (F : 𝓞 K →ₗ[ℤ] 𝓞 K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x, ht (F x) ≤ H * ht x := by
  let B := RingOfIntegers.basis K
  let A := ∑ i, ht (F (B i))
  refine ⟨max 1 A, le_max_left _ _,fun x => ?_⟩
  have hx : F x = ∑ i, coord x i • F (B i) := by
    conv_lhs => rw [← sum_coord_basis x]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => F.map_smul (coord x i) (B i))
  rw [hx]
  calc
    _ ≤ ∑ i, ht (coord x i • F (B i)) := ht_sum_le _ _
    _ ≤ ∑ i, ht (F (B i)) * ht x := by
      apply Finset.sum_le_sum
      intro i _
      rw [ht_zsmul,mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_ht x i) (ht_nonneg _)
    _ = A * ht x := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (ht_nonneg x)

omit [NumberField K] in
private theorem norm_diff_finite {W : 𝓞 K → ℂ} (hW : (Function.support W).Finite)
    {a : 𝓞 K} (ha : a ≠ 0) (t : 𝓞 K) :
    (Function.support (fun y : 𝓞 K => ‖W (a*y+t) - W (a*y)‖)).Finite := by
  have hm : Function.Injective (fun y : 𝓞 K => a*y) := fun _ _ h => mul_left_cancel₀ ha h
  have ht : Function.Injective (fun y : 𝓞 K => a*y+t) := fun _ _ h => hm (add_right_cancel h)
  have hf := Function.HasFiniteSupport.sub
    (Function.HasFiniteSupport.comp_of_injective ht hW)
    (Function.HasFiniteSupport.comp_of_injective hm hW)
  exact Set.Finite.subset hf fun _ h => norm_ne_zero_iff.mp h

private theorem restricted_diff_le (F : 𝓞 K →ₗ[ℤ] 𝓞 K) (hi : Function.Injective F)
    {W : 𝓞 K → ℂ} (hW : (Function.support W).Finite) {a : ℕ} (ha : 1 ≤ a) (t : 𝓞 K) :
    (∑ᶠ y, ‖W (F ((a : 𝓞 K)*y+t)) - W (F ((a : 𝓞 K)*y))‖) ≤
      ∑ᶠ y, ‖W ((a : 𝓞 K)*y + F t) - W ((a : 𝓞 K)*y)‖ := by
  have ha' : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  let g := fun y : 𝓞 K => ‖W ((a:𝓞 K)*y+F t) - W ((a:𝓞 K)*y)‖
  have hg : (Function.support g).Finite := norm_diff_finite hW ha' (F t)
  have hgf : (Function.support (g ∘ F)).Finite := hg.preimage hi.injOn
  have h := tsum_comp_le_tsum_of_inj (summable_of_hasFiniteSupport hg)
    (fun _ => norm_nonneg _) hi
  rw [tsum_eq_finsum hgf, tsum_eq_finsum hg] at h
  have hm (y : 𝓞 K) : F ((a : 𝓞 K)*y) = (a:𝓞 K)*F y := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simpa only [map_add,hm,Function.comp_apply,g] using h

private theorem one_mode (K : Type) [Field K] [NumberField K] :
    GoodMode (fun _ : Arch K => (1:ℂ)) 1 where
  one_le := le_rfl
  norm _ _ := norm_one
  mul _ _ := (one_mul _).symm
  scale _ _ _ _ := rfl
  lip _ _ _ _ _ _ := by rw [sub_self,norm_zero]; positivity

theorem scaled_weight (M : ℕ) {a : ℕ} (ha : 1 ≤ a) (x : 𝓞 K) :
    smWeight (fun _ => 1) (nrm (a:𝓞 K)*M) ((a:𝓞 K)*x) = smWeight (fun _ => 1) M x := by
  have hr : 0 < (a:ℝ) := by exact_mod_cast ha
  have hna : 0 < (nrm (a:𝓞 K) : ℝ) := by
    rw [nrm_natCast,Nat.cast_pow]
    exact pow_pos hr _
  have he : emb ((a:𝓞 K)*x) = (a:ℝ) • emb x := by
    funext v
    simp [emb,Complex.real_smul]
  have ht : tri (nrm (a:𝓞 K)*M) (nrm ((a:𝓞 K)*x)) = tri M (nrm x) := by
    rw [tri,tri,nrm_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hna.ne']
  rw [smWeight,smWeight,he,ht,shape_smul hr]

theorem subgrid_dilation {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k)
    (F : 𝓞 K →ₗ[ℤ] 𝓞 K) (hi : Function.Injective F)
    {H : ℝ} (hH : 1 ≤ H) (htF : ∀ x, ht (F x) ≤ H * ht x) {M a : ℕ}
    (hM : 1 ≤ M) (ha : 1 ≤ a)
    (hW : (Function.support (smWeight (fun _ : Arch K => 1) (nrm (a : 𝓞 K)*M))).Finite) :
    ‖(∑ᶠ x, smWeight (fun _ => 1) (nrm (a:𝓞 K)*M) (F x)) -
      (a : ℂ)^deg K * (∑ᶠ y, smWeight (fun _ => 1) M (F y))‖ ≤
      (a : ℝ)^deg K * (C * H^k) * (M:ℝ)^(1-δ) := by
  have ha' : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hr : 0 < (a:ℝ) := by exact_mod_cast ha
  have hreg (v : InfinitePlace K) : (a:ℝ) ≤ ‖emb (a:𝓞 K) v‖ ∧ ‖emb (a:𝓞 K) v‖ ≤ H*a := by
    have he : ‖emb (a:𝓞 K) v‖ = (a:ℝ) := by simp [emb]
    exact ⟨he.ge,he.le.trans (le_mul_of_one_le_left hr.le hH)⟩
  let W := smWeight (fun _ : Arch K => 1) (nrm (a:𝓞 K)*M)
  have hb (u : QMod (a:𝓞 K)) :
      (∑ᶠ y, ‖W (F ((a:𝓞 K)*y+qRepNat K ha u)) - W (F ((a:𝓞 K)*y))‖) ≤
        C * 1 * H^k * (M:ℝ)^(1-δ) := by
    have ht := (htF (qRepNat K ha u)).trans
      (mul_le_mul_of_nonneg_left (ht_qRepNat_le K ha u) (zero_le_one.trans hH))
    exact (restricted_diff_le F hi hW ha (qRepNat K ha u)).trans
      (hg (one_mode K) hr hH hreg ht M hM)
  have hc := norm_finsum_sub_nrm_mul_le ha' (qRepNat K ha) (qModMk_qRepNat K ha)
    (fun x => W (F x)) (hW.preimage hi.injOn) hb
  have he (y : 𝓞 K) : W (F ((a:𝓞 K)*y)) = smWeight (fun _ => 1) M (F y) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    exact scaled_weight M ha (F y)
  simp_rw [he] at hc
  rw [nrm_natCast, Nat.cast_pow, Nat.cast_pow, mul_one, ← mul_assoc] at hc
  exact hc

theorem classSum_coordinates (J : (Ideal (𝓞 K))⁰) (N : ℕ) :
    classSum J N = ∑ᶠ x : 𝓞 K, smWeight (fun _ => 1) (J.val.absNorm * N) (latticeMap J x) :=
  (finsum_comp_equiv (idealCoordinates J).toEquiv (f := classWeight J N)).symm

theorem class_dilation {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k) (J : (Ideal (𝓞 K))⁰) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N h : ℕ, 1 ≤ N → 1 ≤ h →
      ‖classSum J (h ^ deg K * N) - (h : ℂ)^deg K * classSum J N‖ ≤
        (h : ℝ)^deg K * D * (N:ℝ)^(1-δ) := by
  obtain ⟨H,hH,hF⟩ := exists_height_factor (latticeMap J)
  let D := C * H^k * (J.val.absNorm:ℝ)^(1-δ)
  refine ⟨max 1 D,le_max_left _ _,fun N h hN hh => ?_⟩
  have hM : 1 ≤ J.val.absNorm * N := Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors J) hN
  have hbig : 1 ≤ nrm (h:𝓞 K) * (J.val.absNorm * N) := by
    rw [nrm_natCast]
    exact Nat.mul_pos (pow_pos hh _) hM
  have hsub := subgrid_dilation hg (latticeMap J) (latticeMap_injective J) hH hF hM hh
    (ambient_weight_finite K hbig)
  rw [classSum_coordinates,classSum_coordinates, mul_left_comm J.val.absNorm (h^deg K),
    ← nrm_natCast K h]
  refine hsub.trans ?_
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  calc
    _ = (h:ℝ)^deg K * D * (N:ℝ)^(1-δ) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)

end
end MaynardIdealGrid

namespace MaynardIdealDesmooth

open NumberField Filter Finset CMGold
open scoped Topology Classical nonZeroDivisors

/- 去平滑使用 gfhdhytghd 在 6e2fb3b1 中 Dilation 和 Desmooth 的三角权差分法（Apache-2.0）。 -/
private theorem monotone_sharp_bound (u : ℕ → ℝ) (hu : Monotone u)
    {r H R : ℝ} (hr : 0 ≤ r) {n h : ℕ} (hpos : 0 < (h:ℝ)) (hle : h ≤ n)
    (hR : (h:ℝ) ≤ 2*R)
    (havg : ∀ m ≤ 2*n, |(∑ j ∈ range m, u j) - (m:ℝ)^2 * r / 2| ≤ H * (h:ℝ) * R) :
    |u n - (n:ℝ) * r| ≤ (2*H+r)*R := by
  have hlo : (h:ℝ) * u n ≤ (∑ j ∈ range (n+h), u j) - ∑ j ∈ range n, u j := by
    rw [sum_range_add, add_sub_cancel_left]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range h) (fun j _ => hu (Nat.le_add_right n j)))
  have hhi : (∑ j ∈ range n, u j) - (∑ j ∈ range (n-h), u j) ≤ (h:ℝ) * u n := by
    have hsum := sum_range_add u (n-h) h
    rw [Nat.sub_add_cancel hle] at hsum
    rw [hsum, add_sub_cancel_left]
    have hcomp (j : ℕ) (hj : j ∈ range h) : u (n-h+j) ≤ u n :=
      hu (by have := mem_range.mp hj; omega)
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hcomp
  have e := (abs_le.mp (havg n (by omega))).1
  have eplus := (abs_le.mp (havg (n+h) (by omega))).2
  have eminus := (abs_le.mp (havg (n-h) (by omega))).2
  rw [Nat.cast_add] at eplus
  rw [Nat.cast_sub hle] at eminus
  have hsq := mul_le_mul_of_nonneg_right hR (mul_nonneg hpos.le hr)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hhi, e, eminus, hsq]
  · apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hlo, e, eplus, hsq]

private theorem block_radius {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 1/2) {n : ℕ} (hn : 1 ≤ n) :
    let R := (n:ℝ)^(1-δ/2)
    let h := ⌈R⌉₊
    0 < (h:ℝ) ∧ h ≤ n ∧ (h:ℝ) ≤ 2*R ∧
      ∀ m ≤ 2*n, (m:ℝ)^(2-δ) ≤ 4*(h:ℝ)*R := by
  intro R h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 0 ≤ 1-δ/2 := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hn' hexp
  have hl : R ≤ (h:ℝ) := Nat.le_ceil _
  have hs : R ≤ (n:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1-δ/2 ≤ 1 by linarith)
  have hu : (h:ℝ) < R + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hR)
  refine ⟨zero_lt_one.trans_le (hR.trans hl), Nat.ceil_le.mpr hs, by linarith, ?_⟩
  intro m hm
  have hnpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hmp : (m:ℝ)^(1-δ/2) ≤ 2*R := by
    have htwo : (2:ℝ)^(1-δ/2) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show 1-δ/2 ≤ 1 by linarith)
    calc
      _ ≤ (2*(n:ℝ))^(1-δ/2) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hexp
      _ = (2:ℝ)^(1-δ/2)*R := Real.mul_rpow (by norm_num) hnpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (zero_le_one.trans hR)
  calc
    _ = ((m:ℝ)^(1-δ/2))^2 := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ)), Nat.cast_ofNat]
      congr 1
      ring
    _ ≤ (2*R)^2 := pow_le_pow_left₀ (by positivity) hmp 2
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hl (zero_le_one.trans hR)]

theorem sharp_bound_of_triangular {u : ℕ → ℝ} (hu : Monotone u)
    {r δ D : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hδ₂ : δ ≤ 1/2) (hD : 1 ≤ D)
    (h : ∀ m : ℕ, |(∑ j ∈ range m, u j) - (m:ℝ)^2 * r / 2| ≤ D*(m:ℝ)^(2-δ))
    (N : ℕ) (hN : 1 ≤ N) :
    |u N - (N:ℝ)*r| ≤ (2*(4*D)+r)*(N:ℝ)^(1-δ/2) := by
  obtain ⟨hp,hle,hR,hm⟩ := block_radius hδ hδ₂ hN
  apply monotone_sharp_bound _ hu hr hp hle hR
  intro m hm'
  refine (h m).trans ?_
  exact (mul_le_mul_of_nonneg_left (hm m hm') (show 0 ≤ D by linarith)).trans_eq (by ring)

variable (K : Type) [Field K] [NumberField K]

private theorem sharp_mass {δ D : ℝ} (hD : 1 ≤ D)
    (hsm : SmError (idealOne K) δ D ((dedekindZeta_residue K : ℂ)/2)) (m : ℕ) :
    |(∑ j ∈ range m, ((idealBall K j).card : ℝ)) - (m:ℝ)^2 * dedekindZeta_residue K / 2|
      ≤ D * (m:ℝ)^(2-δ) := by
  rcases eq_or_ne m 0 with h | hm
  · subst m
    simp only [range_zero,sum_empty,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,zero_div,sub_zero,abs_zero]
    positivity
  have hp : 0 < (m:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (hsm m (Nat.pos_of_ne_zero hm)) hp.le
  have hsum : (∑ j ∈ range m, ((idealBall K j).card : ℝ) : ℝ) =
      ((m:ℂ) * smCount (idealOne K) m).re := by
    rw [sm_partial]
    simp [qDirSum_idealOne,Complex.re_sum]
  have he :
      (∑ j ∈ range m, ((idealBall K j).card : ℝ)) - (m:ℝ)^2 * dedekindZeta_residue K / 2 =
      ((m:ℂ) * (smCount (idealOne K) m - (m:ℂ) * ((dedekindZeta_residue K : ℂ)/2))).re := by
    rw [hsum, mul_sub, Complex.sub_re]
    simp [Complex.mul_re, Complex.div_ofNat_re]
    ring
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  refine h.trans_eq ?_
  rw [show 2-δ = 1+(1-δ) by ring, Real.rpow_add hp, Real.rpow_one]
  ring

theorem ideal_count_of_dilation {δ D : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 1/2) (hD : 1 ≤ D)
    (hbound : DilationBound (idealOne K) δ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |((idealBall K N).card:ℝ) - (N:ℝ)*dedekindZeta_residue K| ≤ C*(N:ℝ)^(1-δ/2) := by
  obtain ⟨b,hsm,ht⟩ := sm_limit norm_idealOne_le_one hδ hD hbound
  rw [tendsto_nhds_unique ht (sm_limit_idealOne K)] at hsm
  have hr := dedekindZeta_residue_pos K
  refine ⟨2*(4*D)+dedekindZeta_residue K, by positivity, ?_⟩
  intro N hN
  have hu : Monotone (fun n => ((idealBall K n).card : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (idealBall_mono h))
  exact sharp_bound_of_triangular hu hr.le hδ hδ₂ hD (sharp_mass K hD hsm) N hN

theorem combine_dilation {ι : Type*} [Fintype ι] {δ : ℝ}
    (A : ι → ℕ → ℂ) (hsum : ∀ {N : ℕ}, 1 ≤ N →
      ∑ i, A i N = smCount (idealOne K) N)
    (hb : ∀ i : ι, ∃ D : ℝ, 1 ≤ D ∧ ∀ N h : ℕ, 1 ≤ N → 1 ≤ h →
      ‖A i (h ^ deg K * N) - (h:ℂ)^deg K * A i N‖ ≤ (h:ℝ)^deg K * D * (N:ℝ)^(1-δ)) :
    ∃ D : ℝ, 1 ≤ D ∧ DilationBound (idealOne K) δ D := by
  choose D hD hd using hb
  refine ⟨max 1 (∑ i, D i), le_max_left .., ?_⟩
  intro N h hN hh
  have hp : 1 ≤ h ^ deg K * N := Nat.mul_pos (Nat.pow_pos hh) hN
  rw [← hsum hp, ← hsum hN, Finset.mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖A i (h ^ deg K * N) - (h:ℂ)^deg K * A i N‖ := norm_sum_le ..
    _ ≤ ∑ i, (h:ℝ)^deg K * D i * (N:ℝ)^(1-δ) :=
      sum_le_sum (fun i _ => hd i N h hN hh)
    _ = (h:ℝ)^deg K * (∑ i, D i) * (N:ℝ)^(1-δ) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)) (by positivity)

theorem ideal_dilation_of_grid {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k) :
    ∃ D : ℝ, 1 ≤ D ∧ DilationBound (idealOne K) δ D :=
  combine_dilation K
    (fun i => MaynardClassOrbit.classSum (MaynardClassOrbit.representative K i))
    (MaynardClassOrbit.sum_representatives K)
    (fun i => MaynardIdealGrid.class_dilation hg (MaynardClassOrbit.representative K i))

theorem ideal_count_explicit :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |((idealBall K N).card:ℝ) - (N:ℝ)*dedekindZeta_residue K| ≤
        C*(N:ℝ)^(1-1/(4*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨_,_,_,_,hg⟩ := MaynardMixedGrid.grid_bound_explicit K
  have hdK := deg_pos K
  let δ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₂ : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  obtain ⟨D,hD,hd⟩ := ideal_dilation_of_grid K hg
  obtain ⟨C,_,hc⟩ := ideal_count_of_dilation K hδ hδ₂ hD hd
  have heq : 1 / (4 * (Module.finrank ℚ K:ℝ)) = δ/2 := by
    rw [← deg_eq K]
    unfold δ
    push_cast
    field_simp
    ring
  refine ⟨max 1 C, le_max_left .., fun N hN => ?_⟩
  rw [heq]
  exact (hc N hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem ideal_count_power_saving :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |((idealBall K N).card:ℝ) - (N:ℝ)*dedekindZeta_residue K| ≤ C*(N:ℝ)^(1-δ) := by
  obtain ⟨C,hC,h⟩ := ideal_count_explicit K
  have hd : (1:ℝ) ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  refine ⟨_,C,by positivity,?_,hC,h⟩
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end MaynardIdealDesmooth
