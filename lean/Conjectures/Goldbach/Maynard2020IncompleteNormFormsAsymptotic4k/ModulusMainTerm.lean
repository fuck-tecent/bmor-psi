import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimeUpper
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SquarefreeBox

namespace MaynardFrozenSeries

open NumberField Filter Finset MaynardPureNorm MaynardMaximal MaynardPrimeSupport
  MaynardIdealMertens MaynardFrozenLocal MaynardPrimeUpper MaynardSingular
open scoped Topology Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def factor (n θ m p : ℕ) : ℝ :=
  if p.Prime then (1 - gridDensity n θ m p) / primeIdealEulerFactor K p else 1

noncomputable def singularRatio (n θ m : ℕ) : ℝ := ∏' p, factor K n θ m p

theorem factor_pos {n θ m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (p : ℕ) :
    0 < factor K n θ m p := by
  unfold factor
  split_ifs with hp
  · exact div_pos (goodFactor_pos hn hm hmn hp θ) (ideal_factor_bounds K hp).1
  · exact zero_lt_one

theorem log_factor_summable {n θ m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    Summable (fun p => |Real.log (factor K n θ m p)|) := by
  have hn' : 0 < n := by omega
  have H := (actual_grid_ratio n θ m n (n*θ) hn' hm hmn hn le_rfl).1
  refine H.congr_cofinite ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (n*θ)] with p hp
  have hnondvd : ¬ p ∣ n*θ := fun h => (not_le.mpr hp) (Nat.le_of_dvd (Nat.mul_pos hn' hθpos) h)
  by_cases hpr : p.Prime
  · simp only [primeRatio, factor, hpr, hnondvd, not_false_eq_true, and_self, ite_true,
      full_factor_away hn' hθ e hpr hnondvd]
  · simp [primeRatio, factor, hpr]

theorem partial_factor_prod (n θ m X : ℕ) :
    ∏ p ∈ range (X+1), factor K n θ m p =
      ∏ p ∈ rationalPrimes X, (1 - gridDensity n θ m p) / primeIdealEulerFactor K p := by
  have hs : (range (X+1)).filter Nat.Prime = rationalPrimes X := by
    ext p
    simp only [mem_filter, mem_range, rationalPrimes, mem_Icc]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    · rintro ⟨⟨_,h⟩,hp⟩
      exact ⟨by omega,hp⟩
  rw [← hs, prod_filter]
  rfl

theorem singular_ratio_convergence {n θ m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    Summable (fun p => |Real.log (factor K n θ m p)|) ∧
    HasProd (factor K n θ m) (singularRatio K n θ m) ∧
    0 < singularRatio K n θ m ∧
    Tendsto (fun X => ∏ p ∈ rationalPrimes X, (1 - gridDensity n θ m p) / primeIdealEulerFactor K p)
      atTop (𝓝 (singularRatio K n θ m)) := by
  have hlog := log_factor_summable K hn hm hmn hθpos hθ e
  have hs : Summable (fun p => Real.log (factor K n θ m p)) := summable_abs_iff.mp hlog
  have H := Real.hasProd_of_hasSum_log (factor_pos (θ:=θ) K (by omega) (by omega) hmn) hs.hasSum
  have hp : HasProd (factor K n θ m) (singularRatio K n θ m) := H.multipliable.hasProd
  refine ⟨hlog, hp, ?_, ?_⟩
  · rw [singularRatio, H.tprod_eq]
    exact Real.exp_pos _
  · exact (hp.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).congr
      (fun X => partial_factor_prod K n θ m X)

theorem zeta_at_one_right :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s)
      (𝓝[>] 1) (𝓝 1) := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change (s:ℂ) ≠ 1
      exact_mod_cast (show (1:ℝ) < s from hs).ne'
  exact riemannZeta_residue_one.comp ht

theorem zeta_quotient_at_one :
    Tendsto (fun s : ℝ => riemannZeta s / dedekindZeta K s)
      (𝓝[>] 1) (𝓝 ((dedekindZeta_residue K : ℂ)⁻¹)) := by
  have hK : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have hr := zeta_at_one_right.div
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hK
  rw [one_div] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : (s:ℂ) ≠ 1 := by exact_mod_cast (show (1:ℝ) < s from hs).ne'
  exact mul_div_mul_left (riemannZeta s) (dedekindZeta K s) (sub_ne_zero.mpr h)

theorem frozen_singular_series {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField (show 0 < n by omega) hθ
    letI := radical_number_field (show 0 < n by omega) hθ
    let L := RadicalAlgebra n θ
    let α := singularRatio L n θ (n-k)
    0 < α ∧
    Tendsto (fun X => ∏ p ∈ rationalPrimes X,
      (1 - gridDensity n θ (n-k) p) / primeIdealEulerFactor L p) atTop (𝓝 α) ∧
    0 < α / dedekindZeta_residue L ∧
    Tendsto (fun s : ℝ => (α : ℂ) * (riemannZeta s / dedekindZeta L s))
      (𝓝[>] 1) (𝓝 ((α / dedekindZeta_residue L : ℝ) : ℂ)) := by
  let hn' : 0 < n := by omega
  let := radicalField hn' hθ
  let := radical_number_field hn' hθ
  let L := RadicalAlgebra n θ
  let e : RationalOrder n θ ≃ₐ[ℚ] L := AlgEquiv.refl
  obtain ⟨_, _, hα, ht⟩ := singular_ratio_convergence L (by omega) (by omega)
    (Nat.sub_le n k) (by omega) hθ e
  refine ⟨hα, ht, div_pos hα (dedekindZeta_residue_pos L), ?_⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv] using
    (zeta_quotient_at_one L).const_mul (singularRatio L n θ (n-k) : ℂ)

end MaynardFrozenSeries

namespace MaynardModulusMain

open NumberField Filter Finset UniqueFactorizationMonoid MaynardPureNorm MaynardMaximal
  MaynardPrimeSupport MaynardIdealMertens MaynardFrozenLocal MaynardPrimeUpper
  MaynardSingular MaynardFrozenSeries MaynardSquarefree MaynardLocal
open scoped Topology Classical

private theorem product_density {ι α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset ι) (A : ι → Finset α) (ρ : ι → ℝ) (V : ℝ)
    (h : ∀ T ⊆ S, ((T.inf A).card : ℝ) / V = ∏ i ∈ T, ρ i) :
    ((S.inf (fun i => (A i)ᶜ)).card : ℝ) / V = ∏ i ∈ S, (1 - ρ i) := by
  have hie : ((S.inf (fun i => (A i)ᶜ)).card : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * ((T.inf A).card : ℝ) := by
    exact_mod_cast Finset.inclusion_exclusion_card_inf_compl S A
  rw [hie, Finset.sum_div, Finset.prod_sub (fun _ : ι => (1 : ℝ)) ρ S]
  refine sum_congr rfl fun T hT => ?_
  rw [Finset.prod_const_one, mul_one, mul_div_assoc, h T (Finset.mem_powerset.mp hT)]

theorem divisible_classes (n m θ : ℕ) {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) :
    ((divisibleBox n m θ q d).card : ℝ) / (q:ℝ)^m = gridDensity n θ m d := by
  have hd := Nat.pos_of_dvd_of_pos hdq hq
  let : NeZero d := ⟨hd.ne'⟩
  have hf (v : ZMod d) : residueFiber q v = q/d := by
    rw [residue_fiber_exact hd, Nat.mod_eq_zero_of_dvd hdq]
    simp
  have hc : (divisibleBox n m θ q d).card = (badGrid n m θ d).card * (q/d)^m := by
    rw [divisible_card_formula]
    simp only [hf, prod_const, card_univ, Fintype.card_fin, sum_const, smul_eq_mul, zeroResidues_card]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hc, gridDensity, Nat.cast_mul, Nat.cast_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hq') (pow_ne_zero _ hd')).mpr
  have hm : ((q/d : ℕ) : ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel hdq
  rw [mul_assoc, ← mul_pow, hm]

noncomputable def goodClasses (n m θ q : ℕ) : Finset (Fin m → Fin q) :=
  univ.filter fun a => Nat.Coprime q (gridForm n m θ q a).natAbs

theorem goodClasses_density (n m θ : ℕ) {q : ℕ} (hq : 0 < q) :
    ((goodClasses n m θ q).card : ℝ) / (q:ℝ)^m =
      ∏ p ∈ q.primeFactors, (1 - gridDensity n θ m p) := by
  let A := divisibleBox n m θ q
  have hg : goodClasses n m θ q = q.primeFactors.inf (fun p => (A p)ᶜ) := by
    ext a
    simp only [goodClasses,A,divisibleBox,mem_inf,mem_compl,mem_filter,mem_univ,true_and,Int.natCast_dvd]
    constructor
    · intro h p hp hdiv
      obtain ⟨hpr,hdq,_⟩ := Nat.mem_primeFactors.mp hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hdq,hdiv⟩) h
    · intro h
      by_contra hc
      obtain ⟨p,hp,hdq,hdiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hdq,hq.ne'⟩) hdiv
  rw [hg]
  apply product_density
  intro T hT
  let d := ∏ p ∈ T, p
  have hp (p : ℕ) (h : p ∈ T) := Nat.mem_primeFactors.mp (hT h)
  have hpr (p : ℕ) (h : p ∈ T) := (hp p h).1
  have hdq : d ∣ q := Finset.prod_primes_dvd _ (fun p h => (hpr p h).prime) (fun p h => (hp p h).2.1)
  have hs : Squarefree d := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) (fun p hp => (hpr p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq)
  have hset : T.inf A = divisibleBox n m θ q d := by
    ext a
    simp only [mem_inf, A, divisibleBox, mem_filter, mem_univ, true_and, Int.natCast_dvd]
    exact ⟨fun h => Finset.prod_primes_dvd _ (fun p hp => (hpr p hp).prime) h,
      fun h p hp => (Finset.dvd_prod_of_mem id hp).trans h⟩
  rw [hset, divisible_classes n m θ hq hdq]
  have hf := density_squarefree n m θ hs
  rw [Nat.primeFactors_prod hpr] at hf
  exact hf

section IdealPhi

variable {K : Type*} [Field K] [NumberField K]

noncomputable def excluded (I : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ I)]
    (P : Ideal (𝓞 K)) : Finset (𝓞 K ⧸ I) :=
  if h : I ≤ P then univ.filter fun x => Ideal.Quotient.factor h x = 0 else ∅

omit [NumberField K] in
theorem mem_excluded {I P : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ I)] (h : I ≤ P) (x : 𝓞 K) :
    Ideal.Quotient.mk I x ∈ excluded I P ↔ x ∈ P := by
  simp only [excluded, h, dite_true, mem_filter, mem_univ, true_and, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem]

theorem units_eq_excluding {I : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ I)] (hI : I ≠ ⊥) :
    univ.filter (fun x : 𝓞 K ⧸ I => IsUnit x) =
      (normalizedFactors I).toFinset.inf (fun P => (excluded I P)ᶜ) := by
  classical
  ext y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [mem_filter, mem_univ, true_and, mem_inf, mem_compl, Multiset.mem_toFinset,
    Ideal.mem_normalizedFactors_iff hI]
  constructor
  · rintro hu P ⟨hpr,hIP⟩ hpx
    have hne : P ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIP))
    let : P.IsMaximal := hpr.isMaximal hne
    have h0 : Ideal.Quotient.factor hIP (Ideal.Quotient.mk I x) = 0 := by
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact (mem_excluded hIP x).mp hpx
    exact (hu.map (Ideal.Quotient.factor hIP)).ne_zero h0
  · intro h
    by_contra hnu
    obtain ⟨P,hP,hx⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hnu)
    let : P.IsMaximal := hP
    let M := Ideal.comap (Ideal.Quotient.mk I) P
    have hIM : I ≤ M := by
      intro z hz
      exact Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm ▸ P.zero_mem)
    exact h M ⟨Ideal.comap_isPrime _ P,hIM⟩ ((mem_excluded hIM x).mpr (Ideal.mem_comap.mpr hx))

private theorem factor_ker_card {I J : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ I)] (h : I ≤ J) :
    (excluded I J).card * J.absNorm = I.absNorm := by
  let π := (Ideal.Quotient.factor h).toAddMonoidHom
  have hc : Nat.card π.ker = (excluded I J).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    simp only [excluded, h, dite_true, mem_filter, mem_univ, true_and, AddMonoidHom.mem_ker, π]
    rfl
  rw [← hc, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact AddSubgroup.card_ker_mul_card_of_surjective (f := π) (Ideal.Quotient.factor_surjective h)

private theorem excluded_inf_density {I : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ I)] (hI : I ≠ ⊥)
    (T : Finset (Ideal (𝓞 K))) (hT : T ⊆ (normalizedFactors I).toFinset) :
    ((T.inf (excluded I)).card : ℝ) / (I.absNorm:ℝ) = ∏ P ∈ T, 1 / (P.absNorm:ℝ) := by
  have hP (P : Ideal (𝓞 K)) (h : P ∈ T) :=
    (Ideal.mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp (hT h))
  have hmax (P : Ideal (𝓞 K)) (h : P ∈ T) : P.IsMaximal :=
    (hP P h).1.isMaximal fun he => hI (le_bot_iff.mp (he ▸ (hP P h).2))
  let J := ∏ P ∈ T, P
  have hJ : J = ⨅ P ∈ T, P := by
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro P hp Q hq hne
    let : P.IsMaximal := hmax P hp
    let : Q.IsMaximal := hmax Q hq
    exact Ideal.isCoprime_of_isMaximal hne
  have hIJ : I ≤ J := hJ ▸ le_iInf fun P => le_iInf fun h => (hP P h).2
  have hset : T.inf (excluded I) = excluded I J := by
    ext y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mem_inf, mem_excluded hIJ x, hJ]
    simp only [Ideal.mem_iInf]
    exact forall_congr' fun P => forall_congr' fun h => mem_excluded (hP P h).2 x
  have hi : (I.absNorm:ℝ) ≠ 0 := by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (J.absNorm:ℝ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (fun he => hI (le_bot_iff.mp (he ▸ hIJ)))
  rw [hset, prod_div_distrib, prod_const_one,
    show ∏ P ∈ T, (P.absNorm:ℝ) = (J.absNorm:ℝ) by simp [J, map_prod]]
  apply (div_eq_div_iff hi hj).mpr
  rw [one_mul]
  exact_mod_cast factor_ker_card hIJ

theorem ideal_unit_density {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (Nat.card (𝓞 K ⧸ I)ˣ : ℝ) / (I.absNorm : ℝ) =
      ∏ P ∈ (normalizedFactors I).toFinset, (1 - 1 / (P.absNorm:ℝ)) := by
  let := Ring.HasFiniteQuotients.finiteQuotient hI
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let e : (𝓞 K ⧸ I)ˣ ≃ {x : 𝓞 K ⧸ I // IsUnit x} :=
    ⟨fun u => ⟨u,u.isUnit⟩, fun x => x.property.unit, fun _ => by ext; rfl, fun _ => by ext; rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, units_eq_excluding hI]
  exact product_density _ _ (fun P : Ideal (𝓞 K) => 1 / (P.absNorm:ℝ)) _ (excluded_inf_density hI)

end IdealPhi

variable (K : Type*) [Field K] [NumberField K]

noncomputable def phi (q : ℕ) : ℕ := Nat.card (𝓞 K ⧸ (Ideal.span {(q : 𝓞 K)}))ˣ

private theorem factors_of_nat {q : ℕ} (hq : 0 < q) :
    (normalizedFactors (Ideal.span {(q : 𝓞 K)})).toFinset = q.primeFactors.biUnion (above K) := by
  have hi : Ideal.span {(q : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne')
  ext P
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hi, mem_biUnion]
  constructor
  · rintro ⟨hprime,hIP⟩
    let : P.IsPrime := hprime
    have hP : P ≠ ⊥ := fun he => hi (le_bot_iff.mp (he ▸ hIP))
    let : NeZero P := ⟨hP⟩
    have hmem : (q : 𝓞 K) ∈ P := hIP (Ideal.subset_span (Set.mem_singleton _))
    rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at hmem
    exact ⟨(P.under ℤ).absNorm, Nat.mem_primeFactors.mpr ⟨Nat.absNorm_under_prime P,hmem,hq.ne'⟩,
      (mem_above K).mpr ⟨hprime,Int.liesOver_span_absNorm P⟩⟩
  · rintro ⟨p,hp,hP⟩
    refine ⟨((mem_above K).mp hP).1, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)⟩
    change (q : 𝓞 K) ∈ P
    rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast, below_of_mem_above K hP]
    exact (Nat.mem_primeFactors.mp hp).2.1

theorem phi_density {q : ℕ} (hq : 0 < q) :
    (phi K q : ℝ) / (q:ℝ)^(Module.finrank ℚ K) =
      ∏ p ∈ q.primeFactors, primeIdealEulerFactor K p := by
  have hi : Ideal.span {(q : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne')
  have hd : Set.PairwiseDisjoint (q.primeFactors : Set ℕ) (above K) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro J hi hj
    exact hne ((below_of_mem_above K hi).symm.trans (below_of_mem_above K hj))
  have h := ideal_unit_density hi
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Nat.cast_pow,
    factors_of_nat K hq, Finset.prod_biUnion hd] at h
  simp only [phi, one_div, primeIdealEulerFactor_eq] at h ⊢
  exact h

theorem phi_density_pure {n θ q : ℕ} (hn : 0 < n) (hq : 0 < q) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    (phi K q : ℝ) / (q:ℝ)^n = ∏ p ∈ q.primeFactors, primeIdealEulerFactor K p := by
  have hr : Module.finrank ℚ K = n := e.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  rw [← hr]
  exact phi_density K hq

noncomputable def awayRatio (n θ m q : ℕ) : ℝ :=
  ∏' p, primeRatio (gridDensity n θ m) (gridDensity n θ n) (fun p => ¬p ∣ q) p

noncomputable def idealAwayRatio (n θ m q : ℕ) : ℝ :=
  ∏' p, if p ∈ q.primeFactors then 1 else factor K n θ m p

theorem idealAwayRatio_eq {n θ m q : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hq : 0 < q) (hd : n*θ ∣ q) :
    idealAwayRatio K n θ m q = awayRatio n θ m q := by
  apply tprod_congr
  intro p
  by_cases hp : p.Prime
  · by_cases hdiv : p ∣ q
    · have hmem := Nat.mem_primeFactors.mpr ⟨hp,hdiv,hq.ne'⟩
      simp only [primeRatio,hdiv,hmem,ite_true,not_true_eq_false,and_false,ite_false]
    · have hmem : p ∉ q.primeFactors := fun h => hdiv (Nat.mem_primeFactors.mp h).2.1
      have hgood : ¬p ∣ n*θ := fun h => hdiv (h.trans hd)
      simp only [primeRatio,factor,hmem,hp,hdiv,not_false_eq_true,and_self,
        ite_false,ite_true,full_factor_away hn hθ e hp hgood]
  · have hmem : p ∉ q.primeFactors := fun h => hp (Nat.mem_primeFactors.mp h).1
    simp only [primeRatio,factor,hmem,hp,false_and,ite_false]

theorem combine_modulus_factors {n θ m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (q : ℕ) :
    ((∏ p ∈ q.primeFactors, (1 - gridDensity n θ m p)) /
      (∏ p ∈ q.primeFactors, primeIdealEulerFactor K p)) * idealAwayRatio K n θ m q =
      singularRatio K n θ m := by
  have hθpos : 0 < θ := by
    obtain ⟨p,_,_,hnd⟩ := hθ
    exact Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero _))
  have hprod := (singular_ratio_convergence K hn hm hmn hθpos hθ e).2.1
  let F := fun p => if p ∈ q.primeFactors then (1:ℝ) else factor K n θ m p
  have hp (p : ℕ) : 0 < factor K n θ m p := factor_pos K (by omega) (by omega) hmn p
  have h := hprod.congr_cofinite₀ (g := F) (s := q.primeFactors)
    (fun p _ => (hp p).ne') (fun p h => (ite_eq_right h).symm)
  have hf : ∏ p ∈ q.primeFactors, F p = 1 :=
    Finset.prod_eq_one fun p he => ite_eq_left he
  rw [hf] at h
  have hw : idealAwayRatio K n θ m q = _ := h.tprod_eq
  rw [← Finset.prod_div_distrib]
  have hsame : (∏ p ∈ q.primeFactors, (1 - gridDensity n θ m p) / primeIdealEulerFactor K p) =
      ∏ p ∈ q.primeFactors, factor K n θ m p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (ite_eq_left (Nat.mem_primeFactors.mp hp).1).symm
  rw [hsame, hw, mul_left_comm, mul_one_div, div_self (prod_pos (fun p _ => hp p)).ne', mul_one]

theorem ideal_modulus_main_term {n θ m q : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hq : 0 < q) :
    (q:ℝ)^n / (dedekindZeta_residue K * phi K q) * idealAwayRatio K n θ m q *
      (((goodClasses n m θ q).card : ℝ) / (q:ℝ)^m) =
        singularRatio K n θ m / dedekindZeta_residue K := by
  rw [← combine_modulus_factors K hn hm hmn hθ e q,
      ← phi_density_pure K (by omega) hq e, ← goodClasses_density n m θ hq]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem modulus_main_term {n θ m q : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hq : 0 < q) (hd : n*θ ∣ q) :
    (q:ℝ)^n / (dedekindZeta_residue K * phi K q) * awayRatio n θ m q *
      (((goodClasses n m θ q).card : ℝ) / (q:ℝ)^m) =
        singularRatio K n θ m / dedekindZeta_residue K := by
  rw [← idealAwayRatio_eq K (by omega) hθ e hq hd]
  exact ideal_modulus_main_term K hn hm hmn hθ e hq

theorem frozen_aggregate_main_term {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField (show 0 < n by omega) hθ
    letI := radical_number_field (show 0 < n by omega) hθ
    let L := RadicalAlgebra n θ
    let c := singularRatio L n θ (n-k) / dedekindZeta_residue L / n
    0 < c ∧ ∀ q : ℕ, 0 < q →
      ∑ _a ∈ goodClasses n (n-k) θ q,
          (q:ℝ)^n / (dedekindZeta_residue L * phi L q) *
          idealAwayRatio L n θ (n-k) q / ((q:ℝ)^(n-k) * n) = c := by
  let hn' : 0 < n := by omega
  let := radicalField hn' hθ
  let := radical_number_field hn' hθ
  let L := RadicalAlgebra n θ
  let e : RationalOrder n θ ≃ₐ[ℚ] L := AlgEquiv.refl
  have hc := (frozen_singular_series hk hn hθ2 hθ).2.2.1
  refine ⟨div_pos hc (by exact_mod_cast hn'), ?_⟩
  intro q hq
  have heq := ideal_modulus_main_term L (by omega) (by omega) (Nat.sub_le n k) hθ e hq
  refine Eq.trans ?_ (congrArg (fun x : ℝ => x / n) heq)
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end MaynardModulusMain
