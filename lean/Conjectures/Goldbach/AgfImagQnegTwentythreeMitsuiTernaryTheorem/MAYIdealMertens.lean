import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardPrimeSupport

open NumberField Finset UniqueFactorizationMonoid

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def rationalPrimes (X : ℕ) : Finset ℕ := (Icc 2 X).filter Nat.Prime

def above (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).toFinset

theorem mem_above {p : ℕ} {J : Ideal (𝓞 K)} :
    J ∈ above K p ↔ J ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
  Set.Finite.mem_toFinset _

def primeUnion (X : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (rationalPrimes X).biUnion (above K)

theorem below_of_mem_above {J : Ideal (𝓞 K)} {p : ℕ} (h : J ∈ above K p) :
    (J.under ℤ).absNorm = p := by
  have hlie := ((mem_above K).mp h).2
  rw [← hlie.over, Ideal.absNorm_span_natCast]
  simp

theorem mem_primeUnion_properties {X : ℕ} {J : Ideal (𝓞 K)} (hJ : J ∈ primeUnion K X) :
    J ≠ ⊥ ∧ J.IsPrime := by
  classical
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hJ
  have hpr := (mem_filter.mp hp).2
  have hmem := (mem_above K).mp h
  refine ⟨Ideal.ne_bot_of_mem_primesOver ?_ hmem, hmem.1⟩
  exact Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hpr.ne_zero)

theorem primeUnion_norm_ge_two {X : ℕ} {J : Ideal (𝓞 K)} (hJ : J ∈ primeUnion K X) :
    2 ≤ J.absNorm := by
  obtain ⟨h0,hp⟩ := mem_primeUnion_properties K hJ
  have hnz : J.absNorm ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hn1 : J.absNorm ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem unique_rational_prime_below {X : ℕ} {J : Ideal (𝓞 K)} (h0 : J ≠ ⊥)
    (hp : J.IsPrime) (hX : J.absNorm ≤ X) :
    ∃! p : ℕ, p ∈ rationalPrimes X ∧ J ∈ above K p := by
  classical
  let p := (J.under ℤ).absNorm
  let : NeZero J := ⟨h0⟩
  have hpr : p.Prime := Nat.absNorm_under_prime J
  have habs : 0 < J.absNorm := Nat.pos_of_ne_zero (fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h))
  have hle : p ≤ X := (Nat.le_of_dvd habs (Int.absNorm_under_dvd_absNorm J)).trans hX
  refine ⟨p, ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩,
    (mem_above K).mpr ⟨hp, Int.liesOver_span_absNorm J⟩⟩, ?_⟩
  intro q hq
  exact (below_of_mem_above K hq.2).symm

theorem heightOne_mem_primeUnion {X : ℕ} (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hX : P.asIdeal.absNorm ≤ X) : P.asIdeal ∈ primeUnion K X := by
  classical
  obtain ⟨p, hp, _⟩ := unique_rational_prime_below K P.ne_bot P.isPrime hX
  exact mem_biUnion.mpr ⟨p, hp⟩

theorem factor_norm_le {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ∈ normalizedFactors I) :
    J.absNorm ≤ I.absNorm := by
  have hpos : 0 < I.absNorm := Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))
  exact Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.mem_normalizedFactors_iff hI).mp hJ).2)

theorem factor_mem_union {X : ℕ} {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hX : I.absNorm ≤ X)
    (hJ : J ∈ normalizedFactors I) : J ∈ primeUnion K X := by
  classical
  obtain ⟨hj,hIJ⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hJ
  have h0 : J ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIJ))
  obtain ⟨p,hp,_⟩ := unique_rational_prime_below K h0 hj ((factor_norm_le K hI hJ).trans hX)
  exact mem_biUnion.mpr ⟨p, hp⟩

theorem pairwise_disjoint_above (X : ℕ) : Set.PairwiseDisjoint ((rationalPrimes X : Finset ℕ) : Set ℕ) (above K) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro J hi hj
  exact hij ((below_of_mem_above K hi).symm.trans (below_of_mem_above K hj))

theorem prod_primeUnion {M : Type*} [CommMonoid M] (X : ℕ) (f : Ideal (𝓞 K) → M) :
    ∏ J ∈ primeUnion K X, f J = ∏ p ∈ rationalPrimes X, ∏ J ∈ above K p, f J := by
  classical
  exact Finset.prod_biUnion (pairwise_disjoint_above K X)

theorem prod_above {M : Type*} [CommMonoid M] (p : ℕ)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] (f : Ideal (𝓞 K) → M) :
    ∏ J ∈ above K p, f J = ∏ J : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), f J.val := by
  classical
  rw [← Finset.prod_coe_sort]
  apply Fintype.prod_equiv (Equiv.subtypeEquivRight fun J => mem_above K) _ _
  exact fun _ => rfl

end
end MaynardPrimeSupport

namespace MaynardIdealEuler

open Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem nonzero_ideal {I : (Ideal (𝓞 K))⁰} : (I : Ideal (𝓞 K)) ≠ 0 :=
  (mem_nonZeroDivisors_iff_ne_zero.mp I.property)

private theorem prime_norm_gt_one {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥ ∧ J.IsPrime) :
    1 < J.absNorm := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  exact ⟨fun hz => hJ.1 (Ideal.absNorm_eq_zero_iff.mp hz),
    fun ho => hJ.2.ne_top (Ideal.absNorm_eq_one_iff.mp ho)⟩

theorem ideal_sum_le_product (A : Finset (Ideal (𝓞 K))⁰) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ J ∈ P, J ≠ ⊥ ∧ J.IsPrime)
    (hs : ∀ I ∈ A, ∀ J ∈ normalizedFactors (I : Ideal (𝓞 K)), J ∈ P) :
    ∑ I ∈ A, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ ≤
      ∏ J ∈ P, (1 - (J.absNorm : ℝ)⁻¹)⁻¹ := by
  classical
  let f := fun I : (Ideal (𝓞 K))⁰ => normalizedFactors (I : Ideal (𝓞 K))
  let N := A.sup (fun I => (f I).card)
  let E := fun (I : (Ideal (𝓞 K))⁰) (J : ↥P) => (f I).count J.1
  let window := Fintype.piFinset (fun _ : ↥P => range (N+1))
  let r := fun J : ↥P => ((J.1.absNorm : ℝ)⁻¹ : ℝ)
  let W := fun v : ↥P → ℕ => ∏ J : ↥P, r J ^ v J
  have hprod (I : (Ideal (𝓞 K))⁰) : (f I).prod = (I : Ideal (𝓞 K)) :=
    associated_iff_eq.mp (prod_normalizedFactors (nonzero_ideal (I := I)))
  have hinj : Set.InjOn E ↑A := by
    intro a ha b hb hab
    apply Subtype.ext
    rw [← hprod a, ← hprod b]
    congr 1
    apply Multiset.ext.mpr
    intro J
    by_cases hJ : J ∈ P
    · exact congrFun hab ⟨J,hJ⟩
    · exact (Multiset.count_eq_zero_of_notMem (fun haJ => hJ (hs a ha J haJ))).trans
        (Multiset.count_eq_zero_of_notMem (fun hbJ => hJ (hs b hb J hbJ))).symm
  have hwindow : A.image E ⊆ window := by
    intro v hv
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro J
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Multiset.count_le_card J.1 (f I)).trans (le_sup (f := fun i => (f i).card) hi))
  have heq (I : (Ideal (𝓞 K))⁰) (hI : I ∈ A) : W (E I) = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ := by
    have hsub : (f I).toFinset ⊆ P := fun J hJ => hs I hI J (Multiset.mem_toFinset.mp hJ)
    have hh := (prod_multiset_count_of_subset (f I) P hsub).symm.trans (hprod I)
    let φ : Ideal (𝓞 K) →* ℝ := invMonoidHom.comp ((Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom)
    have hφ := congrArg φ hh
    rw [map_prod] at hφ
    simp only [map_pow] at hφ
    calc
      W (E I) = ∏ J ∈ P, φ J ^ (f I).count J := by
        change (∏ J : ↥P, φ J.1 ^ (f I).count J.1) = _
        rw [Finset.univ_eq_attach]
        exact Finset.prod_attach P (fun j => φ j ^ (f I).count j)
      _ = _ := hφ
  have hr (J : ↥P) : 0 ≤ r J := by dsimp [r]; positivity
  have hrlt (J : ↥P) : r J < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast prime_norm_gt_one (hP J.1 J.2))
  calc
    _ ≤ ∑ v ∈ window, W v := Finset.sum_le_sum_of_injOn E hinj hwindow
      (fun I hI => (heq I hI).ge) (fun v _ _ => Finset.prod_nonneg fun J _ => pow_nonneg (hr J) _)
    _ = ∏ J : ↥P, ∑ k ∈ range (N+1), r J ^ k := sum_prod_piFinset _ _
    _ ≤ ∏ J : ↥P, (1-r J)⁻¹ := by
      apply Finset.prod_le_prod₀ (fun J _ => Finset.sum_nonneg fun _ _ => pow_nonneg (hr J) _)
      intro J _
      exact ((summable_geometric_of_lt_one (hr J) (hrlt J)).sum_le_tsum _
        (fun _ _ => pow_nonneg (hr J) _)).trans_eq (tsum_geometric_of_lt_one (hr J) (hrlt J))
    _ = _ := by
      dsimp only [r]
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach P (fun j => (1 - (j.absNorm : ℝ)⁻¹)⁻¹)

variable (K)

noncomputable def above (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p:ℤ)})).toFinset

noncomputable def primesAbove (X : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical exact ((Icc 2 X).filter Nat.Prime).biUnion (above K)

theorem mem_above {p : ℕ} {J : Ideal (𝓞 K)} : J ∈ above K p ↔ J ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) :=
  Set.Finite.mem_toFinset _

theorem prime_of_mem_primesAbove {X : ℕ} {J : Ideal (𝓞 K)} (hJ : J ∈ primesAbove K X) :
    J ≠ ⊥ ∧ J.IsPrime := by
  classical
  obtain ⟨p,hp,hP⟩ := mem_biUnion.mp hJ
  have hp' := (mem_filter.mp hp).2
  have hz : Ideal.span {(p:ℤ)} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] using hp'.ne_zero
  have hmem := (mem_above K).mp hP
  exact ⟨Ideal.ne_bot_of_mem_primesOver hz hmem, hmem.1⟩

theorem mem_primesAbove_of_factor {X : ℕ} {I : (Ideal (𝓞 K))⁰}
    (hI : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X) {J : Ideal (𝓞 K)}
    (hJ : J ∈ normalizedFactors (I : Ideal (𝓞 K))) : J ∈ primesAbove K X := by
  classical
  obtain ⟨hp,hd⟩ := (mem_normalizedFactors_iff (nonzero_ideal (I := I))).mp hJ
  let _ : J.IsPrime := Ideal.isPrime_of_prime hp
  let _ : NeZero J := ⟨hp.ne_zero⟩
  let p := (J.under ℤ).absNorm
  have hp' : p.Prime := Nat.absNorm_under_prime J
  let _ : J.LiesOver (Ideal.span {(p:ℤ)}) := Int.liesOver_span_absNorm J
  have hpJ : p ≤ J.absNorm := (Nat.le_self_pow (J.inertiaDeg_pos ℤ).ne' p).trans_eq (Ideal.pow_inertiaDeg p J)
  have hJX : J.absNorm ≤ X := (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)).trans hI
  apply mem_biUnion.mpr
  exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hpJ.trans hJX⟩,hp'⟩,
    (mem_above K).mpr ⟨inferInstance, inferInstance⟩⟩

theorem bounded_sum_le_product (X : ℕ) (A : Finset (Ideal (𝓞 K))⁰)
    (hA : ∀ I ∈ A, Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X) :
    ∑ I ∈ A, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ ≤
      ∏ J ∈ primesAbove K X, (1 - (J.absNorm : ℝ)⁻¹)⁻¹ :=
  ideal_sum_le_product A _ (fun _ hj => prime_of_mem_primesAbove K hj)
    (fun I hi _ hj => mem_primesAbove_of_factor K (hA I hi) hj)

end MaynardIdealEuler

namespace MaynardIdealMertens

open NumberField Filter Finset
open scoped nonZeroDivisors Topology

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def boundedIdeals (N : ℕ) : Finset (Ideal (𝓞 K))⁰ :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ N).toFinset

theorem mem_boundedIdeals {N : ℕ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ boundedIdeals K N ↔ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N :=
  Set.Finite.mem_toFinset _

def idealHarmonic (N : ℕ) : ℝ :=
  ∑ I ∈ boundedIdeals K N, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹

theorem idealHarmonic_mono : Monotone (idealHarmonic K) := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro I hI; exact (mem_boundedIdeals K).mpr (((mem_boundedIdeals K).mp hI).trans hab)
  · intro I _ _; positivity

private theorem density : Tendsto (fun N : ℕ => ((boundedIdeals K N).card : ℝ) / N)
    atTop (𝓝 (dedekindZeta_residue K)) := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro N
  dsimp only [Function.comp_apply]
  congr 2
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivProp
  funext I
  apply propext
  simpa only [Nat.cast_le] using (mem_boundedIdeals (K := K) (I := I) (N := N)).symm

private theorem count_bounds : ∃ B : ℕ, 1 ≤ B ∧ ∀ N ≥ B,
    (3 / 4 : ℝ) * dedekindZeta_residue K * N ≤ (boundedIdeals K N).card ∧
    ((boundedIdeals K N).card : ℝ) ≤ (5 / 4 : ℝ) * dedekindZeta_residue K * N := by
  have hc := dedekindZeta_residue_pos K
  have hd := tendsto_order.mp (density K)
  have he : ∀ᶠ N : ℕ in atTop,
      (3 / 4 : ℝ) * dedekindZeta_residue K * N ≤ (boundedIdeals K N).card ∧
      ((boundedIdeals K N).card : ℝ) ≤ (5 / 4 : ℝ) * dedekindZeta_residue K * N := by
    filter_upwards [hd.1 (3/4 * dedekindZeta_residue K) (by linarith),
      hd.2 (5/4 * dedekindZeta_residue K) (by linarith), eventually_ge_atTop (1 : ℕ)] with N hlo hhi hN
    have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
    exact ⟨((lt_div_iff₀ hpos).mp hlo).le, ((div_lt_iff₀ hpos).mp hhi).le⟩
  obtain ⟨B, hB⟩ := eventually_atTop.mp he
  exact ⟨max 1 B, le_max_left _ _, fun N hN => hB N ((le_max_right _ _).trans hN)⟩

private theorem doubling {N : ℕ} (hN : 0 < N)
    (hlo : (3 / 4 : ℝ) * dedekindZeta_residue K * ((2*N : ℕ) : ℝ) ≤ (boundedIdeals K (2*N)).card)
    (hhi : ((boundedIdeals K N).card : ℝ) ≤ (5 / 4 : ℝ) * dedekindZeta_residue K * N) :
    idealHarmonic K N + dedekindZeta_residue K / 8 ≤ idealHarmonic K (2*N) := by
  classical
  let A := boundedIdeals K N
  let D := boundedIdeals K (2*N)
  have hs : A ⊆ D := by
    intro I hI
    exact (mem_boundedIdeals K).mpr (((mem_boundedIdeals K).mp hI).trans (by omega))
  have hv : ((D \ A).card : ℝ) = (D.card : ℝ) - A.card := by
    rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  have ha : dedekindZeta_residue K / 4 * (N : ℝ) ≤ ((D \ A).card : ℝ) := by
    rw [hv]
    change _ ≤ ((D.card : ℕ) : ℝ) at hlo
    change (A.card : ℝ) ≤ _ at hhi
    push_cast at hlo
    linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ idealHarmonic K N + (((D \ A).card : ℝ) * (2 * (N : ℝ))⁻¹) := by
      apply add_le_add_right
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
      linarith
    _ = idealHarmonic K N + ∑ _I ∈ D \ A, (2 * (N : ℝ))⁻¹ := by simp
    _ ≤ idealHarmonic K N + ∑ I ∈ D \ A, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ := by
      apply add_le_add_right
      apply sum_le_sum
      intro I hI
      apply inv_anti₀ (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I)
      exact_mod_cast (mem_boundedIdeals K).mp ((mem_sdiff.mp hI).1)
    _ = _ := by rw [add_comm]; exact sum_sdiff hs

theorem idealHarmonic_log_lower : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * Real.log (X : ℝ) ≤ idealHarmonic K X := by
  obtain ⟨B, hB₁, hB⟩ := count_bounds K
  let a := dedekindZeta_residue K / 8
  have ha : 0 < a := div_pos (dedekindZeta_residue_pos K) (by norm_num)
  have hpow (j : ℕ) : a * j ≤ idealHarmonic K (2 ^ (B+j)) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero]; exact sum_nonneg (fun I _ => by positivity)
    | succ j ih =>
      let N := 2 ^ (B+j)
      have hN : B ≤ N := by
        apply (Nat.lt_two_pow_self (n := B)).le.trans
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep := doubling K (N := N) (by positivity)
        (hB (2*N) (by omega)).1 (hB N hN).2
      rw [Nat.cast_succ, mul_add, mul_one, ← Nat.add_assoc, pow_succ, mul_comm (2 ^ (B+j)) 2]
      exact (add_le_add_left ih a).trans hstep
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a / (2 * Real.log 2), by positivity, 2 ^ (2*B+1), fun X hX => ?_⟩
  have hx : 0 < X := (by positivity : 0 < 2 ^ (2*B+1)).trans_le hX
  let j := Nat.log 2 X
  have hj : 2*B+1 ≤ j := (Nat.le_log_iff_pow_le (by decide) hx.ne').mpr hX
  have hN := Nat.pow_log_le_self 2 hx.ne'
  have hj' : 2 ^ (B+(j-B)) ≤ X := by
    rw [show B+(j-B)=j by omega]
    exact hN
  have hleft := (hpow (j-B)).trans (idealHarmonic_mono K hj')
  have hlog : Real.log (X : ℝ) ≤ ((j+1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast hx)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hlen : ((j+1 : ℕ) : ℝ) ≤ 2 * ((j-B : ℕ) : ℝ) := by
    exact_mod_cast (show j+1 ≤ 2*(j-B) by omega)
  apply le_trans _ hleft
  calc
    _ ≤ (a / (2 * Real.log 2)) * (((j+1 : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (a / 2) * ((j+1 : ℕ) : ℝ) := by field_simp [hlog2.ne']
    _ ≤ a * ((j-B : ℕ) : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hlen ha.le]

theorem idealHarmonic_log_lower_real : ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
    ∀ x ≥ x₀, c * Real.log x ≤ idealHarmonic K ⌊x⌋₊ := by
  obtain ⟨c, hc, B, hB⟩ := idealHarmonic_log_lower K
  refine ⟨c / 2, by positivity, max 2 (B : ℝ), le_max_left _ _, fun x hx => ?_⟩
  let N := ⌊x⌋₊
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hN : B ≤ N := Nat.le_floor ((le_max_right _ _).trans hx)
  have hN₂ : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx₂)
  have hN₂r : 2 ≤ (N : ℝ) := by exact_mod_cast hN₂
  have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxs : x ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ)-2)]
  have hlog := Real.log_le_log (by linarith : 0 < x) hxs
  rw [Real.log_pow] at hlog
  norm_num at hlog
  apply le_trans _ (hB N hN)
  linarith [mul_le_mul_of_nonneg_left hlog hc.le]

theorem product_le_inv_log {ι : Type*} {S : Finset ι} {f : ι → ℝ} {c x : ℝ}
    (hc : 0 < c) (hx : 1 < x) (hf : ∀ i ∈ S, 0 < f i)
    (h : c * Real.log x ≤ ∏ i ∈ S, (f i)⁻¹) :
    (∏ i ∈ S, f i) ≤ c⁻¹ / Real.log x := by
  have hprod : 0 < ∏ i ∈ S, f i := Finset.prod_pos hf
  have hlog := Real.log_pos hx
  rw [Finset.prod_inv_distrib] at h
  have hb : c * Real.log x ≤ 1 / (∏ i ∈ S, f i) := by simpa only [one_div] using h
  have hm := (le_div_iff₀ hprod).mp hb
  apply (le_div_iff₀ hlog).mpr
  rw [← one_div]
  apply (le_div_iff₀ hc).mpr
  linarith only [hm]

private theorem idealFactor_pos {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥ ∧ J.IsPrime) :
    0 < 1 - (J.absNorm : ℝ)⁻¹ := by
  have h₀ : 0 < J.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors
    (⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ.1⟩ : (Ideal (𝓞 K))⁰)
  have h₁ : J.absNorm ≠ 1 := fun he => hJ.2.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hr : 1 < (J.absNorm : ℝ) := by exact_mod_cast (show 1 < J.absNorm by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)

theorem product_bound_of_cover (P : ℕ → Finset (Ideal (𝓞 K)))
    (hp : ∀ N J, J ∈ P N → J ≠ ⊥ ∧ J.IsPrime)
    (he : ∀ N : ℕ, idealHarmonic K N ≤ ∏ J ∈ P N, (1 - (J.absNorm : ℝ)⁻¹)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      (∏ J ∈ P ⌊x⌋₊, (1 - (J.absNorm : ℝ)⁻¹)) ≤ C / Real.log x := by
  obtain ⟨c, hc, x₀, hx₀, hh⟩ := idealHarmonic_log_lower_real K
  refine ⟨c⁻¹, inv_pos.mpr hc, x₀, hx₀, fun x hx => ?_⟩
  apply product_le_inv_log hc (by linarith : 1 < x)
  · intro J hJ
    exact idealFactor_pos K (hp _ J hJ)
  · exact (hh x hx).trans (he _)

open MaynardPrimeSupport

def boundedNormPrimes (N : ℕ) : Finset (Ideal (𝓞 K)) :=
  (primeUnion K N).filter (fun J => J.absNorm ≤ N)

theorem mem_boundedNormPrimes {N : ℕ} {J : Ideal (𝓞 K)} : J ∈ boundedNormPrimes K N ↔
    J ≠ ⊥ ∧ J.IsPrime ∧ J.absNorm ≤ N := by
  classical
  constructor
  · intro h
    obtain ⟨hm, hn⟩ := mem_filter.mp h
    obtain ⟨hz, hp⟩ := mem_primeUnion_properties K hm
    exact ⟨hz, hp, hn⟩
  · rintro ⟨hz, hp, hn⟩
    obtain ⟨p, hmm, _⟩ := unique_rational_prime_below K hz hp hn
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hmm⟩, hn⟩

private theorem factor_mem_norm_window {N : ℕ} (I : (Ideal (𝓞 K))⁰) (hI : I ∈ boundedIdeals K N)
    (J : Ideal (𝓞 K)) (hJ : J ∈ UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))) :
    J ∈ boundedNormPrimes K N := by
  classical
  have hi : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hiN := (mem_boundedIdeals K).mp hI
  exact mem_filter.mpr ⟨factor_mem_union K hi hiN hJ, (factor_norm_le K hi hJ).trans hiN⟩

theorem norm_prime_euler_bound_real : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    (∏ J ∈ boundedNormPrimes K ⌊x⌋₊, (1 - (J.absNorm : ℝ)⁻¹)) ≤ C / Real.log x := by
  apply product_bound_of_cover
  · intro N J hJ
    obtain ⟨hz, hp, _⟩ := (mem_boundedNormPrimes K).mp hJ
    exact ⟨hz, hp⟩
  · intro N
    apply MaynardIdealEuler.ideal_sum_le_product
    · intro J hj
      obtain ⟨hz, hp, _⟩ := (mem_boundedNormPrimes K).mp hj
      exact ⟨hz, hp⟩
    · exact factor_mem_norm_window K

noncomputable def primeIdealEulerFactor (p : ℕ) : ℝ := by
  classical
  letI := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).fintype
  exact ∏ J : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (1 - 1 / (J.val.absNorm : ℝ))

theorem primeIdealEulerFactor_eq (p : ℕ) : primeIdealEulerFactor K p =
    ∏ J ∈ above K p, (1 - (J.absNorm : ℝ)⁻¹) := by
  classical
  let := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).fintype
  simpa only [primeIdealEulerFactor, one_div] using
    (prod_above K p (fun J => 1 - (J.absNorm : ℝ)⁻¹)).symm

theorem primeIdealEulerFactor_eq_prod (p : ℕ) [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    primeIdealEulerFactor K p = ∏ J : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (1 - 1 / (J.val.absNorm : ℝ)) := by
  rw [primeIdealEulerFactor_eq]
  simpa only [one_div] using prod_above K p (fun J => 1 - (J.absNorm : ℝ)⁻¹)

theorem rational_prime_euler_bound_real : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    (∏ p ∈ rationalPrimes ⌊x⌋₊, primeIdealEulerFactor K p) ≤ C / Real.log x := by
  have he (N : ℕ) : idealHarmonic K N ≤ ∏ J ∈ primeUnion K N, (1 - (J.absNorm : ℝ)⁻¹)⁻¹ := by
    apply MaynardIdealEuler.ideal_sum_le_product
    · intro J hj; exact mem_primeUnion_properties K hj
    · intro I hI J hJ
      exact factor_mem_union K (mem_nonZeroDivisors_iff_ne_zero.mp I.property) ((mem_boundedIdeals K).mp hI) hJ
  obtain ⟨C, hC, x₀, hx₀, hX⟩ := product_bound_of_cover K (primeUnion K)
    (fun _ _ hj => mem_primeUnion_properties K hj) he
  refine ⟨C, hC, x₀, hx₀, fun x hx => ?_⟩
  simpa only [prod_primeUnion, primeIdealEulerFactor_eq] using hX x hx

theorem rational_prime_euler_bound : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∏ p ∈ rationalPrimes X, primeIdealEulerFactor K p) ≤ C / Real.log (X : ℝ) := by
  obtain ⟨C, hC, x₀, _, hX⟩ := rational_prime_euler_bound_real K
  refine ⟨C, hC, ⌈x₀⌉₊, fun X hx => ?_⟩
  have ht : x₀ ≤ (X : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast hx)
  simpa only [Nat.floor_natCast] using hX (X : ℝ) ht

end
end MaynardIdealMertens
