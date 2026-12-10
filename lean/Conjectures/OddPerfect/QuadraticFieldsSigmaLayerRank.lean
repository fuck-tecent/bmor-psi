import Mathlib

namespace QuadraticFieldsSigmaLayerRankAux

private lemma sum_range_mul_geom (r j m : ℕ) :
    (∑ t ∈ Finset.range (j * m), r ^ t) =
      (∑ t ∈ Finset.range j, r ^ t) * (∑ s ∈ Finset.range m, r ^ (j * s)) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add, mul_comm]

private lemma sigma_prime_pow_eq {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (r ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), r ^ i := by
  have hdiv : (r ^ e).divisors = (Finset.range (e + 1)).image (fun i => r ^ i) := by
    ext d
    simp only [Nat.mem_divisors_prime_pow hr, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
  rw [hdiv, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => rfl
  · intro i _ j _ hij
    exact Nat.pow_right_injective hr.two_le hij

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma prime_dvd_finset_prod {α : Type*} {q : ℕ} (hq : q.Prime)
    {S : Finset α} {g : α → ℕ} (hd : q ∣ ∏ i ∈ S, g i) : ∃ i ∈ S, q ∣ g i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact False.elim (hq.not_dvd_one hd)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma factorization_finset_prod {α : Type*} (S : Finset α) (g : α → ℕ)
    (hne : ∀ i ∈ S, g i ≠ 0) (q : ℕ) :
    (∏ i ∈ S, g i).factorization q = ∑ i ∈ S, (g i).factorization q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : g a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hps0 : (∏ i ∈ s, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Nat.factorization_mul ha0 hps0, Finsupp.add_apply, ih hs0]

private lemma isSquare_of_even_factorization {M : ℕ} (hM : M ≠ 0)
    (heven : ∀ q ∈ M.primeFactors, 2 ∣ M.factorization q) : IsSquare M := by
  let s : ℕ := ∏ q ∈ M.primeFactors, q ^ (M.factorization q / 2)
  refine ⟨s, ?_⟩
  symm
  calc s * s = s ^ 2 := (sq s).symm
    _ = ∏ q ∈ M.primeFactors, (q ^ (M.factorization q / 2)) ^ 2 := by
        dsimp only [s]
        rw [Finset.prod_pow]
    _ = ∏ q ∈ M.primeFactors, q ^ (M.factorization q) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [← pow_mul]
        congr 1
        obtain ⟨k, hk⟩ := heven q hq
        omega
    _ = M := (Nat.prod_primeFactors_pow_factorization hM).symm

end QuadraticFieldsSigmaLayerRankAux

open QuadraticFieldsSigmaLayerRankAux

theorem Conjectures.OddPerfect.QuadraticFieldsSigmaLayerRank : (
by
  classical
  exact
    let value := fun (i : ℕ × ℕ) => (i.1 ^ (i.2-1)).divisors.sum id
    ∀ N : ℕ, Odd N → N.Perfect →
      ∀ I : Finset (ℕ × ℕ),
        (∀ i ∈ I, i.1 ∈ N.primeFactors ∧ 1 < i.2 ∧ i.2 ∣ N.factorization i.1 + 1) →
        (∀ i ∈ I, value i ∣ 2*N) ∧
        ((∀ J : Finset (ℕ × ℕ), J ⊆ I → J.Nonempty →
          ¬ IsSquare (∏ i ∈ J, value i)) → I.card ≤ (2*N).primeFactors.card)
) := by
  classical
  intro value N _hOdd hPerf I hI
  have hN_pos : 0 < N := hPerf.2
  have hN_ne0 : N ≠ 0 := hN_pos.ne'
  have h2N_ne0 : 2 * N ≠ 0 := by omega
  have hsig_N : ArithmeticFunction.sigma 1 N = 2 * N := by
    rw [ArithmeticFunction.sigma_apply]
    simpa using (Nat.perfect_iff_sum_divisors_eq_two_mul hN_pos).mp hPerf
  have hdvd_all : ∀ i ∈ I, value i ∣ 2 * N := by
    intro i hi
    obtain ⟨hr, hj1, hjdvd⟩ := hI i hi
    have hr_prime : i.1.Prime := Nat.prime_of_mem_primeFactors hr
    set e : ℕ := N.factorization i.1
    have hre_dvd : i.1 ^ e ∣ N := Nat.ordProj_dvd N i.1
    set m : ℕ := N / i.1 ^ e
    have hN_eq : i.1 ^ e * m = N := Nat.mul_div_cancel' hre_dvd
    have hr_not_dvd_m : ¬ i.1 ∣ m := by
      intro hrm
      have hre1_dvd : i.1 ^ (e + 1) ∣ N := by
        rw [pow_succ, ← hN_eq]
        exact mul_dvd_mul_left (i.1 ^ e) hrm
      have hle : e + 1 ≤ N.factorization i.1 :=
        (hr_prime.pow_dvd_iff_le_factorization hN_ne0).mp hre1_dvd
      omega
    have hcop : (i.1 ^ e).Coprime m :=
      (hr_prime.coprime_iff_not_dvd.mpr hr_not_dvd_m).pow_left e
    have hsig_re_dvd : (i.1 ^ e).divisors.sum id ∣ 2 * N := by
      have h1 : ArithmeticFunction.sigma 1 (i.1 ^ e) ∣ 2 * N := by
        rw [← hsig_N, ← hN_eq,
          (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
        exact dvd_mul_right _ _
      simpa [ArithmeticFunction.sigma_apply] using h1
    have hval_eq : value i = ∑ t ∈ Finset.range i.2, i.1 ^ t := by
      dsimp only [value]
      rw [sigma_prime_pow_eq hr_prime (i.2 - 1), Nat.sub_add_cancel (by omega)]
    have hsig_re_eq : (i.1 ^ e).divisors.sum id = ∑ t ∈ Finset.range (e + 1), i.1 ^ t :=
      sigma_prime_pow_eq hr_prime e
    obtain ⟨q, hq⟩ := hjdvd
    have hval_dvd_re : value i ∣ (i.1 ^ e).divisors.sum id := by
      rw [hval_eq, hsig_re_eq, hq, sum_range_mul_geom]
      exact dvd_mul_right _ _
    exact hval_dvd_re.trans hsig_re_dvd
  refine ⟨hdvd_all, ?_⟩
  intro hNoSq
  by_contra hgt
  have hlt : (2 * N).primeFactors.card < I.card := by omega
  let P := (2 * N).primeFactors
  let f : Finset (ℕ × ℕ) → (P → ZMod 2) :=
    fun J p => ∑ i ∈ J, ((value i).factorization p.1 : ZMod 2)
  have hcard_lt : (Finset.univ : Finset (P → ZMod 2)).card < I.powerset.card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_coe, Finset.card_powerset]
    exact Nat.pow_lt_pow_right (by decide) hlt
  obtain ⟨J1, hJ1_mem, J2, hJ2_mem, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun _ _ => Finset.mem_univ _)
  have hJ1_sub : J1 ⊆ I := Finset.mem_powerset.mp hJ1_mem
  have hJ2_sub : J2 ⊆ I := Finset.mem_powerset.mp hJ2_mem
  let J : Finset (ℕ × ℕ) := (J1 \ J2) ∪ (J2 \ J1)
  have hJ_sub : J ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hJ1_sub (Finset.mem_sdiff.mp h1).1
    · exact hJ2_sub (Finset.mem_sdiff.mp h2).1
  have hJ_ne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x
    constructor
    · intro hx1
      by_contra hx2
      have : x ∈ J := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1, hx2⟩)
      rw [hemp] at this
      exact Finset.notMem_empty x this
    · intro hx2
      by_contra hx1
      have : x ∈ J := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩)
      rw [hemp] at this
      exact Finset.notMem_empty x this
  have hfJ_zero : ∀ p : P, f J p = 0 := by
    intro p
    have hp_eq : f J1 p = f J2 p := congrFun hfeq p
    have hdisj1 : Disjoint (J1 \ J2) (J1 ∩ J2) := Finset.disjoint_sdiff_inter J1 J2
    have hdisj2 : Disjoint (J2 \ J1) (J1 ∩ J2) := by
      rw [Finset.inter_comm]
      exact Finset.disjoint_sdiff_inter J2 J1
    have hdisj12 : Disjoint (J1 \ J2) (J2 \ J1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hu1 : (J1 \ J2) ∪ (J1 ∩ J2) = J1 := Finset.sdiff_union_inter J1 J2
    have hu2 : (J2 \ J1) ∪ (J1 ∩ J2) = J2 := by
      rw [Finset.inter_comm]
      exact Finset.sdiff_union_inter J2 J1
    dsimp only [f] at hp_eq ⊢
    have hs1 : (∑ i ∈ J1, ((value i).factorization p.1 : ZMod 2)) =
        (∑ i ∈ J1 \ J2, ((value i).factorization p.1 : ZMod 2)) +
          ∑ i ∈ J1 ∩ J2, ((value i).factorization p.1 : ZMod 2) := by
      conv_lhs => rw [← hu1]
      exact Finset.sum_union hdisj1
    have hs2 : (∑ i ∈ J2, ((value i).factorization p.1 : ZMod 2)) =
        (∑ i ∈ J2 \ J1, ((value i).factorization p.1 : ZMod 2)) +
          ∑ i ∈ J1 ∩ J2, ((value i).factorization p.1 : ZMod 2) := by
      conv_lhs => rw [← hu2]
      exact Finset.sum_union hdisj2
    rw [hs1, hs2] at hp_eq
    have hdiff_eq : (∑ i ∈ J1 \ J2, ((value i).factorization p.1 : ZMod 2)) =
        ∑ i ∈ J2 \ J1, ((value i).factorization p.1 : ZMod 2) := by
      exact add_right_cancel hp_eq
    dsimp only [J]
    rw [Finset.sum_union hdisj12, hdiff_eq, zmod2_add_self]
  have hval_ne0 : ∀ i ∈ J, value i ≠ 0 := by
    intro i hi
    have hd := hdvd_all i (hJ_sub hi)
    intro h0
    rw [h0, zero_dvd_iff] at hd
    exact h2N_ne0 hd
  let M : ℕ := ∏ i ∈ J, value i
  have hM_ne0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr hval_ne0
  have hM_fac : ∀ q : ℕ, M.factorization q = ∑ i ∈ J, (value i).factorization q :=
    factorization_finset_prod J value hval_ne0
  have hM_even : ∀ q ∈ M.primeFactors, 2 ∣ M.factorization q := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvdM : q ∣ ∏ i ∈ J, value i := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨i, hiJ, hq_dvdi⟩ := prime_dvd_finset_prod hq_prime hq_dvdM
    have hq_dvd2N : q ∣ 2 * N := hq_dvdi.trans (hdvd_all i (hJ_sub hiJ))
    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd2N, h2N_ne0⟩
    have hz : f J ⟨q, hqP⟩ = 0 := hfJ_zero ⟨q, hqP⟩
    dsimp only [f] at hz
    rw [← Nat.cast_sum] at hz
    rw [hM_fac q]
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hz
  exact hNoSq J hJ_sub hJ_ne (isSquare_of_even_factorization hM_ne0 hM_even)
