import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.SiftedTuples
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Kloosterman

open PrimeGap186 Finset Filter Classical
open scoped Topology

namespace StadlmannSmooth

noncomputable def discrepancy (S : Finset ℕ) (q b : ℕ) : ℝ :=
  ‖fullDiscrepancy (∑ n ∈ S, Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q b‖

theorem intervals (rank3 : RankThreeKloostermanBound186) (rank2 : RankTwoKloostermanCorrelationBound186)
    (ω δ θ σ A : ℝ) (hw : 0 < ω) (hd : 0 < δ)
    (hr : 240 * ω + 80 * δ < 3) (ht : 0 < θ) (ht' : θ < 1 / 2 + 2 * ω)
    (hs : 0 < σ) (hs' : σ < δ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧ ∀ y : ℝ, X ≤ y →
      ∀ u v : ℝ, y ≤ u → u ≤ v → v ≤ 2 * y →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ b : ℕ, Nat.Coprime b (∏ p ∈ I, p) →
      ∑ q ∈ (Icc 1 ⌊y ^ θ⌋₊).filter (fun q => q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness ⟨max 1 (y ^ σ), le_max_left 1 (y ^ σ)⟩ 3 q)),
        discrepancy (Icc ⌈u⌉₊ ⌊v⌋₊) q b ≤ K * y / Real.log y ^ A := by
  classical
  have bound := source_mpz3_primeIndicator_coherent_divisor_weight_log_saving_of_deligne
    ⟨rank3, rank2⟩
    ω δ hw hd hr θ σ ht ht' hs hs' (fun _ => 1) (fun _ => zero_lt_one)
    (by simpa only [Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))) 0 A hA
  simpa only [mul_one, pow_zero, one_mul, discrepancy] using bound

noncomputable def family (B Y : ℝ) (a : ℤ) : Finset ℕ :=
  (Icc 1 ⌊B⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧
    (∀ p : ℕ, p.Prime → ¬(p ^ 2 ∣ q)) ∧ (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Y))

lemma product_eq {B Y : ℝ} {a : ℤ} {q : ℕ} (hq : q ∈ family B Y a) :
    ∏ p ∈ q.primeFactors, p = q := by
  apply Nat.prod_primeFactors_of_squarefree
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp
  simpa only [sq] using (mem_filter.mp hq).2.2.1 p hp

lemma representatives (B Y : ℝ) (a : ℤ) :
    ∃ (I : Finset ℕ) (b : ℕ), (∀ p ∈ I, Nat.Prime p) ∧ Nat.Coprime b (∏ p ∈ I, p) ∧
      ∀ q ∈ family B Y a, q ∣ (∏ p ∈ I, p) ∧ Nat.Coprime b q ∧
        (∀ n : ℕ, n % q = b % q ↔ (q : ℤ) ∣ (n : ℤ) - a) := by
  let I := (family B Y a).biUnion Nat.primeFactors
  let M := ∏ p ∈ I, p
  have hI (p) (hp : p ∈ I) : Nat.Prime p ∧ Nat.Coprime p a.natAbs := by
    obtain ⟨q, hq, hpq⟩ := mem_biUnion.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpq
    exact ⟨hprime, Nat.Coprime.of_dvd_left hdvd (mem_filter.mp hq).2.1⟩
  have hM : 0 < M := prod_pos fun p hp => (hI p hp).1.pos
  let b := (a % (M : ℤ)).toNat
  have hb : (b : ℤ) = a % (M : ℤ) := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))
  have hd : (M : ℤ) ∣ a - (b : ℤ) := by
    rw [hb, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hc : Nat.Coprime b M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    rw [Nat.coprime_comm, (hI p hp).1.coprime_iff_not_dvd]
    intro hpb
    have hpM : p ∣ M := dvd_prod_of_mem id hp
    have hpa : (p : ℤ) ∣ a := by
      simpa using dvd_add (dvd_trans (show (p : ℤ) ∣ M by exact_mod_cast hpM) hd)
        (show (p : ℤ) ∣ b by exact_mod_cast hpb)
    apply (hI p hp).1.coprime_iff_not_dvd.mp (hI p hp).2
    simpa using Int.natAbs_dvd_natAbs.mpr hpa
  refine ⟨I, b, fun p hp => (hI p hp).1, hc, ?_⟩
  intro q hq
  have hqM : q ∣ M := by
    conv_lhs => rw [← product_eq hq]
    exact prod_dvd_prod_of_subset q.primeFactors I id (fun p hp => mem_biUnion.mpr ⟨q, hq, hp⟩)
  refine ⟨hqM, Nat.Coprime.of_dvd_right hqM hc, fun n => ?_⟩
  have hqa : (q : ℤ) ∣ a - (b : ℤ) := dvd_trans (by exact_mod_cast hqM) hd
  rw [eq_comm]
  change b ≡ n [MOD q] ↔ _
  rw [Nat.modEq_iff_dvd]
  constructor
  · intro hnb
    convert dvd_sub hnb hqa using 1
    ring
  · intro hna
    simpa using dvd_add hna hqa

lemma dense {B Y : ℝ} {a : ℤ} {q : ℕ} (hq : q ∈ family B Y a)
    {Z : ℝ} (hZ : Y ≤ Z) :
    Nonempty (DenseDivisibilityWitness ⟨max 1 Z, le_max_left 1 Z⟩ 3 q) := by
  have h := denseDivisibility_of_finset_chain 3 ⟨max 1 Z, le_max_left 1 Z⟩ q.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos) (fun p hp => Or.inl (by
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact ((mem_filter.mp hq).2.2.2 p hprime hdvd).le.trans (hZ.trans (le_max_right 1 Z))))
  simpa only [id_eq, product_eq hq] using h

lemma count_eq (S : Finset ℕ) (q b : ℕ) (a : ℤ)
    (ha : ∀ n : ℕ, n % q = b % q ↔ (q : ℤ) ∣ (n : ℤ) - a) :
    |((S.filter (fun n : ℕ => n.Prime ∧ (q : ℤ) ∣ (n : ℤ) - a)).card : ℝ) -
      ((S.filter (fun n => n.Prime ∧ Nat.Coprime n q)).card : ℝ) / (q.totient : ℝ)| =
      discrepancy S q b := by
  unfold discrepancy
  rw [fullDiscrepancy_sample, sum_sub_distrib, ← sum_div, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simp only [← ite_and, and_comm, and_left_comm, and_assoc, sum_boole, ha]

lemma split_sum (S : Finset ℕ) (b N : ℕ) :
    ∑ q ∈ S, discrepancy (Icc 1 N) q b ≤
      (∑ q ∈ S, discrepancy (Icc 1 (N / 2)) q b) +
      ∑ q ∈ S, discrepancy (Icc (N / 2 + 1) N) q b := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  simp only [discrepancy, fullDiscrepancy_sample]
  have he : Icc 1 N = Icc 1 (N / 2) ∪ Icc (N / 2 + 1) N := by
    ext n
    simp only [mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc 1 (N / 2)) (Icc (N / 2 + 1) N) := by
    apply Finset.disjoint_left.mpr
    simp only [mem_Icc]
    omega
  rw [he, sum_union hd]
  exact norm_add_le _ _

theorem small_intervals (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ P : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, Real.exp 1 ≤ y →
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊y ^ θ⌋₊ → ∀ b : ℕ, (∀ q ∈ S, Nat.Coprime b q) →
      ∀ N : ℕ, (N : ℝ) ≤ 2 * y →
        ∑ q ∈ S, discrepancy (Icc 1 N) q b ≤ K * y * Real.log y ^ P := by
  obtain ⟨P, K, hK, bound⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    θ ht ht' 0 0 0 2 (by norm_num)
  refine ⟨P, K, hK, fun y hy S hS b hb N hN => ?_⟩
  let f : ℕ →₀ ℂ := Finsupp.indicator (Icc 1 N) (fun n _ => if n.Prime then 1 else 0)
  have hs : ∀ n ∈ f.support, 0 < n ∧ (n : ℝ) ≤ 2 * y := by
    intro n hn
    have hmem : n ∈ Icc 1 N := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hn (by simp [f, Finsupp.indicator_apply, h])
    exact ⟨(mem_Icc.mp hmem).1, le_trans (by exact_mod_cast (mem_Icc.mp hmem).2) hN⟩
  have h := bound y hy 1 zero_le_one S hS (fun _ => b) hb f hs (by
    intro n _
    simp only [f, Finsupp.indicator_apply, pow_zero, Real.rpow_zero, one_mul]
    split_ifs <;> simp)
  simpa only [discrepancy, f, Finsupp.indicator_eq_sum_single, pow_zero, one_mul, mul_one] using h

end StadlmannSmooth
