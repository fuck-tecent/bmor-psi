import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Sieve

/-! An elementary estimate for a logarithmic derivative on six residue classes.
Uniformity of the polynomial counts from degree four on gives a third-order
relation. Substituting once more cancels the two most recent terms. -/

noncomputable section
namespace PosSplit.Six
open Finset

abbrev Classes := ZMod 6
abbrev Seq := ℕ → Classes → ℝ

structure Data (A L : Seq) : Prop where
  a0 : ∀ j, A 0 j = if j = 0 then 1 else 0
  a1 : ∀ j, A 1 j = if j = 1 then 1 else 0
  a2 : ∀ j, A 2 j = if j = 2 then 1 else 0
  a3 : ∀ j, A 3 j = (if j = 3 then 1 else 0) + (if j = 4 then 1 else 0) +
    (if j = 5 then 1 else 0)
  uniform : ∀ n : ℕ, 4 ≤ n → ∀ j k, A n j = A n k
  conv : ∀ (n : ℕ) (j : Classes), (n:ℝ) * A n j =
    ∑ d ∈ range n, ∑ k : Classes, A d k * L (n-d) (j-k)
  pos : ∀ n j, 0 ≤ L n j
  le : ∀ n j, L n j ≤ 2^n

variable {A L : Seq}

private theorem uniform_sum (D : Data A L) (d : ℕ) (hd : 4 ≤ d) (r : ℕ) (i j : Classes) :
    (∑ k : Classes, A d k * L r (i-k)) = ∑ k : Classes, A d k * L r (j-k) := by
  refine sum_bij' (fun k _ => k + (j-i)) (fun k _ => k - (j-i))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) ?_
  intro k _
  rw [D.uniform d hd k (k+(j-i)), show j-(k+(j-i)) = i-k by abel]

private def diff (L : Seq) (n : ℕ) (i j : Classes) : ℝ := L n i - L n j

private theorem step (D : Data A L) (n : ℕ) (i j : Classes) :
    diff L (n+4) i j +
      diff L (n+3) (i-1) (j-1) + diff L (n+2) (i-2) (j-2) +
      diff L (n+1) (i-3) (j-3) + diff L (n+1) (i-4) (j-4) +
      diff L (n+1) (i-5) (j-5) = 0 := by
  have hi := D.conv (4+n) i
  have hj := D.conv (4+n) j
  rw [sum_range_add] at hi hj
  rw [D.uniform (4+n) (by omega) i j] at hi
  have he : (∑ d ∈ range 4, ∑ k : Classes, A d k * L (4+n-d) (i-k)) =
      ∑ d ∈ range 4, ∑ k : Classes, A d k * L (4+n-d) (j-k) := by
    refine add_right_cancel (b := ∑ d ∈ range n,
      ∑ k : Classes, A (4+d) k * L (4+n-(4+d)) (j-k)) ?_
    rw [← hj, hi]
    exact congrArg (_ + ·) (sum_congr rfl fun d _ => (uniform_sum D (4+d) (by omega) _ i j).symm)
  rw [show (4:ℕ)=3+1 by rfl, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ] at he
  simp only [D.a0, D.a1, D.a2, D.a3, sum_range_zero, zero_add, add_mul, ite_mul,
    one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sub_zero, Nat.sub_zero] at he
  rw [show 3+1+n = n+4 by omega, show n+4-1 = n+3 by omega,
    show n+4-2 = n+2 by omega, show n+4-3 = n+1 by omega] at he
  unfold diff
  linarith only [he]

private theorem step_two (D : Data A L) (n : ℕ) (i j : Classes) :
    diff L (n+5) i j =
      diff L (n+1) (i-4) (j-4) + diff L (n+1) (i-5) (j-5) + diff L (n+1) i j -
      diff L (n+2) (i-4) (j-4) - diff L (n+2) (i-5) (j-5) := by
  have e (i : Classes) : i - 1 - 5 = i := by
    rw [sub_sub, show (1:Classes) + 5 = 0 by decide, sub_zero]
  have h := step D n (i-1) (j-1)
  rw [e, e] at h
  simp only [sub_sub, show (1:Classes)+1=2 by decide, show (1:Classes)+2=3 by decide,
    show (1:Classes)+3=4 by decide, show (1:Classes)+4=5 by decide] at h
  linarith only [step D (n+1) i j, h]

theorem deviation (D : Data A L) (n : ℕ) (i j : Classes) :
    |L n i - L n j| ≤ 4 * (8/5:ℝ)^n := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases h : n ≤ 4
    · refine le_trans (b := (2:ℝ)^n) (abs_sub_le_iff.mpr ⟨?_, ?_⟩) ?_
      · exact (sub_le_self _ (D.pos _ _)).trans (D.le _ _)
      · exact (sub_le_self _ (D.pos _ _)).trans (D.le _ _)
      · interval_cases n <;> norm_num
    obtain ⟨u, rfl⟩ : ∃ u, n = u+5 := ⟨n-5, by omega⟩
    have h1 (i j : Classes) : |diff L (u+1) i j| ≤ 4 * (8/5:ℝ)^(u+1) :=
      ih _ (by omega) i j
    have h2 (i j : Classes) : |diff L (u+2) i j| ≤ 4 * (8/5:ℝ)^(u+2) :=
      ih _ (by omega) i j
    change |diff L (u+5) i j| ≤ _
    rw [step_two D]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))) (h1 _ _))) (h2 _ _)))
      (h2 _ _)).trans ?_)
    rw [pow_add, pow_add, pow_add]
    linarith only [show 0 ≤ (8/5:ℝ)^u by positivity]

theorem lower (D : Data A L) (n : ℕ) (i : Classes) :
    (∑ j, L n j) ≤ 6 * (L n i + 4 * (8/5:ℝ)^n) := by
  have h (j : Classes) : L n j ≤ L n i + 4 * (8/5:ℝ)^n := by
    rw [add_comm, ← sub_le_iff_le_add]
    exact (abs_le.mp (deviation D n j i)).2
  refine (sum_le_sum (s := univ) fun j _ => h j).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  norm_num

private theorem small_errors (n : ℕ) (hn : 64 ≤ n) :
    8 * (8/5:ℝ)^n + 3 * (2:ℝ)^(n/2+1) ≤ (2:ℝ)^n / 3000 := by
  have h1 : (8/5:ℝ)^n ≤ (4/5:ℝ)^64 * 2^n := by
    rw [show (8/5:ℝ) = (4/5)*2 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity)
  have h2 : (2:ℝ)^(n/2+1) * 2^31 ≤ 2^n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [h1, h2, show 0 ≤ (2:ℝ)^n by positivity]

theorem pair_bound (D : Data A L) {n : ℕ} (hn : 64 ≤ n) {i j : Classes}
    (ht : (2:ℝ)^n ≤ (∑ k, L n k) + 2^(n/2+1))
    {S : ℝ} (hij : L n i + L n j ≤ (n:ℝ) * S + 2 * 2^(n/2+1)) :
    (333/1000:ℝ) * 2^n / n ≤ S := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hp]
  linarith only [lower D n i, lower D n j, ht, hij, small_errors n hn,
    show 0 ≤ (2:ℝ)^(n/2+1) by positivity]

end PosSplit.Six

end

/-! Counting prime powers by degree in the polynomial ring over the binary field. -/

noncomputable section
namespace PosSplit.PP
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

def bases (n : ℕ) : Finset R := (range (n+1)).biUnion primes

private theorem bases_mem {n : ℕ} {p : R} :
    p ∈ bases n ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ n := by
  simp only [bases, mem_biUnion, mem_range, mem_primes, mem_monics]
  exact ⟨fun ⟨i, hi, ⟨hm, h⟩, hir⟩ => ⟨hm, hir, by omega⟩,
    fun ⟨hm, hir, h⟩ => ⟨p.natDegree, by omega, ⟨hm, rfl⟩, hir⟩⟩

theorem deg_pos {p : R} (hp : Irreducible p) : 0 < p.natDegree :=
  natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)

def powers (n : ℕ) : Finset (R × ℕ) :=
  ((bases n) ×ˢ (Icc 1 n)).filter (fun t => t.2 * t.1.natDegree = n)

theorem powers_mem {n : ℕ} {t : R × ℕ} :
    t ∈ powers n ↔ t.1.Monic ∧ Irreducible t.1 ∧ 1 ≤ t.2 ∧ t.2 * t.1.natDegree = n := by
  simp only [powers, mem_filter, mem_product, bases_mem, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm, hp, _⟩, hk, _⟩, he⟩
    exact ⟨hm, hp, hk, he⟩
  · rintro ⟨hm, hp, hk, he⟩
    exact ⟨⟨⟨hm, hp, he ▸ Nat.le_mul_of_pos_left _ hk⟩,
      hk, he ▸ Nat.le_mul_of_pos_right _ (deg_pos hp)⟩, he⟩

private theorem divisor_count {n : ℕ} {p G : R}
    (hp : p ∈ bases n) (hG : G ∈ monics n) :
    (Icc 1 n).filter (fun k => p^k ∣ G) = Icc 1 ((normalizedFactors G).count p) := by
  obtain ⟨hm, hir, _⟩ := bases_mem.mp hp
  obtain ⟨hM, hD⟩ := mem_monics.mp hG
  have hd (k : ℕ) : p^k ∣ G ↔ k ≤ (normalizedFactors G).count p := by
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hir hM.ne_zero,
      hm.normalize_eq_self]
    exact_mod_cast Iff.rfl
  ext k
  simp only [mem_filter, mem_Icc, ← hd]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hk, hg⟩
    have hle := natDegree_le_of_dvd hg hM.ne_zero
    rw [natDegree_pow, hD] at hle
    exact ⟨⟨hk, (Nat.le_mul_of_pos_right _ (deg_pos hir)).trans hle⟩, hg⟩

private theorem divisor_sum {n : ℕ} {G : R} (hG : G ∈ monics n) :
    ∑ t ∈ bases n ×ˢ Icc 1 n, (if t.1 ^ t.2 ∣ G then t.1.natDegree else 0) = n := by
  obtain ⟨hM, hD⟩ := mem_monics.mp hG
  have hsub : (normalizedFactors G).toFinset ⊆ bases n := by
    intro p hp
    obtain ⟨hir, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact bases_mem.mpr ⟨hm, hir, (natDegree_le_of_dvd hd hM.ne_zero).trans_eq hD⟩
  rw [sum_product]
  calc
    _ = ∑ p ∈ bases n, (normalizedFactors G).count p • p.natDegree := by
      refine sum_congr rfl fun p hp => ?_
      change (∑ k ∈ Icc 1 n, if p ^ k ∣ G then p.natDegree else 0) = _
      rw [← sum_filter, divisor_count hp hG, sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ = ∑ p ∈ (normalizedFactors G).toFinset, (normalizedFactors G).count p • p.natDegree := by
      refine (sum_subset hsub ?_).symm
      intro p _ hp
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp), zero_smul]
    _ = n := by
      rw [← sum_multiset_map_count, sum_natDegree_normalizedFactors, hD]

private theorem divisor_sum_degree {n : ℕ} {G : R} (hG : G ∈ monics n) :
    (∑ d ∈ range n, ∑ t ∈ powers (n-d),
      if t.1 ^ t.2 ∣ G then t.1.natDegree else 0) = n := by
  let S := bases n ×ˢ Icc 1 n
  let val (t : R × ℕ) := t.2 * t.1.natDegree
  let g (t : R × ℕ) := if t.1 ^ t.2 ∣ G then t.1.natDegree else 0
  have hp (t : R × ℕ) (ht : t ∈ S) : 1 ≤ val t := by
    obtain ⟨hb, hk⟩ := mem_product.mp ht
    exact Nat.mul_pos (mem_Icc.mp hk).1 (deg_pos (bases_mem.mp hb).2.1)
  have hmap (t : R × ℕ) (ht : t ∈ S) : n - val t ∈ range n := by
    rw [mem_range]
    have hk := mem_Icc.mp (mem_product.mp ht).2
    have := hp t ht
    omega
  refine Eq.trans ?_ (divisor_sum hG)
  rw [← sum_fiberwise_of_maps_to hmap g]
  refine sum_congr rfl fun d hd => ?_
  have hd' := mem_range.mp hd
  have hs : powers (n-d) ⊆ S.filter (fun t => n - val t = d) := by
    intro t ht
    obtain ⟨hm, hir, hk, he⟩ := powers_mem.mp ht
    have hle : t.2 * t.1.natDegree ≤ n := he.trans_le (Nat.sub_le _ _)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨bases_mem.mpr ⟨hm, hir,
      (Nat.le_mul_of_pos_left _ hk).trans hle⟩, mem_Icc.mpr ⟨hk,
      (Nat.le_mul_of_pos_right _ (deg_pos hir)).trans hle⟩⟩, ?_⟩
    unfold val
    omega
  apply sum_subset (f := g) hs
  intro t ht ht'
  obtain ⟨ht, hdv⟩ := mem_filter.mp ht
  obtain ⟨hb, hk⟩ := mem_product.mp ht
  obtain ⟨hm, hir, _⟩ := bases_mem.mp hb
  refine ite_eq_right_iff.mpr fun hdvd => False.elim (ht' ?_)
  have hle := natDegree_le_of_dvd hdvd (mem_monics.mp hG).1.ne_zero
  rw [natDegree_pow, (mem_monics.mp hG).2] at hle
  unfold val at hdv
  exact powers_mem.mpr ⟨hm, hir, (mem_Icc.mp hk).1, by omega⟩

def weight (n : ℕ) (g : R → ℝ) : ℝ :=
  ∑ t ∈ powers n, (t.1.natDegree:ℝ) * g (t.1^t.2)

private theorem sum_mult {n d : ℕ} (hd : d ∈ range n) {t : R × ℕ} (ht : t ∈ powers (n-d))
    (g : R → ℝ) :
    (∑ G ∈ monics n, (if t.1^t.2 ∣ G then (t.1.natDegree:ℝ) else 0) * g G) =
    ∑ H ∈ monics d, (t.1.natDegree:ℝ) * g (t.1^t.2 * H) := by
  let P := t.1^t.2
  have hM : P.Monic := (powers_mem.mp ht).1.pow _
  have hD : P.natDegree = n-d := (natDegree_pow _ _).trans (powers_mem.mp ht).2.2.2
  have hd' := mem_range.mp hd
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun H _ => P * H) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro H hH
    obtain ⟨hm, he⟩ := mem_monics.mp hH
    refine mem_filter.mpr ⟨mem_monics.mpr ⟨hM.mul hm, ?_⟩, dvd_mul_right _ _⟩
    rw [natDegree_mul hM.ne_zero hm.ne_zero, hD, he]
    omega
  · exact fun _ _ _ _ h => mul_left_cancel₀ hM.ne_zero h
  · intro G hG
    obtain ⟨hG, H, rfl⟩ := mem_filter.mp hG
    obtain ⟨hm, he⟩ := mem_monics.mp hG
    have hm' := hM.of_mul_monic_left hm
    refine ⟨H, mem_monics.mpr ⟨hm', ?_⟩, rfl⟩
    change (P*H).natDegree = n at he
    rw [natDegree_mul hM.ne_zero hm'.ne_zero, hD] at he
    omega

theorem convolution (n : ℕ) (g : R → ℝ) :
    (n:ℝ) * (∑ G ∈ monics n, g G) =
      ∑ d ∈ range n, ∑ H ∈ monics d, weight (n-d) (fun P => g (P*H)) := by
  have he (G : R) (hG : G ∈ monics n) :
      (∑ d ∈ range n, ∑ t ∈ powers (n-d),
        if t.1 ^ t.2 ∣ G then (t.1.natDegree:ℝ) else 0) = n := by
    exact_mod_cast divisor_sum_degree hG
  calc
    _ = ∑ G ∈ monics n, ∑ d ∈ range n, ∑ t ∈ powers (n-d),
          (if t.1 ^ t.2 ∣ G then (t.1.natDegree:ℝ) else 0) * g G := by
      rw [mul_sum]
      refine sum_congr rfl fun G hG => ?_
      simp_rw [← Finset.sum_mul]
      rw [he G hG]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      unfold weight
      rw [sum_comm, sum_comm (s := monics d)]
      exact sum_congr rfl (fun t ht => sum_mult hd ht g)

theorem weight_pos (n : ℕ) {g : R → ℝ} (h : ∀ P, 0 ≤ g P) : 0 ≤ weight n g :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h _)

theorem weight_mono (n : ℕ) {g h : R → ℝ} (hle : ∀ P, g P ≤ h P) :
    weight n g ≤ weight n h :=
  sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (hle _) (Nat.cast_nonneg _))

private theorem all_conv (n : ℕ) :
    (n:ℝ) * 2^n = ∑ d ∈ range n, (2:ℝ)^d * weight (n-d) (fun _ => 1) := by
  simpa only [sum_const, nsmul_eq_mul, card_monics, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    using convolution n (fun _ => 1)

theorem weight_one {n : ℕ} (hn : 0 < n) : weight n (fun _ => 1) = 2^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := all_conv (k+1)
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, pow_succ, mul_right_comm _ (2:ℝ) (weight _ _),
    ← Finset.sum_mul, ← all_conv, pow_zero, Nat.sub_zero, one_mul, Nat.cast_add, Nat.cast_one] at h
  rw [pow_succ]
  linarith only [h]

theorem weight_one_le (n : ℕ) : weight n (fun _ => 1) ≤ 2^n := by
  rcases n.eq_zero_or_pos with rfl | hp
  · simp [weight, powers]
  · exact (weight_one hp).le

private theorem first_part (n : ℕ) (g : R → ℝ) :
    (∑ t ∈ powers n with t.2 = 1, (t.1.natDegree:ℝ) * g (t.1^t.2)) =
      (n:ℝ) * ∑ p ∈ primes n, g p := by
  rw [mul_sum]
  symm
  refine sum_bij (fun p _ => (p, 1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hm, hir⟩ := mem_primes.mp hp
    obtain ⟨hm, he⟩ := mem_monics.mp hm
    exact mem_filter.mpr ⟨powers_mem.mpr ⟨hm, hir, le_rfl, by simp [he]⟩, rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.fst he
  · rintro ⟨p, k⟩ ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    change k = 1 at he
    subst k
    obtain ⟨hm, hir, _, hd⟩ := powers_mem.mp ht
    exact ⟨p, mem_primes.mpr ⟨mem_monics.mpr ⟨hm, by simpa using hd⟩, hir⟩, rfl⟩
  · intro p hp
    simp only [pow_one, (mem_monics.mp (mem_primes.mp hp).1).2]

theorem primes_le_weight (n : ℕ) {g : R → ℝ} (hg : ∀ P, 0 ≤ g P) :
    (n:ℝ) * ∑ p ∈ primes n, g p ≤ weight n g := by
  rw [← first_part]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (hg _))

theorem primes_upper (n : ℕ) :
    (n:ℝ) * ((primes n).card:ℝ) ≤ 2^n := by
  have h := (primes_le_weight (g := fun _ => 1) n (by intro; norm_num)).trans (weight_one_le n)
  simpa using h

private theorem bases_upper (N : ℕ) : (∑ p ∈ bases N, (p.natDegree:ℝ)) ≤ 2^(N+1) := by
  have hd : (↑(range (N+1)) : Set ℕ).PairwiseDisjoint primes := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj => hij (((mem_monics.mp (mem_primes.mp hi).1).2).symm.trans
      (mem_monics.mp (mem_primes.mp hj).1).2)
  rw [bases, sum_biUnion hd]
  refine le_trans (b := ∑ i ∈ range (N+1), (2:ℝ)^i) (sum_le_sum ?_) ?_
  · intro i _
    refine le_trans (b := ∑ _p ∈ primes i, (i:ℝ)) (sum_le_sum ?_) ?_
    · intro p hp
      rw [(mem_monics.mp (mem_primes.mp hp).1).2]
    · rw [sum_const, nsmul_eq_mul, mul_comm]
      exact primes_upper i
  · linarith only [geom_sum_mul (2:ℝ) (N+1)]

theorem weight_le_primes (n : ℕ) {g : R → ℝ} (hg : ∀ P, g P ≤ 1) :
    weight n g ≤ (n:ℝ) * (∑ p ∈ primes n, g p) + 2^(n/2+1) := by
  let T := (powers n).filter fun t => ¬ t.2 = 1
  have hsub : T.image Prod.fst ⊆ bases (n/2) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨ht, ht'⟩ := mem_filter.mp ht
    obtain ⟨hm, hir, hk, hd⟩ := powers_mem.mp ht
    have hle : 2 * t.1.natDegree ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ t.2)).trans_eq hd
    exact bases_mem.mpr ⟨hm, hir, by omega⟩
  have hinj : Set.InjOn Prod.fst (↑T : Set (R × ℕ)) := by
    intro x hx y hy he
    obtain ⟨_, hir, _, hdx⟩ := powers_mem.mp (mem_filter.mp hx).1
    have hdy := (powers_mem.mp (mem_filter.mp hy).1).2.2.2
    rw [← he] at hdy
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_right (deg_pos hir) (hdx.trans hdy.symm))
  unfold weight
  rw [← sum_filter_add_sum_filter_not (powers n) (fun t => t.2 = 1), first_part]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (∑ t ∈ T, (t.1.natDegree:ℝ)) := sum_le_sum fun _ _ =>
          mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _)
    _ = ∑ p ∈ T.image Prod.fst, (p.natDegree:ℝ) := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ bases (n/2), (p.natDegree:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := bases_upper _

theorem primes_lower {n : ℕ} (hn : 0 < n) :
    (2:ℝ)^n ≤ (n:ℝ) * ((primes n).card:ℝ) + 2^(n/2+1) := by
  have h := weight_le_primes (g := fun _ => 1) n (fun _ => le_rfl)
  simpa [weight_one hn] using h

end PosSplit.PP

end

/-! Enumeration of the units modulo the product of the two small reciprocal polynomials. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

private theorem two_zero : (2 : R) = 0 := by
  simpa using CharP.cast_eq_zero R 2

theorem smallMod_expansion : smallMod = X^4 + X^3 + X + 1 := by
  unfold smallMod phi3
  linear_combination (X^3+2*X^2+X : R) * two_zero

theorem smallMod_dvd_pow : smallMod ∣ X ^ 6 - 1 := by
  refine ⟨phi3, ?_⟩
  rw [smallMod_expansion, phi3]
  linear_combination -(X^5+X^4+X^3+X^2+X+1 : R) * two_zero

theorem smallClass_mul (i j : ZMod 6) : smallMod ∣ smallClass i * smallClass j - smallClass (i+j) := by
  simp only [smallClass, ← pow_add, ZMod.val_add]
  by_cases h : i.val + j.val < 6
  · simp [Nat.mod_eq_of_lt h]
  have h' : i.val + j.val = 6 + (i.val + j.val) % 6 := by
    have := i.val_lt
    have := j.val_lt
    omega
  rw [h', pow_add, show (6+(i.val+j.val) % 6) % 6 = (i.val+j.val) % 6 by omega,
    ← sub_one_mul]
  exact dvd_mul_of_dvd_left smallMod_dvd_pow _

def shortRep (j : ZMod 6) : R :=
  if j.val < 4 then X ^ j.val else X ^ 3 + X ^ (j.val - 3) + 1

theorem shortRep_dvd (j : ZMod 6) : smallMod ∣ smallClass j - shortRep j := by
  rw [shortRep, smallClass]
  split_ifs with h
  · simp
  have hj : j.val = 4 ∨ j.val = 5 := by have := j.val_lt; omega
  rcases hj with hj|hj
  · rw [hj, smallMod_expansion]
    refine ⟨1, ?_⟩
    linear_combination -(X^3+X+1 : R) * two_zero
  · rw [hj, smallMod_expansion]
    refine ⟨X + 1, ?_⟩
    linear_combination -(X^4+X^3+X^2+X+1 : R) * two_zero

theorem shortRep_deg (j : ZMod 6) : (shortRep j).natDegree = min j.val 3 := by
  rw [shortRep]
  split_ifs with h
  · rw [natDegree_X_pow, min_eq_left (by omega)]
  have hj : j.val = 4 ∨ j.val = 5 := by have := j.val_lt; omega
  rcases hj with hj|hj <;> rw [hj] <;> norm_num <;> compute_degree!

theorem shortRep_monic (j : ZMod 6) : (shortRep j).Monic := by
  rw [shortRep]
  split_ifs with h
  · exact monic_X_pow _
  have hj : j.val = 4 ∨ j.val = 5 := by have := j.val_lt; omega
  rcases hj with hj|hj <;> rw [hj] <;> norm_num <;> monicity!

theorem congr_short {p : R} (hp : p.natDegree < 4) (j : ZMod 6) :
    smallMod ∣ p - smallClass j ↔ p = shortRep j := by
  constructor
  · intro h
    have hd : smallMod ∣ p - shortRep j := sub_add_sub_cancel p _ _ ▸ dvd_add h (shortRep_dvd j)
    by_contra hn
    have h₀ := (natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)).trans (natDegree_sub_le p _)
    rw [natDegree_smallMod, shortRep_deg] at h₀
    omega
  · rintro rfl
    simpa only [neg_sub] using dvd_neg.mpr (shortRep_dvd j)

theorem smallClass_eq {i j : ZMod 6} (h : smallMod ∣ smallClass i - smallClass j) : i = j := by
  have hv : smallMod ∣ shortRep i - smallClass j := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h (shortRep_dvd i)
  have he := (congr_short (by rw [shortRep_deg]; omega) j).mp hv
  have hd := congrArg natDegree he
  rw [shortRep_deg, shortRep_deg] at hd
  by_cases heq : i.val = j.val
  · exact ZMod.val_injective _ heq
  suffices ∀ a b : ZMod 6, 3 ≤ a.val → a.val < b.val → shortRep a ≠ shortRep b by
    rcases lt_or_gt_of_ne heq with h|h
    · exact (this i j (by omega) h he).elim
    · exact (this j i (by omega) h he.symm).elim
  intro a b ha hb hab
  have h₁ := congrArg (fun p : R => p.coeff 1) hab
  have h₂ := congrArg (fun p : R => p.coeff 2) hab
  have hd : (a.val = 3 ∧ b.val = 4) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 4 ∧ b.val = 5) := by
    have := b.val_lt
    omega
  rcases hd with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;>
    simp [shortRep, u, v, coeff_one, coeff_X, coeff_X_pow] at h₁ h₂

end PosSplit

end

/-! Two invertible progressions avoiding the prescribed small obstructions. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

private abbrev sq : R := (X+1)^2

private theorem sq_nodvd (f : R) :
    (¬sq ∣ f - 1) ∨ (¬sq ∣ f - X) := by
  by_contra! h
  have hd : sq ∣ X - 1 := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h.1 h.2
  have he := natDegree_le_of_dvd hd (show (X - 1 : R) ≠ 0 by simpa using (X_sub_C_ne_zero (1:F)))
  simp [sq, natDegree_pow] at he
  have h₁ := natDegree_sub_le (X : R) 1
  simp at h₁
  omega

private theorem sq_step (i : ℕ) : sq ∣ X ^ (i+2) - X ^ i := by
  have h₂ : sq ∣ X ^ 2 - 1 := by
    refine ⟨1, ?_⟩
    have hz : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
    unfold sq
    linear_combination -(X+1:R)*hz
  rw [pow_add, ← mul_sub_one]
  exact dvd_mul_of_dvd_right h₂ _

private theorem choose_three (f : R) :
    ∃ i j k : ZMod 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (¬sq ∣ f - smallClass i) ∧
      sq ∣ smallClass j - smallClass i ∧ sq ∣ smallClass k - smallClass j := by
  rcases sq_nodvd f with h | h
  · exact ⟨0,2,4, by decide, by decide, by decide, show ¬sq ∣ f - X^0 by simpa using h,
      sq_step 0, sq_step 2⟩
  · exact ⟨1,3,5, by decide, by decide, by decide, show ¬sq ∣ f - X^1 by simpa using h,
      sq_step 1, sq_step 3⟩

private theorem avoid_three (f : R) :
    ∃ i j : ZMod 6, i ≠ j ∧ ((¬sq ∣ f - smallClass i) ∧ ¬phi3 ∣ f - smallClass i) ∧
      ((¬sq ∣ f - smallClass j) ∧ ¬phi3 ∣ f - smallClass j) := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hji,hkj⟩ := choose_three f
  have hj : ¬sq ∣ f - smallClass j := fun h =>
    hi (by simpa only [sub_add_sub_cancel] using dvd_add h hji)
  have hk : ¬sq ∣ f - smallClass k := fun h =>
    hj (by simpa only [sub_add_sub_cancel] using dvd_add h hkj)
  have hki : sq ∣ smallClass k - smallClass i := by
    simpa only [sub_add_sub_cancel] using dvd_add hkj hji
  have uniq : ∀ u v : ZMod 6, u ≠ v → sq ∣ smallClass v - smallClass u →
      phi3 ∣ f - smallClass u → phi3 ∣ f - smallClass v → False := by
    intro u v huv he hu hv
    have hφ : phi3 ∣ smallClass v - smallClass u := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub hu hv
    exact huv.symm (smallClass_eq (phi3_coprime_X_add_one.symm.pow_left.mul_dvd he hφ))
  by_cases h : phi3 ∣ f - smallClass i
  · exact ⟨j,k,hjk,⟨hj,uniq i j hij hji h⟩, hk,uniq i k hik hki h⟩
  by_cases h' : phi3 ∣ f - smallClass j
  · exact ⟨i,k,hik,⟨hi,h⟩, hk,uniq j k hjk hkj h'⟩
  exact ⟨i,j,hij,⟨hi,h⟩,hj,h'⟩

theorem good_pair (f : R) (n : ℕ) :
    ∃ a b : R, IsCoprime a smallMod ∧ IsCoprime b smallMod ∧ ¬smallMod ∣ a-b ∧
      ∀ G ∈ pairBase n a b, ¬(X+1)^2 ∣ f-G ∧ ¬phi3 ∣ f-G := by
  obtain ⟨i,j,hij,hi,hj⟩ := avoid_three f
  refine ⟨smallClass i,smallClass j,smallClass_coprime i,smallClass_coprime j,
    fun h => hij (smallClass_eq h), ?_⟩
  intro G hG
  have aux (p : R) (hp : (¬sq ∣ f - p) ∧ ¬phi3 ∣ f - p) (hg : smallMod ∣ G-p) :
      ¬(X+1)^2 ∣ f-G ∧ ¬phi3 ∣ f-G := by
    constructor
    · intro h
      apply hp.1
      simpa only [sub_add_sub_cancel] using dvd_add h ((dvd_mul_right sq phi3).trans hg)
    · intro h
      apply hp.2
      simpa only [sub_add_sub_cancel] using dvd_add h ((dvd_mul_left phi3 sq).trans hg)
  exact (mem_pairBase.mp hG).2.elim (aux _ hi) (aux _ hj)

end PosSplit

end

/-! Prime polynomials in two distinct invertible classes modulo the small modulus.
The general degree identity is applied to the six indicator functions. -/

noncomputable section
namespace PosSplit
open Polynomial Finset
open scoped Classical

private theorem odd_four (a b c d : F) (h : a + b + c + d ≠ 0) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  have v : ∀ x : F, x=0 ∨ x=1 := by decide
  rcases v a with rfl|rfl <;> rcases v b with rfl|rfl <;>
    rcases v c with rfl|rfl <;> rcases v d with rfl|rfl <;>
      simp [show (1:F)+1=0 by decide] at h ⊢

private theorem units_four {p : R} (hp : p.natDegree < 4) (hc : IsCoprime p smallMod) :
    p = 1 ∨ p = X ∨ p = X ^ 2 ∨ p = X ^ 3 ∨
      p = X^3 + X + 1 ∨ p = X^3 + X^2 + 1 := by
  have hu : p.eval 1 ≠ 0 := by
    intro h
    obtain ⟨a,b,he⟩ := hc
    have hv : smallMod.eval 1 = 0 := by
      rw [smallMod, eval_mul, eval_pow, eval_add, eval_X, eval_one,
        show (1:F)+1=0 by decide, zero_pow (by decide : 2 ≠ 0), zero_mul]
    have := congrArg (Polynomial.eval 1) he
    rw [eval_add, eval_mul, eval_mul, h, hv, mul_zero, mul_zero, zero_add, eval_one] at this
    exact zero_ne_one this
  have hφ : ¬ phi3 ∣ p := fun h => phi3_irreducible.not_isUnit
    (hc.isUnit_of_dvd' h (dvd_mul_left _ _))
  have he := as_sum_range_C_mul_X_pow' p hp
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at he
  have hv : p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 ≠ 0 := by
    rw [he] at hu
    simpa using hu
  have hor : (p = 1 ∨ p = X ∨ p = X ^ 2 ∨ p = X ^ 3 ∨
      p = X^3 + X + 1 ∨ p = X^3 + X^2 + 1) ∨ p = phi3 ∨ p = X * phi3 := by
    rcases odd_four _ _ _ _ hv with h|h|h|h|h|h|h|h
    all_goals
      obtain ⟨h0,h1,h2,h3⟩ := h
      rw [h0,h1,h2,h3] at he
      simp only [map_zero, zero_mul, zero_add, add_zero, map_one, one_mul] at he
      rw [he]
      unfold phi3
      ring_nf
      simp
  exact hor.resolve_right fun heq => hφ (by
    rcases heq with h|h <;> rw [h]
    · exact dvd_mul_left _ _)

private theorem unit_remainder {G : R} (h : IsCoprime G smallMod) :
    ∃ p : R, smallMod ∣ G-p ∧ (p = 1 ∨ p = X ∨ p = X ^ 2 ∨ p = X ^ 3 ∨
      p = X^3 + X + 1 ∨ p = X^3 + X^2 + 1) := by
  have hD := natDegree_mod_lt G (q := smallMod) (by rw [natDegree_smallMod]; decide)
  rw [natDegree_smallMod] at hD
  have he := EuclideanDomain.mod_add_div G smallMod
  have hv : IsCoprime (G % smallMod) smallMod := by
    convert h.add_mul_left_left (-(G / smallMod)) using 1
    rw [mul_neg, ← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq.mpr he)
  refine ⟨_, ?_, units_four hD hv⟩
  exact ⟨G / smallMod, sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he.symm)⟩

theorem smallClass_surj {G : R} (h : IsCoprime G smallMod) :
    ∃ i : ZMod 6, smallMod ∣ G - smallClass i := by
  obtain ⟨p, hp, hcases⟩ := unit_remainder h
  have hex : ∃ i, p = shortRep i := by
    rcases hcases with he|he|he|he|he|he
    · exact ⟨0, by rw [he]; simp [shortRep]⟩
    · exact ⟨1, by rw [he, shortRep, show (1 : ZMod 6).val = 1 by decide]; norm_num⟩
    · exact ⟨2, by rw [he, shortRep, show (2 : ZMod 6).val = 2 by decide]; norm_num⟩
    · exact ⟨3, by rw [he, shortRep, show (3 : ZMod 6).val = 3 by decide]; norm_num⟩
    · exact ⟨4, by rw [he, shortRep, show (4 : ZMod 6).val = 4 by decide]; norm_num⟩
    · exact ⟨5, by rw [he, shortRep, show (5 : ZMod 6).val = 5 by decide]; norm_num⟩
  obtain ⟨i, rfl⟩ := hex
  refine ⟨i, ?_⟩
  convert dvd_sub hp (shortRep_dvd i) using 1
  ring

namespace Six

structure ResidueData : Prop where
  mul : ∀ i j : Classes, smallMod ∣ smallClass i * smallClass j - smallClass (i+j)
  eq : ∀ {i j : Classes}, smallMod ∣ smallClass i - smallClass j → i = j
  surj : ∀ {G : R}, IsCoprime G smallMod → ∃ i, smallMod ∣ G - smallClass i

def test (j : Classes) (G : R) : ℝ := if smallMod ∣ G - smallClass j then 1 else 0

def multCount (n : ℕ) (j : Classes) : ℝ :=
  ((monics n).filter fun G => smallMod ∣ G - smallClass j).card

def multWeight (n : ℕ) (j : Classes) : ℝ := PP.weight n (test j)

private theorem cop {G : R} {k : Classes} (h : smallMod ∣ G - smallClass k) :
    IsCoprime G smallMod := by
  obtain ⟨v, hv⟩ := h
  rw [show G = smallClass k + smallMod * v by rw [← hv]; ring]
  exact (smallClass_coprime k).add_mul_left_left _

private theorem test_single (S : ResidueData) {G : R} {k : Classes}
    (h : smallMod ∣ G - smallClass k) (i : Classes) :
    test i G = if i = k then 1 else 0 := by
  unfold test
  congr 1
  apply propext
  constructor
  · intro hi
    apply S.eq
    convert dvd_sub h hi using 1
    ring
  · rintro rfl
    exact h

private theorem test_noncop {G : R} (h : ¬ IsCoprime G smallMod) (i : Classes) :
    test i G = 0 := by
  unfold test
  exact ite_eq_right (fun hi => h (cop hi))

private theorem test_shift (S : ResidueData) (j : Classes) (P : R) {H : R} {k : Classes}
    (hk : smallMod ∣ H - smallClass k) :
    test j (P*H) = test (j-k) P := by
  have he : smallMod ∣ smallClass (j-k) * H - smallClass j := by
    have h := S.mul (j-k) k
    rw [sub_add_cancel] at h
    convert dvd_add (dvd_mul_of_dvd_right hk (smallClass (j-k))) h using 1
    ring
  unfold test
  congr 1
  apply propext
  constructor
  · intro h
    apply (cop hk).symm.dvd_of_dvd_mul_right
    convert dvd_sub h he using 1
    ring
  · intro h
    convert dvd_add (dvd_mul_of_dvd_left h H) he using 1
    ring

private theorem test_mul (S : ResidueData) (j : Classes) (P H : R) :
    test j (P*H) = ∑ k : Classes, test k H * test (j-k) P := by
  by_cases h : IsCoprime H smallMod
  · obtain ⟨k, hk⟩ := S.surj h
    simp only [test_single S hk, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact test_shift S j P hk
  · have h' : ¬ IsCoprime (P*H) smallMod := fun hh => h hh.of_mul_left_right
    simp only [test_noncop h', test_noncop h, zero_mul, sum_const_zero]

private theorem weight_shift (S : ResidueData) (j : Classes) (n : ℕ) (H : R) :
    PP.weight n (fun P => test j (P*H)) = ∑ k, test k H * multWeight n (j-k) := by
  unfold multWeight PP.weight
  simp_rw [test_mul S j _ H, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun t _ => ?_))
  ring

theorem full_convolution (S : ResidueData) (n : ℕ) (j : Classes) :
    (n:ℝ) * multCount n j =
      ∑ d ∈ range n, ∑ k, multCount d k * multWeight (n-d) (j-k) := by
  have hh (d : ℕ) (k : Classes) : multCount d k = ∑ H ∈ monics d, test k H := by
    unfold multCount test
    rw [sum_boole]
  rw [hh, PP.convolution]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [weight_shift S, hh, Finset.sum_mul]
  rw [sum_comm]

theorem multCount_uniform (n : ℕ) (hn : 4 ≤ n) (i j : Classes) :
    multCount n i = multCount n j := by
  have hd : smallMod.natDegree ≤ n := natDegree_smallMod.trans_le hn
  unfold multCount
  rw [card_monics_mod smallMod_ne_zero hd, card_monics_mod smallMod_ne_zero hd]

theorem test_nn (k : Classes) (G : R) : 0 ≤ test k G := by
  unfold test
  split <;> norm_num

theorem weight_nonneg (n : ℕ) (k : Classes) : 0 ≤ multWeight n k :=
  PP.weight_pos _ (test_nn _)

theorem weight_upper (n : ℕ) (k : Classes) : multWeight n k ≤ 2^n := by
  refine (PP.weight_mono n ?_).trans (PP.weight_one_le _)
  intro G
  unfold test
  split <;> norm_num

theorem total_primes (S : ResidueData) {n : ℕ} (hn : 4 < n) :
    (2:ℝ)^n ≤ (∑ k, multWeight n k) + 2^(n/2+1) := by
  have hp (G : R) (hG : G ∈ primes n) : ∑ k, test k G = 1 := by
    obtain ⟨hm, hir⟩ := mem_primes.mp hG
    have hc : IsCoprime G smallMod := by
      rw [hir.coprime_iff_not_dvd]
      intro hd
      have hl := natDegree_le_of_dvd hd smallMod_ne_zero
      rw [(mem_monics.mp hm).2, natDegree_smallMod] at hl
      omega
    obtain ⟨k, hk⟩ := S.surj hc
    simp only [test_single S hk, sum_ite_eq', mem_univ, ite_true]
  refine (PP.primes_lower (n := n) (by omega)).trans (add_le_add ?_ le_rfl)
  have hh := sum_le_sum (s := univ) fun k _ => PP.primes_le_weight n (test_nn k)
  refine le_trans ?_ hh
  rw [← mul_sum, sum_comm]
  simp only [sum_congr rfl hp, sum_const, nsmul_eq_mul, mul_one, le_refl]

private theorem test_class {i : Classes} {a : R}
    (hi : smallMod ∣ a - smallClass i) (G : R) :
    test i G = if smallMod ∣ G - a then 1 else 0 := by
  unfold test
  congr 1
  apply propext
  constructor
  · intro h
    convert dvd_sub h hi using 1
    ring
  · intro h
    convert dvd_add h hi using 1
    ring

theorem pair_estimate (S : ResidueData) (D : Data multCount multWeight)
    {n : ℕ} {a b : R} (hn : 64 ≤ n) (ha : IsCoprime a smallMod)
    (hb : IsCoprime b smallMod) (hne : ¬ smallMod ∣ a - b) :
    (333/1000 : ℝ) * 2^n / n ≤ ((pairBase n a b).card : ℝ) := by
  obtain ⟨i, hi⟩ := S.surj ha
  obtain ⟨j, hj⟩ := S.surj hb
  have he (G : R) : test i G + test j G =
      if smallMod ∣ G-a ∨ smallMod ∣ G-b then 1 else 0 := by
    rw [test_class hi, test_class hj]
    by_cases h : smallMod ∣ G-a
    · have h' : ¬ smallMod ∣ G-b := by
        intro h'
        apply hne
        convert dvd_sub h' h using 1
        ring
      simp [h, h']
    · simp [h]
  refine pair_bound (i := i) (j := j) D hn (total_primes S (by omega)) ?_
  have hsum : ((pairBase n a b).card:ℝ) =
      (∑ p ∈ primes n, test i p) + (∑ p ∈ primes n, test j p) := by
    rw [← sum_add_distrib]
    simp_rw [he, sum_boole]
    rfl
  have hs (k : Classes) : multWeight n k ≤
      (n:ℝ) * (∑ p ∈ primes n, test k p) + 2^(n/2+1) := by
    apply PP.weight_le_primes
    intro P
    unfold test
    split <;> norm_num
  rw [hsum]
  linarith only [hs i, hs j]

private theorem low_count
    (z : Classes → R) (hz : ∀ i, (z i).Monic) (hd : ∀ i, (z i).natDegree = min i.val 3)
    (he : ∀ {p : R}, p.natDegree < 4 → ∀ i, smallMod ∣ p - smallClass i ↔ p = z i)
    (n : ℕ) (hn : n < 4) (i : Classes) :
    multCount n i = ((if min i.val 3 = n then 1 else 0 : ℕ) : ℝ) := by
  have h : ((monics n).filter fun G => smallMod ∣ G - smallClass i) =
      (monics n).filter fun G => G = z i := by
    refine filter_congr (fun p hp => he ?_ _)
    exact (mem_monics.mp hp).2.trans_lt hn
  unfold multCount
  rw [h, filter_eq']
  simp only [mem_monics, hz, hd, true_and]
  split <;> simp

theorem system_data (S : ResidueData)
    (z : Classes → R) (hz : ∀ i, (z i).Monic) (hd : ∀ i, (z i).natDegree = min i.val 3)
    (he : ∀ {p : R}, p.natDegree < 4 → ∀ i, smallMod ∣ p - smallClass i ↔ p = z i) :
    Data multCount multWeight := by
  have h := low_count z hz hd he
  refine ⟨?_, ?_, ?_, ?_, multCount_uniform, full_convolution S, weight_nonneg, weight_upper⟩
  · intro j
    simp only [h 0 (by decide), (show ∀ j : Classes, min j.val 3 = 0 ↔ j = 0 by decide) j]
    push_cast
    rfl
  · intro j
    simp only [h 1 (by decide), (show ∀ j : Classes, min j.val 3 = 1 ↔ j = 1 by decide) j]
    push_cast
    rfl
  · intro j
    simp only [h 2 (by decide), (show ∀ j : Classes, min j.val 3 = 2 ↔ j = 2 by decide) j]
    push_cast
    rfl
  · intro j
    have hj : ∀ k : Classes, (if min k.val 3 = 3 then 1 else 0 : ℕ) =
        (if k = 3 then 1 else 0) + (if k = 4 then 1 else 0) +
          (if k = 5 then 1 else 0) := by decide
    rw [h 3 (by decide), hj]
    push_cast
    rfl

end Six

/-- Any two different invertible residue classes modulo the small modulus
supply at least this many irreducible polynomials of a prescribed large degree. -/
theorem pairBase_lower {n : ℕ} {a b : R} (hn : 64 ≤ n) (ha : IsCoprime a smallMod)
    (hb : IsCoprime b smallMod) (hne : ¬ smallMod ∣ a - b) :
    (333/1000 : ℝ) * 2^n / n ≤ ((pairBase n a b).card : ℝ) := by
  have S : Six.ResidueData := ⟨smallClass_mul, @smallClass_eq, @smallClass_surj⟩
  exact Six.pair_estimate S (Six.system_data S shortRep shortRep_monic shortRep_deg
    (@congr_short)) hn ha hb hne

end PosSplit

end
