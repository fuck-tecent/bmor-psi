import Mathlib

open Finset Polynomial

noncomputable section

private def mahlerProduct (k m r : ℕ) : Polynomial ℤ :=
  ∏ j ∈ range r, (1 - X ^ (k ^ j)) ^ m

private theorem mahlerProduct_succ (k m r : ℕ) :
    mahlerProduct k m (r + 1) = mahlerProduct k m r * (1 - X ^ (k ^ r)) ^ m := by
  exact prod_range_succ _ _

private theorem coeff_mul_factor_of_lt {p : Polynomial ℤ} {n d : ℕ}
    (hn : n < d) (m : ℕ) :
    (p * (1 - X ^ d) ^ m).coeff n = p.coeff n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
      ite_eq_right (not_le_of_gt hn), sub_zero, ih]

private theorem coeff_mul_factor_at_add {p : Polynomial ℤ} {a d : ℕ}
    (ha : a < d) (hz : p.coeff (a + d) = 0) (m : ℕ) :
    (p * (1 - X ^ d) ^ m).coeff (a + d) = -(m : ℤ) * p.coeff a := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow, ih,
      coeff_mul_factor_of_lt ha m]
    push_cast
    ring

private theorem mahlerProduct_coeff_of_le {k m n r s : ℕ}
    (hk : 0 < k) (hn : n < k ^ r) (hrs : r ≤ s) :
    (mahlerProduct k m s).coeff n = (mahlerProduct k m r).coeff n := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
    rw [mahlerProduct_succ, coeff_mul_factor_of_lt
      (hn.trans_le (Nat.pow_le_pow_right hk hrs)) m, ih]

private theorem mahlerProduct_coeff_stable {k m n r : ℕ} (hk : 2 ≤ k) (hn : n < k ^ r) :
    (mahlerProduct k m r).coeff n = (mahlerProduct k m (n + 1)).coeff n := by
  have hk0 : 0 < k := by omega
  rcases le_total r (n + 1) with h | h
  · exact (mahlerProduct_coeff_of_le hk0 hn h).symm
  · have hn' : n < k ^ (n + 1) :=
      (Nat.lt_pow_self (show 1 < k by omega)).trans_le
        (Nat.pow_le_pow_right hk0 (Nat.le_succ n))
    exact mahlerProduct_coeff_of_le hk0 hn' h

private theorem mahlerProduct_degree_lt {k m q : ℕ} (hq : 0 < q)
    (hqm : q + m ≤ q * k) (r : ℕ) :
    (mahlerProduct k m r).natDegree < q * k ^ r := by
  induction r with
  | zero => simpa [mahlerProduct] using hq
  | succ r ih =>
    have hf : ((1 : Polynomial ℤ) - X ^ (k ^ r)).natDegree ≤ k ^ r :=
      (natDegree_sub_le _ _).trans (by simp)
    rw [mahlerProduct_succ]
    calc
      _ ≤ (mahlerProduct k m r).natDegree + m * k ^ r :=
        natDegree_mul_le.trans (Nat.add_le_add_left
          (natDegree_pow_le_of_le m hf) _)
      _ < (q + m) * k ^ r := by
        rw [add_mul]
        exact Nat.add_lt_add_right ih _
      _ ≤ q * k ^ (r + 1) := by
        rw [pow_succ, mul_comm (k ^ r) k, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hqm

private theorem mahlerProduct_eval_one {k m r : ℕ} (hm : m ≠ 0) (hr : 0 < r) :
    (mahlerProduct k m r).eval 1 = 0 := by
  cases r with
  | zero => omega
  | succ r => rw [mahlerProduct_succ]; simp [zero_pow hm]

-- Below the carry threshold the index with r digits equal to one has coefficient (-m)^r.
private theorem carryFree_coeff {k m : ℕ} (hk : 2 ≤ k) (hmk : m < k) (r : ℕ) :
    ∃ a < k ^ r, (mahlerProduct k m r).coeff a = (-(m : ℤ)) ^ r := by
  induction r with
  | zero => exact ⟨0, by simp, by simp [mahlerProduct]⟩
  | succ r ih =>
    obtain ⟨a, ha, hc⟩ := ih
    have hdeg : (mahlerProduct k m r).natDegree < k ^ r := by
      simpa using mahlerProduct_degree_lt (q := 1) (by decide)
        (show 1 + m ≤ 1 * k by omega) r
    have hz : (mahlerProduct k m r).coeff (a + k ^ r) = 0 :=
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_add_left _ _))
    refine ⟨a + k ^ r, ?_, ?_⟩
    · calc
        _ < k ^ r * 2 := by omega
        _ ≤ k ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hk
    · rw [mahlerProduct_succ, coeff_mul_factor_at_add ha hz m, hc, pow_succ, mul_comm]

private theorem carryFree_unbounded {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmk : m < k)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (B : ℤ) :
    ∃ n : ℕ, B < s * (mahlerProduct k m (n + 1)).coeff n := by
  have hm' : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt B (show (1 : ℤ) < (m : ℤ) ^ 2 by nlinarith)
  rcases hs with rfl | rfl
  · obtain ⟨n, hn, hc⟩ := carryFree_coeff hk hmk (2 * t)
    refine ⟨n, ?_⟩
    rw [one_mul, ← mahlerProduct_coeff_stable hk hn, hc, pow_mul, neg_sq]
    exact ht
  · obtain ⟨n, hn, hc⟩ := carryFree_coeff hk hmk (2 * t + 1)
    refine ⟨n, ?_⟩
    rw [neg_one_mul, ← mahlerProduct_coeff_stable hk hn, hc, pow_succ, pow_mul,
      neg_sq, mul_neg, neg_neg]
    exact ht.trans_le (le_mul_of_one_le_right (by positivity) (by omega))

-- Multiplying by this geometric sum power cancels a factor up to a higher degree.
private def geometricCorrection (m d : ℕ) : Polynomial ℤ :=
  (∑ i ∈ range (m + 1), ((X : Polynomial ℤ) ^ d) ^ i) ^ m

private theorem geometricCorrection_coeff_nonneg (m d : ℕ) (n : ℕ) :
    0 ≤ (geometricCorrection m d).coeff n := by
  unfold geometricCorrection
  set q : Polynomial ℤ := ∑ i ∈ range (m + 1), (X ^ d) ^ i
  have hq (i : ℕ) : 0 ≤ q.coeff i := by
    dsimp [q]
    rw [finsetSum_coeff]
    refine sum_nonneg fun j _ => ?_
    rw [← pow_mul, coeff_X_pow]
    split_ifs <;> norm_num
  suffices ∀ t i : ℕ, 0 ≤ (q ^ t).coeff i from this m n
  intro t
  induction t with
  | zero => intro i; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ t ih =>
    intro i
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun a _ => mul_nonneg (ih a.1) (hq a.2)

private theorem geometricCorrection_eval_one (m d : ℕ) :
    (geometricCorrection m d).eval 1 = ((m : ℤ) + 1) ^ m := by
  simp [geometricCorrection, eval_finsetSum]

private theorem geometricCorrection_cancels {k m r n : ℕ} (hn : n < k ^ r * (m + 1)) :
    (geometricCorrection m (k ^ r) * mahlerProduct k m (r + 1)).coeff n =
      (mahlerProduct k m r).coeff n := by
  have hfactor (d : ℕ) :
      geometricCorrection m d * (1 - X ^ d) ^ m = (1 - X ^ (d * (m + 1))) ^ m := by
    rw [geometricCorrection, ← mul_pow, geom_sum_mul_neg, ← pow_mul]
  rw [mahlerProduct_succ, mul_left_comm, hfactor, coeff_mul_factor_of_lt hn m]

private theorem signed_coeff_mul_le {p q : Polynomial ℤ} {s B : ℤ} (hB : 0 ≤ B)
    (hq : ∀ i, 0 ≤ q.coeff i) {n : ℕ} (hp : ∀ i ≤ n, s * p.coeff i ≤ B) :
    s * (q * p).coeff n ≤ B * q.eval 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n + 1), q.coeff i * B := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp (n - i) (Nat.sub_le _ _)) (hq i)
    _ = (∑ i ∈ range (n + 1), q.coeff i) * B := by rw [sum_mul]
    _ ≤ q.eval 1 * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      have hd : q.natDegree < max q.natDegree n + 1 := Nat.lt_succ_of_le (le_max_left _ _)
      rw [eval_eq_sum_range' hd]
      simp only [one_pow, mul_one]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (le_max_right _ _)))
        (fun i _ _ => hq i)
    _ = _ := mul_comm _ _

private theorem mahlerProduct_coeff_bound {k m : ℕ} (hk : 2 ≤ k) {s B : ℤ} (hB : 0 ≤ B)
    (h : ∀ n, s * (mahlerProduct k m (n + 1)).coeff n ≤ B) (r : ℕ) :
    ∀ n < k ^ r * (m + 1),
      s * (mahlerProduct k m r).coeff n ≤ B * (((m : ℤ) + 1) ^ m) ^ m := by
  let W : ℤ := ((m : ℤ) + 1) ^ m
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hk0 : 0 < k := by omega
  have transfer (t : ℕ) : ∀ j N : ℕ, N ≤ k ^ j * (m + 1) →
      (∀ n < N, s * (mahlerProduct k m (j + t)).coeff n ≤ B) →
      ∀ n < N, s * (mahlerProduct k m j).coeff n ≤ B * W ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro j N hN hfull n hn
      have hN' : N ≤ k ^ (j + 1) * (m + 1) :=
        hN.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk0 (Nat.le_succ j)))
      have hprev : ∀ i < N, s * (mahlerProduct k m (j + 1)).coeff i ≤ B * W ^ t :=
        ih (j + 1) N hN' (by simpa only [Nat.add_succ, Nat.succ_add] using hfull)
      have hmul := signed_coeff_mul_le (mul_nonneg hB (pow_nonneg hW t))
        (geometricCorrection_coeff_nonneg m (k ^ j))
        (fun i hi => hprev i (hi.trans_lt hn))
      rw [geometricCorrection_cancels (hn.trans_le hN), geometricCorrection_eval_one] at hmul
      change _ ≤ (B * W ^ t) * W at hmul
      simpa only [mul_assoc, ← pow_succ] using hmul
  refine transfer m r (k ^ r * (m + 1)) le_rfl ?_
  intro n hn
  have hkpow : m + 1 ≤ k ^ m := Nat.succ_le_of_lt (Nat.lt_pow_self (by omega))
  have hn' : n < k ^ (r + m) := by
    rw [pow_add]
    exact hn.trans_le (Nat.mul_le_mul_left _ hkpow)
  rw [mahlerProduct_coeff_stable hk hn']
  exact h n

-- At a point of norm one the sum of absolute coefficients bounds the evaluation.
private theorem eval_norm_le_of_signed_bound (p : Polynomial ℤ) {z : ℂ} (hz : ‖z‖ = 1)
    (hzero : p.eval 1 = 0) {s M : ℤ} (hs : s = 1 ∨ s = -1) (hM : 0 ≤ M)
    {N : ℕ} (hN : p.natDegree < N) (h : ∀ i < N, s * p.coeff i ≤ M) :
    ‖p.eval₂ (Int.castRingHom ℂ) z‖ ≤ 2 * (M : ℝ) * (N : ℝ) := by
  have hsum : (∑ i ∈ range N, p.coeff i) = 0 := by
    rw [eval_eq_sum_range' hN] at hzero
    simpa using hzero
  have habs (i : ℕ) (hi : i ∈ range N) :
      |(p.coeff i : ℝ)| ≤ 2 * (M : ℝ) - (s : ℝ) * (p.coeff i : ℝ) := by
    have hv : (s : ℝ) * (p.coeff i : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast h i (mem_range.mp hi)
    have hMr : 0 ≤ (M : ℝ) := by exact_mod_cast hM
    have habseq : |(s : ℝ) * (p.coeff i : ℝ)| = |(p.coeff i : ℝ)| := by
      rcases hs with rfl | rfl <;> simp
    rw [← habseq]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [eval₂_eq_sum_range' (Int.castRingHom ℂ) hN]
  calc
    _ ≤ ∑ i ∈ range N, ‖(Int.castRingHom ℂ) (p.coeff i) * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range N, |(p.coeff i : ℝ)| := by
      simp [norm_pow, hz, Complex.norm_intCast]
    _ ≤ ∑ i ∈ range N, (2 * (M : ℝ) - (s : ℝ) * (p.coeff i : ℝ)) := sum_le_sum habs
    _ = _ := by
      have hc : (∑ i ∈ range N, (p.coeff i : ℝ)) = 0 := by exact_mod_cast hsum
      simp [sum_sub_distrib, ← mul_sum, hc, nsmul_eq_mul, mul_comm (N : ℝ)]

-- Raising a root of unity of order dividing k+1 to the kth power preserves its distance from one.
private theorem exists_mahler_point (k : ℕ) (hk : 2 ≤ k) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j : ℕ, (3 / 2 : ℝ) ≤ ‖1 - z ^ (k ^ j)‖ := by
  let d : ℕ := (k + 1) / 2
  let θ : ℝ := (d : ℝ) * (2 * Real.pi) / ((k + 1 : ℕ) : ℝ)
  let z : ℂ := circleMap 0 1 θ
  have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hl : ((k + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * (d : ℝ) := by
    exact_mod_cast (show k + 1 ≤ 3 * d by dsimp [d]; omega)
  have hu : (2 : ℝ) * (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * d ≤ k + 1 by dsimp [d]; omega)
  have hθlt : θ ≤ Real.pi := by
    dsimp [θ]
    apply (div_le_iff₀ hk1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) Real.pi_pos.le]
  have hθge : Real.pi - Real.pi / 3 ≤ θ := by
    dsimp [θ]
    apply (le_div_iff₀ hk1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) Real.pi_pos.le]
  have hcos : Real.cos θ ≤ -(1 / 2 : ℝ) := by
    calc
      _ ≤ Real.cos (Real.pi - Real.pi / 3) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθlt hθge
      _ = _ := by rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  have hz : ‖z‖ = 1 := by simp [z, norm_circleMap_zero]
  have hzroot : z ^ (k + 1) = 1 := by
    have he : ((k + 1 : ℕ) : ℝ) * θ = (d : ℝ) * (2 * Real.pi) := by
      dsimp [θ]
      field_simp [ne_of_gt hk1]
    change (circleMap 0 1 θ) ^ (k + 1) = 1
    rw [circleMap_zero_pow, one_pow, he]
    simpa [circleMap_zero, mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I d
  have hbase : (3 / 2 : ℝ) ≤ ‖1 - z‖ := by
    have hre := Complex.re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re] at hre
    have hzr : z.re = Real.cos θ := by simp [z, circleMap_zero_re]
    linarith
  refine ⟨z, hz, fun j => ?_⟩
  suffices ‖1 - z ^ (k ^ j)‖ = ‖1 - z‖ from this ▸ hbase
  induction j with
  | zero => simp
  | succ j ih =>
    let w : ℂ := z ^ (k ^ j)
    have hwn : ‖w‖ = 1 := by simp [w, norm_pow, hz]
    have hwr : w ^ (k + 1) = 1 := by
      change (z ^ (k ^ j)) ^ (k + 1) = 1
      rw [← pow_mul, mul_comm (k ^ j) (k + 1), pow_mul, hzroot, one_pow]
    have hproduct : (1 - w ^ k) * w = w - 1 := by
      rw [sub_mul, one_mul, ← pow_succ, hwr]
    have heq := congrArg (fun x : ℂ => ‖x‖) hproduct
    change ‖(1 - w ^ k) * w‖ = ‖w - 1‖ at heq
    rw [norm_mul, hwn, mul_one, norm_sub_rev w 1] at heq
    rw [pow_succ k, pow_mul]
    exact heq.trans ih

private theorem mahlerProduct_eval_norm_lower {k m : ℕ} {z : ℂ}
    (h : ∀ j : ℕ, (3 / 2 : ℝ) ≤ ‖1 - z ^ (k ^ j)‖) (r : ℕ) :
    ((3 / 2 : ℝ) ^ m) ^ r ≤ ‖(mahlerProduct k m r).eval₂ (Int.castRingHom ℂ) z‖ := by
  induction r with
  | zero => simp [mahlerProduct]
  | succ r ih =>
    rw [mahlerProduct_succ, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X_pow,
      norm_mul, norm_pow, pow_succ]
    exact mul_le_mul ih (pow_le_pow_left₀ (by norm_num) (h r) m) (by positivity) (norm_nonneg _)

private theorem base_lt_pow (k : ℕ) (hk : 2 ≤ k) : (k : ℝ) < (3 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_succ, pow_succ]
    have hmul := mul_lt_mul_of_pos_right ih (show 0 < (3 / 2 : ℝ) by norm_num)
    linarith

private theorem carry_unbounded {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (B : ℤ) :
    ∃ n : ℕ, B < s * (mahlerProduct k m (n + 1)).coeff n := by
  by_contra h
  let B₀ : ℤ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hcoeff (n : ℕ) : s * (mahlerProduct k m (n + 1)).coeff n ≤ B₀ :=
    (le_of_not_gt (fun hn => h ⟨n, hn⟩)).trans (le_max_left _ _)
  let M : ℤ := B₀ * (((m : ℤ) + 1) ^ m) ^ m
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let C : ℝ := 2 * (M : ℝ) * ((m : ℝ) + 1)
  let L : ℝ := (3 / 2 : ℝ) ^ m
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hL : (k : ℝ) < L :=
    (base_lt_pow k hk).trans_le (pow_le_pow_right₀ (by norm_num) hkm)
  obtain ⟨z, hz, hpoint⟩ := exists_mahler_point k hk
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hk0).2 hL)
  have hr0 : 0 < r := by
    by_contra hzero
    have hr' : r = 0 := by omega
    rw [hr', pow_zero] at hr
    exact (not_lt_of_ge (le_max_right C 1)) hr
  have hdeg : (mahlerProduct k m r).natDegree < k ^ r * (m + 1) := by
    refine (mahlerProduct_degree_lt (show 0 < m by omega) ?_ r).trans_le ?_
    · simpa only [mul_two] using Nat.mul_le_mul_left m hk
    · rw [mul_comm m (k ^ r)]
      exact Nat.mul_le_mul_left _ (Nat.le_succ m)
  have hupper := eval_norm_le_of_signed_bound (mahlerProduct k m r) hz
    (mahlerProduct_eval_one (by omega) hr0) hs hM hdeg (mahlerProduct_coeff_bound hk hB₀ hcoeff r)
  have hpow : L ^ r ≤ C * (k : ℝ) ^ r := by
    have hle := (mahlerProduct_eval_norm_lower hpoint r).trans hupper
    push_cast at hle
    dsimp [C]
    calc
      _ ≤ 2 * (M : ℝ) * ((k : ℝ) ^ r * ((m : ℝ) + 1)) := hle
      _ = _ := by ring
  have hle : (L / (k : ℝ)) ^ r ≤ C := by
    rw [div_pow, div_le_iff₀ (pow_pos hk0 r)]
    exact hpow
  exact (not_lt_of_ge hle) ((le_max_left C 1).trans_lt hr)

private theorem signed_mahler_unbounded {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (B : ℤ) :
    ∃ n : ℕ, B < s * (mahlerProduct k m (n + 1)).coeff n := by
  by_cases h : m < k
  · exact carryFree_unbounded hk hm h hs B
  · exact carry_unbounded hk (Nat.le_of_not_gt h) hs B

theorem Conjectures.Erdos.MahlerKAdicUnbounded : (let mahlerCoeff (k m n : ℕ) : ℤ := (Finset.prod (Finset.range (n + 1)) (fun j => ((1 : Polynomial ℤ) - Polynomial.X ^ (k ^ j)) ^ m)).coeff n; ∀ k m : ℕ, 2 ≤ k → 2 ≤ m → ∀ B : ℤ, (∃ n : ℕ, B < mahlerCoeff k m n) ∧ (∃ n : ℕ, mahlerCoeff k m n < -B)) := by
  intro mahlerCoeff k m hk hm B
  constructor
  · simpa only [one_mul, mahlerProduct] using signed_mahler_unbounded hk hm (Or.inl rfl) B
  · obtain ⟨n, hn⟩ := signed_mahler_unbounded hk hm (Or.inr rfl) B
    refine ⟨n, ?_⟩
    change (mahlerProduct k m (n + 1)).coeff n < -B
    rw [neg_one_mul] at hn
    omega
