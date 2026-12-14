import Mathlib

private theorem altpos (t : ℝ) (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    0 < ∑ k ∈ Finset.range (m+1), (-t)^k / (k.factorial : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num
    linarith
  | more k ih ih' =>
    have hfac : (0 : ℝ) < ((k+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k+1)
    have hk : (1 : ℝ) ≤ ((k+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k+2)
    have hr : 0 < t / ((k+2 : ℕ) : ℝ) := div_pos ht (by linarith)
    have hr' : t / ((k+2 : ℕ) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (ht'.trans_le hk)
    have step : (-t)^(k+2) / ((k+2).factorial : ℝ) =
        -((-t)^(k+1) / ((k+1).factorial : ℝ)) * (t / ((k+2 : ℕ) : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [Finset.sum_range_succ, step]
    by_cases hx : 0 ≤ (-t)^(k+1) / ((k+1).factorial : ℝ)
    · rw [Finset.sum_range_succ]
      linarith only [ih, mul_nonneg hx (sub_nonneg.mpr hr'.le)]
    · exact add_pos ih' (mul_pos (neg_pos.mpr (lt_of_not_ge hx)) hr)

private theorem coefficient_pos (t : ℝ) (ht : 0 < t) (ht' : t < 1) (i : ℕ) (hi : i ≤ 12) :
    0 < ∑ k ∈ Finset.range 13, (k.choose i : ℝ) * (t ^ k / (k.factorial : ℝ)) *
        (-1 : ℝ) ^ (k - i) := by
  let f := fun k : ℕ => (k.choose i : ℝ) * (t ^ k / (k.factorial : ℝ)) * (-1 : ℝ) ^ (k - i)
  have hz : ∑ k ∈ Finset.range i, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have eq : ∑ k ∈ Finset.range 13, f k =
      (t ^ i / (i.factorial : ℝ)) *
        ∑ k ∈ Finset.range (12-i+1), (-t)^k / (k.factorial : ℝ) := by
    rw [show 13 = i + (12-i+1) by omega, Finset.sum_range_add, hz, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hc : ((i+k).choose i : ℝ) * (i.factorial : ℝ) * (k.factorial : ℝ) =
        ((i+k).factorial : ℝ) := by
      exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i k))
    dsimp [f]
    rw [Nat.add_sub_cancel_left, pow_add, neg_pow]
    have hi' : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
    have hk' : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hik : (0:ℝ) < (i+k).factorial := by exact_mod_cast Nat.factorial_pos (i+k)
    field_simp
    rw [← hc]
    ring
  change 0 < ∑ k ∈ Finset.range 13, f k
  rw [eq]
  exact mul_pos (div_pos (pow_pos ht _) (by exact_mod_cast Nat.factorial_pos i)) (altpos t ht ht' _)

open Polynomial

private theorem taylor_vector_coeff {N : ℕ} (v : Fin N → ℝ) (r : ℝ) (j : ℕ) :
    (taylor r (ofFn N v)).coeff j =
      ∑ k : Fin N, (k.val.choose j : ℝ) * v k * r ^ (k.val - j) := by
  rw [ofFn_eq_sum_monomial, map_sum, finsetSum_coeff]
  simp only [taylor_coeff, hasseDeriv_monomial, eval_monomial]

private theorem moment_inverse {N : ℕ} (v : Fin N → ℝ) (j : ℕ) (hj : j < N) :
    (∑ i : Fin N, (∑ k : Fin N, (k.val.choose i.val : ℝ) * v k * (-1 : ℝ) ^ (k.val - i.val)) *
        (i.val.choose j : ℝ)) = v ⟨j, hj⟩ := by
  let p := taylor (-1 : ℝ) (ofFn N v)
  have hp : p.natDegree < N := by
    unfold p
    rw [natDegree_taylor]
    exact ofFn_natDegree_lt (Nat.one_le_of_lt hj) v
  calc
    _ = (taylor (1 : ℝ) (ofFn N (toFn N p))).coeff j := by
      rw [taylor_vector_coeff]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (i.val.choose j : ℝ) * p.coeff i.val * (1 : ℝ) ^ (i.val - j)
      rw [one_pow, mul_one, mul_comm, ← taylor_vector_coeff]
    _ = _ := by
      rw [ofFn_comp_toFn_eq_id_of_natDegree_lt hp]
      unfold p
      rw [taylor_taylor, add_neg_cancel, taylor_zero, ofFn_coeff_eq_val_of_lt v hj]



open Filter Topology in
private theorem redBandFamily (p : ℝ → Fin 14 → ℝ)
    (h0 : ∀ i : Fin 14, i.val ≤ 12 → 0 < p 0 i)
    (hc : ∀ i, Continuous (fun s => p s i))
    (h13 : ∀ s, p s 13 = s)
    (h1 : ∀ s, p s 1 = p 0 1 + s * 13) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ∈ Set.Icc a b,
      ∃ s : ℝ, (∀ i, 0 ≤ p s i) ∧ p s 1 = x := by
  have hu : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 14, i.val ≤ 12 → 0 < p s i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i.val ≤ 12
    · exact ((hc i).continuousAt.eventually (lt_mem_nhds (h0 i hi))).mono
        (fun _ hs _ => hs)
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  obtain ⟨δ, hδ, huδ⟩ := Metric.eventually_nhds_iff.mp hu
  refine ⟨p 0 1, p 0 1 + δ, h0 1 (by decide), by linarith, ?_⟩
  rintro x ⟨hlo, hhi⟩
  let s := (x - p 0 1) / 13
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hdist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
    dsimp [s]
    linarith
  refine ⟨s, ?_, ?_⟩
  · intro i
    by_cases hi : i.val ≤ 12
    · exact (huδ hdist i hi).le
    · have hi13 : i = 13 := by omega
      rw [hi13, h13]
      exact hs
  · rw [h1]
    dsimp [s]
    ring

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RedBandMomentsAmbiguity : (by
  classical
  exact
    let good := fun p : Fin 14 → ℝ =>
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 12 →
        (∑ i, p i * (i.val.choose j : ℝ)) = Real.log (7/4)^j / (j.factorial : ℝ)
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ∈ Set.Icc a b,
      ∃ p : Fin 14 → ℝ, good p ∧ p 1 = x) := by
  classical
  let t : ℝ := Real.log (7/4)
  have ht : 0 < t := Real.log_pos (by norm_num)
  have ht' : t < 1 := lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/4)) (by norm_num)
  let v := fun (s : ℝ) (k : Fin 14) => if k.val = 13 then s else t ^ k.val / (k.val.factorial : ℝ)
  let p := fun (s : ℝ) (i : Fin 14) =>
    ∑ k : Fin 14, (k.val.choose i.val : ℝ) * v s k * (-1 : ℝ) ^ (k.val - i.val)
  have splitp (s : ℝ) (i : Fin 14) :
      p s i = (∑ k ∈ Finset.range 13, (k.choose i.val : ℝ) *
        (t^k / (k.factorial : ℝ)) * (-1 : ℝ) ^ (k-i.val)) +
        (Nat.choose 13 i.val : ℝ) * s * (-1 : ℝ) ^ (13-i.val) := by
    let f := fun k : ℕ => (k.choose i.val : ℝ) *
      (if k = 13 then s else t ^ k / (k.factorial : ℝ)) * (-1 : ℝ) ^ (k-i.val)
    change (∑ k : Fin 14, f k.val) = _
    rw [Fin.sum_univ_eq_sum_range f 14, Finset.sum_range_succ]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k hk
      have hn : k ≠ 13 := ne_of_lt (Finset.mem_range.mp hk)
      simp only [f, ite_eq_right hn]
    · rfl
  have h0 : ∀ i : Fin 14, i.val ≤ 12 → 0 < p 0 i := by
    intro i hi
    rw [splitp, mul_zero, zero_mul, add_zero]
    exact coefficient_pos t ht ht' i.val hi
  have hc : ∀ i, Continuous (fun s => p s i) := by
    intro i
    simp_rw [splitp]
    fun_prop
  have h13 : ∀ s, p s 13 = s := by
    intro s
    rw [splitp, Finset.sum_eq_zero]
    · norm_num
    · intro k hk
      have hk' : k < (13 : Fin 14).val := Finset.mem_range.mp hk
      rw [Nat.choose_eq_zero_of_lt hk', Nat.cast_zero, zero_mul, zero_mul]
  have h1 : ∀ s, p s 1 = p 0 1 + s * 13 := by
    intro s
    rw [splitp, splitp]
    norm_num
    ring
  obtain ⟨a, b, ha, hab, h⟩ := redBandFamily p h0 hc h13 h1
  refine ⟨a, b, ha, hab, ?_⟩
  intro x hx
  obtain ⟨s, hs, hsx⟩ := h x hx
  refine ⟨p s, ⟨hs, ?_, ?_⟩, hsx⟩
  · simpa [p, v] using moment_inverse (v s) 0 (by decide)
  · intro j _ hj
    have hne : j ≠ 13 := by omega
    simpa only [p, v, ite_eq_right hne] using moment_inverse (v s) j (by omega)
