import Mathlib

theorem Conjectures.Goldbach.Richert1969KuhnLogarithmicWeightPrIndicator : (letI := Classical.propDecidable;
∀ (r z y n : ℕ) (lam : ℝ),
  2 ≤ r → 0 < lam → lam < 1 → 2 ≤ z → z < y → 2 ≤ n →
  (∀ p : ℕ, Nat.Prime p → p ∣ n → z ≤ p) →
  (∀ p : ℕ, Nat.Prime p → z ≤ p → p < y → ¬ (p ^ 2 ∣ n)) →
  (n : ℝ) < ((y : ℝ) ^ (((r + 1 : ℕ) : ℝ) - lam)) →
  0 < 1 - (1 / lam) *
    (∑ p ∈ (Finset.Ico z y).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ n),
      (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) →
  n.primeFactorsList.length ≤ r) := by

  classical
  intro r z y n lam hr hlam hlam1 hz hzy hn hmin hsq hsize hweight
  let ℓ := n.primeFactorsList
  let Y := Real.log (y : ℝ)
  let W := fun p : ℕ => (1 : ℝ) - Real.log (p : ℝ) / Y
  let small := ℓ.filter (fun p => p < y)
  have hn0 : n ≠ 0 := by omega
  have hy : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hY : 0 < Y := Real.log_pos hy
  have hnodup : small.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ small
    · have hmem := List.mem_filter.mp hp
      have hp' := (Nat.mem_primeFactorsList hn0).mp hmem.1
      have hpy : p < y := of_decide_eq_true hmem.2
      have hpf : ¬ 2 ≤ n.factorization p := by
        rw [← hp'.1.pow_dvd_iff_le_factorization hn0]
        exact hsq p hp'.1 (hmin p hp'.1 hp'.2) hpy
      change (ℓ.filter (fun p => p < y)).count p ≤ 1
      rw [List.count_filter (p := fun q : ℕ => decide (q < y)) (a := p) hmem.2]
      change n.primeFactorsList.count p ≤ 1
      rw [Nat.primeFactorsList_count_eq]
      omega
    · rw [List.count_eq_zero_of_not_mem hp]
      omega
  have hset : small.toFinset = (Finset.Ico z y).filter (fun p : ℕ => p.Prime ∧ p ∣ n) := by
    ext p
    simp only [List.mem_toFinset, small, List.mem_filter, decide_eq_true_eq, ℓ, Nat.mem_primeFactorsList hn0,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp, hd⟩, hy⟩
      exact ⟨⟨hmin p hp hd, hy⟩, hp, hd⟩
    · rintro ⟨⟨_,hy⟩,hp,hd⟩
      exact ⟨⟨hp,hd⟩,hy⟩
  have hweight' : 0 < 1 - (1/lam) * (∑ p ∈ (Finset.Ico z y).filter
    (fun p : ℕ => p.Prime ∧ p ∣ n), W p) := by
    convert hweight using 1
    unfold W Y
    congr
  have hw : (small.map W).sum < lam := by
    rw [← List.sum_toFinset W hnodup, hset]
    have hh := (show (1/lam) * (∑ p ∈ (Finset.Ico z y).filter
      (fun p : ℕ => p.Prime ∧ p ∣ n), W p) < 1 by linarith only [hweight'])
    rwa [one_div, inv_mul_eq_div, div_lt_one hlam] at hh
  have hlog : (ℓ.map (fun p : ℕ => Real.log (p : ℝ))).sum = Real.log (n : ℝ) := by
    have hp : (ℓ.map (fun p : ℕ => (p : ℝ))).prod = (n : ℝ) := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hn0]
    rw [← hp, Real.log_list_prod]
    · rw [List.map_map]; rfl
    · intro p hp
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
      exact_mod_cast (Nat.pos_of_mem_primeFactorsList hm).ne'
  have hsum (l : List ℕ) :
      (l.length : ℝ)*Y - (l.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤
        ((l.filter (fun p => p < y)).map W).sum * Y := by
    induction l with
    | nil => simp
    | cons p l ih =>
      by_cases hpy : p < y
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
          List.filter_cons, decide_eq_true hpy, ite_true]
        have hW : W p * Y = Y - Real.log (p : ℝ) := by
          dsimp [W]
          field_simp
        linarith only [ih, hW]
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
          List.filter_cons, decide_eq_false hpy, Bool.false_eq_true, ite_false]
        have hlogp : Y ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast not_lt.mp hpy)
        linarith only [ih, hlogp]
  have hmain := hsum ℓ
  rw [hlog] at hmain
  have hlogSize := Real.log_lt_log (by positivity : 0 < (n : ℝ)) hsize
  rw [Real.log_rpow (by positivity : 0 < (y : ℝ))] at hlogSize
  have hlt : (ℓ.length : ℝ)*Y < ((r : ℝ)+1)*Y := by
    push_cast at hlogSize
    change Real.log (n : ℝ) < ((r : ℝ)+1-lam)*Y at hlogSize
    have hww := mul_lt_mul_of_pos_right hw hY
    linarith only [hww, hlogSize, hmain]
  have hlen := lt_of_mul_lt_mul_right hlt hY.le
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlen)
