import Mathlib

open scoped Classical

private noncomputable def wmb3_S (a : ℕ → ℝ) (N t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t - i)), a j

private noncomputable def wmb3_D (a : ℕ → ℝ) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc (x - h) (min x N), a j

private noncomputable def wmb3_A (a : ℕ → ℝ) (N m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (min N m), a j

private noncomputable def wmb3_M (a : ℕ → ℝ) (N h m : ℕ) : ℝ :=
  (1 / (h : ℝ)) * ∑ r ∈ Finset.range h, wmb3_A a N (m - r)

private noncomputable def wmb3_d (U : Finset ℕ) (N i : ℕ) : ℝ :=
  if i ∈ Finset.Icc 1 N then
    ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0
  else 0

private lemma wmb3_A_zero (a : ℕ → ℝ) (N : ℕ) : wmb3_A a N 0 = 0 := by
  simp [wmb3_A]

private lemma wmb3_d_nonneg {U : Finset ℕ} {N : ℕ} (hU_sub : U ⊆ Finset.Icc 2 N) (i : ℕ) :
    0 ≤ wmb3_d U N i := by
  dsimp [wmb3_d]
  split_ifs
  · refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (hU_sub hp)).1
      exact Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hp2)
    · exact le_rfl
  · exact le_rfl

private lemma wmb3_b_eq_a_add_d (U : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) :
    (∑ p ∈ U, ∑ j ∈ Finset.Icc 1 N, if p ^ j = i then Real.log (p : ℝ) else 0) - 1 =
      ((if i ∈ U then Real.log (i : ℝ) else 0) - 1) + wmb3_d U N i := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hpow1 : (∑ p ∈ U, if p ^ 1 = i then Real.log (p : ℝ) else 0) =
      if i ∈ U then Real.log (i : ℝ) else 0 := by
    simp only [pow_one]
    by_cases hiU : i ∈ U
    · simp [hiU, eq_comm]
    · simp [hiU, eq_comm]
  have hsum : (∑ p ∈ U, ∑ j ∈ Finset.Icc 1 N, if p ^ j = i then Real.log (p : ℝ) else 0) =
      (if i ∈ U then Real.log (i : ℝ) else 0) +
        ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0 := by
    calc (∑ p ∈ U, ∑ j ∈ Finset.Icc 1 N, if p ^ j = i then Real.log (p : ℝ) else 0)
        = ∑ p ∈ U, ((if p ^ 1 = i then Real.log (p : ℝ) else 0) +
            ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hIcc, Finset.sum_insert hnot]
      _ = (∑ p ∈ U, if p ^ 1 = i then Real.log (p : ℝ) else 0) +
            ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0 :=
              Finset.sum_add_distrib
      _ = _ := by rw [hpow1]
  dsimp [wmb3_d]
  simp only [hi, ite_true]
  rw [hsum]
  ring

private lemma wmb3_S_eq_double_sum (a b : ℕ → ℝ) (N t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t - i)), b j =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        if i + j ≤ t then a i * b j else 0 := by
  have hinner : ∀ i ∈ Finset.Icc 1 N,
      (if i ≤ t then a i * ∑ j ∈ Finset.Icc 1 (min N (t - i)), b j else 0) =
        ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then a i * b j else 0 := by
    intro i _
    by_cases hit : i ≤ t
    · simp only [hit, ite_true, Finset.mul_sum]
      have hs : (Finset.Icc 1 N).filter (fun j => i + j ≤ t) = Finset.Icc 1 (min N (t - i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hs]
    · simp only [hit, ite_false]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [show ¬(i + j ≤ t) by omega, ite_false]
  have houter : Finset.Icc 1 (min N t) = (Finset.Icc 1 N).filter (fun i => i ≤ t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [houter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => hinner i hi

private lemma wmb3_S_add_eq (a b d : ℕ → ℝ) (N t : ℕ)
    (hb : ∀ i ∈ Finset.Icc 1 N, b i = a i + d i) :
    wmb3_S b N t - wmb3_S a N t =
      2 * ∑ i ∈ Finset.Icc 1 N, d i * wmb3_A a N (t - i) + wmb3_S d N t := by
  have h1 : wmb3_S b N t =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        if i + j ≤ t then (a i + d i) * (a j + d j) else 0 := by
    rw [wmb3_S, wmb3_S_eq_double_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    split_ifs <;> simp [hb i hi, hb j hj]
  have h2 : wmb3_S a N t =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then a i * a j else 0 :=
    wmb3_S_eq_double_sum a a N t
  have h3 : wmb3_S d N t =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then d i * d j else 0 :=
    wmb3_S_eq_double_sum d d N t
  have hda : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, (if i + j ≤ t then d i * a j else 0) =
      ∑ i ∈ Finset.Icc 1 N, d i * wmb3_A a N (t - i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hit : i ≤ t
    · have hs : (Finset.Icc 1 N).filter (fun j => i + j ≤ t) = Finset.Icc 1 (min N (t - i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc ∑ j ∈ Finset.Icc 1 N, (if i + j ≤ t then d i * a j else 0)
          = d i * ∑ j ∈ Finset.Icc 1 N, (if i + j ≤ t then a j else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
        _ = d i * ∑ j ∈ (Finset.Icc 1 N).filter (fun j => i + j ≤ t), a j := by
              rw [Finset.sum_filter]
        _ = d i * wmb3_A a N (t - i) := by rw [hs, wmb3_A]
    · rw [show t - i = 0 by omega, wmb3_A_zero, mul_zero]
      exact Finset.sum_eq_zero fun j _ => by simp only [show ¬(i + j ≤ t) by omega, ite_false]
  have had : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, (if i + j ≤ t then a i * d j else 0) =
      ∑ i ∈ Finset.Icc 1 N, d i * wmb3_A a N (t - i) := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 N, (if i + j ≤ t then a i * d j else 0)
        = ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 N, (if j + i ≤ t then d j * a i else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [add_comm i j, mul_comm (a i) (d j)]
      _ = ∑ i ∈ Finset.Icc 1 N, d i * wmb3_A a N (t - i) := hda
  have hsplit : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
      (if i + j ≤ t then (a i + d i) * (a j + d j) else 0) =
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then a i * a j else 0) +
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then d i * a j else 0) +
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then a i * d j else 0) +
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, if i + j ≤ t then d i * d j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1, hsplit, ← h2, ← h3, hda, had]
  ring

private lemma wmb3_A_sub_eq_D (a : ℕ → ℝ) (N h x : ℕ) :
    wmb3_A a N x - wmb3_A a N (x - h) = wmb3_D a N h x := by
  have hA1 : wmb3_A a N x = ∑ j ∈ Finset.Icc 1 N, if j ≤ x then a j else 0 := by
    have hs : (Finset.Icc 1 N).filter (fun j => j ≤ x) = Finset.Icc 1 (min N x) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [wmb3_A, ← hs, Finset.sum_filter]
  have hA2 : wmb3_A a N (x - h) = ∑ j ∈ Finset.Icc 1 N, if j ≤ x - h then a j else 0 := by
    have hs : (Finset.Icc 1 N).filter (fun j => j ≤ x - h) = Finset.Icc 1 (min N (x - h)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [wmb3_A, ← hs, Finset.sum_filter]
  have hD : wmb3_D a N h x = ∑ j ∈ Finset.Icc 1 N, if x - h < j ∧ j ≤ x then a j else 0 := by
    have hs : (Finset.Icc 1 N).filter (fun j => x - h < j ∧ j ≤ x) = Finset.Ioc (x - h) (min x N) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [wmb3_D, ← hs, Finset.sum_filter]
  rw [hA1, hA2, hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : j ≤ x <;> by_cases h2 : j ≤ x - h
  · simp [h1, h2, not_lt.mpr h2]
  · simp [h1, h2, lt_of_not_ge h2]
  · exact absurd (le_trans h2 (Nat.sub_le x h)) h1
  · simp [h1, h2]

private lemma wmb3_D_zero (a : ℕ → ℝ) (N h : ℕ) : wmb3_D a N h 0 = 0 := by
  simp [wmb3_D]

private lemma wmb3_D_gt (a : ℕ → ℝ) {N h x : ℕ} (hh : h ≤ N) (hx : 2 * N < x) :
    wmb3_D a N h x = 0 := by
  dsimp [wmb3_D]
  have hempty : Finset.Ioc (x - h) (min x N) = ∅ := by
    ext j
    simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.sum_empty]

private lemma wmb3_d_l1 {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 2 N)
    (hU_cnt : ∀ x : ℝ, 2 ≤ x →
      (((U.filter fun i : ℕ => (i : ℝ) ≤ x).card : ℝ) ≤ B * x / Real.log (2 * x))) :
    ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i ≤ 2 * B * Real.sqrt N := by
  have hswap : ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i =
      ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j ∈ Finset.Icc 1 N then Real.log (p : ℝ) else 0 := by
    calc ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i
        = ∑ i ∈ Finset.Icc 1 N, ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N,
            if p ^ j = i then Real.log (p : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              dsimp [wmb3_d]
              simp only [hi, ite_true]
      _ = ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, ∑ i ∈ Finset.Icc 1 N,
            if p ^ j = i then Real.log (p : ℝ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N,
            if p ^ j ∈ Finset.Icc 1 N then Real.log (p : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [eq_comm (a := p ^ j), Finset.sum_ite_eq']
  have hp_bd : ∀ p ∈ U,
      (∑ j ∈ Finset.Icc 2 N, if p ^ j ∈ Finset.Icc 1 N then Real.log (p : ℝ) else 0) ≤
        if (p : ℝ) ≤ Real.sqrt N then Real.log (N : ℝ) else 0 := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (hU_sub hp)).1
    have hp_real2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    let J := (Finset.Icc 2 N).filter (fun j => p ^ j ∈ Finset.Icc 1 N)
    have hsumJ : (∑ j ∈ Finset.Icc 2 N, if p ^ j ∈ Finset.Icc 1 N then Real.log (p : ℝ) else 0) =
        (J.card : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_filter]
      simp [J, Finset.sum_const, nsmul_eq_mul]
    rw [hsumJ]
    by_cases hpsq : (p : ℝ) ≤ Real.sqrt N
    · simp only [hpsq, ite_true]
      have hJsub : J ⊆ Finset.Icc 1 (Nat.floor (Real.log (N : ℝ) / Real.log (p : ℝ))) := by
        intro j hj
        have hjI := (Finset.mem_filter.mp hj).1
        have hpjI := (Finset.mem_filter.mp hj).2
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hjI).1
        have hpjN : p ^ j ≤ N := (Finset.mem_Icc.mp hpjI).2
        have hpj_le : ((p : ℝ) ^ j) ≤ (N : ℝ) := by exact_mod_cast hpjN
        have hN_pos : (0 : ℝ) < N := by positivity
        have hlog_le : (j : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (pow_pos (by linarith) j) hpj_le
        have hj_div : (j : ℝ) ≤ Real.log (N : ℝ) / Real.log (p : ℝ) :=
          (le_div_iff₀ hlogp_pos).mpr hlog_le
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hj_div⟩
      have hcard : (J.card : ℝ) ≤ Real.log (N : ℝ) / Real.log (p : ℝ) := by
        have hc : J.card ≤ Nat.floor (Real.log (N : ℝ) / Real.log (p : ℝ)) := by
          simpa using (Finset.card_le_card hJsub)
        have hnonneg : 0 ≤ Real.log (N : ℝ) / Real.log (p : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlogp_pos.le
        exact (Nat.cast_le (α := ℝ)).mpr hc |>.trans (Nat.floor_le hnonneg)
      calc (J.card : ℝ) * Real.log (p : ℝ)
          ≤ (Real.log (N : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hcard hlogp_pos.le
        _ = Real.log (N : ℝ) := div_mul_cancel₀ _ hlogp_pos.ne'
    · simp only [hpsq, ite_false]
      have hJempty : J = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hpjN : p ^ j ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).2).2
        have hp2N : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hj2) hpjN
        have hp_le : (p : ℝ) ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ p)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hp2N)
        exact hpsq hp_le
      simp [hJempty]
  have hsum_le : ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i ≤
      ((U.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt N).card : ℝ) * Real.log (N : ℝ) := by
    rw [hswap]
    calc ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, (if p ^ j ∈ Finset.Icc 1 N then Real.log (p : ℝ) else 0)
        ≤ ∑ p ∈ U, (if (p : ℝ) ≤ Real.sqrt N then Real.log (N : ℝ) else 0) :=
            Finset.sum_le_sum fun p hp => hp_bd p hp
      _ = ((U.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt N).card : ℝ) * Real.log (N : ℝ) := by
            rw [← Finset.sum_filter]
            simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt N := by
    have h16 : (4 : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ N)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt h16
  have hlog_pos : 0 < Real.log (2 * Real.sqrt N) := Real.log_pos (by linarith)
  have hlog_ratio : Real.log (N : ℝ) ≤ 2 * Real.log (2 * Real.sqrt N) := by
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsq_eq : (2 * Real.sqrt N) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      norm_num
    rw [show (2 : ℝ) * Real.log (2 * Real.sqrt N) = ((2 : ℕ) : ℝ) * Real.log (2 * Real.sqrt N) by norm_num,
      ← Real.log_pow, hsq_eq]
    exact Real.log_le_log hN_pos (by linarith)
  have hU_bd := hU_cnt (Real.sqrt N) (by linarith)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i
      ≤ ((U.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt N).card : ℝ) * Real.log (N : ℝ) := hsum_le
    _ ≤ (B * Real.sqrt N / Real.log (2 * Real.sqrt N)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hU_bd hlogN_nonneg
    _ = B * Real.sqrt N * (Real.log (N : ℝ) / Real.log (2 * Real.sqrt N)) := by ring
    _ ≤ B * Real.sqrt N * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (div_le_iff₀ hlog_pos).mpr (by linarith)
    _ = 2 * B * Real.sqrt N := by ring

private lemma wmb3_quad_bound {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 2 N)
    (hU_cnt : ∀ x : ℝ, 2 ≤ x →
      (((U.filter fun i : ℕ => (i : ℝ) ≤ x).card : ℝ) ≤ B * x / Real.log (2 * x)))
    (t : ℕ) :
    0 ≤ wmb3_S (wmb3_d U N) N t ∧ wmb3_S (wmb3_d U N) N t ≤ 4 * B ^ 2 * N := by
  have hd_nonneg := wmb3_d_nonneg hU_sub
  have hl1 := wmb3_d_l1 hB hN hU_sub hU_cnt
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hd_nonneg i) (Finset.sum_nonneg fun j _ => hd_nonneg j)
  · calc wmb3_S (wmb3_d U N) N t
        ≤ ∑ i ∈ Finset.Icc 1 (min N t),
            wmb3_d U N i * ∑ j ∈ Finset.Icc 1 N, wmb3_d U N j := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hd_nonneg i)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hd_nonneg j
              exact Finset.Icc_subset_Icc_right (min_le_left N (t - i))
      _ ≤ (∑ i ∈ Finset.Icc 1 N, wmb3_d U N i) * (∑ j ∈ Finset.Icc 1 N, wmb3_d U N j) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => hd_nonneg j)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hd_nonneg i
            exact Finset.Icc_subset_Icc_right (min_le_left N t)
      _ ≤ (2 * B * Real.sqrt N) * (2 * B * Real.sqrt N) :=
            mul_le_mul hl1 hl1 (Finset.sum_nonneg fun j _ => hd_nonneg j) (by positivity)
      _ = 4 * B ^ 2 * (Real.sqrt N) ^ 2 := by ring
      _ = 4 * B ^ 2 * N := by rw [Real.sq_sqrt (by positivity)]

private lemma wmb3_pow_add_ge (a b j : ℕ) (hj : 1 ≤ j) : a ^ j + b ^ j ≤ (a + b) ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have ih' := ih hk
        calc a ^ (k + 1) + b ^ (k + 1)
            = a * a ^ k + b * b ^ k := by ring
          _ ≤ (a + b) * a ^ k + (a + b) * b ^ k := by
              refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right a b))
                (Nat.mul_le_mul_right _ (Nat.le_add_left b a))
          _ = (a + b) * (a ^ k + b ^ k) := by ring
          _ ≤ (a + b) * (a + b) ^ k := Nat.mul_le_mul_left _ ih'
          _ = (a + b) ^ (k + 1) := by ring

private lemma wmb3_d_interval_bound {N h : ℕ} (hN : 16 ≤ N) (hh : 1 ≤ h) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 2 N) (a_lo : ℕ) :
    ∑ i ∈ Finset.Ioc a_lo (a_lo + h), wmb3_d U N i ≤ 4 * Real.sqrt h * (Real.log N) ^ 2 := by
  have hswap : ∑ i ∈ Finset.Ioc a_lo (a_lo + h), wmb3_d U N i =
      ∑ j ∈ Finset.Icc 2 N, ∑ p ∈ U,
        if p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N then Real.log (p : ℝ) else 0 := by
    have hsplit : ∑ i ∈ Finset.Ioc a_lo (a_lo + h), wmb3_d U N i =
        ∑ i ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N,
          ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0 := by
      change (∑ i ∈ Finset.Ioc a_lo (a_lo + h),
        if i ∈ Finset.Icc 1 N then
          ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, if p ^ j = i then Real.log (p : ℝ) else 0
        else 0) = _
      rw [← Finset.sum_filter]
      have hinter : (Finset.Ioc a_lo (a_lo + h)).filter (fun i => i ∈ Finset.Icc 1 N) =
          Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N := by
        ext i; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hinter]
    rw [hsplit, Finset.sum_comm]
    calc ∑ p ∈ U, ∑ i ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N,
          ∑ j ∈ Finset.Icc 2 N, (if p ^ j = i then Real.log (p : ℝ) else 0)
        = ∑ p ∈ U, ∑ j ∈ Finset.Icc 2 N, ∑ i ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N,
            (if p ^ j = i then Real.log (p : ℝ) else 0) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 2 N, ∑ p ∈ U, ∑ i ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N,
            (if p ^ j = i then Real.log (p : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
            simp only [eq_comm (a := p ^ j), Finset.sum_ite_eq']
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hj_bound : ∀ j ∈ Finset.Icc 2 N,
      (∑ p ∈ U, if p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N then Real.log (p : ℝ) else 0) ≤
        if j ≤ Nat.log 2 N then 2 * Real.sqrt h * Real.log (N : ℝ) else 0 := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    let P := U.filter (fun p => p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N)
    by_cases hjlog : j ≤ Nat.log 2 N
    · simp only [hjlog, ite_true]
      have hP_sum : (∑ p ∈ U, if p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N then
            Real.log (p : ℝ) else 0) ≤ (P.card : ℝ) * Real.log (N : ℝ) := by
        rw [← Finset.sum_filter]
        calc ∑ p ∈ P, Real.log (p : ℝ)
            ≤ ∑ _p ∈ P, Real.log (N : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpI := hU_sub (Finset.mem_filter.mp hp).1
                have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpI).1
                have hpN : p ≤ N := (Finset.mem_Icc.mp hpI).2
                exact Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpN)
          _ = (P.card : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hP_card : (P.card : ℝ) ≤ 2 * Real.sqrt h := by
        by_cases hPe : P.Nonempty
        · let p₀ := P.min' hPe
          have hp₀_mem : p₀ ∈ P := P.min'_mem hPe
          have hP_sub : P ⊆ Finset.Ico p₀ (p₀ + (Nat.sqrt h + 1)) := by
            intro p hp
            refine Finset.mem_Ico.mpr ⟨P.min'_le p hp, ?_⟩
            by_contra hnot
            have hle : p₀ + (Nat.sqrt h + 1) ≤ p := le_of_not_gt hnot
            have hpow1 : (p₀ + (Nat.sqrt h + 1)) ^ j ≤ p ^ j := Nat.pow_le_pow_left hle j
            have hpow2 : p₀ ^ j + (Nat.sqrt h + 1) ^ j ≤ (p₀ + (Nat.sqrt h + 1)) ^ j :=
              wmb3_pow_add_ge p₀ (Nat.sqrt h + 1) j (by omega)
            have hpow3 : (Nat.sqrt h + 1) ^ 2 ≤ (Nat.sqrt h + 1) ^ j :=
              Nat.pow_le_pow_right (by omega) hj2
            have hsq : h < (Nat.sqrt h + 1) ^ 2 := by
              simpa [pow_two] using Nat.lt_succ_sqrt h
            have ha₀ : a_lo < p₀ ^ j :=
              (Finset.mem_Ioc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp₀_mem).2).1).1
            have hp_hi : p ^ j ≤ a_lo + h :=
              (Finset.mem_Ioc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hp).2).1).2
            omega
          have hcard_nat : P.card ≤ Nat.sqrt h + 1 := by
            simpa using (Finset.card_le_card hP_sub)
          have hsq1_real : (1 : ℝ) ≤ (Nat.sqrt h : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hh
          have hsq_real : (Nat.sqrt h : ℝ) ≤ Real.sqrt h := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Nat.sqrt h)]
            exact Real.sqrt_le_sqrt (by exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le h))
          have hcard_real : (P.card : ℝ) ≤ (Nat.sqrt h : ℝ) + 1 := by exact_mod_cast hcard_nat
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hPe]
          simp [Real.sqrt_nonneg]
      exact hP_sum.trans (mul_le_mul_of_nonneg_right hP_card hlogN_nonneg)
    · simp only [hjlog, ite_false]
      refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (hU_sub hp)).1
      have hbad : ¬ (p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N) := by
        intro hmem
        have hpjN : p ^ j ≤ N := (Finset.mem_Icc.mp (Finset.mem_inter.mp hmem).2).2
        have h2jN : 2 ^ j ≤ N := le_trans (Nat.pow_le_pow_left hp2 j) hpjN
        have hj_le : j ≤ Nat.log 2 N := by
          by_contra hgt
          have hlt : Nat.log 2 N + 1 ≤ j := lt_of_not_ge hgt
          have : N < 2 ^ j :=
            lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N)
              (Nat.pow_le_pow_right (by norm_num) hlt)
          omega
        exact hjlog hj_le
      simp only [hbad, ite_false]
  have hlog2_N : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      push_cast at hpow
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  rw [hswap]
  calc ∑ j ∈ Finset.Icc 2 N, ∑ p ∈ U,
        (if p ^ j ∈ Finset.Ioc a_lo (a_lo + h) ∩ Finset.Icc 1 N then Real.log (p : ℝ) else 0)
      ≤ ∑ j ∈ Finset.Icc 2 N, if j ≤ Nat.log 2 N then 2 * Real.sqrt h * Real.log (N : ℝ) else 0 :=
          Finset.sum_le_sum fun j hj => hj_bound j hj
    _ = (((Finset.Icc 2 N).filter fun j => j ≤ Nat.log 2 N).card : ℝ) *
          (2 * Real.sqrt h * Real.log (N : ℝ)) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.log 2 N : ℝ) * (2 * Real.sqrt h * Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : (Finset.Icc 2 N).filter (fun j => j ≤ Nat.log 2 N) ⊆
              Finset.Icc 1 (Nat.log 2 N) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
            omega
          exact_mod_cast (by simpa using Finset.card_le_card hsub :
            ((Finset.Icc 2 N).filter (fun j => j ≤ Nat.log 2 N)).card ≤ Nat.log 2 N)
    _ ≤ (2 * Real.log (N : ℝ)) * (2 * Real.sqrt h * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog2_N (by positivity)
    _ = 4 * Real.sqrt h * (Real.log (N : ℝ)) ^ 2 := by ring

private lemma wmb3_D_eq_A (a : ℕ → ℝ) {N x : ℕ} (hx : x ∈ Finset.Icc 1 N) :
    wmb3_D a N N x = wmb3_A a N x := by
  have hxN : x ≤ N := (Finset.mem_Icc.mp hx).2
  dsimp [wmb3_D, wmb3_A]
  rw [Nat.sub_eq_zero_of_le hxN, min_eq_left hxN, min_eq_right hxN]
  have hI : Finset.Ioc 0 x = Finset.Icc 1 x := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hI]

private lemma wmb3_A_sq_sum {a : ℕ → ℝ} {B : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) ≤
        B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2) :
    ∑ x ∈ Finset.Icc 1 N, (wmb3_A a N x) ^ 2 ≤ B * N ^ 2 * (Real.log 2) ^ 2 := by
  have hEN := hE N hN le_rfl
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hlog : 2 * (N : ℝ) / (N : ℝ) = 2 := by field_simp [hN_ne]
  rw [hlog] at hEN
  calc ∑ x ∈ Finset.Icc 1 N, (wmb3_A a N x) ^ 2
      = ∑ x ∈ Finset.Icc 1 N, (wmb3_D a N N x) ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => by rw [wmb3_D_eq_A a hx]
    _ ≤ ∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N N x) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun x _ _ => sq_nonneg _
    _ ≤ B * N * N * Real.log 2 ^ 2 := hEN
    _ = B * N ^ 2 * (Real.log 2) ^ 2 := by ring

private lemma wmb3_log2_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma wmb3_A_N_bound {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N)
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) ≤
        B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2) :
    |wmb3_A a N N| ≤ 2 * Real.sqrt B * Real.sqrt N := by
  have hEN := hE N (by omega) le_rfl
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hlog : 2 * (N : ℝ) / (N : ℝ) = 2 := by field_simp [hN_ne]
  rw [hlog] at hEN
  have hk_id : ∀ k ∈ Finset.Icc 1 N,
      wmb3_D a N N k + wmb3_D a N N (N + k) = wmb3_A a N N := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkN := (Finset.mem_Icc.mp hk).2
    have hD1 : wmb3_D a N N k = wmb3_A a N k := wmb3_D_eq_A a hk
    have hD2 : wmb3_D a N N (N + k) = wmb3_A a N (N + k) - wmb3_A a N k := by
      have := wmb3_A_sub_eq_D a N N (N + k)
      rw [show N + k - N = k by omega] at this
      exact this.symm
    have hAN : wmb3_A a N (N + k) = wmb3_A a N N := by
      dsimp [wmb3_A]
      rw [min_eq_left (by omega), min_eq_left le_rfl]
    rw [hD1, hD2, hAN]
    ring
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 N, (wmb3_D a N N k) ^ 2) +
        (∑ k ∈ Finset.Icc 1 N, (wmb3_D a N N (N + k)) ^ 2) =
      ∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N N x) ^ 2 := by
    have hshift : ∑ k ∈ Finset.Icc 1 N, (wmb3_D a N N (N + k)) ^ 2 =
        ∑ x ∈ Finset.Icc (N + 1) (2 * N), (wmb3_D a N N x) ^ 2 := by
      refine Finset.sum_nbij' (fun k => N + k) (fun x => x - N) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      · intro k hk; omega
      · intro x hx; simp only [Finset.mem_Icc] at hx; omega
      · intro k _; rfl
    rw [hshift]
    have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) = Finset.Icc 1 (2 * N) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hsq_sum : (N : ℝ) * (wmb3_A a N N) ^ 2 ≤ 2 * B * N ^ 2 * (Real.log 2) ^ 2 := by
    calc (N : ℝ) * (wmb3_A a N N) ^ 2
        = ∑ _k ∈ Finset.Icc 1 N, (wmb3_A a N N) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 N,
            (2 * (wmb3_D a N N k) ^ 2 + 2 * (wmb3_D a N N (N + k)) ^ 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [← hk_id k hk]
              nlinarith [sq_nonneg (wmb3_D a N N k - wmb3_D a N N (N + k))]
      _ = 2 * ((∑ k ∈ Finset.Icc 1 N, (wmb3_D a N N k) ^ 2) +
            ∑ k ∈ Finset.Icc 1 N, (wmb3_D a N N (N + k)) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = 2 * ∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N N x) ^ 2 := by rw [hsum_split]
      _ ≤ 2 * (B * N * N * Real.log 2 ^ 2) := mul_le_mul_of_nonneg_left hEN (by norm_num)
      _ = 2 * B * N ^ 2 * (Real.log 2) ^ 2 := by ring
  have hlog_sq : (Real.log 2) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [wmb3_log2_lt_one]
  have hNpos : (0 : ℝ) < N := by positivity
  have hsq_bd : (wmb3_A a N N) ^ 2 ≤ (2 * Real.sqrt B * Real.sqrt N) ^ 2 := by
    have hdiv : (wmb3_A a N N) ^ 2 ≤ 2 * B * N * (Real.log 2) ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hNpos]
      nlinarith [hsq_sum]
    calc (wmb3_A a N N) ^ 2 ≤ 2 * B * N * (Real.log 2) ^ 2 := hdiv
      _ ≤ 2 * B * N * 1 := mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ ≤ 4 * B * N := by linarith [mul_pos hB hNpos]
      _ = (2 * Real.sqrt B * Real.sqrt N) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hNpos.le]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_bd (by positivity))

private lemma wmb3_M_top_bound {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N)
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) ≤
        B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2)
    {m : ℕ} (_hm : m ≤ 2 * N) :
    |wmb3_M a N (2 ^ Nat.log 2 N) m| ≤ 4 * Real.sqrt B * Real.sqrt N := by
  let K := Nat.log 2 N
  let R := Finset.range (2 ^ K)
  let R1 := R.filter (fun r => 1 ≤ m - r ∧ m - r ≤ N)
  let R2 := R.filter (fun r => N < m - r)
  have h2K_pos : (0 : ℝ) < (2 ^ K : ℕ) := by positivity
  have hsum_abs : |∑ r ∈ R, wmb3_A a N (m - r)| ≤
      (∑ r ∈ R1, |wmb3_A a N (m - r)|) + ∑ r ∈ R2, |wmb3_A a N (m - r)| := by
    have hsplit : ∑ r ∈ R, wmb3_A a N (m - r) =
        (∑ r ∈ R1, wmb3_A a N (m - r)) + ∑ r ∈ R2, wmb3_A a N (m - r) := by
      have hsub : ∀ r ∈ R, wmb3_A a N (m - r) =
          (if 1 ≤ m - r ∧ m - r ≤ N then wmb3_A a N (m - r) else 0) +
          (if N < m - r then wmb3_A a N (m - r) else 0) := by
        intro r _
        split_ifs with h1 h2
        · omega
        · ring
        · ring
        · have hz : m - r = 0 := by omega
          simp [hz, wmb3_A_zero]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _))
  have hR1_sq : (∑ r ∈ R1, |wmb3_A a N (m - r)|) ^ 2 ≤
      (2 ^ K : ℝ) * (B * N ^ 2 * (Real.log 2) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R1 (fun _ => (1 : ℝ)) (fun r => |wmb3_A a N (m - r)|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : (R1.card : ℝ) ≤ (2 ^ K : ℕ) := by
      exact_mod_cast (Finset.card_filter_le R _).trans (by simp [R])
    have hinj : ∑ r ∈ R1, (wmb3_A a N (m - r)) ^ 2 ≤ ∑ x ∈ Finset.Icc 1 N, (wmb3_A a N x) ^ 2 := by
      refine Finset.sum_le_sum_of_injOn (fun r => m - r) ?_ ?_ ?_ fun _ _ _ => sq_nonneg _
      · intro r1 hr1 r2 hr2 heq
        have h1 := (Finset.mem_filter.mp hr1).2.1
        have h2 := (Finset.mem_filter.mp hr2).2.1
        dsimp only at heq
        omega
      · exact Finset.image_subset_iff.mpr fun r hr => Finset.mem_Icc.mpr (Finset.mem_filter.mp hr).2
      · intro _ _; exact le_rfl
    have hAsq := wmb3_A_sq_sum (by omega) hE
    calc (∑ r ∈ R1, |wmb3_A a N (m - r)|) ^ 2
        ≤ (R1.card : ℝ) * ∑ r ∈ R1, (wmb3_A a N (m - r)) ^ 2 := hcs
      _ ≤ ((2 ^ K : ℕ) : ℝ) * (B * N ^ 2 * (Real.log 2) ^ 2) := by
            refine mul_le_mul hcard (hinj.trans hAsq) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
      _ = (2 ^ K : ℝ) * (B * N ^ 2 * (Real.log 2) ^ 2) := by push_cast; rfl
  have hR1_bd : (1 / (2 ^ K : ℝ)) * ∑ r ∈ R1, |wmb3_A a N (m - r)| ≤
      2 * Real.sqrt B * Real.sqrt N := by
    have hlt : N < 2 * 2 ^ K := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      simpa [K, Nat.pow_succ, mul_comm] using this
    have hlt_r : (N : ℝ) ≤ 2 * (2 ^ K : ℝ) := by
      have : (N : ℝ) < ((2 * 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    have hlog_sq : (Real.log 2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [wmb3_log2_lt_one]
    have hsq : ((1 / (2 ^ K : ℝ)) * ∑ r ∈ R1, |wmb3_A a N (m - r)|) ^ 2 ≤
        (2 * Real.sqrt B * Real.sqrt N) ^ 2 := by
      calc ((1 / (2 ^ K : ℝ)) * ∑ r ∈ R1, |wmb3_A a N (m - r)|) ^ 2
          = (1 / (2 ^ K : ℝ) ^ 2) * (∑ r ∈ R1, |wmb3_A a N (m - r)|) ^ 2 := by ring
        _ ≤ (1 / (2 ^ K : ℝ) ^ 2) * ((2 ^ K : ℝ) * (B * N ^ 2 * (Real.log 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hR1_sq (by positivity)
        _ = B * ((N : ℝ) / (2 ^ K : ℝ)) * N * (Real.log 2) ^ 2 := by
            field_simp [h2K_pos.ne']
        _ ≤ B * 2 * N * 1 := by
            refine mul_le_mul ?_ hlog_sq (by positivity) (by positivity)
            have hdiv2 : (N : ℝ) / (2 ^ K : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr hlt_r
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv2 hB.le) (by positivity)
        _ ≤ 4 * B * N := by linarith [mul_pos hB (by positivity : (0 : ℝ) < N)]
        _ = (2 * Real.sqrt B * Real.sqrt N) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt (by positivity)]; ring
    have hnonneg : 0 ≤ (1 / (2 ^ K : ℝ)) * ∑ r ∈ R1, |wmb3_A a N (m - r)| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hR2_bd : (1 / (2 ^ K : ℝ)) * ∑ r ∈ R2, |wmb3_A a N (m - r)| ≤
      2 * Real.sqrt B * Real.sqrt N := by
    have hAN := wmb3_A_N_bound hB hN hE
    have hterm : ∑ r ∈ R2, |wmb3_A a N (m - r)| ≤ (2 ^ K : ℝ) * (2 * Real.sqrt B * Real.sqrt N) := by
      calc ∑ r ∈ R2, |wmb3_A a N (m - r)|
          = ∑ _r ∈ R2, |wmb3_A a N N| := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrN : N < m - r := (Finset.mem_filter.mp hr).2
              simp only [wmb3_A, min_eq_left hrN.le, min_eq_left le_rfl]
        _ ≤ ∑ _r ∈ R2, (2 * Real.sqrt B * Real.sqrt N) := Finset.sum_le_sum fun _ _ => hAN
        _ = (R2.card : ℝ) * (2 * Real.sqrt B * Real.sqrt N) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ K : ℝ) * (2 * Real.sqrt B * Real.sqrt N) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : R2.card ≤ 2 ^ K := (Finset.card_filter_le R _).trans (by simp [R])
              exact_mod_cast hc
    calc (1 / (2 ^ K : ℝ)) * ∑ r ∈ R2, |wmb3_A a N (m - r)|
        ≤ (1 / (2 ^ K : ℝ)) * ((2 ^ K : ℝ) * (2 * Real.sqrt B * Real.sqrt N)) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = 2 * Real.sqrt B * Real.sqrt N := by
            have hne : ((2 ^ K : ℕ) : ℝ) ≠ 0 := h2K_pos.ne'
            push_cast at hne ⊢
            field_simp [hne]
  dsimp [wmb3_M]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((2 ^ K : ℕ) : ℝ))]
  calc (1 / ((2 ^ K : ℕ) : ℝ)) * |∑ r ∈ R, wmb3_A a N (m - r)|
      ≤ (1 / (2 ^ K : ℝ)) *
          ((∑ r ∈ R1, |wmb3_A a N (m - r)|) + ∑ r ∈ R2, |wmb3_A a N (m - r)|) := by
            push_cast; exact mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (1 / (2 ^ K : ℝ)) * (∑ r ∈ R1, |wmb3_A a N (m - r)|) +
          (1 / (2 ^ K : ℝ)) * (∑ r ∈ R2, |wmb3_A a N (m - r)|) := by ring
    _ ≤ 2 * Real.sqrt B * Real.sqrt N + 2 * Real.sqrt B * Real.sqrt N := add_le_add hR1_bd hR2_bd
    _ = 4 * Real.sqrt B * Real.sqrt N := by ring

private lemma wmb3_top_term_bound {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N)
    {U : Finset ℕ} (hU_sub : U ⊆ Finset.Icc 2 N)
    (hU_cnt : ∀ x : ℝ, 2 ≤ x →
      (((U.filter fun i : ℕ => (i : ℝ) ≤ x).card : ℝ) ≤ B * x / Real.log (2 * x)))
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) ≤
        B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2)
    {t : ℕ} (ht : t ≤ 2 * N) :
    |∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)| ≤
      8 * B * Real.sqrt B * N := by
  have hd_nonneg := wmb3_d_nonneg hU_sub
  have hl1 := wmb3_d_l1 hB hN hU_sub hU_cnt
  calc |∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)|
      ≤ ∑ i ∈ Finset.Icc 1 N, |wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * |wmb3_M a N (2 ^ Nat.log 2 N) (t - i)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hd_nonneg i)]
    _ ≤ ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * (4 * Real.sqrt B * Real.sqrt N) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (wmb3_M_top_bound hB hN hE (by omega)) (hd_nonneg i)
    _ = (∑ i ∈ Finset.Icc 1 N, wmb3_d U N i) * (4 * Real.sqrt B * Real.sqrt N) := by
          rw [← Finset.sum_mul]
    _ ≤ (2 * B * Real.sqrt N) * (4 * Real.sqrt B * Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
    _ = 8 * B * Real.sqrt B * (Real.sqrt N) ^ 2 := by ring
    _ = 8 * B * Real.sqrt B * N := by rw [Real.sq_sqrt (by positivity)]

private lemma wmb3_M_sub_M_two (a : ℕ → ℝ) (N : ℕ) {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    wmb3_M a N h m - wmb3_M a N (2 * h) m =
      (1 / (2 * (h : ℝ))) * ∑ r ∈ Finset.range h, wmb3_D a N h (m - r) := by
  have hh_ne : (h : ℝ) ≠ 0 := by positivity
  have hsplit : ∑ r ∈ Finset.range (2 * h), wmb3_A a N (m - r) =
      (∑ r ∈ Finset.range h, wmb3_A a N (m - r)) +
        ∑ r ∈ Finset.range h, wmb3_A a N (m - r - h) := by
    rw [show 2 * h = h + h by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.sub_sub, add_comm h r]
  dsimp [wmb3_M]
  push_cast
  rw [hsplit]
  calc (1 / (h : ℝ)) * (∑ r ∈ Finset.range h, wmb3_A a N (m - r)) -
        (1 / (2 * (h : ℝ))) * ((∑ r ∈ Finset.range h, wmb3_A a N (m - r)) +
          ∑ r ∈ Finset.range h, wmb3_A a N (m - r - h))
      = (1 / (2 * (h : ℝ))) *
          ((∑ r ∈ Finset.range h, wmb3_A a N (m - r)) -
            ∑ r ∈ Finset.range h, wmb3_A a N (m - r - h)) := by ring
    _ = (1 / (2 * (h : ℝ))) *
          ∑ r ∈ Finset.range h, (wmb3_A a N (m - r) - wmb3_A a N (m - r - h)) := by
            rw [← Finset.sum_sub_distrib]
    _ = (1 / (2 * (h : ℝ))) * ∑ r ∈ Finset.range h, wmb3_D a N h (m - r) := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => wmb3_A_sub_eq_D a N h (m - r)

private lemma wmb3_M_telescope (a : ℕ → ℝ) (N K m : ℕ) :
    wmb3_A a N m = wmb3_M a N (2 ^ K) m +
      ∑ j ∈ Finset.range K, (wmb3_M a N (2 ^ j) m - wmb3_M a N (2 ^ (j + 1)) m) := by
  have htel := Finset.sum_range_sub' (fun j => wmb3_M a N (2 ^ j) m) K
  have hM1 : wmb3_M a N (2 ^ 0) m = wmb3_A a N m := by
    simp [wmb3_M]
  linarith

private lemma wmb3_dyadic_step_bound {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B) {N h : ℕ} (hN : 16 ≤ N)
    (hh1 : 1 ≤ h) (hhN : h ≤ N) {U : Finset ℕ} (hU_sub : U ⊆ Finset.Icc 2 N)
    (hU_cnt : ∀ x : ℝ, 2 ≤ x →
      (((U.filter fun i : ℕ => (i : ℝ) ≤ x).card : ℝ) ≤ B * x / Real.log (2 * x)))
    (hE : ∀ h' : ℕ, 1 ≤ h' → h' ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h' x) ^ 2) ≤
        B * h' * N * Real.log (2 * (N : ℝ) / h') ^ 2)
    {t : ℕ} (ht : t ≤ 2 * N) :
    |∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * (wmb3_M a N h (t - i) - wmb3_M a N (2 * h) (t - i))| ≤
      2 * B * Real.sqrt (Real.sqrt ((h : ℝ) / N)) * N * Real.log N *
        Real.log (2 * (N : ℝ) / h) := by
  let W : ℕ → ℝ := fun x => ∑ r ∈ Finset.range h, if x + r < t then wmb3_d U N (t - x - r) else 0
  have hd_nonneg := wmb3_d_nonneg hU_sub
  have hW_nonneg : ∀ x, 0 ≤ W x := fun x =>
    Finset.sum_nonneg fun r _ => by split_ifs; exact hd_nonneg _; exact le_rfl
  have hrewrite :
      ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * (wmb3_M a N h (t - i) - wmb3_M a N (2 * h) (t - i)) =
        (1 / (2 * (h : ℝ))) * ∑ x ∈ Finset.Icc 1 (2 * N), W x * wmb3_D a N h x := by
    have hstep1 :
        ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * (wmb3_M a N h (t - i) - wmb3_M a N (2 * h) (t - i)) =
          (1 / (2 * (h : ℝ))) * ∑ i ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range h,
            wmb3_d U N i * wmb3_D a N h (t - i - r) := by
      simp_rw [wmb3_M_sub_M_two a N hh1, ← mul_assoc, mul_comm _ (1 / (2 * (h : ℝ))), mul_assoc,
        ← Finset.mul_sum]
    rw [hstep1]
    congr 1
    have hD_expand : ∀ i ∈ Finset.Icc 1 N, ∀ r ∈ Finset.range h,
        wmb3_d U N i * wmb3_D a N h (t - i - r) =
          ∑ x ∈ Finset.Icc 1 (2 * N),
            if x + r < t ∧ t - x - r = i then wmb3_d U N i * wmb3_D a N h x else 0 := by
      intro i hi r _
      have hi1 := (Finset.mem_Icc.mp hi).1
      by_cases hpos : 0 < t - i - r
      · have hmem : t - i - r ∈ Finset.Icc 1 (2 * N) := Finset.mem_Icc.mpr ⟨hpos, by omega⟩
        have hcond : ∀ x ∈ Finset.Icc 1 (2 * N),
            (x + r < t ∧ t - x - r = i) ↔ x = t - i - r := by
          intro x hx
          have hx1 := (Finset.mem_Icc.mp hx).1
          omega
        calc wmb3_d U N i * wmb3_D a N h (t - i - r)
            = ∑ x ∈ Finset.Icc 1 (2 * N), if x = t - i - r then wmb3_d U N i * wmb3_D a N h x else 0 := by
                rw [Finset.sum_ite_eq']; simp only [hmem, ite_true]
          _ = _ := by
                refine Finset.sum_congr rfl fun x hx => ?_
                simp only [hcond x hx]
      · have hz : t - i - r = 0 := by omega
        rw [hz, wmb3_D_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 := (Finset.mem_Icc.mp hx).1
        simp only [show ¬(x + r < t ∧ t - x - r = i) by omega, ite_false]
    calc ∑ i ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range h, wmb3_d U N i * wmb3_D a N h (t - i - r)
        = ∑ i ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range h, ∑ x ∈ Finset.Icc 1 (2 * N),
            if x + r < t ∧ t - x - r = i then wmb3_d U N i * wmb3_D a N h x else 0 :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun r hr => hD_expand i hi r hr
      _ = ∑ x ∈ Finset.Icc 1 (2 * N), ∑ r ∈ Finset.range h, ∑ i ∈ Finset.Icc 1 N,
            if x + r < t ∧ t - x - r = i then wmb3_d U N i * wmb3_D a N h x else 0 := by
              rw [Finset.sum_comm]
              have : ∑ r ∈ Finset.range h, ∑ i ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 (2 * N),
                  (if x + r < t ∧ t - x - r = i then wmb3_d U N i * wmb3_D a N h x else 0) =
                  ∑ r ∈ Finset.range h, ∑ x ∈ Finset.Icc 1 (2 * N), ∑ i ∈ Finset.Icc 1 N,
                  (if x + r < t ∧ t - x - r = i then wmb3_d U N i * wmb3_D a N h x else 0) :=
                Finset.sum_congr rfl fun r _ => Finset.sum_comm
              rw [this, Finset.sum_comm]
      _ = ∑ x ∈ Finset.Icc 1 (2 * N), ∑ r ∈ Finset.range h,
            (if x + r < t then wmb3_d U N (t - x - r) else 0) * wmb3_D a N h x := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
              by_cases hxr : x + r < t
              · simp only [hxr, true_and, ite_true]
                by_cases hmem : t - x - r ∈ Finset.Icc 1 N
                · simp only [eq_comm (a := t - x - r), Finset.sum_ite_eq', hmem, ite_true]
                · have hzero : wmb3_d U N (t - x - r) = 0 := by
                    dsimp [wmb3_d]; simp only [hmem, ite_false]
                  simp only [eq_comm (a := t - x - r), Finset.sum_ite_eq', hmem, ite_false, hzero, zero_mul]
              · simp only [hxr, false_and, ite_false, Finset.sum_const_zero, zero_mul]
      _ = ∑ x ∈ Finset.Icc 1 (2 * N), W x * wmb3_D a N h x := by
            refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]
  have hW_l1 : ∑ x ∈ Finset.Icc 1 (2 * N), W x ≤ 2 * B * h * Real.sqrt N := by
    calc ∑ x ∈ Finset.Icc 1 (2 * N), W x
        = ∑ r ∈ Finset.range h, ∑ x ∈ Finset.Icc 1 (2 * N),
            if x + r < t then wmb3_d U N (t - x - r) else 0 := Finset.sum_comm
      _ ≤ ∑ _r ∈ Finset.range h, ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hsub0 : ∑ x ∈ Finset.Icc 1 (2 * N), (if x + r < t then wmb3_d U N (t - x - r) else 0) =
                ∑ x ∈ (Finset.Icc 1 (2 * N)).filter (fun x => x + r < t ∧ t - x - r ≤ N),
                  wmb3_d U N (t - x - r) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h1 : x + r < t
              · by_cases h2 : t - x - r ≤ N
                · simp [h1, h2]
                · have hzero : wmb3_d U N (t - x - r) = 0 := by
                    dsimp [wmb3_d]
                    simp only [Finset.mem_Icc, show ¬(1 ≤ t - x - r ∧ t - x - r ≤ N) by omega,
                      ite_false]
                  simp [h1, h2, hzero]
              · simp [h1]
            rw [hsub0]
            refine Finset.sum_le_sum_of_injOn (fun x => t - x - r) ?_ ?_ ?_
              fun _ _ _ => hd_nonneg _
            · intro x1 hx1 x2 hx2 heq
              have h1 := (Finset.mem_filter.mp hx1).2.1
              have h2 := (Finset.mem_filter.mp hx2).2.1
              dsimp only at heq
              omega
            · exact Finset.image_subset_iff.mpr fun x hx =>
                Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hx).2.1; omega,
                  (Finset.mem_filter.mp hx).2.2⟩
            · intro _ _; exact le_rfl
      _ = (h : ℝ) * ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * (2 * B * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (wmb3_d_l1 hB hN hU_sub hU_cnt) (by positivity)
      _ = 2 * B * h * Real.sqrt N := by ring
  have hW_linf : ∀ x ∈ Finset.Icc 1 (2 * N), W x ≤ 4 * Real.sqrt h * (Real.log N) ^ 2 := by
    intro x _
    calc W x = ∑ r ∈ (Finset.range h).filter (fun r => x + r < t), wmb3_d U N (t - x - r) := by
            rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ Finset.Ioc ((t - x) - h) (((t - x) - h) + h), wmb3_d U N i := by
            refine Finset.sum_le_sum_of_injOn (fun r => t - x - r) ?_ ?_ ?_
              fun _ _ _ => hd_nonneg _
            · intro r1 hr1 r2 hr2 heq
              have h1 : x + r1 < t := (Finset.mem_filter.mp hr1).2
              have h2 : x + r2 < t := (Finset.mem_filter.mp hr2).2
              dsimp only at heq
              omega
            · exact Finset.image_subset_iff.mpr fun r hr => by
                have hr1 : r < h := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
                have hr2 : x + r < t := (Finset.mem_filter.mp hr).2
                exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
            · intro _ _; exact le_rfl
      _ ≤ 4 * Real.sqrt h * (Real.log N) ^ 2 :=
            wmb3_d_interval_bound hN hh1 hU_sub ((t - x) - h)
  have hW_l2 : ∑ x ∈ Finset.Icc 1 (2 * N), (W x) ^ 2 ≤
      8 * B * ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (Real.log N) ^ 2 := by
    calc ∑ x ∈ Finset.Icc 1 (2 * N), (W x) ^ 2
        = ∑ x ∈ Finset.Icc 1 (2 * N), W x * W x := by
            refine Finset.sum_congr rfl fun x _ => sq (W x)
      _ ≤ ∑ x ∈ Finset.Icc 1 (2 * N), (4 * Real.sqrt h * (Real.log N) ^ 2) * W x := by
            refine Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_right (hW_linf x hx) (hW_nonneg x)
      _ = (4 * Real.sqrt h * (Real.log N) ^ 2) * ∑ x ∈ Finset.Icc 1 (2 * N), W x := by
            rw [← Finset.mul_sum]
      _ ≤ (4 * Real.sqrt h * (Real.log N) ^ 2) * (2 * B * h * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hW_l1 (by positivity)
      _ = 8 * B * ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (Real.log N) ^ 2 := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (2 * N)) W (wmb3_D a N h)
  have hD_sq := hE h hh1 hhN
  have hNpos : (0 : ℝ) < N := by positivity
  have hhpos : (0 : ℝ) < h := by positivity
  have hlogNh : 0 ≤ Real.log (2 * (N : ℝ) / h) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hhpos]
    have : (h : ℝ) ≤ N := by exact_mod_cast hhN
    linarith
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsqrt_id : ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (h : ℝ) * (N : ℝ) =
      Real.sqrt ((h : ℝ) / N) * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    rw [Real.sqrt_div hhpos.le]
    have hsqN : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    calc ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (h : ℝ) * (N : ℝ)
        = (Real.sqrt h / Real.sqrt N) * (Real.sqrt N * Real.sqrt N) * (h : ℝ) ^ 2 * (N : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hNpos).ne']
      _ = Real.sqrt h / Real.sqrt N * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 := by rw [hsqN]; ring
  have hsq_bd :
      ((1 / (2 * (h : ℝ))) * ∑ x ∈ Finset.Icc 1 (2 * N), W x * wmb3_D a N h x) ^ 2 ≤
        (2 * B * Real.sqrt (Real.sqrt ((h : ℝ) / N)) * N * Real.log N *
          Real.log (2 * (N : ℝ) / h)) ^ 2 := by
    calc ((1 / (2 * (h : ℝ))) * ∑ x ∈ Finset.Icc 1 (2 * N), W x * wmb3_D a N h x) ^ 2
        = (1 / (4 * (h : ℝ) ^ 2)) * (∑ x ∈ Finset.Icc 1 (2 * N), W x * wmb3_D a N h x) ^ 2 := by
            ring
      _ ≤ (1 / (4 * (h : ℝ) ^ 2)) *
            ((∑ x ∈ Finset.Icc 1 (2 * N), (W x) ^ 2) *
              ∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / (4 * (h : ℝ) ^ 2)) *
            ((8 * B * ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (Real.log N) ^ 2) *
              (B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hW_l2 hD_sq
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
      _ = 2 * B ^ 2 * Real.sqrt ((h : ℝ) / N) * (N : ℝ) ^ 2 * (Real.log N) ^ 2 *
            Real.log (2 * (N : ℝ) / h) ^ 2 := by
            have hh_ne : (h : ℝ) ≠ 0 := hhpos.ne'
            calc (1 / (4 * (h : ℝ) ^ 2)) *
                  ((8 * B * ((h : ℝ) * Real.sqrt h) * Real.sqrt N * (Real.log N) ^ 2) *
                    (B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2))
                = (2 * B ^ 2 * (((h : ℝ) * Real.sqrt h) * Real.sqrt N * (h : ℝ) * (N : ℝ)) /
                    (h : ℝ) ^ 2) * (Real.log N) ^ 2 * Real.log (2 * (N : ℝ) / h) ^ 2 := by
                      field_simp [hh_ne]; ring
              _ = 2 * B ^ 2 * Real.sqrt ((h : ℝ) / N) * (N : ℝ) ^ 2 * (Real.log N) ^ 2 *
                    Real.log (2 * (N : ℝ) / h) ^ 2 := by
                      rw [hsqrt_id]; field_simp [hh_ne]
      _ ≤ 4 * B ^ 2 * Real.sqrt ((h : ℝ) / N) * (N : ℝ) ^ 2 * (Real.log N) ^ 2 *
            Real.log (2 * (N : ℝ) / h) ^ 2 := by
            have hrem : 0 ≤ B ^ 2 * Real.sqrt ((h : ℝ) / N) * (N : ℝ) ^ 2 * (Real.log N) ^ 2 *
                Real.log (2 * (N : ℝ) / h) ^ 2 := by positivity
            linarith
      _ = (2 * B * Real.sqrt (Real.sqrt ((h : ℝ) / N)) * N * Real.log N *
            Real.log (2 * (N : ℝ) / h)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
            ring
  rw [hrewrite]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_bd (by positivity))

private lemma wmb3_linear_exp_decay (q : ℕ) :
    (4 * (q : ℝ) + 6) / (2 : ℝ) ^ q ≤ 10 * (3 / 4 : ℝ) ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hstep : 4 * ((k : ℝ) + 1) + 6 ≤ (3 / 2 : ℝ) * (4 * (k : ℝ) + 6) := by linarith
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        calc (4 * ((k + 1 : ℕ) : ℝ) + 6) / (2 : ℝ) ^ (k + 1)
            = ((4 * ((k : ℝ) + 1) + 6) / 2) / (2 : ℝ) ^ k := by
                push_cast; rw [pow_succ]; ring
          _ ≤ (((3 / 2 : ℝ) * (4 * (k : ℝ) + 6)) / 2) / (2 : ℝ) ^ k :=
                div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hstep (by norm_num)) hpos.le
          _ = (3 / 4 : ℝ) * ((4 * (k : ℝ) + 6) / (2 : ℝ) ^ k) := by ring
          _ ≤ (3 / 4 : ℝ) * (10 * (3 / 4 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 10 * (3 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma wmb3_geom_sum_three_quarters (k : ℕ) :
    ∑ q ∈ Finset.range k, (3 / 4 : ℝ) ^ q = 4 * (1 - (3 / 4 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma wmb3_dyadic_weight_sum {N : ℕ} (hN : 16 ≤ N) :
    ∑ j ∈ Finset.range (Nat.log 2 N),
      Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) ≤ 160 := by
  let K := Nat.log 2 N
  have hpow_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlt_pow : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hterm : ∀ r ∈ Finset.range K,
      Real.sqrt (Real.sqrt ((2 ^ (K - 1 - r) : ℝ) / N)) *
          Real.log (2 * (N : ℝ) / (2 ^ (K - 1 - r) : ℝ)) ≤
        10 * (3 / 4 : ℝ) ^ (r / 4) := by
    intro r hr
    have hrK : r < K := Finset.mem_range.mp hr
    let j := K - 1 - r
    let q := r / 4
    have hj_add : j + 4 * q ≤ K := by
      have hdiv : 4 * q ≤ r := Nat.mul_div_le r 4
      omega
    have hpow_j : (2 : ℝ) ^ j * ((2 : ℝ) ^ q) ^ 4 ≤ (N : ℝ) := by
      have h1 : 2 ^ (j + 4 * q) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj_add
      have h2 : (2 ^ (j + 4 * q) : ℕ) ≤ N := le_trans h1 hpow_le
      have h3 : ((2 ^ (j + 4 * q) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      push_cast at h3
      calc (2 : ℝ) ^ j * ((2 : ℝ) ^ q) ^ 4 = (2 : ℝ) ^ (j + 4 * q) := by
              rw [← pow_mul, ← pow_add, mul_comm q 4]
        _ ≤ (N : ℝ) := h3
    have hroot : Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) ≤ 1 / (2 : ℝ) ^ q := by
      have hNpos : (0 : ℝ) < N := by positivity
      have hqpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have hfrac : (2 ^ j : ℝ) / N ≤ (1 / ((2 : ℝ) ^ q) ^ 2) ^ 2 := by
        rw [div_le_iff₀ hNpos]
        calc (2 : ℝ) ^ j ≤ (N : ℝ) / ((2 : ℝ) ^ q) ^ 4 :=
              (le_div_iff₀ (by positivity)).mpr hpow_j
          _ = (1 / ((2 : ℝ) ^ q) ^ 2) ^ 2 * N := by ring
      have hs1 : Real.sqrt ((2 ^ j : ℝ) / N) ≤ 1 / ((2 : ℝ) ^ q) ^ 2 := by
        calc Real.sqrt ((2 ^ j : ℝ) / N)
            ≤ Real.sqrt ((1 / ((2 : ℝ) ^ q) ^ 2) ^ 2) := Real.sqrt_le_sqrt hfrac
          _ = 1 / ((2 : ℝ) ^ q) ^ 2 := Real.sqrt_sq (by positivity)
      have hs2 : Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) ≤ 1 / (2 : ℝ) ^ q := by
        calc Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N))
            ≤ Real.sqrt ((1 / (2 : ℝ) ^ q) ^ 2) := by
                refine Real.sqrt_le_sqrt ?_
                calc Real.sqrt ((2 ^ j : ℝ) / N) ≤ 1 / ((2 : ℝ) ^ q) ^ 2 := hs1
                  _ = (1 / (2 : ℝ) ^ q) ^ 2 := by ring
          _ = 1 / (2 : ℝ) ^ q := Real.sqrt_sq (by positivity)
      exact hs2
    have hlog_bd : Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) ≤ 4 * (q : ℝ) + 6 := by
      have hN_r : (N : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hlt_pow
      have hmod : r < 4 * q + 4 := by
        have hdm := Nat.div_add_mod r 4
        have hml := Nat.mod_lt r (by decide : 0 < 4)
        dsimp [q]
        omega
      have hexp : K + 2 - j ≤ 4 * q + 6 := by omega
      have hle_pow : 2 * (N : ℝ) / (2 ^ j : ℝ) ≤ (2 : ℝ) ^ (4 * q + 6) := by
        have hjK : j ≤ K := by omega
        calc 2 * (N : ℝ) / (2 ^ j : ℝ)
            ≤ 2 * (2 : ℝ) ^ (K + 1) / (2 ^ j : ℝ) := by gcongr
          _ = (2 : ℝ) ^ (K + 2 - j) := by
              have hsub : (K + 2 - j) + j = (K + 1) + 1 := by omega
              have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
              rw [div_eq_iff h2j, ← pow_add, hsub, pow_succ]
              ring
          _ ≤ (2 : ℝ) ^ (4 * q + 6) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      have hpos_arg : 0 < 2 * (N : ℝ) / (2 ^ j : ℝ) := by
        have h2j : (0 : ℝ) < 2 ^ j := by positivity
        have hNr : (0 : ℝ) < N := by positivity
        positivity
      have hlog1 : Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) ≤ ((4 * q + 6 : ℕ) : ℝ) * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log hpos_arg hle_pow
      have hlog2 : Real.log 2 < 1 := wmb3_log2_lt_one
      have hcast : ((4 * q + 6 : ℕ) : ℝ) = 4 * (q : ℝ) + 6 := by push_cast; ring
      rw [hcast] at hlog1
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity)]
      have hj_le : 2 ^ j ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ K)) hpow_le
      have hj_r : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hj_le
      linarith
    calc Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ))
        ≤ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) + 6) :=
          mul_le_mul hroot hlog_bd hlog_nonneg (by positivity)
      _ = (4 * (q : ℝ) + 6) / (2 : ℝ) ^ q := by ring
      _ ≤ 10 * (3 / 4 : ℝ) ^ q := wmb3_linear_exp_decay q
  have hsum_q : ∑ r ∈ Finset.range K, (3 / 4 : ℝ) ^ (r / 4) ≤ 16 := by
    have hinj : ∑ r ∈ Finset.range K, (3 / 4 : ℝ) ^ (r / 4) ≤
        ∑ p ∈ (Finset.range K) ×ˢ (Finset.range 4), (3 / 4 : ℝ) ^ p.1 := by
      refine Finset.sum_le_sum_of_injOn (fun r => (r / 4, Nat.mod r 4)) ?_ ?_ ?_
        fun _ _ _ => by positivity
      · intro r1 _ r2 _ heq
        have h1 : r1 / 4 = r2 / 4 := congrArg Prod.fst heq
        have h2 : Nat.mod r1 4 = Nat.mod r2 4 := congrArg Prod.snd heq
        rw [← Nat.div_add_mod r1 4, ← Nat.div_add_mod r2 4, h1]
        exact congrArg (4 * (r2 / 4) + ·) h2
      · exact Finset.image_subset_iff.mpr fun r hr => by
          have hrK : r < K := Finset.mem_range.mp hr
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt r (by decide))⟩
          exact lt_of_le_of_lt (Nat.div_le_self r 4) hrK
      · intro _ _; exact le_rfl
    have hprod : ∑ p ∈ (Finset.range K) ×ˢ (Finset.range 4), (3 / 4 : ℝ) ^ p.1 =
        4 * ∑ q ∈ Finset.range K, (3 / 4 : ℝ) ^ q := by
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hgeom : ∑ q ∈ Finset.range K, (3 / 4 : ℝ) ^ q ≤ 4 := by
      rw [wmb3_geom_sum_three_quarters K]
      have : 0 ≤ (3 / 4 : ℝ) ^ K := by positivity
      linarith
    calc ∑ r ∈ Finset.range K, (3 / 4 : ℝ) ^ (r / 4)
        ≤ 4 * ∑ q ∈ Finset.range K, (3 / 4 : ℝ) ^ q := hinj.trans hprod.le
      _ ≤ 4 * 4 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = 16 := by norm_num
  rw [← Finset.sum_range_reflect (fun j =>
    Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ))) K]
  calc ∑ r ∈ Finset.range K,
        Real.sqrt (Real.sqrt ((2 ^ (K - 1 - r) : ℝ) / N)) *
          Real.log (2 * (N : ℝ) / (2 ^ (K - 1 - r) : ℝ))
      ≤ ∑ r ∈ Finset.range K, 10 * (3 / 4 : ℝ) ^ (r / 4) := Finset.sum_le_sum hterm
    _ = 10 * ∑ r ∈ Finset.range K, (3 / 4 : ℝ) ^ (r / 4) := by rw [← Finset.mul_sum]
    _ ≤ 10 * 16 := mul_le_mul_of_nonneg_left hsum_q (by norm_num)
    _ = 160 := by norm_num

private lemma wmb3_dyadic_sum_bound {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 16 ≤ N)
    {U : Finset ℕ} (hU_sub : U ⊆ Finset.Icc 2 N)
    (hU_cnt : ∀ x : ℝ, 2 ≤ x →
      (((U.filter fun i : ℕ => (i : ℝ) ≤ x).card : ℝ) ≤ B * x / Real.log (2 * x)))
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Finset.Icc 1 (2 * N), (wmb3_D a N h x) ^ 2) ≤
        B * h * N * Real.log (2 * (N : ℝ) / h) ^ 2)
    {t : ℕ} (ht : t ≤ 2 * N) :
    |∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
        wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))| ≤
      320 * B * N * Real.log N := by
  let K := Nat.log 2 N
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc |∑ j ∈ Finset.range K, ∑ i ∈ Finset.Icc 1 N,
          wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))|
      ≤ ∑ j ∈ Finset.range K, |∑ i ∈ Finset.Icc 1 N,
          wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range K,
          (2 * B * N * Real.log N) *
            (Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : j < K := Finset.mem_range.mp hj
          have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          have hpowN : 2 ^ j ≤ N :=
            le_trans (Nat.pow_le_pow_right (by norm_num) hjK.le)
              (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
          have hstep := wmb3_dyadic_step_bound hB hN hpow1 hpowN hU_sub hU_cnt hE ht
          push_cast at hstep ⊢
          calc |∑ i ∈ Finset.Icc 1 N,
                wmb3_d U N i *
                  (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))|
              = |∑ i ∈ Finset.Icc 1 N,
                  wmb3_d U N i *
                    (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 * 2 ^ j) (t - i))| := by
                  simp_rw [Nat.pow_succ, mul_comm (2 ^ j) 2]
            _ ≤ 2 * B * Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * N * Real.log N *
                  Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) := hstep
            _ = (2 * B * N * Real.log N) *
                  (Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ))) := by
                  ring
    _ = (2 * B * N * Real.log N) * ∑ j ∈ Finset.range K,
          Real.sqrt (Real.sqrt ((2 ^ j : ℝ) / N)) * Real.log (2 * (N : ℝ) / (2 ^ j : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * B * N * Real.log N) * 160 :=
          mul_le_mul_of_nonneg_left (wmb3_dyadic_weight_sum hN) (by positivity)
    _ = 320 * B * N * Real.log N := by ring

theorem Conjectures.TriangleLogSaving.Wmb3 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
∀ B ε : ℝ, 0 < B → 0 < ε → ∃ X : ℕ, ∀ N ≥ X, ∀ U : Finset ℕ, U ⊆ Finset.Icc 2 N →
 (∀ x : ℝ, 2 ≤ x → (((U.filter fun i : ℕ => (i:ℝ) ≤ x).card):ℝ) ≤ B*x/Real.log (2*x)) →
 let a := fun i : ℕ => (if i ∈ U then Real.log i else 0)-1
 let b := fun i : ℕ => (∑ p ∈ U, ∑ j ∈ Finset.Icc 1 N, if p^j = i then Real.log p else 0)-1
 Energy a N B → ∀ t ≤ 2*N, |S b N t-S a N t| ≤ ε*N*Real.log N^2) := by
  dsimp only
  intro B ε hB hε
  let C_B : ℝ := 16 * B * Real.sqrt B + 640 * B + 4 * B ^ 2
  refine ⟨max 16 (Nat.ceil (Real.exp (C_B / ε)) + 1), ?_⟩
  intro N hNX U hU_sub hU_cnt hE t ht
  let a := fun i : ℕ => (if i ∈ U then Real.log i else 0) - 1
  let b := fun i : ℕ => (∑ p ∈ U, ∑ j ∈ Finset.Icc 1 N, if p ^ j = i then Real.log p else 0) - 1
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hNX
  have hNexp_nat : Nat.ceil (Real.exp (C_B / ε)) + 1 ≤ N := le_trans (le_max_right _ _) hNX
  have hN_gt_exp : Real.exp (C_B / ε) < (N : ℝ) := by
    have h1 : Real.exp (C_B / ε) ≤ (Nat.ceil (Real.exp (C_B / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (C_B / ε)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hNexp_nat
    linarith
  have hCB_lt : C_B < ε * Real.log (N : ℝ) := by
    have hlt : C_B / ε < Real.log (N : ℝ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hN_gt_exp
    linarith [(div_lt_iff₀ hε).mp hlt]
  have hlogN_ge_one : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexpN : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le hexp1 (by exact_mod_cast hN16)
    exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexpN).le
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by linarith
  have hb_eq : ∀ i ∈ Finset.Icc 1 N, b i = a i + wmb3_d U N i := by
    intro i hi
    exact wmb3_b_eq_a_add_d U (by omega) hi
  have hdiff_eq : wmb3_S b N t - wmb3_S a N t =
      2 * ((∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)) +
        ∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
          wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))) +
      wmb3_S (wmb3_d U N) N t := by
    rw [wmb3_S_add_eq a b (wmb3_d U N) N t hb_eq]
    congr 1
    congr 1
    calc ∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_A a N (t - i)
        = ∑ i ∈ Finset.Icc 1 N, (wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i) +
            ∑ j ∈ Finset.range (Nat.log 2 N),
              wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [wmb3_M_telescope a N (Nat.log 2 N) (t - i), mul_add, Finset.mul_sum]
      _ = (∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)) +
            ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (Nat.log 2 N),
              wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i)) :=
            Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_comm]
  have htop := wmb3_top_term_bound hB hN16 hU_sub hU_cnt hE ht
  have hdy := wmb3_dyadic_sum_bound hB hN16 hU_sub hU_cnt hE ht
  have hquad := wmb3_quad_bound hB hN16 hU_sub hU_cnt t
  have hS_bd : |wmb3_S b N t - wmb3_S a N t| ≤ C_B * N * Real.log (N : ℝ) := by
    rw [hdiff_eq]
    calc |2 * ((∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)) +
            ∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
              wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))) +
          wmb3_S (wmb3_d U N) N t|
        ≤ 2 * (|∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)| +
            |∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
              wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))|) +
          |wmb3_S (wmb3_d U N) N t| := by
            have h1 := abs_add_le
              (2 * ((∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i)) +
                ∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
                  wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i))))
              (wmb3_S (wmb3_d U N) N t)
            have h2 := abs_add_le
              (∑ i ∈ Finset.Icc 1 N, wmb3_d U N i * wmb3_M a N (2 ^ Nat.log 2 N) (t - i))
              (∑ j ∈ Finset.range (Nat.log 2 N), ∑ i ∈ Finset.Icc 1 N,
                wmb3_d U N i * (wmb3_M a N (2 ^ j) (t - i) - wmb3_M a N (2 ^ (j + 1)) (t - i)))
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
            linarith
      _ ≤ 2 * (8 * B * Real.sqrt B * N + 320 * B * N * Real.log N) + 4 * B ^ 2 * N := by
            rw [abs_of_nonneg hquad.1]
            linarith
      _ ≤ 2 * (8 * B * Real.sqrt B * (N * Real.log N) + 320 * B * N * Real.log N) +
            4 * B ^ 2 * (N * Real.log N) := by
            have hN_le : (N : ℝ) ≤ N * Real.log N := le_mul_of_one_le_right (by positivity) hlogN_ge_one
            have h1 : 8 * B * Real.sqrt B * N ≤ 8 * B * Real.sqrt B * (N * Real.log N) :=
              mul_le_mul_of_nonneg_left hN_le (by positivity)
            have h2 : 4 * B ^ 2 * N ≤ 4 * B ^ 2 * (N * Real.log N) :=
              mul_le_mul_of_nonneg_left hN_le (by positivity)
            linarith
      _ = C_B * N * Real.log N := by dsimp [C_B]; ring
  calc |wmb3_S b N t - wmb3_S a N t|
      ≤ C_B * N * Real.log N := hS_bd
    _ ≤ (ε * Real.log N) * N * Real.log N := by
          have hNlog_nonneg : 0 ≤ (N : ℝ) * Real.log N := by positivity
          have : C_B * (N * Real.log N) ≤ (ε * Real.log N) * (N * Real.log N) :=
            mul_le_mul_of_nonneg_right hCB_lt.le hNlog_nonneg
          linarith
    _ = ε * N * Real.log N ^ 2 := by ring
