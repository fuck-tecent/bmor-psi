import Conjectures.Erdos.P389.Part004


           
section
open Finset Nat Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryHarm (N : ℕ) : ℝ :=
  ∑ i ∈ range N, 1 / ((i : ℝ) + 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryWt (n : ℕ) : ℝ := 1 / (n : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryWt_nonneg (n : ℕ) : 0 ≤ carryWt n := by
  unfold carryWt
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryHarm_pos {N : ℕ} (h : 0 < N) : 0 < carryHarm N := by
  exact Finset.sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryWt_multiples (N d : ℕ) (hd : 0 < d) :
    ∑ i ∈ range N with d ∣ i+1, 1 / ((i : ℝ)+1) ≤ carryHarm N / d := by
  unfold carryHarm
  rw [Finset.sum_div]
  let e (i : ℕ) := (i+1) / d - 1
  have he (i : ℕ) (hi : d ∣ i+1) : (e i+1) * d = i+1 := by
    have hpos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < i + 1) hi) hd
    rw [show e i+1 = (i+1)/d by dsimp [e]; omega]
    exact Nat.div_mul_cancel hi
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro i hi j hj hij
    have h1 := he i (mem_filter.mp hi).2
    have h2 := he j (mem_filter.mp hj).2
    rw [hij] at h1
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_range.mp (mem_filter.mp hj).1
    have hle := Nat.div_le_self (j+1) d
    unfold e
    exact mem_range.mpr (by omega)
  · intro i hi
    have ht : ((e i : ℝ) + 1) * d = (i : ℝ)+1 := by
      exact_mod_cast he i (mem_filter.mp hi).2
    rw [div_div, ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryWt_squareSum (N Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ i ∈ range N with (∃ q ∈ Ico (Q+1) (N+1), q^2 ∣ i+1),
      1 / ((i : ℝ)+1) ≤ carryHarm N / Q := by
  classical
  by_cases h : Q ≤ N
  · let f (i q : ℕ) : ℝ := if q ^ 2 ∣ i+1 then 1 / ((i : ℝ)+1) else 0
    have hf (i q : ℕ) : 0 ≤ f i q := by
      unfold f
      split <;> positivity
    calc
      _ ≤ ∑ i ∈ range N, ∑ q ∈ Ico (Q+1) (N+1), f i q := by
        rw [sum_filter]
        apply sum_le_sum
        intro i hi
        split_ifs with he
        · obtain ⟨q,hq,hdiv⟩ := he
          exact (show 1 / ((i : ℝ)+1) = f i q by simp [f,hdiv]).le.trans
            (Finset.single_le_sum (fun q _ => hf i q) hq)
        · exact sum_nonneg (fun q _ => hf i q)
      _ ≤ ∑ q ∈ Ico (Q+1) (N+1),
          (carryHarm N / ((q-1 : ℕ) : ℝ) - carryHarm N / q) := by
        rw [sum_comm]
        apply sum_le_sum
        intro q hq
        have hq' := mem_Ico.mp hq
        have hq2 : 1 < q := by omega
        simp only [f, ← sum_filter]
        apply (carryWt_multiples N (q^2) (by positivity)).trans
        have hh := carryHarm_pos (N := N) (by omega)
        have hqm : 0 < (q:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hq2)
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow]
        field_simp
        nlinarith
      _ ≤ _ := by
        have he := Finset.sum_Ico_sub (fun k : ℕ => -(carryHarm N / ((k-1 : ℕ):ℝ)))
          (Nat.add_le_add_right h 1)
        simp only [Nat.add_sub_cancel, neg_sub_neg] at he
        rw [he]
        exact sub_le_self _ (div_nonneg (carryHarm_pos (by omega : 0 < N)).le (by positivity))
  · have hs : Ico (Q+1) (N+1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hs]
    unfold carryHarm
    positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryWt_shift_sum {N i : ℕ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n)
    (hs : ∀ n ∈ s, 0 < n ∧ i ≤ n ∧ n + i ≤ N) :
    ∑ n ∈ s, carryWt n * g (n+i) ≤
      2 * ∑ j ∈ range N, 1 / ((j : ℝ)+1) * g (j+1) := by
  rw [Finset.mul_sum]
  let e (n : ℕ) := n+i-1
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun a _ _ => by have := hg (a+1); positivity)
  · intro j hj k hk he
    have := hs j hj
    have := hs k hk
    unfold e at he
    omega
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have := hs j hj
    unfold e
    exact mem_range.mpr (by omega)
  · intro n hn
    obtain ⟨hpos,hni,hN⟩ := hs n hn
    have hn' : e n + 1 = n + i := by unfold e; omega
    rw [← mul_assoc, hn']
    apply mul_le_mul_of_nonneg_right _ (hg _)
    unfold carryWt
    have hc : (e n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show e n + 1 ≤ 2*n by omega)
    field_simp
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryTiny (V n : ℕ) : ℝ :=
  if (tailPrimes V n).Nonempty then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carrySq (N Q n : ℕ) : ℝ :=
  if ∃ q ∈ Ico (Q+1) (N+1), q^2 ∣ n then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryTiny_nonneg (V n : ℕ) : 0 ≤ carryTiny V n := by
  unfold carryTiny
  split <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrySq_nonneg (N Q n : ℕ) : 0 ≤ carrySq N Q n := by
  unfold carrySq
  split <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryTiny_sum {N i V : ℕ} (hV : 9 ≤ V) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ i ≤ n ∧ n + i ≤ N) :
    ∑ n ∈ s, carryWt n * carryTiny V (n+i) ≤
      80 * carryHarm N / 2^((V-1)/8) := by
  apply (carryWt_shift_sum s _ (carryTiny_nonneg V) hs).trans
  simp only [carryTiny, mul_ite, mul_one, mul_zero, ← sum_filter]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold carryHarm
  linarith [tail_harmonic N V hV]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrySq_sum {N i Q : ℕ} (hQ : 1 ≤ Q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ i ≤ n ∧ n + i ≤ N) :
    ∑ n ∈ s, carryWt n * carrySq N Q (n+i) ≤ 2 * (carryHarm N / Q) := by
  apply (carryWt_shift_sum s _ (carrySq_nonneg N Q) hs).trans
  simp only [carrySq, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact mul_le_mul_of_nonneg_left (carryWt_squareSum _ _ hQ) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryMid (u V n : ℕ) : ℝ :=
  ∑ v ∈ Ico u V, ∑ p ∈ lowDigitBin v n, lowDigitFailure n p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryLow_nonneg (m p : ℕ) : 0 ≤ lowDigitFailure m p := by
  unfold lowDigitFailure
  split <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryMid_nonneg (u V m : ℕ) : 0 ≤ carryMid u V m :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => carryLow_nonneg _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryCost (u V N Q n : ℕ) : ℝ :=
  carryTiny V n + carrySq N Q n + carryMid u V n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryCost_nonneg (u V N Q n : ℕ) : 0 ≤ carryCost u V N Q n :=
  (add_nonneg) (add_nonneg (carryTiny_nonneg _ _) (carrySq_nonneg _ _ _)) (carryMid_nonneg _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carrySmooth (u n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p^u ≤ n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryCost_unpaid {N Q n u V : ℕ} (hV : 1 ≤ V)
    (hn : 0 < n) (hN : n ≤ N) (hQ : Q ^ V ≤ n) (hy : carrySmooth u n)
    (hb : ¬ n ∣ n.centralBinom) :
    1 ≤ carryCost u V N Q n := by
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero _)] at hb
  push Not at hb
  obtain ⟨p,hp,hbad⟩ := hb
  have hd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  have ht := carryTiny_nonneg V n
  have hs := carrySq_nonneg N Q n
  have hm := carryMid_nonneg u V n
  unfold carryCost
  by_cases hv : p^V ≤ n
  · have hh : carryTiny V n = 1 := ite_eq_left ((tailPrimes_nonempty hV).mpr ⟨p,hp,hv,hbad⟩)
    linarith
  by_cases hsq : p^2 ∣ n
  · have hpQ : Q < p := lt_of_not_ge (fun he => hv ((Nat.pow_le_pow_left he _).trans hQ))
    have hpN := (Nat.le_of_dvd hn hd).trans hN
    have hh : carrySq N Q n = 1 :=
      ite_eq_left ⟨p, mem_Ico.mpr ⟨hpQ,by omega⟩, hsq⟩
    linarith
  · have hnot := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr hsq
    have h1 : lowDigitFailure n p = 1 := ite_eq_left ⟨by omega,hbad⟩
    let j := Nat.log p n
    have hj : j ∈ Ico u V := mem_Ico.mpr ⟨Nat.le_log_of_pow_le hp.one_lt (hy p hpf),
      Nat.log_lt_of_lt_pow hn.ne' (lt_of_not_ge hv)⟩
    have hpm : p ∈ lowDigitBin j n := mem_filter.mpr
      ⟨hpf,Nat.pow_log_le_self _ hn.ne', Nat.lt_pow_succ_log_self hp.one_lt n⟩
    have h2 : 1 ≤ carryMid u V n := by
      unfold carryMid
      apply le_trans _ (Finset.single_le_sum (f := fun v =>
        ∑ q ∈ lowDigitBin v n, lowDigitFailure n q)
        (fun _ _ => sum_nonneg fun _ _ => carryLow_nonneg _ _) hj)
      exact h1.symm.le.trans (Finset.single_le_sum (fun q _ => carryLow_nonneg n q) hpm)
    linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carryMarkerErr (s : Finset ℕ) (i v L : ℕ) : ℝ :=
  ∑ a ∈ lowDigitNonzero L,
    ‖∑ n ∈ s, (carryWt n : ℂ) * lowDigitMarker v (n+i) a‖

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryMarkerErr_nonneg (s : Finset ℕ) (i v L : ℕ) :
    0 ≤ carryMarkerErr s i v L :=
  sum_nonneg (fun _ _ => norm_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryMid_sum (s : Finset ℕ) (i u V : ℕ) (L : ℕ → ℕ) :
    ∑ n ∈ s, carryWt n * carryMid u V (n+i) ≤
      (∑ n ∈ s, carryWt n) * (∑ v ∈ Ico u V, (v : ℝ) * (7/8:ℝ)^(L v)) +
      ∑ v ∈ Ico u V, carryMarkerErr s i v (L v) := by
  simp only [carryMid, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  simp only [← Finset.mul_sum]
  apply (lowDigitWeighted_estimate s carryWt (fun n _ => carryWt_nonneg n)
    (fun n => n+i) v (L v)).trans
  apply Erdos389Aux.rootAddLeAdd (le_refl _)
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (lowDigitCoeffVec_norm _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carryGoodRun (K n : ℕ) : Prop :=
  0 < n ∧ ∀ i ∈ range K, n+i ∣ (n+i).centralBinom

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carryWindow (K N Q u V : ℕ) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, 0 < n ∧ K ≤ n ∧ n+K ≤ N ∧ Q^V ≤ n ∧
    ∀ i ∈ range K, carrySmooth u (n+i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryWindow_no_run {K N Q u V : ℕ} (hQ : 1 ≤ Q) (hV : 9 ≤ V)
    {s : Finset ℕ} (hs : carryWindow K N Q u V s)
    (L : ℕ → ℕ) (hnone : ¬∃ n ∈ s, carryGoodRun K n) :
    ∑ n ∈ s, carryWt n ≤
      K * (80 * carryHarm N / 2^((V-1)/8) + 2 * (carryHarm N / Q) +
        (∑ n ∈ s, carryWt n) * (∑ v ∈ Ico u V, (v : ℝ) * (7/8:ℝ)^(L v))) +
      ∑ i ∈ range K, ∑ v ∈ Ico u V, carryMarkerErr s i v (L v) := by
  calc
    _ ≤ ∑ n ∈ s, carryWt n * ∑ i ∈ range K, carryCost u V N Q (n+i) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnp,hKn,hnN,hQn,hy⟩ := hs n hn
      have hfail : ¬∀ i ∈ range K, n+i ∣ (n+i).centralBinom :=
        fun he => hnone ⟨n, hn, hnp, he⟩
      push Not at hfail
      obtain ⟨i,hi,hb⟩ := hfail
      have hiK := mem_range.mp hi
      apply le_mul_of_one_le_right (carryWt_nonneg n)
      exact (carryCost_unpaid (N := N) (Q := Q) (V := V) (by omega)
        (by omega) (by omega) (by omega) (hy i hi) hb).trans
          (Finset.single_le_sum (fun j _ => carryCost_nonneg u V N Q (n+j)) hi)
    _ ≤ _ := by
      conv_lhs => simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => lhs; lhs; rw [← card_range K]
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have hsi : ∀ n ∈ s, 0 < n ∧ i ≤ n ∧ n+i ≤ N := by
        intro n hn
        obtain ⟨hpos,hK,hN,_⟩ := hs n hn
        have := mem_range.mp hi
        omega
      simp only [carryCost, mul_add, sum_add_distrib]
      exact Erdos389Aux.rootAddLeAdd (Erdos389Aux.rootAddLeAdd (carryTiny_sum hV s hsi) (carrySq_sum hQ s hsi))
        (carryMid_sum s i u V L) |>.trans (by linarith)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry_decay_summable {b : ℕ} (hb : 0 < b) :
    Summable (fun v : ℕ => (v : ℝ) * (7/8:ℝ)^(v/b)) := by
  let r : ℝ := (7/8:ℝ) ^ ((b : ℝ)⁻¹)
  have hr0 : 0 < r := by unfold r; positivity
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hrb : r^b = 7/8 := Real.rpow_inv_natCast_pow (by norm_num) hb.ne'
  have hg : Summable (fun v : ℕ => (v : ℝ) * r^v) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hg.div_const (7/8:ℝ))
  intro v
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 7/8)).mpr
  rw [mul_assoc, ← pow_succ, ← hrb, ← pow_mul]
  have hdiv : v < b*(v/b+1) := by
    have := Nat.mod_add_div v b
    have := Nat.mod_lt v hb
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr.le hdiv.le)
    (Nat.cast_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry_decay_choose {b : ℕ} (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ u₀ : ℕ, ∀ u ≥ u₀, ∀ V ≥ u,
      ∑ v ∈ Ico u V, (v : ℝ) * (7/8:ℝ)^(v/b) ≤ ε := by
  let f := fun v : ℕ => (v : ℝ) * (7/8:ℝ)^(v/b)
  have hs : Summable f := carry_decay_summable hb
  obtain ⟨u₀,h₀⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat ε he
  refine ⟨u₀,fun u hu V hV => ?_⟩
  have hh := h₀ u hu
  rw [Real.dist_eq] at hh
  have hsum : ∑ v ∈ range V, f v ≤ ∑' v, f v :=
    hs.sum_le_tsum _ (fun v _ => by unfold f; positivity)
  change ∑ v ∈ Ico u V, f v ≤ ε
  rw [sum_Ico_eq_sub _ hV]
  linarith [(abs_lt.mp hh).1]
end

              
section
open Finset Filter Topology

                                                                             
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carrySampling (K b u : ℕ) (α : ℝ) : Prop :=
  ∀ V ≥ u, ∀ Q : ℕ, 1 ≤ Q → ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (s : Finset ℕ), 0 < N ∧ carryWindow K N Q u V s ∧
      α * carryHarm N ≤ ∑ n ∈ s, carryWt n ∧
      ∑ i ∈ range K, ∑ v ∈ Ico u V, carryMarkerErr s i v (v / b) ≤ ε * carryHarm N

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry_parameter_choice {K u : ℕ} (hK : 0 < K) {α : ℝ} (ha : 0 < α) :
    ∃ V ≥ u, 9 ≤ V ∧ ∃ Q : ℕ, 1 ≤ Q ∧
      (K : ℝ) * (80 / 2^((V-1)/8) + 2 / Q) ≤ α / 4 := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (640 * (K : ℝ) / α) (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,hq⟩ := exists_nat_gt (16 * (K : ℝ) / α)
  let d := h + u + 1
  let V := 8*d+1
  refine ⟨V,by unfold V d; omega,by unfold V d; omega,q,?_,?_⟩
  · have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hq
    exact_mod_cast hq0
  · have h1 : 640 * (K : ℝ) / α < 2^((V-1)/8) :=
      hh.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold V d; omega))
    have hq0 : 0 < (q:ℝ) := lt_trans (by positivity) hq
    have h2 : (K : ℝ) * (80 / 2^((V-1)/8)) < α / 8 := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [(div_lt_iff₀ ha).mp h1]
    have h3 : (K : ℝ) * (2 / q) < α / 8 := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [(div_lt_iff₀ ha).mp hq]
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryGoodRun_of_sampling (K : ℕ) (hK : 0 < K) {b : ℕ} (hb : 0 < b)
    (hs : ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ α : ℝ, 0 < α ∧ carrySampling K b u α) :
    ∃ n, carryGoodRun K n := by
  obtain ⟨u₀,h₀⟩ := carry_decay_choose hb (by positivity : 0 < 1 / (4 * (K : ℝ)))
  obtain ⟨u,hu,α,ha,hsam⟩ := hs u₀
  obtain ⟨V,hV,hV9,Q,hQ,hsm⟩ := carry_parameter_choice (u := u) hK ha
  obtain ⟨N,s,hN,hw,hden,herr⟩ := hsam V hV Q hQ (α/4) (by positivity)
  have hh := carryHarm_pos hN
  have hp := mul_pos ha hh
  have hmass := hp.trans_le hden
  by_contra hn
  have hnone : ¬∃ n ∈ s, carryGoodRun K n := by
    rintro ⟨n,_,h⟩
    exact hn ⟨n,h⟩
  have hbound := carryWindow_no_run hQ hV9 hw (fun v => v/b) hnone
  have hmid := (le_div_iff₀ (by positivity : 0 < 4 * (K : ℝ))).mp (h₀ u hu V hV)
  have hmid' := mul_le_mul_of_nonneg_right hmid hmass.le
  have hsm' := mul_le_mul_of_nonneg_right hsm hh.le
  simp only [div_eq_mul_inv] at hbound hsm' herr
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryBlock_of_run (K n : ℕ) (h : carryGoodRun (K + smallModulus K) n) :
    ∃ N, K < N ∧ SmallPrimeCond K N ∧
      ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i) := by
  obtain ⟨hn,hs⟩ := h
  let M := smallModulus K
  let N := (n + K + M) - ((n + K + M) % M)
  have hm : 0 < M := smallModulus_pos _
  have hx := Nat.mod_lt (n+K+M) hm
  have hd : M ∣ N := by
    refine ⟨(n+K+M)/M, ?_⟩
    have := Nat.mod_add_div (n+K+M) M
    unfold N
    omega
  have hN : n+K < N := by unfold N; omega
  have hNt : N ≤ n+K+M := Nat.sub_le _ _
  refine ⟨N,by omega,smallPrimeCond_iff_dvd.mpr hd, ?_⟩
  intro i hi hik p hp _
  have he : N - i = n + (N - i - n) := by omega
  have hr := hs (N-i-n) (mem_range.mpr (by change _ < K+M; omega))
  rw [← he] at hr
  exact (Nat.factorization_prime_le_iff_dvd (by omega : N-i ≠ 0)
    (Nat.centralBinom_ne_zero _)).mpr hr p hp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carryInput : Prop :=
  ∀ K : ℕ, 0 < K → ∃ b : ℕ, 0 < b ∧
    ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ α : ℝ, 0 < α ∧ carrySampling K b u α

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryBlock_of_input (hosc : carryInput) (K : ℕ) :
    ∃ N, K < N ∧ SmallPrimeCond K N ∧
      ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i) := by
  have hL : 0 < K + smallModulus K := by have := smallModulus_pos K; omega
  obtain ⟨b,hb,hs⟩ := hosc _ hL
  obtain ⟨n,hn⟩ := carryGoodRun_of_sampling _ hL hb hs
  exact carryBlock_of_run K n hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry396_of_input (hosc : carryInput) :
    True ↔ ∀ k : ℕ, ∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom := by
  refine ⟨fun _ k => ?_, fun _ => trivial⟩
  obtain ⟨N,hN,hsmall,hrow⟩ := carryBlock_of_input hosc (k+1)
  exact ⟨N-1,descFactorial_dvd_centralBinom_of_goodWitness
    (goodWitness_of_rowGood hN hsmall hrow)⟩

open Nat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry389_of_input (hosc : carryInput) :
    ∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn
  obtain ⟨N, hN, hsmall, hrows⟩ := carryBlock_of_input hosc n
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = j + k + 1 := ⟨N - j - 1, by omega⟩
  have hk : k ≥ 1 := by omega
  refine ⟨k, hk, ?_⟩
  have hD := descFactorial_dvd_centralBinom_mul_factorial hN hsmall hrows (j := j) le_rfl
  rw [show j + k + 1 - 1 = j + k by omega] at hD
  have ha := factorial_mul_prod_range_succ_add j k
  have hb := factorial_mul_prod_range_succ_add (j + k) k
  have hc : ∏ i ∈ range k, (j + 1 + k + i) = ∏ i ∈ range k, (j + k + 1 + i) :=
    prod_congr rfl (fun i _ => by omega)
  have hd := Nat.factorial_mul_descFactorial (by omega : j ≤ 2 * (j + k))
  rw [show 2 * (j + k) - j = j + k + k by omega] at hd
  have he : centralBinom (j + k) * (j + k)! * (j + k)! = (2 * (j + k))! := by
    simpa only [centralBinom_eq_two_mul_choose, show 2 * (j + k) - (j + k) = j + k by omega] using
      (Nat.choose_mul_factorial_mul_factorial (by omega : j + k ≤ 2 * (j + k)))
  have hX : 0 < j ! * (j + k)! * (2 * (j + k)).descFactorial j :=
    Nat.mul_pos (Nat.mul_pos (factorial_pos _) (factorial_pos _))
      (Nat.descFactorial_pos.mpr (by omega))
  rw [hc]
  apply Nat.dvd_of_mul_dvd_mul_right hX
  have h1 : (∏ i ∈ range k, (j + 1 + i)) * (j ! * (j + k)! * (2 * (j + k)).descFactorial j) =
      (j + k)! * (j + k)! * (2 * (j + k)).descFactorial j := by
    rw [← ha]
    ring
  have h2 : (∏ i ∈ range k, (j + k + 1 + i)) * (j ! * (j + k)! * (2 * (j + k)).descFactorial j) =
      (j + k)! * (j + k)! * (centralBinom (j + k) * j !) := by
    calc (∏ i ∈ range k, (j + k + 1 + i)) * (j ! * (j + k)! * (2 * (j + k)).descFactorial j)
        = ((j + k)! * ∏ i ∈ range k, (j + k + 1 + i)) * (2 * (j + k)).descFactorial j * j ! := by
          ring
      _ = (centralBinom (j + k) * (j + k)! * (j + k)!) * j ! := by rw [hb, hd, he]
      _ = (j + k)! * (j + k)! * (centralBinom (j + k) * j !) := by ring
  rw [h1, h2]
  exact Nat.mul_dvd_mul_left _ hD
end

           
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry_tendsto_zero {ι : Type*} {f : ι → ℕ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  simpa using (tendsto_finsetSum (a := fun _ => (0 : ℝ)) s h)

                                                                    
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carryLimit (K b u : ℕ) (α : ℝ) (s : ℕ → Finset ℕ) : Prop :=
  (∀ T : ℕ, ∀ᶠ N in atTop, ∀ n ∈ s N, T ≤ n ∧ n+K ≤ N ∧
    ∀ i ∈ range K, carrySmooth u (n+i)) ∧
  (∀ᶠ N in atTop, α * carryHarm N ≤ ∑ n ∈ s N, carryWt n) ∧
  ∀ i ∈ range K, ∀ v ≥ u, ∀ a ∈ lowDigitNonzero (v / b),
    Tendsto (fun N => (∑ n ∈ s N, (carryWt n : ℂ) * lowDigitMarker v (n+i) a) /
      (carryHarm N : ℂ)) atTop (𝓝 0)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrySampling_of_limit {K b u : ℕ} {α : ℝ} {s : ℕ → Finset ℕ}
    (hl : carryLimit K b u α s) : carrySampling K b u α := by
  obtain ⟨hN,hden,hlim⟩ := hl
  intro V hV Q hQ ε he
  have hall : Tendsto (fun N =>
      (∑ i ∈ range K, ∑ v ∈ Ico u V, carryMarkerErr (s N) i v (v/b)) / carryHarm N)
        atTop (𝓝 0) := by
    simp only [carryMarkerErr, Finset.sum_div]
    apply carry_tendsto_zero
    intro i hi
    apply carry_tendsto_zero
    intro v hv
    apply carry_tendsto_zero
    intro a ha
    have hx := (hlim i hi v (mem_Ico.mp hv).1 a ha).norm
    simp only [norm_zero, norm_div, Complex.norm_real, Real.norm_eq_abs] at hx
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with N hpos
    rw [abs_of_pos (carryHarm_pos hpos)]
  obtain ⟨N,hp,hn,hd,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hN (K+Q^V+1)).and (hden.and (hall.eventually (gt_mem_nhds he))))).exists
  refine ⟨N,s N,hp,?_,hd,((div_lt_iff₀ (carryHarm_pos hp)).mp hsmall).le⟩
  intro n hsn
  obtain ⟨h1,h2,h3⟩ := hn n hsn
  exact ⟨by omega,by omega,h2,by omega,h3⟩
end

                    
section
open Filter Topology Finset

                                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_harmAvg (X Y : ℕ) : (ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => if 0 < lowDigitHarm X Y then lowDigitE X Y (fun n : ℕ => f n) else f 0
  map_add' f g := by
    split
    · exact map_add (lowDigitE X Y) (fun n : ℕ => f n) (fun n : ℕ => g n)
    · rfl
  map_smul' c f := by
    split
    · exact map_smul (lowDigitE X Y) c (fun n : ℕ => f n)
    · rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_harmonic (B : ℕ → ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    E396Window where
  avg := fun X => e396_harmAvg X (B X)
  mono := by
    intro X x y hxy
    change (if 0 < lowDigitHarm X (B X) then lowDigitE X (B X) (fun n => x n) else x 0) ≤
      if 0 < lowDigitHarm X (B X) then lowDigitE X (B X) (fun n => y n) else y 0
    split
    · exact lowDigitE_mono _ _ (fun n => hxy n)
    · exact hxy _
  norm := by
    intro X
    change (if 0 < lowDigitHarm X (B X) then lowDigitE X (B X) (fun _ => 1) else 1) = 1
    split
    · exact lowDigitE_one ‹_›
    · rfl
  u := u
  cofinal := hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.harmonic (w : E396Window) (B : ℕ → ℕ) : Prop :=
  ∀ᶠ X in w.base, ∀ f, w.avg X f = lowDigitRAvg X (B X) (fun n : ℕ => f n)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harmonic_h (B : ℕ → ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (h : lowDigitLong id B) : (e396_harmonic B u hu).harmonic B := by
  filter_upwards [hu (h.eventually (eventually_gt_atTop 0))] with X hX
  intro f
  change (if 0 < lowDigitHarm X (B X) then lowDigitE X (B X) (fun n : ℕ => f n) else f 0) = _
  rw [ite_eq_left (show 0 < lowDigitHarm X (B X) from hX)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.limit {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (x : w.A) : Tendsto (fun X => lowDigitRAvg X (B X) (fun n => x.val X n)) w.base
      (𝓝 (w.E x)) := by
  refine (w.limit x).congr' ?_
  filter_upwards [hw] with X hX
  exact hX _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nat_inv {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (k : ℕ) (x : w.A) (hx : w.bounded x) :
    w.E (w.T k x) = w.E x := by
  obtain ⟨C,hC⟩ := hx
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have ht := lowDigitRAvg_stationary h (fun X n => x.val X n) hc
    (fun _ => Eventually.of_forall fun X n _ => hC X n) k
  have ha := (hw.limit x).sub (hw.limit (w.T k x))
  rw [eq_comm,← sub_eq_zero]
  apply tendsto_nhds_unique ha
  simpa only [Nat.cast_add,w.T_apply] using (ht.mono_left w.cofinal)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.stationary {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) : w.stationary := by
  intro k x hx
  obtain ⟨j,rfl|rfl⟩ := Int.eq_nat_or_neg k
  · exact hw.nat_inv h j x hx
  · obtain ⟨C,hC⟩ := hx
    have hu := hw.nat_inv h j (w.T (-(j:ℤ)) x) ⟨C,fun i n => hC i (n-j)⟩
    rw [show w.T j (w.T (-(j:ℤ)) x) = x by simpa using w.T_back (-(j:ℤ)) x] at hu
    exact hu.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_SmoothAt (u X n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^u ≤ X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.Y (w : E396Window) (u : ℕ) : w.A := by
  classical
  let f : ℕ → ℤ → ℝ := fun X n => if e396_SmoothAt u X n.toNat then 1 else 0
  exact ⟨f,w.bdd (f := f) 1 (fun _ _ => by unfold f; split <;> simp)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_unit (w : E396Window) (u : ℕ) : 0 ≤ w.Y u ∧ w.Y u ≤ 1 := by
  change (0 : ℕ → ℤ → ℝ) ≤ (w.Y u).val ∧ (w.Y u).val ≤ (1 : ℕ → ℤ → ℝ)
  constructor <;> intro i n <;> simp [Y] <;> split <;> norm_num



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_SmoothBlock (K u X n : ℕ) : Prop :=
  ∀ i ∈ range K, e396_SmoothAt u X (n+i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_blockSet (K u X Y : ℕ) : Finset ℕ := by
  classical
  exact (Ico X Y).filter (e396_SmoothBlock K u X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockSet_mem (K u X Y n : ℕ) :
    n ∈ e396_blockSet K u X Y ↔ X ≤ n ∧ n < Y ∧ e396_SmoothBlock K u X n := by
  classical
  simp [e396_blockSet,and_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.ev (w : E396Window) (X : ℕ) (n : ℤ) : w.A →ₐ[ℝ] ℝ where
  toFun x := x.val X n
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.eval_prod (w : E396Window) {ι : Type*} (s : Finset ι) (z : ι → w.A)
    (X : ℕ) (n : ℤ) : (∏ i ∈ s, z i).val X n = ∏ i ∈ s, (z i).val X n :=
  map_prod (w.ev X n) z s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.block (w : E396Window) (K u : ℕ) (X n : ℕ) [Decidable (e396_SmoothBlock K u X n)] :
    (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)).val X n =
      if e396_SmoothBlock K u X n then 1 else 0 := by
  classical
  simp only [w.eval_prod,w.T_apply,Y,← Nat.cast_add,Int.toNat_natCast]
  split
  · rename_i h
    apply prod_eq_one; intro i hi; exact ite_eq_left (h i hi)
  · rename_i h
    unfold e396_SmoothBlock at h
    push Not at h
    obtain ⟨i,hi,hbad⟩ := h
    apply prod_eq_zero hi
    exact ite_eq_right hbad


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.block_mass (w : E396Window) (K u X Y : ℕ) :
    lowDigitRAvg X Y (fun n => (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)).val X n) =
      (∑ n ∈ e396_blockSet K u X Y, carryWt n) / lowDigitHarm X Y := by
  classical
  rw [lowDigitRAvg, e396_blockSet, Finset.sum_filter,Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [w.block]
  split <;> simp [lowDigitWeightAB,carryWt,one_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.block_marker (w : E396Window) (K u X Y i v L : ℕ) (a : Fin L → ℤ) :
    lowDigitAvg X Y (fun n =>
      ((∏ j ∈ range K, w.T (j:ℤ) (w.Y u)).val X n : ℂ) * lowDigitMarker v (n+i) a) =
      (∑ n ∈ e396_blockSet K u X Y, (carryWt n : ℂ)*lowDigitMarker v (n+i) a) /
        (lowDigitHarm X Y : ℂ) := by
  classical
  rw [lowDigitAvg_eq, lowDigitRaw, e396_blockSet, Finset.sum_filter]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [w.block]
  split <;> simp [carryWt,one_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.mass {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B) (K u : ℕ) :
    Tendsto (fun X => (∑ n ∈ e396_blockSet K u X (B X), carryWt n) / lowDigitHarm X (B X))
      w.base (𝓝 (w.E (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)))) := by
  refine (hw.limit _).congr' (Eventually.of_forall (fun X => ?_))
  exact w.block_mass _ _ _ _
end

                   
section
open Filter Topology Finset

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_shift_step {A B : ℕ} (ha : 0 < A) (hab : A ≤ B) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) :
    |lowDigitRAvg A B f - lowDigitRAvg A B (fun n => f (n+1))| ≤
      2 * lowDigitWeightAB A B A := by
  let w := lowDigitWeightAB A B
  have hw : ∀ n, 0 ≤ w n := lowDigitWeightAB_nonneg A B
  have hstep : ∀ n ∈ Ico A B, w (n+1) ≤ w n := by
    intro n hn
    have hn0 := ha.trans_le (mem_Ico.mp hn).1
    exact div_le_div_of_nonneg_right
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n)) (lowDigitHarm_nonneg A B)
  have he : lowDigitRAvg A B (fun n => f (n+1)) - lowDigitRAvg A B f =
      (w B * f B - w A * f A) + ∑ n ∈ Ico A B, (w n - w (n+1)) * f (n+1) := by
    rw [← Finset.sum_Ico_sub (fun n => w n * f n) hab, ← Finset.sum_add_distrib,
      lowDigitRAvg, lowDigitRAvg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [w]
    ring
  have hew : ∑ n ∈ Ico A B, (w n - w (n+1)) = w A - w B := by
    rw [← neg_sub, ← Finset.sum_Ico_sub w hab, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  rw [abs_sub_comm, he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  have hu : ∑ n ∈ Ico A B, |(w n - w (n+1)) * f (n+1)| ≤ w A - w B := by
    rw [← hew]
    apply Finset.sum_le_sum
    intro n hn
    have hpos := sub_nonneg.mpr (hstep n hn)
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hf _)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw A), abs_of_nonneg (hw B)]
  have heA := mul_le_of_le_one_right (hw A) (hf A)
  have heB := mul_le_of_le_one_right (hw B) (hf B)
  change _ ≤ 2 * w A
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_shift {A B : ℕ} (ha : 0 < A) (hab : A ≤ B) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (k : ℕ) (hk : k ≤ A) :
    |lowDigitRAvg A B (fun n => f (n+k)) - lowDigitRAvg A B f| ≤
      2 / lowDigitHarm A B := by
  have hs : ∀ j : ℕ, |lowDigitRAvg A B f - lowDigitRAvg A B (fun n => f (n+j))| ≤
      j * (2 * lowDigitWeightAB A B A) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (abs_sub_le _ (lowDigitRAvg A B (fun n => f (n+j))) _).trans (add_le_add ih ?_)
      simpa only [add_assoc, add_comm 1 j] using
        e396_harm_shift_step ha hab (fun n => f (n+j)) (fun _ => hf _)
  rw [abs_sub_comm]
  refine (hs k).trans ?_
  have hw : 0 ≤ 2 * lowDigitWeightAB A B A := mul_nonneg (by norm_num)
    (lowDigitWeightAB_nonneg _ _ _)
  refine (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ A by exact_mod_cast hk) hw).trans_eq ?_
  unfold lowDigitWeightAB
  have ha' : (A : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm 2, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.shortStable {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (T : ℕ → ℕ) (hT : ∀ᶠ i in w.base, T i ≤ i) :
    w.shortStable T := by
  intro ε hε
  have hsmall := (h.const_div_atTop (2 : ℝ)).eventually (gt_mem_nhds hε)
  filter_upwards [hw, hT, w.cofinal hsmall, w.cofinal h.le, w.cofinal (eventually_gt_atTop 0)]
    with i hi hti he hle hp
  intro b hb F hF
  rw [hi, hi]
  obtain ⟨hb₀, hb₁⟩ := mem_Ico.mp hb
  have hbi : b.toNat ≤ i := by omega
  have hs := e396_harm_shift hp (show i ≤ B i from hle)
    (fun n => F n) (fun n => hF n) _ hbi
  simpa only [Nat.cast_add, Int.toNat_of_nonneg hb₀] using hs.trans he.le
end

            
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.APmoments (w : E396Window) (T : ℕ → ℕ) (x : w.A) : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in w.base, ∀ t : ℤ, |t| ≤ T i →
    w.avg i (fun n => |x.val i (n+t)| ^ k) ≤ M

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.bdd {w : E396Window} (T : ℕ → ℕ)
    {x : w.A} (h : w.bounded x) : w.APmoments T x := by
  obtain ⟨C,hC⟩ := h
  intro k
  refine ⟨C^k,Eventually.of_forall fun i t _ => ?_⟩
  apply le_trans _ (w.const_avg i (C^k)).le
  exact w.mono i (fun n => pow_le_pow_left₀ (abs_nonneg _) (hC i _) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.short {w : E396Window} {T : ℕ → ℕ} {x : w.A}
    (h : w.APmoments T x) (L : ℕ → ℕ) (hl : ∀ᶠ i in w.base, L i ≤ T i) :
    w.shortMoments L x := by
  intro k
  obtain ⟨M,hM⟩ := h k
  refine ⟨M,?_⟩
  filter_upwards [hM,hl] with i hi hi'
  intro b hb
  obtain ⟨hu,hv⟩ := mem_Ico.mp hb
  exact hi b (by rw [abs_of_nonneg hu]; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.shortStable.pair {w : E396Window} {T : ℕ → ℕ}
    (hs : w.shortStable T) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in w.base, ∀ t ∈ Ico (0:ℤ) (T i), ∀ F : ℤ → ℝ,
      w.avg i (fun n => |F n|^2) ≤ M →
      w.avg i (fun n => |F (n+t)|^2) ≤ M →
      |w.avg i F - w.avg i (fun n => F (n+t))| ≤ ε := by
  let C := (4 * (|M| + 1)) / ε
  have hC : 0 < C := by unfold C; positivity
  have hsmall : M / C ≤ ε / 4 := by
    rw [div_le_iff₀ hC,show ε / 4 * C = |M| + 1 by unfold C; field_simp]
    linarith [le_abs_self M]
  filter_upwards [hs (ε/2/C) (by positivity)] with i hi
  intro t ht F hf hg
  have h₁ := e396_cut_test_error _ (w.mono i) F (fun _ => 1) M C hC (by simp) hf
  have h₂ := e396_cut_test_error _ (w.mono i) (fun n => F (n+t)) (fun _ => 1) M C hC (by simp) hg
  have h₃ : |C * w.avg i (fun n => e396_cut01 C (F (n+t))) - C * w.avg i (fun n => e396_cut01 C (F n))| ≤ ε/2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hC, mul_comm]
    exact (le_div_iff₀ hC).mp (hi t ht _ (fun n => e396_cut01_bound hC (F n)))
  simp only [mul_one,abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith
end
end

                  
section
open Filter Topology Finset

section

variable {w : E396Window} {T : ℕ → ℕ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.mono (hx : w.APmoments T x) {U : ℕ → ℕ}
    (hU : ∀ᶠ i in w.base, U i ≤ T i) : w.APmoments U x := by
  intro k
  obtain ⟨C,hC⟩ := hx k
  refine ⟨C,?_⟩
  filter_upwards [hC,hU] with i hi hu t ht
  exact hi t (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.translate (hx : w.APmoments T x) {U : ℕ → ℕ} (a : ℤ)
    (hU : ∀ᶠ i in w.base, (U i:ℤ) + |a| ≤ T i) : w.APmoments U (w.T a x) := by
  intro k
  obtain ⟨C,hC⟩ := hx k
  refine ⟨C,?_⟩
  filter_upwards [hC,hU] with i hi hu t ht
  have he := hi (t+a) ((abs_add_le _ _).trans (by omega))
  simpa only [w.T_apply, add_assoc] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.add (hx : w.APmoments T x) (hy : w.APmoments T y) :
    w.APmoments T (x+y) := by
  intro k
  obtain ⟨C,hC⟩ := hx k
  obtain ⟨D,hD⟩ := hy k
  refine ⟨2^(k-1)*(C+D), ?_⟩
  filter_upwards [hC,hD] with i hi hj t ht
  let a := fun n => |x.val i (n+t)|^k
  let b := fun n => |y.val i (n+t)|^k
  calc
    _ ≤ w.avg i (((2:ℝ)^(k-1)) • (a+b)) := by
      apply w.mono
      intro n
      change |x.val i (n+t) + y.val i (n+t)|^k ≤ (2:ℝ)^(k-1)*(a n+b n)
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
    _ ≤ _ := by
      rw [map_smul, smul_eq_mul, map_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (hi t ht) (hj t ht)) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.mul (hx : w.APmoments T x) (hy : w.APmoments T y) :
    w.APmoments T (x*y) := by
  intro k
  obtain ⟨C,hC⟩ := hx (k*2)
  obtain ⟨D,hD⟩ := hy (k*2)
  refine ⟨C+D, ?_⟩
  filter_upwards [hC,hD] with i hi hj t ht
  let a := fun n => |x.val i (n+t)|^(k*2)
  let b := fun n => |y.val i (n+t)|^(k*2)
  calc
    _ ≤ w.avg i (a+b) := by
      apply w.mono
      intro n
      change |x.val i (n+t) * y.val i (n+t)|^k ≤ a n+b n
      simp only [abs_mul, mul_pow, a, b, pow_mul]
      nlinarith only [two_mul_le_add_sq (|x.val i (n+t)|^k) (|y.val i (n+t)|^k),
        mul_nonneg (pow_nonneg (abs_nonneg (x.val i (n+t))) k)
          (pow_nonneg (abs_nonneg (y.val i (n+t))) k)]
    _ ≤ _ := by rw [map_add]; exact add_le_add (hi t ht) (hj t ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.neg (hx : w.APmoments T x) : w.APmoments T (-x) := by
  intro k
  change ∃ M : ℝ, ∀ᶠ i in w.base, ∀ t : ℤ, |t| ≤ T i →
    w.avg i (fun n => |-x.val i (n+t)| ^ k) ≤ M
  simpa only [abs_neg] using hx k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.sub (hx : w.APmoments T x) (hy : w.APmoments T y) :
    w.APmoments T (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.one (w : E396Window) (T : ℕ → ℕ) :
    w.APmoments T 1 := by
  apply E396Window.APmoments.bdd
  exact ⟨1,fun i n => (abs_one : |(1 : ℝ)| = 1).le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.zero (w : E396Window) (T : ℕ → ℕ) :
    w.APmoments T 0 := by
  apply E396Window.APmoments.bdd
  exact ⟨0,fun i n => (abs_zero : |(0 : ℝ)| = 0).le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.pow (hx : w.APmoments T x) (k : ℕ) :
    w.APmoments T (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact E396Window.APmoments.one w T
  | succ k ih => rw [pow_succ]; exact ih.mul hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.prod {ι : Type*} (S : Finset ι) (f : ι → w.A)
    (h : ∀ i ∈ S, w.APmoments T (f i)) : w.APmoments T (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact E396Window.APmoments.one w T
  | @insert a S ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APmoments.sum {ι : Type*} (S : Finset ι) (f : ι → w.A)
    (h : ∀ i ∈ S, w.APmoments T (f i)) : w.APmoments T (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact E396Window.APmoments.zero w T
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end
end

                 
section
open Filter Topology Finset

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.trim (w : E396Window) (B : ℕ → ℕ) (x : w.A) : w.A :=
  (⟨fun i n => if n ∈ Ico (i:ℤ) (B i) then 1 else 0,
    w.bdd (f := fun i n => if n ∈ Ico (i:ℤ) (B i) then 1 else 0) 1
      (fun i n => by split <;> norm_num)⟩ : w.A) * x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.trim_apply (w : E396Window) (B : ℕ → ℕ) (x : w.A) (i : ℕ) (n : ℤ) :
    (w.trim B x).val i n = if n ∈ Ico (i:ℤ) (B i) then x.val i n else 0 := by
  change (if n ∈ Ico (i:ℤ) (B i) then (1:ℝ) else 0) * x.val i n = _
  split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.trim_mem (w : E396Window) (B : ℕ → ℕ) (x : w.A) (i n : ℕ)
    (hn : n ∈ Ico i (B i)) : (w.trim B x).val i n = x.val i n := by
  rw [w.trim_apply, ite_eq_left]
  simpa only [mem_Ico, Nat.cast_le, Nat.cast_lt] using hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_congr {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    {x y : w.A}
    (h : ∀ᶠ i in w.base, ∀ n ∈ Ico i (B i), x.val i n = y.val i n) : w.E x = w.E y := by
  refine tendsto_nhds_unique ((w.limit x).congr' ?_) (w.limit y)
  filter_upwards [hw,h] with i hi he
  rw [hi,hi]
  exact sum_congr rfl fun n hn => congrArg (lowDigitWeightAB i (B i) n * ·) (he n hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_trim_mul {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (x y : w.A) : w.E (w.trim B x * y) = w.E (x * y) := by
  apply hw.E_congr
  refine Eventually.of_forall fun i n hn => ?_
  exact congrArg (· * y.val i n) (w.trim_mem B x i n hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.trim_zero {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (x : w.A) : w.E ((w.trim B x - x)^2) = 0 := by
  rw [← map_zero w.E]
  apply hw.E_congr
  refine Eventually.of_forall fun i n hn => ?_
  change ((w.trim B x).val i n - x.val i n)^2 = 0
  rw [w.trim_mem _ _ _ _ hn, sub_self]
  norm_num

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_supported {A B : ℕ} (ha : 0 < A) (f : ℤ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hs : ∀ n, n ∉ Ico (A:ℤ) B → f n = 0)
    (b : ℤ) (hb : |b| ≤ A) :
    lowDigitRAvg A B (fun n => f (n+b)) ≤
      2 * lowDigitRAvg A B (fun n => f n) := by
  let S := (Ico A B).filter (fun n : ℕ => (n:ℤ)+b ∈ Ico (A:ℤ) B)
  let e (n : ℕ) := ((n:ℤ) + b).toNat
  have hb₁ := neg_le_abs b
  have hb₂ := le_abs_self b
  have hem (n : ℕ) (hn : n ∈ S) :
      e n ∈ Ico A B ∧ e n ≤ 2*n ∧ (e n : ℤ) = n+b := by
    simp only [S, mem_filter, mem_Ico, e] at hn ⊢
    omega
  unfold lowDigitRAvg
  rw [mul_sum, ← Finset.sum_subset (show S ⊆ Ico A B from Finset.filter_subset _ _)
    (f := fun n => lowDigitWeightAB A B n * f (n+b)) (by
      intro n hn hns
      rw [hs _ (fun h => hns (Finset.mem_filter.mpr ⟨hn,h⟩)), mul_zero])]
  refine Finset.sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
  · intro n hn m hm he
    have hc := congrArg (fun u : ℕ => (u:ℤ)) he
    rw [(hem n hn).2.2, (hem m hm).2.2] at hc
    omega
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    exact (hem n hn).1
  · intro n hn
    obtain ⟨hm,hc,he⟩ := hem n hn
    have hn' := ha.trans_le (mem_Ico.mp (mem_filter.mp hn).1).1
    have hm' := ha.trans_le (mem_Ico.mp hm).1
    dsimp only
    rw [← mul_assoc, ← he]
    apply mul_le_mul_of_nonneg_right _ (hf _)
    unfold lowDigitWeightAB
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (lowDigitHarm_nonneg _ _)
    field_simp
    exact_mod_cast (show e n ≤ n*2 by omega)
  · intro m _ _
    exact mul_nonneg (by norm_num) (mul_nonneg (lowDigitWeightAB_nonneg _ _ _) (hf _))

                                                                             
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.APmoments_trim {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (T : ℕ → ℕ) (hT : ∀ᶠ i in w.base, T i ≤ i) (x : w.A) : w.APmoments T (w.trim B x) := by
  intro k
  by_cases hk : k = 0
  · refine ⟨1,Eventually.of_forall fun i t _ => ?_⟩
    simpa only [hk, pow_zero] using (w.const_avg i 1).le
  have hm : w.moments (w.trim B x).val := (w.trim B x).property
  obtain ⟨C,hC⟩ := hm k 0
  refine ⟨2*C,?_⟩
  filter_upwards [hw,hT,hC,w.cofinal (eventually_gt_atTop 0)] with i hi ht hc hp t hb
  simp only [hi, add_zero] at hc ⊢
  refine (e396_harm_supported hp (fun n => |(w.trim B x).val i n| ^ k)
    (fun _ => by positivity) ?_ t (by omega)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  intro n hn
  rw [w.trim_apply, ite_eq_right hn, abs_zero, zero_pow hk]
end

                 
section
open Filter Topology Finset
open scoped BigOperators

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_end_segment (H B : ℕ) (n : ℤ) : ℝ :=
  if n + H ≤ B then 0 else 1

section

variable {w : E396Window} {B H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.end_segment (hw : w.harmonic B) (hs : w.shortStable H)
    (hp : ∀ᶠ i in w.base, 0 < H i) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in w.base, w.avg i ((e396_end_segment (H i) (B i))^2) ≤ ε := by
  filter_upwards [hw,hs ε hε,hp] with i hi hshift hh
  let t := (H i : ℤ) - 1
  let g (n : ℤ) := if n < B i then (0 : ℝ) else 1
  have ht : t ∈ Ico (0 : ℤ) (H i) := by rw [mem_Ico]; unfold t; omega
  have h := hshift t ht g (by intro n; unfold g; split <;> norm_num)
  refine le_trans ?_ (abs_le.mp h).2
  rw [← map_sub,hi,hi]
  apply le_of_eq
  apply sum_congr rfl
  intro n hn
  have hb : (n : ℤ) < B i := by exact_mod_cast (mem_Ico.mp hn).2
  simp only [Pi.pow_apply, Pi.sub_apply, g, ite_eq_left hb, sub_zero, e396_end_segment, t]
  split <;> split <;> norm_num
  all_goals omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.avg_sq_nonneg (w : E396Window) (i : ℕ) (x : ℤ → ℝ) :
    0 ≤ w.avg i (x^2) := by
  rw [← map_zero (w.avg i)]
  exact w.mono i fun n => Erdos389Aux.rootSqNonnegative (x n)

                                                                            
                                                                        
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.slide_limit (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : ∀ᶠ i in w.base, 0 < H i) (hT : ∀ᶠ i in w.base, H i ≤ i)
    (x : w.A) :
    Tendsto (fun i => w.avg i (fun n => 𝔼 b ∈ Ico (0:ℤ) (H i),
      if n + H i ≤ B i then x.val i (n+b) else 0)) w.base (𝓝 (w.E x)) := by
  let y := w.trim B x
  have hy : w.E y = w.E x := by
    simpa only [mul_one] using hw.E_trim_mul x 1
  have hs := hw.shortStable h H hT
  obtain ⟨C,hC⟩ := (hw.APmoments_trim H hT x).short H (Eventually.of_forall fun _ => le_rfl) 2
  let M := |C| + 1
  have hM : 0 < M := by unfold M; positivity
  have hCM : C ≤ M := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  have hy' := w.limit y
  rw [hy] at hy'
  filter_upwards [hw, hp, hC, hs.pair M η hη, hw.end_segment hs hp (η^2/M) (by positivity),
    Metric.tendsto_nhds.mp hy' η hη] with i hi hh h₂ hshift hend hlim
  rw [Real.dist_eq] at hlim ⊢
  let I := Ico (0:ℤ) (H i)
  have h₀ : (0:ℤ) ∈ I := by simp [I, hh]
  have hI : I.Nonempty := ⟨0,h₀⟩
  have hmom (b : ℤ) (hb : b ∈ I) : w.avg i (fun n => |y.val i (n+b)| ^ 2) ≤ M :=
    (h₂ b hb).trans hCM
  let g (b n : ℤ) := if n + H i ≤ B i then x.val i (n+b) else (0 : ℝ)
  let e := e396_end_segment (H i) (B i)
  have hbnd (b : ℤ) (hb : b ∈ I) : |w.avg i (g b) - w.E x| ≤ 3 * η := by
    let f (n : ℤ) := y.val i (n+b)
    have h₁ := hshift b hb (y.val i)
      (by simpa only [add_zero] using hmom 0 h₀) (hmom b hb)
    have h₃ : w.avg i (f ^ 2) ≤ M := by
      rw [show f ^ 2 = (fun n => y.val i (n+b)^2) by ext; simp [f]]
      simpa only [sq_abs] using hmom b hb
    have hc := erdos389_entropy_cauchy (w.avg i) (w.avg_sq_nonneg i) f e
    have hq : (w.avg i (f * e)) ^ 2 ≤ η ^ 2 := by
      refine hc.trans ((mul_le_mul h₃ hend (w.avg_sq_nonneg i e) hM.le).trans_eq ?_)
      field_simp
    have he : |w.avg i (f * e)| ≤ η := by
      nlinarith only [sq_abs (w.avg i (f * e)), hq, abs_nonneg (w.avg i (f * e)), hη]
    have hid : w.avg i (g b) = w.avg i f - w.avg i (f * e) := by
      rw [← map_sub,hi,hi]
      apply sum_congr rfl
      intro n hn
      obtain ⟨bl,bu⟩ := mem_Ico.mp hb
      obtain ⟨nl,nu⟩ := mem_Ico.mp hn
      simp only [g, Pi.sub_apply, Pi.mul_apply, f, e, e396_end_segment]
      split
      · have hk : (n:ℤ)+b ∈ Ico (i:ℤ) (B i) := by rw [mem_Ico]; omega
        simp only [y,w.trim_apply,ite_eq_left hk,mul_zero,sub_zero]
      · simp
    rw [hid]
    change |w.avg i (y.val i) - w.avg i f| ≤ η at h₁
    rw [abs_le] at he h₁ ⊢
    rw [abs_lt] at hlim
    constructor <;> linarith
  change |w.avg i (fun n => 𝔼 b ∈ I, g b n) - _| < _
  rw [e396_map_expect]
  have he : (𝔼 b ∈ I, w.avg i (g b)) - w.E x = 𝔼 b ∈ I, (w.avg i (g b) - w.E x) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const hI]
  rw [he]
  refine ((Finset.abs_expect_le _ _).trans (Finset.expect_le hI hbnd)).trans_lt ?_
  unfold η
  linarith

end
end

                
section
open Filter Topology Finset
open scoped BigOperators

section

variable {w : E396Window} {B H : ℕ → ℕ} {d : ℕ} [Nontrivial (Fin d)]

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.guarded_word {κ : Type*} [Fintype κ]
    (x : w.A) (z : κ → w.A) (hz : ∀ j, w.Dual d (fun L => L = H) (z j))
    (i b : ℕ) (hp : 0 < H i) :
    let c := (2 * ((d:ℝ) + 1))⁻¹
    |c * (c ^ d) ^ Fintype.card κ * w.avg i (fun n => 𝔼 t ∈ Ico (0:ℤ) (H i),
      if n + H i ≤ b then (x * ∏ j, z j).val i (n+t) else 0)| ^ (2 ^ d) ≤
      c ^ (d+1) * w.avg i (fun n => e396_interval_cube (Fin d)
        (Ico (0:ℤ) (H i)) (fun _ t => x.val i (n+t))) := by
  intro c
  unfold E396Window.Dual at hz
  choose s L g hL hg he using hz
  have hl : ∀ j, L j i = H i := fun j => congrFun (hL j) i
  have he' (j : κ) (n : ℤ) :
      (z j).val i n = e396_interval_dual (s j) (H i) (g j i) n := by rw [he,hl]
  let K := c * (c ^ d) ^ Fintype.card κ
  let F (n : ℤ) := 𝔼 t ∈ Ico (0:ℤ) (H i),
    if n + H i ≤ b then (x * ∏ j, z j).val i (n+t) else 0
  have h := e396_avg_jensen (w.avg i) (w.mono i) (w.norm i) d (K • F)
  rw [map_smul, smul_eq_mul] at h
  refine h.trans ?_
  rw [← smul_eq_mul, ← map_smul]
  apply w.mono
  intro n
  by_cases hn : n + H i ≤ b
  · have hh := e396_interval_dual_product (H i) 0 hp s (fun t => x.val i (n+t))
      (fun j T u => g j i T (n+u)) (fun j T _ u => hg j i T _)
    change |K * F n| ^ (2 ^ d) ≤ c ^ (d+1) * _
    simpa only [F,K,c,ite_eq_left hn,Subalgebra.coe_mul,Pi.mul_apply,w.eval_prod,he',
      e396_interval_dual,add_assoc,mul_assoc,Fintype.card_fin,zero_add] using hh
  · have hpos := e396_interval_cube_nonneg (Fin d) (H i) 0 hp (fun t => x.val i (n+t))
    rw [zero_add] at hpos
    change |K * F n| ^ (2 ^ d) ≤ c ^ (d+1) * _
    have hf : F n = 0 := by simp [F,hn]
    rw [hf,mul_zero,abs_zero,zero_pow (by positivity)]
    exact mul_nonneg (by unfold c; positivity) hpos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.word_le (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : ∀ᶠ i in w.base, 0 < H i) (hT : ∀ᶠ i in w.base, H i ≤ i)
    {κ : Type*} [Fintype κ] (x : w.A) (z : κ → w.A)
    (hz : ∀ j, w.Dual d (fun L => L = H) (z j))
    (δ : ℝ) (hcube : ∀ᶠ i in w.base, w.avg i (fun n => e396_interval_cube (Fin d)
      (Ico (0:ℤ) (H i)) (fun _ t => x.val i (n+t))) ≤ δ) :
    let c := (2 * ((d:ℝ) + 1))⁻¹
    |c * (c ^ d) ^ Fintype.card κ * w.E (x * ∏ j, z j)| ^ (2 ^ d) ≤ c ^ (d+1) * δ := by
  intro c
  let K := c * (c ^ d) ^ Fintype.card κ
  have ht := ((hw.slide_limit h hp hT (x * ∏ j, z j)).const_mul K).abs.pow (2 ^ d)
  apply le_of_tendsto ht
  filter_upwards [hp,hcube] with i hi hu
  exact (E396Window.guarded_word x z hz i (B i) hi).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

                                                                         
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.duals_tendsto (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : ∀ᶠ i in w.base, 0 < H i) (hT : ∀ᶠ i in w.base, H i ≤ i)
    (x : ℕ → w.A) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hcube : ∀ m, ∀ᶠ i in w.base, w.avg i (fun n => e396_interval_cube (Fin d)
      (Ico (0:ℤ) (H i)) (fun _ t => (x m).val i (n+t))) ≤ δ m)
    (y : w.A) (hy : y ∈ w.duals d (fun L => L = H)) :
    Tendsto (fun m => w.E (x m * y)) atTop (𝓝 0) := by
  refine w.expand d (fun L => L = H)
    (fun a => Tendsto (fun m => w.E (x m * a)) atTop (𝓝 0)) ?_ ?_ ?_ ?_ y hy
  · intro κ _ z hz
    let c := (2 * ((d:ℝ) + 1))⁻¹
    let K := c * (c ^ d) ^ Fintype.card κ
    have hc : 0 < c := by unfold c; positivity
    have hK : 0 < K := by unfold K; positivity
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun m => c ^ (d+1) * δ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul (c ^ (d+1))
    have hg : 0 < (K * ε) ^ (2 ^ d) := by positivity
    filter_upwards [ht.eventually (gt_mem_nhds hg)] with m hm
    have hv := (hw.word_le h hp hT (x m) z hz (δ m) (hcube m)).trans_lt hm
    have hu : |K * w.E (x m * ∏ j, z j)| < K * ε :=
      lt_of_pow_lt_pow_left₀ _ (by positivity) hv
    rw [abs_mul,abs_of_pos hK] at hu
    rw [Real.dist_eq,sub_zero]
    exact (mul_lt_mul_iff_right₀ hK).mp hu
  · simp
  · intro a b ha hb
    simpa only [mul_add,map_add,add_zero] using ha.add hb
  · intro c a ha
    simpa only [mul_smul_comm,map_smul,smul_eq_mul,mul_zero] using ha.const_mul c

end
end

             
section
open Filter Topology Finset

section

variable {w : E396Window}

                                                                            
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weighted_error (Z : Subalgebra ℝ w.A) {ν Y z : w.A}
    (hν : 0 ≤ ν) (hY : 0 ≤ Y ∧ Y ≤ 1) (hz : z ∈ Z)
    (horth : ∀ a ∈ Z, w.E ((ν - 1) * a) = 0)
    (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) (herr : w.E (z^2) < δ^2) :
    |w.E ((ν * Y - μ • (1:w.A)) * z)| ≤ (1 + |μ|) * δ := by
  let F : w.A →ₗ[ℝ] ℝ := w.E.comp (LinearMap.mul ℝ w.A ν)
  have hF : Monotone F := fun _ _ hab => w.E_mono (mul_le_mul_of_nonneg_left hab hν)
  have hFpos (x : w.A) : 0 ≤ F (x ^ 2) := by simpa using hF (w.sq_nonneg x)
  have hFeq (a : w.A) (ha : a ∈ Z) : F a = w.E a := by
    have hu := horth a ha
    rw [sub_mul,one_mul,map_sub] at hu
    exact sub_eq_zero.mp hu
  have hYmass : F (Y ^ 2) ≤ 1 :=
    (hF (pow_le_one₀ hY.1 hY.2)).trans (by rw [hFeq _ Z.one_mem,w.E_one])
  have hy : F (Y * z) ^ 2 < δ^2 := by
    have hc := (erdos389_entropy_cauchy F hFpos Y z).trans
      (mul_le_of_le_one_left (hFpos z) hYmass)
    rw [hFeq _ (Z.pow_mem hz 2)] at hc
    exact hc.trans_lt herr
  have he : w.E z ^ 2 < δ^2 := by
    have hc := w.E_cs 1 z
    rw [one_mul,one_pow,w.E_one,one_mul] at hc
    exact hc.trans_lt herr
  have hs : |F (Y * z)| ≤ δ := by
    nlinarith only [sq_abs (F (Y*z)),hy,abs_nonneg (F (Y*z)),hδ]
  have hs' : |w.E z| ≤ δ := by
    nlinarith only [sq_abs (w.E z),he,abs_nonneg (w.E z),hδ]
  rw [sub_mul,smul_mul_assoc,one_mul,mul_assoc,map_sub,map_smul,smul_eq_mul,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add hs ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hs' (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weighted_test_tendsto {d : ℕ} {R : (ℕ → ℕ) → Prop}
    (ν : ℕ → w.A) {Y : w.A} (hY : 0 ≤ Y ∧ Y ≤ 1) (μ : ℝ)
    (hν : ∀ m, 0 ≤ ν m)
    (horth : ∀ m, ∀ a ∈ w.tests d R, w.E ((ν m - 1) * a) = 0)
    (hdual : ∀ a ∈ w.duals d R, Tendsto (fun m => w.E ((ν m * Y - μ • (1:w.A)) * a))
      atTop (𝓝 0)) (z : w.A) (hz : z ∈ w.tests d R) :
    Tendsto (fun m => w.E (ν m * (Y * z)) - μ * w.E z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (1 + |μ|)
  have hp : 0 < 1 + |μ| := by positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : (1 + |μ|) * δ = ε / 2 := mul_div_cancel₀ _ hp.ne'
  obtain ⟨a,ha,ha'⟩ := hz.2 (δ^2) (by positivity)
  have hat : a ∈ w.tests d R := ⟨w.duals_bdd d R a ha,E396Window.approx.mem ha⟩
  have he := Metric.tendsto_nhds.mp (hdual a ha) (ε/2) (by positivity)
  filter_upwards [he] with m hm
  rw [Real.dist_eq,sub_zero] at hm ⊢
  have hu := E396Window.weighted_error (w.tests d R) (hν m) hY
    ((w.tests d R).sub_mem hz hat) (horth m) μ hd ha'
  rw [hd'] at hu
  rw [show w.E (ν m * (Y * z)) - μ * w.E z =
      w.E ((ν m * Y - μ • (1:w.A)) * (z-a)) +
      w.E ((ν m * Y - μ • (1:w.A)) * a) by
        rw [← map_add,← mul_add,sub_add_cancel,sub_mul,smul_mul_assoc,one_mul,
          mul_assoc,map_sub,map_smul,smul_eq_mul]]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hu hm).trans_eq (add_halves ε))

                                                                            
                                                                       
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.starter {B : ℕ → ℕ} (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) [Nontrivial (Fin d)] (H : ℕ → ℕ)
    (hp : ∀ᶠ i in w.base, 0 < H i) (hT : ∀ᶠ i in w.base, H i ≤ i)
    (Y : w.A) (hY : 0 ≤ Y ∧ Y ≤ 1) (μ : ℝ) (P : w.A → Prop)
    (hpos : ∀ ν, P ν → 0 ≤ ν)
    (horth : ∀ ν, P ν → ∀ z ∈ w.tests d (fun L => L = H), w.E ((ν - 1) * z) = 0)
    (hcube : ∀ δ : ℝ, 0 < δ → ∃ ν, P ν ∧ ∀ᶠ i in w.base,
      w.avg i (fun n => e396_interval_cube (Fin d) (Ico (0:ℤ) (H i))
        (fun _ z => ν.val i (n+z) * Y.val i (n+z) - μ)) ≤ δ)
    {J : ℕ} (T : Fin J → w.A) (hT' : ∀ j, T j ∈ w.tests d (fun L => L = H))
    (_hb : ∀ j, 0 ≤ T j ∧ T j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν, P ν ∧ ∀ j, |w.E (ν * (Y * T j)) - μ * w.E (T j)| ≤ ε := by
  let δ (m : ℕ) := 1 / ((m:ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ν hν hc using fun m => hcube (δ m) (by unfold δ; positivity)
  let x (m : ℕ) := ν m * Y - μ • (1:w.A)
  have hu (m : ℕ) : ∀ᶠ i in w.base, w.avg i (fun n => e396_interval_cube (Fin d)
      (Ico (0:ℤ) (H i)) (fun _ z => (x m).val i (n+z))) ≤ δ m := by
    simpa only [x, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul,
      Subalgebra.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] using hc m
  have hd := hw.duals_tendsto h hp hT x δ hδ hu
  have ht := E396Window.weighted_test_tendsto ν hY μ
    (fun m => hpos _ (hν m)) (fun m => horth _ (hν m)) hd
  have hs : ∀ᶠ m in atTop, ∀ j, |w.E (ν m * (Y * T j)) - μ * w.E (T j)| ≤ ε := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [Metric.tendsto_nhds.mp (ht (T j) (hT' j)) ε hε] with m hm
    rw [Real.dist_eq,sub_zero] at hm
    exact hm.le
  obtain ⟨m,hm⟩ := hs.exists
  exact ⟨ν m,hν m,hm⟩

end
end

               
section
open Filter Topology Finset

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype κ]
    {H r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_ratio (hr : 0 < r) (hH : r ≤ H) :
    0 < H/r ∧ H/r ≤ H ∧ ((1:ℝ)/(2*r)) ≤ ((H/r:ℕ):ℝ) / H ∧
    2 * (((H/r:ℕ):ℝ)+1) / H ≤ 4 / (r:ℝ) := by
  have hh := Nat.div_pos hH hr
  have hp := hr.trans_le hH
  have he : H ≤ (H/r)*(2*r) := by
    have hu := Nat.lt_mul_div_succ H hr
    nlinarith
  have hx : 2 * (H/r+1) * r ≤ 4 * H := by
    have hu := Nat.div_mul_le_self H r
    nlinarith
  refine ⟨hh,Nat.div_le_self _ _,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast he
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_word_bound (hr : 0 < r) (hH : r ≤ H) (s : κ → Finset ι)
    (f : ℤ → ℝ) (hf : ∀ n, |f n| ≤ 1) (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j T z, |g j T z| ≤ 1)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (η : ℝ)
    (hs : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * H), ∀ z : ℤ → ℝ, (∀ n, |z n| ≤ 1) →
      |A (fun n => z (n+t)) - A z| ≤ η) :
    ((1:ℝ)/(2*r)) ^ (2*Fintype.card ι) *
      (max 0 (|A (fun n => f n * ∏ j, e396_interval_dual (s j) H (g j) n)| - η -
        (Fintype.card κ:ℝ) * (Fintype.card ι * (4/(r:ℝ))))) ^ (2 ^ Fintype.card ι) ≤
          A (e396_fejer ι H (fun _ => f)) := by
  obtain ⟨hh,hle,hratio,hsmall⟩ := e396_fejer_ratio hr hH
  let G (n : ℤ) := f n * ∏ j, e396_interval_dual (s j) H (g j) n
  have hb (n : ℤ) : |G n| ≤ 1 := by
    unfold G
    rw [abs_mul,Finset.abs_prod]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hf _)
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => e396_dual_le_one _ _ _ (hg j) n
  have ht := e396_fejer_dual_estimate hh s (fun _ => H) (fun _ => 1)
    (fun _ => hr.trans_le hH) f g (fun j T _ => hg j T) A hA h1 η 1
    (fun t _ => (hA (show (fun n => |f (n+t)|) ≤ (1 : ℤ → ℝ) from fun _ => hf _)).trans h1.le)
    (fun t h => by
      have hm : t ∈ Ico (0:ℤ) (Fintype.card ι * H) := Ico_subset_Ico le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)) h
      simpa only [Nat.cast_one,one_mul] using hs t hm G hb)
  simp only [Nat.cast_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  refine le_trans ?_ (e396_fejer_restrict ι hh hle A hA f)
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) ?_ (by positivity) (by positivity)
  refine le_trans ?_ ht
  apply pow_le_pow_left₀ (le_max_left 0 _)
  apply max_le_max le_rfl
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity))

end

section

variable {w : E396Window} {d : ℕ} [Nontrivial (Fin d)] {H : ℕ → ℕ}

                                                                        
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejer_duals_tendsto
    (hH : Tendsto H w.base atTop)
    (hs : w.shortStable (fun i => d * H i))
    (x : ℕ → w.A) (hx : ∀ m i n, |(x m).val i n| ≤ 1)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hcube : ∀ m, ∀ᶠ i in w.base, w.avg i (e396_fejer (Fin d) (H i)
      (fun _ => (x m).val i)) ≤ δ m)
    (y : w.A) (hy : y ∈ w.duals d (fun L => L = H)) :
    Tendsto (fun m => w.E (x m * y)) atTop (𝓝 0) := by
  refine w.expand d (fun L => L = H)
    (fun a => Tendsto (fun m => w.E (x m * a)) atTop (𝓝 0)) ?_ ?_ ?_ ?_ y hy
  · intro κ _ z hz
    unfold E396Window.Dual at hz
    choose s L g hL hg he using hz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/4
    have hη : 0 < η := by unfold η; positivity
    have ht : Tendsto (fun r : ℕ => (Fintype.card κ : ℝ) * (d * (4/(r:ℝ))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 4).const_mul
          (d:ℝ)).const_mul (Fintype.card κ:ℝ)
    obtain ⟨r, hr, hsmall⟩ :=
      ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds hη))).exists
    let K := ((1:ℝ)/(2*r)) ^ (2*d)
    have hK : 0 < K := by unfold K; positivity
    have heps : 0 < K * η^(2^d) := by positivity
    filter_upwards [hδ.eventually (gt_mem_nhds heps)] with m hm
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt ?_ (show 3 * η < ε by unfold η; linarith)
    apply le_of_tendsto (w.limit (x m * ∏ j, z j)).abs
    filter_upwards [hH.eventually (eventually_ge_atTop r), hs η hη, hcube m] with i hi hi' hc
    have hl (j : κ) : L j i = H i := congrFun (hL j) i
    have he' (j : κ) (n : ℤ) :
        (z j).val i n = e396_interval_dual (s j) (H i) (g j i) n := by rw [he,hl]
    have hb := e396_fejer_word_bound hr hi s ((x m).val i) (hx m i) (fun j => g j i)
      (fun j => hg j i) (w.avg i) (w.mono i) (w.norm i) η
      (by simpa only [Fintype.card_fin,Nat.cast_mul] using hi')
    simp only [Fintype.card_fin] at hb
    have hu := (mul_lt_mul_iff_right₀ hK).mp (hb.trans_lt (hc.trans_lt hm))
    have hm' := (le_max_right _ _).trans_lt (lt_of_pow_lt_pow_left₀ _ hη.le hu)
    change |w.avg i (fun n => (x m * ∏ j, z j).val i n)| ≤ _
    simp only [Subalgebra.coe_mul,Pi.mul_apply,w.eval_prod,he']
    linarith only [hm',hsmall]
  · simp
  · intro a b ha hb
    simpa only [mul_add,map_add,add_zero] using ha.add hb
  · intro c a ha
    simpa only [mul_smul_comm,map_smul,smul_eq_mul,mul_zero] using ha.const_mul c

end
end

                
section
open Filter Topology Finset

section

variable {w : E396Window} {d : ℕ} {R : (ℕ → ℕ) → Prop}

                                                                          
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.test_project_signed {V ν : w.A}
    (hV : ∀ i n, |V.val i n| ≤ ν.val i n)
    (hν : ∀ z ∈ w.tests d R, w.E ((ν - 1) * z) = 0) :
    ∃ g ∈ w.tests d R, (∀ i n, |g.val i n| ≤ 1) ∧
      ∀ z ∈ w.tests d R, w.E ((V - g) * z) = 0 := by
  let T := w.tests d R
  let X := (2:ℝ)⁻¹ • (V + ν)
  have he (i n) : X.val i n = (2:ℝ)⁻¹ * (V.val i n + ν.val i n) := rfl
  have hp : 0 ≤ X := by
    change (0 : ℕ → ℤ → ℝ) ≤ X.val
    intro i n
    change 0 ≤ X.val i n
    rw [he]
    linarith only [(abs_le.mp (hV i n)).1]
  have hu : X ≤ ν := by
    change X.val ≤ ν.val
    intro i n
    rw [he]
    linarith only [(abs_le.mp (hV i n)).2]
  obtain ⟨B, hB, hproj⟩ :=
    w.test_project _ (w.duals_bdd d R) X ν hp hu hν
  refine ⟨(2:ℝ) • B - 1, T.sub_mem (T.smul_mem hB.1 _) T.one_mem,?_,?_⟩
  · intro i n
    have hl : 0 ≤ B.val i n := hB.2.1 i n
    have hh : B.val i n ≤ 1 := hB.2.2 i n
    change |2 * B.val i n - 1| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  · intro z hz
    have hx : V - ((2:ℝ) • B - 1) = (2:ℝ) • (X - B) - (ν - 1) := by
      unfold X
      rw [smul_sub,smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
      abel
    rw [hx,sub_mul,smul_mul_assoc,map_sub,map_smul,hproj z hz,hν z hz,smul_zero,sub_zero]

                                                                        
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mem_tests_of_orth {x : w.A}
    (hx : ∀ i n, |x.val i n| ≤ 1)
    (h : ∀ y, (∀ z ∈ w.tests d R, w.E (y*z) = 0) → w.E (y*x) = 0) :
    x ∈ w.tests d R := by
  obtain ⟨g,hg,_,horth⟩ := E396Window.test_project_signed (ν := 1) (d := d) (R := R)
    (V := x) hx (by simp)
  have he : w.E ((x-g)^2) = 0 := by
    rw [sq,mul_sub,map_sub,h (x-g) horth,horth g hg,sub_zero]
  apply w.test_closed _ (w.duals_bdd d R) x ⟨1,hx⟩
  intro ε hε
  exact ⟨g,hg,he.trans_lt hε⟩

end
end

                 
section
open Filter Topology Finset Function
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_map_powerset {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (s : Finset ι) :
    (s.map e).powerset.erase ∅ = (s.powerset.erase ∅).map (mapEmbedding e).toEmbedding := by
  have h : (s.map e).powerset = s.powerset.map (mapEmbedding e).toEmbedding := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := mem_map.mp hU
      exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hV))
    · simp
  rw [h, map_erase]
  rfl

                                                                        
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_tail {α : Type*} [Fintype α] {d : ℕ} [NeZero d]
    (F : (Fin d → α) → ℝ) :
    (𝔼 y : Fin (d+1) → α, F (fun i => y i.succ)) = 𝔼 z, F z := by
  by_cases ha : Nonempty α
  · have h := Fintype.expect_equiv (Fin.consEquiv (n := d) (fun _ => α))
      (fun p => F p.2) (fun y => F (fun i => y i.succ)) (by
        intro p
        simp)
    rw [← Finset.univ_product_univ, Finset.expect_product] at h
    simpa only [Fintype.expect_const] using h.symm
  · have : IsEmpty α := not_nonempty_iff.mp ha
    have : IsEmpty (Fin d → α) := ⟨fun f => isEmptyElim (f 0)⟩
    have : IsEmpty (Fin (d+1) → α) := ⟨fun f => isEmptyElim (f 0)⟩
    simp

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_succ {d : ℕ} [NeZero d] (s : Finset (Fin d)) (h : ℕ)
    (g : Finset (Fin d) → ℤ → ℝ) (x : ℤ) :
    e396_interval_dual (s.map (Fin.succEmb d)) h
      (fun T => g (invFun (Finset.map (Fin.succEmb d)) T)) x =
    e396_interval_dual s h g x := by
  unfold e396_interval_dual
  rw [e396_map_powerset, ← e396_expect_tail (d := d)]
  apply Finset.expect_congr rfl
  intro y _
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro U _
  change g (invFun _ (U.map (Fin.succEmb d))) (x + ∑ i ∈ U.map (Fin.succEmb d), (y i).val) = _
  rw [Function.leftInverse_invFun (Finset.map_injective (Fin.succEmb d)) U, Finset.sum_map]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Dual.succ {w : E396Window} {d : ℕ} [NeZero d]
    {R : (ℕ → ℕ) → Prop} {x : w.A} (hx : w.Dual d R x) : w.Dual (d+1) R x := by
  obtain ⟨s,L,g,hL,hg,he⟩ := hx
  refine ⟨s.map (Fin.succEmb d),L,
    fun i T => g i (invFun (Finset.map (Fin.succEmb d)) T),hL,fun i T n => hg i _ n,?_⟩
  intro i n
  rw [e396_interval_dual_succ, he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Dual.mono {w : E396Window} {d e : ℕ} [NeZero d]
    {R S : (ℕ → ℕ) → Prop} {x : w.A} (hx : w.Dual d R x)
    (hd : d ≤ e) (hR : ∀ L, R L → S L) : w.Dual e S x := by
  induction e, hd using Nat.le_induction with
  | base =>
    obtain ⟨s,L,g,hL,hg,he⟩ := hx
    exact ⟨s,L,g,hR L hL,hg,he⟩
  | succ k hk ih =>
    have : NeZero k := ⟨by have := NeZero.ne d; omega⟩
    exact ih.succ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.duals_mono (w : E396Window) {d e : ℕ} {R S : (ℕ → ℕ) → Prop}
    (hd : d ≤ e) (hR : ∀ L, R L → S L) : w.duals d R ≤ w.duals e S := by
  apply Algebra.adjoin_le
  intro x hx
  change w.Dual d R x at hx
  by_cases h : d = 0
  · subst d
    obtain ⟨s,L,g,_,_,he⟩ := hx
    have h₀ : s = ∅ := by ext i; exact Fin.elim0 i
    have hx₁ : x = 1 := by
      apply Subtype.ext
      funext i n
      change x.val i n = 1
      rw [he, h₀]
      simp [e396_interval_dual]
    rw [hx₁]
    exact (w.duals e S).one_mem
  · have : NeZero d := ⟨h⟩
    exact Algebra.subset_adjoin (hx.mono hd hR)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.tests_mono (w : E396Window) {d e : ℕ} {R S : (ℕ → ℕ) → Prop}
    (hd : d ≤ e) (hR : ∀ L, R L → S L) : w.tests d R ≤ w.tests e S := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro ε hε
  obtain ⟨z,hz,hz'⟩ := hx.2 ε hε
  exact ⟨z,w.duals_mono hd hR hz,hz'⟩
end

                  
section
open scoped BigOperators
open Finset Function

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_split (c L : ℕ) (hc : 0 < c)
    (F : (ι → ℤ) → ℝ) :
    (𝔼 y : ι → Ico (0 : ℤ) ↑(c*L), F (fun i => (y i).val)) =
      𝔼 r : ι → Fin c, 𝔼 y : ι → Ico (0 : ℤ) L,
        F (fun i => (c:ℤ) * (y i).val + (r i).val) := by
  let I := Ico (0 : ℤ) L
  let J := Ico (0 : ℤ) ↑(c*L)
  have hc' : (0:ℤ) < c := by omega
  let e (z : (ι → Fin c) × (ι → I)) : ι → J := fun i =>
    ⟨(c:ℤ) * (z.2 i).val + (z.1 i).val, by
      obtain ⟨ha,hb⟩ := mem_Ico.mp (z.2 i).property
      have hv : ((z.1 i).val:ℤ) < c := by exact_mod_cast (z.1 i).isLt
      rw [mem_Ico, Nat.cast_mul]
      exact ⟨add_nonneg (mul_nonneg hc'.le ha) (by positivity),
        (add_lt_add_right hv _).trans_le (by
          rw [← mul_add_one]
          exact mul_le_mul_of_nonneg_left (by omega) hc'.le)⟩⟩
  have he : Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, ?_⟩
    · intro a b hab
      have h : ∀ i, (c:ℤ) * (a.2 i).val + (a.1 i).val = (c:ℤ) * (b.2 i).val + (b.1 i).val :=
        fun i => congrArg Subtype.val (congrFun hab i)
      have hr : a.1 = b.1 := by
        funext i
        apply Fin.ext
        have hmod := congrArg (fun z : ℤ => z % (c:ℤ)) (h i)
        rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a.1 i).isLt),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (b.1 i).isLt)] at hmod
        exact_mod_cast hmod
      refine Prod.ext hr ?_
      funext i
      apply Subtype.ext
      have hi := h i
      rw [hr] at hi
      exact mul_left_cancel₀ hc'.ne' (add_right_cancel hi)
    · simp [I, J, Int.card_Ico]
      rw [← Nat.cast_mul, Int.toNat_natCast, mul_pow]
  have h := Fintype.expect_bijective e he
    (fun z => F (fun i => (c:ℤ) * (z.2 i).val + (z.1 i).val))
    (fun y => F (fun i => (y i).val)) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  exact h.symm

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_dilate (s : Finset ι) (c L : ℕ) (hc : 0 < c)
    (g : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_interval_dual s (c*L) g (c*n) =
      𝔼 r : ι → Fin c, e396_interval_dual s L
        (fun T z => g T (c*z + ∑ i ∈ T, ((r i).val : ℤ))) n := by
  have h := e396_interval_split c L hc (fun y : ι → ℤ =>
    ∏ T ∈ s.powerset.erase ∅, g T (c*n + ∑ i ∈ T, y i))
  simpa only [e396_interval_dual, sum_add_distrib, mul_add, mul_sum, add_assoc] using h

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_zero_residues (s : Finset ι) (c : ℕ) (hc : 0 < c) :
    (𝔼 r : ι → Fin c, if ∀ i ∈ s, (r i).val = 0 then (1 : ℝ) else 0) =
      ((c:ℝ)⁻¹)^s.card := by
  let f (i : ι) (j : Fin c) : ℝ := if i ∈ s then (if j.val = 0 then 1 else 0) else 1
  have hf (r : ι → Fin c) :
      (if ∀ i ∈ s, (r i).val = 0 then (1:ℝ) else 0) = ∏ i, f i (r i) := by
    unfold f
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_ite_zero, prod_const_one]
    split_ifs <;> rfl
  have hg (i : ι) : (∑ j, f i j) / c = if i ∈ s then (c:ℝ)⁻¹ else 1 := by
    have hc' : (c:ℝ) ≠ 0 := by positivity
    by_cases hi : i ∈ s
    · have h : ∀ j : Fin c, j.val = 0 ↔ j = ⟨0,hc⟩ := fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
      simp [f, hi, h]
    · simp [f, hi, hc']
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [hf]
  rw [← Fintype.prod_sum f, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← card_univ, ← prod_const, ← prod_div_distrib]
  simp_rw [hg]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_residue (s : Finset ι) (c L : ℕ) (hc : 0 < c)
    (g : Finset ι → ℤ → ℝ) (n : ℤ) (r : ι → Fin c) :
    e396_interval_dual s L
        (fun T z =>
          if (c : ℤ) ∣ c*z + ∑ i ∈ T, ((r i).val : ℤ) then
            g T ((c*z + ∑ i ∈ T, ((r i).val : ℤ)) / c) else 0) n =
      (if ∀ i ∈ s, (r i).val = 0 then (1:ℝ) else 0) * e396_interval_dual s L g n := by
  by_cases h : ∀ i ∈ s, (r i).val = 0
  · rw [ite_eq_left h, one_mul]
    unfold e396_interval_dual
    apply Finset.expect_congr rfl
    intro y _
    apply Finset.prod_congr rfl
    intro T hT
    have ht := mem_powerset.mp (mem_erase.mp hT).2
    have hzero : (∑ i ∈ T, ((r i).val:ℤ)) = 0 :=
      sum_eq_zero fun i hi => by rw [h i (ht hi), Nat.cast_zero]
    dsimp only
    rw [hzero, add_zero, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by omega)]
  · rw [ite_eq_right h, zero_mul]
    push Not at h
    obtain ⟨i,hi,hr⟩ := h
    have hT : ({i} : Finset ι) ∈ s.powerset.erase ∅ := by simp [hi]
    have hn (z : ℤ) : ¬ (c:ℤ) ∣ c*z + ∑ j ∈ ({i}:Finset ι), ((r j).val:ℤ) := by
      rw [sum_singleton]
      intro hq
      have hd : (c:ℤ) ∣ ((r i).val:ℤ) := (dvd_add_right (dvd_mul_right _ z)).mp hq
      exact Nat.not_dvd_of_pos_of_lt (by omega) (r i).isLt (by exact_mod_cast hd)
    unfold e396_interval_dual
    apply Finset.expect_eq_zero
    intro y _
    exact prod_eq_zero hT (ite_eq_right (hn _))

                                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_inverse (s : Finset ι) (c L : ℕ) (hc : 0 < c)
    (g : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_interval_dual s (c*L)
      (fun T z => if (c:ℤ) ∣ z then g T (z / c) else 0) (c*n) =
      ((c:ℝ)⁻¹)^s.card * e396_interval_dual s L g n := by
  rw [e396_interval_dual_dilate s c L hc]
  simp_rw [e396_interval_dual_residue s c L hc g n]
  rw [← Finset.expect_mul, e396_interval_zero_residues s c hc]

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_supported (s : Finset ι) (hs : 2 ≤ s.card) (c L : ℕ)
    (g : Finset ι → ℤ → ℝ) (n : ℤ) (hn : ¬ (c:ℤ) ∣ n) :
    e396_interval_dual s L
      (fun T z => if (c:ℤ) ∣ z then g T (z / c) else 0) n = 0 := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
  unfold e396_interval_dual
  apply Finset.expect_eq_zero
  intro y _
  by_contra h
  have hall (T : Finset ι) (hT : T ∈ s.powerset.erase ∅) :
      (c:ℤ) ∣ n + ∑ l ∈ T, (y l).val := by
    by_contra he
    exact (prod_ne_zero_iff.mp h T hT) (ite_eq_right he)
  have ha := hall {i} (by simp [hi])
  have hb := hall {j} (by simp [hj])
  have hd := hall {i,j} (by simp [Finset.insert_subset_iff, hi,hj])
  rw [sum_singleton] at ha hb
  rw [sum_pair hij] at hd
  apply hn
  convert dvd_sub (dvd_add ha hb) hd using 1
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_undilate (s : Finset ι) (hs : 2 ≤ s.card) (c L : ℕ) (hc : 0 < c)
    (g : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_interval_dual s (c*L)
      (fun T z => if (c:ℤ) ∣ z then g T (z / c) else 0) n =
      ((c:ℝ)⁻¹)^s.card * (if (c:ℤ) ∣ n then e396_interval_dual s L g (n/c) else 0) := by
  by_cases hn : (c:ℤ) ∣ n
  · rw [ite_eq_left hn]
    obtain ⟨m,rfl⟩ := hn
    rw [Int.mul_ediv_cancel_left _ (by omega)]
    exact e396_interval_dual_inverse s c L hc g m
  · rw [ite_eq_right hn, mul_zero]
    exact e396_interval_dual_supported s hs c _ g n hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_residue_pair (i j : ι) (hij : i ≠ j) (c L : ℕ)
    (hc : 0 < c) (hL : 0 < L) (n : ℤ) :
    e396_interval_dual {i,j} (c*L) (fun _ z => if (c:ℤ) ∣ z then 1 else 0) n =
      ((c:ℝ)⁻¹)^2 * (if (c:ℤ) ∣ n then 1 else 0) := by
  have h := e396_interval_dual_undilate {i,j} (by rw [card_pair hij]) c L hc (fun _ _ => 1) n
  have hI : (Ico (0:ℤ) L).Nonempty := ⟨0, by simp [hL]⟩
  let : Nonempty (Ico (0:ℤ) L) := hI.to_subtype
  have he : e396_interval_dual {i,j} L (fun _ _ => 1) (n/c) = 1 := by
    simp only [e396_interval_dual, prod_const_one, Fintype.expect_const]
  rw [card_pair hij, he] at h
  exact h


                                                                             
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_pullback (s : Finset ι) (i j : ι) (hij : i ≠ j) (c L : ℕ)
    (hc : 0 < c) (hL : 0 < L) (g : Finset ι → ℤ → ℝ) (n : ℤ) :
    (if (c:ℤ) ∣ n then e396_interval_dual s L g (n/c) else 0) =
      (c:ℝ)^(2+s.card) *
        (e396_interval_dual {i,j} (c*L) (fun _ z => if (c:ℤ) ∣ z then 1 else 0) n *
          e396_interval_dual s (c*L)
            (fun T z => if (c:ℤ) ∣ z then g T (z/c) else 0) n) := by
  rw [e396_interval_dual_residue_pair i j hij c L hc hL n]
  by_cases hn : (c:ℤ) ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn, mul_one]
    obtain ⟨m,rfl⟩ := hn
    rw [Int.mul_ediv_cancel_left _ (by omega), e396_interval_dual_inverse s c L hc g,
        ← mul_assoc ((c:ℝ)⁻¹^2), ← pow_add, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero, zero_mul, mul_zero]

end
end

             
section
open Filter Topology Finset

section

variable {w : E396Window} {x y : w.A} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_ev_eq (hw : ∀ᶠ X in w.base, ∀ n, x.val X n = y.val X n) :
    w.E x = w.E y := by
  apply tendsto_nhds_unique _ (w.limit y)
  apply (w.limit x).congr'
  filter_upwards [hw] with X hX
  exact congrArg (w.avg X) (funext hX)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.minus (hx : w.bounded x) (hy : w.bounded y) :
    w.bounded (x-y) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  exact ⟨C+D,fun i n => (abs_sub _ _).trans (add_le_add (hC i n) (hD i n))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.stretch (w : E396Window) (c : ℕ) (x : w.A) (hx : w.bounded x) : w.A :=
  ⟨fun X n => x.val X (c*n), by
    obtain ⟨C,hC⟩ := hx
    exact w.bdd (f := fun X n => x.val X (c*n)) C (fun X n => hC X _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.liftMul (w : E396Window) (c : ℕ) (x : w.A) (hx : w.bounded x) : w.A :=
  ⟨fun X n => if (c:ℤ) ∣ n then x.val X (n/c) else 0, by
    obtain ⟨C,hC⟩ := hx
    apply w.bdd (f := fun X n => if (c:ℤ) ∣ n then x.val X (n/c) else 0) C
    intro X n
    split
    · exact hC _ _
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hC 0 0)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.stretch_eval (c : ℕ) (hx : w.bounded x) (X : ℕ) (n : ℤ) :
    (w.stretch c x hx).val X n = x.val X (c*n) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.liftMul_eval (c : ℕ) (hx : w.bounded x) (X : ℕ) (n : ℤ) :
    (w.liftMul c x hx).val X n = if (c:ℤ) ∣ n then x.val X (n/c) else 0 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.stretch (c : ℕ) (hx : w.bounded x) :
    w.bounded (w.stretch c x hx) := by
  obtain ⟨C,hC⟩ := hx
  exact ⟨C,fun X n => hC X _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.liftMul (c : ℕ) (hx : w.bounded x) :
    w.bounded (w.liftMul c x hx) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,fun X n => ?_⟩
  change |if (c:ℤ) ∣ n then x.val X (n/c) else 0| ≤ C
  split
  · exact hC _ _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hC 0 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.complex_limit (hw : w.harmonic B) (x : w.A) :
    Tendsto (fun X => lowDigitAvg X (B X) (fun n => (x.val X n : ℂ))) w.base
      (𝓝 (w.E x : ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.limit x)).congr'
  exact Eventually.of_forall fun X => lowDigitAvg_real X (B X) (fun n => x.val X n)

                                                                          
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.adjoint (hw : w.harmonic B) (h : lowDigitLong id B)
    {c : ℕ} (hc : 0 < c) (hx : w.bounded x) (hy : w.bounded y) :
    w.E (w.stretch c x hx * y) = (c:ℝ) * w.E (x * w.liftMul c y hy) := by
  let f := fun X (n:ℕ) => ((x.val X n : ℂ) * (y.val X ((n:ℤ) / (c:ℤ)) : ℂ))
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hd0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0)
  have hf : lowDigitBound id B f (C*D) := by
    intro a _
    apply Eventually.of_forall
    intro X n _
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC X _) (hD X _) (abs_nonneg _) hc0
  have ht := (lowDigitAvg_dilate h hc f (mul_nonneg hc0 hd0) hf).mono_left w.cofinal
  have hx' : w.bounded x := ⟨C,hC⟩
  have hy' : w.bounded y := ⟨D,hD⟩
  have h₁ := hw.complex_limit (x * w.liftMul c y hy')
  have h₂ := hw.complex_limit (w.stretch c x hx' * y)
  have h₃ := h₁.sub (h₂.const_mul (c:ℂ)⁻¹)
  have he : (w.E (x * w.liftMul c y hy') : ℂ) -
        (c:ℂ)⁻¹ * w.E (w.stretch c x hx' * y) = 0 := by
    refine tendsto_nhds_unique h₃ (ht.congr' ?_)
    apply Eventually.of_forall
    intro X
    have hc' : (c:ℤ) ≠ 0 := by omega
    simp only [id_eq,f,lowDigitDiv, Subalgebra.coe_mul, Pi.mul_apply,
      E396Window.liftMul_eval, E396Window.stretch_eval, Nat.cast_mul,
      Int.mul_ediv_cancel_left _ hc', Int.natCast_dvd_natCast, Complex.ofReal_mul,
      apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero, ite_mul, one_mul,zero_mul]
  have hw' := sub_eq_zero.mp he
  have heq := congrArg (fun z : ℂ => (c:ℂ)*z) hw'
  rw [mul_inv_cancel_left₀ (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)] at heq
  exact_mod_cast heq.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.stretch_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    {c : ℕ} (hc : 0 < c) (hx : w.bounded x) :
    w.E ((w.stretch c x hx)^2) ≤ (c:ℝ) * w.E (x^2) := by
  have he := hw.adjoint h hc (hx.mul hx) (w.bdd_one)
  rw [mul_one] at he
  rw [sq,sq]
  change w.E (w.stretch c (x*x) (hx.mul hx)) ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply w.E_mono
  change (x*x*w.liftMul c 1 w.bdd_one).val ≤ (x*x).val
  intro i n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, E396Window.liftMul_eval, Subalgebra.coe_one,
    Pi.one_apply]
  split <;> simp [mul_self_nonneg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.liftMul_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    {c : ℕ} (hc : 0 < c) (hx : w.bounded x) :
    (c:ℝ) * w.E ((w.liftMul c x hx)^2) = w.E (x^2) := by
  have he := hw.adjoint h hc (w.bdd_one) (hx.mul hx)
  have he1 : w.stretch c 1 w.bdd_one = 1 := rfl
  have he2 : w.liftMul c (x*x) (hx.mul hx) = (w.liftMul c x hx)^2 := by
    apply Subtype.ext
    ext X n
    simp only [Subalgebra.coe_mul, Pi.mul_apply, E396Window.liftMul_eval, Subalgebra.coe_pow,
      Pi.pow_apply]
    split <;> simp [sq]
  rw [he1,one_mul,one_mul,he2] at he
  rw [sq x]
  exact he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_stretch_val (w : E396Window) (u : ℕ) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ X in w.base, ∀ n : ℤ, (w.Y u).val X (c*n) = (w.Y u).val X n := by
  filter_upwards [w.cofinal (eventually_ge_atTop (c^u))] with X hX
  intro n
  have he : e396_SmoothAt u X (c*n.toNat) ↔ e396_SmoothAt u X n.toNat := by
    by_cases hn : n.toNat = 0
    · simp [hn]
    unfold e396_SmoothAt
    rw [Nat.primeFactors_mul hc.ne' hn]
    constructor
    · exact fun hq q hq' => hq q (mem_union_right _ hq')
    · intro h q hq
      rcases mem_union.mp hq with hq|hq
      · exact (Nat.pow_le_pow_left (Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hq)) _).trans hX
      · exact h q hq
  have hn : ((c:ℤ)*n).toNat = c * n.toNat := by
    by_cases h : 0 ≤ n
    · lift n to ℕ using h
      rw [← Nat.cast_mul,Int.toNat_natCast,Int.toNat_natCast]
    · have h' : (c:ℤ)*n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      rw [Int.toNat_of_nonpos h',Int.toNat_of_nonpos (by omega : n ≤ 0),mul_zero]
  rw [← hn] at he
  simp only [E396Window.Y]
  by_cases hp : e396_SmoothAt u X n.toNat
  · rw [ite_eq_left (he.mpr hp),ite_eq_left hp]
  · rw [ite_eq_right (he.not.mpr hp),ite_eq_right hp]

end
end

                
section
open Filter Topology Finset

section

variable {w : E396Window} {x : w.A} {d c : ℕ} {R : (ℕ → ℕ) → Prop} {B : ℕ → ℕ}

                                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.scaleClosed (w : E396Window) (R : (ℕ → ℕ) → Prop) (c : ℕ) : Prop where
  pos : ∀ L, R L → ∀ᶠ X in w.base, 0 < L X
  dvd : ∀ L, R L → ∀ᶠ X in w.base, c ∣ L X
  mul : ∀ L, R L → R (fun X => c * L X)
  div : ∀ L, R L → R (fun X => L X / c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.dualArray (w : E396Window) (s : Finset (Fin d)) (L : ℕ → ℕ)
    (g : ℕ → Finset (Fin d) → ℤ → ℝ) (hg : ∀ X T z, |g X T z| ≤ 1) : w.A :=
  ⟨fun X n => e396_interval_dual s (L X) (g X) n, w.bdd (f := fun X n =>
    e396_interval_dual s (L X) (g X) n) 1 (fun X n => e396_dual_le_one s _ _ (hg X) n)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dualArray_mem (w : E396Window) (s : Finset (Fin d)) {L : ℕ → ℕ}
    (hL : R L) (g : ℕ → Finset (Fin d) → ℤ → ℝ) (hg : ∀ X T z, |g X T z| ≤ 1) :
    w.dualArray s L g hg ∈ w.duals d R :=
  Algebra.subset_adjoin (show w.Dual d R _ from ⟨s,L,g,hL,hg,fun _ _ => rfl⟩)

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.scaleClosed.stretch (hR : w.scaleClosed R c) (hc : 0 < c)
    (hx : x ∈ w.duals d R) :
    ∃ y ∈ w.duals d R, ∀ᶠ X in w.base, ∀ n : ℤ, y.val X n = x.val X (c*n) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,L,g,hL,hg,he⟩ := hx
    let V := fun (r : Fin d → Fin c) (X : ℕ) (T : Finset (Fin d)) (z : ℤ) =>
      g X T (c*z + ∑ i ∈ T, ((r i).val : ℤ))
    have hv (r : Fin d → Fin c) (X : ℕ) (T : Finset (Fin d)) (z : ℤ) :
        |V r X T z| ≤ 1 := hg X T _
    let a (r : Fin d → Fin c) := w.dualArray s (fun X => L X / c) (V r) (hv r)
    let k : ℝ := (Fintype.card (Fin d → Fin c) : ℝ)⁻¹
    refine ⟨k • ∑ r, a r, (w.duals d R).smul_mem ((w.duals d R).sum_mem
      (fun r _ => w.dualArray_mem s (hR.div L hL) (V r) (hv r))) k, ?_⟩
    filter_upwards [hR.dvd L hL] with X hX
    intro n
    have hh := e396_interval_dual_dilate s c (L X / c) hc (g X) n
    rw [Nat.mul_div_cancel' hX] at hh
    change w.ev X n (k • ∑ r, a r) = _
    rw [he,hh,map_smul,map_sum,smul_eq_mul,Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rfl
  | algebraMap r =>
    exact ⟨algebraMap ℝ w.A r,(w.duals d R).algebraMap_mem r,Eventually.of_forall
      (fun _ _ => rfl)⟩
  | add a b _ _ ha hb =>
    obtain ⟨y,hy,hy'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    refine ⟨y+z,(w.duals d R).add_mem hy hz,?_⟩
    filter_upwards [hy',hz'] with X hyX hzX
    intro n
    simp only [Subalgebra.coe_add,Pi.add_apply,hyX,hzX]
  | mul a b _ _ ha hb =>
    obtain ⟨y,hy,hy'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    refine ⟨y*z,(w.duals d R).mul_mem hy hz,?_⟩
    filter_upwards [hy',hz'] with X hyX hzX
    intro n
    simp only [Subalgebra.coe_mul,Pi.mul_apply,hyX,hzX]

                                                                         
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.scaleClosed.liftMul (hR : w.scaleClosed R c) (hc : 0 < c)
    (hd : 2 ≤ d) (hne : ∃ L, R L) (hx : x ∈ w.duals d R) :
    ∃ y ∈ w.duals d R, ∀ᶠ X in w.base, ∀ n : ℤ,
      y.val X n = if (c:ℤ) ∣ n then x.val X (n/c) else 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let I := fun (_ : ℕ) (_ : Finset (Fin d)) (z : ℤ) => if (c:ℤ) ∣ z then (1:ℝ) else 0
  have hI : ∀ X T z, |I X T z| ≤ 1 := by intro X T z; unfold I; split <;> simp
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,L,g,hL,hg,he⟩ := hx
    let V := fun (X : ℕ) (T : Finset (Fin d)) (z : ℤ) =>
      if (c:ℤ) ∣ z then g X T (z/c) else 0
    have hv : ∀ X T z, |V X T z| ≤ 1 := by
      intro X T z
      unfold V
      split
      · exact hg _ _ _
      · simp
    refine ⟨_,(w.duals d R).smul_mem ((w.duals d R).mul_mem
      (w.dualArray_mem {i,j} (hR.mul L hL) I hI) (w.dualArray_mem s (hR.mul L hL) V hv)) ((c:ℝ)^(2+s.card)),?_⟩
    filter_upwards [hR.pos L hL] with X hX
    intro n
    rw [he]
    exact (e396_interval_dual_pullback s i j hij c (L X) hc hX (g X) n).symm
  | algebraMap r =>
    obtain ⟨L,hL⟩ := hne
    refine ⟨_,(w.duals d R).smul_mem (w.dualArray_mem {i,j} (hR.mul L hL) I hI) (r*(c:ℝ)^2),?_⟩
    filter_upwards [hR.pos L hL] with X hX
    intro n
    change (r * (c:ℝ)^2) *
        e396_interval_dual {i,j} (c*L X) (fun _ z => if (c:ℤ) ∣ z then 1 else 0) n =
      if (c:ℤ) ∣ n then r else 0
    rw [e396_interval_dual_residue_pair i j hij c _ hc hX n]
    split
    · field_simp
    · simp
  | add a b _ _ ha hb =>
    obtain ⟨y,hy,hy'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    refine ⟨y+z,(w.duals d R).add_mem hy hz,?_⟩
    filter_upwards [hy',hz'] with X hyX hzX
    intro n
    simp only [Subalgebra.coe_add,Pi.add_apply,hyX,hzX]
    split <;> simp
  | mul a b _ _ ha hb =>
    obtain ⟨y,hy,hy'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    refine ⟨y*z,(w.duals d R).mul_mem hy hz,?_⟩
    filter_upwards [hy',hz'] with X hyX hzX
    intro n
    simp only [Subalgebra.coe_mul,Pi.mul_apply,hyX,hzX]
    split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.tests_stretch (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : w.scaleClosed R c) (hc : 0 < c) (hx : x ∈ w.tests d R) :
    w.stretch c x hx.1 ∈ w.tests d R := by
  have hb : w.bounded x := hx.1
  refine ⟨hb.stretch c, ?_⟩
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := hx.2 (ε / c) (by positivity)
  obtain ⟨y,hy,hy'⟩ := hR.stretch hc ha
  have hb' := hb.minus (w.duals_bdd d R a ha)
  have he : w.E ((w.stretch c x hb - y)^2) = w.E ((w.stretch c (x-a) hb')^2) := by
    apply E396Window.E_ev_eq
    filter_upwards [hy'] with X hX
    intro n
    change (x.val X (c*n) - y.val X n)^2 = (x.val X (c*n) - a.val X (c*n))^2
    rw [hX]
  refine ⟨y,hy,?_⟩
  rw [he]
  apply (hw.stretch_sq h hc hb').trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < (c:ℝ))).mp ha'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.tests_liftMul (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : w.scaleClosed R c) (hc : 0 < c) (hd : 2 ≤ d) (hne : ∃ L, R L)
    (hx : x ∈ w.tests d R) : w.liftMul c x hx.1 ∈ w.tests d R := by
  have hb : w.bounded x := hx.1
  refine ⟨hb.liftMul c, ?_⟩
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := hx.2 (c * ε) (by positivity)
  obtain ⟨y,hy,hy'⟩ := hR.liftMul hc hd hne ha
  have hb' := hb.minus (w.duals_bdd d R a ha)
  have he : w.E ((w.liftMul c x hb - y)^2) = w.E ((w.liftMul c (x-a) hb')^2) := by
    apply E396Window.E_ev_eq
    filter_upwards [hy'] with X hX
    intro n
    simp only [Subalgebra.coe_pow, Pi.pow_apply, Subalgebra.coe_sub, Pi.sub_apply,
      E396Window.liftMul_eval,hX]
    split <;> simp
  refine ⟨y,hy,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (c:ℝ))
  rwa [he, hw.liftMul_sq h hc hb']

end
end

               
section
open scoped BigOperators
open Filter Topology Finset

section

variable {w : E396Window} {d : ℕ} {R : (ℕ → ℕ) → Prop} {L c M : ℕ → ℕ}

                                                                      
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_all (s : Finset (Fin d)) (k : ℕ)
    (g : Finset (Fin d) → ℤ → ℝ) (n : ℤ) :
    e396_interval_dual s k g n = e396_interval_dual univ k
      (fun T z => if T ⊆ s then g T z else 1) n := by
  unfold e396_interval_dual
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.prod_filter]
  congr 1
  ext T
  simp [and_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dual_uniform_subset (w : E396Window) (d : ℕ)
    (R : (ℕ → ℕ) → Prop) (L : ℕ → ℕ) (hL : R L) (x : w.A)
    (horth : ∀ z ∈ w.tests d R, w.E (x*z) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ s : Finset (Fin d), ∀ g : Finset (Fin d) → ℤ → ℝ,
      (∀ U z, |g U z| ≤ 1) →
      |w.avg X (fun n => x.val X n * e396_interval_dual s (L X) g n)| ≤ ε := by
  filter_upwards [w.uniform_dual d R L hL x horth ε hε] with X hu
  intro s g hg
  simp_rw [e396_interval_dual_all s]
  apply hu
  intro T z
  split
  · exact hg _ _
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slow_scale (w : E396Window)
    (hL : Tendsto (fun X => L X / M X) w.base atTop)
    (hc : ∀ᶠ X in w.base, 0 < c X ∧ c X ≤ M X) :
    ∃ K : ℕ → ℕ, Tendsto K w.base atTop ∧
      ∀ᶠ X in w.base, K X * (c X * K X + 1) ≤ L X := by
  apply w.diagonal (fun k X => k * (c X * k + 1) ≤ L X)
  intro k
  filter_upwards [hc,hL.eventually (eventually_ge_atTop (k*k+k))] with X hX hK
  have hp := hX.1.trans_le hX.2
  calc
    _ ≤ k * (M X * k + M X) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ hX.2) hp)
    _ = (k*k+k) * M X := by ring
    _ ≤ _ := (Nat.le_div_iff_mul_le hp).mp hK

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dual_vary_bound (w : E396Window) (X : ℕ) (x : w.A)
    (s : Finset (Fin d)) (a L k : ℕ) (hk : 0 < k) (hle : k * (a*k+1) ≤ L)
    (g : Finset (Fin d) → ℤ → ℝ) (hg : ∀ U z, |g U z| ≤ 1)
    {C ε : ℝ} (hC : w.avg X (fun n => |x.val X n|) ≤ C)
    (hu : ∀ G : Finset (Fin d) → ℤ → ℝ, (∀ U z, |G U z| ≤ 1) →
      |w.avg X (fun n => x.val X n * e396_interval_dual s k G n)| ≤ ε) :
    |w.avg X (fun n => x.val X n * e396_interval_dual s L g (a*n))| ≤
      ((d:ℝ) * (2 / k)) * C + ε := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hle
  have : Nonempty (Ico (0:ℤ) L) := ⟨⟨0,by simp [hL]⟩⟩
  let V (n : ℤ) := 𝔼 r : Fin d → Ico (0:ℤ) L, e396_interval_dual s k
    (fun T z => g T (a*z + ∑ i ∈ T, (r i).val)) n
  have he (n : ℤ) : |e396_interval_dual s L g (a*n) - V n| ≤ d * (2 / (k:ℝ)) := by
    refine (e396_interval_dual_localize_affine a s L k hL hk g (fun T _ => hg T) n).trans ?_
    rw [Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (k:ℝ) * ((a:ℝ)*k+1) ≤ L := by exact_mod_cast hle
    linarith
  rw [← sub_zero (w.avg X (fun n => x.val X n * e396_interval_dual s L g (a*n)))]
  refine (abs_sub_le _ (w.avg X (fun n => x.val X n * V n)) 0).trans ?_
  rw [sub_zero,← map_sub]
  apply add_le_add
  · apply (e396_linear_abs _ (w.mono X) _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (d:ℝ) * (2/k)))
    rw [← smul_eq_mul ((d:ℝ)*(2/k)), ← map_smul]
    apply w.mono
    intro n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    rw [mul_comm |x.val X n|]
    exact mul_le_mul_of_nonneg_right (he n) (abs_nonneg _)
  · simp only [V,Finset.mul_expect,e396_map_expect]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty
      (fun _ _ => hu _ (fun T z => hg T _)))

                                                                        
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dual_vary_mem (w : E396Window)
    (s : Finset (Fin d)) (g : ℕ → Finset (Fin d) → ℤ → ℝ)
    (hg : ∀ X T z, |g X T z| ≤ 1)
    (hL : Tendsto (fun X => L X / M X) w.base atTop)
    (hc : ∀ᶠ X in w.base, 0 < c X ∧ c X ≤ M X)
    (z : w.A) (he : ∀ X n, z.val X n = e396_interval_dual s (L X) (g X) (c X*n)) :
    z ∈ w.tests d (fun K => Tendsto K w.base atTop) := by
  apply E396Window.mem_tests_of_orth (fun X n => by rw [he]; exact e396_dual_le_one _ _ _ (hg X) _)
  intro x horth
  have hm : w.moments x.val := x.property
  obtain ⟨C,hC⟩ := hm 1 0
  simp only [pow_one,add_zero] at hC
  obtain ⟨K,hK,hl⟩ := w.slow_scale hL hc
  have hδ := (((tendsto_natCast_atTop_atTop.comp hK).const_div_atTop (2:ℝ)).const_mul
    (d:ℝ)).mul_const C
  rw [mul_zero,zero_mul] at hδ
  refine tendsto_nhds_unique (w.limit _) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [hC,hK.eventually (eventually_gt_atTop 0),hl,hδ.eventually
    (gt_mem_nhds (half_pos hε)),w.dual_uniform_subset d (fun K => Tendsto K w.base atTop)
    K hK x horth _ (half_pos hε)] with X hc' hk hx ht hu
  rw [Real.dist_eq,sub_zero]
  change |w.avg X (fun n => x.val X n * z.val X n)| < ε
  simp_rw [he]
  exact (w.dual_vary_bound X x s _ _ _ hk hx (g X) (hg X) hc' (hu s)).trans_lt
    ((add_lt_add_left ht _).trans_eq (add_halves ε))

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.varStretch (w : E396Window) (c : ℕ → ℕ) (z : w.A) (hz : w.bounded z) : w.A :=
  ⟨fun X n => z.val X (c X*n), by
    obtain ⟨C,hC⟩ := hz
    exact w.bdd (f := fun X n => z.val X (c X*n)) C (fun X _ => hC X _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.duals_vary_mem (w : E396Window)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (hc : ∀ᶠ X in w.base, 0 < c X ∧ c X ≤ M X) (z : w.A) (hz : z ∈ w.duals d R) :
    w.varStretch c z (w.duals_bdd d R z hz) ∈ w.tests d (fun K => Tendsto K w.base atTop) := by
  let T := w.tests d (fun K => Tendsto K w.base atTop)
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨s,L,g,hL,hg,he⟩ := ha
    exact w.dual_vary_mem s g hg (hR L hL) hc _ (fun X _ => he X _)
  | algebraMap r => exact T.algebraMap_mem r
  | add a b _ _ ha hb => exact T.add_mem ha hb
  | mul a b _ _ ha hb => exact T.mul_mem ha hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.tests_of_ratio (w : E396Window)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop) :
    w.tests d R ≤ w.tests d (fun K => Tendsto K w.base atTop) :=
  w.tests_mono le_rfl (fun L hL => tendsto_atTop_mono
    (fun X => Nat.div_le_self (L X) (M X)) (hR L hL))

end
end
