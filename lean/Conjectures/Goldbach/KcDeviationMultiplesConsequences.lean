import Mathlib
import Conjectures.Goldbach.KcDeviationMultiplesComparison
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel

namespace KcMultCons

open Filter Finset KcDev.SingularWheel
open scoped Topology

private lemma V_eq_primorial (z : ℝ) :
    (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p) =
      KcDev.SingularWheel.V (Nat.floor z) := by
  unfold KcDev.SingularWheel.V primorial
  rfl

private lemma V_dvd_prime_le (zn p : ℕ) (hp : Nat.Prime p) (hpz : p ≤ zn) :
    p ∣ KcDev.SingularWheel.V zn := by
  have hmem : p ∈ (Finset.range (zn + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have heq : KcDev.SingularWheel.V zn = ∏ q ∈ (Finset.range (zn + 1)).filter Nat.Prime, q := by
    unfold KcDev.SingularWheel.V primorial
    rfl
  rw [heq]
  exact Finset.dvd_prod_of_mem id hmem

private lemma V_ge_six {zn : ℕ} (hzn : 3 ≤ zn) : 6 ≤ KcDev.SingularWheel.V zn := by
  have h2 : 2 ∣ KcDev.SingularWheel.V zn := V_dvd_prime_le zn 2 Nat.prime_two (by omega)
  have h3 : 3 ∣ KcDev.SingularWheel.V zn := V_dvd_prime_le zn 3 Nat.prime_three (by omega)
  have h6 : 6 ∣ KcDev.SingularWheel.V zn := ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)).mul_dvd_of_dvd_of_dvd h2 h3
  exact Nat.le_of_dvd (V_pos zn) h6

private lemma SV_eq_ratio_of_dvd {zn n : ℕ} (hdvd : KcDev.SingularWheel.V zn ∣ n) :
    SV zn n = (KcDev.SingularWheel.V zn : ℝ) / ((KcDev.SingularWheel.V zn).totient : ℝ) := by
  set d := KcDev.SingularWheel.V zn
  have hd0 : 0 < d := V_pos zn
  have : NeZero d := ⟨hd0.ne'⟩
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast V_totient_pos zn
  have hcnt : goldbachCoprimeCount n d = d.totient := by
    unfold goldbachCoprimeCount
    have hn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr hdvd
    have hbij : {c : ZMod d // IsUnit c ∧ IsUnit ((n : ZMod d) - c)} ≃ (ZMod d)ˣ :=
      { toFun := fun x => x.2.1.unit,
        invFun := fun u => ⟨(u : ZMod d), Units.isUnit u, by rw [hn0, zero_sub]; exact (Units.isUnit u).neg⟩,
        left_inv := fun x => by ext; exact x.2.1.unit_spec,
        right_inv := fun u => by ext; exact (Units.isUnit u).unit_spec }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  unfold SV
  rw [show KcDev.SingularWheel.V zn = d from rfl, hcnt]
  field_simp [htot_pos.ne']

private lemma sigmaZ_mul_V {zn m : ℕ} (hm : 0 < m) :
    sigmaZ zn (KcDev.SingularWheel.V zn * m) = sigmaZ zn m := by
  set d := KcDev.SingularWheel.V zn
  have hd0 : d ≠ 0 := (V_pos zn).ne'
  unfold sigmaZ
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
  constructor
  · rintro ⟨⟨hp, hpm, _, hm0⟩, hgt⟩
    refine ⟨⟨hp, ?_, hm0⟩, hgt⟩
    rcases hp.dvd_mul.mp hpm with hpd | hpm'
    · exfalso
      have heq : d = ∏ q ∈ (Finset.range (zn + 1)).filter Nat.Prime, q := by
        unfold d KcDev.SingularWheel.V primorial; rfl
      rw [heq] at hpd
      obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hpd
      have hqf := Finset.mem_filter.mp hq
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hqf.2).mp hpq
      have hq_le : q ≤ zn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqf.1)
      omega
    · exact hpm'
  · rintro ⟨⟨hp, hpm, hm0⟩, hgt⟩
    exact ⟨⟨hp, dvd_mul_of_dvd_right hpm d, hd0, hm0⟩, hgt⟩

private lemma S_pos (n : ℕ) : 0 < S n := by
  unfold S
  have hprod : 0 < ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    exact div_pos (by linarith) (by linarith)
  exact mul_pos (mul_pos zero_lt_two C2_pos) hprod

private lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

private lemma w_le_log {k B : ℕ} (hk : k ≤ B) (hB : 1 ≤ B) : w k ≤ Real.log (B : ℝ) := by
  unfold w
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hB)

private lemma sum_w_Icc_le_theta (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, w m ≤ 2 * (M : ℝ) := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, w m = Chebyshev.theta (M : ℝ) := by
    unfold Chebyshev.theta w
    rw [Nat.floor_natCast, Finset.sum_filter]
    have hset : Finset.Ioc 0 M = Finset.Icc 1 M := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hset]
  rw [h1]
  have h2 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have h := Real.log_le_log (by norm_num) h4
    rwa [Real.log_exp] at h
  exact h2.trans (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg M))

private lemma shift_diff_P {n k h B : ℕ} (hhn : h < n) (hnkB : n + k ≤ B) (hB : 1 ≤ B) :
    |(∑ t ∈ Finset.Icc 1 h, w (n - t)) - (∑ t ∈ Finset.Icc 1 h, w (n + k - t))| ≤
      2 * (k : ℝ) * Real.log (B : ℝ) := by
  have hrew : ∀ m : ℕ, h < m →
      ∑ t ∈ Finset.Icc 1 h, w (m - t) = ∑ j ∈ Finset.Ico (m - h) m, w j := by
    intro m hm
    refine Finset.sum_bij (fun t _ => m - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨m - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hrew n hhn, hrew (n + k) (by omega)]
  set A := Finset.Ico (n - h) n
  set Bset := Finset.Ico (n + k - h) (n + k)
  have hdiff_eq : (∑ j ∈ A, w j) - (∑ j ∈ Bset, w j) =
      (∑ j ∈ A \ Bset, w j) - (∑ j ∈ Bset \ A, w j) := by
    have hA1 : A \ (A ∩ Bset) = A \ Bset := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hB1 : Bset \ (A ∩ Bset) = Bset \ A := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h1 := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := A) (s₂ := Bset))
    have h2 := Finset.sum_sdiff (f := w) (Finset.inter_subset_right (s₁ := A) (s₂ := Bset))
    rw [hA1] at h1
    rw [hB1] at h2
    linarith
  rw [hdiff_eq]
  have hAB_sub : A \ Bset ⊆ Finset.Ico (n - h) (n - h + k) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hj
    rw [Finset.mem_Ico]
    omega
  have hBA_sub : Bset \ A ⊆ Finset.Ico n (n + k) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hj
    rw [Finset.mem_Ico]
    omega
  have hsum1 : ∑ j ∈ A \ Bset, w j ≤ (k : ℝ) * Real.log (B : ℝ) := by
    have hcard : ((A \ Bset).card : ℝ) ≤ (k : ℝ) := by
      have h1 := Finset.card_le_card hAB_sub
      rw [Nat.card_Ico] at h1
      have h2 : (A \ Bset).card ≤ k := by omega
      exact_mod_cast h2
    calc ∑ j ∈ A \ Bset, w j ≤ ∑ _j ∈ A \ Bset, Real.log (B : ℝ) := by
          refine Finset.sum_le_sum fun j hj => w_le_log ?_ hB
          have := Finset.mem_Ico.mp (Finset.sdiff_subset hj)
          omega
      _ = ((A \ Bset).card : ℝ) * Real.log (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hB))
  have hsum2 : ∑ j ∈ Bset \ A, w j ≤ (k : ℝ) * Real.log (B : ℝ) := by
    have hcard : ((Bset \ A).card : ℝ) ≤ (k : ℝ) := by
      have h1 := Finset.card_le_card hBA_sub
      rw [Nat.card_Ico] at h1
      have h2 : (Bset \ A).card ≤ k := by omega
      exact_mod_cast h2
    calc ∑ j ∈ Bset \ A, w j ≤ ∑ _j ∈ Bset \ A, Real.log (B : ℝ) := by
          refine Finset.sum_le_sum fun j hj => w_le_log ?_ hB
          have := Finset.mem_Ico.mp (Finset.sdiff_subset hj)
          omega
      _ = ((Bset \ A).card : ℝ) * Real.log (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hB))
  have hnn1 : 0 ≤ ∑ j ∈ A \ Bset, w j := Finset.sum_nonneg fun _ _ => w_nonneg _
  have hnn2 : 0 ≤ ∑ j ∈ Bset \ A, w j := Finset.sum_nonneg fun _ _ => w_nonneg _
  rw [abs_le]
  constructor <;> linarith

private lemma NS_card_le {N V : ℕ} (hV : 0 < V) :
    (((Finset.Icc (N + 1) (2 * N)).filter (fun n => V ∣ n)).card : ℝ) ≤ 2 * (N : ℝ) / (V : ℝ) := by
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hinj : ((Finset.Icc (N + 1) (2 * N)).filter (fun n => V ∣ n)).card ≤
      (Finset.Icc 1 (2 * N / V)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / V) ?_ ?_
    · intro n hn
      have hnf := Finset.mem_filter.mp hn
      have hni := Finset.mem_Icc.mp hnf.1
      have hmul : V * (n / V) = n := Nat.mul_div_cancel' hnf.2
      simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hni.2⟩
      by_contra h0
      have hdiv0 : n / V = 0 := Nat.eq_zero_of_not_pos h0
      rw [hdiv0, mul_zero] at hmul
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
      dsimp only at heq
      rw [← h1, ← h2, heq]
  rw [Nat.card_Icc] at hinj
  have hnat : ((Finset.Icc (N + 1) (2 * N)).filter (fun n => V ∣ n)).card ≤ 2 * N / V := by
    have hle : 2 * N / V + 1 - 1 = 2 * N / V := Nat.add_sub_cancel _ 1
    rwa [hle] at hinj
  have hdiv : ((2 * N / V : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (V : ℝ) := by
    rw [le_div_iff₀ hVpos]
    exact_mod_cast Nat.div_mul_le_self (2 * N) V
  exact (by exact_mod_cast hnat : _ ≤ ((2 * N / V : ℕ) : ℝ)).trans hdiv

private lemma part2_vacuous (h : ℕ → ℕ) (z : ℕ → ℝ)
    (hhN : ∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2)
    (hz : Filter.Tendsto z Filter.atTop Filter.atTop)
    (hVle : ∀ N : ℕ, 16 ≤ N → ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℕ) : ℝ) ≤ Real.log (h N : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      ((∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (((Finset.Icc (N + 1) (3 * N)).filter (fun n : ℕ => ¬ ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) ≥ c * (h N : ℝ)))).card : ℝ) ≤ ε * (N : ℝ)) →
      (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => KcDev.SingularWheel.V (Nat.floor (z N)) ∣ n ∧
          (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) < (c - ε) * (h N : ℝ) * S n)).card : ℝ) ≤
          ε * (N : ℝ) / (KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ))) := by
  refine ⟨100, by norm_num, fun H => ?_⟩
  exfalso
  obtain ⟨N1, hN1⟩ := H (1 / 2) (by norm_num)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hz.eventually (Filter.eventually_ge_atTop (3 : ℝ)))
  set N := max (max N1 N2) 16
  have hN16 : 16 ≤ N := le_max_right _ _
  have hN_N1 : N1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_N2 : N2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hzn3 : 3 ≤ Nat.floor (z N) := Nat.le_floor (by norm_num; exact hN2 N hN_N2)
  have hV6 : (6 : ℝ) ≤ (KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) := by exact_mod_cast V_ge_six hzn3
  have hlogh : (6 : ℝ) ≤ Real.log (h N : ℝ) := le_trans hV6 (hVle N hN16)
  have hh1 : 1 ≤ h N := by
    by_contra h0
    have heq0 : h N = 0 := by omega
    rw [heq0, Nat.cast_zero, Real.log_zero] at hlogh
    linarith
  have hh_pos : (0 : ℝ) < (h N : ℝ) := by exact_mod_cast hh1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbad := hN1 N hN_N1
  set I := Finset.Icc (N + 1) (3 * N)
  set Good := I.filter (fun n : ℕ => (∑ t ∈ Finset.Icc 1 (h N), w (n - t)) ≥ 100 * (h N : ℝ))
  set Bad := I.filter (fun n : ℕ => ¬ ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) ≥ 100 * (h N : ℝ)))
  have hcard_I : I.card = 2 * N := by rw [Nat.card_Icc]; omega
  have hpart : Good.card + Bad.card = I.card := Finset.card_filter_add_card_filter_not _
  have hgood_card : (3 / 2 : ℝ) * (N : ℝ) ≤ (Good.card : ℝ) := by
    have hpR : (Good.card : ℝ) + (Bad.card : ℝ) = 2 * (N : ℝ) := by exact_mod_cast (hpart.trans hcard_I)
    linarith
  have hlower : 150 * (N : ℝ) * (h N : ℝ) ≤ ∑ n ∈ I, ∑ t ∈ Finset.Icc 1 (h N), w (n - t) := by
    calc 150 * (N : ℝ) * (h N : ℝ)
        = (3 / 2 : ℝ) * (N : ℝ) * (100 * (h N : ℝ)) := by ring
      _ ≤ (Good.card : ℝ) * (100 * (h N : ℝ)) := mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ = ∑ _n ∈ Good, (100 * (h N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Good, ∑ t ∈ Finset.Icc 1 (h N), w (n - t) :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ I, ∑ t ∈ Finset.Icc 1 (h N), w (n - t) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => w_nonneg _)
  have hupper : ∑ n ∈ I, ∑ t ∈ Finset.Icc 1 (h N), w (n - t) ≤ 6 * (N : ℝ) * (h N : ℝ) := by
    rw [Finset.sum_comm]
    have hper_t : ∀ t ∈ Finset.Icc 1 (h N), ∑ n ∈ I, w (n - t) ≤ 6 * (N : ℝ) := by
      intro t ht
      have ht_le : t ≤ h N := (Finset.mem_Icc.mp ht).2
      have hthalf : t ≤ N := by
        have := hhN N hN16
        have : (t : ℝ) ≤ (N : ℝ) / 2 := le_trans (by exact_mod_cast ht_le) this
        have : (t : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      have hsub : I.image (fun n => n - t) ⊆ Finset.Icc 1 (3 * N) := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_Icc] at hn ⊢
        omega
      have hinj : Set.InjOn (fun n => n - t) (I : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
        dsimp only at heq
        omega
      have heq_img : ∑ n ∈ I, w (n - t) = ∑ m ∈ I.image (fun n => n - t), w m :=
        (Finset.sum_image hinj).symm
      rw [heq_img]
      calc ∑ m ∈ I.image (fun n => n - t), w m
          ≤ ∑ m ∈ Finset.Icc 1 (3 * N), w m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => w_nonneg _)
        _ ≤ 2 * ((3 * N : ℕ) : ℝ) := sum_w_Icc_le_theta (3 * N)
        _ = 6 * (N : ℝ) := by push_cast; ring
    calc ∑ t ∈ Finset.Icc 1 (h N), ∑ n ∈ I, w (n - t)
        ≤ ∑ _t ∈ Finset.Icc 1 (h N), (6 * (N : ℝ)) := Finset.sum_le_sum hper_t
      _ = ((Finset.Icc 1 (h N)).card : ℝ) * (6 * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 6 * (N : ℝ) * (h N : ℝ) := by rw [Nat.card_Icc]; simp [Nat.add_sub_cancel]; ring
  nlinarith

theorem core : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); let Vz := fun zz : ℝ => ∏ p ∈ (Finset.range (Nat.floor zz + 1)).filter (fun p : ℕ => Nat.Prime p), p; ∀ (h : ℕ → ℕ) (z : ℕ → ℝ), (∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2) → Filter.Tendsto z Filter.atTop Filter.atTop → (∀ N : ℕ, 16 ≤ N → (Vz (z N) : ℝ) ≤ Real.log (h N : ℝ)) → Filter.Tendsto (fun N : ℕ => (Vz (z N) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) Filter.atTop (nhds 0) → ((Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ))) Filter.atTop (nhds 0)) → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => Vz (z N) ∣ n ∧ |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n)).card : ℝ) ≤ ε * (N : ℝ) / (Vz (z N) : ℝ)) ∧ (∃ c : ℝ, 0 < c ∧ ((∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (3 * N)).filter (fun n : ℕ => ¬ ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) ≥ c * (h N : ℝ)))).card : ℝ) ≤ ε * (N : ℝ)) → (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => Vz (z N) ∣ n ∧ (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) < (c - ε) * (h N : ℝ) * S n)).card : ℝ) ≤ ε * (N : ℝ) / (Vz (z N) : ℝ))))) := by
  classical
  dsimp only
  obtain ⟨C_mc, hC_mc, hMC⟩ := Conjectures.Goldbach.KcDeviationMultiplesComparison
  intro h z hhN hz_inf hVle hVratio
  have hVz_eq : ∀ N : ℕ, (∏ p ∈ (Finset.range (Nat.floor (z N) + 1)).filter (fun p : ℕ => Nat.Prime p), p) =
      KcDev.SingularWheel.V (Nat.floor (z N)) := fun N => V_eq_primorial (z N)
  refine ⟨?_, ?_⟩
  · -- Part 1
    intro hL1 ε hε
    have hε0 : 0 < ε := hε
    -- Gather all eventual conditions on N
    have hev_z : ∀ᶠ N : ℕ in Filter.atTop, max 8 (96 / ε) ≤ z N :=
      hz_inf.eventually (Filter.eventually_ge_atTop (max 8 (96 / ε)))
    have hev_z2 : ∀ᶠ N : ℕ in Filter.atTop, (36 * C_mc / ε ^ 2) * (1 / z N) ≤ ε / 6 ∧
        (24 / ε) ^ 2 * (12 / (Nat.floor (z N) : ℝ) ^ 2 + 2 / (Nat.floor (z N) : ℝ)) ≤ ε / 6 := by
      have hz_inv : Filter.Tendsto (fun N : ℕ => 1 / z N) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hz_inf
      have hfl_inf : Filter.Tendsto (fun N : ℕ => (Nat.floor (z N) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr fun B => ?_
        filter_upwards [hz_inf.eventually (Filter.eventually_ge_atTop (B + 1))] with N hN
        linarith [Nat.lt_floor_add_one (z N)]
      have h1 : Filter.Tendsto (fun N : ℕ => (36 * C_mc / ε ^ 2) * (1 / z N)) Filter.atTop (nhds 0) := by
        simpa using hz_inv.const_mul (36 * C_mc / ε ^ 2)
      have h2 : Filter.Tendsto (fun N : ℕ => (24 / ε) ^ 2 * (12 / (Nat.floor (z N) : ℝ) ^ 2 + 2 / (Nat.floor (z N) : ℝ)))
          Filter.atTop (nhds 0) := by
        have ha : Filter.Tendsto (fun N : ℕ => 12 / (Nat.floor (z N) : ℝ) ^ 2) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hfl_inf)
        have hb : Filter.Tendsto (fun N : ℕ => 2 / (Nat.floor (z N) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hfl_inf
        simpa using (ha.add hb).const_mul ((24 / ε) ^ 2)
      exact (h1.eventually (ge_mem_nhds (by positivity))).and (h2.eventually (ge_mem_nhds (by positivity)))
    have hev_Vrat : ∀ᶠ N : ℕ in Filter.atTop,
        (36 * C_mc / ε ^ 2) * ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) ≤ ε / 6 ∧
        (6 / ε) * (8 * ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))) ≤ ε / 6 := by
      have hVr : Filter.Tendsto (fun N : ℕ => (KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))
          Filter.atTop (nhds 0) := by
        refine hVratio.congr fun N => ?_
        rw [hVz_eq N]
      have h1 : Filter.Tendsto (fun N : ℕ => (36 * C_mc / ε ^ 2) * ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)))
          Filter.atTop (nhds 0) := by simpa using hVr.const_mul (36 * C_mc / ε ^ 2)
      have h2 : Filter.Tendsto (fun N : ℕ => (6 / ε) * (8 * ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))))
          Filter.atTop (nhds 0) := by simpa using (hVr.const_mul 8).const_mul (6 / ε)
      exact (h1.eventually (ge_mem_nhds (by positivity))).and (h2.eventually (ge_mem_nhds (by positivity)))
    have hev_L1 : ∀ᶠ N : ℕ in Filter.atTop,
        (6 / ε) * ((∑ n ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ))) ≤ ε / 6 := by
      have h1 : Filter.Tendsto (fun N : ℕ => (6 / ε) * ((∑ n ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa using (hL1.congr fun N => by rfl).const_mul (6 / ε)
      exact h1.eventually (ge_mem_nhds (by positivity))
    have hev_Nlog : ∀ᶠ N : ℕ in Filter.atTop,
        (24 / ε) ^ 2 * ((1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) ≤ ε / 6 ∧
        Real.log (N : ℝ) ≤ (N : ℝ) ∧ 16 ≤ N := by
      have ht_log3 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
      have ht_N : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
      have ht_N3 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 3 / (N : ℝ)) Filter.atTop (nhds 0) :=
        ht_log3.comp ht_N
      have ht_big : Filter.Tendsto (fun N : ℕ => (24 / ε) ^ 2 * (16 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa using (ht_N3.const_mul 16).const_mul ((24 / ε) ^ 2)
      have hbig : ∀ᶠ N : ℕ in Filter.atTop, (24 / ε) ^ 2 * (16 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))) ≤ ε / 6 :=
        ht_big.eventually (ge_mem_nhds (by positivity))
      filter_upwards [hbig, Filter.eventually_ge_atTop 100] with N hNb hN100
      have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 : Real.exp 2 ≤ (N : ℝ) := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_three
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos 1]
        have h2 := Real.log_le_log (Real.exp_pos 2) h1
        rwa [Real.log_exp] at h2
      have h1log2 : 1 + Real.log (2 * (N : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hsq_le : (1 + Real.log (2 * (N : ℝ))) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by linarith)]
        have := pow_le_pow_left₀ hnn h1log2 2
        linarith [show (4 * Real.log (N : ℝ)) ^ 2 = 16 * (Real.log (N : ℝ)) ^ 2 by ring]
      refine ⟨?_, ?_, by omega⟩
      · have hmul : (1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ) ≤ 16 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
          rw [show 16 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) = (16 * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le (by linarith)) (by linarith)
        exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans hNb
      · exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hev_z.and (hev_z2.and (hev_Vrat.and (hev_L1.and hev_Nlog))))
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨hz_ge, ⟨hz_err1, hz_err2⟩, ⟨hVr_err1, hVr_err2⟩, hL1_err, ⟨hNlog_err, hlogN_le_N, hN16⟩⟩ := hN0 N hN
    set zn : ℕ := Nat.floor (z N)
    set VN : ℕ := KcDev.SingularWheel.V zn
    have hgoal_rew :
        (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ =>
          (∏ p ∈ (Finset.range (Nat.floor (z N) + 1)).filter (fun p : ℕ => Nat.Prime p), p) ∣ n ∧
          |(∑ t ∈ Finset.Icc 1 (h N), (if Nat.Prime t then Real.log (t : ℝ) else 0) *
              (if Nat.Prime (n - t) then Real.log ((n - t : ℕ) : ℝ) else 0)) -
            (h N : ℝ) * (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))| >
            ε * (h N : ℝ) * (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)))).card : ℝ) =
        (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => VN ∣ n ∧
          |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n)).card : ℝ) := by
      congr 1
    rw [hgoal_rew, hVz_eq N]
    have hz8 : (8 : ℝ) ≤ z N := le_trans (le_max_left _ _) hz_ge
    have hz96 : 96 / ε ≤ z N := le_trans (le_max_right _ _) hz_ge
    have hzn8 : 8 ≤ zn := Nat.le_floor (by norm_num; exact hz8)
    have hzn_pos : (0 : ℝ) < (zn : ℝ) := by exact_mod_cast (show 0 < zn by omega)
    have hV6 : (6 : ℝ) ≤ (VN : ℝ) := by exact_mod_cast V_ge_six (by omega : 3 ≤ zn)
    have hVpos : (0 : ℝ) < (VN : ℝ) := by linarith
    have hV_le_logh : (VN : ℝ) ≤ Real.log (h N : ℝ) := hVle N hN16
    have hh16 : (16 : ℝ) ≤ (h N : ℝ) := by
      have h1 : Real.exp 6 ≤ (h N : ℝ) := by
        have hpos_h : (0 : ℝ) < (h N : ℝ) := by
          by_contra h0
          have : h N = 0 := by
            have : (h N : ℝ) ≤ 0 := le_of_not_gt h0
            exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
          rw [this, Nat.cast_zero, Real.log_zero] at hV_le_logh
          linarith
        exact (Real.le_log_iff_exp_le hpos_h).mp (by linarith)
      have h2 : (16 : ℝ) ≤ Real.exp 6 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        have := pow_le_pow_left₀ (by norm_num) he 6
        linarith
      linarith
    have hh_pos : (0 : ℝ) < (h N : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hh_le_N2 : (h N : ℝ) ≤ (N : ℝ) / 2 := hhN N hN16
    have hV_le_logN : (VN : ℝ) ≤ Real.log (N : ℝ) :=
      hV_le_logh.trans (Real.log_le_log hh_pos (by linarith))
    have hV_le_N : VN ≤ N := by exact_mod_cast hV_le_logN.trans hlogN_le_N
    have htot_pos : (0 : ℝ) < (VN.totient : ℝ) := by exact_mod_cast V_totient_pos zn
    have htot_le_V : (VN.totient : ℝ) ≤ (VN : ℝ) := by exact_mod_cast Nat.totient_le VN
    set r : ℝ := (VN : ℝ) / (VN.totient : ℝ)
    have hr_pos : 0 < r := div_pos hVpos htot_pos
    set NS : Finset ℕ := (Finset.Icc (N + 1) (2 * N)).filter (fun n => VN ∣ n)
    set E1 := NS.filter (fun n => |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))| > (ε / 6) * (h N : ℝ) * r)
    set E2 := NS.filter (fun n => |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| > (ε / 6) * (h N : ℝ))
    set E3 := NS.filter (fun n => sigmaZ zn n > ε / 24)
    have h8zn : 8 / (zn : ℝ) ≤ ε / 6 := by
      have hzn_ge : z N - 1 < (zn : ℝ) := by linarith [Nat.lt_floor_add_one (z N)]
      have hzn_half : z N / 2 ≤ (zn : ℝ) := by linarith only [hz8, hzn_ge]
      have h48 : 48 / ε ≤ (zn : ℝ) := by
        have h96 : (48 / ε : ℝ) = (96 / ε) / 2 := by ring
        linarith only [hz96, hzn_half, h96]
      rw [div_le_iff₀ hzn_pos]
      have hmul := mul_le_mul_of_nonneg_left h48 (show (0 : ℝ) ≤ ε / 6 by positivity)
      have heq : (ε / 6) * (48 / ε) = 8 := by field_simp [hε0.ne']; norm_num
      linarith only [hmul, heq]
    -- Inclusion Bad ⊆ E1 ∪ E2 ∪ E3
    have hsub : (Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => VN ∣ n ∧
        |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n) ⊆
        (E1 ∪ E2) ∪ E3 := by
      intro n hn
      have hnf := Finset.mem_filter.mp hn
      have hnNS : n ∈ NS := Finset.mem_filter.mpr ⟨hnf.1, hnf.2.1⟩
      have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hnf.1).1; omega
      have h2V : 2 ∣ VN := V_dvd_prime_le zn 2 Nat.prime_two (by omega)
      have hn_even : Even n := even_iff_two_dvd.mpr (h2V.trans hnf.2.1)
      have hSV : SV zn n = r := SV_eq_ratio_of_dvd hnf.2.1
      have hSabs := abs_SV_sub_S_le hzn8 hn_even hn_pos
      rw [hSV] at hSabs
      have hSn_pos : 0 < S n := S_pos n
      by_contra hnot
      simp only [Finset.mem_union, not_or, E1, E2, E3, Finset.mem_filter, hnNS, true_and, not_lt] at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      have htri : |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| ≤
          |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))| +
          r * |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| +
          (h N : ℝ) * |S n - r| := by
        have hid : (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n =
            ((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))) +
            r * ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)) +
            (-(h N : ℝ)) * (S n - r) := by ring
        rw [hid]
        calc _ ≤ |((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))) +
                r * ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ))| +
                |(-(h N : ℝ)) * (S n - r)| := abs_add_le _ _
          _ ≤ |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))| +
                |r * ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ))| +
                |(-(h N : ℝ)) * (S n - r)| := by linarith [abs_add_le ((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))) (r * ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)))]
          _ = _ := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr_pos, abs_of_pos hh_pos]
      have ht1 : |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))| ≤
          (ε / 3) * (h N : ℝ) * S n := by
        calc _ ≤ (ε / 6) * (h N : ℝ) * r := h1
          _ ≤ (ε / 6) * (h N : ℝ) * (2 * S n) := mul_le_mul_of_nonneg_left hSabs.2 (by positivity)
          _ = (ε / 3) * (h N : ℝ) * S n := by ring
      have ht2 : r * |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| ≤ (ε / 3) * (h N : ℝ) * S n := by
        calc _ ≤ r * ((ε / 6) * (h N : ℝ)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
          _ ≤ (2 * S n) * ((ε / 6) * (h N : ℝ)) := mul_le_mul_of_nonneg_right hSabs.2 (by positivity)
          _ = (ε / 3) * (h N : ℝ) * S n := by ring
      have ht3 : (h N : ℝ) * |S n - r| ≤ (ε / 3) * (h N : ℝ) * S n := by
        have hsum_s : 4 * sigmaZ zn n + 8 / (zn : ℝ) ≤ ε / 3 := by linarith
        calc _ ≤ (h N : ℝ) * (S n * (4 * sigmaZ zn n + 8 / (zn : ℝ))) :=
              mul_le_mul_of_nonneg_left hSabs.1 hh_pos.le
          _ ≤ (h N : ℝ) * (S n * (ε / 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_s hSn_pos.le) hh_pos.le
          _ = (ε / 3) * (h N : ℝ) * S n := by ring
      have hbad_gt := hnf.2.2
      linarith
    -- Bound |E1| ≤ (ε / 3) * N / VN via KcDeviationMultiplesComparison
    have hE1 : (E1.card : ℝ) ≤ (ε / 3) * (N : ℝ) / (VN : ℝ) := by
      have hmc_inst := (hMC (N : ℝ) (h N : ℝ) (z N) hh16 hh_le_N2 (by linarith)
        (by rw [hVz_eq N]; exact hV_le_logh) 0 (h N : ℝ) false true le_rfl hh_pos.le le_rfl).1
      have hTS_eq : (Finset.Icc 1 (Nat.floor (h N : ℝ))).filter
          (fun t : ℕ => (0 < (t : ℝ) ∧ (t : ℝ) ≤ (h N : ℝ))) = Finset.Icc 1 (h N) := by
        rw [Nat.floor_natCast]
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · exact fun ht => ht.1
        · intro ht
          refine ⟨ht, by exact_mod_cast (show 0 < t by omega), by exact_mod_cast ht.2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hTS_eq, hVz_eq N] at hmc_inst
      have hNS_eq2 : (Finset.Icc (Nat.floor (N : ℝ) + 1) (Nat.floor (2 * (N : ℝ)))).filter (fun n : ℕ => VN ∣ n) = NS := by
        rw [Nat.floor_natCast, show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hNS_eq2] at hmc_inst
      have hcheb : ((ε / 6) * (h N : ℝ) * r) ^ 2 * (E1.card : ℝ) ≤
          ∑ n ∈ NS, ((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))) ^ 2 := by
        calc ((ε / 6) * (h N : ℝ) * r) ^ 2 * (E1.card : ℝ)
            = ∑ _n ∈ E1, ((ε / 6) * (h N : ℝ) * r) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ E1, ((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t))) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hgt := (Finset.mem_filter.mp hn).2
              rw [← sq_abs ((∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - r * (∑ t ∈ Finset.Icc 1 (h N), w (n - t)))]
              exact pow_le_pow_left₀ (by positivity) hgt.le 2
          _ ≤ ∑ n ∈ NS, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hmc' : ((ε / 6) * (h N : ℝ) * r) ^ 2 * (E1.card : ℝ) ≤
          C_mc * ((N : ℝ) / (VN : ℝ)) * (h N : ℝ) ^ 2 * r ^ 2 *
            ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ) + 1 / z N) := by
        refine (hcheb.trans hmc_inst).trans ?_
        have htot_step : (VN.totient : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ) ≤
            (VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ) := by
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
          have hlogh0 : 0 ≤ Real.log (h N : ℝ) := Real.log_nonneg (by linarith only [hh16])
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot_le_V hlogN0) hlogh0) hh_pos.le
        exact mul_le_mul_of_nonneg_left (add_le_add htot_step le_rfl) (by positivity)
      have hden_pos : 0 < ((ε / 6) * (h N : ℝ) * r) ^ 2 := by positivity
      have hdiv_step : (E1.card : ℝ) ≤
          (36 * C_mc / ε ^ 2 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) +
            36 * C_mc / ε ^ 2 * (1 / z N)) * ((N : ℝ) / (VN : ℝ)) := by
        refine le_of_mul_le_mul_left ?_ hden_pos
        refine hmc'.trans_eq ?_
        field_simp [hε0.ne', hh_pos.ne', hr_pos.ne', hVpos.ne']
        ring
      refine hdiv_step.trans ?_
      rw [show (ε / 3) * (N : ℝ) / (VN : ℝ) = (ε / 3) * ((N : ℝ) / (VN : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hVr_err1, hz_err1]) (by positivity)
    -- Bound |E2| ≤ (ε / 3) * N / VN via V-shift averaging!
    have hE2 : (E2.card : ℝ) ≤ (ε / 3) * (N : ℝ) / (VN : ℝ) := by
      have hsum_shift : (VN : ℝ) * ∑ n ∈ NS, |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| ≤
          (∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) +
          (NS.card : ℝ) * (VN : ℝ) * (2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) := by
        have hstep1 : (VN : ℝ) * ∑ n ∈ NS, |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| =
            ∑ p ∈ NS ×ˢ Finset.range VN, |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (h N : ℝ)| := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hstep1]
        have hpt : ∀ p ∈ NS ×ˢ Finset.range VN,
            |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (h N : ℝ)| ≤
              |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)| +
                2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ) := by
          intro p hp
          have hpm := Finset.mem_product.mp hp
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hpm.1).1
          have hkV : p.2 < VN := Finset.mem_range.mp hpm.2
          have hhn : h N < p.1 := by
            have : (h N : ℝ) ≤ (N : ℝ) / 2 := hh_le_N2
            have : h N ≤ N := by exact_mod_cast (show (h N : ℝ) ≤ (N : ℝ) by linarith)
            omega
          have hsd := shift_diff_P hhn (show p.1 + p.2 ≤ 3 * N by omega) (by omega)
          have htri : |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (h N : ℝ)| ≤
              |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)| +
                |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t))| := by
            have hid : (∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (h N : ℝ) =
                ((∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)) +
                ((∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t))) := by ring
            rw [hid]; exact abs_add_le _ _
          have hk_le : (p.2 : ℝ) ≤ (VN : ℝ) := by exact_mod_cast hkV.le
          have hlog3 : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * N by omega))
          have hsd2 : 2 * (p.2 : ℝ) * Real.log ((3 * N : ℕ) : ℝ) ≤ 2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le zero_le_two) hlog3
          linarith
        have hsub_img : (NS ×ˢ Finset.range VN).image (fun p => p.1 + p.2) ⊆ Finset.Icc (N + 1) (3 * N) := by
          intro m hm
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
          have hpm := Finset.mem_product.mp hp
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hpm.1).1
          have hkV : p.2 < VN := Finset.mem_range.mp hpm.2
          rw [Finset.mem_Icc]; omega
        have hinj_img : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) ((NS ×ˢ Finset.range VN : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          have hd1 : VN ∣ p₁.1 := (Finset.mem_filter.mp h1.1).2
          have hd2 : VN ∣ p₂.1 := (Finset.mem_filter.mp h2.1).2
          have hk1 : p₁.2 < VN := Finset.mem_range.mp h1.2
          have hk2 : p₂.2 < VN := Finset.mem_range.mp h2.2
          obtain ⟨q₁, hq₁⟩ := hd1
          obtain ⟨q₂, hq₂⟩ := hd2
          dsimp only at heq
          rw [hq₁, hq₂] at heq
          have hmod : p₁.2 = p₂.2 := by
            have hm1 : (VN * q₁ + p₁.2) % VN = p₁.2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk1]
            have hm2 : (VN * q₂ + p₂.2) % VN = p₂.2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
            rw [← hm1, heq, hm2]
          exact Prod.ext (by omega) hmod
        have hsum_img : ∑ p ∈ NS ×ˢ Finset.range VN, |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)| ≤
            ∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)| := by
          have heq := (Finset.sum_image (f := fun m => |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) hinj_img).symm
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => abs_nonneg _)
        calc ∑ p ∈ NS ×ˢ Finset.range VN, |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 - t)) - (h N : ℝ)|
            ≤ ∑ p ∈ NS ×ˢ Finset.range VN, (|(∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)| +
                2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) := Finset.sum_le_sum hpt
          _ = (∑ p ∈ NS ×ˢ Finset.range VN, |(∑ t ∈ Finset.Icc 1 (h N), w (p.1 + p.2 - t)) - (h N : ℝ)|) +
                ((NS ×ˢ Finset.range VN).card : ℝ) * (2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) +
                (NS.card : ℝ) * (VN : ℝ) * (2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) := by
              rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
              linarith
      have hmark : (ε / 6) * (h N : ℝ) * (E2.card : ℝ) ≤ ∑ n ∈ NS, |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| := by
        calc (ε / 6) * (h N : ℝ) * (E2.card : ℝ)
            = ∑ _n ∈ E2, ((ε / 6) * (h N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ E2, |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)| :=
              Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
          _ ≤ ∑ n ∈ NS, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      have hNS_bd : (NS.card : ℝ) ≤ 2 * (N : ℝ) / (VN : ℝ) := NS_card_le (V_pos zn)
      have hlog3N : Real.log ((3 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN_pos.ne']
        have h3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ N by omega))
        linarith
      have hlogh_ge1 : 1 ≤ Real.log (h N : ℝ) := by linarith
      have hterm2_bd : (NS.card : ℝ) * (VN : ℝ) * (2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) ≤
          8 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) * ((N : ℝ) * (h N : ℝ)) := by
        have hNSV : (NS.card : ℝ) * (VN : ℝ) ≤ 2 * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right hNS_bd hVpos.le
          rwa [div_mul_cancel₀ _ hVpos.ne'] at this
        have h1 : (NS.card : ℝ) * (VN : ℝ) * (2 * (VN : ℝ) * Real.log ((3 * N : ℕ) : ℝ)) ≤
            (2 * (N : ℝ)) * (2 * (VN : ℝ) * (2 * Real.log (N : ℝ))) :=
          mul_le_mul hNSV (mul_le_mul_of_nonneg_left hlog3N (by positivity)) (by positivity) (by positivity)
        have h2 : (2 * (N : ℝ)) * (2 * (VN : ℝ) * (2 * Real.log (N : ℝ))) =
            8 * (VN : ℝ) * Real.log (N : ℝ) * (N : ℝ) := by ring
        have h3 : 8 * (VN : ℝ) * Real.log (N : ℝ) * (N : ℝ) ≤
            8 * (VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) * (N : ℝ) := by
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
          have hnn : 0 ≤ 8 * (VN : ℝ) * Real.log (N : ℝ) * (N : ℝ) := by positivity
          calc 8 * (VN : ℝ) * Real.log (N : ℝ) * (N : ℝ)
              ≤ (8 * (VN : ℝ) * Real.log (N : ℝ) * (N : ℝ)) * Real.log (h N : ℝ) :=
                le_mul_of_one_le_right hnn hlogh_ge1
            _ = 8 * (VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) * (N : ℝ) := by ring
        refine (h1.trans_eq h2).trans (h3.trans_eq ?_)
        field_simp [hh_pos.ne']
      have hcomb : (VN : ℝ) * ((ε / 6) * (h N : ℝ) * (E2.card : ℝ)) ≤
          ((∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ)) +
            8 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))) * ((N : ℝ) * (h N : ℝ)) := by
        have h1 := (mul_le_mul_of_nonneg_left hmark hVpos.le).trans hsum_shift
        refine h1.trans ?_
        have hL1_rw : (∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) =
            ((∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ))) *
              ((N : ℝ) * (h N : ℝ)) := by field_simp [hN_pos.ne', hh_pos.ne']
        rw [add_mul, ← hL1_rw]
        exact add_le_add le_rfl hterm2_bd
      have hden_pos : 0 < (VN : ℝ) * ((ε / 6) * (h N : ℝ)) := by positivity
      refine le_of_mul_le_mul_left ?_ hden_pos
      have hleft_eq : (VN : ℝ) * ((ε / 6) * (h N : ℝ)) * (E2.card : ℝ) = (VN : ℝ) * ((ε / 6) * (h N : ℝ) * (E2.card : ℝ)) := by ring
      rw [hleft_eq]
      refine hcomb.trans ?_
      have hright_eq : (VN : ℝ) * ((ε / 6) * (h N : ℝ)) * ((ε / 3) * (N : ℝ) / (VN : ℝ)) =
          (ε / 6) * (ε / 3) * ((N : ℝ) * (h N : ℝ)) := by field_simp [hVpos.ne']
      rw [hright_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsum_le : (6 / ε) * ((∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ)) +
            8 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))) ≤ ε / 3 := by
        rw [mul_add]; linarith only [hL1_err, hVr_err2]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ ε / 6 by positivity)
      have hcancel : (ε / 6) * ((6 / ε) * ((∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ)) +
            8 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)))) =
          (∑ m ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (m - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ)) +
            8 * ((VN : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) := by
        field_simp [hε0.ne']
      linarith only [hmul, hcancel]
    -- Bound |E3| ≤ (ε / 3) * N / VN via sum_Icc_sigmaZ_sq_le
    have hE3 : (E3.card : ℝ) ≤ (ε / 3) * (N : ℝ) / (VN : ℝ) := by
      set B : ℕ := 2 * N / VN
      have hB1 : 1 ≤ B := by
        dsimp only [B]
        exact Nat.div_pos (by omega) (V_pos zn)
      have hB_le : (B : ℝ) ≤ 2 * (N : ℝ) / (VN : ℝ) := by
        rw [le_div_iff₀ hVpos]; exact_mod_cast Nat.div_mul_le_self (2 * N) VN
      have hsum_sig : ∑ n ∈ NS, (sigmaZ zn n) ^ 2 ≤ ∑ m ∈ Finset.Icc 1 B, (sigmaZ zn m) ^ 2 := by
        have hsub_m : NS.image (fun n => n / VN) ⊆ Finset.Icc 1 B := by
          intro m hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
          have hnf := Finset.mem_filter.mp hn
          have hni := Finset.mem_Icc.mp hnf.1
          have hmul : VN * (n / VN) = n := Nat.mul_div_cancel' hnf.2
          rw [Finset.mem_Icc]
          exact ⟨Nat.div_pos (by omega) (V_pos zn), Nat.div_le_div_right hni.2⟩
        have hinj_m : Set.InjOn (fun n => n / VN) (NS : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
          dsimp only at heq
          rw [← h1, ← h2, heq]
        have heq_f : ∑ n ∈ NS, (sigmaZ zn n) ^ 2 = ∑ n ∈ NS, (sigmaZ zn (n / VN)) ^ 2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnf := Finset.mem_filter.mp hn
          have hni := Finset.mem_Icc.mp hnf.1
          have hmul : VN * (n / VN) = n := Nat.mul_div_cancel' hnf.2
          have hmpos : 0 < n / VN := Nat.div_pos (by omega) (V_pos zn)
          conv_lhs => rw [← hmul]
          rw [sigmaZ_mul_V hmpos]
        rw [heq_f, ← Finset.sum_image (f := fun m => (sigmaZ zn m) ^ 2) hinj_m]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => sq_nonneg _)
      have hsig_bd := sum_Icc_sigmaZ_sq_le (z := zn) (A := 1) (B := B) (by omega) le_rfl
      have hcard_B : ((Finset.Icc 1 B).card : ℝ) ≤ 2 * (N : ℝ) / (VN : ℝ) := by
        rw [Nat.card_Icc]; simpa [Nat.add_sub_cancel] using hB_le
      have hmaxB : ((max 1 B : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        rw [max_eq_right hB1]
        have : B ≤ 2 * N := Nat.div_le_self (2 * N) VN
        exact_mod_cast this
      have hlogB : 1 + Real.log ((max 1 B : ℕ) : ℝ) ≤ 1 + Real.log (2 * (N : ℝ)) := by
        have h1 : Real.log ((max 1 B : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < max 1 B by omega)) hmaxB
        linarith
      have hlogB_sq : (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log (2 * (N : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((max 1 B : ℕ) : ℝ) by exact_mod_cast (le_max_left 1 B))]) hlogB 2
      have hmark3 : (ε / 24) ^ 2 * (E3.card : ℝ) ≤ ∑ n ∈ NS, (sigmaZ zn n) ^ 2 := by
        calc (ε / 24) ^ 2 * (E3.card : ℝ)
            = ∑ _n ∈ E3, (ε / 24) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ E3, (sigmaZ zn n) ^ 2 :=
              Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hn).2.le 2
          _ ≤ ∑ n ∈ NS, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hNV1 : (1 : ℝ) ≤ (N : ℝ) / (VN : ℝ) := by
        rw [one_le_div hVpos]; exact_mod_cast hV_le_N
      have hcomb3 : (ε / 24) ^ 2 * (E3.card : ℝ) ≤
          ((12 / (zn : ℝ) ^ 2 + 2 / (zn : ℝ)) + (1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) *
            ((N : ℝ) / (VN : ℝ)) := by
        refine (hmark3.trans (hsum_sig.trans hsig_bd)).trans ?_
        have h1 : 6 * ((Finset.Icc 1 B).card : ℝ) / (zn : ℝ) ^ 2 ≤ (12 / (zn : ℝ) ^ 2) * ((N : ℝ) / (VN : ℝ)) := by
          calc 6 * ((Finset.Icc 1 B).card : ℝ) / (zn : ℝ) ^ 2
              ≤ 6 * (2 * (N : ℝ) / (VN : ℝ)) / (zn : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_B (by norm_num)) (sq_nonneg _)
            _ = (12 / (zn : ℝ) ^ 2) * ((N : ℝ) / (VN : ℝ)) := by ring
        have h2 : 2 / (zn : ℝ) ≤ (2 / (zn : ℝ)) * ((N : ℝ) / (VN : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hNV1
        have h3 : (1 + Real.log (2 * (N : ℝ))) ^ 2 ≤
            ((1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) * ((N : ℝ) / (VN : ℝ)) := by
          have heq : ((1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) * ((N : ℝ) / (VN : ℝ)) =
              (1 + Real.log (2 * (N : ℝ))) ^ 2 * (Real.log (N : ℝ) / (VN : ℝ)) := by field_simp [hN_pos.ne', hVpos.ne']
          rw [heq]
          exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hVpos).mpr hV_le_logN)
        linarith only [h1, h2, h3, hlogB_sq]
      have hden3 : 0 < (ε / 24) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hden3
      refine hcomb3.trans ?_
      have hreq : (ε / 24) ^ 2 * ((ε / 3) * (N : ℝ) / (VN : ℝ)) = ((ε / 24) ^ 2 * (ε / 3)) * ((N : ℝ) / (VN : ℝ)) := by ring
      rw [hreq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsum3 : (24 / ε) ^ 2 * ((12 / (zn : ℝ) ^ 2 + 2 / (zn : ℝ)) +
            (1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) ≤ ε / 3 := by
        rw [mul_add]; linarith only [hz_err2, hNlog_err]
      have hmul3 := mul_le_mul_of_nonneg_left hsum3 (show (0 : ℝ) ≤ (ε / 24) ^ 2 by positivity)
      have hcan3 : (ε / 24) ^ 2 * ((24 / ε) ^ 2 * ((12 / (zn : ℝ) ^ 2 + 2 / (zn : ℝ)) +
            (1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ))) =
          (12 / (zn : ℝ) ^ 2 + 2 / (zn : ℝ)) + (1 + Real.log (2 * (N : ℝ))) ^ 2 * Real.log (N : ℝ) / (N : ℝ) := by
        field_simp [hε0.ne']
      linarith only [hmul3, hcan3]
    -- Combine |Bad| ≤ |E1| + |E2| + |E3| ≤ ε * N / VN
    have hcard_u : (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => VN ∣ n ∧
        |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n)).card : ℝ) ≤
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (E1 ∪ E2) E3
      have hc3 := Finset.card_union_le E1 E2
      have hnat : ((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => VN ∣ n ∧
          |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n)).card ≤
          E1.card + E2.card + E3.card := by omega
      exact_mod_cast hnat
    have hsum3 : (ε / 3) * (N : ℝ) / (VN : ℝ) + (ε / 3) * (N : ℝ) / (VN : ℝ) + (ε / 3) * (N : ℝ) / (VN : ℝ) =
        ε * (N : ℝ) / (VN : ℝ) := by ring
    change _ ≤ ε * (N : ℝ) / (VN : ℝ)
    linarith only [hcard_u, hE1, hE2, hE3, hsum3]
  · -- Part 2
    have hVle' : ∀ N : ℕ, 16 ≤ N → ((KcDev.SingularWheel.V (Nat.floor (z N)) : ℕ) : ℝ) ≤ Real.log (h N : ℝ) := by
      intro N hN
      rw [← hVz_eq N]
      exact hVle N hN
    obtain ⟨c, hc, H⟩ := part2_vacuous h z hhN hz_inf hVle'
    refine ⟨c, hc, fun hhyp ε hε => ?_⟩
    obtain ⟨N0, hN0⟩ := H hhyp ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hgoal2 :
        (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ =>
          (∏ p ∈ (Finset.range (Nat.floor (z N) + 1)).filter (fun p : ℕ => Nat.Prime p), p) ∣ n ∧
          (∑ t ∈ Finset.Icc 1 (h N), (if Nat.Prime t then Real.log (t : ℝ) else 0) *
              (if Nat.Prime (n - t) then Real.log ((n - t : ℕ) : ℝ) else 0)) <
            (c - ε) * (h N : ℝ) * (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)))).card : ℝ) =
        (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => KcDev.SingularWheel.V (Nat.floor (z N)) ∣ n ∧
          (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) < (c - ε) * (h N : ℝ) * S n)).card : ℝ) := by
      congr 1
    rw [hgoal2, hVz_eq N]
    exact hN0 N hN

end KcMultCons

theorem Conjectures.Goldbach.KcDeviationMultiplesConsequences : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); let Vz := fun zz : ℝ => ∏ p ∈ (Finset.range (Nat.floor zz + 1)).filter (fun p : ℕ => Nat.Prime p), p; ∀ (h : ℕ → ℕ) (z : ℕ → ℝ), (∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2) → Filter.Tendsto z Filter.atTop Filter.atTop → (∀ N : ℕ, 16 ≤ N → (Vz (z N) : ℝ) ≤ Real.log (h N : ℝ)) → Filter.Tendsto (fun N : ℕ => (Vz (z N) : ℝ) * Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) Filter.atTop (nhds 0) → ((Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (3 * N), |(∑ t ∈ Finset.Icc 1 (h N), w (n - t)) - (h N : ℝ)|) / ((N : ℝ) * (h N : ℝ))) Filter.atTop (nhds 0)) → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => Vz (z N) ∣ n ∧ |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| > ε * (h N : ℝ) * S n)).card : ℝ) ≤ ε * (N : ℝ) / (Vz (z N) : ℝ)) ∧ (∃ c : ℝ, 0 < c ∧ ((∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (3 * N)).filter (fun n : ℕ => ¬ ((∑ t ∈ Finset.Icc 1 (h N), w (n - t)) ≥ c * (h N : ℝ)))).card : ℝ) ≤ ε * (N : ℝ)) → (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => Vz (z N) ∣ n ∧ (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) < (c - ε) * (h N : ℝ) * S n)).card : ℝ) ≤ ε * (N : ℝ) / (Vz (z N) : ℝ))))) := by
  exact KcMultCons.core
