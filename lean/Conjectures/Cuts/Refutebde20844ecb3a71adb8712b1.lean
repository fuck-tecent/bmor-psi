import Mathlib

namespace RefuteLem94Helpers

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private lemma two_mul_log_two_gt_one : (1 : ℝ) < 2 * Real.log 2 := by
  have h1 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h1]
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at this

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hfs (le_trans hfa hfga)

private lemma sixteen_mul_le_two_pow : ∀ k : ℕ, 10 ≤ k → 16 * k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 16 * (n + 1) ≤ 2 * (16 * n) := by omega
    calc 16 * (n + 1) ≤ 2 * (16 * n) := h1
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

private lemma pigeonhole_dyadic_primes (K : ℕ) (hK : 10 ≤ K) :
    ∃ j : ℕ, K ≤ j ∧ j < 2 * K ∧
      (2 ^ j : ℝ) / (8 * (K : ℝ)) ≤
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) := by
  by_contra h
  push Not at h
  set N := 2 * K with hN_def
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h2K_pos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  have hNge4 : 4 ≤ 2 ^ N := by
    have : 2 ^ 20 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsub : (Finset.range (2 ^ N + 1)).filter Nat.Prime ⊆
      Finset.range (2 ^ K + 1) ∪
      (Finset.Ico K N).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hp_le, hp_prime⟩
    rw [Finset.mem_union]
    by_cases hle : p ≤ 2 ^ K
    · left; exact Finset.mem_range.mpr (by omega)
    · right
      rw [Finset.mem_biUnion]
      have hp1 : 2 ^ K ≤ p - 1 := by omega
      have hp2 : p - 1 < 2 ^ N := by omega
      have hp1_ne0 : p - 1 ≠ 0 := by omega
      refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · rw [Finset.mem_Ico]
        exact ⟨Nat.le_log_of_pow_le (by norm_num) hp1,
               Nat.log_lt_of_lt_pow hp1_ne0 hp2⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        have hlo : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 := Nat.pow_log_le_self 2 hp1_ne0
        have hhi : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
        exact ⟨⟨by omega, by omega⟩, hp_prime⟩
  have hcard_nat : Nat.primeCounting (2 ^ N) ≤ (2 ^ K + 1) +
      ∑ j ∈ Finset.Ico K N, ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    calc ((Finset.range (2 ^ N + 1)).filter Nat.Prime).card
        ≤ (Finset.range (2 ^ K + 1) ∪
            (Finset.Ico K N).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (2 ^ K + 1)).card +
            ((Finset.Ico K N).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
          Finset.card_union_le _ _
      _ ≤ (2 ^ K + 1) +
            ∑ j ∈ Finset.Ico K N, ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hcard_real : (Nat.primeCounting (2 ^ N) : ℝ) <
      ((2 ^ K : ℝ) + 1) + ∑ j ∈ Finset.Ico K N, (2 ^ j : ℝ) / (8 * (K : ℝ)) := by
    have h1 : (Nat.primeCounting (2 ^ N) : ℝ) ≤ ((2 ^ K : ℝ) + 1) +
        ∑ j ∈ Finset.Ico K N, (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hne : (Finset.Ico K N).Nonempty := ⟨K, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hsum_lt : (∑ j ∈ Finset.Ico K N, (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ)) <
        ∑ j ∈ Finset.Ico K N, (2 ^ j : ℝ) / (8 * (K : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact h j hj.1 hj.2
    linarith
  have hgeom : ∑ j ∈ Finset.Ico K N, (2 ^ j : ℝ) / (8 * (K : ℝ)) ≤ (2 ^ N : ℝ) / (8 * (K : ℝ)) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub_r : Finset.Ico K N ⊆ Finset.range N := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hle1 : ∑ j ∈ Finset.Ico K N, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range N, (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)
    have hgs : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j = (2 : ℝ) ^ N - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
    linarith
  have hsmall : (2 ^ K : ℝ) + 1 ≤ (2 ^ N : ℝ) / (8 * (K : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h16 : (16 * K : ℝ) ≤ (2 ^ K : ℝ) := by
      exact_mod_cast sixteen_mul_le_two_pow K hK
    have h2Kge1 : (1 : ℝ) ≤ (2 ^ K : ℝ) := by exact_mod_cast h2K_pos
    have h2N : (2 ^ N : ℝ) = (2 ^ K : ℝ) * (2 ^ K : ℝ) := by
      rw [hN_def, two_mul, pow_add]
    rw [h2N]
    nlinarith
  have hupper : (Nat.primeCounting (2 ^ N) : ℝ) < (2 ^ N : ℝ) / (4 * (K : ℝ)) := by
    have : (2 ^ N : ℝ) / (8 * (K : ℝ)) + (2 ^ N : ℝ) / (8 * (K : ℝ)) = (2 ^ N : ℝ) / (4 * (K : ℝ)) := by
      ring
    linarith
  have hlower_raw := Chebyshev.pi_ge_of_four_le hNge4
  have hlog2N : Real.log ((2 ^ N : ℕ) : ℝ) = (2 * (K : ℝ)) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hN_def]
    push_cast; ring
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlower : (2 ^ N : ℝ) / (2 * (K : ℝ)) ≤ (Nat.primeCounting (2 ^ N) : ℝ) := by
    rw [hlog2N] at hlower_raw
    have heq : ((2 ^ N : ℕ) : ℝ) * Real.log 2 / (2 * (K : ℝ) * Real.log 2) = (2 ^ N : ℝ) / (2 * (K : ℝ)) := by
      push_cast
      field_simp [ne_of_gt hlog2pos, ne_of_gt hKpos]
    linarith
  have h2Npos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have h4lt2 : (2 ^ N : ℝ) / (4 * (K : ℝ)) < (2 ^ N : ℝ) / (2 * (K : ℝ)) := by
    apply div_lt_div_of_pos_left h2Npos (by positivity) (by linarith)
  linarith

private lemma harmonic_bound (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hratio : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmpos hm1pos
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (ne_of_gt hmpos) (ne_of_gt hm1pos)] at hlog
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private def liouv (n : ℕ) : ℂ := (-1 : ℂ) ^ n.primeFactorsList.length

private lemma liouv_norm (n : ℕ) : ‖liouv n‖ = 1 := by
  simp [liouv]

private lemma liouv_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    liouv (m * n) = liouv m * liouv n := by
  unfold liouv
  rw [(Nat.perm_primeFactorsList_mul hm hn).length_eq, List.length_append, pow_add]

private lemma liouv_mul_self (n : ℕ) : liouv n * liouv n = 1 := by
  simp [liouv, ← mul_pow]

private lemma moebius_mul_liouv {m : ℕ} :
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) * liouv m = if Squarefree m then (1 : ℂ) else 0 := by
  by_cases hsq : Squarefree m
  · rw [ite_eq_left_iff.mpr (fun h => absurd hsq h), ArithmeticFunction.moebius_apply_of_squarefree hsq]
    unfold liouv
    rw [ArithmeticFunction.cardFactors_apply]
    push_cast
    rw [← mul_pow]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hsq)]
    simp [ArithmeticFunction.moebius, hsq]

private lemma exists_prime_in_window (y : ℝ) (hy : 2 ≤ y) :
    ∃ r : ℕ, r.Prime ∧ Real.exp y < (r : ℝ) ∧ (r : ℝ) ≤ Real.exp (2 * y) := by
  have hexp3 : (3 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  set n := Nat.floor (Real.exp y) with hn_def
  have hn3 : 3 ≤ n := Nat.le_floor hexp3
  have hn0 : n ≠ 0 := by omega
  obtain ⟨r, hrp, hnr, hr2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  refine ⟨r, hrp, ?_, ?_⟩
  · have h1 : Real.exp y < (n : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp y)
    have h2 : (n : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show n + 1 ≤ r by omega)
    linarith
  · have h1 : (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hr2n
    have h2 : (n : ℝ) ≤ Real.exp y := Nat.floor_le (le_of_lt (Real.exp_pos y))
    have h3 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
      rw [two_mul, Real.exp_add]
    rw [h3]
    nlinarith

private lemma coprime_inv_count (a T m : ℕ) (ha : 1 ≤ a) (h4a : 4 * a ≤ T) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m a) :
    (T : ℝ) / (2 * (a : ℝ)) ≤
      (((Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1))).card : ℝ) := by
  have : NeZero a := ⟨by omega⟩
  let u := ZMod.unitOfCoprime m hcop
  let r₀ : ℕ := ((u⁻¹ : (ZMod a)ˣ) : ZMod a).val
  have hr₀_lt : r₀ < a := ZMod.val_lt _
  have hmr₀ : ((m * r₀ : ℕ) : ZMod a) = 1 := by
    push_cast
    have h1 : (r₀ : ZMod a) = ((u⁻¹ : (ZMod a)ˣ) : ZMod a) := ZMod.natCast_zmod_val _
    have h2 : (m : ZMod a) = (u : ZMod a) := by simp [u]
    rw [h1, h2]
    exact Units.mul_inv u
  let s := (T + 1) / a + 1
  let f : ℕ → ℕ := fun k => (s + k) * a + r₀
  have hTa4 : 4 ≤ T / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsub : (Finset.range (T / a - 1)).image f ⊆
      (Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1)) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hlo : T < f k := by
      have hdiv : T + 1 < ((T + 1) / a + 1) * a := by
        have := Nat.div_add_mod (T + 1) a
        have hmod := Nat.mod_lt (T + 1) (show 0 < a by omega)
        nlinarith
      dsimp [f, s]
      nlinarith
    have hhi : f k ≤ 2 * T := by
      have h1 : ((T + 1) / a) * a ≤ T + 1 := Nat.div_mul_le_self (T + 1) a
      have h2 : (T / a) * a ≤ T := Nat.div_mul_le_self T a
      have h3 : (s + k) * a ≤ ((T + 1) / a + T / a - 1) * a := by
        apply Nat.mul_le_mul_right
        dsimp [s]; omega
      have hge1_sum : 1 ≤ (T + 1) / a + T / a := le_trans (by omega : 1 ≤ T / a) (Nat.le_add_left _ _)
      have h4 : ((T + 1) / a + T / a - 1) * a + a = ((T + 1) / a) * a + (T / a) * a := by
        calc ((T + 1) / a + T / a - 1) * a + a
            = ((T + 1) / a + T / a - 1 + 1) * a := by ring
          _ = ((T + 1) / a + T / a) * a := by rw [Nat.sub_add_cancel hge1_sum]
          _ = ((T + 1) / a) * a + (T / a) * a := by ring
      dsimp [f]
      omega
    have hdiv_mn : a ∣ (m * f k - 1) := by
      apply (ZMod.natCast_eq_zero_iff (m * f k - 1) a).mp
      have hge1 : 1 ≤ m * f k := by
        have : 1 ≤ f k := by omega
        nlinarith
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have hcast : ((m * f k : ℕ) : ZMod a) = 1 := by
        dsimp [f]
        rw [Nat.mul_add, Nat.cast_add]
        have hzero : ((m * ((s + k) * a) : ℕ) : ZMod a) = 0 := by
          apply (ZMod.natCast_eq_zero_iff _ a).mpr
          exact ⟨m * (s + k), by ring⟩
        rw [hzero, zero_add, hmr₀]
      rw [hcast, sub_self]
    exact ⟨⟨hlo, hhi⟩, hdiv_mn⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    dsimp [f] at heq
    have h1 : (s + k₁) * a = (s + k₂) * a := by omega
    have h2 : s + k₁ = s + k₂ := Nat.eq_of_mul_eq_mul_right (by omega) h1
    omega
  have hcard : T / a - 1 ≤ ((Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1))).card := by
    calc T / a - 1
        = (Finset.range (T / a - 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (T / a - 1)).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1))).card := Finset.card_le_card hsub
  have hnat_ineq : T ≤ 2 * (T / a - 1) * a := by
    have hdiv := Nat.div_add_mod T a
    have hmod := Nat.mod_lt T (show 0 < a by omega)
    have h1 : (T / a - 1) * a + a = (T / a) * a := by
      calc (T / a - 1) * a + a = (T / a - 1 + 1) * a := by ring
        _ = (T / a) * a := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have hreal_ineq : (T : ℝ) ≤ 2 * ((T / a - 1 : ℕ) : ℝ) * (a : ℝ) := by
    exact_mod_cast hnat_ineq
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hcard_r : ((T / a - 1 : ℕ) : ℝ) ≤
      (((Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1))).card : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma log_le_sixteen_rpow (L : ℝ) (hL : 1 ≤ L) :
    Real.log L ≤ 16 * L ^ ((1 : ℝ) / 16) := by
  have hLpos : 0 < L := by linarith
  have h1 : Real.log (L ^ ((1 : ℝ) / 16)) ≤ L ^ ((1 : ℝ) / 16) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos _)
  rw [Real.log_rpow hLpos] at h1
  linarith

private lemma log_le_two_sqrt (L : ℝ) (hL : 1 ≤ L) :
    Real.log L ≤ 2 * Real.sqrt L := by
  have hLpos : 0 < L := by linarith
  have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLpos)
  rw [Real.log_sqrt (le_of_lt hLpos)] at h1
  linarith

private lemma prod_distinct_primes_props (r : Fin 8 → ℕ)
    (hprime : ∀ i, (r i).Prime) (hinj : Function.Injective r) :
    let a := ∏ i : Fin 8, r i
    Squarefree a ∧ a.primeFactors = Finset.univ.image r ∧ a.primeFactors.card = 8 ∧ 1 ≤ a := by
  intro a
  have hpos : ∀ i : Fin 8, 0 < r i := fun i => (hprime i).pos
  have ha_pos : 0 < a := Finset.prod_pos (fun i _ => hpos i)
  have hpf_eq : ∀ s : Finset (Fin 8), (∏ i ∈ s, r i).primeFactors = s.image r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.image_insert]
      have h1 : r i ≠ 0 := ne_of_gt (hpos i)
      have h2 : ∏ j ∈ s, r j ≠ 0 := ne_of_gt (Finset.prod_pos (fun j _ => hpos j))
      rw [Nat.primeFactors_mul h1 h2, (hprime i).primeFactors, ih]
      ext x; simp
  have hsq_aux : ∀ s : Finset (Fin 8), Squarefree (∏ i ∈ s, r i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hcop : Nat.Coprime (r i) (∏ j ∈ s, r j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        have hne : r i ≠ r j := fun h => hi (hinj h ▸ hj)
        exact (Nat.coprime_primes (hprime i) (hprime j)).mpr hne
      exact (Nat.squarefree_mul hcop).mpr ⟨(hprime i).squarefree, ih⟩
  have hpf : a.primeFactors = Finset.univ.image r := hpf_eq Finset.univ
  have hcard : a.primeFactors.card = 8 := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  exact ⟨hsq_aux Finset.univ, hpf, hcard, ha_pos⟩

private lemma lhs_term_simplify (T a : ℕ) (V z x : ℝ) (Aset : Finset ℕ)
    (hT4 : 4 ≤ T) (hx_def : x = 4 * (T : ℝ) ^ 2) (ha_mem : a ∈ Aset)
    (m : ℕ) (hm : m ∈ Finset.Ioc T (2 * T)) :
    let β : ℕ → ℂ := fun n => if T < n ∧ n ≤ 2 * T then liouv n else 0
    let ua : ℕ → ℝ := fun _ => 0
    let va : ℕ → ℝ := fun b => if b = a then x else 0
    let c : ℕ → ℂ := fun q => if q ≤ 4 * T ^ 2 then liouv (a * q + 1) else 0
    (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc T (2 * T)).filter (fun n => Nat.Coprime n (1 : ℤ).natAbs),
        β n * (1 / (V : ℂ)) *
        ∑ a' ∈ Aset.filter (fun a' => 0 < (((m * n : ℕ) : ℤ) - 1) ∧
          a' ∣ ((((m * n : ℕ) : ℤ) - 1)).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧
          ((m * n : ℕ) : ℝ) ≤ va a'), c (((((m * n : ℕ) : ℤ) - 1)).toNat / a') =
    (((if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
        (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
      else 0) : ℝ) : ℂ) := by
  intro β ua va c
  have hm_gt : T < m := (Finset.mem_Ioc.mp hm).1
  have hm_le : m ≤ 2 * T := (Finset.mem_Ioc.mp hm).2
  have hm_ne0 : m ≠ 0 := by omega
  have hfilt_cop : (Finset.Ioc T (2 * T)).filter (fun n => Nat.Coprime n (1 : ℤ).natAbs) =
      Finset.Ioc T (2 * T) := by
    ext n; simp
  rw [hfilt_cop]
  have hinner : ∀ n ∈ Finset.Ioc T (2 * T),
      β n * (1 / (V : ℂ)) *
      ∑ a' ∈ Aset.filter (fun a' => 0 < (((m * n : ℕ) : ℤ) - 1) ∧
        a' ∣ ((((m * n : ℕ) : ℤ) - 1)).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧
        ((m * n : ℕ) : ℝ) ≤ va a'), c (((((m * n : ℕ) : ℤ) - 1)).toNat / a') =
      if a ∣ (m * n - 1) then (1 / (V : ℂ)) * liouv m else 0 := by
    intro n hn
    have hn_gt : T < n := (Finset.mem_Ioc.mp hn).1
    have hn_le : n ≤ 2 * T := (Finset.mem_Ioc.mp hn).2
    have hn_ne0 : n ≠ 0 := by omega
    have hmn_gt1 : 1 < m * n := by
      have : 2 * 2 ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmn_le_x : m * n ≤ 4 * T ^ 2 := by
      have : m * n ≤ (2 * T) * (2 * T) := Nat.mul_le_mul hm_le hn_le
      nlinarith
    have hmn_pos_int : (0 : ℤ) < ((m * n : ℕ) : ℤ) - 1 := by omega
    have htoNat : ((((m * n : ℕ) : ℤ) - 1)).toNat = m * n - 1 := by omega
    have hmn_pos_r : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < m * n by omega)
    have hmn_le_xr : ((m * n : ℕ) : ℝ) ≤ x := by rw [hx_def]; exact_mod_cast hmn_le_x
    have hAfilt : Aset.filter (fun a' => 0 < (((m * n : ℕ) : ℤ) - 1) ∧
        a' ∣ ((((m * n : ℕ) : ℤ) - 1)).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧
        ((m * n : ℕ) : ℝ) ≤ va a') =
        if a ∣ (m * n - 1) then {a} else ∅ := by
      split_ifs with hdiv
      · ext a'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, _, _, hva⟩
          dsimp [va] at hva
          by_contra hne
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hva
          linarith
        · rintro rfl
          refine ⟨ha_mem, hmn_pos_int, ?_, ?_, ?_⟩
          · rwa [htoNat]
          · dsimp [ua]; linarith
          · dsimp [va]; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact hmn_le_xr
      · ext a'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hda', _, hva⟩
        dsimp [va] at hva
        by_cases hEq : a' = a
        · subst hEq; rw [htoNat] at hda'; exact hdiv hda'
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hEq)] at hva; linarith
    rw [hAfilt]
    dsimp [β]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hn_gt, hn_le⟩ h)]
    split_ifs with hdiv
    · rw [Finset.sum_singleton, ← Nat.cast_mul, htoNat]
      have hq_le : (m * n - 1) / a ≤ 4 * T ^ 2 := le_trans (Nat.div_le_self _ _) (by omega)
      dsimp [c]
      rw [ite_eq_left_iff.mpr (fun h => absurd hq_le h)]
      have haq : a * ((m * n - 1) / a) + 1 = m * n := by
        rw [Nat.mul_div_cancel' hdiv]; omega
      rw [haq, liouv_mul hm_ne0 hn_ne0]
      calc liouv n * (1 / (V : ℂ)) * (liouv m * liouv n)
          = (1 / (V : ℂ)) * liouv m * (liouv n * liouv n) := by ring
        _ = (1 / (V : ℂ)) * liouv m := by rw [liouv_mul_self, mul_one]
    · simp
  rw [Finset.sum_congr rfl hinner]
  by_cases hrough : m = 1 ∨ z < (m.minFac : ℝ)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hrough h), Finset.mul_sum]
    have hterm2 : ∀ n ∈ Finset.Ioc T (2 * T),
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          (if a ∣ (m * n - 1) then (1 / (V : ℂ)) * liouv m else 0) =
        if Squarefree m then
          (if a ∣ (m * n - 1) then (1 / (V : ℂ)) else 0)
        else 0 := by
      intro n _
      split_ifs with hdiv hsq
      · calc ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((1 / (V : ℂ)) * liouv m)
            = (1 / (V : ℂ)) * (((ArithmeticFunction.moebius m : ℤ) : ℂ) * liouv m) := by ring
          _ = (1 / (V : ℂ)) * 1 := by rw [moebius_mul_liouv, ite_eq_left_iff.mpr (fun h => absurd hsq h)]
          _ = 1 / (V : ℂ) := mul_one _
      · calc ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((1 / (V : ℂ)) * liouv m)
            = (1 / (V : ℂ)) * (((ArithmeticFunction.moebius m : ℤ) : ℂ) * liouv m) := by ring
          _ = (1 / (V : ℂ)) * 0 := by rw [moebius_mul_liouv, ite_eq_right_iff.mpr (fun h => absurd h hsq)]
          _ = 0 := mul_zero _
      · simp
      · simp
    rw [Finset.sum_congr rfl hterm2]
    by_cases hsq : Squarefree m
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hrough, hsq⟩ h)]
      simp only [ite_eq_left_iff.mpr (fun h => absurd hsq h)]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hsq)]
      simp [hsq]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hrough), zero_mul,
        ite_eq_right_iff.mpr (fun h => absurd h.1 hrough)]
    simp

end RefuteLem94Helpers

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Refutebde20844ecb3a71adb8712b1 : ¬ (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ d₁ : ℝ, 0 ≤ d₁ →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        ι * (k : ℝ) > F + d₁ + ϱ →
        let t := F + min (min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))) ((1 / 2) * (ι * (k : ℝ) - ϱ - d₁ - F));
        let A₀ := t + d₁ + 3;
        let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
        let En := E + d₁ + 3;
        let E₁ := En + 10 * A₀ + 1;
        let A₂ := (E₁ + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + En + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + d₁ + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
        ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * A₀ - 1 →
        ∀ Z : ℝ, 0 < Z →
        ∀ N : ℤ, N ≠ 0 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
            let L := Real.log x;
            let z := Real.exp (L ^ ζ);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
            let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
            ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
              ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                  (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                    ∀ l : ℝ, x ^ (4 / 5 : ℝ) ≤ l → l ≤ x → min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) * l ≥ L ^ (-2 * d₁) * x →
                      ∀ Pa : ℕ → ℝ, (∀ a ∈ Aset, 0 ≤ Pa a ∧ Pa a + l ≤ x) →
                        ∀ ua va : ℕ → ℝ, (∀ a ∈ Aset, Pa a ≤ ua a ∧ ua a ≤ va a ∧ va a ≤ Pa a + l) →
                          ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                            ∀ ub vb : ℝ, 0 ≤ ub → x ^ (1 / 2 : ℝ) ≤ vb - ub → vb ≤ 6 * x →
                              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                                  ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                    β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'), c ((uval m n).toNat / a')‖ ≤
                                C₀ * (((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * (x * l) ^ (1 / 4 : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) ^ (1 / 2 : ℝ) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ (1 / 4 : ℝ) * L ^ (-(E / 2)) * Real.sqrt ((1 / (vb - ub)) * ∑ q ∈ (Finset.Icc 1 (Nat.floor (6 * x) + N.natAbs)).filter (fun (q : ℕ) => ub ≤ (q : ℝ) ∧ (q : ℝ) ≤ vb), ‖c q‖ ^ 2) * Real.log L + x * L ^ (C + 9 / 2 - Z / 4))) := by
  intro hmain
  have hinst := hmain (1 / 8) (1 / 2) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (1 / 4) (1 / 8) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 (by norm_num)
    0 (Or.inl rfl)
    (by norm_num)
    8 (by norm_num)
    (by norm_num) (by norm_num)
  clear hmain
  dsimp only at hinst
  set t : ℝ := (1 / 2 + 4 * (1 / 8) - 1 / 2 - 0) +
      min (min 1 ((1 / 2) * ((1 / 2) * ((1 / 4 : ℝ) * (8 : ℕ) - 1 / 2) - (1 / 2 + 4 * (1 / 8) - 1 / 2 - 0))))
          ((1 / 2) * ((1 / 4 : ℝ) * (8 : ℕ) - 1 / 2 - 0 - (1 / 2 + 4 * (1 / 8) - 1 / 2 - 0)))
  set A₀ : ℝ := t + 0 + 3
  set c₀ : ℝ := 2 * ((8 : ℕ) : ℝ) + 3 * A₀ + 1
  set En : ℝ := 1 / 2 + 0 + 3
  set E₁ : ℝ := En + 10 * A₀ + 1
  set A₂ : ℝ := (E₁ + A₀ + 4 * (1 / 8) + 4) / 2
  set B₀ : ℝ := max (max (12 * (2 * ((8 : ℕ) : ℝ) * (1 / 4) + En + 4 * (1 / 8) + 3 * A₀ + 3))
    (10 * (c₀ + t + 0 + 2))) (600 * (4 * A₂ + 2 * ((8 : ℕ) : ℝ) + 3) / (1 / 4 : ℝ) ^ 3)
  have hA₀_val : A₀ = 29 / 8 := by dsimp [A₀, t]; norm_num
  have hB₀_ge1 : (1 : ℝ) ≤ B₀ := by dsimp [B₀, A₂, E₁, En, c₀, A₀, t]; norm_num
  have hB₀_pos : (0 : ℝ) < B₀ := by linarith
  set S7 : ℝ := ∑ i ∈ Finset.Icc 1 8, (7 : ℝ) ^ (i - 1)
  have hS7_pos : (0 : ℝ) < S7 :=
    Finset.sum_pos (fun i _ => by positivity) ⟨1, by simp⟩
  set H : ℝ := 2 * B₀ * S7
  have hH_pos : (0 : ℝ) < H := by positivity
  set Z : ℝ := 4 * (H + 20)
  have hZ_pos : (0 : ℝ) < Z := by positivity
  have hinst2 := hinst 1 (by norm_num) (by rw [hA₀_val]; norm_num) Z hZ_pos 1 (by norm_num)
  clear hinst
  rcases hinst2 with ⟨C₀, hC₀_pos, x₀, hx₀_ge3, hx_all⟩
  -- Pick K_pow large enough for all algebraic inequalities
  let K_pow : ℕ := max 100 (max (Nat.ceil x₀)
    (max (Nat.ceil ((16 * (7 : ℝ) ^ 7 * B₀) ^ (16 : ℕ)))
      (max (Nat.ceil ((6 * H + 10) ^ (2 : ℕ)))
        (Nat.ceil (64 * C₀) + 1))))
  have hK100 : 100 ≤ K_pow := le_max_left _ _
  have hK10 : 10 ≤ K_pow := by omega
  obtain ⟨j, hj_lo, hj_hi, hprime_cnt⟩ := RefuteLem94Helpers.pigeonhole_dyadic_primes K_pow hK10
  set T : ℕ := 2 ^ j with hT_def
  set x : ℝ := 4 * (T : ℝ) ^ 2 with hx_def
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hx_pow2 : x = (2 : ℝ) ^ (2 * j + 2) := by
    rw [hx_def, hT_def]
    push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have hL_eq : Real.log x = ((2 * j + 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [hx_pow2, Real.log_pow]
  set L : ℝ := Real.log x with hL_def
  have h2log2 := RefuteLem94Helpers.two_mul_log_two_gt_one
  have hlog2_lt1 := RefuteLem94Helpers.log_two_lt_one
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le_L : (K_pow : ℝ) ≤ L := by
    rw [hL_eq]
    have hjr : (K_pow : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
    push_cast
    nlinarith
  have hL_ge100 : (100 : ℝ) ≤ L := by
    have : (100 : ℝ) ≤ (K_pow : ℝ) := by exact_mod_cast hK100
    linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  have hx_ge_x0 : x₀ ≤ x := by
    have hKnat : Nat.ceil x₀ ≤ K_pow := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : x₀ ≤ (K_pow : ℝ) := le_trans (Nat.le_ceil x₀) (by exact_mod_cast hKnat)
    have h3 : L ≤ x := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x)
      linarith
    linarith
  have hx_spec := hx_all x hx_ge_x0
  clear hx_all
  -- Define lam
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B₀ * Real.log L
  have hlogL_ge2 : (2 : ℝ) ≤ Real.log L := by
    have he2 : Real.exp 2 ≤ 100 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hle : Real.exp 2 ≤ L := by linarith
    have := Real.log_le_log (Real.exp_pos 2) hle
    rwa [Real.log_exp] at this
  have hlam1 : B₀ * Real.log L ≤ lam 1 := by
    dsimp [lam]; norm_num
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < 8 → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hi8
    dsimp [lam]
    have hpow : (7 : ℝ) * (7 : ℝ) ^ (i - 1) = (7 : ℝ) ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel hi1]
    have heq : 7 * ((7 : ℝ) ^ (i - 1) * B₀ * Real.log L) = (7 : ℝ) ^ i * B₀ * Real.log L := by
      calc 7 * ((7 : ℝ) ^ (i - 1) * B₀ * Real.log L)
          = (7 * (7 : ℝ) ^ (i - 1)) * B₀ * Real.log L := by ring
        _ = (7 : ℝ) ^ i * B₀ * Real.log L := by rw [hpow]
    linarith
  have hlam8_le : lam 8 ≤ L ^ (1 / 8 : ℝ) := by
    dsimp [lam]
    have hlog16 := RefuteLem94Helpers.log_le_sixteen_rpow L hL_ge1
    have hK_b : ((16 * (7 : ℝ) ^ 7 * B₀) ^ (16 : ℕ)) ≤ L := by
      have hKnat : Nat.ceil ((16 * (7 : ℝ) ^ 7 * B₀) ^ (16 : ℕ)) ≤ K_pow :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 : ((16 * (7 : ℝ) ^ 7 * B₀) ^ (16 : ℕ)) ≤ (K_pow : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hKnat)
      linarith
    have hbase_pos : 0 ≤ 16 * (7 : ℝ) ^ 7 * B₀ := by positivity
    have hrpow16 : 16 * (7 : ℝ) ^ 7 * B₀ ≤ L ^ ((1 : ℝ) / 16) := by
      have hpow : (16 * (7 : ℝ) ^ 7 * B₀) ^ ((16 : ℝ)) ≤ L := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hK_b
      calc 16 * (7 : ℝ) ^ 7 * B₀
          = ((16 * (7 : ℝ) ^ 7 * B₀) ^ (16 : ℝ)) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_mul hbase_pos]; norm_num
        _ ≤ L ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hmul : L ^ ((1 : ℝ) / 16) * L ^ ((1 : ℝ) / 16) = L ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h77_pos : (0 : ℝ) ≤ (7 : ℝ) ^ (8 - 1) * B₀ := by positivity
    calc (7 : ℝ) ^ (8 - 1) * B₀ * Real.log L
        ≤ (7 : ℝ) ^ (8 - 1) * B₀ * (16 * L ^ ((1 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_left hlog16 h77_pos
      _ = (16 * (7 : ℝ) ^ 7 * B₀) * L ^ ((1 : ℝ) / 16) := by norm_num; ring
      _ ≤ L ^ ((1 : ℝ) / 16) * L ^ ((1 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right hrpow16 (by positivity)
      _ = L ^ (1 / 8 : ℝ) := hmul
  have hlam_spec := hx_spec lam hlam1 hlam8_le hlam_step
  clear hx_spec
  -- Local definitions matching the theorem body
  set P : Fin 8 → Finset ℕ := fun i =>
    (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam 8)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))
  set inA : ℕ → Prop := fun a =>
    Squarefree a ∧ a.primeFactors.card = 8 ∧
      ∀ i : Fin 8, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
  set Aset : Finset ℕ :=
    (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i)))).filter inA
  set V : ℝ := ∏ i : Fin 8, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)
  have hlam_ge2 : ∀ i : Fin 8, 2 ≤ lam ((i : ℕ) + 1) := by
    intro i
    dsimp [lam]
    have hpow : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 7)
    have hBL2 : (2 : ℝ) ≤ B₀ * Real.log L := by nlinarith
    have hmul : (1 : ℝ) * (B₀ * Real.log L) ≤ (7 : ℝ) ^ (i : ℕ) * (B₀ * Real.log L) :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    linarith
  have hlam_le_lam8 : ∀ i : Fin 8, lam ((i : ℕ) + 1) ≤ lam 8 := by
    intro i
    dsimp [lam]
    have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (8 - 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      have := i.isLt; omega
    have hBL : 0 ≤ B₀ * Real.log L := by positivity
    calc (7 : ℝ) ^ (i : ℕ) * B₀ * Real.log L
        = (7 : ℝ) ^ (i : ℕ) * (B₀ * Real.log L) := by ring
      _ ≤ (7 : ℝ) ^ (8 - 1) * (B₀ * Real.log L) := mul_le_mul_of_nonneg_right hpow hBL
      _ = (7 : ℝ) ^ (8 - 1) * B₀ * Real.log L := by ring
  have hex_r : ∀ i : Fin 8, ∃ r : ℕ, r ∈ P i := by
    intro i
    obtain ⟨r, hrp, hlo, hhi⟩ := RefuteLem94Helpers.exists_prime_in_window (lam ((i : ℕ) + 1)) (hlam_ge2 i)
    refine ⟨r, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hrp.one_le, ?_⟩, hrp, hlo, hhi⟩
    have h1 : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam 8) :=
      Real.exp_le_exp.mpr (by linarith [hlam_le_lam8 i])
    have h2 : (r : ℝ) ≤ (Nat.ceil (Real.exp (2 * lam 8)) : ℝ) :=
      le_trans hhi (le_trans h1 (Nat.le_ceil _))
    exact_mod_cast h2
  choose r hr_mem using hex_r
  have hr_prime : ∀ i : Fin 8, (r i).Prime := fun i => (Finset.mem_filter.mp (hr_mem i)).2.1
  have hr_lo : ∀ i : Fin 8, Real.exp (lam ((i : ℕ) + 1)) < (r i : ℝ) :=
    fun i => (Finset.mem_filter.mp (hr_mem i)).2.2.1
  have hr_hi : ∀ i : Fin 8, (r i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => (Finset.mem_filter.mp (hr_mem i)).2.2.2
  have hP_disj : ∀ i j : Fin 8, i ≠ j → ∀ ℓ, ℓ ∈ P i → ℓ ∉ P j := by
    intro i j hij ℓ hli hlj
    have hli' := (Finset.mem_filter.mp hli).2.2
    have hlj' := (Finset.mem_filter.mp hlj).2.2
    have hlt_lam : ∀ u v : Fin 8, (u : ℕ) < (v : ℕ) → 2 * lam ((u : ℕ) + 1) < lam ((v : ℕ) + 1) := by
      intro u v huv
      dsimp [lam]
      have hpow : 7 * (7 : ℝ) ^ (u : ℕ) ≤ (7 : ℝ) ^ (v : ℕ) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) huv
      have hBL : 0 < B₀ * Real.log L := by positivity
      have hpow_pos : (0 : ℝ) < (7 : ℝ) ^ (u : ℕ) := by positivity
      have hmul : (7 * (7 : ℝ) ^ (u : ℕ)) * (B₀ * Real.log L) ≤ (7 : ℝ) ^ (v : ℕ) * (B₀ * Real.log L) :=
        mul_le_mul_of_nonneg_right hpow (le_of_lt hBL)
      nlinarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hexp := Real.exp_lt_exp.mpr (hlt_lam i j hlt)
      linarith [hli'.2, hlj'.1]
    · have hexp := Real.exp_lt_exp.mpr (hlt_lam j i hgt)
      linarith [hlj'.2, hli'.1]
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ heq
    by_contra hne
    exact hP_disj i₁ i₂ hne (r i₁) (hr_mem i₁) (heq ▸ hr_mem i₂)
  set a : ℕ := ∏ i : Fin 8, r i with ha_def
  obtain ⟨ha_sq, ha_pf, ha_card, ha_ge1⟩ :=
    RefuteLem94Helpers.prod_distinct_primes_props r hr_prime hr_inj
  have ha_pf' : a.primeFactors = Finset.univ.image r := ha_pf
  have hsum_lam : ∑ i ∈ Finset.Icc 1 8, lam i = S7 * B₀ * Real.log L := by
    dsimp [lam, S7]
    rw [Finset.sum_mul, Finset.sum_mul]
  have h2sum_eq : 2 * ∑ i ∈ Finset.Icc 1 8, lam i = H * Real.log L := by
    rw [hsum_lam]; dsimp [H]; ring
  have ha_le_exp : (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i) := by
    have hprod_cast : (a : ℝ) = ∏ i : Fin 8, (r i : ℝ) := by
      rw [ha_def]; push_cast; rfl
    rw [hprod_cast]
    calc ∏ i : Fin 8, (r i : ℝ)
        ≤ ∏ i : Fin 8, Real.exp (2 * lam ((i : ℕ) + 1)) :=
          RefuteLem94Helpers.prod_le_prod_nonneg Finset.univ _ _
            (fun i _ => by positivity) (fun i _ => hr_hi i)
      _ = Real.exp (∑ i : Fin 8, (2 * lam ((i : ℕ) + 1))) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i) := by
          apply congrArg Real.exp
          rw [← Finset.mul_sum]
          apply congrArg (2 * ·)
          symm
          apply Finset.sum_bij (fun (i : ℕ) hi => ⟨i - 1, by
            have := Finset.mem_Icc.mp hi; omega⟩)
          · intro i hi; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_Icc] at hi₁ hi₂
            have : i₁ - 1 = i₂ - 1 := congrArg Fin.val heq
            omega
          · intro i _
            refine ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩, ?_⟩
            ext; simp
          · intro i hi
            simp only [Finset.mem_Icc] at hi
            congr 1; simp; omega
  have ha_le_LH : (a : ℝ) ≤ L ^ H := by
    calc (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i) := ha_le_exp
      _ = Real.exp (H * Real.log L) := by rw [h2sum_eq]
      _ = L ^ H := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have ha_mem_Aset : a ∈ Aset := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have ha_le_ceil : a ≤ Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i)) := by
      have : (a : ℝ) ≤ (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 8, lam i)) : ℝ) :=
        le_trans ha_le_exp (Nat.le_ceil _)
      exact_mod_cast this
    refine ⟨⟨ha_ge1, ha_le_ceil⟩, ha_sq, ha_card, ?_⟩
    intro i
    have hfilt : a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {r i} := by
      rw [ha_pf']
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hmem⟩
        by_contra hne
        have hij : j ≠ i := fun h => hne (h ▸ rfl)
        exact hP_disj j i hij (r j) (hr_mem j) hmem
      · rintro rfl
        exact ⟨⟨i, rfl⟩, hr_mem i⟩
    rw [hfilt, Finset.card_singleton]
  have hV_pos : 0 < V := by
    apply Finset.prod_pos
    intro i _
    apply Finset.sum_pos' (fun ℓ _ => by positivity)
    exact ⟨r i, hr_mem i, by have := (hr_prime i).pos; positivity⟩
  have hV_le : V ≤ L ^ (8 : ℕ) := by
    have hfactor : ∀ i : Fin 8, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) ≤ L := by
      intro i
      set M := Nat.floor (Real.exp (2 * lam 8))
      have hM_ge1 : 1 ≤ M := by
        apply Nat.le_floor
        exact Real.one_le_exp (by linarith [hlam_ge2 ⟨7, by omega⟩])
      have hsub : P i ⊆ Finset.Icc 1 M := by
        intro ℓ hℓ
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        have h2 := (Finset.mem_filter.mp hℓ).2.2.2
        have h3 : (ℓ : ℝ) ≤ Real.exp (2 * lam 8) :=
          le_trans h2 (Real.exp_le_exp.mpr (by linarith [hlam_le_lam8 i]))
        exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h3⟩
      calc ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)
          ≤ ∑ ℓ ∈ Finset.Icc 1 M, (1 : ℝ) / (ℓ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (M : ℝ) := RefuteLem94Helpers.harmonic_bound M hM_ge1
        _ ≤ 1 + 2 * lam 8 := by
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
            have hMle : (M : ℝ) ≤ Real.exp (2 * lam 8) :=
              Nat.floor_le (le_of_lt (Real.exp_pos _))
            have hlogM := Real.log_le_log hMpos hMle
            rw [Real.log_exp] at hlogM
            linarith
        _ ≤ 1 + 2 * L ^ (1 / 8 : ℝ) := by linarith [hlam8_le]
        _ ≤ L := by
            have hle1 : L ^ (1 / 8 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
            have hsqrt : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
            have hsq10 : 10 * Real.sqrt L ≤ L := by
              have h10 : (10 : ℝ) ≤ Real.sqrt L := by
                rw [Real.le_sqrt (by norm_num) (le_of_lt hL_pos)]; norm_num; linarith
              have := Real.mul_self_sqrt (le_of_lt hL_pos)
              nlinarith [Real.sqrt_nonneg L]
            linarith
    calc V = ∏ i : Fin 8, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) := rfl
      _ ≤ ∏ _i : Fin 8, L :=
          RefuteLem94Helpers.prod_le_prod_nonneg Finset.univ _ _
            (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))
            (fun i _ => hfactor i)
      _ = L ^ (8 : ℕ) := by simp
  have hT_ge4 : 4 ≤ T := by
    rw [hT_def]
    have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hx_rpow_14 : x ^ (1 / 4 : ℝ) ≤ (T : ℝ) := by
    have h4 : x ≤ (T : ℝ) ^ (4 : ℕ) := by
      have hT4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge4
      have hT2 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT4]
      calc x = 4 * (T : ℝ) ^ 2 := hx_def
        _ ≤ (T : ℝ) ^ 2 * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hT2 (sq_nonneg _)
        _ = (T : ℝ) ^ (4 : ℕ) := by ring
    have h1 : x ^ (1 / 4 : ℝ) ≤ ((T : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    have h2 : ((T : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (T : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hT_pos)]
      norm_num
    linarith
  have hMprod_lo : x * L ^ (-(1 : ℝ) - 1) ≤ (T : ℝ) * (T : ℝ) := by
    rw [show (-(1 : ℝ) - 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
    rw [hx_def]
    have hL2 : (4 : ℝ) ≤ L * L := by nlinarith
    have hinv : (L * L)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    nlinarith [sq_nonneg (T : ℝ)]
  have hMprod_hi : (T : ℝ) * (T : ℝ) ≤ x := by
    rw [hx_def]; nlinarith [sq_nonneg (T : ℝ)]
  let β : ℕ → ℂ := fun n => if T < n ∧ n ≤ 2 * T then RefuteLem94Helpers.liouv n else 0
  have hβ_norm : ∀ n, ‖β n‖ ≤ L ^ (1 / 8 : ℝ) := by
    intro n
    dsimp [β]
    split_ifs
    · rw [RefuteLem94Helpers.liouv_norm]
      exact Real.one_le_rpow hL_ge1 (by norm_num)
    · rw [norm_zero]; positivity
  have hβ_supp : ∀ n, ¬ (T < n ∧ n ≤ 2 * T ∧ Nat.Coprime n (1 : ℤ).natAbs ∧
      ((0 : ℝ) = 0 ∨ n = 1 ∨ Real.exp (L ^ (1 / 2 : ℝ)) < (n.minFac : ℝ))) → β n = 0 := by
    intro n hn
    dsimp [β]
    have hnot : ¬ (T < n ∧ n ≤ 2 * T) := by
      intro h; exact hn ⟨h.1, h.2, Nat.coprime_one_right n, Or.inl rfl⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
  have hx_ge1 : (1 : ℝ) ≤ x := by
    rw [hx_def]
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    nlinarith
  have hl_lo : x ^ (4 / 5 : ℝ) ≤ x := by
    calc x ^ (4 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      _ = x := Real.rpow_one x
  have hl_min : min 1 (x / ((T : ℝ) * (T : ℝ))) * x ≥ L ^ (-2 * (0 : ℝ)) * x := by
    have hdiv : x / ((T : ℝ) * (T : ℝ)) = 4 := by
      rw [hx_def]; field_simp
    rw [hdiv, show min (1 : ℝ) 4 = 1 by norm_num]
    simp
  let Pa : ℕ → ℝ := fun _ => 0
  let ua : ℕ → ℝ := fun _ => 0
  let va : ℕ → ℝ := fun b => if b = a then x else 0
  let c : ℕ → ℂ := fun q => if q ≤ 4 * T ^ 2 then RefuteLem94Helpers.liouv (a * q + 1) else 0
  have hc_norm : ∀ w, ‖c w‖ ≤ 1 := by
    intro w; dsimp [c]
    split_ifs
    · rw [RefuteLem94Helpers.liouv_norm]
    · simp
  have hub_vb : x ^ (1 / 2 : ℝ) ≤ 3 * x - 2 * x := by
    have : 3 * x - 2 * x = x := by ring
    rw [this]
    calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      _ = x := Real.rpow_one x
  have hineq := hlam_spec T T hx_rpow_14 hx_rpow_14 hMprod_lo hMprod_hi
    T (2 * T) le_rfl le_rfl
    β hβ_norm hβ_supp
    x hl_lo le_rfl hl_min
    Pa (fun _ _ => ⟨le_rfl, by linarith⟩)
    ua va (fun b _ => by
      dsimp [Pa, ua, va]
      split_ifs <;> exact ⟨le_rfl, by linarith, by linarith⟩)
    c hc_norm
    (2 * x) (3 * x) (by linarith) hub_vb (by linarith)
  clear hlam_spec
  -- Step 1: The sampled square-root term on the RHS is identically 0!
  have hsample_zero : ∑ q ∈ (Finset.Icc 1 (Nat.floor (6 * x) + (1 : ℤ).natAbs)).filter
      (fun q : ℕ => 2 * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * x), ‖c q‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have hq_ge : 2 * x ≤ (q : ℝ) := (Finset.mem_filter.mp hq).2.1
    have hq_gt : ¬ (q ≤ 4 * T ^ 2) := by
      intro hle
      have hler : (q : ℝ) ≤ x := by rw [hx_def]; exact_mod_cast hle
      linarith
    dsimp [c]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hq_gt), norm_zero, sq, mul_zero]
  rw [hsample_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_add] at hineq
  -- Step 2: Simplify LHS via standalone helper
  set z : ℝ := Real.exp (L ^ (1 / 2 : ℝ))
  have hterm_eq : ∀ m ∈ Finset.Ioc T (2 * T),
      (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc T (2 * T)).filter (fun n => Nat.Coprime n (1 : ℤ).natAbs),
        β n * (1 / (V : ℂ)) *
        ∑ a' ∈ Aset.filter (fun a' => 0 < (((m * n : ℕ) : ℤ) - 1) ∧
          a' ∣ ((((m * n : ℕ) : ℤ) - 1)).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧
          ((m * n : ℕ) : ℝ) ≤ va a'), c (((((m * n : ℕ) : ℤ) - 1)).toNat / a') =
      (((if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
          (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
        else 0) : ℝ) : ℂ) :=
    fun m hm => RefuteLem94Helpers.lhs_term_simplify T a V z x Aset hT_ge4 hx_def ha_mem_Aset m hm
  rw [Finset.sum_congr rfl hterm_eq] at hineq
  rw [← Complex.ofReal_sum, Complex.norm_real] at hineq
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.Ioc T (2 * T),
      if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
        (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
      else 0 := by
    apply Finset.sum_nonneg
    intro m _
    split_ifs
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro n _; split_ifs <;> norm_num
    · exact le_rfl
  rw [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg] at hineq
  clear hterm_eq hsample_zero hsum_nonneg hβ_norm hβ_supp hc_norm hub_vb hl_lo hl_min hx_rpow_14 hMprod_lo hMprod_hi
  -- Step 3: Lower bound LHS by restricting to prime m ∈ (T, 2T]
  have hT_exp : (T : ℝ) = Real.exp (L / 2 - Real.log 2) := by
    rw [hT_def]
    have h1 : L / 2 - Real.log 2 = (j : ℝ) * Real.log 2 := by
      rw [hL_eq]; push_cast; ring
    rw [h1, mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_natCast]; push_cast; rfl
  have hz_lt_T : z < (T : ℝ) := by
    rw [hT_exp]
    apply Real.exp_lt_exp.mpr
    have hsqrt : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    have hsq10 : 10 * Real.sqrt L ≤ L := by
      have h10 : (10 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hL_pos)]; linarith only [hL_ge100]
      have hsq := Real.mul_self_sqrt (le_of_lt hL_pos)
      nlinarith only [h10, hsq, Real.sqrt_nonneg L]
    linarith only [hsqrt, hsq10, hL_ge100, hlog2_lt1]
  have h4a_le_T : 4 * a ≤ T := by
    have h4ar : (4 * (a : ℝ)) ≤ (T : ℝ) := by
      rw [hT_exp]
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := RefuteLem94Helpers.four_le_exp_two
      have hprod : 4 * (a : ℝ) ≤ Real.exp (2 + H * Real.log L) := by
        rw [Real.exp_add]
        exact mul_le_mul h4_le (by rwa [Real.rpow_def_of_pos hL_pos, mul_comm] at ha_le_LH)
          (by positivity) (by positivity)
      apply le_trans hprod
      apply Real.exp_le_exp.mpr
      have hlogL := RefuteLem94Helpers.log_le_two_sqrt L hL_ge1
      have hsqrt_ge : 6 * H + 10 ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hL_pos)]
        have hKnat : Nat.ceil ((6 * H + 10) ^ (2 : ℕ)) ≤ K_pow :=
          le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        have hK_H : (6 * H + 10) ^ (2 : ℕ) ≤ (K_pow : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hKnat)
        linarith only [hK_H, hK_le_L]
      have hsqL := Real.mul_self_sqrt (le_of_lt hL_pos)
      nlinarith only [hH_pos, hlogL, hsqrt_ge, hsqL, hlog2_lt1, Real.sqrt_nonneg L]
    exact_mod_cast h4ar
  have hLHS_ge : (1 / V) * (((Finset.Ioc T (2 * T)).filter Nat.Prime).card : ℝ) *
      ((T : ℝ) / (2 * (a : ℝ))) ≤
      ∑ m ∈ Finset.Ioc T (2 * T),
        if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
          (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
        else 0 := by
    calc (1 / V) * (((Finset.Ioc T (2 * T)).filter Nat.Prime).card : ℝ) *
          ((T : ℝ) / (2 * (a : ℝ)))
        = ∑ _m ∈ (Finset.Ioc T (2 * T)).filter Nat.Prime, (1 / V) * ((T : ℝ) / (2 * (a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ m ∈ (Finset.Ioc T (2 * T)).filter Nat.Prime,
            if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
              (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
            else 0 := by
          apply Finset.sum_le_sum
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hm_Ioc, hm_prime⟩
          have hm_gt_T : T < m := (Finset.mem_Ioc.mp hm_Ioc).1
          have hcond : (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m := by
            refine ⟨Or.inr ?_, hm_prime.squarefree⟩
            rw [hm_prime.minFac_eq]
            have : (T : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt_T
            linarith
          rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcop : Nat.Coprime m a := by
            rw [hm_prime.coprime_iff_not_dvd]
            intro hdvd
            have hle : m ≤ a := Nat.le_of_dvd (by omega) hdvd
            omega
          have hcnt := RefuteLem94Helpers.coprime_inv_count a T m ha_ge1 h4a_le_T hm_prime.one_le hcop
          have hsum_eq : ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0) =
              (((Finset.Ioc T (2 * T)).filter (fun n => a ∣ (m * n - 1))).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [hsum_eq]
          exact hcnt
      _ ≤ ∑ m ∈ Finset.Ioc T (2 * T),
            if (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Squarefree m then
              (1 / V) * ∑ n ∈ Finset.Ioc T (2 * T), (if a ∣ (m * n - 1) then (1 : ℝ) else 0)
            else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro m _ _
          split_ifs
          · apply mul_nonneg (by positivity)
            apply Finset.sum_nonneg; intro n _; split_ifs <;> norm_num
          · exact le_rfl
  have hcard_ge : (T : ℝ) / (8 * L) ≤ (((Finset.Ioc T (2 * T)).filter Nat.Prime).card : ℝ) := by
    have h1 : (T : ℝ) / (8 * L) ≤ (T : ℝ) / (8 * (K_pow : ℝ)) := by
      apply div_le_div_of_nonneg_left (le_of_lt hT_pos) (by positivity) (by linarith)
    have h2 : (2 ^ j : ℝ) / (8 * (K_pow : ℝ)) ≤
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) := hprime_cnt
    have h2eq : 2 ^ (j + 1) = 2 * T := by rw [hT_def, pow_succ']
    rw [h2eq, ← hT_def] at h2
    have hTcast : (2 ^ j : ℝ) = (T : ℝ) := by rw [hT_def]; push_cast; rfl
    rw [hTcast] at h2
    linarith
  have hLHS_ge2 : x / (64 * L ^ (H + 9)) ≤
      (1 / V) * (((Finset.Ioc T (2 * T)).filter Nat.Prime).card : ℝ) * ((T : ℝ) / (2 * (a : ℝ))) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have h1 : (1 / V) * ((T : ℝ) / (8 * L)) * ((T : ℝ) / (2 * (a : ℝ))) ≤
        (1 / V) * (((Finset.Ioc T (2 * T)).filter Nat.Prime).card : ℝ) * ((T : ℝ) / (2 * (a : ℝ))) := by
      gcongr
    have h2 : (1 / V) * ((T : ℝ) / (8 * L)) * ((T : ℝ) / (2 * (a : ℝ))) = x / (64 * (a : ℝ) * V * L) := by
      rw [hx_def]; field_simp; ring
    have hdenom : 64 * (a : ℝ) * V * L ≤ 64 * L ^ (H + 9) := by
      have hL9 : L ^ H * L ^ (8 : ℕ) * L = L ^ (H + 9) := by
        calc L ^ H * L ^ (8 : ℕ) * L
            = L ^ H * L ^ ((8 : ℕ) : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_natCast, Real.rpow_one]
          _ = L ^ (H + ((8 : ℕ) : ℝ) + 1) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          _ = L ^ (H + 9) := by congr 1; norm_num; ring
      have haV : (a : ℝ) * V ≤ L ^ H * L ^ (8 : ℕ) :=
        mul_le_mul ha_le_LH hV_le (le_of_lt hV_pos) (by positivity)
      have haVL : (a : ℝ) * V * L ≤ L ^ (H + 9) := by
        rw [← hL9]
        exact mul_le_mul_of_nonneg_right haV (le_of_lt hL_pos)
      linarith
    have h3 : x / (64 * L ^ (H + 9)) ≤ x / (64 * (a : ℝ) * V * L) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
    linarith
  -- Step 4: Final contradiction
  have hchain : x / (64 * L ^ (H + 9)) ≤ C₀ * (x * L ^ ((1 / 8 : ℝ) + 9 / 2 - Z / 4)) :=
    le_trans hLHS_ge2 (le_trans hLHS_ge hineq)
  have hexp_eq : (1 / 8 : ℝ) + 9 / 2 - Z / 4 = -(H + 9) - 51 / 8 := by
    dsimp [Z]; ring
  rw [hexp_eq] at hchain
  have hL_gt_64C0 : 64 * C₀ < L := by
    have h1 : 64 * C₀ < ((Nat.ceil (64 * C₀) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (64 * C₀)]
    have hKnat : Nat.ceil (64 * C₀) + 1 ≤ K_pow :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : ((Nat.ceil (64 * C₀) + 1 : ℕ) : ℝ) ≤ (K_pow : ℝ) := by exact_mod_cast hKnat
    linarith
  have hL_rpow_gt : 64 * C₀ < L ^ (51 / 8 : ℝ) := by
    have h1 : L ≤ L ^ (51 / 8 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (51 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    linarith
  have hsplit : L ^ (-(H + 9) - 51 / 8) * L ^ (H + 9) * L ^ (51 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    have : -(H + 9) - 51 / 8 + (H + 9) + 51 / 8 = 0 := by ring
    rw [this, Real.rpow_zero]
  have hmul_pos : 0 < 64 * L ^ (H + 9) * L ^ (51 / 8 : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hchain (le_of_lt hmul_pos)
  have hLHS_simp : x / (64 * L ^ (H + 9)) * (64 * L ^ (H + 9) * L ^ (51 / 8 : ℝ)) =
      x * L ^ (51 / 8 : ℝ) := by
    have hden : (64 * L ^ (H + 9) : ℝ) ≠ 0 := by positivity
    field_simp [hden]
  have hRHS_simp : C₀ * (x * L ^ (-(H + 9) - 51 / 8)) * (64 * L ^ (H + 9) * L ^ (51 / 8 : ℝ)) =
      x * (64 * C₀) := by
    calc C₀ * (x * L ^ (-(H + 9) - 51 / 8)) * (64 * L ^ (H + 9) * L ^ (51 / 8 : ℝ))
        = x * (64 * C₀) * (L ^ (-(H + 9) - 51 / 8) * L ^ (H + 9) * L ^ (51 / 8 : ℝ)) := by ring
      _ = x * (64 * C₀) := by rw [hsplit, mul_one]
  rw [hLHS_simp, hRHS_simp] at h1
  have hstrict : x * (64 * C₀) < x * L ^ (51 / 8 : ℝ) :=
    mul_lt_mul_of_pos_left hL_rpow_gt (by positivity)
  linarith
