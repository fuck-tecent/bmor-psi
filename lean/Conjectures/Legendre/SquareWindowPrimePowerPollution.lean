import Mathlib

namespace SquareWindowPrimePowerPollutionAux

private lemma nat_bernoulli_mul (p e : ℕ) :
    (p + e) * p ^ e ≤ p * (p + 1) ^ e := by
  induction e with
  | zero =>
    simp
  | succ k ih =>
    calc (p + (k + 1)) * p ^ (k + 1)
        ≤ (p + (k + 1)) * p ^ (k + 1) + k * p ^ k := Nat.le_add_right _ _
      _ = (p + 1) * ((p + k) * p ^ k) := by ring
      _ ≤ (p + 1) * (p * (p + 1) ^ k) := Nat.mul_le_mul_left (p + 1) ih
      _ = p * (p + 1) ^ (k + 1) := by ring

private lemma no_even_pow_in_square_window {n a t : ℕ}
    (hlo : n ^ 2 < a ^ (2 * t)) (hhi : a ^ (2 * t) ≤ n ^ 2 + 2 * n) : False := by
  have hsq : a ^ (2 * t) = (a ^ t) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hsq] at hlo hhi
  have hlt : n < a ^ t := by
    by_contra hle
    have hsqle : (a ^ t) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hle : n + 1 ≤ a ^ t := by omega
  nlinarith

private lemma unique_base_in_square_window {n e p1 p2 : ℕ} (hn : 3 ≤ n) (he : 3 ≤ e)
    (h1lo : n ^ 2 < p1 ^ e) (h1hi : p1 ^ e ≤ n ^ 2 + 2 * n)
    (h2lo : n ^ 2 < p2 ^ e) (h2hi : p2 ^ e ≤ n ^ 2 + 2 * n) : p1 = p2 := by
  have hlt_absurd : ∀ a b : ℕ, a < b →
      n ^ 2 < a ^ e → a ^ e ≤ n ^ 2 + 2 * n → b ^ e ≤ n ^ 2 + 2 * n → False := by
    intro a b hab halo hahi hbhi
    have ha_lt_n : a < n := by
      by_contra hge
      have han : n ≤ a := by omega
      have h1 : n ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left han 3
      have h2 : a ^ 3 ≤ a ^ e := Nat.pow_le_pow_right (by omega) he
      nlinarith
    have ha1_le_b : a + 1 ≤ b := by omega
    have hpow_le : (a + 1) ^ e ≤ b ^ e := Nat.pow_le_pow_left ha1_le_b e
    have hbern := nat_bernoulli_mul a e
    have h3 : (a + 3) * a ^ e ≤ a * b ^ e := by
      calc (a + 3) * a ^ e ≤ (a + e) * a ^ e := Nat.mul_le_mul_right _ (by omega)
        _ ≤ a * (a + 1) ^ e := hbern
        _ ≤ a * b ^ e := Nat.mul_le_mul_left a hpow_le
    nlinarith
  rcases lt_trichotomy p1 p2 with h | h | h
  · exact False.elim (hlt_absurd p1 p2 h h1lo h1hi h2hi)
  · exact h
  · exact False.elim (hlt_absurd p2 p1 h h2lo h2hi h1hi)

private lemma harmonic_Icc_le_log (E : ℕ) :
    (∑ e ∈ Finset.Icc 3 E, (1 : ℝ) / (e : ℝ)) ≤
      if 3 ≤ E then Real.log (E : ℝ) - Real.log 2 else 0 := by
  by_cases hE : 3 ≤ E
  · simp only [hE, ite_true]
    induction E, hE using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (3 : ℝ) / 2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at hlog
      norm_num at hlog ⊢
      linarith
    | succ k hk ih =>
      have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 3 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
        have heq : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
          field_simp [hk_pos.ne', hk1_pos.ne']
          ring
        push_cast
        linarith
      linarith
  · simp only [hE, ite_false]
    have hemp : Finset.Icc 3 E = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]

end SquareWindowPrimePowerPollutionAux

open SquareWindowPrimePowerPollutionAux

theorem Conjectures.Legendre.SquareWindowPrimePowerPollution : (
by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∑ m ∈ (Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m) ≤
        C * Real.log (n+1 : ℝ) * Real.log (Real.log (n+1 : ℝ))
) := by
  classical
  refine ⟨6, by norm_num, fun n hn => ?_⟩
  let S := (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => ¬ m.Prime)
  let Emax : ℕ := Nat.log 2 ((n + 1) ^ 2)
  have hS_split :
      (∑ m ∈ S, ArithmeticFunction.vonMangoldt m) =
        ∑ m ∈ S.filter (fun m => IsPrimePow m), ArithmeticFunction.vonMangoldt m := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hpp : IsPrimePow m
    · simp only [hpp, ite_true]
    · simp only [hpp, ite_false]
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
  rw [hS_split]
  let Pset := S.filter (fun m => IsPrimePow m)
  have hP_decomp : ∀ m ∈ Pset, ∃ p e : ℕ,
      p.Prime ∧ 3 ≤ e ∧ e ≤ Emax ∧ m = p ^ e ∧
      ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log ((n : ℝ) + 1) / (e : ℝ) := by
    intro m hm
    obtain ⟨hmS, hpp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmIoc, hnotp⟩ := Finset.mem_filter.mp hmS
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmIoc
    obtain ⟨p, e, hp_prime', he_pos, rfl⟩ := hpp
    have hp_prime : p.Prime := Nat.prime_iff.mpr hp_prime'
    have he_ne1 : e ≠ 1 := by
      intro h1
      subst h1
      simp only [pow_one] at hnotp
      exact hnotp hp_prime
    have he_ge2 : 2 ≤ e := by omega
    have he_odd : e % 2 = 1 := by
      by_contra hne
      have he_even : e = 2 * (e / 2) := by omega
      rw [he_even] at hmlo hmhi
      exact no_even_pow_in_square_window hmlo hmhi
    have he_ge3 : 3 ≤ e := by omega
    have h2e_le : 2 ^ e ≤ (n + 1) ^ 2 := by
      have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_prime.two_le e
      nlinarith
    have he_le_Emax : e ≤ Emax := Nat.le_log_of_pow_le (by decide) h2e_le
    have hvm : ArithmeticFunction.vonMangoldt (p ^ e) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : e ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    have hlogp : Real.log (p : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) / (e : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
      rw [le_div_iff₀ he_posR]
      have hle : (p : ℝ) ^ e ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
        have hnat : p ^ e ≤ (n + 1) ^ 2 := by nlinarith
        exact_mod_cast hnat
      have hlog := Real.log_le_log (pow_pos hp_pos e) hle
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    exact ⟨p, e, hp_prime, he_ge3, he_le_Emax, rfl, hvm ▸ hlogp⟩
  let expOf : ℕ → ℕ := fun m =>
    if h : m ∈ Pset then (hP_decomp m h).choose_spec.choose else 0
  have hexp_prop : ∀ m (hm : m ∈ Pset),
      3 ≤ expOf m ∧ expOf m ≤ Emax ∧
      (∃ p : ℕ, p.Prime ∧ m = p ^ expOf m) ∧
      ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ) := by
    intro m hm
    dsimp only [expOf]
    simp only [hm, dite_true]
    have hspec := (hP_decomp m hm).choose_spec.choose_spec
    exact ⟨hspec.2.1, hspec.2.2.1, ⟨(hP_decomp m hm).choose, hspec.1, hspec.2.2.2.1⟩, hspec.2.2.2.2⟩
  have hinj : Set.InjOn expOf (Pset : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have h1 := hexp_prop m1 hm1
    have h2 := hexp_prop m2 hm2
    obtain ⟨p1, _, hm1_eq⟩ := h1.2.2.1
    obtain ⟨p2, _, hm2_eq⟩ := h2.2.2.1
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1).1
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).1
    rw [heq] at hm1_eq
    rw [hm1_eq] at h1lo h1hi
    rw [hm2_eq] at h2lo h2hi
    have hp_eq : p1 = p2 := unique_base_in_square_window hn h2.1 h1lo h1hi h2lo h2hi
    calc m1 = p1 ^ expOf m2 := hm1_eq
      _ = p2 ^ expOf m2 := by rw [hp_eq]
      _ = m2 := hm2_eq.symm
  have hmaps : Set.MapsTo expOf (Pset : Set ℕ) (Finset.Icc 3 Emax : Set ℕ) := by
    intro m hm
    have h := hexp_prop m hm
    exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩
  have hsum_le1 : (∑ m ∈ Pset, ArithmeticFunction.vonMangoldt m) ≤
      ∑ m ∈ Pset, 2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ) :=
    Finset.sum_le_sum fun m hm => (hexp_prop m hm).2.2.2
  have hsum_le2 : (∑ m ∈ Pset, 2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ)) ≤
      ∑ e ∈ Finset.Icc 3 Emax, 2 * Real.log ((n : ℝ) + 1) / (e : ℝ) := by
    have himg : (∑ m ∈ Pset, 2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ)) =
        ∑ e ∈ Pset.image expOf, 2 * Real.log ((n : ℝ) + 1) / (e : ℝ) := by
      symm
      exact Finset.sum_image (fun x hx y hy h => hinj hx hy h)
    rw [himg]
    have hsub : Pset.image expOf ⊆ Finset.Icc 3 Emax := by
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      exact hmaps hm
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))
    positivity
  have hfactor : (∑ e ∈ Finset.Icc 3 Emax, 2 * Real.log ((n : ℝ) + 1) / (e : ℝ)) =
      2 * Real.log ((n : ℝ) + 1) * (∑ e ∈ Finset.Icc 3 Emax, (1 : ℝ) / (e : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hlog2 := Real.log_two_gt_d9
  have hlog_n1_ge : (1386 / 1000 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    have h4 : ((4 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 4 ≤ n + 1 by omega)
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog_n1_pos : 0 < Real.log ((n : ℝ) + 1) := by linarith
  have hloglog_ge : (1 / 4 : ℝ) ≤ Real.log (Real.log ((n : ℝ) + 1)) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1386 / 1000) hlog_n1_ge
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1386 / 1000 by norm_num)
    norm_num at h2
    linarith
  have hharm := harmonic_Icc_le_log Emax
  have hharm_bound : (∑ e ∈ Finset.Icc 3 Emax, (1 : ℝ) / (e : ℝ)) ≤
      3 * Real.log (Real.log ((n : ℝ) + 1)) := by
    by_cases hE3 : 3 ≤ Emax
    · simp only [hE3, ite_true] at hharm
      have hE_pos : (0 : ℝ) < (Emax : ℝ) := by exact_mod_cast (show 0 < Emax by omega)
      have hE_le : (Emax : ℝ) ≤ 3 * Real.log ((n : ℝ) + 1) := by
        have h2pow : 2 ^ Emax ≤ (n + 1) ^ 2 := Nat.pow_log_le_self 2 (by positivity)
        have h2powR : (2 : ℝ) ^ Emax ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by exact_mod_cast h2pow
        have hlog := Real.log_le_log (by positivity) h2powR
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog
        nlinarith
      have hlogE : Real.log (Emax : ℝ) ≤ Real.log (3 * Real.log ((n : ℝ) + 1)) :=
        Real.log_le_log hE_pos hE_le
      rw [Real.log_mul (by norm_num) hlog_n1_pos.ne'] at hlogE
      have hlog32 : Real.log 3 - Real.log 2 ≤ 1 / 2 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
        linarith
      linarith
    · simp only [hE3, ite_false] at hharm
      linarith
  have hfinal : 2 * Real.log ((n : ℝ) + 1) * (∑ e ∈ Finset.Icc 3 Emax, (1 : ℝ) / (e : ℝ)) ≤
      6 * Real.log ((n : ℝ) + 1) * Real.log (Real.log ((n : ℝ) + 1)) := by
    nlinarith
  exact (hsum_le1.trans hsum_le2).trans (hfactor ▸ hfinal)
