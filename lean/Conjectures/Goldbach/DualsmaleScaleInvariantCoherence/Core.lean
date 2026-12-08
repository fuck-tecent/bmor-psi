import Mathlib

namespace DualsmaleCoherenceProof

open scoped BigOperators
open Complex Finset

noncomputable def J (n k : ℕ) (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k)

lemma hasDerivAt_ofReal (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
  change HasDerivAt (⇑Complex.ofRealCLM) 1 t
  exact Complex.ofRealCLM.hasDerivAt

lemma hasDerivAt_one_sub_mul_pow (u : ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - u * (x : ℂ)) ^ (m + 1))
      (-(((m + 1 : ℕ) : ℂ) * u * (1 - u * (t : ℂ)) ^ m)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - u * (x : ℂ)) (-u) t := by
    convert (hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_ofReal t).const_mul u) using 1
    ring
  have hpow := h1.pow (m + 1)
  refine hpow.congr_deriv ?_
  push_cast
  ring

lemma hasDerivAt_monomial_ibp (u : ℂ) (k m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (m + 1)))
      (-((k : ℂ) * (t : ℂ) ^ (k - 1) * (1 - u * (t : ℂ)) ^ (m + 1)) +
        ((m + 1 : ℕ) : ℂ) * u * ((t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ m)) t := by
  have hpow1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ k) ((k : ℂ) * (t : ℂ) ^ (k - 1)) t := by
    convert (hasDerivAt_ofReal t).pow k using 1
    ring
  have hpow2 := hasDerivAt_one_sub_mul_pow u m t
  have hmul := (hpow1.mul hpow2).neg
  refine hmul.congr_deriv ?_
  ring

lemma J_ibp_step (n k : ℕ) (u : ℂ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    u * (((n - k + 1 : ℕ) : ℂ) * J n k u) =
      -(1 - u) ^ (n - k + 1) + (k : ℂ) * J n (k - 1) u := by
  let f : ℝ → ℂ := fun x => -((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k + 1))
  let f' : ℝ → ℂ := fun x =>
    -((k : ℂ) * (x : ℂ) ^ (k - 1) * (1 - u * (x : ℂ)) ^ (n - k + 1)) +
      ((n - k + 1 : ℕ) : ℂ) * u * ((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x :=
    fun x _ => hasDerivAt_monomial_ibp u k (n - k) x
  have hcont : Continuous f' := by
    refine Continuous.add ?_ ?_
    · refine Continuous.neg ?_
      exact ((continuous_const.mul (Complex.continuous_ofReal.pow _)).mul
        ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _))
    · exact continuous_const.mul ((Complex.continuous_ofReal.pow _).mul
        ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  have hf1 : f 1 = -(1 - u) ^ (n - k + 1) := by
    dsimp [f]
    simp
  have hleft_int :
      IntervalIntegrable
        (fun x : ℝ => -((k : ℂ) * (x : ℂ) ^ (k - 1) * (1 - u * (x : ℂ)) ^ (n - k + 1)))
        MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun x : ℝ =>
        -((k : ℂ) * (x : ℂ) ^ (k - 1) * (1 - u * (x : ℂ)) ^ (n - k + 1))) := by
      refine Continuous.neg ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.pow _)).mul
        ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _)
    exact hc.intervalIntegrable 0 1
  have hright_int :
      IntervalIntegrable
        (fun x : ℝ => ((n - k + 1 : ℕ) : ℂ) * u * ((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k)))
        MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun x : ℝ =>
        ((n - k + 1 : ℕ) : ℂ) * u * ((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k))) :=
      continuous_const.mul ((Complex.continuous_ofReal.pow _).mul
        ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _))
    exact hc.intervalIntegrable 0 1
  have hsplit : (∫ x in (0 : ℝ)..1, f' x) =
      -((k : ℂ) * J n (k - 1) u) + u * (((n - k + 1 : ℕ) : ℂ) * J n k u) := by
    dsimp [f', J]
    rw [intervalIntegral.integral_add hleft_int hright_int, intervalIntegral.integral_neg]
    have hpow : n - (k - 1) = n - k + 1 := by omega
    rw [hpow]
    have h1 :
        (∫ x in (0 : ℝ)..1, (k : ℂ) * (x : ℂ) ^ (k - 1) * (1 - u * (x : ℂ)) ^ (n - k + 1)) =
        (k : ℂ) * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (k - 1) * (1 - u * (x : ℂ)) ^ (n - k + 1) := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    have h2 :
        (∫ x in (0 : ℝ)..1, ((n - k + 1 : ℕ) : ℂ) * u * ((x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k))) =
        ((n - k + 1 : ℕ) : ℂ) * u *
          ∫ x in (0 : ℝ)..1, (x : ℂ) ^ k * (1 - u * (x : ℂ)) ^ (n - k) :=
      intervalIntegral.integral_const_mul _ _
    rw [h1, h2]
    ring
  rw [hf1, hf0, sub_zero, hsplit] at hint
  linear_combination hint

lemma J_zero_eq (n : ℕ) (u : ℂ) :
    u * (((n + 1 : ℕ) : ℂ) * J n 0 u) = 1 - (1 - u) ^ (n + 1) := by
  let f : ℝ → ℂ := fun x => -(1 - u * (x : ℂ)) ^ (n + 1)
  let f' : ℝ → ℂ := fun x => ((n + 1 : ℕ) : ℂ) * u * (1 - u * (x : ℂ)) ^ n
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x _
    have h := (hasDerivAt_one_sub_mul_pow u n x).neg
    refine h.congr_deriv ?_
    ring
  have hcont : Continuous f' :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hf0 : f 0 = -1 := by
    dsimp [f]
    norm_num
  have hf1 : f 1 = -(1 - u) ^ (n + 1) := by
    dsimp [f]
    norm_num
  have hj : (∫ x in (0 : ℝ)..1, f' x) = u * (((n + 1 : ℕ) : ℂ) * J n 0 u) := by
    dsimp [f', J]
    have heq : (fun x : ℝ => ((n + 1 : ℕ) : ℂ) * u * (1 - u * (x : ℂ)) ^ n) =
        fun x : ℝ => (((n + 1 : ℕ) : ℂ) * u) * ((x : ℂ) ^ 0 * (1 - u * (x : ℂ)) ^ (n - 0)) := by
      ext x
      simp only [pow_zero, one_mul, Nat.sub_zero]
    have hsub0 : (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ 0 * (1 - u * (x : ℂ)) ^ (n - 0)) =
        ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ 0 * (1 - u * (x : ℂ)) ^ n := by
      simp only [Nat.sub_zero]
    rw [heq, intervalIntegral.integral_const_mul, hsub0]
    ring
  rw [hf1, hf0, hj] at hint
  linear_combination hint

lemma choose_identity_aux (n k : ℕ) (hk : k ≤ n) :
    Nat.choose n k * (n + 1) = Nat.choose (n + 1) k * (n - k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := Nat.add_one_mul_choose_eq n k
    have h2 := Nat.choose_succ_right_eq n k
    have hsub : n - k = n - (k + 1) + 1 := by omega
    have hmul : (n.choose (k + 1) * (n + 1)) * (k + 1) =
        ((n + 1).choose (k + 1) * (n - (k + 1) + 1)) * (k + 1) := by
      calc
        (n.choose (k + 1) * (n + 1)) * (k + 1)
            = (n.choose (k + 1) * (k + 1)) * (n + 1) := by ring
        _ = (n.choose k * (n - k)) * (n + 1) := by rw [h2]
        _ = ((n + 1) * n.choose k) * (n - k) := by ring
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (n - k) := by rw [h1]
        _ = ((n + 1).choose (k + 1) * (n - (k + 1) + 1)) * (k + 1) := by rw [← hsub]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul

lemma choose_step_eq (n k : ℕ) (hk1 : 1 ≤ k) (_ : k ≤ n) :
    Nat.choose n k * k = Nat.choose n (k - 1) * (n - k + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have h := Nat.choose_succ_right_eq n m
  have hsub : n - (m + 1) + 1 = n - m := by omega
  change n.choose (m + 1) * (m + 1) = n.choose (m + 1 - 1) * (n - (m + 1) + 1)
  rw [Nat.add_sub_cancel, hsub]
  exact h

lemma part1_poly_mul_form (n k : ℕ) (u : ℂ) (hkn : k ≤ n) :
    (Nat.choose n k : ℂ) * u ^ k * (u * (((n + 1 : ℕ) : ℂ) * J n k u)) =
      1 - ∑ m ∈ Finset.range (k + 1), (Nat.choose (n + 1) m : ℂ) * u ^ m * (1 - u) ^ ((n + 1) - m) := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, zero_add,
      Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    exact J_zero_eq n u
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have ih' := ih hk
    have hstep := J_ibp_step n (k + 1) u (by omega) hkn
    simp only [Nat.add_sub_cancel] at hstep
    have hch1 : ((Nat.choose n (k + 1) * (n + 1) : ℕ) : ℂ) =
        ((Nat.choose (n + 1) (k + 1) * (n - (k + 1) + 1) : ℕ) : ℂ) := by
      exact_mod_cast choose_identity_aux n (k + 1) hkn
    have hch2 : ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℂ) =
        ((Nat.choose n k * (n - (k + 1) + 1) : ℕ) : ℂ) := by
      have := choose_step_eq n (k + 1) (by omega) hkn
      simpa using congrArg (Nat.cast (R := ℂ)) this
    have hn_ne : ((n - (k + 1) + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (show n - (k + 1) + 1 ≠ 0 by omega)
    have hmul_eq :
        ((n - (k + 1) + 1 : ℕ) : ℂ) *
          ((Nat.choose n (k + 1) : ℂ) * u ^ (k + 1) * (u * (((n + 1 : ℕ) : ℂ) * J n (k + 1) u))) =
        ((n - (k + 1) + 1 : ℕ) : ℂ) *
          (1 - ∑ m ∈ Finset.range (k + 2),
            (Nat.choose (n + 1) m : ℂ) * u ^ m * (1 - u) ^ ((n + 1) - m)) := by
      have hL :
          ((n - (k + 1) + 1 : ℕ) : ℂ) *
            ((Nat.choose n (k + 1) : ℂ) * u ^ (k + 1) * (u * (((n + 1 : ℕ) : ℂ) * J n (k + 1) u))) =
          ((Nat.choose n (k + 1) * (n + 1) : ℕ) : ℂ) * u ^ (k + 1) *
            (u * (((n - (k + 1) + 1 : ℕ) : ℂ) * J n (k + 1) u)) := by
        push_cast
        ring
      rw [hL, hch1, hstep]
      have hterm : (n + 1) - (k + 1) = n - (k + 1) + 1 := by omega
      have hR_split :
          ∑ m ∈ Finset.range (k + 2),
            (Nat.choose (n + 1) m : ℂ) * u ^ m * (1 - u) ^ ((n + 1) - m) =
          (∑ m ∈ Finset.range (k + 1),
            (Nat.choose (n + 1) m : ℂ) * u ^ m * (1 - u) ^ ((n + 1) - m)) +
            (Nat.choose (n + 1) (k + 1) : ℂ) * u ^ (k + 1) * (1 - u) ^ (n - (k + 1) + 1) := by
        rw [Finset.sum_range_succ, hterm]
      rw [hR_split]
      have hid1 :
          ((Nat.choose (n + 1) (k + 1) * (n - (k + 1) + 1) : ℕ) : ℂ) * u ^ (k + 1) *
            (-(1 - u) ^ (n - (k + 1) + 1) + ((k + 1 : ℕ) : ℂ) * J n k u) =
          -((n - (k + 1) + 1 : ℕ) : ℂ) *
            ((Nat.choose (n + 1) (k + 1) : ℂ) * u ^ (k + 1) * (1 - u) ^ (n - (k + 1) + 1)) +
            ((Nat.choose (n + 1) (k + 1) * (n - (k + 1) + 1) : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
              u ^ (k + 1) * J n k u := by
        push_cast
        ring
      have hid2 :
          ((Nat.choose (n + 1) (k + 1) * (n - (k + 1) + 1) : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
            u ^ (k + 1) * J n k u =
          ((Nat.choose n k * (n - (k + 1) + 1) : ℕ) : ℂ) * u ^ k *
            (u * (((n + 1 : ℕ) : ℂ) * J n k u)) := by
        calc
          ((Nat.choose (n + 1) (k + 1) * (n - (k + 1) + 1) : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
              u ^ (k + 1) * J n k u
              = ((Nat.choose n (k + 1) * (n + 1) : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
                  u ^ (k + 1) * J n k u := by rw [← hch1]
          _ = ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
                  u ^ (k + 1) * J n k u := by push_cast; ring
          _ = ((Nat.choose n k * (n - (k + 1) + 1) : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
                  u ^ (k + 1) * J n k u := by rw [hch2]
          _ = ((Nat.choose n k * (n - (k + 1) + 1) : ℕ) : ℂ) * u ^ k *
                  (u * (((n + 1 : ℕ) : ℂ) * J n k u)) := by push_cast; ring
      rw [hid1, hid2]
      have hid3 :
          ((Nat.choose n k * (n - (k + 1) + 1) : ℕ) : ℂ) * u ^ k *
            (u * (((n + 1 : ℕ) : ℂ) * J n k u)) =
          ((n - (k + 1) + 1 : ℕ) : ℂ) *
            ((Nat.choose n k : ℂ) * u ^ k * (u * (((n + 1 : ℕ) : ℂ) * J n k u))) := by
        push_cast
        ring
      rw [hid3, ih']
      ring
    exact mul_left_cancel₀ hn_ne hmul_eq

theorem part1_identity (n k : ℕ) (u : ℂ) (_ : 1 ≤ n) (_ : 1 ≤ k) (hkn : k ≤ n) (hu : u ≠ 0) :
    let d : ℕ := n + 1
    u * ((d : ℂ) * J n k u) =
      (((Nat.choose n k : ℂ) * u ^ k)⁻¹) *
        (1 - ∑ m ∈ Finset.range (k + 1), (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)) := by
  dsimp only
  have hmul := part1_poly_mul_form n k u hkn
  have hch : (Nat.choose n k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hpow : u ^ k ≠ 0 := pow_ne_zero k hu
  have hne : (Nat.choose n k : ℂ) * u ^ k ≠ 0 := mul_ne_zero hch hpow
  rw [← hmul]
  field_simp [hne]

lemma norm_one_sub_mul_sq (u : ℂ) (t : ℝ) :
    ‖1 - u * (t : ℂ)‖ ^ 2 = 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 := by
  have h : 1 - u * (t : ℂ) = ⟨1 - t * u.re, -(t * u.im)⟩ := by
    apply Complex.ext <;> simp [mul_comm]
  rw [h, Complex.sq_norm, Complex.normSq_mk]
  have hu : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hu]
  ring

lemma norm_one_sub_mul_le_one (u : ℂ) (hu : ‖u‖ ^ 2 ≤ u.re)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖1 - u * (t : ℂ)‖ ≤ 1 := by
  have hsq : ‖1 - u * (t : ℂ)‖ ^ 2 ≤ 1 := by
    rw [norm_one_sub_mul_sq]
    have h1 : t * ‖u‖ ^ 2 ≤ t * u.re := mul_le_mul_of_nonneg_left hu ht0
    have h2 : t ^ 2 * ‖u‖ ^ 2 ≤ t * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]) (sq_nonneg _)
    have h3 : 0 ≤ t * ‖u‖ ^ 2 := mul_nonneg ht0 (sq_nonneg _)
    linarith
  have hsq' : ‖1 - u * (t : ℂ)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hsq
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq'

theorem part2_ibp_bound (n k : ℕ) (u : ℂ) (_ : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ‖u‖ ^ 2 ≤ u.re) :
    let d : ℕ := n + 1
    ‖u * ((d : ℂ) * J n k u)‖ ≤ (2 * (d : ℝ)) / ((n - k + 1 : ℕ) : ℝ) := by
  dsimp only
  have hm_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - k + 1 by omega)
  have hstep := J_ibp_step n k u hk hkn
  have hm_ne : ((n - k + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n - k + 1 ≠ 0 by omega)
  have hrep : u * (((n + 1 : ℕ) : ℂ) * J n k u) =
      (((n + 1 : ℕ) : ℂ) / ((n - k + 1 : ℕ) : ℂ)) *
        (-(1 - u) ^ (n - k + 1) + (k : ℂ) * J n (k - 1) u) := by
    calc
      u * (((n + 1 : ℕ) : ℂ) * J n k u)
          = (((n + 1 : ℕ) : ℂ) / ((n - k + 1 : ℕ) : ℂ)) *
              (u * (((n - k + 1 : ℕ) : ℂ) * J n k u)) := by
            field_simp [hm_ne]
      _ = _ := by rw [hstep]
  have h1u : ‖1 - u‖ ≤ 1 := by
    simpa using norm_one_sub_mul_le_one u hu zero_le_one le_rfl
  have hJ_bound : ‖J n (k - 1) u‖ ≤ 1 / (k : ℝ) := by
    dsimp [J]
    have hpow : n - (k - 1) = n - k + 1 := by omega
    rw [hpow]
    have hnorm : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k - 1) * (1 - u * (t : ℂ)) ^ (n - k + 1)‖ ≤
        ∫ t in (0 : ℝ)..1, t ^ (k - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
      · filter_upwards with t ht
        have ht0 : 0 ≤ t := ht.1.le
        have ht1 : t ≤ 1 := ht.2
        rw [norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0]
        have hle1 : ‖1 - u * (t : ℂ)‖ ^ (n - k + 1) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (norm_one_sub_mul_le_one u hu ht0 ht1)
        exact mul_le_of_le_one_right (pow_nonneg ht0 _) hle1
      · exact (continuous_id.pow (k - 1)).intervalIntegrable 0 1
    have hint : (∫ t in (0 : ℝ)..1, t ^ (k - 1)) = 1 / (k : ℝ) := by
      rw [integral_pow]
      have hk_eq : k - 1 + 1 = k := by omega
      have hk0 : k ≠ 0 := by omega
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq
      rw [hk_eq, zero_pow hk0, hk_cast]
      simp
    exact hnorm.trans_eq hint
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hinner : ‖-(1 - u) ^ (n - k + 1) + (k : ℂ) * J n (k - 1) u‖ ≤ 2 := by
    calc
      ‖-(1 - u) ^ (n - k + 1) + (k : ℂ) * J n (k - 1) u‖
          ≤ ‖-(1 - u) ^ (n - k + 1)‖ + ‖(k : ℂ) * J n (k - 1) u‖ := norm_add_le _ _
      _ = ‖1 - u‖ ^ (n - k + 1) + (k : ℝ) * ‖J n (k - 1) u‖ := by
          rw [norm_neg, norm_pow, norm_mul, Complex.norm_natCast]
      _ ≤ 1 + (k : ℝ) * (1 / (k : ℝ)) := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) h1u
      _ = 2 := by
          rw [mul_one_div_cancel hk_pos.ne']
          norm_num
  rw [hrep, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    (((n + 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) *
        ‖-(1 - u) ^ (n - k + 1) + (k : ℂ) * J n (k - 1) u‖
        ≤ (((n + 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * 2 := by gcongr
    _ = (2 * ((n + 1 : ℕ) : ℝ)) / ((n - k + 1 : ℕ) : ℝ) := by ring

noncomputable def elemSymm {n : ℕ} (k : ℕ) (δ : Fin n → ℂ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ s, δ j

lemma prod_one_add_eq {n : ℕ} (δ : Fin n → ℂ) (z : ℂ) :
    ∏ j : Fin n, (1 + z * δ j) = ∑ k ∈ Finset.range (n + 1), elemSymm k δ * z ^ k := by
  rw [Finset.prod_one_add]
  have hcard : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset, s.card ∈ Finset.range (n + 1) := by
    intro s _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  apply Finset.sum_congr rfl
  intro k _
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  dsimp [elemSymm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  ring

lemma prod_one_sub_shift_eq {n : ℕ} (u : ℂ) (δ : Fin n → ℂ) (hsum : ∑ j : Fin n, δ j = 0)
    (t : ℝ) :
    ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j)) =
      (1 - u * (t : ℂ)) ^ n +
        ∑ k ∈ Finset.Icc 2 n,
          (-1 : ℂ) ^ k * elemSymm k δ * (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k) := by
  have hadd : ∀ j : Fin n, 1 - (t : ℂ) * (u + δ j) = (-(t : ℂ) * δ j) + (1 - u * (t : ℂ)) := by
    intro j
    ring
  simp_rw [hadd]
  rw [Finset.prod_add]
  have hcard : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset, s.card ∈ Finset.range (n + 1) := by
    intro s _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  have hsum_k :
      ∑ k ∈ Finset.range (n + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = k),
          (∏ j ∈ s, (-(t : ℂ) * δ j)) * (∏ _ ∈ Finset.univ \ s, (1 - u * (t : ℂ))) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * elemSymm k δ * (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k) := by
    apply Finset.sum_congr rfl
    intro k _
    have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ j ∈ s, (-(t : ℂ) * δ j)) * (∏ _ ∈ Finset.univ \ s, (1 - u * (t : ℂ))) =
          (-1 : ℂ) ^ k * (∏ j ∈ s, δ j) * (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k) := by
      intro s hs
      have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
      have hsc_diff : (Finset.univ \ s).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hsc]
      rw [Finset.prod_const, hsc_diff, Finset.prod_mul_distrib, Finset.prod_const, hsc]
      have hneg : (-(t : ℂ)) ^ k = (-1 : ℂ) ^ k * (t : ℂ) ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      ring
    rw [Finset.sum_congr rfl hterm]
    dsimp [elemSymm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    ring
  rw [hsum_k]
  cases n with
  | zero =>
    simp [elemSymm]
  | succ m =>
    have hr : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have he0 : elemSymm 0 δ = 1 := by
      simp [elemSymm]
    have he1 : elemSymm 1 δ = 0 := by
      dsimp [elemSymm]
      rw [Finset.powersetCard_one]
      simpa using hsum
    simp [he0, he1]

lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact ha'.add hs'

lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : IntervalIntegrable (f a) MeasureTheory.volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum' := intervalIntegrable_finset_sum_aux s f hs'
    have heq : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, intervalIntegral.integral_add ha' hsum', ih hs']

lemma integral_prod_one_sub_eq {n : ℕ} (_ : 1 ≤ n) (u : ℂ) (hu : u ≠ 0) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0) :
    ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j)) =
      (1 - (1 - u) ^ (n + 1)) / u +
        ∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (((n + 1 : ℕ) : ℂ) * J n k u) := by
  have hfun : (fun t : ℝ => ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))) =
      fun t : ℝ => (1 - u * (t : ℂ)) ^ n +
        ∑ k ∈ Finset.Icc 2 n,
          (-1 : ℂ) ^ k * elemSymm k δ * ((t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k)) := by
    ext t
    rw [prod_one_sub_shift_eq u δ hsum t]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfun]
  have hint0 : IntervalIntegrable (fun t : ℝ => (1 - u * (t : ℂ)) ^ n) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow n).intervalIntegrable 0 1
  have hint_k : ∀ k ∈ Finset.Icc 2 n,
      IntervalIntegrable
        (fun t : ℝ => (-1 : ℂ) ^ k * elemSymm k δ * ((t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k)))
        MeasureTheory.volume 0 1 := by
    intro k _
    exact (continuous_const.mul ((Complex.continuous_ofReal.pow k).mul
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow (n - k)))).intervalIntegrable 0 1
  have hint_sum := intervalIntegrable_finset_sum_aux (Finset.Icc 2 n) _ hint_k
  rw [intervalIntegral.integral_add hint0 hint_sum]
  rw [intervalIntegral_finset_sum_aux (Finset.Icc 2 n) _ hint_k]
  have h0_eq : ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - u * (t : ℂ)) ^ n =
      (1 - (1 - u) ^ (n + 1)) / u := by
    have hj := J_zero_eq n u
    dsimp [J] at hj
    have heq0 : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ 0 * (1 - u * (t : ℂ)) ^ n) =
        ∫ t in (0 : ℝ)..1, (1 - u * (t : ℂ)) ^ n := by
      congr 1
      ext t
      simp only [pow_zero, one_mul]
    rw [heq0] at hj
    field_simp [hu]
    linear_combination hj
  rw [mul_add, h0_eq, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul]
  dsimp [J]
  ring

lemma norm_one_add_mul_exp_neg_sq (z : ℂ) :
    ‖(1 + z) * Complex.exp (-z)‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2) := by
  rw [norm_mul, mul_pow, Complex.norm_exp, neg_re, Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
  have h1z : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    have h : 1 + z = ⟨1 + z.re, z.im⟩ := by apply Complex.ext <;> simp
    rw [h, Complex.sq_norm, Complex.normSq_mk]
    have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hz]
    ring
  rw [h1z]
  have hexp : 1 + 2 * z.re + ‖z‖ ^ 2 ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)]
  have hmul : (1 + 2 * z.re + ‖z‖ ^ 2) * (Real.exp ((2 : ℕ) * z.re))⁻¹ ≤
      Real.exp (2 * z.re + ‖z‖ ^ 2) * (Real.exp ((2 : ℕ) * z.re))⁻¹ :=
    mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.exp_pos _).le)
  refine hmul.trans_eq ?_
  rw [Real.exp_add]
  have h2 : ((2 : ℕ) : ℝ) * z.re = 2 * z.re := by norm_num
  rw [h2]
  field_simp [(Real.exp_pos (2 * z.re)).ne']

lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma prod_one_add_norm_sq_le {n : ℕ} (δ : Fin n → ℂ) (hsum : ∑ j : Fin n, δ j = 0)
    (z : ℂ) :
    ‖∏ j : Fin n, (1 + z * δ j)‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2 * ∑ j : Fin n, ‖δ j‖ ^ 2) := by
  have hexp1 : ∏ j : Fin n, Complex.exp (-(z * δ j)) = 1 := by
    rw [← Complex.exp_sum]
    have hs : ∑ j : Fin n, -(z * δ j) = 0 := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, mul_zero, neg_zero]
    rw [hs, Complex.exp_zero]
  have hmul1 : ‖∏ j : Fin n, (1 + z * δ j)‖ ^ 2 =
      ‖∏ j : Fin n, ((1 + z * δ j) * Complex.exp (-(z * δ j)))‖ ^ 2 := by
    rw [Finset.prod_mul_distrib, hexp1, mul_one]
  rw [hmul1, norm_prod, ← Finset.prod_pow]
  calc
    ∏ j : Fin n, ‖(1 + z * δ j) * Complex.exp (-(z * δ j))‖ ^ 2
        ≤ ∏ j : Fin n, Real.exp (‖z * δ j‖ ^ 2) :=
          finset_prod_le_prod Finset.univ _ _
            (fun _ _ => sq_nonneg _) (fun j _ => norm_one_add_mul_exp_neg_sq (z * δ j))
    _ = Real.exp (∑ j : Fin n, ‖z * δ j‖ ^ 2) := by
          rw [← Real.exp_sum]
    _ = Real.exp (‖z‖ ^ 2 * ∑ j : Fin n, ‖δ j‖ ^ 2) := by
          have hs : ∑ j : Fin n, ‖z * δ j‖ ^ 2 = ‖z‖ ^ 2 * ∑ j : Fin n, ‖δ j‖ ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [norm_mul, mul_pow]
          rw [hs]

lemma sum_root_unity_eq_zero (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    let ω : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
    ∑ m ∈ Finset.range N, (ω ^ j) ^ m = 0 := by
  dsimp only
  let ω : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_pow : (ω ^ j) ^ N = 1 := by
    rw [← pow_mul, mul_comm j N, pow_mul]
    have hN1 : ω ^ N = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp [hNne]
      rw [harg, Complex.exp_two_pi_mul_I]
    rw [hN1, one_pow]
  have hne : ω ^ j ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    dsimp [ω] at hre
    rw [← Complex.exp_nat_mul] at hre
    have harg : ((j : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) = 1 := by
      simpa using hre
    have h0 : 0 < 2 * Real.pi * (j : ℝ) / (N : ℝ) := by
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    have h2pi : 2 * Real.pi * (j : ℝ) / (N : ℝ) < 2 * Real.pi := by
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
      rw [div_lt_iff₀ hNr]
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) < 1 := by
      by_cases hpi : 2 * Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi
      · have hst := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩) ⟨h0.le, hpi⟩ h0
        simpa [Real.cos_zero] using hst
      · have hpi' : Real.pi < 2 * Real.pi * (j : ℝ) / (N : ℝ) := lt_of_not_ge hpi
        let y : ℝ := 2 * Real.pi - 2 * Real.pi * (j : ℝ) / (N : ℝ)
        have hy0 : 0 < y := by linarith
        have hypi : y ≤ Real.pi := by linarith
        have hcy : Real.cos y = Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
          dsimp [y]
          exact Real.cos_two_pi_sub _
        have hst := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩) ⟨hy0.le, hypi⟩ hy0
        rw [Real.cos_zero, hcy] at hst
        exact hst
    linarith
  have hgeom := geom_sum_mul_neg (ω ^ j) N
  rw [hω_pow] at hgeom
  simp only [sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne.symm)

lemma parseval_poly_roots {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) :
    let ω : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
    ∑ m ∈ Finset.range N, ‖∑ k ∈ Finset.range N, c k * (ω ^ m) ^ k‖ ^ 2 =
      (N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 := by
  dsimp only
  let ω : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_star : starRingEnd ℂ ω = ω⁻¹ := by
    have hmul : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
      norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hcomplex :
      ((∑ m ∈ Finset.range N, ‖∑ k ∈ Finset.range N, c k * (ω ^ m) ^ k‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 : ℝ) := by
    have hsq : ∀ m : ℕ,
        ((‖∑ k ∈ Finset.range N, c k * (ω ^ m) ^ k‖ ^ 2 : ℝ) : ℂ) =
        ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
          c k1 * starRingEnd ℂ (c k2) * ((ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2) := by
      intro m
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [mul_comm, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k2 _
      rw [map_mul, map_pow]
      ring
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl (fun m _ => hsq m)]
    rw [Finset.sum_comm]
    have hswap :
        ∑ k1 ∈ Finset.range N, ∑ m ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
          c k1 * starRingEnd ℂ (c k2) * ((ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2) =
        ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
          c k1 * starRingEnd ℂ (c k2) *
            ∑ m ∈ Finset.range N, (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2 := by
      apply Finset.sum_congr rfl
      intro k1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k2 _
      rw [Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ k1 ∈ Finset.range N, ∀ k2 ∈ Finset.range N,
        ∑ m ∈ Finset.range N, (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2 =
          if k1 = k2 then (N : ℂ) else 0 := by
      intro k1 hk1 k2 hk2
      rw [Finset.mem_range] at hk1 hk2
      by_cases h12 : k1 = k2
      · subst h12
        simp only [ite_true]
        have h1 : ∀ m ∈ Finset.range N, (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k1 = 1 := by
          intro m _
          rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have : ‖ω ^ m‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
          rw [this]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · simp only [h12, ite_false]
        have hrewrite : ∀ m ∈ Finset.range N,
            (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2 =
              (ω ^ k1 * ω⁻¹ ^ k2) ^ m := by
          intro m _
          rw [map_pow, hω_star]
          ring
        rw [Finset.sum_congr rfl hrewrite]
        rcases lt_or_gt_of_ne h12 with hlt | hgt
        · have hconj :
              ∑ m ∈ Finset.range N, (ω ^ k1 * ω⁻¹ ^ k2) ^ m =
                starRingEnd ℂ (∑ m ∈ Finset.range N, (ω ^ (k2 - k1)) ^ m) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro m _
            rw [map_pow, map_pow, hω_star]
            have hpow : ω ^ k1 * ω⁻¹ ^ k2 = ω⁻¹ ^ (k2 - k1) := by
              have hω0 : ω ≠ 0 := by
                intro h0
                rw [h0, norm_zero] at hω_norm
                norm_num at hω_norm
              have hk : k2 = k1 + (k2 - k1) := by omega
              calc
                ω ^ k1 * ω⁻¹ ^ k2 = ω ^ k1 * (ω⁻¹ ^ k1 * ω⁻¹ ^ (k2 - k1)) := by
                  conv_lhs => rw [hk, pow_add]
                _ = (ω * ω⁻¹) ^ k1 * ω⁻¹ ^ (k2 - k1) := by ring
                _ = ω⁻¹ ^ (k2 - k1) := by rw [mul_inv_cancel₀ hω0, one_pow, one_mul]
            rw [hpow]
          rw [hconj, sum_root_unity_eq_zero N hN (k2 - k1) (by omega) (by omega), map_zero]
        · have hpow : ω ^ k1 * ω⁻¹ ^ k2 = ω ^ (k1 - k2) := by
            have hω0 : ω ≠ 0 := by
              intro h0
              rw [h0, norm_zero] at hω_norm
              norm_num at hω_norm
            have hk : k1 = k2 + (k1 - k2) := by omega
            calc
              ω ^ k1 * ω⁻¹ ^ k2 = (ω ^ k2 * ω ^ (k1 - k2)) * ω⁻¹ ^ k2 := by
                conv_lhs => rw [hk, pow_add]
              _ = (ω * ω⁻¹) ^ k2 * ω ^ (k1 - k2) := by ring
              _ = ω ^ (k1 - k2) := by rw [mul_inv_cancel₀ hω0, one_pow, one_mul]
          simp_rw [hpow]
          exact sum_root_unity_eq_zero N hN (k1 - k2) (by omega) (by omega)
    have hdiag :
        ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
          c k1 * starRingEnd ℂ (c k2) *
            ∑ m ∈ Finset.range N, (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2 =
        ∑ k ∈ Finset.range N, (N : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro k1 hk1
      have hterm2 : ∀ k2 ∈ Finset.range N,
          c k1 * starRingEnd ℂ (c k2) *
            ∑ m ∈ Finset.range N, (ω ^ m) ^ k1 * (starRingEnd ℂ (ω ^ m)) ^ k2 =
          if k2 = k1 then (N : ℂ) * ((‖c k1‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k2 hk2
        rw [hinner k1 hk1 k2 hk2]
        by_cases h21 : k2 = k1
        · subst h21
          simp only [ite_true]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
          ring
        · have h12 : k1 ≠ k2 := Ne.symm h21
          simp [h21, h12]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
      simp [hk1]
    rw [hdiag, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  exact_mod_cast hcomplex

lemma norm_elemSymm_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0) :
    let S : ℝ := ∑ j : Fin n, ‖δ j‖ ^ 2
    ‖elemSymm k δ‖ ≤ (Real.sqrt (Real.exp 1 * S / (k : ℝ))) ^ k := by
  dsimp only
  set S : ℝ := ∑ j : Fin n, ‖δ j‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hS0 : S = 0
  · have hδ0 : ∀ j : Fin n, δ j = 0 := by
      intro j
      have hsq0 : ‖δ j‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (fun i _ => sq_nonneg ‖δ i‖) (Finset.mem_univ j)
        have hge := sq_nonneg ‖δ j‖
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have he0 : elemSymm k δ = 0 := by
      dsimp [elemSymm]
      apply Finset.sum_eq_zero
      intro s hs
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; exact hk)
      rcases hne with ⟨j, hj⟩
      exact Finset.prod_eq_zero hj (hδ0 j)
    rw [he0, norm_zero, hS0, mul_zero, zero_div, Real.sqrt_zero, zero_pow (by omega : k ≠ 0)]
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set ρ : ℝ := Real.sqrt ((k : ℝ) / S)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hk_pos hS_pos)
  have hρ_sq : ρ ^ 2 = (k : ℝ) / S := Real.sq_sqrt (div_pos hk_pos hS_pos).le
  set N : ℕ := n + 1
  have hN : 1 ≤ N := by omega
  let ω : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  let c : ℕ → ℂ := fun m => elemSymm m δ * (ρ : ℂ) ^ m
  have hparseval := parseval_poly_roots hN c
  have hP_eval : ∀ m ∈ Finset.range N,
      ∑ j ∈ Finset.range N, c j * (ω ^ m) ^ j = ∏ j : Fin n, (1 + ((ρ : ℂ) * ω ^ m) * δ j) := by
    intro m _
    rw [prod_one_add_eq]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c]
    ring
  have hbound_m : ∀ m ∈ Finset.range N,
      ‖∑ j ∈ Finset.range N, c j * (ω ^ m) ^ j‖ ^ 2 ≤ Real.exp (S * ρ ^ 2) := by
    intro m hm
    rw [hP_eval m hm]
    have hnorm_z : ‖(ρ : ℂ) * ω ^ m‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_pow]
      have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hω, one_pow, mul_one]
    have hle := prod_one_add_norm_sq_le δ hsum ((ρ : ℂ) * ω ^ m)
    rw [hnorm_z, mul_comm (ρ ^ 2) S] at hle
    exact hle
  have hsum_le :
      (N : ℝ) * ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 ≤ (N : ℝ) * Real.exp (S * ρ ^ 2) := by
    rw [← hparseval]
    calc
      ∑ m ∈ Finset.range N, ‖∑ j ∈ Finset.range N, c j * (ω ^ m) ^ j‖ ^ 2
          ≤ ∑ _ ∈ Finset.range N, Real.exp (S * ρ ^ 2) := Finset.sum_le_sum hbound_m
      _ = (N : ℝ) * Real.exp (S * ρ ^ 2) := by simp
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_div : ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 ≤ Real.exp (S * ρ ^ 2) :=
    le_of_mul_le_mul_left hsum_le hNr_pos
  have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hsingle : ‖c k‖ ^ 2 ≤ Real.exp (S * ρ ^ 2) :=
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) hk_mem).trans hsum_div
  have hc_norm : ‖c k‖ ^ 2 = ‖elemSymm k δ‖ ^ 2 * ((k : ℝ) / S) ^ k := by
    dsimp [c]
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      ← pow_mul, mul_comm k 2, pow_mul, hρ_sq]
  have hSρ : S * ρ ^ 2 = (k : ℝ) := by
    rw [hρ_sq]
    field_simp [hS_pos.ne']
  rw [hc_norm, hSρ] at hsingle
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_k] at hsingle
  have hpos_frac : 0 < ((k : ℝ) / S) ^ k := pow_pos (div_pos hk_pos hS_pos) k
  have hsq_le : ‖elemSymm k δ‖ ^ 2 ≤ (Real.exp 1 * S / (k : ℝ)) ^ k := by
    have h1 := le_div_iff₀ hpos_frac |>.mpr hsingle
    refine h1.trans_eq ?_
    rw [div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow, ← mul_pow]
    congr 1
    field_simp [hk_pos.ne', hS_pos.ne']
  have hsq_rhs : ((Real.sqrt (Real.exp 1 * S / (k : ℝ))) ^ k) ^ 2 = (Real.exp 1 * S / (k : ℝ)) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
  rw [← hsq_rhs] at hsq_le
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) k)).mp hsq_le

/-! ### Elementary Combinatorial and Exponential Bounds -/

lemma factorial_le_two_mul_half_pow (k : ℕ) (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) ≤ 2 * ((k : ℝ) / 2) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hbern : (2 : ℝ) ≤ ((k + 1 : ℝ) / (k : ℝ)) ^ k := by
      have hdiv : (k + 1 : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
        field_simp [hk_pos.ne']
      rw [hdiv]
      have h1 : (1 : ℝ) + (k : ℝ) * (1 / (k : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ k :=
        one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hk_pos.le]) k
      have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
      linarith
    have hpow_cmp : ((k : ℝ) / 2) ^ k * 2 ≤ (((k + 1 : ℝ) / 2)) ^ k := by
      calc
        ((k : ℝ) / 2) ^ k * 2 ≤ ((k : ℝ) / 2) ^ k * ((k + 1 : ℝ) / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg (by positivity) k)
        _ = (((k : ℝ) / 2) * ((k + 1 : ℝ) / (k : ℝ))) ^ k := by rw [← mul_pow]
        _ = ((k + 1 : ℝ) / 2) ^ k := by
          congr 1
          field_simp [hk_pos.ne']
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    calc
      (k + 1 : ℝ) * (Nat.factorial k : ℝ)
          ≤ (k + 1 : ℝ) * (2 * ((k : ℝ) / 2) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k + 1 : ℝ) / 2) * (((k : ℝ) / 2) ^ k * 2) * 2 := by ring
      _ ≤ ((k + 1 : ℝ) / 2) * ((k + 1 : ℝ) / 2) ^ k * 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ = 2 * ((k + 1 : ℝ) / 2) ^ (k + 1) := by
          rw [pow_succ']
          ring

lemma factorial_div_factorial_le_pow (k m : ℕ) (hmk : m ≤ k) :
    (Nat.factorial k : ℝ) / (Nat.factorial m : ℝ) ≤ (k : ℝ) ^ (k - m) := by
  have hm_pos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hm_pos]
  have hmul : ∀ j, (Nat.factorial (m + j) : ℝ) ≤ (m + j : ℝ) ^ j * (Nat.factorial m : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : (Nat.factorial (m + (j + 1)) : ℝ) =
          ((m + j + 1 : ℕ) : ℝ) * (Nat.factorial (m + j) : ℝ) := by
        rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [hstep]
      have hpow : ((m + j : ℕ) : ℝ) ^ j ≤ ((m + (j + 1) : ℕ) : ℝ) ^ j := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast (by omega : m + j ≤ m + (j + 1))
      have hm_cast : (m + j : ℝ) ^ j = ((m + j : ℕ) : ℝ) ^ j := by push_cast; rfl
      have hp1_cast : ((m + j + 1 : ℕ) : ℝ) = ((m + (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + j + 1 = m + (j + 1))
      calc
        ((m + j + 1 : ℕ) : ℝ) * (Nat.factorial (m + j) : ℝ)
            ≤ ((m + j + 1 : ℕ) : ℝ) * ((m + j : ℝ) ^ j * (Nat.factorial m : ℝ)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((m + j + 1 : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) ^ j * (Nat.factorial m : ℝ)) := by
              rw [hm_cast]
        _ ≤ ((m + j + 1 : ℕ) : ℝ) * (((m + (j + 1) : ℕ) : ℝ) ^ j * (Nat.factorial m : ℝ)) := by
              gcongr
        _ = ((m + (j + 1) : ℕ) : ℝ) ^ (j + 1) * (Nat.factorial m : ℝ) := by
              rw [hp1_cast, pow_succ']
              ring
        _ = (m + (j + 1 : ℕ) : ℝ) ^ (j + 1) * (Nat.factorial m : ℝ) := by
              push_cast
              rfl
  have heq : k = m + (k - m) := by omega
  have h := hmul (k - m)
  rw [← heq] at h
  refine h.trans_eq ?_
  congr 1
  have hkeq : ((m : ℝ) + ((k - m : ℕ) : ℝ)) = (k : ℝ) := by exact_mod_cast heq.symm
  rw [hkeq]

lemma choose_le_pow_div_factorial (m k : ℕ) :
    (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  have h1 : ((Nat.factorial k * Nat.choose m k : ℕ) : ℝ) = (Nat.descFactorial m k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have h2 : (Nat.descFactorial m k : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow m k
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.cast_mul] at h1
  exact (le_div_iff₀ hf).mpr (by linarith)

lemma choose_ge_mul_pow_div_factorial (n k : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i < k, c * (n : ℝ) ≤ ((n - i : ℕ) : ℝ)) :
    (c * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ (Nat.choose n k : ℝ) := by
  have hdesc : ∀ j ≤ k, (c * (n : ℝ)) ^ j ≤ (Nat.descFactorial n j : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      have hstep := hc j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj)
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      exact mul_le_mul hstep (ih hj') (pow_nonneg (mul_nonneg hc0 (Nat.cast_nonneg n)) j)
        (Nat.cast_nonneg _)
  have h1 : ((Nat.factorial k * Nat.choose n k : ℕ) : ℝ) = (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.cast_mul] at h1
  exact (div_le_iff₀ hf).mpr (by linarith [hdesc k le_rfl])

lemma two_mul_x_pow_mul_exp_neg (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (2 * x) ^ m ≤ ((5 * (m : ℝ) / (4 * Real.exp 1)) ^ m) * Real.exp ((8 / 5 : ℝ) * x) := by
  cases m with
  | zero =>
    simp [hx]
  | succ m =>
    set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    set u : ℝ := (8 / 5 : ℝ) * x / (k : ℝ)
    have hu_exp : u ≤ Real.exp u / Real.exp 1 := by
      have h1 := Real.add_one_le_exp (u - 1)
      have heq : Real.exp (u - 1) = Real.exp u / Real.exp 1 := by
        rw [Real.exp_sub]
      linarith
    have h2x : 2 * x ≤ (5 * (k : ℝ) / (4 * Real.exp 1)) * Real.exp u := by
      have h1 : 2 * x = (5 * (k : ℝ) / 4) * u := by
        dsimp [u]
        field_simp [hk_pos.ne']
        ring
      rw [h1]
      calc
        (5 * (k : ℝ) / 4) * u ≤ (5 * (k : ℝ) / 4) * (Real.exp u / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hu_exp (by positivity)
        _ = (5 * (k : ℝ) / (4 * Real.exp 1)) * Real.exp u := by ring
    have hpow := pow_le_pow_left₀ (by positivity) h2x k
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    dsimp [u]
    field_simp [hk_pos.ne']

lemma two_mul_x_sqrt_pow_mul_exp_neg (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (2 * x)) ^ m * Real.exp (-((4 / 5 : ℝ) * x)) ≤
      (Real.sqrt (5 * (m : ℝ) / (4 * Real.exp 1))) ^ m := by
  have hsq :
      ((Real.sqrt (2 * x)) ^ m * Real.exp (-((4 / 5 : ℝ) * x))) ^ 2 ≤
        ((Real.sqrt (5 * (m : ℝ) / (4 * Real.exp 1))) ^ m) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [← Real.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℝ) * (-((4 / 5 : ℝ) * x)) = -((8 / 5 : ℝ) * x) := by norm_num; ring
    rw [hmul]
    have hpow := two_mul_x_pow_mul_exp_neg m x hx
    calc
      (2 * x) ^ m * Real.exp (-((8 / 5 : ℝ) * x))
          ≤ ((5 * (m : ℝ) / (4 * Real.exp 1)) ^ m * Real.exp ((8 / 5 : ℝ) * x)) *
              Real.exp (-((8 / 5 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (5 * (m : ℝ) / (4 * Real.exp 1)) ^ m := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

lemma sum_geom_Icc_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, q ^ k ≤ q ^ a / (1 - q) := by
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 a) (sub_pos.mpr hq1).le
  have hba : a ≤ b := Nat.le_of_not_lt hab
  have hbij : ∑ k ∈ Finset.Icc a b, q ^ k = q ^ a * ∑ j ∈ Finset.range (b - a + 1), q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hka : k = a + (k - a) := by omega
      conv_lhs => rw [hka, pow_add]
  rw [hbij, geom_sum_eq hq1.ne]
  have hnum : 1 - q ^ (b - a + 1) ≤ 1 := by
    linarith [pow_nonneg hq0 (b - a + 1)]
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hfrac : (q ^ (b - a + 1) - 1) / (q - 1) = (1 - q ^ (b - a + 1)) / (1 - q) := by
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    have hq2' : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne.symm
    field_simp [hq1', hq2']
    ring
  rw [hfrac]
  calc
    q ^ a * ((1 - q ^ (b - a + 1)) / (1 - q)) ≤ q ^ a * (1 / (1 - q)) := by
      gcongr
    _ = q ^ a / (1 - q) := by ring

lemma chernoff_bin_sum_le (d k : ℕ) (hkd : k ≤ d) (r t : ℝ)
    (hr0 : 0 ≤ r) (_hr1 : r ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ m ∈ Finset.range (k + 1),
        (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤
      (t⁻¹) ^ k * (t * r + Real.sqrt (1 - r ^ 2)) ^ d := by
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤
        (t⁻¹) ^ k * ((Nat.choose d m : ℝ) * (t * r) ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have htm : (t⁻¹) ^ k * t ^ m ≥ 1 := by
      have hpow : t ^ k ≤ t ^ m := pow_le_pow_of_le_one ht0.le ht1 (by omega)
      calc
        1 = (t⁻¹) ^ k * t ^ k := by rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
        _ ≤ (t⁻¹) ^ k * t ^ m := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hnonneg : 0 ≤ (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
      positivity
    calc
      (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)
          ≤ ((t⁻¹) ^ k * t ^ m) * ((Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) :=
            le_mul_of_one_le_left hnonneg htm
      _ = (t⁻¹) ^ k * ((Nat.choose d m : ℝ) * (t * r) ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) := by
          rw [mul_pow]
          ring
  calc
    ∑ m ∈ Finset.range (k + 1),
        (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)
        ≤ ∑ m ∈ Finset.range (k + 1),
            (t⁻¹) ^ k * ((Nat.choose d m : ℝ) * (t * r) ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) :=
          Finset.sum_le_sum hterm
    _ = (t⁻¹) ^ k * ∑ m ∈ Finset.range (k + 1),
            (Nat.choose d m : ℝ) * (t * r) ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
          rw [← Finset.mul_sum]
    _ ≤ (t⁻¹) ^ k * ∑ m ∈ Finset.range (d + 1),
            (Nat.choose d m : ℝ) * (t * r) ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            rw [Finset.mem_range] at hm ⊢
            omega
          · intro m _ _
            positivity
    _ = (t⁻¹) ^ k * (t * r + Real.sqrt (1 - r ^ 2)) ^ d := by
          congr 1
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro m _
          ring

lemma one_sub_sq_pow_le_exp (r : ℝ) (_ : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    (Real.sqrt (1 - r ^ 2)) ^ m ≤ Real.exp (-((m : ℝ) * r ^ 2 / 2)) := by
  have hsq : ((Real.sqrt (1 - r ^ 2)) ^ m) ^ 2 ≤ (Real.exp (-((m : ℝ) * r ^ 2 / 2))) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by nlinarith)]
    rw [← Real.exp_nat_mul]
    have hexp : 1 - r ^ 2 ≤ Real.exp (-r ^ 2) := by
      linarith [Real.add_one_le_exp (-r ^ 2)]
    have hpow := pow_le_pow_left₀ (by nlinarith) hexp m
    refine hpow.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp hsq

lemma one_sub_sq_pow_le_const (r r0 : ℝ) (hr0 : 0 ≤ r0) (_hr1 : r ≤ 1) (hr0_le : r0 ≤ r) (m : ℕ) :
    (Real.sqrt (1 - r ^ 2)) ^ m ≤ (Real.sqrt (1 - r0 ^ 2)) ^ m := by
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  have : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr0 hr0_le 2
  linarith

lemma nat_add_one_le_three_halves_pow (k : ℕ) (hk : 2 ≤ k) :
    (k + 1 : ℝ) ≤ (4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : (4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ k * ((3 : ℝ) / 2) =
        (4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ (k + 1) := by
      rw [pow_succ']
      ring
    have h1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (k + 1 : ℝ) * (3 / 2 : ℝ) := by
      push_cast
      nlinarith
    calc
      ((k + 1 : ℕ) + 1 : ℝ) ≤ (k + 1 : ℝ) * (3 / 2 : ℝ) := by push_cast; linarith
      _ ≤ ((4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ k) * (3 / 2 : ℝ) := by
          gcongr
      _ = (4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ (k + 1) := by rw [hpow]

lemma exp_neg_twenty_nine_halves_le :
    Real.exp (-((29 : ℝ) / 2)) ≤ (1 : ℝ) / 1000 := by
  have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h14 : ((27 : ℝ) / 10) ^ 14 ≤ Real.exp 14 := by
    have h := pow_le_pow_left₀ (by norm_num) he 14
    refine h.trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have hbig : (1000 : ℝ) ≤ Real.exp ((29 : ℝ) / 2) := by
    have hpow : (1000 : ℝ) ≤ ((27 : ℝ) / 10) ^ 14 := by norm_num
    have hexp : Real.exp 14 ≤ Real.exp ((29 : ℝ) / 2) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hbig

lemma tail_7B_poly_exp_le (n : ℕ) (hn : 169 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (n / 5 + 1) ≤ (1 : ℝ) / 10000 := by
  have hbase : ∀ q : ℕ, ((169 + 5 * q + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (34 + q) ≤ (1 : ℝ) / 10000 := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      have hstep : ((169 + 5 * (q + 1) + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5) ≤
          ((169 + 5 * q + 5 : ℕ) : ℝ) := by
        push_cast
        linarith
      calc
        ((169 + 5 * (q + 1) + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (34 + (q + 1))
            = (((169 + 5 * (q + 1) + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5)) * ((2 : ℝ) / 5) ^ (34 + q) := by
              rw [show 34 + (q + 1) = (34 + q) + 1 by omega, pow_succ']
              ring
        _ ≤ ((169 + 5 * q + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (34 + q) := by
              gcongr
        _ ≤ (1 : ℝ) / 10000 := ih
  set q := (n - 169) / 5
  have hq_range : 169 + 5 * q ≤ n ∧ n ≤ 169 + 5 * q + 4 := by omega
  have hdiv : 34 + q ≤ n / 5 + 1 := by omega
  have hpow : ((2 : ℝ) / 5) ^ (n / 5 + 1) ≤ ((2 : ℝ) / 5) ^ (34 + q) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((169 + 5 * q + 5 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 169 + 5 * q + 5 by omega)
  calc
    ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (n / 5 + 1)
        ≤ ((169 + 5 * q + 5 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (34 + q) := by
          gcongr
    _ ≤ (1 : ℝ) / 10000 := hbase q

lemma regime_7B_bound {n : ℕ} (hn : 169 ≤ n) (u : ℂ) (δ : Fin n → ℂ)
    (hsum : ∑ j : Fin n, δ j = 0)
    (hu0 : u ≠ 0) (hu_re : ‖u‖ ^ 2 ≤ u.re)
    (hr_lt : ‖u‖ < (4 : ℝ) / 5)
    (τ : ℝ) (hτ_pos : 0 < τ) (hτ2 : τ ^ 2 ≤ (15 : ℝ) / 985)
    (hS : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2)
    (hdr : (29 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ‖u‖ ^ 2) :
    (1 : ℝ) < ‖((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))‖ := by
  set d : ℕ := n + 1
  set r : ℝ := ‖u‖
  set S : ℝ := ∑ j : Fin n, ‖δ j‖ ^ 2
  have hr_pos : 0 < r := norm_pos_iff.mpr hu0
  have hn1 : 1 ≤ n := by omega
  have hr1 : r ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1u_sq : ‖1 - u‖ ^ 2 ≤ 1 - r ^ 2 := by
    have h := norm_one_sub_mul_sq u 1
    rw [Complex.ofReal_one, mul_one, one_pow, mul_one] at h
    dsimp [r]
    linarith
  have h1u_le : ‖1 - u‖ ≤ Real.sqrt (1 - r ^ 2) := Real.le_sqrt_of_sq_le h1u_sq
  set v : ℂ := ((d : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))
  suffices hlt : r < ‖u * v‖ by
    rw [norm_mul] at hlt
    have hlt' : r * 1 < r * ‖v‖ := by simpa [r] using hlt
    exact lt_of_mul_lt_mul_left hlt' hr_pos.le
  have huv : u * v = (1 - (1 - u) ^ d) +
      ∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u)) := by
    dsimp [v, d]
    rw [integral_prod_one_sub_eq hn1 u hu0 δ hsum, mul_add, mul_div_cancel₀ _ hu0, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [huv]
  have hmain_lo : (999 : ℝ) / 1000 ≤ ‖1 - (1 - u) ^ d‖ := by
    have htri : 1 - ‖(1 - u) ^ d‖ ≤ ‖(1 : ℂ) - (1 - u) ^ d‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((1 - u) ^ d)
      rw [norm_one] at h
      exact h
    have hpow : ‖(1 - u) ^ d‖ ≤ Real.exp (-((d : ℝ) * r ^ 2 / 2)) := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1u_le d).trans
        (one_sub_sq_pow_le_exp r hr_pos.le hr1 d)
    have hexp_le : Real.exp (-((d : ℝ) * r ^ 2 / 2)) ≤ (1 : ℝ) / 1000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_twenty_nine_halves_le
    linarith
  set k1 : ℕ := n / 5
  have hk1_ge : 33 ≤ k1 := by omega
  have hk1_lt : k1 < n := by omega
  have herr_sum :
      ‖∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
        (19 : ℝ) / 100 := by
    have hsplit : Finset.Icc 2 n = Finset.Icc 2 k1 ∪ Finset.Icc (k1 + 1) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 2 k1) (Finset.Icc (k1 + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk_l hk_r
      rw [Finset.mem_Icc] at hk_l hk_r
      omega
    have hnorm_sum :
        ‖∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
          ∑ k ∈ Finset.Icc 2 k1,
              ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ +
            ∑ k ∈ Finset.Icc (k1 + 1) n,
              ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ := by
      calc
        ‖∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖
            ≤ ∑ k ∈ Finset.Icc 2 n,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ :=
              norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 2 k1,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ +
              ∑ k ∈ Finset.Icc (k1 + 1) n,
                ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ := by
              rw [hsplit, Finset.sum_union hdisj]
    have he_exp : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
    have hfront :
        ∑ k ∈ Finset.Icc 2 k1,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
          (18 : ℝ) / 100 := by
      set q0 : ℝ := (1 : ℝ) / 16
      set q2 : ℝ := (9 : ℝ) / 50
      have hterm_front : ∀ k ∈ Finset.Icc 2 k1,
          ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
            2 * q0 ^ k + (4 : ℝ) / 3 * ((27 : ℝ) / 100) ^ k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by omega
        have hkd : k ≤ d := by omega
        have hk_pos : (0 : ℝ) < k := by positivity
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [part1_identity n k u hn1 hk1 hkn hu0, norm_mul, norm_inv, norm_mul,
          Complex.norm_natCast, norm_pow]
        have hek := norm_elemSymm_le hk1 hkn δ hsum
        dsimp [S] at hS
        rw [hS] at hek
        have hS_factor :
            Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) / r =
              Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) := by
          have h1 : Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ) =
              (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) * r ^ 2 := by ring
          rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hr_pos.le]
          field_simp [hr_pos.ne']
        have hratio :
            ‖elemSymm k δ‖ * ((Nat.choose n k : ℝ) * r ^ k)⁻¹ ≤
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) := by
          have hch_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn
          calc
            ‖elemSymm k δ‖ * ((Nat.choose n k : ℝ) * r ^ k)⁻¹
                ≤ (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ))) ^ k *
                    ((Nat.choose n k : ℝ) * r ^ k)⁻¹ := by
                  gcongr
            _ = (Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) / r) ^ k /
                  (Nat.choose n k : ℝ) := by
                  rw [div_pow, inv_eq_one_div, mul_one_div, div_div, mul_comm (Nat.choose n k : ℝ) (r ^ k)]
            _ = (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) := by
                  rw [hS_factor]
        have htail_norm :
            ‖1 - ∑ m ∈ Finset.range (k + 1),
                (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ ≤
              1 + ∑ m ∈ Finset.range (k + 1),
                (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
          calc
            ‖1 - ∑ m ∈ Finset.range (k + 1),
                (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖
                ≤ ‖(1 : ℂ)‖ + ‖∑ m ∈ Finset.range (k + 1),
                    (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ := norm_sub_le _ _
            _ ≤ 1 + ∑ m ∈ Finset.range (k + 1),
                    ‖(Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖ := by
                  rw [norm_one]
                  gcongr
                  exact norm_sum_le _ _
            _ ≤ 1 + ∑ m ∈ Finset.range (k + 1),
                    (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by
                  gcongr with m _
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1u_le _)
                    (by positivity)
        have hch_lo : (((4 : ℝ) / 5) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ (Nat.choose n k : ℝ) := by
          apply choose_ge_mul_pow_div_factorial n k ((4 : ℝ) / 5) (by norm_num)
          intro i hi
          have hi' : i ≤ n := by omega
          have hi_le : 5 * i ≤ n := by omega
          have h1 : 4 * (n : ℝ) ≤ 5 * ((n - i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 4 * n ≤ 5 * (n - i))
          linarith
        have hch_lo_pos : 0 < (((4 : ℝ) / 5) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) := by positivity
        have hpref :
            (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ) ≤
              (Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k := by
          have h1 := div_le_div_of_nonneg_left
            (pow_nonneg (Real.sqrt_nonneg (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) k) hch_lo_pos hch_lo
          refine h1.trans_eq ?_
          rw [div_div_eq_mul_div, mul_comm _ (Nat.factorial k : ℝ)]
        have hterm1 :
            (Nat.factorial k : ℝ) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                (((4 : ℝ) / 5) * (n : ℝ)) ^ k ≤ 2 * q0 ^ k := by
          have hfac := factorial_le_two_mul_half_pow k hk1
          have hmul1 :
              (Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k ≤
              2 * (((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                ((4 : ℝ) / 5 * (n : ℝ))) ^ k := by
            calc
              (Nat.factorial k : ℝ) *
                  (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                    (((4 : ℝ) / 5) * (n : ℝ)) ^ k
                  ≤ (2 * ((k : ℝ) / 2) ^ k) *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                        (((4 : ℝ) / 5) * (n : ℝ)) ^ k := by
                      gcongr
              _ = 2 * (((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                    ((4 : ℝ) / 5 * (n : ℝ))) ^ k := by
                      rw [mul_div_assoc, mul_assoc, ← div_pow, ← mul_pow]
                      congr 2
                      ring
          have hbase_le :
              ((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                ((4 : ℝ) / 5 * (n : ℝ)) ≤ q0 := by
            have hsq :
                (((k : ℝ) / 2) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                  ((4 : ℝ) / 5 * (n : ℝ))) ^ 2 ≤ q0 ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
              have hk_le_n5 : (k : ℝ) ≤ (n : ℝ) / 5 := by
                have : 5 * k ≤ n := by omega
                have : (5 : ℝ) * k ≤ n := by exact_mod_cast this
                linarith
              have heq_s :
                  ((k : ℝ) / 2) ^ 2 * (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) /
                    ((4 : ℝ) / 5 * (n : ℝ)) ^ 2 =
                  (25 : ℝ) / 64 * (Real.exp 1 * τ ^ 2) * ((k : ℝ) / (n : ℝ)) := by
                field_simp [hn_pos.ne', hk_pos.ne']
                ring
              rw [heq_s]
              have hkn_le : (k : ℝ) / (n : ℝ) ≤ 1 / 5 := (div_le_iff₀ hn_pos).mpr (by linarith)
              calc
                (25 : ℝ) / 64 * (Real.exp 1 * τ ^ 2) * ((k : ℝ) / (n : ℝ))
                    ≤ (25 : ℝ) / 64 * ((272 / 100) * (15 / 985)) * (1 / 5) := by
                      gcongr
                _ ≤ q0 ^ 2 := by dsimp [q0]; norm_num
            exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
          exact hmul1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hbase_le k) (by norm_num))
        have hterm2 :
            ((Nat.factorial k : ℝ) *
              (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
              ∑ m ∈ Finset.range (k + 1),
                (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤
              (4 : ℝ) / 3 * ((27 : ℝ) / 100) ^ k := by
          set x : ℝ := (d : ℝ) * r ^ 2 / 2
          have hx : 0 ≤ x := by positivity
          have hm_bound : ∀ m ∈ Finset.range (k + 1),
              ((Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                ((Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) ≤
                q2 ^ k := by
            intro m hm
            rw [Finset.mem_range] at hm
            have hmk : m ≤ k := by omega
            have h5dm : (4 : ℝ) / 5 * (d : ℝ) ≤ ((d - m : ℕ) : ℝ) := by
              have hnat : 4 * d ≤ 5 * (d - m) := by omega
              have hnat' : (4 * d : ℝ) ≤ 5 * ((d - m : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            have hpow_exp : (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤ Real.exp (-((4 / 5 : ℝ) * x)) := by
              refine (one_sub_sq_pow_le_exp r hr_pos.le hr1 (d - m)).trans ?_
              apply Real.exp_le_exp.mpr
              dsimp [x]
              have hmr : ((d - m : ℕ) : ℝ) * r ^ 2 / 2 ≥ (4 / 5 : ℝ) * ((d : ℝ) * r ^ 2 / 2) := by
                have := mul_le_mul_of_nonneg_right h5dm (sq_nonneg r)
                linarith
              linarith
            have hdr_eq : (d : ℝ) * r = Real.sqrt (d : ℝ) * Real.sqrt (2 * x) := by
              have h2x : 2 * x = (d : ℝ) * r ^ 2 := by dsimp [x]; ring
              rw [h2x, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hr_pos.le, ← mul_assoc,
                Real.mul_self_sqrt hd_pos.le]
            have hch_d : (Nat.choose d m : ℝ) * r ^ m ≤
                (Real.sqrt (d : ℝ)) ^ m * (Real.sqrt (2 * x)) ^ m / (Nat.factorial m : ℝ) := by
              have h1 := choose_le_pow_div_factorial d m
              calc
                (Nat.choose d m : ℝ) * r ^ m
                    ≤ ((d : ℝ) ^ m / (Nat.factorial m : ℝ)) * r ^ m :=
                      mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le m)
                _ = ((d : ℝ) * r) ^ m / (Nat.factorial m : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]
                _ = (Real.sqrt (d : ℝ)) ^ m * (Real.sqrt (2 * x)) ^ m / (Nat.factorial m : ℝ) := by
                      rw [hdr_eq, mul_pow]
            have hx_exp := two_mul_x_sqrt_pow_mul_exp_neg m x hx
            have hdm_prod :
                (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) ≤
                  (Real.sqrt (d : ℝ)) ^ m *
                    (Real.sqrt (5 * (m : ℝ) / (4 * Real.exp 1))) ^ m / (Nat.factorial m : ℝ) := by
              calc
                (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)
                    ≤ ((Real.sqrt (d : ℝ)) ^ m * (Real.sqrt (2 * x)) ^ m / (Nat.factorial m : ℝ)) *
                        Real.exp (-((4 / 5 : ℝ) * x)) := by gcongr
                _ = (Real.sqrt (d : ℝ)) ^ m *
                      ((Real.sqrt (2 * x)) ^ m * Real.exp (-((4 / 5 : ℝ) * x))) / (Nat.factorial m : ℝ) := by
                      ring
                _ ≤ (Real.sqrt (d : ℝ)) ^ m *
                      (Real.sqrt (5 * (m : ℝ) / (4 * Real.exp 1))) ^ m / (Nat.factorial m : ℝ) := by
                      gcongr
            have hsqrt_mk : (Real.sqrt (5 * (m : ℝ) / (4 * Real.exp 1))) ^ m ≤
                (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m := by
              apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
              apply Real.sqrt_le_sqrt
              gcongr
            have hfac_km := factorial_div_factorial_le_pow k m hmk
            have hk_split : k = (k - m) + m := by omega
            have hn_sqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            have hsqrt_k_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
            have hpow_alg :
                ((Real.sqrt (k : ℝ)) ^ 2) ^ (k - m) *
                  (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m *
                    (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k *
                      (Real.sqrt (d : ℝ)) ^ m / (((4 : ℝ) / 5) * (n : ℝ)) ^ k =
                ((5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5)) ^ (k - m) *
                  ((5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ)))) ^ m *
                    ((Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ (k - m)) := by
              -- Direct power-splitting with k = (k - m) + m:
              have hA : Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1)) *
                  Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) * Real.sqrt (d : ℝ) =
                  Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) * τ * (n : ℝ) := by
                have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
                have hs1 :
                    (5 * (k : ℝ) / (4 * Real.exp 1)) * (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) * (d : ℝ) =
                      (5 / 4 * ((d : ℝ) / (n : ℝ))) * τ ^ 2 * (n : ℝ) ^ 2 := by
                  field_simp [he0, hk_pos.ne', hn_pos.ne']
                rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hs1]
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                  Real.sqrt_sq hτ_pos.le, Real.sqrt_sq hn_pos.le]
              have hB : (Real.sqrt (k : ℝ)) ^ 2 * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) =
                  Real.sqrt (Real.exp 1 / 5) * τ * (n : ℝ) * Real.sqrt (5 * (k : ℝ) / (n : ℝ)) := by
                have hsk : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := hsqrt_k_sq
                rw [hsk]
                have hsq2 :
                    ((k : ℝ) * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ 2 =
                      (Real.sqrt (Real.exp 1 / 5) * τ * (n : ℝ) * Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
                    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
                  field_simp [hk_pos.ne', hn_pos.ne']
                exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
              have hsplit_pow : ∀ Z : ℝ, Z ^ k = Z ^ (k - m) * Z ^ m := by
                intro Z
                conv_lhs => rw [hk_split, pow_add]
              calc
                ((Real.sqrt (k : ℝ)) ^ 2) ^ (k - m) *
                    (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k *
                        (Real.sqrt (d : ℝ)) ^ m / (((4 : ℝ) / 5) * (n : ℝ)) ^ k
                    = (((Real.sqrt (k : ℝ)) ^ 2 * Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ (k - m) *
                        (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1)) *
                          Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ)) * Real.sqrt (d : ℝ)) ^ m) /
                        ((((4 : ℝ) / 5) * (n : ℝ)) ^ (k - m) * (((4 : ℝ) / 5) * (n : ℝ)) ^ m) := by
                        rw [hsplit_pow (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))),
                          hsplit_pow (((4 : ℝ) / 5) * (n : ℝ)), mul_pow, mul_pow, mul_pow, mul_pow]
                        ring
                _ = ((Real.sqrt (Real.exp 1 / 5) * τ * (n : ℝ) * Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ (k - m) *
                        (Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) * τ * (n : ℝ)) ^ m) /
                        ((((4 : ℝ) / 5) * (n : ℝ)) ^ (k - m) * (((4 : ℝ) / 5) * (n : ℝ)) ^ m) := by
                        rw [hA, hB]
                _ = ((Real.sqrt (Real.exp 1 / 5) * τ * (n : ℝ) * Real.sqrt (5 * (k : ℝ) / (n : ℝ))) /
                        (((4 : ℝ) / 5) * (n : ℝ))) ^ (k - m) *
                      ((Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) * τ * (n : ℝ)) /
                        (((4 : ℝ) / 5) * (n : ℝ))) ^ m := by
                        rw [div_pow, div_pow, div_mul_div_comm]
                        ring
                _ = ((5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5)) ^ (k - m) *
                      ((5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ)))) ^ m *
                        ((Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ (k - m)) := by
                        have hsub1 :
                            (Real.sqrt (Real.exp 1 / 5) * τ * (n : ℝ) * Real.sqrt (5 * (k : ℝ) / (n : ℝ))) /
                              (((4 : ℝ) / 5) * (n : ℝ)) =
                            ((5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5)) * Real.sqrt (5 * (k : ℝ) / (n : ℝ)) := by
                          field_simp [hn_pos.ne']
                        have hsub2 :
                            (Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) * τ * (n : ℝ)) /
                              (((4 : ℝ) / 5) * (n : ℝ)) =
                            (5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) := by
                          field_simp [hn_pos.ne']
                        rw [hsub1, hsub2, mul_pow]
                        ring
            have hk_le_n5 : 5 * (k : ℝ) / (n : ℝ) ≤ 1 := by
              rw [div_le_one hn_pos]
              exact_mod_cast (show 5 * k ≤ n by omega)
            have hsqrt_k5 : (Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ (k - m) ≤ 1 :=
              pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hk_le_n5)
            have hq_exp : (5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5) ≤ q2 := by
              have hsq : ((5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5)) ^ 2 ≤ q2 ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
                calc
                  ((5 : ℝ) / 4) ^ 2 * τ ^ 2 * (Real.exp 1 / 5)
                      ≤ ((5 : ℝ) / 4) ^ 2 * (15 / 985) * ((272 / 100) / 5) := by gcongr
                  _ ≤ q2 ^ 2 := by dsimp [q2]; norm_num
              exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
            have hq_dn : (5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ))) ≤ q2 := by
              have hsq : ((5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ)))) ^ 2 ≤ q2 ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
                have hdn_le : (d : ℝ) / (n : ℝ) ≤ (170 : ℝ) / 169 := by
                  rw [div_le_div_iff₀ hn_pos (by norm_num)]
                  have : (169 : ℝ) ≤ n := by exact_mod_cast hn
                  dsimp [d]
                  push_cast
                  linarith
                calc
                  ((5 : ℝ) / 4) ^ 2 * τ ^ 2 * (5 / 4 * ((d : ℝ) / (n : ℝ)))
                      ≤ ((5 : ℝ) / 4) ^ 2 * (15 / 985) * (5 / 4 * ((170 : ℝ) / 169)) := by gcongr
                  _ ≤ q2 ^ 2 := by dsimp [q2]; norm_num
              exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
            calc
              ((Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                ((Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m))
                  ≤ ((Nat.factorial k : ℝ) *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                        (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                      ((Real.sqrt (d : ℝ)) ^ m *
                        (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m / (Nat.factorial m : ℝ)) := by
                      gcongr
                      exact hdm_prod.trans (by gcongr)
              _ = ((Nat.factorial k : ℝ) / (Nat.factorial m : ℝ)) *
                    (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k *
                        (Real.sqrt (d : ℝ)) ^ m / (((4 : ℝ) / 5) * (n : ℝ)) ^ k := by ring
              _ ≤ ((k : ℝ) ^ (k - m)) *
                    (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k *
                        (Real.sqrt (d : ℝ)) ^ m / (((4 : ℝ) / 5) * (n : ℝ)) ^ k := by gcongr
              _ = ((Real.sqrt (k : ℝ)) ^ 2) ^ (k - m) *
                    (Real.sqrt (5 * (k : ℝ) / (4 * Real.exp 1))) ^ m *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k *
                        (Real.sqrt (d : ℝ)) ^ m / (((4 : ℝ) / 5) * (n : ℝ)) ^ k := by
                      rw [hsqrt_k_sq]
              _ = ((5 : ℝ) / 4 * τ * Real.sqrt (Real.exp 1 / 5)) ^ (k - m) *
                    ((5 : ℝ) / 4 * τ * Real.sqrt (5 / 4 * ((d : ℝ) / (n : ℝ)))) ^ m *
                      ((Real.sqrt (5 * (k : ℝ) / (n : ℝ))) ^ (k - m)) := hpow_alg
              _ ≤ q2 ^ (k - m) * q2 ^ m * 1 := by
                    gcongr
              _ = q2 ^ k := by rw [mul_one, ← pow_add, ← hk_split]
          calc
            ((Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                ∑ m ∈ Finset.range (k + 1),
                  (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)
                = ∑ m ∈ Finset.range (k + 1),
                    ((Nat.factorial k : ℝ) *
                      (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                        (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                      ((Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) := by
                    rw [Finset.mul_sum]
            _ ≤ ∑ _ ∈ Finset.range (k + 1), q2 ^ k := Finset.sum_le_sum hm_bound
            _ = (k + 1 : ℝ) * q2 ^ k := by simp
            _ ≤ ((4 : ℝ) / 3 * ((3 : ℝ) / 2) ^ k) * q2 ^ k :=
                  mul_le_mul_of_nonneg_right (nat_add_one_le_three_halves_pow k hk.1) (by positivity)
            _ = (4 : ℝ) / 3 * ((27 : ℝ) / 100) ^ k := by
                  rw [mul_assoc, ← mul_pow]
                  congr 2
                  dsimp [q2]
                  norm_num
        calc
          ‖elemSymm k δ‖ *
              (((Nat.choose n k : ℝ) * r ^ k)⁻¹ *
                ‖1 - ∑ m ∈ Finset.range (k + 1),
                  (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m)‖)
              ≤ ((Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k / (Nat.choose n k : ℝ)) *
                  (1 + ∑ m ∈ Finset.range (k + 1),
                    (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) := by
                  rw [← mul_assoc]
                  exact mul_le_mul hratio htail_norm (norm_nonneg _) (by positivity)
          _ ≤ ((Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                (1 + ∑ m ∈ Finset.range (k + 1),
                  (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m)) := by
                  gcongr
          _ = ((Nat.factorial k : ℝ) *
                (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                  (((4 : ℝ) / 5) * (n : ℝ)) ^ k) +
                ((Nat.factorial k : ℝ) *
                  (Real.sqrt (Real.exp 1 * (n : ℝ) * τ ^ 2 / (k : ℝ))) ^ k /
                    (((4 : ℝ) / 5) * (n : ℝ)) ^ k) *
                  ∑ m ∈ Finset.range (k + 1),
                    (Nat.choose d m : ℝ) * r ^ m * (Real.sqrt (1 - r ^ 2)) ^ (d - m) := by ring
          _ ≤ 2 * q0 ^ k + (4 : ℝ) / 3 * ((27 : ℝ) / 100) ^ k := add_le_add hterm1 hterm2
      calc
        ∑ k ∈ Finset.Icc 2 k1,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖
            ≤ ∑ k ∈ Finset.Icc 2 k1, (2 * q0 ^ k + (4 : ℝ) / 3 * ((27 : ℝ) / 100) ^ k) :=
              Finset.sum_le_sum hterm_front
        _ = 2 * ∑ k ∈ Finset.Icc 2 k1, q0 ^ k +
              (4 : ℝ) / 3 * ∑ k ∈ Finset.Icc 2 k1, ((27 : ℝ) / 100) ^ k := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (q0 ^ 2 / (1 - q0)) +
              (4 : ℝ) / 3 * (((27 : ℝ) / 100) ^ 2 / (1 - (27 : ℝ) / 100)) := by
              gcongr
              · exact sum_geom_Icc_le q0 (by dsimp [q0]; norm_num) (by dsimp [q0]; norm_num) 2 k1
              · exact sum_geom_Icc_le ((27 : ℝ) / 100) (by norm_num) (by norm_num) 2 k1
        _ ≤ (18 : ℝ) / 100 := by dsimp [q0]; norm_num
    have hback :
        ∑ k ∈ Finset.Icc (k1 + 1) n,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
          (1 : ℝ) / 100 := by
      have hterm_back : ∀ k ∈ Finset.Icc (k1 + 1) n,
          ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
            (2 * (d : ℝ)) * ((2 : ℝ) / 5) ^ k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := hk.2
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hek := norm_elemSymm_le hk1 hkn δ hsum
        dsimp [S] at hS
        rw [hS] at hek
        have hbase : Real.sqrt (Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)) ≤ (2 : ℝ) / 5 := by
          have hsq : Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ) ≤ ((2 : ℝ) / 5) ^ 2 := by
            have hk_ge : (n : ℝ) / 5 ≤ (k : ℝ) := by
              have : n < 5 * k := by omega
              have : (n : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 5 * k)
              linarith
            have hk_pos : (0 : ℝ) < k := by positivity
            have hnk_le : (n : ℝ) / (k : ℝ) ≤ 5 := (div_le_iff₀ hk_pos).mpr (by linarith)
            have hr2 : r ^ 2 ≤ ((4 : ℝ) / 5) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_lt.le 2
            calc
              Real.exp 1 * ((n : ℝ) * τ ^ 2 * r ^ 2) / (k : ℝ)
                  = Real.exp 1 * ((n : ℝ) / (k : ℝ)) * τ ^ 2 * r ^ 2 := by ring
              _ ≤ (272 / 100) * 5 * (15 / 985) * ((4 : ℝ) / 5) ^ 2 := by gcongr
              _ ≤ ((2 : ℝ) / 5) ^ 2 := by norm_num
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
        have hek2 : ‖elemSymm k δ‖ ≤ ((2 : ℝ) / 5) ^ k :=
          hek.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase k)
        have hibp := part2_ibp_bound n k u hn1 hk1 hkn hu_re
        have hden : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - k + 1 by omega)
        have hibp2 : ‖u * (((d : ℕ) : ℂ) * J n k u)‖ ≤ 2 * (d : ℝ) := by
          refine hibp.trans ?_
          exact div_le_self (by positivity) hden
        exact mul_le_mul hek2 hibp2 (norm_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
      calc
        ∑ k ∈ Finset.Icc (k1 + 1) n,
            ‖(-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖
            ≤ ∑ k ∈ Finset.Icc (k1 + 1) n, (2 * (d : ℝ)) * ((2 : ℝ) / 5) ^ k :=
              Finset.sum_le_sum hterm_back
        _ = (2 * (d : ℝ)) * ∑ k ∈ Finset.Icc (k1 + 1) n, ((2 : ℝ) / 5) ^ k := by
              rw [← Finset.mul_sum]
        _ ≤ (2 * (d : ℝ)) * (((2 : ℝ) / 5) ^ (k1 + 1) / (1 - (2 : ℝ) / 5)) := by
              gcongr
              exact sum_geom_Icc_le ((2 : ℝ) / 5) (by norm_num) (by norm_num) (k1 + 1) n
        _ = (10 : ℝ) / 3 * (((n + 1 : ℕ) : ℝ) * ((2 : ℝ) / 5) ^ (n / 5 + 1)) := by
              dsimp [d, k1]
              ring
        _ ≤ (10 : ℝ) / 3 * ((1 : ℝ) / 10000) := by
              gcongr
              exact tail_7B_poly_exp_le n hn
        _ ≤ (1 : ℝ) / 100 := by norm_num
    linarith
  have htri :
      ‖1 - (1 - u) ^ d‖ -
          ‖∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ ≤
        ‖(1 - (1 - u) ^ d) +
          ∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))‖ := by
    have h := norm_sub_norm_le (1 - (1 - u) ^ d)
      (-(∑ k ∈ Finset.Icc 2 n, (-1 : ℂ) ^ k * elemSymm k δ * (u * (((d : ℕ) : ℂ) * J n k u))))
    rw [sub_neg_eq_add, norm_neg] at h
    exact h
  linarith


end DualsmaleCoherenceProof
