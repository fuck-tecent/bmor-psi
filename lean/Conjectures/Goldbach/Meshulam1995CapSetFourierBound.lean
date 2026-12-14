import Mathlib

namespace Meshulam1995

open scoped BigOperators

private noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega3_sq : omega3 ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  rw [sq]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [omega3, Complex.mul_im]
    ring

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, omega3_sq]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re, Complex.one_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [omega3, Complex.mul_im, Complex.one_im]
    ring

private lemma omega3_sum : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]
  apply Complex.ext
  · simp only [omega3, Complex.add_re, Complex.one_re, Complex.zero_re]; ring
  · simp only [omega3, Complex.add_im, Complex.one_im, Complex.zero_im]; ring

private lemma omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  rw [omega3_sq]
  apply Complex.ext <;> simp [omega3]

private lemma omega3_norm : ‖omega3‖ = 1 := by
  have hns : Complex.normSq omega3 = 1 := by
    simp only [omega3, Complex.normSq_mk]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [Complex.norm_def, hns, Real.sqrt_one]

private noncomputable def chi (t : ZMod 3) : ℂ := omega3 ^ t.val

private lemma zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  decide +revert

private lemma chi_zero : chi 0 = 1 := by
  simp [chi]

private lemma chi_one : chi 1 = omega3 := by
  have hval : (1 : ZMod 3).val = 1 := rfl
  simp only [chi, hval, pow_one]

private lemma chi_two : chi 2 = omega3 ^ 2 := by
  have hval : (2 : ZMod 3).val = 2 := by rfl
  simp only [chi, hval]

private lemma chi_add (a b : ZMod 3) : chi (a + b) = chi a * chi b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp [chi_zero]
  · simp [chi_zero, chi_one]
  · simp [chi_zero, chi_two]
  · simp [chi_zero, chi_one]
  · have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    rw [h11, chi_two, chi_one]; ring
  · have h12 : (1 : ZMod 3) + 2 = 0 := by decide
    rw [h12, chi_zero, chi_one, chi_two]; linear_combination -omega3_cube
  · simp [chi_zero, chi_two]
  · have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    rw [h21, chi_zero, chi_one, chi_two]; linear_combination -omega3_cube
  · have h22 : (2 : ZMod 3) + 2 = 1 := by decide
    rw [h22, chi_one, chi_two]
    calc omega3 = omega3 * 1 := (mul_one _).symm
      _ = omega3 * omega3 ^ 3 := by rw [omega3_cube]
      _ = omega3 ^ 2 * omega3 ^ 2 := by ring

private lemma chi_neg (t : ZMod 3) : chi (-t) = starRingEnd ℂ (chi t) := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · simp [chi_zero]
  · have hn1 : -(1 : ZMod 3) = 2 := by decide
    rw [hn1, chi_two, chi_one, omega3_conj]
  · have hn2 : -(2 : ZMod 3) = 1 := by decide
    rw [hn2, chi_one, chi_two, map_pow, omega3_conj]
    calc omega3 = omega3 * 1 := (mul_one _).symm
      _ = omega3 * omega3 ^ 3 := by rw [omega3_cube]
      _ = (omega3 ^ 2) ^ 2 := by ring

private lemma chi_norm (t : ZMod 3) : ‖chi t‖ = 1 := by
  simp [chi, norm_pow, omega3_norm]

private lemma chi_ne_one {t : ZMod 3} (ht : t ≠ 0) : chi t ≠ 1 := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · exact absurd rfl ht
  · intro h
    have hre := congrArg Complex.re h
    rw [chi_one] at hre
    simp only [omega3, Complex.one_re] at hre
    linarith
  · intro h
    have hre := congrArg Complex.re h
    rw [chi_two, omega3_sq] at hre
    simp only [Complex.one_re] at hre
    linarith

private lemma chi_sum_univ : chi 0 + chi 1 + chi 2 = 0 := by
  change omega3 ^ 0 + omega3 ^ 1 + omega3 ^ 2 = 0
  rw [pow_zero, pow_one]
  exact omega3_sum

private def dot {m : ℕ} (r x : Fin m → ZMod 3) : ZMod 3 :=
  ∑ i : Fin m, r i * x i

private lemma dot_add_right {m : ℕ} (r x y : Fin m → ZMod 3) :
    dot r (x + y) = dot r x + dot r y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_add_left {m : ℕ} (r s x : Fin m → ZMod 3) :
    dot (r + s) x = dot r x + dot s x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_neg_right {m : ℕ} (r x : Fin m → ZMod 3) :
    dot r (-x) = -dot r x := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dot_zero_left {m : ℕ} (x : Fin m → ZMod 3) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {m : ℕ} (r : Fin m → ZMod 3) : dot r 0 = 0 := by
  simp [dot]

private lemma sum_chi_dot {m : ℕ} (x : Fin m → ZMod 3) :
    ∑ r : Fin m → ZMod 3, chi (dot r x) = if x = 0 then (3 : ℂ) ^ m else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, dot_zero_right, chi_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i0 : Fin m, x i0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    rcases hex with ⟨i0, hi0⟩
    let e0 : Fin m → ZMod 3 := Pi.single i0 1
    have hdot_e0 : dot e0 x = x i0 := by
      simp [dot, e0, Pi.single_apply]
    have hshift : ∑ r : Fin m → ZMod 3, chi (dot r x) =
        ∑ r : Fin m → ZMod 3, chi (dot (r + e0) x) := by
      exact (Equiv.sum_comp (Equiv.addRight e0) (fun r => chi (dot r x))).symm
    have hmul : ∑ r : Fin m → ZMod 3, chi (dot (r + e0) x) =
        chi (x i0) * ∑ r : Fin m → ZMod 3, chi (dot r x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dot_add_left, hdot_e0, chi_add, mul_comm]
    have heq : (1 - chi (x i0)) * ∑ r : Fin m → ZMod 3, chi (dot r x) = 0 := by
      linear_combination hshift + hmul
    have hne : 1 - chi (x i0) ≠ 0 := sub_ne_zero.mpr (chi_ne_one hi0).symm
    exact (mul_eq_zero.mp heq).resolve_left hne

private lemma nat_quad_le_two_mul_pow3 (n : ℕ) : n * (n + 1) ≤ 2 * 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 * (k + 1) ≤ 2 * 3 ^ (k + 1) := by
      have : k + 1 ≤ 3 ^ (k + 1) := by
        calc k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
          _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by norm_num) _
      exact Nat.mul_le_mul_left 2 this
    calc (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      _ ≤ 2 * 3 ^ (k + 1) + 2 * 3 ^ (k + 1) := Nat.add_le_add ih h2
      _ = 4 * 3 ^ (k + 1) := by ring
      _ ≤ 6 * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 * 3 ^ (k + 2) := by rw [pow_succ]; ring

private lemma meshulam_step (n : ℕ) (hn : 2 ≤ n)
    (ih : ∀ B : Finset (Fin n → ZMod 3),
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + z = y + y → x = y) →
      (B.card : ℝ) ≤ 2 * (3 : ℝ) ^ n / (n : ℝ)) :
    ∀ A : Finset (Fin (n + 1) → ZMod 3),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) →
      (A.card : ℝ) ≤ 2 * (3 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro A hcap
  by_contra hgt
  push_neg at hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_trans (by positivity) hgt
  have hA_lt_univ : A.card < 3 ^ (n + 1) := by
    have hle : A.card ≤ 3 ^ (n + 1) := by
      calc A.card ≤ Fintype.card (Fin (n + 1) → ZMod 3) := Finset.card_le_univ A
        _ = 3 ^ (n + 1) := by simp [Fintype.card_fun, ZMod.card]
    by_contra hnotlt
    have heq_card : A.card = Fintype.card (Fin (n + 1) → ZMod 3) := by
      have hcard : Fintype.card (Fin (n + 1) → ZMod 3) = 3 ^ (n + 1) := by
        simp [Fintype.card_fun, ZMod.card]
      omega
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A heq_card
    have hx : (0 : Fin (n + 1) → ZMod 3) ∈ A := by rw [hA_univ]; exact Finset.mem_univ _
    have hy : (fun _ : Fin (n + 1) => (1 : ZMod 3)) ∈ A := by rw [hA_univ]; exact Finset.mem_univ _
    have hz : (fun _ : Fin (n + 1) => (2 : ZMod 3)) ∈ A := by rw [hA_univ]; exact Finset.mem_univ _
    have h3ap : (0 : Fin (n + 1) → ZMod 3) + (fun _ => (2 : ZMod 3)) =
        (fun _ => (1 : ZMod 3)) + (fun _ => (1 : ZMod 3)) := by
      ext i; change (0 : ZMod 3) + 2 = 1 + 1; decide
    have hxy := hcap _ hx _ hy _ hz h3ap
    have h01 := congrFun hxy ⟨0, by omega⟩
    change (0 : ZMod 3) = 1 at h01
    exact absurd h01 (by decide)
  have h3_sub_A : (0 : ℝ) < (3 : ℝ) ^ (n + 1) - (A.card : ℝ) := by
    have : (A.card : ℝ) < (3 : ℝ) ^ (n + 1) := by exact_mod_cast hA_lt_univ
    linarith
  let fhat : (Fin (n + 1) → ZMod 3) → ℂ := fun r => ∑ x ∈ A, chi (dot r x)
  have hfhat0 : fhat 0 = (A.card : ℂ) := by
    simp [fhat, dot_zero_left, chi_zero]
  -- Parseval identity
  have hparseval : ∑ r : Fin (n + 1) → ZMod 3, ‖fhat r‖ ^ 2 = (3 : ℝ) ^ (n + 1) * (A.card : ℝ) := by
    have hC : ∑ r : Fin (n + 1) → ZMod 3, fhat r * starRingEnd ℂ (fhat r) =
        (3 : ℂ) ^ (n + 1) * (A.card : ℂ) := by
      have hexp : ∀ r, fhat r * starRingEnd ℂ (fhat r) =
          ∑ x ∈ A, ∑ y ∈ A, chi (dot r (x - y)) := by
        intro r
        dsimp only [fhat]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← chi_neg, ← dot_neg_right, ← chi_add, ← dot_add_right, sub_eq_add_neg]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : ∑ x ∈ A, ∑ r : Fin (n + 1) → ZMod 3, ∑ y ∈ A, chi (dot r (x - y)) =
          ∑ x ∈ A, ∑ y ∈ A, ∑ r : Fin (n + 1) → ZMod 3, chi (dot r (x - y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hswap]
      have hinner : ∀ x ∈ A, ∑ y ∈ A, ∑ r : Fin (n + 1) → ZMod 3, chi (dot r (x - y)) =
          (3 : ℂ) ^ (n + 1) := by
        intro x hx
        simp_rw [sum_chi_dot, sub_eq_zero]
        rw [Finset.sum_ite_eq A x (fun _ => (3 : ℂ) ^ (n + 1))]
        simp [hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hterm : ∀ r, (fhat r * starRingEnd ℂ (fhat r)).re = ‖fhat r‖ ^ 2 := by
      intro r
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre
    rw [hre]
    have hcast : ((3 : ℂ) ^ (n + 1) * (A.card : ℂ)) =
        (((3 : ℝ) ^ (n + 1) * (A.card : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  -- Cubic Fourier identity for 3-AP count
  have hcubic : ∑ r : Fin (n + 1) → ZMod 3, (fhat r) ^ 3 = (3 : ℂ) ^ (n + 1) * (A.card : ℂ) := by
    have hexp : ∀ r, (fhat r) ^ 3 = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, chi (dot r (x + y + z)) := by
      intro r
      dsimp only [fhat]
      rw [pow_three, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [dot_add_right, dot_add_right, chi_add, chi_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap1 : ∑ x ∈ A, ∑ r : Fin (n + 1) → ZMod 3, ∑ y ∈ A, ∑ z ∈ A, chi (dot r (x + y + z)) =
        ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ r : Fin (n + 1) → ZMod 3, chi (dot r (x + y + z)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hswap1]
    simp_rw [sum_chi_dot]
    have hinner : ∀ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (if x + y + z = 0 then (3 : ℂ) ^ (n + 1) else 0) =
        (3 : ℂ) ^ (n + 1) := by
      intro x hx
      have hterm : ∀ y ∈ A, ∑ z ∈ A, (if x + y + z = 0 then (3 : ℂ) ^ (n + 1) else 0) =
          if y = x then (3 : ℂ) ^ (n + 1) else 0 := by
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]
          have hcond : ∀ z ∈ A, (if x + x + z = 0 then (3 : ℂ) ^ (n + 1) else 0) =
              if z = x then (3 : ℂ) ^ (n + 1) else 0 := by
            intro z hz
            have hiff : x + x + z = 0 ↔ z = x := by
              constructor
              · intro h0
                have h3 : z + x = x + x := by
                  ext i
                  have hi := congrFun h0 i
                  simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
                  have h3z : (3 : ZMod 3) = 0 := rfl
                  linear_combination hi - x i * h3z
                exact hcap z hz x hx x hx h3
              · rintro rfl
                ext i
                simp only [Pi.add_apply, Pi.zero_apply]
                have h3z : (3 : ZMod 3) = 0 := rfl
                linear_combination z i * h3z
            by_cases h1 : x + x + z = 0
            · rw [if_pos h1, if_pos (hiff.mp h1)]
            · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
          rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq' A x (fun _ => (3 : ℂ) ^ (n + 1))]
          simp [hx]
        · rw [if_neg hyx]
          refine Finset.sum_eq_zero fun z hz => ?_
          rw [if_neg]
          intro h0
          have h3ap : x + z = y + y := by
            ext i
            have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
            have h3z : (3 : ZMod 3) = 0 := rfl
            linear_combination hi - y i * h3z
          exact hyx (hcap x hx y hy z hz h3ap).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' A x (fun _ => (3 : ℂ) ^ (n + 1))]
      simp [hx]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Extract nonzero r0 maximizing ‖fhat r‖
  let nz : Finset (Fin (n + 1) → ZMod 3) := Finset.univ.erase 0
  have hnz_ne : nz.Nonempty := by
    refine ⟨fun _ => 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have h10 := congrFun h ⟨0, by omega⟩
    change (1 : ZMod 3) = 0 at h10
    exact absurd h10 (by decide)
  obtain ⟨r0, hr0_mem, hr0_max⟩ := Finset.exists_max_image nz (fun r => ‖fhat r‖) hnz_ne
  have hr0_ne : r0 ≠ 0 := (Finset.mem_erase.mp hr0_mem).1
  have hparseval_nz : ∑ r ∈ nz, ‖fhat r‖ ^ 2 = (3 : ℝ) ^ (n + 1) * (A.card : ℝ) - (A.card : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r => ‖fhat r‖ ^ 2) (Finset.mem_univ (0 : Fin (n + 1) → ZMod 3))
    rw [hfhat0, Complex.norm_natCast] at hsplit
    linarith
  have hcubic_nz : ∑ r ∈ nz, (fhat r) ^ 3 = (3 : ℂ) ^ (n + 1) * (A.card : ℂ) - (A.card : ℂ) ^ 3 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r => (fhat r) ^ 3) (Finset.mem_univ (0 : Fin (n + 1) → ZMod 3))
    rw [hfhat0] at hsplit
    rw [← hsplit] at hcubic
    linear_combination hcubic
  have hM_bound : (A.card : ℝ) ^ 2 - (3 : ℝ) ^ (n + 1) ≤
      ‖fhat r0‖ * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) := by
    have hnorm_lhs : (A.card : ℝ) ^ 3 - (3 : ℝ) ^ (n + 1) * (A.card : ℝ) ≤
        ‖∑ r ∈ nz, (fhat r) ^ 3‖ := by
      rw [hcubic_nz]
      have hcast : ((3 : ℂ) ^ (n + 1) * (A.card : ℂ) - (A.card : ℂ) ^ 3) =
          (((3 : ℝ) ^ (n + 1) * (A.card : ℝ) - (A.card : ℝ) ^ 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hneg := neg_le_abs ((3 : ℝ) ^ (n + 1) * (A.card : ℝ) - (A.card : ℝ) ^ 3)
      linarith
    have hnorm_rhs : ‖∑ r ∈ nz, (fhat r) ^ 3‖ ≤ ‖fhat r0‖ * ∑ r ∈ nz, ‖fhat r‖ ^ 2 := by
      calc ‖∑ r ∈ nz, (fhat r) ^ 3‖
          ≤ ∑ r ∈ nz, ‖(fhat r) ^ 3‖ := norm_sum_le _ _
        _ = ∑ r ∈ nz, ‖fhat r‖ * ‖fhat r‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => by rw [norm_pow]; ring
        _ ≤ ∑ r ∈ nz, ‖fhat r0‖ * ‖fhat r‖ ^ 2 := by
            refine Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_right (hr0_max r hr) (sq_nonneg _)
        _ = ‖fhat r0‖ * ∑ r ∈ nz, ‖fhat r‖ ^ 2 := by rw [← Finset.mul_sum]
    rw [hparseval_nz] at hnorm_rhs
    have hmul : (A.card : ℝ) * ((A.card : ℝ) ^ 2 - (3 : ℝ) ^ (n + 1)) ≤
        (A.card : ℝ) * (‖fhat r0‖ * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ))) := by
      linarith
    exact le_of_mul_le_mul_left hmul hA_pos
  -- Restrict to hyperplane cosets defined by dot r0 x = c
  have hex_i0 : ∃ i0 : Fin (n + 1), r0 i0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr0_ne (funext h)
  rcases hex_i0 with ⟨i0, hi0⟩
  let φ : ZMod 3 → (Fin n → ZMod 3) → (Fin (n + 1) → ZMod 3) := fun c v =>
    Fin.insertNth i0 ((c - ∑ j : Fin n, r0 (i0.succAbove j) * v j) * (r0 i0)⁻¹) v
  have hφ_dot : ∀ c v, dot r0 (φ c v) = c := by
    intro c v
    dsimp only [dot, φ]
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hinv : r0 i0 * (r0 i0)⁻¹ = 1 := mul_inv_cancel₀ hi0
    calc r0 i0 * ((c - ∑ j : Fin n, r0 (i0.succAbove j) * v j) * (r0 i0)⁻¹) +
          ∑ j : Fin n, r0 (i0.succAbove j) * v j
        = (r0 i0 * (r0 i0)⁻¹) * (c - ∑ j : Fin n, r0 (i0.succAbove j) * v j) +
          ∑ j : Fin n, r0 (i0.succAbove j) * v j := by ring
      _ = c := by rw [hinv]; ring
  have hφ_inj : ∀ c, Function.Injective (φ c) := by
    intro c v1 v2 h
    ext j
    have hj := congrFun h (i0.succAbove j)
    simpa only [φ, Fin.insertNth_apply_succAbove] using hj
  have hφ_surj : ∀ c (x : Fin (n + 1) → ZMod 3), dot r0 x = c →
      φ c (Fin.removeNth i0 x) = x := by
    intro c x hx
    ext k
    refine Fin.succAboveCases i0 ?_ ?_ k
    · simp only [φ, Fin.insertNth_apply_same, Fin.removeNth]
      have hsum : r0 i0 * x i0 + ∑ j : Fin n, r0 (i0.succAbove j) * x (i0.succAbove j) = c := by
        rw [← Fin.sum_univ_succAbove (fun k => r0 k * x k) i0]
        exact hx
      have hinv : r0 i0 * (r0 i0)⁻¹ = 1 := mul_inv_cancel₀ hi0
      calc (c - ∑ j : Fin n, r0 (i0.succAbove j) * x (i0.succAbove j)) * (r0 i0)⁻¹
          = (r0 i0 * x i0) * (r0 i0)⁻¹ := by rw [← hsum]; ring
        _ = (r0 i0 * (r0 i0)⁻¹) * x i0 := by ring
        _ = x i0 := by rw [hinv, one_mul]
    · intro j
      simp only [φ, Fin.insertNth_apply_succAbove, Fin.removeNth]
  let Ac : ZMod 3 → Finset (Fin n → ZMod 3) := fun c => Finset.univ.filter (fun v => φ c v ∈ A)
  have hAc_cap : ∀ c, ∀ u ∈ Ac c, ∀ v ∈ Ac c, ∀ w ∈ Ac c, u + w = v + v → u = v := by
    intro c u hu v hv w hw h3
    simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
    have hφ3 : φ c u + φ c w = φ c v + φ c v := by
      ext k
      refine Fin.succAboveCases i0 ?_ ?_ k
      · simp only [Pi.add_apply, φ, Fin.insertNth_apply_same]
        have hsum_eq : (∑ j : Fin n, r0 (i0.succAbove j) * u j) +
            (∑ j : Fin n, r0 (i0.succAbove j) * w j) =
            (∑ j : Fin n, r0 (i0.succAbove j) * v j) +
            (∑ j : Fin n, r0 (i0.succAbove j) * v j) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun h3 j
          simp only [Pi.add_apply] at hj
          linear_combination r0 (i0.succAbove j) * hj
        linear_combination -(r0 i0)⁻¹ * hsum_eq
      · intro j
        simpa only [Pi.add_apply, φ, Fin.insertNth_apply_succAbove] using congrFun h3 j
    exact hφ_inj c (hcap (φ c u) hu (φ c v) hv (φ c w) hw hφ3)
  have hAc_bound : ∀ c : ZMod 3, ((Ac c).card : ℝ) ≤ 2 * (3 : ℝ) ^ n / (n : ℝ) :=
    fun c => ih (Ac c) (hAc_cap c)
  -- Express A.card and fhat r0 in terms of (Ac c).card
  have hAc_filter : ∀ c : ZMod 3, (Ac c).card = (A.filter (fun x => dot r0 x = c)).card := by
    intro c
    refine Finset.card_bij (fun v _ => φ c v) ?_ ?_ ?_
    · intro v hv
      simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_filter.mpr ⟨hv, hφ_dot c v⟩
    · intro v1 _ v2 _ h; exact hφ_inj c h
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨Fin.removeNth i0 x, ?_, hφ_surj c x hx.2⟩
      simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hφ_surj c x hx.2]
      exact hx.1
  have hsum_cards : ∑ c : ZMod 3, ((Ac c).card : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ c : ZMod 3, (Ac c).card = A.card := by
      simp_rw [hAc_filter]
      exact Finset.sum_card_fiberwise_eq_card_filter A Finset.univ (fun x => dot r0 x) |> fun h => by
        simpa using h
    exact_mod_cast hnat
  have hfhat_r0 : fhat r0 = ∑ c : ZMod 3, ((Ac c).card : ℂ) * chi c := by
    dsimp only [fhat]
    have hfiber : ∑ x ∈ A, chi (dot r0 x) =
        ∑ c : ZMod 3, ∑ x ∈ A.filter (fun x => dot r0 x = c), chi (dot r0 x) := by
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∑ x ∈ A.filter (fun x => dot r0 x = c), chi (dot r0 x) =
        ∑ _x ∈ A.filter (fun x => dot r0 x = c), chi c := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← hAc_filter c]
  -- Bound ‖fhat r0‖ ≤ 3 * m - A.card where m = 2 * 3^n / n
  let m : ℝ := 2 * (3 : ℝ) ^ n / (n : ℝ)
  have hfhat_le : ‖fhat r0‖ ≤ 3 * m - (A.card : ℝ) := by
    have hzero : (m : ℂ) * ∑ c : ZMod 3, chi c = 0 := by
      have hsum3 : ∑ c : ZMod 3, chi c = 0 := by
        have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        linear_combination chi_sum_univ
      rw [hsum3, mul_zero]
    have hrew : fhat r0 = ∑ c : ZMod 3, ((((Ac c).card : ℝ) - m : ℝ) : ℂ) * chi c := by
      rw [hfhat_r0]
      have hsub : ∑ c : ZMod 3, ((((Ac c).card : ℝ) - m : ℝ) : ℂ) * chi c =
          (∑ c : ZMod 3, ((Ac c).card : ℂ) * chi c) - (m : ℂ) * ∑ c : ZMod 3, chi c := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      rw [hsub, hzero, sub_zero]
    rw [hrew]
    calc ‖∑ c : ZMod 3, ((((Ac c).card : ℝ) - m : ℝ) : ℂ) * chi c‖
        ≤ ∑ c : ZMod 3, ‖((((Ac c).card : ℝ) - m : ℝ) : ℂ) * chi c‖ := norm_sum_le _ _
      _ = ∑ c : ZMod 3, (m - ((Ac c).card : ℝ)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [norm_mul, chi_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (hAc_bound c))]
          ring
      _ = 3 * m - ∑ c : ZMod 3, ((Ac c).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          push_cast; ring
      _ = 3 * m - (A.card : ℝ) := by rw [hsum_cards]
  -- Combine bounds to derive contradiction with n * (n + 1) ≤ 2 * 3^(n + 1)
  have hcomb : (A.card : ℝ) ^ 2 - (3 : ℝ) ^ (n + 1) ≤
      (3 * m - (A.card : ℝ)) * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) :=
    le_trans hM_bound (mul_le_mul_of_nonneg_right hfhat_le h3_sub_A.le)
  have h1 : (3 : ℝ) ^ (n + 1) * ((A.card : ℝ) - 1) ≤
      3 * m * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) := by linarith
  have h3m_eq : 3 * m = 2 * (3 : ℝ) ^ (n + 1) / (n : ℝ) := by
    dsimp only [m]
    rw [pow_succ]; ring
  rw [h3m_eq] at h1
  have h2 : (n : ℝ) * ((3 : ℝ) ^ (n + 1) * ((A.card : ℝ) - 1)) ≤
      2 * (3 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have hcancel : (n : ℝ) * (2 * (3 : ℝ) ^ (n + 1) / (n : ℝ) * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ))) =
        2 * (3 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  have h3 : (n : ℝ) * ((A.card : ℝ) - 1) ≤ 2 * ((3 : ℝ) ^ (n + 1) - (A.card : ℝ)) := by
    nlinarith
  have h4 : ((n : ℝ) + 2) * (A.card : ℝ) ≤ 2 * (3 : ℝ) ^ (n + 1) + (n : ℝ) := by linarith
  have h5 : 2 * (3 : ℝ) ^ (n + 1) < ((n + 1 : ℕ) : ℝ) * (A.card : ℝ) := by
    have := (div_lt_iff₀ hn1_pos).mp hgt
    linarith
  have h6 : ((n : ℝ) + 2) * (2 * (3 : ℝ) ^ (n + 1)) <
      ((n + 1 : ℕ) : ℝ) * (2 * (3 : ℝ) ^ (n + 1) + (n : ℝ)) := by
    have hA_mul := mul_lt_mul_of_pos_left h5 (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    have h4_mul := mul_le_mul_of_nonneg_left h4 hn1_pos.le
    linarith
  have hquad_lt : 2 * (3 : ℝ) ^ (n + 1) < (n : ℝ) * ((n : ℝ) + 1) := by
    push_cast at h6
    linarith
  have hquad_le : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (3 : ℝ) ^ (n + 1) := by
    exact_mod_cast nat_quad_le_two_mul_pow3 n
  linarith

private lemma meshulam_all (n : ℕ) (hn : 1 ≤ n) :
    ∀ A : Finset (Fin n → ZMod 3),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) →
      (A.card : ℝ) ≤ 2 * (3 : ℝ) ^ n / (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k
      · intro A _
        have hle : A.card ≤ 3 := by
          calc A.card ≤ Fintype.card (Fin 1 → ZMod 3) := Finset.card_le_univ A
            _ = 3 := by simp [Fintype.card_fun, ZMod.card]
        have hleR : (A.card : ℝ) ≤ 3 := by exact_mod_cast hle
        norm_num
        linarith
      · intro A _
        have hle : A.card ≤ 9 := by
          calc A.card ≤ Fintype.card (Fin 2 → ZMod 3) := Finset.card_le_univ A
            _ = 9 := by simp [Fintype.card_fun, ZMod.card]
        have hleR : (A.card : ℝ) ≤ 9 := by exact_mod_cast hle
        norm_num
        linarith
    · exact meshulam_step k (by omega) (ih (by omega))

end Meshulam1995

theorem Conjectures.Goldbach.Meshulam1995CapSetFourierBound : (letI := Classical.propDecidable;
∀ n : ℕ, n ≥ 1 → ∀ A : Finset (Fin n → ZMod 3),
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) →
  (A.card : ℝ) ≤ 2 * (3 : ℝ) ^ n / (n : ℝ)) := by
  intro n hn A hcap
  exact Meshulam1995.meshulam_all n hn A hcap
