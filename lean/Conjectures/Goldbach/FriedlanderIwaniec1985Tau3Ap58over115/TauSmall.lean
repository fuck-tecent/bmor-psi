import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
The first auxiliary box estimate. Following §5 of D. R. Heath-Brown,
*The divisor function d₃(n) in arithmetic progressions*, Acta Arith.
47 (1986), we complete the two long variables. Comparing unit classes
before estimating removes both coordinate axes.
-/

noncomputable section

open Finset Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

namespace Dwork.Tau

variable {q : ℕ} [NeZero q]

private def kl (a : (ZMod q)ˣ) (s t : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, phase ((u : ZMod q) * s) * phase (((u⁻¹ * a : (ZMod q)ˣ) : ZMod q) * t)

private lemma kl_zero (a b : (ZMod q)ˣ) (t : ZMod q) :
    kl a 0 t = kl b 0 t := by
  unfold kl
  refine Fintype.sum_equiv (Equiv.mulLeft (b * a⁻¹)) _ _ fun x => ?_
  simp only [mul_zero, phase_zero, one_mul]
  rw [show Equiv.mulLeft (b * a⁻¹) x = b * a⁻¹ * x from rfl]
  rw [show (b * a⁻¹ * x)⁻¹ * b = x⁻¹ * a by group]

private lemma kl_zero' (a b : (ZMod q)ˣ) (s : ZMod q) :
    kl a s 0 = kl b s 0 := by
  simp only [kl, mul_zero, phase_zero]

private lemma kl_norm (a : (ZMod q)ˣ) (s t : ZMod q) :
    ‖kl a s t‖ ≤ (q.divisors.card : ℝ) * Real.sqrt q * (s.val.gcd q : ℝ) * (t.val.gcd q : ℝ) := by
  have he : kl a s t = completeKloosterman q s (((a : ZMod q) * t).val : ℤ) := by
    rw [completeKloosterman_eq_sum_units]
    unfold kl
    refine sum_congr rfl fun u _ => ?_
    rw [← phase_add, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_mul]
    exact congrArg phase (by ring)
  rw [he]
  have hw := completeKloosterman_weil_zmod_of_primitive_prime_power (by
    intro p k hp m d h
    by_cases h2 : p = 2
    · subst p
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        completeKloosterman_two_power_primitive_weil k m d h
    · exact completeKloosterman_odd_prime_power_primitive_weil p k h2 m d h)
    q s (((a : ZMod q) * t).val : ℤ)
  have hs : (1 : ℝ) ≤ s.val.gcd q := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have ht : (1 : ℝ) ≤ t.val.gcd q := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have he' (n : ℕ) : Real.sqrt (q.gcd (s.val.gcd n)) ≤ (s.val.gcd q : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, le_trans ?_ (le_self_pow₀ hs (by decide : 2 ≠ 0))⟩
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))
      (Nat.dvd_gcd ((Nat.gcd_dvd_right q (s.val.gcd n)).trans (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _))
  refine hw.trans ?_
  rw [mul_right_comm _ _ (Real.sqrt q)]
  exact le_trans (mul_le_mul_of_nonneg_left (he' _) (by positivity))
    (le_mul_of_one_le_right (by positivity) ht)

private def pairs (I J : Finset ℕ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ y ∈ I, ∑ z ∈ J, if (y : ZMod q) * z = a then 1 else 0

private lemma pairs_eq (I J : Finset ℕ) (a : (ZMod q)ˣ) :
    pairs I J a = ∑ u : (ZMod q)ˣ,
      ((I.filter (fun n : ℕ => (n : ZMod q) = u)).card : ℂ) *
      ((J.filter (fun n : ℕ => (n : ZMod q) = ↑(u⁻¹ * a))).card : ℂ) := by
  have hf (I : Finset ℕ) (b : (ZMod q)ˣ) :
      ((I.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℂ) =
      ∑ n ∈ I, if (n : ZMod q) = b then (1 : ℂ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hf, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : IsUnit (y : ZMod q)
  · rw [sum_eq_single hy.unit]
    · rw [ite_eq_left hy.unit_spec.symm, one_mul]
      refine sum_congr rfl fun z _ => ?_
      apply if_congr _ rfl rfl
      rw [Units.val_mul, eq_comm (a := (z : ZMod q)), Units.inv_mul_eq_iff_eq_mul,
        hy.unit_spec, eq_comm (a := (a : ZMod q))]
    · intro b _ hb
      rw [ite_eq_right (show (y : ZMod q) ≠ b from fun h => hb
        (Units.ext (h.symm.trans hy.unit_spec.symm))), zero_mul]
    · simp
  · rw [sum_eq_zero, sum_eq_zero]
    · intro b _
      rw [ite_eq_right (show (y : ZMod q) ≠ b from fun h => hy (h.symm ▸ b.isUnit)), zero_mul]
    · intro z _
      exact ite_eq_right (fun he => hy (isUnit_of_mul_isUnit_left (he.symm ▸ a.isUnit)))

private lemma pairs_fourier (I J : Finset ℕ) (a : (ZMod q)ˣ) :
    pairs I J a = (q : ℂ)⁻¹ ^ 2 * ∑ s : ZMod q, ∑ t : ZMod q,
      coef I s * coef J t * kl a s t := by
  rw [pairs_eq]
  simp_rw [inversion]
  have hm (x y : ℂ) : (q : ℂ)⁻¹ * x * ((q : ℂ)⁻¹ * y) = (q : ℂ)⁻¹ ^ 2 * (x * y) := by ring
  simp_rw [hm]
  rw [← mul_sum]
  congr 1
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold kl
  rw [mul_sum]
  exact sum_congr rfl (fun u _ => by ring)

private lemma norm_pairs_sub (I J : Finset ℕ) (a b : (ZMod q)ˣ) :
    ‖pairs I J a - pairs I J b‖ ≤
      (q : ℝ)⁻¹ ^ 2 * (2 * (q.divisors.card : ℝ) * Real.sqrt q *
        (∑ s ∈ (univ : Finset (ZMod q)).erase 0, ‖coef I s‖ * (s.val.gcd q : ℝ)) *
        ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef J t‖ * (t.val.gcd q : ℝ)) := by
  let F (s t : ZMod q) := coef I s * coef J t * (kl a s t - kl b s t)
  let S := (univ : Finset (ZMod q)).erase 0
  have he : pairs I J a - pairs I J b = (q : ℂ)⁻¹ ^ 2 * ∑ s ∈ S, ∑ t ∈ S, F s t := by
    rw [pairs_fourier, pairs_fourier, ← mul_sub]
    simp_rw [← sum_sub_distrib, ← mul_sub]
    congr 1
    change (∑ s : ZMod q, ∑ t : ZMod q, F s t) = _
    unfold S
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod q))]
    have h0 (t : ZMod q) : F 0 t = 0 := by simp only [F, kl_zero a b, sub_self, mul_zero]
    have h0' (s : ZMod q) : F s 0 = 0 := by simp only [F, kl_zero' a b, sub_self, mul_zero]
    simp only [h0, sum_const_zero, sub_zero]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod q)), h0', sub_zero]
  rw [he, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]

  -- Rewrite into a product of sums, with the first frequency outermost.
  have hre (c : ℝ) (f g : ZMod q → ℝ) :
      c * (∑ s ∈ S, f s) * (∑ t ∈ S, g t) = ∑ s ∈ S, ∑ t ∈ S, c * f s * g t := by
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  rw [← mul_sum, hre]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  unfold F
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (kl_norm a s t) (kl_norm b s t))) (by positivity : 0 ≤ ‖coef I s‖ * ‖coef J t‖)).trans ?_
  exact le_of_eq (by ring)

private lemma uniform_pairs :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (v V w W : ℕ) (a b : (ZMod q)ˣ),
      ‖pairs (Ioc v V) (Ioc w W) a - pairs (Ioc v V) (Ioc w W) b‖ ≤
        C * (q : ℝ) ^ ε * Real.sqrt q := by
  intro ε hε
  have ht : 0 < ε / 3 := by positivity
  obtain ⟨C, hC, hco⟩ := sum_norm_coef_gcd _ ht
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow _ ht
  refine ⟨2 * D * C * C, by positivity, ?_⟩
  intro q hq v V w W a b
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (norm_pairs_sub _ _ _ _).trans ?_
  calc
    _ ≤ (q : ℝ)⁻¹ ^ 2 * (2 * (D * (q : ℝ) ^ (ε / 3)) * Real.sqrt q *
        (C * (q : ℝ) ^ (ε / 3) * q) * (C * (q : ℝ) ^ (ε / 3) * q)) := by
      have hd := hdiv q (NeZero.pos q)
      have h1 := hco q v V
      have h2 := hco q w W
      gcongr
    _ = _ := by
      rw [show (q : ℝ) ^ ε = (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) by
        rw [← Real.rpow_add hq', ← Real.rpow_add hq']
        congr 1
        ring]
      field_simp

private def row (q a x : ℕ) (I J : Finset ℕ) : ℂ :=
  ∑ y ∈ I, ∑ z ∈ J, if x * y * z % q = a % q then 1 else 0

omit [NeZero q] in
private lemma row_eq (a x : ℕ) (I J : Finset ℕ)
    (ha : IsUnit (a : ZMod q)) (hx : IsUnit (x : ZMod q)) :
    row q a x I J = pairs I J (hx.unit⁻¹ * ha.unit) := by
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  apply if_congr _ rfl rfl
  rw [← ZMod.natCast_eq_natCast_iff', Units.val_mul, eq_comm (a := (y : ZMod q) * z),
    Units.inv_mul_eq_iff_eq_mul, hx.unit_spec, ha.unit_spec]
  push_cast
  rw [mul_assoc, eq_comm]

private lemma row_zero (a x : ℕ) (I J : Finset ℕ)
    (ha : IsUnit (a : ZMod q)) (hx : ¬ IsUnit (x : ZMod q)) : row q a x I J = 0 := by
  refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ite_eq_right ?_
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  intro h
  exact hx (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (h.symm ▸ ha)))

private lemma N_eq_row (q a : ℕ) (I J K : Finset ℕ) :
    (N q a I J K : ℂ) = ∑ x ∈ I, row q a x J K := by
  simp [N, row]

theorem small : Small := by
  intro ε hε
  obtain ⟨C, hC, hp⟩ := uniform_pairs ε hε
  refine ⟨C, hC, ?_⟩
  intro X q u U v V w W _ hq hqX _ _ _ _ _ _ a b ha hb
  have : NeZero q := ⟨by omega⟩
  have ha' := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have hb' := (ZMod.isUnit_iff_coprime _ _).mpr hb
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, N_eq_row, N_eq_row,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioc u U, C * (q : ℝ) ^ ε * Real.sqrt q := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : IsUnit (x : ZMod q)
      · rw [row_eq _ _ _ _ ha' hx, row_eq _ _ _ _ hb' hx]
        exact hp _ _ _ _ _ _ _
      · rw [row_zero _ _ _ _ ha' hx, row_zero _ _ _ _ hb' hx, sub_zero, norm_zero]
        positivity
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm, mul_assoc]
      gcongr
      exact Nat.sub_le _ _

end Dwork.Tau
