import Mathlib

open Finset

namespace ChirpAux

theorem eq_std {q : ℕ} [NeZero q] (m : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) =
      ZMod.stdAddChar (m : ZMod q) := by
  have := ZMod.stdAddChar_coe (N := q) (m : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this, mul_div_assoc]

theorem sum_add_shift {q : ℕ} [NeZero q] (t : ZMod q) (f : ZMod q → ℂ) :
    ∑ y : ZMod q, f (y + t) = ∑ y : ZMod q, f y :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem sum_neg_shift {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ y : ZMod q, f (-y) = ∑ y : ZMod q, f y :=
  Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)

theorem sum_mul_unit {q : ℕ} [NeZero q] (u v : ZMod q) (huv : u * v = 1) (f : ZMod q → ℂ) :
    ∑ y : ZMod q, f (y * u) = ∑ y : ZMod q, f y :=
  Fintype.sum_equiv (Units.mulRight ⟨u, v, huv, by rw [mul_comm]; exact huv⟩) _ _ (fun _ => rfl)

theorem psi_star {q : ℕ} [NeZero q] (x : ZMod q) :
    ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
  rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

theorem avgL {q : ℕ} [NeZero q] (M : ZMod q) (hM : M * M = 0) (w : ZMod q → ℂ)
    (hw : ∀ y t, w (y + M * t) = w y) :
    ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y
      = ∑ y : ZMod q, if 2 * M * y = 0 then ZMod.stdAddChar (y * y) * w y else 0 := by
  have key : ∀ t : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y =
      ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y * ZMod.stdAddChar (t * (2 * M * y)) := by
    intro t
    refine (sum_add_shift (M * t) (fun y => ZMod.stdAddChar (y * y) * w y)).symm.trans ?_
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have e : (y + M * t) * (y + M * t) = y * y + t * (2 * M * y) := by
      linear_combination (t * t) * hM
    rw [hw, e, AddChar.map_add_eq_mul]
    ring
  have e1 : (q : ℂ) * ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y =
      ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y * (if 2 * M * y = 0 then (q : ℂ) else 0) := by
    calc (q : ℂ) * ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y
        = ∑ t : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ t : ZMod q, ∑ y : ZMod q,
            ZMod.stdAddChar (y * y) * w y * ZMod.stdAddChar (t * (2 * M * y)) :=
          Finset.sum_congr rfl (fun t _ => key t)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
          simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero]
  have e2 : ∑ y : ZMod q, ZMod.stdAddChar (y * y) * w y * (if 2 * M * y = 0 then (q : ℂ) else 0) =
      (q : ℂ) * ∑ y : ZMod q, (if 2 * M * y = 0 then ZMod.stdAddChar (y * y) * w y else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)) (e1.trans e2)

theorem unit_iff {p q k : ℕ} [NeZero q] (hp : p.Prime) (hk : 0 < k) (hq : q = p ^ k)
    (hpq : p ∣ q) (y : ZMod q) :
    IsUnit y ↔ ZMod.castHom hpq (ZMod p) y ≠ 0 := by
  have hc : ∀ n : ℕ, n.Coprime q ↔ n.Coprime p := by
    intro n; subst hq; exact Nat.coprime_pow_right_iff hk n p
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime, map_natCast, Ne,
    ZMod.natCast_eq_zero_iff, hc, Nat.coprime_comm, hp.coprime_iff_not_dvd]

theorem unit_shift {p q k : ℕ} [NeZero q] (hp : p.Prime) (hk : 0 < k) (hq : q = p ^ k)
    (hpq : p ∣ q) (M : ZMod q) (hM : ZMod.castHom hpq (ZMod p) M = 0) (y t : ZMod q) :
    IsUnit (y + M * t) ↔ IsUnit y := by
  rw [unit_iff hp hk hq hpq, unit_iff hp hk hq hpq, map_add, map_mul, hM, zero_mul, add_zero]

theorem two_unit {p q k : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k)
    (hq : q = p ^ k) : IsUnit (2 : ZMod q) := by
  have h : IsUnit ((2 : ℕ) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    subst hq
    rw [Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  simpa using h

theorem Kchar {m q : ℕ} [NeZero q] (hq : q = m * m) (u : ZMod q) :
    (m : ZMod q) * u = 0 ↔ ∃ j, j < m ∧ u = ((m * j : ℕ) : ZMod q) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; apply NeZero.ne q; rw [hq, h, Nat.mul_zero]
    · exact h
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    have h' : m * m ∣ m * u.val := by rw [← hq]; exact h
    obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_left hm h'
    refine ⟨j, ?_, ?_⟩
    · have hl := ZMod.val_lt u
      rw [hj, hq] at hl
      exact Nat.lt_of_mul_lt_mul_left hl
    · rw [← hj, ZMod.natCast_zmod_val]
  · rintro ⟨j, _, rfl⟩
    rw [← Nat.cast_mul, ← mul_assoc, ← hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem Ksq {m q : ℕ} [NeZero q] (hq : q = m * m) (u : ZMod q) (h : (m : ZMod q) * u = 0) :
    u * u = 0 := by
  obtain ⟨j, _, rfl⟩ := (Kchar hq u).mp h
  rw [← Nat.cast_mul, show m * j * (m * j) = q * (j * j) by rw [hq]; ring, Nat.cast_mul,
    ZMod.natCast_self, zero_mul]

theorem Kcard {m q : ℕ} [NeZero q] (hq : q = m * m) :
    (univ.filter (fun u : ZMod q => (m : ZMod q) * u = 0)).card = m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; apply NeZero.ne q; rw [hq, h, Nat.mul_zero]
    · exact h
  have e : univ.filter (fun u : ZMod q => (m : ZMod q) * u = 0) =
      (range m).image (fun j => ((m * j : ℕ) : ZMod q)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, Kchar hq u]
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩
  rw [e, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have h1 : ((m * i : ℕ) : ZMod q).val = ((m * j : ℕ) : ZMod q).val := congrArg ZMod.val hij
  rw [ZMod.val_cast_of_lt (by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hi hm),
    ZMod.val_cast_of_lt (by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hj hm)] at h1
  exact Nat.eq_of_mul_eq_mul_left hm h1

theorem gaussFull {m q : ℕ} [NeZero q] (hq : q = m * m) (h2 : IsUnit (2 : ZMod q)) :
    ∑ u : ZMod q, ZMod.stdAddChar (u * u) = (m : ℂ) := by
  have hM : (m : ZMod q) * m = 0 := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_self]
  have h := avgL (m : ZMod q) hM (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at h
  rw [h]
  have e : ∀ u : ZMod q, (if 2 * (m : ZMod q) * u = 0 then ZMod.stdAddChar (u * u) else (0 : ℂ)) =
      if (m : ZMod q) * u = 0 then (1 : ℂ) else 0 := by
    intro u
    have hiff : 2 * (m : ZMod q) * u = 0 ↔ (m : ZMod q) * u = 0 := by
      rw [mul_assoc]; exact h2.mul_right_eq_zero
    by_cases hu : (m : ZMod q) * u = 0
    · rw [if_pos (hiff.mpr hu), if_pos hu, Ksq hq u hu, AddChar.map_zero_eq_one]
    · rw [if_neg (mt hiff.mp hu), if_neg hu]
  rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_boole, Kcard hq]

theorem M1_facts {p q s : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (hq : q = p ^ (s + 1)) (hpq : p ∣ q) :
    ((p ^ s : ℕ) : ZMod q) * ((p ^ s : ℕ) : ZMod q) = 0 ∧
    ZMod.castHom hpq (ZMod p) ((p ^ s : ℕ) : ZMod q) = 0 ∧
    ∀ y : ZMod q, IsUnit y → 2 * ((p ^ s : ℕ) : ZMod q) * y ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq, ← pow_add]
    exact pow_dvd_pow p (by omega)
  · rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self p (by omega)
  · intro y hy h
    rw [hy.mul_left_eq_zero] at h
    have h' : ((2 * p ^ s : ℕ) : ZMod q) = 0 := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h
    rw [ZMod.natCast_eq_zero_iff, hq, pow_succ, mul_comm 2] at h'
    have h3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos s) h'
    have := Nat.le_of_dvd (by norm_num) h3
    omega

theorem exclZero {p q s : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (hq : q = p ^ (s + 1)) (hpq : p ∣ q) (c : ZMod q) (hc : IsUnit c) :
    ∑ u : ZMod q, ZMod.stdAddChar (u * u) * (if IsUnit (u - c) then (0 : ℂ) else 1) = 0 := by
  obtain ⟨hMM, hπM, h2M⟩ := M1_facts hp hp3 hs hq hpq
  have hk : 0 < s + 1 := by omega
  refine (avgL _ hMM (fun u => if IsUnit (u - c) then (0 : ℂ) else 1) ?_).trans ?_
  · intro y t
    have e : y + ((p ^ s : ℕ) : ZMod q) * t - c = (y - c) + ((p ^ s : ℕ) : ZMod q) * t := by ring
    simp only [e, unit_shift hp hk hq hpq _ hπM]
  · refine Finset.sum_eq_zero (fun u _ => ?_)
    by_cases h1 : 2 * ((p ^ s : ℕ) : ZMod q) * u = 0
    · have hu : ¬ IsUnit u := fun hu => h2M u hu h1
      have huc : IsUnit (u - c) := by
        rw [unit_iff hp hk hq hpq] at hu hc ⊢
        rw [map_sub, not_not.mp hu, zero_sub, neg_ne_zero]
        exact hc
      rw [if_pos h1, if_pos huc, mul_zero]
    · rw [if_neg h1]

theorem part1core {p q r : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (hq : q = p ^ (2 * r)) (A D I4 : ZMod q) (h4 : 4 * I4 = 1) (hA : IsUnit A)
    (hD : IsUnit D) :
    ∑ y : ZMod q, (if IsUnit y then ZMod.stdAddChar (y ^ 2) * ZMod.stdAddChar (A * y * D) else 0)
      = ((p : ℂ) ^ r) * star (ZMod.stdAddChar (I4 * A ^ 2 * D ^ 2)) := by
  have hk : 0 < 2 * r := by omega
  have hpq : p ∣ q := by rw [hq]; exact dvd_pow_self p hk.ne'
  have hq' : q = p ^ ((2 * r - 1) + 1) := by rw [hq]; congr 1; omega
  have hqm : q = p ^ r * p ^ r := by rw [hq, ← pow_add, two_mul]
  have h2 : IsUnit (2 : ZMod q) := two_unit hp hp3 hk hq
  have hI4 : IsUnit I4 := IsUnit.of_mul_eq_one 4 (by rw [mul_comm]; exact h4)
  obtain ⟨c, hcdef⟩ : ∃ c : ZMod q, c = 2 * I4 * A * D := ⟨_, rfl⟩
  have hc : IsUnit c := by rw [hcdef]; exact ((h2.mul hI4).mul hA).mul hD
  have hterm : ∀ y : ZMod q, ZMod.stdAddChar (y ^ 2) * ZMod.stdAddChar (A * y * D) =
      ZMod.stdAddChar ((y + c) * (y + c)) * star (ZMod.stdAddChar (I4 * A ^ 2 * D ^ 2)) := by
    intro y
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    rw [hcdef]
    linear_combination (-(A * y * D + I4 * A ^ 2 * D ^ 2)) * h4
  simp_rw [hterm]
  have e1 : ∑ y : ZMod q, (if IsUnit y then ZMod.stdAddChar ((y + c) * (y + c)) *
        star (ZMod.stdAddChar (I4 * A ^ 2 * D ^ 2)) else 0) =
      (∑ y : ZMod q, (if IsUnit y then ZMod.stdAddChar ((y + c) * (y + c)) else 0)) *
        star (ZMod.stdAddChar (I4 * A ^ 2 * D ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  rw [e1]
  congr 1
  rw [← sum_add_shift (-c)]
  simp only [← sub_eq_add_neg, sub_add_cancel]
  have split : ∀ u : ZMod q, (if IsUnit (u - c) then ZMod.stdAddChar (u * u) else (0 : ℂ)) =
      ZMod.stdAddChar (u * u) - ZMod.stdAddChar (u * u) * (if IsUnit (u - c) then 0 else 1) := by
    intro u; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun u _ => split u), Finset.sum_sub_distrib, gaussFull hqm h2,
    exclZero hp hp3 (by omega) hq' hpq c hc, sub_zero]
  push_cast
  rfl

theorem oddZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ (-1) = -1) :
    ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y = 0 := by
  have e : ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y =
      -∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y := by
    conv_lhs => rw [← sum_neg_shift (fun y => ZMod.stdAddChar (y * y) * χ y)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [neg_mul_neg, show χ (-y) = χ (-1) * χ y by rw [← map_mul, neg_one_mul], h]
    ring
  linear_combination e / 2

theorem imprimZero {p q s : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (hq : q = p ^ (s + 1)) (χ : DirichletCharacter ℂ q) (hχ : ¬ χ.IsPrimitive) :
    ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y = 0 := by
  have hk : 0 < s + 1 := by omega
  have hpq : p ∣ q := by rw [hq]; exact dvd_pow_self p hk.ne'
  obtain ⟨hMM, hπM, h2M⟩ := M1_facts hp hp3 hs hq hpq
  have hnq : p ^ s ∣ q := by rw [hq]; exact pow_dvd_pow p (Nat.le_succ s)
  have hcond : χ.conductor ∣ p ^ s := by
    have h1 : χ.conductor ∣ p ^ (s + 1) := by
      obtain ⟨c, hc⟩ := χ.conductor_dvd_level
      exact ⟨c, by rw [← hq]; exact hc⟩
    obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp).mp h1
    have hi' : i ≤ s := by
      by_contra hcon
      apply hχ
      rw [DirichletCharacter.isPrimitive_def, hci, hq]
      congr 1
      omega
    rw [hci]
    exact pow_dvd_pow p hi'
  obtain ⟨hd, χ₀, hχ₀⟩ := DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor hcond hnq
  have hval : ∀ x : ZMod q, IsUnit x → χ x = χ₀ (ZMod.castHom hd (ZMod (p ^ s)) x) := by
    rintro x ⟨U, rfl⟩
    rw [hχ₀, DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.castHom_apply]
  refine (avgL _ hMM (fun y => χ y) ?_).trans ?_
  · intro y t
    by_cases hy : IsUnit y
    · have hy' : IsUnit (y + ((p ^ s : ℕ) : ZMod q) * t) :=
        (unit_shift hp hk hq hpq _ hπM y t).mpr hy
      rw [hval _ hy', hval _ hy, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, (add_zero _)]
    · have hy' : ¬ IsUnit (y + ((p ^ s : ℕ) : ZMod q) * t) :=
        fun h => hy ((unit_shift hp hk hq hpq _ hπM y t).mp h)
      rw [MulChar.map_nonunit χ hy, MulChar.map_nonunit χ hy']
  · refine Finset.sum_eq_zero (fun y _ => ?_)
    split_ifs with h
    · have hy : ¬ IsUnit y := fun hu => h2M y hu h
      rw [MulChar.map_nonunit χ hy, mul_zero]
    · rfl

theorem boundL {p q r : ℕ} [NeZero q] (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (hq : q = p ^ (2 * r)) (χ : DirichletCharacter ℂ q) :
    ‖∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y‖ ≤ 2 * ((p : ℝ) ^ r) := by
  have hk : 0 < 2 * r := by omega
  have hpq : p ∣ q := by rw [hq]; exact dvd_pow_self p hk.ne'
  have hqm : q = p ^ r * p ^ r := by rw [hq, ← pow_add, two_mul]
  have h2 : IsUnit (2 : ZMod q) := two_unit hp hp3 hk hq
  have hmm0 : ((p ^ r : ℕ) : ZMod q) * ((p ^ r : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_mul, ← hqm, ZMod.natCast_self]
  obtain ⟨m, hmdef⟩ : ∃ m : ZMod q, m = ((p ^ r : ℕ) : ZMod q) := ⟨_, rfl⟩
  have hmm : m * m = 0 := by rw [hmdef]; exact hmm0
  obtain ⟨φ, hφdef⟩ : ∃ φ : ZMod q → ZMod q → ℂ, ∀ y s, φ y s =
      ZMod.stdAddChar (s * (2 * m * (y * y))) * χ (1 + m * s) := ⟨fun y s => _, fun y s => rfl⟩
  have hU : ∀ s : ZMod q, (1 + m * s) * (1 - m * s) = 1 := by
    intro s; linear_combination (-(s * s)) * hmm
  have hχU : ∀ s : ZMod q, χ (1 + m * s) ≠ 0 :=
    fun s => ((IsUnit.of_mul_eq_one _ (hU s)).map χ).ne_zero
  have key1 : ∀ s : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y =
      ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y * φ y s := by
    intro s
    rw [← sum_mul_unit (1 + m * s) (1 - m * s) (hU s) (fun y => ZMod.stdAddChar (y * y) * χ y)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have e : y * (1 + m * s) * (y * (1 + m * s)) = y * y + s * (2 * m * (y * y)) := by
      linear_combination (y * y * s * s) * hmm
    rw [e, AddChar.map_add_eq_mul, map_mul χ, hφdef]
    ring
  have key2 : (q : ℂ) * ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y =
      ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y * ∑ s : ZMod q, φ y s := by
    calc (q : ℂ) * ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y
        = ∑ s : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ s : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y * φ y s :=
          Finset.sum_congr rfl (fun s _ => key1 s)
      _ = _ := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
  have hφ : ∀ y s t : ZMod q, φ y (s + t) = φ y s * φ y t := by
    intro y s t
    have e : 1 + m * (s + t) = (1 + m * s) * (1 + m * t) := by
      linear_combination (-(s * t)) * hmm
    rw [hφdef, hφdef, hφdef, e, add_mul, AddChar.map_add_eq_mul, map_mul χ]
    ring
  have hT : ∀ y t : ZMod q, φ y t ≠ 1 → ∑ s : ZMod q, φ y s = 0 := by
    intro y t ht
    have h1 := sum_add_shift t (fun s => φ y s)
    simp only [hφ] at h1
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ s : ZMod q, φ y s) * (φ y t - 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) ht
  have key3 : ∀ y : ZMod q, ‖ZMod.stdAddChar (y * y) * χ y * ∑ s : ZMod q, φ y s‖ ≤
      (q : ℝ) * (if (IsUnit y ∧ ∀ s : ZMod q, φ y s = 1) then 1 else 0) := by
    intro y
    by_cases hy : IsUnit y ∧ ∀ s : ZMod q, φ y s = 1
    · rw [if_pos hy, Finset.sum_congr rfl (fun s _ => hy.2 s), Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, norm_mul, norm_mul, AddChar.norm_apply, one_mul,
        Complex.norm_natCast, mul_one]
      calc ‖χ y‖ * (q : ℝ) ≤ 1 * q := by
            gcongr
            exact DirichletCharacter.norm_le_one χ y
        _ = q := one_mul _
    · rw [if_neg hy, mul_zero]
      by_cases hu : IsUnit y
      · have hex : ∃ t, φ y t ≠ 1 := by
          by_contra hne
          exact hy ⟨hu, fun s => by_contra (fun hs => hne ⟨s, hs⟩)⟩
        obtain ⟨t, ht⟩ := hex
        rw [hT y t ht, mul_zero, norm_zero]
      · rw [MulChar.map_nonunit χ hu, mul_zero, zero_mul, norm_zero]
  have key4 : (univ.filter (fun y : ZMod q => IsUnit y ∧ ∀ s : ZMod q, φ y s = 1)).card ≤
      2 * p ^ r := by
    rcases (univ.filter (fun y : ZMod q => IsUnit y ∧ ∀ s : ZMod q, φ y s = 1)).eq_empty_or_nonempty
      with hE | ⟨z, hz⟩
    · rw [hE, card_empty]; exact Nat.zero_le _
    · have hKc := Kcard hqm
      rw [mem_filter] at hz
      have hsub : univ.filter (fun y : ZMod q => IsUnit y ∧ ∀ s : ZMod q, φ y s = 1) ⊆
          (univ.filter (fun u : ZMod q => ((p ^ r : ℕ) : ZMod q) * u = 0)).image (fun u => u + z) ∪
          (univ.filter (fun u : ZMod q => ((p ^ r : ℕ) : ZMod q) * u = 0)).image (fun u => u - z) := by
        intro y hy
        rw [mem_filter] at hy
        have e1 := hy.2.2 1
        have e2 := hz.2.2 1
        rw [hφdef, one_mul, mul_one] at e1 e2
        have hχ1 : χ (1 + m) ≠ 0 := by have := hχU 1; rwa [mul_one] at this
        have hψ := mul_right_cancel₀ hχ1 (e1.trans e2.symm)
        have hinj := ZMod.injective_stdAddChar hψ
        have hprod : m * ((y - z) * (y + z)) = 0 := by
          have h5 : 2 * (m * ((y - z) * (y + z))) = 0 := by linear_combination hinj
          exact h2.mul_right_eq_zero.mp h5
        by_cases hyz : IsUnit (y + z)
        · have h0 : m * (y - z) = 0 := by
            have h6 : m * (y - z) * (y + z) = 0 := by rw [mul_assoc]; exact hprod
            exact hyz.mul_left_eq_zero.mp h6
          apply mem_union_left
          rw [mem_image]
          refine ⟨y - z, ?_, sub_add_cancel y z⟩
          rw [mem_filter, ← hmdef]
          exact ⟨mem_univ _, h0⟩
        · have hyz' : IsUnit (y - z) := by
            have h2z := (unit_iff hp hk hq hpq (2 * z)).mp (h2.mul hz.2.1)
            rw [map_mul, map_ofNat] at h2z
            rw [unit_iff hp hk hq hpq] at hyz ⊢
            have hyz2 := not_not.mp hyz
            rw [map_add] at hyz2
            rw [map_sub]
            intro hs
            apply h2z
            linear_combination hyz2 - hs
          have h0 : m * (y + z) = 0 := by
            have h6 : m * (y + z) * (y - z) = 0 := by linear_combination hprod
            exact hyz'.mul_left_eq_zero.mp h6
          apply mem_union_right
          rw [mem_image]
          refine ⟨y + z, ?_, add_sub_cancel_right y z⟩
          rw [mem_filter, ← hmdef]
          exact ⟨mem_univ _, h0⟩
      calc (univ.filter (fun y : ZMod q => IsUnit y ∧ ∀ s : ZMod q, φ y s = 1)).card
          ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ (univ.filter (fun u : ZMod q => ((p ^ r : ℕ) : ZMod q) * u = 0)).card +
            (univ.filter (fun u : ZMod q => ((p ^ r : ℕ) : ZMod q) * u = 0)).card :=
          (add_le_add card_image_le card_image_le)
        _ = 2 * p ^ r := by rw [hKc]; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have main : (q : ℝ) * ‖∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y‖ ≤
      (q : ℝ) * (2 * (p : ℝ) ^ r) := by
    calc (q : ℝ) * ‖∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y‖
        = ‖(q : ℂ) * ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y * ∑ s : ZMod q, φ y s‖ := by rw [key2]
      _ ≤ ∑ y : ZMod q, ‖ZMod.stdAddChar (y * y) * χ y * ∑ s : ZMod q, φ y s‖ := norm_sum_le _ _
      _ ≤ ∑ y : ZMod q, (q : ℝ) * (if (IsUnit y ∧ ∀ s : ZMod q, φ y s = 1) then 1 else 0) :=
          Finset.sum_le_sum (fun y _ => key3 y)
      _ = (q : ℝ) * ((univ.filter (fun y : ZMod q =>
            IsUnit y ∧ ∀ s : ZMod q, φ y s = 1)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ (q : ℝ) * (2 * (p : ℝ) ^ r) := by
          gcongr
          exact_mod_cast key4
  exact le_of_mul_le_mul_left main hq0

theorem sumG {p q k : ℕ} [NeZero q] (hp : p.Prime) (hk : 0 < k) (hq : q = p ^ k)
    (F : ZMod q → ℂ) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p), F (b : ZMod q)
      = ∑ y : ZMod q, if IsUnit y then F y else 0 := by
  rw [Finset.sum_filter]
  apply Finset.sum_nbij' (fun i : ℕ => (i : ZMod q)) (fun y : ZMod q => y.val)
  · intro i _; exact Finset.mem_univ _
  · intro y _; exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro y _; exact ZMod.natCast_zmod_val y
  · intro i _
    have hiff : Nat.Coprime i p ↔ IsUnit (i : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]; subst hq; exact (Nat.coprime_pow_right_iff hk i p).symm
    simp only [hiff]

end ChirpAux

open ChirpAux in

theorem Conjectures.Goldbach.PostgrhPadicChirpSaturationAndShells : (∀ (p r a inv4 q : ℕ) [NeZero q], Nat.Prime p → 3 ≤ p → 2 ≤ r → q = p ^ (2 * r) → Nat.Coprime a p → (4 * inv4) % q = 1 → let G2r : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b p); let e_q : ℕ → ℂ := fun m => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))); let h_ch : ℕ → ℂ := fun b => e_q (b ^ 2); let g_ch : ℕ → ℂ := fun d => e_q (inv4 * a ^ 2 * d ^ 2); (∀ d ∈ G2r, Finset.sum G2r (fun b => h_ch b * e_q (a * b * d)) = ((p ^ r : ℕ) : ℂ) * star (g_ch d)) ∧ (Finset.sum G2r (fun b => Finset.sum G2r (fun d => h_ch b * g_ch d * e_q (a * b * d))) = ((Nat.totient q * p ^ r : ℕ) : ℂ)) ∧ (∀ χ : DirichletCharacter ℂ q, ‖Finset.sum G2r (fun b => h_ch b * χ (b : ZMod q))‖ ≤ 2 * Real.sqrt (q : ℝ) ∧ ((χ (-1 : ZMod q) = -1 ∨ ¬ χ.IsPrimitive) → Finset.sum G2r (fun b => h_ch b * χ (b : ZMod q)) = 0))) := by
  intro p r a inv4 q _ hp hp3 hr hq ha h4
  dsimp only
  simp only [eq_std]
  push_cast
  have hk : 0 < 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hI4 : (4 : ZMod q) * (inv4 : ZMod q) = 1 := by
    have h : ((4 * inv4 : ℕ) : ZMod q) = 1 := by rw [← ZMod.natCast_mod, h4, Nat.cast_one]
    push_cast at h
    exact h
  have hA : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, hq]; exact Nat.Coprime.pow_right _ ha
  have hmemU : ∀ d, d ∈ (Finset.range q).filter (fun b => Nat.Coprime b p) →
      IsUnit (d : ZMod q) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [ZMod.isUnit_iff_coprime, hq]; exact Nat.Coprime.pow_right _ hd.2
  have P1 : ∀ d ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
        ZMod.stdAddChar ((b : ZMod q) ^ 2) * ZMod.stdAddChar ((a : ZMod q) * (b : ZMod q) * (d : ZMod q)) =
      (p : ℂ) ^ r * star (ZMod.stdAddChar ((inv4 : ZMod q) * (a : ZMod q) ^ 2 * (d : ZMod q) ^ 2)) := by
    intro d hd
    rw [sumG hp hk hq (fun y : ZMod q =>
      ZMod.stdAddChar (y ^ 2) * ZMod.stdAddChar ((a : ZMod q) * y * (d : ZMod q)))]
    exact part1core hp hp3 hr1 hq _ _ _ hI4 hA (hmemU d hd)
  refine ⟨P1, ?_, ?_⟩
  · rw [Finset.sum_comm]
    have hfin : ∀ (x : ZMod q) (c : ℂ), ZMod.stdAddChar x * (c * star (ZMod.stdAddChar x)) = c :=
      fun x c => by linear_combination c * psi_star x
    have hd2 : ∀ d ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
          ZMod.stdAddChar ((b : ZMod q) ^ 2) *
            ZMod.stdAddChar ((inv4 : ZMod q) * (a : ZMod q) ^ 2 * (d : ZMod q) ^ 2) *
            ZMod.stdAddChar ((a : ZMod q) * (b : ZMod q) * (d : ZMod q)) = (p : ℂ) ^ r := by
      intro d hd
      have e : ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
          ZMod.stdAddChar ((b : ZMod q) ^ 2) *
            ZMod.stdAddChar ((inv4 : ZMod q) * (a : ZMod q) ^ 2 * (d : ZMod q) ^ 2) *
            ZMod.stdAddChar ((a : ZMod q) * (b : ZMod q) * (d : ZMod q)) =
          ZMod.stdAddChar ((inv4 : ZMod q) * (a : ZMod q) ^ 2 * (d : ZMod q) ^ 2) *
          ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
            ZMod.stdAddChar ((b : ZMod q) ^ 2) *
            ZMod.stdAddChar ((a : ZMod q) * (b : ZMod q) * (d : ZMod q)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      rw [e, P1 d hd, hfin]
    rw [Finset.sum_congr rfl hd2, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.totient_eq_card_coprime]
    congr 2
    apply Finset.filter_congr
    intro b _
    rw [hq, Nat.coprime_pow_left_iff hk, Nat.coprime_comm]
  · intro χ
    have hS : ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b p),
        ZMod.stdAddChar ((b : ZMod q) ^ 2) * χ (b : ZMod q) =
        ∑ y : ZMod q, ZMod.stdAddChar (y * y) * χ y := by
      rw [sumG hp hk hq (fun y : ZMod q => ZMod.stdAddChar (y ^ 2) * χ y)]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs with hy
      · rw [sq]
      · rw [MulChar.map_nonunit χ hy, mul_zero]
    rw [hS]
    refine ⟨?_, fun h => ?_⟩
    · have hsq : Real.sqrt (q : ℝ) = (p : ℝ) ^ r := by
        rw [hq]
        push_cast
        rw [pow_mul']
        exact Real.sqrt_sq (by positivity)
      rw [hsq]
      exact boundL hp hp3 hr1 hq χ
    · have hq' : q = p ^ ((2 * r - 1) + 1) := by rw [hq]; congr 1; omega
      rcases h with h | h
      · exact oddZero χ h
      · exact imprimZero hp hp3 (by omega) hq' χ h
