import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.SixthCube

open Finset Polynomial
open scoped Classical
open GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

noncomputable section

private theorem additive_sum_norm_sq (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) {ι : Type*} [Fintype ι] (f : ι → ZMod p) :
    ((‖∑ x : ι, ψ (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ι, ∑ y : ι, ψ (f x - f y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, sum_mul, mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  exact sum_comm

private theorem additive_fourier_norm_sq (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {ι : Type*} [Fintype ι]
    (f : ι → ZMod p) :
    (∑ c : ZMod p, ‖∑ x : ι, ψ (c * f x)‖ ^ 2) =
      (p : ℝ) * ∑ x : ι, ((univ.filter fun y ↦ f y = f x).card : ℝ) := by
  suffices h : (∑ c : ZMod p, ((‖∑ x : ι, ψ (c * f x)‖ ^ 2 : ℝ) : ℂ)) =
      (p : ℂ) * ∑ x : ι, ((univ.filter fun y ↦ f y = f x).card : ℂ) by
    exact_mod_cast h
  simp_rw [additive_sum_norm_sq, ← mul_sub]
  rw [sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  have hsum (a : ZMod p) : (∑ c : ZMod p, ψ (c * a)) = if a = 0 then (p : ℂ) else 0 := by
    simp only [mul_comm _ a]
    exact linear_gauss_sum p ψ hψ a
  simp_rw [hsum]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp [sub_eq_zero, eq_comm, ← sum_filter, nsmul_eq_mul, mul_comm]

private theorem card_pow_fibre_le (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : 0 < d) (a c : ZMod p) (ha : a ≠ 0) :
    (univ.filter fun x : ZMod p ↦ a * x ^ d = c).card ≤ d := by
  let P : (ZMod p)[X] := X ^ d - C (a⁻¹ * c)
  have hP : P ≠ 0 := X_pow_sub_C_ne_zero hd _
  calc
    _ ≤ P.roots.toFinset.card := by
      apply card_le_card
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hP]
      have hxc := (mem_filter.mp hx).2
      change P.eval x = 0
      simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      rw [← hxc, inv_mul_cancel_left₀ ha]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ d := card_roots_X_pow_sub_C hd _

theorem norm_monomial_additive_sum_le (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (d : ℕ) (hd : 0 < d)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ψ (a * x ^ d)‖ ≤ (d : ℝ) * Real.sqrt p := by
  let S (c : ZMod p) := ∑ x : ZMod p, ψ (c * x ^ d)
  let t := univ.image fun x : ZMod p ↦ a * x ^ d
  have ht : p ≤ d * t.card := by
    simpa [t, ZMod.card] using card_le_mul_card_image (f := fun x : ZMod p ↦ a * x ^ d) univ d
      (fun b _ ↦ card_pow_fibre_le p d hd a b ha)
  have hS : ∀ b ∈ t, ‖S a‖ ≤ ‖S b‖ := by
    intro b hb
    obtain ⟨r, _, rfl⟩ := mem_image.mp hb
    by_cases hr : r = 0
    · rw [hr, zero_pow hd.ne', mul_zero]
      simp only [S, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      refine (norm_sum_le _ _).trans ?_
      have hn (x : ZMod p) : ‖ψ (a * x ^ d)‖ = 1 := AddChar.norm_apply _ _
      simp [hn, ZMod.card]
    · refine le_of_eq (congrArg norm ?_)
      calc
        S a = ∑ x : ZMod p, ψ (a * ((Equiv.mulLeft₀ r hr) x) ^ d) :=
          (Equiv.sum_comp (Equiv.mulLeft₀ r hr) (fun x ↦ ψ (a * x ^ d))).symm
        _ = S (a * r ^ d) := by
          apply sum_congr rfl
          intro x _
          change ψ (a * (r * x) ^ d) = ψ ((a * r ^ d) * x ^ d)
          rw [mul_pow, mul_assoc]
  have hlower : (t.card : ℝ) * ‖S a‖ ^ 2 ≤ ∑ c : ZMod p, ‖S c‖ ^ 2 := calc
    _ = ∑ c ∈ t, ‖S a‖ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ c ∈ t, ‖S c‖ ^ 2 :=
      sum_le_sum fun b hb ↦ pow_le_pow_left₀ (norm_nonneg _) (hS b hb) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hbound : (∑ c : ZMod p, ‖S c‖ ^ 2) ≤ (p : ℝ) * (p * d) := by
    rw [show (∑ c : ZMod p, ‖S c‖ ^ 2) =
        (p : ℝ) * ∑ x : ZMod p, ((univ.filter fun y : ZMod p ↦ y ^ d = x ^ d).card : ℝ) from
      additive_fourier_norm_sq p ψ hψ (fun x : ZMod p ↦ x ^ d)]
    gcongr
    calc
      _ ≤ ∑ x : ZMod p, (d : ℝ) := by
        apply sum_le_sum
        intro x _
        exact_mod_cast (by simpa only [one_mul] using card_pow_fibre_le p d hd 1 (x ^ d) one_ne_zero)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht' : (p : ℝ) ≤ d * t.card := by exact_mod_cast ht
  have hle : ‖S a‖ ^ 2 ≤ (d : ℝ) ^ 2 * p := by
    apply (le_of_mul_le_mul_left ?_ hp)
    calc
      (p : ℝ) * ‖S a‖ ^ 2 ≤ ((d : ℝ) * t.card) * ‖S a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht' (sq_nonneg _)
      _ = (d : ℝ) * (t.card * ‖S a‖ ^ 2) := by ring
      _ ≤ (d : ℝ) * ((p : ℝ) * (p * d)) :=
        mul_le_mul_of_nonneg_left (hlower.trans hbound) (Nat.cast_nonneg _)
      _ = (p : ℝ) * ((d : ℝ) ^ 2 * p) := by ring
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  simpa [mul_pow, Real.sq_sqrt hp.le, S] using hle

private theorem quadratic_cast_card_fibre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ((univ.filter fun y : ZMod p ↦ y ^ 2 = x).card : ℂ) =
      ((quadraticChar (ZMod p) x : ℤ) : ℂ) + 1 := by
  have h := quadraticChar_card_sqrts (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using hp2) x
  have hset : (univ.filter fun y : ZMod p ↦ y ^ 2 = x) = {y : ZMod p | y ^ 2 = x}.toFinset := by
    ext y
    simp
  rw [hset]
  exact_mod_cast h

theorem norm_quadratic_twisted_cubic_additive_sum_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * ψ (a * x ^ 3)‖ ≤ 9 * Real.sqrt p := by
  have he : (∑ x : ZMod p, ψ (a * x ^ 6)) =
      ∑ b : ZMod p, ((quadraticChar (ZMod p) b : ℤ) + (1 : ℂ)) * ψ (a * b ^ 3) := by
    rw [← sum_fiberwise univ (fun x : ZMod p ↦ x ^ 2) (fun x ↦ ψ (a * x ^ 6))]
    apply sum_congr rfl
    intro b _
    rw [← quadratic_cast_card_fibre p hp2]
    calc
      _ = ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ^ 2 = b), ψ (a * b ^ 3) := by
        apply sum_congr rfl
        intro x hx
        rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, (mem_filter.mp hx).2]
      _ = _ := by simp [nsmul_eq_mul]
  have he' : (∑ b : ZMod p, ((quadraticChar (ZMod p) b : ℤ) : ℂ) * ψ (a * b ^ 3)) =
      (∑ x : ZMod p, ψ (a * x ^ 6)) - ∑ x : ZMod p, ψ (a * x ^ 3) := by
    rw [he]
    simp only [add_mul, one_mul, sum_add_distrib, add_sub_cancel_right]
  rw [he']
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ (6 : ℝ) * Real.sqrt p + 3 * Real.sqrt p := by
      exact add_le_add (norm_monomial_additive_sum_le p ψ hψ 6 (by decide) a ha)
        (norm_monomial_additive_sum_le p ψ hψ 3 (by decide) a ha)
    _ = _ := by ring

private def qchar {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℂ :=
  ((quadraticChar (ZMod p) a : ℤ) : ℂ)

private theorem qchar_zero (p : ℕ) [Fact p.Prime] : qchar (0 : ZMod p) = 0 := by
  simp [qchar]

private theorem qchar_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    qchar (a * b) = qchar a * qchar b := by
  simp [qchar, map_mul]

private theorem qchar_sq {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    qchar a ^ 2 = 1 := by
  dsimp [qchar]
  exact_mod_cast quadraticChar_sq_one ha

private theorem norm_qchar_le {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖qchar a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha, qchar_zero]
  · rcases quadraticChar_dichotomy ha with he | he <;> simp [qchar, he]

private theorem conj_qchar {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (qchar a) = qchar a := by simp [qchar]

private theorem qchar_sum_square (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p} (ha : a ≠ 0) :
    (∑ x : ZMod p, ψ (a * x ^ 2)) = qchar a * ∑ x : ZMod p, ψ (x ^ 2) := by
  have hSq (b : ZMod p) (hb : b ≠ 0) : (∑ x : ZMod p, ψ (b * x ^ 2)) =
      ∑ x : ZMod p, qchar x * ψ (b * x) := by
    rw [← sum_fiberwise univ (fun x : ZMod p ↦ x ^ 2) (fun x ↦ ψ (b * x ^ 2))]
    calc
      _ = ∑ x : ZMod p, (qchar x + 1) * ψ (b * x) := by
        apply sum_congr rfl
        intro x _
        change (∑ y ∈ univ.filter (fun y : ZMod p ↦ y ^ 2 = x), ψ (b * y ^ 2)) = _
        rw [← show ((univ.filter fun y : ZMod p ↦ y ^ 2 = x).card : ℂ) = qchar x + 1 from
          quadratic_cast_card_fibre p hp2 x]
        calc
          _ = ∑ y ∈ univ.filter (fun y : ZMod p ↦ y ^ 2 = x), ψ (b * x) := by
            apply sum_congr rfl
            intro y hy
            rw [(mem_filter.mp hy).2]
          _ = _ := by simp [nsmul_eq_mul]
      _ = _ := by
        simp_rw [add_mul, one_mul]
        rw [sum_add_distrib, linear_gauss_sum p ψ hψ, ite_eq_right hb, add_zero]
  have hInv : qchar a⁻¹ = qchar a := by
    calc
      qchar a⁻¹ = qchar a⁻¹ * (qchar a * qchar a) := by rw [← pow_two, qchar_sq ha, mul_one]
      _ = _ := by rw [← mul_assoc, ← qchar_mul, inv_mul_cancel₀ ha]; simp [qchar]
  rw [hSq a ha, ← show (∑ x : ZMod p, ψ ((1 : ZMod p) * x ^ 2)) = ∑ x : ZMod p, ψ (x ^ 2) by simp only [one_mul], hSq 1 one_ne_zero, mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ a⁻¹ (inv_ne_zero ha))]
  apply sum_congr rfl
  intro x _
  change qchar (a⁻¹ * x) * ψ (a * (a⁻¹ * x)) = qchar a * (qchar x * ψ (1 * x))
  rw [qchar_mul, hInv, mul_inv_cancel_left₀ ha, one_mul, mul_assoc]

private theorem additive_complete_square (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p} (ha : a ≠ 0)
    (b c : ZMod p) :
    (∑ x : ZMod p, ψ (a * x ^ 2 + b * x + c)) =
      ψ (c - b ^ 2 / (4 * a)) * qchar a * ∑ x : ZMod p, ψ (x ^ 2) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo
  calc
    _ = ∑ x : ZMod p, ψ (a * (x + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a))) := by
      apply sum_congr rfl
      intro x _
      congr 1
      field_simp
      ring
    _ = ∑ x : ZMod p, ψ (a * x ^ 2 + (c - b ^ 2 / (4 * a))) :=
      Equiv.sum_comp (Equiv.addRight (b / (2 * a))) (fun x ↦ ψ (a * x ^ 2 + (c - b ^ 2 / (4 * a))))
    _ = _ := by
      simp_rw [add_comm (a * _), AddChar.map_add_eq_mul, ← mul_sum]
      rw [qchar_sum_square p hp2 ψ hψ ha, mul_assoc]

private theorem weighted_additive_fourier_norm_sq (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (w : ZMod p → ℂ) :
    (∑ c : ZMod p, ‖∑ x : ZMod p, w x * ψ (c * x)‖ ^ 2) =
      (p : ℝ) * ∑ x : ZMod p, ‖w x‖ ^ 2 := by
  suffices h : (∑ c : ZMod p, ((‖∑ x : ZMod p, w x * ψ (c * x)‖ ^ 2 : ℝ) : ℂ)) =
      (p : ℂ) * ∑ x : ZMod p, ((‖w x‖ ^ 2 : ℝ) : ℂ) by exact_mod_cast h
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
  have hsum (c : ZMod p) : ((∑ x : ZMod p, w x * ψ (c * x)) *
      ∑ y : ZMod p, starRingEnd ℂ (w y * ψ (c * y))) =
        ∑ x : ZMod p, ∑ y : ZMod p, (w x * starRingEnd ℂ (w y)) * ψ ((x - y) * c) := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [map_mul, ← AddChar.map_neg_eq_conj]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hsum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  simp_rw [← mul_sum, linear_gauss_sum p ψ hψ]
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single x]
  · simp [mul_comm]
  · intro y _ hy
    rw [ite_eq_right (sub_ne_zero.mpr hy.symm), mul_zero]
  · simp

private def cubicFiber {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a s : ZMod p) : ℂ :=
  ∑ x : ZMod p, ∑ y : ZMod p, ψ (a * (x ^ 3 + y ^ 3 + (s - x - y) ^ 3))

private theorem sum_cubic_cube_eq (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (a c : ZMod p) :
    (∑ x : ZMod p, ψ (a * x ^ 3 + c * x)) ^ 3 =
      ∑ s : ZMod p, cubicFiber ψ a s * ψ (c * s) := by
  rw [pow_succ, pow_two, sum_mul_sum, sum_mul]
  simp_rw [cubicFiber, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ z : ZMod p, ψ (a * (x ^ 3 + y ^ 3 + z ^ 3) + c * (x + y + z)) := by
      apply sum_congr rfl
      intro z _
      simp_rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ s : ZMod p, ψ (a * (x ^ 3 + y ^ 3 + (s - x - y) ^ 3)) * ψ (c * s) := by
      rw [← Equiv.sum_comp (Equiv.subRight (x + y))]
      apply sum_congr rfl
      intro s _
      rw [← AddChar.map_add_eq_mul]
      change ψ (a * (x ^ 3 + y ^ 3 + (s - (x + y)) ^ 3) + c * (x + y + (s - (x + y)))) = _
      congr 1
      ring

private def cubicFiberResidual {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (k s : ZMod p) : ℂ :=
  ∑ r : ZMod p, qchar r * ψ (k * r * (2 * s - r) ^ 2)

private theorem cubicFiber_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p}
    (ha : 3 * a ≠ 0) (s : ZMod p) :
    cubicFiber ψ a s =
      ψ (a * s ^ 3) * ((p : ℂ) + qchar (3 * a) * (∑ x : ZMod p, ψ (x ^ 2)) *
        cubicFiberResidual ψ (-3 * a / 4) s) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo
  have hr : cubicFiber ψ a s = ψ (a * s ^ 3) *
      ∑ r : ZMod p, ∑ w : ZMod p, ψ ((3 * a * r) * w ^ 2 - (3 * a * r * (2 * s - r)) * w) := by
    unfold cubicFiber
    rw [mul_sum]
    have hlhs (x : ZMod p) :
        (∑ y : ZMod p, ψ (a * (x ^ 3 + y ^ 3 + (s - x - y) ^ 3))) =
          ∑ r : ZMod p, ψ (a * (x ^ 3 + (r - x) ^ 3 + (s - r) ^ 3)) := by
      rw [← Equiv.sum_comp (Equiv.subRight x)]
      apply sum_congr rfl
      intro r _
      congr 1
      change a * (x ^ 3 + (r - x) ^ 3 + (s - x - (r - x)) ^ 3) = _
      ring
    simp_rw [hlhs]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [mul_sum, ← Equiv.sum_comp (Equiv.subLeft s)]
    apply sum_congr rfl
    intro w _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change a * ((s - w) ^ 3 + (r - (s - w)) ^ 3 + (s - r) ^ 3) = _
    ring
  rw [hr]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  have hc (r : ZMod p) (hr : r ≠ 0) :
      (∑ w : ZMod p, ψ ((3 * a * r) * w ^ 2 - (3 * a * r * (2 * s - r)) * w)) =
        (qchar (3 * a) * (∑ x : ZMod p, ψ (x ^ 2))) *
          (qchar r * ψ ((-3 * a / 4) * r * (2 * s - r) ^ 2)) := by
    have hn := mul_ne_zero ha hr
    have hform (w : ZMod p) : 3 * a * r * w ^ 2 - 3 * a * r * (2 * s - r) * w =
        3 * a * r * w ^ 2 + -(3 * a * r * (2 * s - r)) * w + 0 := by ring
    simp_rw [hform]
    rw [additive_complete_square p hp2 ψ hψ hn]
    have he : (0 : ZMod p) - (-(3 * a * r * (2 * s - r))) ^ 2 / (4 * (3 * a * r)) =
        (-3 * a / 4) * r * (2 * s - r) ^ 2 := by
      field_simp
      ring
    rw [he, qchar_mul]
    ring
  have hzero : (∑ w : ZMod p, ψ ((3 * a * (0 : ZMod p)) * w ^ 2 -
      (3 * a * (0 : ZMod p) * (2 * s - 0)) * w)) = (p : ℂ) := by
    simp [ZMod.card, nsmul_eq_mul]
  rw [hzero, add_comm]
  congr 1
  have hRes : cubicFiberResidual ψ (-3 * a / 4) s = ∑ r ∈ univ.erase (0 : ZMod p),
      qchar r * ψ ((-3 * a / 4) * r * (2 * s - r) ^ 2) := by
    unfold cubicFiberResidual
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), qchar_zero, zero_mul, add_zero]
  rw [hRes, mul_sum]
  exact sum_congr rfl fun r hm ↦ hc r (mem_erase.mp hm).1

private def cubicCross {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (k : ZMod p) : ℂ :=
  ∑ r : ZMod p, ∑ u : ZMod p, qchar ((r - u) * r * u) * ψ (-k * (r - u) * r * u)

private theorem norm_cubicCross_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {k : ZMod p} (hk : k ≠ 0) :
    ‖cubicCross ψ k‖ ≤ (p : ℝ) * (9 * Real.sqrt p) := by
  have hsum : cubicCross ψ k = ∑ u : ZMod p, ∑ h : ZMod p,
      qchar (h * (h + u) * u) * ψ (-k * h * (h + u) * u) := by
    unfold cubicCross
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← Equiv.sum_comp (Equiv.addRight u)]
    apply sum_congr rfl
    intro h _
    change qchar ((h + u - u) * (h + u) * u) * ψ (-k * (h + u - u) * (h + u) * u) = _
    simp
  rw [hsum, sum_comm]
  have hscale (h : ZMod p) :
      (∑ u : ZMod p, qchar (h * (h + u) * u) * ψ (-k * h * (h + u) * u)) =
        ∑ z : ZMod p, qchar h * qchar ((1 + z) * z) * ψ ((-k * ((1 + z) * z)) * h ^ 3) := by
    by_cases hh : h = 0
    · simp [hh, qchar_zero]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ h hh)]
    apply sum_congr rfl
    intro z _
    change qchar (h * (h + h * z) * (h * z)) * ψ (-k * h * (h + h * z) * (h * z)) = _
    have he : h * (h + h * z) * (h * z) = h ^ 3 * ((1 + z) * z) := by ring
    have hq : qchar (h ^ 3) = qchar h := by
      rw [pow_succ, qchar_mul, pow_two, qchar_mul, ← pow_two, qchar_sq hh, one_mul]
    rw [he, qchar_mul, hq]
    congr 1
    congr 1
    ring
  simp_rw [hscale]
  rw [sum_comm]
  have hfac (z : ZMod p) :
      (∑ h : ZMod p, qchar h * qchar ((1 + z) * z) * ψ ((-k * ((1 + z) * z)) * h ^ 3)) =
      qchar ((1 + z) * z) * ∑ h : ZMod p, qchar h * ψ ((-k * ((1 + z) * z)) * h ^ 3) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfac]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z : ZMod p, (9 * Real.sqrt (p : ℝ)) := by
      apply sum_le_sum
      intro z _
      by_cases hz : (1 + z) * z = 0
      · simp [hz, qchar_zero, Real.sqrt_nonneg]
      rw [norm_mul]
      have hT := norm_quadratic_twisted_cubic_additive_sum_le p hp2 ψ hψ _
        (mul_ne_zero (neg_ne_zero.mpr hk) hz)
      exact (mul_le_mul_of_nonneg_right (norm_qchar_le _) (norm_nonneg _)).trans
        (by simpa only [one_mul, qchar] using hT)
    _ = _ := by simp [ZMod.card, nsmul_eq_mul]

private theorem cubicFiberResidual_sum_norm_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {k : ZMod p} (hk : k ≠ 0) :
    (∑ s : ZMod p, ‖cubicFiberResidual ψ k s‖ ^ 2) ≤ 10 * (p : ℝ) ^ 2 := by
  let G := ∑ x : ZMod p, ψ (x ^ 2)
  have hG : ‖G‖ = Real.sqrt p := by
    simpa [G] using quadratic_gauss_norm p ψ hψ hp2 1 0 one_ne_zero
  let T := cubicFiberResidual ψ k
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hd (s : ZMod p) : ((‖T s‖ ^ 2 : ℝ) : ℂ) = ∑ r : ZMod p, ∑ u : ZMod p,
      qchar (r * u) * ψ (k * (r - u) * (2 * s - r - u) ^ 2 - k * (r - u) * r * u) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [T, cubicFiberResidual, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro u _
    simp only [map_mul, conj_qchar, ← AddChar.map_neg_eq_conj]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← qchar_mul]
    congr 2
    ring
  have hs : (∑ s : ZMod p, ((‖T s‖ ^ 2 : ℝ) : ℂ)) =
      (p : ℂ) * (∑ r : ZMod p, qchar (r * r)) + qchar k * G * cubicCross ψ k := by
    simp_rw [hd]
    rw [sum_comm]
    conv_lhs =>
      enter [2, r]
      rw [sum_comm]
    have hphase (r u : ZMod p) :
        (∑ s : ZMod p, qchar (r * u) *
            ψ (k * (r - u) * (2 * s - r - u) ^ 2 - k * (r - u) * r * u)) =
        (if r = u then (p : ℂ) * qchar (r * r) else 0) +
          qchar k * G * (qchar ((r - u) * r * u) * ψ (-k * (r - u) * r * u)) := by
      by_cases hru : r = u
      · subst u
        simp [ZMod.card, nsmul_eq_mul, qchar_zero]
      rw [ite_eq_right hru, zero_add]
      let φ : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ 2 htwo).trans (Equiv.subRight (r + u))
      have hφ (s : ZMod p) : φ s = 2 * s - r - u := by
        change 2 * s - (r + u) = _
        ring
      simp_rw [← hφ, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_right_comm (qchar _), ← mul_sum]
      rw [Equiv.sum_comp φ (fun i ↦ ψ (k * (r + -u) * i ^ 2) * ψ (-(k * (r + -u) * r * u))), ← sum_mul]
      have hkru : k * (r + -u) ≠ 0 := mul_ne_zero hk (by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr hru)
      rw [qchar_sum_square p hp2 ψ hψ hkru, qchar_mul]
      simp only [G, ← sub_eq_add_neg, qchar_mul]
      have he : -(k * (r - u) * r * u) = -k * (r - u) * r * u := by ring
      rw [he]
      ring
    simp_rw [hphase, sum_add_distrib, ← mul_sum]
    rw [cubicCross]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [sum_eq_single r]
    · simp
    · intro u _ hu
      rw [ite_eq_right hu.symm]
    · simp
  have hdiag : ‖∑ r : ZMod p, qchar (r * r)‖ ≤ (p : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r : ZMod p, (1 : ℝ) := sum_le_sum fun r _ ↦ norm_qchar_le (r * r)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ ∑ s : ZMod p, ‖T s‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  change (∑ s : ZMod p, ‖T s‖ ^ 2) ≤ _
  have hnorm : ‖((∑ s : ZMod p, ‖T s‖ ^ 2 : ℝ) : ℂ)‖ = ∑ s : ZMod p, ‖T s‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [← hnorm, Complex.ofReal_sum, hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hG]
  have hmult := mul_le_mul_of_nonneg_right (norm_qchar_le k) (Real.sqrt_nonneg (p : ℝ))
  calc
    _ ≤ (p : ℝ) * p + Real.sqrt p * ((p : ℝ) * (9 * Real.sqrt p)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hdiag hp)
        (mul_le_mul (by simpa only [one_mul] using hmult)
          (norm_cubicCross_le p hp2 ψ hψ hk) (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      have hsq := Real.sq_sqrt hp
      nlinarith

private theorem cubic_additive_sixth_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p} (ha : 3 * a ≠ 0) :
    (∑ c : ZMod p, ‖∑ x : ZMod p, ψ (a * x ^ 3 + c * x)‖ ^ 6) ≤ 22 * (p : ℝ) ^ 4 := by
  let G := ∑ x : ZMod p, ψ (x ^ 2)
  have hG : ‖G‖ = Real.sqrt p := by
    simpa [G] using quadratic_gauss_norm p ψ hψ hp2 1 0 one_ne_zero
  let k : ZMod p := -3 * a / 4
  have hk : k ≠ 0 := by
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
    have hfour : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by ring]
      exact mul_ne_zero htwo htwo
    have hn : -3 * a ≠ 0 := by simpa only [neg_mul, neg_ne_zero] using ha
    exact div_ne_zero hn hfour
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hnorm (c : ZMod p) : ‖∑ x : ZMod p, ψ (a * x ^ 3 + c * x)‖ ^ 6 =
      ‖∑ s : ZMod p, cubicFiber ψ a s * ψ (c * s)‖ ^ 2 := by
    rw [← sum_cubic_cube_eq, norm_pow, ← pow_mul]
  simp_rw [hnorm]
  rw [weighted_additive_fourier_norm_sq p ψ hψ]
  have hbound (s : ZMod p) :
      ‖cubicFiber ψ a s‖ ^ 2 ≤ 2 * (p : ℝ) ^ 2 +
        2 * p * ‖cubicFiberResidual ψ k s‖ ^ 2 := by
    rw [cubicFiber_eq p hp2 ψ hψ ha, norm_mul, AddChar.norm_apply, one_mul]
    have hb := norm_add_le (p : ℂ) (qchar (3 * a) * G * cubicFiberResidual ψ k s)
    rw [norm_mul, norm_mul, Complex.norm_natCast, hG] at hb
    have hb' : ‖(p : ℂ) + qchar (3 * a) * G * cubicFiberResidual ψ k s‖ ≤
        p + Real.sqrt p * ‖cubicFiberResidual ψ k s‖ := by
      refine hb.trans (add_le_add_right ?_ _)
      calc
        ‖qchar (3 * a)‖ * Real.sqrt p * ‖cubicFiberResidual ψ k s‖ ≤
            1 * Real.sqrt p * ‖cubicFiberResidual ψ k s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_qchar_le _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb' _).trans ?_
    calc
      _ ≤ 2 * (p : ℝ) ^ 2 + 2 * (Real.sqrt p * ‖cubicFiberResidual ψ k s‖) ^ 2 := by
        nlinarith [sq_nonneg ((p : ℝ) - Real.sqrt p * ‖cubicFiberResidual ψ k s‖)]
      _ = _ := by rw [mul_pow, Real.sq_sqrt hp]; ring
  calc
    _ ≤ (p : ℝ) * ∑ s : ZMod p,
        (2 * (p : ℝ) ^ 2 + 2 * p * ‖cubicFiberResidual ψ k s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ hbound s) hp
    _ = (p : ℝ) * ((p : ℝ) * (2 * (p : ℝ) ^ 2) +
        2 * p * ∑ s : ZMod p, ‖cubicFiberResidual ψ k s‖ ^ 2) := by
      simp_rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum]
    _ ≤ (p : ℝ) * ((p : ℝ) * (2 * (p : ℝ) ^ 2) + 2 * p * (10 * (p : ℝ) ^ 2)) := by
      gcongr
      exact cubicFiberResidual_sum_norm_sq p hp2 ψ hψ hk
    _ = _ := by ring

theorem norm_additive_cubic_pow_six_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p} (ha : 3 * a ≠ 0)
    (b c : ZMod p) :
    ‖∑ x : ZMod p, ψ (a * x ^ 3 + b * x ^ 2 + c * x)‖ ^ 6 ≤ 22 * (p : ℝ) ^ 4 := by
  let t : ZMod p := b / (3 * a)
  have he (x : ZMod p) : a * (x - t) ^ 3 + b * (x - t) ^ 2 + c * (x - t) =
      a * x ^ 3 + (3 * a * t ^ 2 - 2 * b * t + c) * x + (-a * t ^ 3 + b * t ^ 2 - c * t) := by
    have ht : 3 * a * t = b := by
      dsimp [t]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha]
    calc
      _ = a * x ^ 3 + (3 * a * t ^ 2 - 2 * b * t + c) * x +
          (-a * t ^ 3 + b * t ^ 2 - c * t) + (b - 3 * a * t) * x ^ 2 := by ring
      _ = _ := by rw [ht, sub_self, zero_mul, add_zero]
  rw [← Equiv.sum_comp (Equiv.subRight t)
    (fun x : ZMod p ↦ ψ (a * x ^ 3 + b * x ^ 2 + c * x))]
  change ‖∑ x : ZMod p, ψ (a * (x - t) ^ 3 + b * (x - t) ^ 2 + c * (x - t))‖ ^ 6 ≤ _
  simp_rw [he, AddChar.map_add_eq_mul _ (_ + _) (-a * t ^ 3 + b * t ^ 2 - c * t), ← sum_mul]
  rw [norm_mul, AddChar.norm_apply, mul_one]
  let c' := 3 * a * t ^ 2 - 2 * b * t + c
  exact (single_le_sum (f := fun j : ZMod p ↦ ‖∑ x : ZMod p, ψ (a * x ^ 3 + j * x)‖ ^ 6)
    (fun j _ ↦ pow_nonneg (norm_nonneg _) _) (mem_univ c')).trans
      (cubic_additive_sixth_moment p hp2 ψ hψ ha)

end

end GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

namespace GoldbachBurgessPrimePower
noncomputable section

private theorem eval_add_of_fourth_eq_zero {R : Type*} [CommRing R] (F : R[X])
    {x y : R} (hy : y ^ 4 = 0) :
    F.eval (x + y) = F.eval x + F.derivative.eval x * y + (hasseDeriv 2 F).eval x * y ^ 2 +
      (hasseDeriv 3 F).eval x * y ^ 3 := by
  rw [add_comm x y, ← Polynomial.taylor_eval, (taylor x F).eval_eq_sum_range'
    (n := (taylor x F).natDegree + 4) (by omega) y,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have htail (j : ℕ) : y ^ (j + 1 + 1 + 1 + 1) = 0 := by
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega, pow_add, hy, mul_zero]
  simp [htail, taylor_coeff]
  ring

private def quarticSecond {q : ℕ} (f g : (ZMod q)[X]) (x : ZMod q) : ZMod q :=
  (hasseDeriv 2 f).eval x * (f.eval x)⁻¹ - (hasseDeriv 2 g).eval x * (g.eval x)⁻¹ -
    (g.derivative.eval x * (g.eval x)⁻¹) * logarithmicSlope f g x

private def quarticThird {q : ℕ} (f g : (ZMod q)[X]) (x : ZMod q) : ZMod q :=
  (hasseDeriv 3 f).eval x * (f.eval x)⁻¹ - (hasseDeriv 3 g).eval x * (g.eval x)⁻¹ -
    (hasseDeriv 2 g).eval x * (g.eval x)⁻¹ * logarithmicSlope f g x -
    (g.derivative.eval x * (g.eval x)⁻¹) * quarticSecond f g x

private theorem rationalValue_quartic_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : (ZMod q)[X]) {x y : ZMod q} (hy : y ^ 4 = 0)
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    rationalValue χ f g (x + y) =
      χ (1 + y * logarithmicSlope f g x + y ^ 2 * quarticSecond f g x +
        y ^ 3 * quarticThird f g x) * rationalValue χ f g x := by
  let A (F : (ZMod q)[X]) := F.derivative.eval x * (F.eval x)⁻¹
  let B (F : (ZMod q)[X]) := (hasseDeriv 2 F).eval x * (F.eval x)⁻¹
  let C₃ (F : (ZMod q)[X]) := (hasseDeriv 3 F).eval x * (F.eval x)⁻¹
  let Q (F : (ZMod q)[X]) := 1 + y * A F + y ^ 2 * B F + y ^ 3 * C₃ F
  let Q' := 1 + y * logarithmicSlope f g x + y ^ 2 * quarticSecond f g x +
      y ^ 3 * quarticThird f g x
  have he (F : (ZMod q)[X]) (hF : IsUnit (F.eval x)) : F.eval (x + y) = F.eval x * Q F := by
    rw [eval_add_of_fourth_eq_zero F hy]
    have h := ZMod.mul_inv_of_unit _ hF
    dsimp only [Q, A, B, C₃]
    linear_combination -(y * F.derivative.eval x + y ^ 2 * (hasseDeriv 2 F).eval x +
      y ^ 3 * (hasseDeriv 3 F).eval x) * h
  have hmain : Q' * Q g = Q f := by
    dsimp only [Q', Q]
    change (1 + y * (A f - A g) + y ^ 2 * (B f - B g - A g * (A f - A g)) +
        y ^ 3 * (C₃ f - C₃ g - B g * (A f - A g) - A g * (B f - B g - A g * (A f - A g)))) *
        (1 + y * A g + y ^ 2 * B g + y ^ 3 * C₃ g) = _
    have h₅ : y ^ 5 = 0 := by rw [pow_succ, hy, zero_mul]
    have h₆ : y ^ 6 = 0 := by rw [pow_succ, h₅, zero_mul]
    linear_combination
      ((A f - A g) * C₃ g + (B f - B g - A g * (A f - A g)) * B g +
        (C₃ f - C₃ g - B g * (A f - A g) - A g * (B f - B g - A g * (A f - A g))) * A g) * hy +
      ((B f - B g - A g * (A f - A g)) * C₃ g +
        (C₃ f - C₃ g - B g * (A f - A g) - A g * (B f - B g - A g * (A f - A g))) * B g) * h₅ +
      ((C₃ f - C₃ g - B g * (A f - A g) - A g * (B f - B g - A g * (A f - A g))) * C₃ g) * h₆
  have hUnit : IsUnit (Q g) := by
    rw [show Q g = 1 + y * (A g + y * B g + y ^ 2 * C₃ g) by dsimp only [Q]; ring]
    exact IsNilpotent.isUnit_one_add ⟨4, by rw [mul_pow, hy, zero_mul]⟩
  unfold rationalValue
  rw [he f hf, he g hg, ← hmain, map_mul, map_mul, map_mul]
  have hq : χ (Q g) * χ⁻¹ (Q g) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hUnit]
  change (χ (f.eval x) * (χ Q' * χ (Q g))) * (χ⁻¹ (g.eval x) * χ⁻¹ (Q g)) = _
  linear_combination χ (f.eval x) * χ Q' * χ⁻¹ (g.eval x) * hq

private theorem quarticSecond_wronskian {q : ℕ} (f g : (ZMod q)[X]) {x : ZMod q}
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    2 * quarticSecond f g x * (f.eval x * g.eval x) =
      (criticalWronskian f g).derivative.eval x -
        2 * (g.derivative.eval x * f.eval x) * logarithmicSlope f g x := by
  have h₂ (F : (ZMod q)[X]) : 2 * (hasseDeriv 2 F).eval x =
      F.derivative.derivative.eval x := by
    have he := congrFun (factorial_smul_hasseDeriv (R := ZMod q) (k := 2)) F
    have h := congrArg (eval x) he
    simpa [Function.iterate_succ_apply, Nat.factorial, two_nsmul, two_mul] using h
  simp only [criticalWronskian, derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul,
    quarticSecond]
  have hf' := ZMod.inv_mul_of_unit _ hf
  have hg' := ZMod.inv_mul_of_unit _ hg
  linear_combination (2 * (hasseDeriv 2 f).eval x * g.eval x) * hf' -
    (2 * ((hasseDeriv 2 g).eval x + g.derivative.eval x * logarithmicSlope f g x) * f.eval x) * hg' +
    g.eval x * h₂ f - f.eval x * h₂ g

private theorem quarticThird_ne_zero_of_stationary {p q : ℕ} [Fact p.Prime]
    (E : ZMod q →+* ZMod p) (f g : (ZMod q)[X]) (x : ZMod q)
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x))
    (hdegf : (f.map E).natDegree ≤ 3) (hdegg : (g.map E).natDegree ≤ 3)
    (hW : (criticalWronskian f g).map E ≠ 0)
    (h1 : E (logarithmicSlope f g x) = 0) (h2 : E (quarticSecond f g x) = 0) :
    E (quarticThird f g x) ≠ 0 := by
  intro h3
  let F := f.map E
  let G := g.map E
  let z := E x
  let h := C ((F.eval z)⁻¹) * F - C ((G.eval z)⁻¹) * G
  have hf₀ : F.eval z ≠ 0 := by simpa [F, z, eval_map_apply] using (hf.map E).ne_zero
  have hg₀ : G.eval z ≠ 0 := by simpa [G, z, eval_map_apply] using (hg.map E).ne_zero
  have hInv (u : ZMod q) (hu : IsUnit u) : E u⁻¹ = (E u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
  have h0 : h.eval z = 0 := by
    simp [h, inv_mul_cancel₀ hf₀, inv_mul_cancel₀ hg₀]
  have h1' : h.derivative.eval z = 0 := by
    dsimp only [logarithmicSlope] at h1
    simp only [h, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, eval_sub,
      eval_mul, eval_C]
    simp only [map_sub, map_mul, hInv _ hf, hInv _ hg, ← eval_map_apply, ← derivative_map] at h1
    simpa [F, G, z, mul_comm] using h1
  have h2' : (hasseDeriv 2 h).eval z = 0 := by
    simp only [quarticSecond, map_sub, map_mul, h1, mul_zero, sub_zero, hInv _ hf, hInv _ hg,
      ← eval_map_apply, ← hasseDeriv_map] at h2
    simp only [h, ← smul_eq_C_mul, map_sub, map_smul, eval_sub, eval_smul]
    simpa [F, G, z, mul_comm] using h2
  have h3' : (hasseDeriv 3 h).eval z = 0 := by
    simp only [quarticThird, map_sub, map_mul, h1, h2, mul_zero, sub_zero, hInv _ hf, hInv _ hg,
      ← eval_map_apply, ← hasseDeriv_map] at h3
    simp only [h, ← smul_eq_C_mul, map_sub, map_smul, eval_sub, eval_smul]
    simpa [F, G, z, mul_comm] using h3
  have hdeg : h.natDegree ≤ 3 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans hdegf) ((natDegree_C_mul_le _ _).trans hdegg)
  have ht : taylor z h = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n ≤ 3
    · interval_cases n
      · rwa [taylor_coeff_zero]
      · rwa [taylor_coeff_one]
      · rwa [taylor_coeff]
      · rwa [taylor_coeff]
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
  have he := (taylor_eq_zero z h).mp ht
  have he' := sub_eq_zero.mp he
  have hW' : criticalWronskian F G = 0 := by
    have hF : F = C (F.eval z * (G.eval z)⁻¹) * G := by
      calc
        F = C (F.eval z) * (C ((F.eval z)⁻¹) * F) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hf₀, map_one, one_mul]
        _ = _ := by rw [he', ← mul_assoc, ← map_mul]
    rw [hF]
    simp only [criticalWronskian, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  exact hW (by simpa [criticalWronskian, Polynomial.map_sub, Polynomial.map_mul, ← derivative_map,
    F, G] using hW')

private theorem quartic_cast_nat_ne_zero {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))

private theorem quartic_fin_sum (p : ℕ) [NeZero p] {M : Type*} [AddCommMonoid M]
    (F : ZMod p → M) : (∑ i : Fin p, F (i.val : ZMod p)) = ∑ u : ZMod p, F u := by
  have h := Equiv.sum_comp (ZMod.finEquiv p).toEquiv F
  change (∑ i : Fin p, F (ZMod.finEquiv p i)) = _ at h
  have he (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt i.isLt]
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  simpa only [he] using h

private theorem norm_additive_cubic_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) {a : ZMod p} (ha : 3 * a ≠ 0)
    (b c : ZMod p) :
    ‖∑ x : ZMod p, ψ (a * x ^ 3 + b * x ^ 2 + c * x)‖ ≤ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hp, show (2 : ℝ) / 3 * (6 : ℕ) = (4 : ℝ) by norm_num]
  have he : (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  rw [he]
  have h22 : (22 : ℝ) ≤ 2 ^ (6 : ℕ) := by norm_num
  exact (norm_additive_cubic_pow_six_le p hp2 ψ hψ ha b c).trans
    (mul_le_mul_of_nonneg_right h22 (pow_nonneg hp _))

theorem norm_rational_prime_fourth_singular_block_le {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (χ : DirichletCharacter ℂ (p ^ 4)) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ 4))[X]) (x : ZMod (p ^ 4))
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x))
    (hdegf : (f.map (lastLayerReduction p 3)).natDegree ≤ 3)
    (hdegg : (g.map (lastLayerReduction p 3)).natDegree ≤ 3)
    (hW : (criticalWronskian f g).map (lastLayerReduction p 3) ≠ 0)
    (hLin : p ^ 2 ∣ (logarithmicSlope f g x).val)
    (hDer : (lastLayerReduction p 3) ((criticalWronskian f g).derivative.eval x) = 0) :
    ‖∑ v : Fin p, rationalValue χ f g (x + p * (v.val : ZMod (p ^ 4)))‖ ≤
      2 * (p : ℝ) ^ ((2 : ℝ) / 3) := by
  let pPrime : p.Prime := Fact.out
  let _ : NeZero (p ^ 4) := ⟨pow_ne_zero _ pPrime.ne_zero⟩
  let E := lastLayerReduction p 3
  let R := ZMod (p ^ 4)
  let ψ := lastLayerChar pPrime (by decide : 0 < 3) χ
  have hψ : ψ.IsPrimitive := lastLayerChar_isPrimitive pPrime _ χ hχ
  obtain ⟨A, hA⟩ := hLin
  have hLA : logarithmicSlope f g x = (p : R) ^ 2 * (A : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hA, ZMod.natCast_zmod_val]
  have h1 : E (logarithmicSlope f g x) = 0 := by
    rw [hLA, map_mul, map_pow, map_natCast, ZMod.natCast_self]
    simp
  have h2 : E (quarticSecond f g x) = 0 := by
    change E ((criticalWronskian f g).derivative.eval x) = 0 at hDer
    have he := congrArg E (quarticSecond_wronskian f g hf hg)
    simp only [map_mul, map_sub, map_ofNat, h1, hDer, mul_zero, sub_zero] at he
    exact ((mul_eq_zero.mp he).resolve_right (mul_ne_zero (hf.map E).ne_zero (hg.map E).ne_zero)
      |> mul_eq_zero.mp).resolve_left (quartic_cast_nat_ne_zero (by decide) (by omega : 2 < p))
  have h3 : E (quarticThird f g x) ≠ 0 :=
    quarticThird_ne_zero_of_stationary E f g x hf hg hdegf hdegg hW h1 h2
  have hDiv : p ∣ (quarticSecond f g x).val :=
    (zmod_castHom_eq_zero_iff_dvd_val (dvd_pow_self p (by decide : 4 ≠ 0)) _).mp h2
  obtain ⟨B, hB⟩ := hDiv
  have hLB : quarticSecond f g x = (p : R) * (B : R) := by
    rw [← Nat.cast_mul, ← hB, ZMod.natCast_zmod_val]
  let C₃ := quarticThird f g x
  have hSum : (∑ v : Fin p, rationalValue χ f g (x + p * (v.val : R))) =
      rationalValue χ f g x * ∑ v : ZMod p, ψ (E C₃ * v ^ 3 + (B : ZMod p) * v ^ 2 +
        (A : ZMod p) * v) := by
    rw [← quartic_fin_sum, mul_sum]
    apply sum_congr rfl
    intro v _
    let z : R := v.val
    have hp4 : (p : R) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hz : (((p : R) * z) ^ 4) = 0 := by rw [mul_pow, hp4, zero_mul]
    rw [rationalValue_quartic_shift χ f g hz hf hg, hLA, hLB]
    have he : 1 + ((p : R) * z) * (p ^ 2 * A) + (p * z) ^ 2 * (p * B) + (p * z) ^ 3 * C₃ =
        1 + (↑(p ^ 3 : ℕ) : R) * (C₃ * z ^ 3 + (B : R) * z ^ 2 + (A : R) * z) := by
      rw [Nat.cast_pow]
      ring
    have hphase : ψ (E (C₃ * z ^ 3 + (B : R) * z ^ 2 + (A : R) * z)) =
        χ (1 + (↑(p ^ 3 : ℕ) : R) * (C₃ * z ^ 3 + (B : R) * z ^ 2 + (A : R) * z)) :=
      lastLayerChar_apply_reduction pPrime _ χ _
    change χ _ * rationalValue χ f g x = _
    rw [he, ← hphase, mul_comm]
    congr 2
    simp only [map_add, map_mul, map_pow, map_natCast, z]
  change ‖∑ v : Fin p, rationalValue χ f g (x + p * (v.val : R))‖ ≤ _
  rw [hSum, norm_mul]
  have ⟨hB1, hB2⟩ : p ≠ 2 ∧ (3 : ZMod p) ≠ 0 := ⟨by omega, quartic_cast_nat_ne_zero (by decide) hp⟩
  have hgauss := norm_additive_cubic_le p hB1 ψ hψ (mul_ne_zero hB2 h3) (B : ZMod p) (A : ZMod p)
  exact (mul_le_mul_of_nonneg_right (norm_rationalValue_le_one χ f g x) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hgauss)

theorem norm_rational_prime_fourth_le {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (χ : DirichletCharacter ℂ (p ^ 4)) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ 4))[X])
    (hdegf : (f.map (lastLayerReduction p 3)).natDegree ≤ 3)
    (hdegg : (g.map (lastLayerReduction p 3)).natDegree ≤ 3)
    (hW : (criticalWronskian f g).map (lastLayerReduction p 3) ≠ 0) :
    let _ : NeZero (p ^ 4) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ 4), rationalValue χ f g x‖ ≤
      ((criticalWronskian f g).map (lastLayerReduction p 3)).natDegree *
        ((p : ℝ) ^ 2 * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))) := by
  let pp : p.Prime := Fact.out
  let _ : NeZero (p ^ 4) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let R := ZMod (p ^ 4)
  let E := lastLayerReduction p 3
  let F := ZMod.castHom (Nat.pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
  let G := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let W := criticalWronskian f g
  let P := W.map E
  let Q := W.map F
  have hComp : G.comp F = E := Subsingleton.elim _ _
  have hQP : Q.map G = P := by simp [Q, P, Polynomial.map_map, hComp]
  let S (x : R) : Prop := IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ 2 ∣ (logarithmicSlope f g x).val
  let x (u v : Fin p) : R := (u.val : R) + p * (v.val : R)
  have hE (u v : Fin p) : E (x u v) = (u.val : ZMod p) := by
    simp only [x, map_natCast, map_add, map_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hF (u v : Fin p) : F (x u v) = (u.val : ZMod (p ^ 2)) + p * (v.val : ZMod (p ^ 2)) := by
    simp only [x, map_natCast, map_add, map_mul]
  have hUnit (K : R[X]) (y : R) : IsUnit (K.eval y) ↔ (K.map E).eval (E y) ≠ 0 := by
    rw [eval_map_apply]
    constructor
    · intro hy
      exact (hy.map E).ne_zero
    · intro hy
      rw [← ZMod.natCast_zmod_val (K.eval y), ZMod.isUnit_natCast_iff_not_dvd_pow pp (by decide)]
      rw [← ZMod.natCast_zmod_val (K.eval y), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hy
      exact hy
  have hSupport (y : R) : S y ↔ (f.map E).eval (E y) ≠ 0 ∧ (g.map E).eval (E y) ≠ 0 ∧
      Q.IsRoot (F y) := by
    unfold S
    rw [← hUnit, ← hUnit]
    refine and_congr_right fun hf => and_congr_right fun hg => ?_
    change _ ↔ (W.map F).eval (F y) = 0
    rw [eval_map_apply]
    change _ ↔ ZMod.castHom (Nat.pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2)) (W.eval y) = 0
    rw [zmod_castHom_eq_zero_iff_dvd_val]
    exact (wronskian_dvd_iff_slope_dvd (Nat.pow_dvd_pow p (by decide : 2 ≤ 4)) f g y hf hg).symm
  have hRoot (u v : Fin p) (hy : S (x u v)) : P.IsRoot (u.val : ZMod p) := by
    have he := congrArg G (show Q.eval (F (x u v)) = 0 from ((hSupport _).mp hy).2.2)
    rw [← eval_map_apply, ← RingHom.comp_apply, hComp, hQP, hE, map_zero] at he
    exact he
  have hF_inj (u : Fin p) : Function.Injective fun v : Fin p ↦ F (x u v) := by
    intro v w h
    change F (x u v) = F (x u w) at h
    rw [hF, hF, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add] at h
    have hlt (z : Fin p) : u.val + p * z.val < p ^ 2 := by
      calc
        _ < p + p * z.val := Nat.add_lt_add_right u.isLt _
        _ = p * (z.val + 1) := by ring
        _ ≤ p ^ 2 := by rw [pow_two]; gcongr; exact z.isLt
    have hn := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt v), ZMod.val_natCast_of_lt (hlt w)] at hn
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left pp.pos (Nat.add_left_cancel hn))
  have hSimple (u : Fin p) (hu : P.derivative.eval (u.val : ZMod p) ≠ 0) :
      ‖∑ v : Fin p, if S (x u v) then rationalValue χ f g (x u v) else 0‖ ≤ 1 := by
    classical
    by_cases hEx : ∃ v, S (x u v)
    · obtain ⟨w, hw⟩ := hEx
      rw [sum_eq_single w]
      · rw [ite_eq_left hw]
        exact norm_rationalValue_le_one χ f g _
      · intro v _ hv
        apply ite_eq_right
        intro hs
        apply hv
        apply hF_inj u
        refine primePower_simpleRoot_unique (by decide : 0 < 2) Q
          ((hSupport _).mp hs).2.2 ((hSupport _).mp hw).2.2 ?_ ?_
        · change G (F (x u v)) = G (F (x u w))
          rw [← RingHom.comp_apply, ← RingHom.comp_apply, hComp, hE, hE]
        · change G (Q.derivative.eval (F (x u w))) ≠ 0
          rw [← eval_map_apply, ← derivative_map, hQP, ← RingHom.comp_apply, hComp, hE]
          exact hu
      · simp
    · simp [not_exists.mp hEx]
  have hLift (u v : Fin p) (hu : P.derivative.eval (u.val : ZMod p) = 0) :
      S (x u v) ↔ S (x u 0) := by
    let y : ZMod (p ^ 2) := (u.val : ZMod (p ^ 2))
    have hy : G y = (u.val : ZMod p) := map_natCast _ _
    have hDer : G (Q.derivative.eval y) = 0 := by
      rw [← eval_map_apply, ← derivative_map, hQP, hy]
      exact hu
    obtain ⟨z, hz⟩ := (zmod_castHom_eq_zero_iff_dvd_val (dvd_pow_self p (by decide : 2 ≠ 0)) _).mp hDer
    have hd : Q.derivative.eval y = (p : ZMod (p ^ 2)) * (z : ZMod (p ^ 2)) := by
      rw [← Nat.cast_mul, ← hz, ZMod.natCast_zmod_val]
    have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hh : ((p : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2))) ^ 2 = 0 := by rw [mul_pow, hpsq, zero_mul]
    have hshift : Q.eval (F (x u v)) = Q.eval y := by
      rw [hF]
      change Q.eval (y + p * (v.val : ZMod (p ^ 2))) = Q.eval y
      rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hh, hd]
      have hre : (p : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2)) *
          (p * (z : ZMod (p ^ 2))) = 0 := by linear_combination (v.val : ZMod (p ^ 2)) * z * hpsq
      rw [mul_comm (p * (z : ZMod (p ^ 2))), hre, add_zero]
    rw [hSupport, hSupport, hE, hE, IsRoot, IsRoot, hshift, hF]
    simp [y]
  have hOne : 1 ≤ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow : 1 ≤ (p : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast pp.one_lt.le) (by norm_num)
    linarith
  let J := P.roots.toFinset
  have hBlock (u : Fin p) :
      ‖∑ v : Fin p, if S (x u v) then rationalValue χ f g (x u v) else 0‖ ≤
        if (u.val : ZMod p) ∈ J then 2 * (p : ℝ) ^ ((2 : ℝ) / 3) else 0 := by
    classical
    by_cases hmem : (u.val : ZMod p) ∈ J
    · rw [ite_eq_left hmem]
      by_cases hsim : P.derivative.eval (u.val : ZMod p) = 0
      · simp_rw [hLift u _ hsim]
        by_cases hass : S (x u 0)
        · simp only [ite_eq_left hass]
          have hD : E (W.derivative.eval (x u 0)) = 0 := by
            rw [← eval_map_apply, ← derivative_map, hE]
            exact hsim
          have hx0 : x u 0 = (u.val : R) := by simp [x]
          rw [hx0] at hD hass
          exact norm_rational_prime_fourth_singular_block_le hp χ hχ f g (u.val : R)
            hass.1 hass.2.1 hdegf hdegg hW hass.2.2 hD
        · simp [hass]
          positivity
      · exact (hSimple u hsim).trans hOne
    · rw [ite_eq_right hmem]
      have hnone (v : Fin p) : ¬ S (x u v) := fun hy ↦
        hmem (Multiset.mem_toFinset.mpr ((mem_roots hW).mpr (hRoot u v hy)))
      simp [hnone]
  have hsum : (∑ y : R, rationalValue χ f g y) = ((p ^ 2 : ℕ) : ℂ) *
      ∑ u : Fin p, ∑ v : Fin p, if S (x u v) then rationalValue χ f g (x u v) else 0 := by
    rw [sum_rationalValue_prime_power_digits pp (a := 2) (b := 2) (by decide) (by decide) χ hχ]
    congr 1
    have hd := sum_fin_digits_of_eq (pow_two p)
      (fun n : ℕ ↦ if S (n : R) then rationalValue χ f g (n : R) else 0)
    simpa only [x, S, Nat.cast_add, Nat.cast_mul] using hd
  have hc : (J.card : ℝ) ≤ P.natDegree := by
    exact_mod_cast (Multiset.toFinset_card_le P.roots).trans P.card_roots'
  dsimp only
  rw [hsum, norm_mul, Complex.norm_natCast, Nat.cast_pow]
  have hmain : ‖∑ u : Fin p, ∑ v : Fin p, if S (x u v) then rationalValue χ f g (x u v) else 0‖ ≤
      (P.natDegree : ℝ) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ ↦ hBlock u).trans ?_)
    rw [quartic_fin_sum p (fun u ↦ if u ∈ J then 2 * (p : ℝ) ^ ((2 : ℝ) / 3) else 0), ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc
    _ ≤ (p : ℝ) ^ 2 * ((P.natDegree : ℝ) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by change _ = (P.natDegree : ℝ) * _; ring

end
end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

noncomputable section

private theorem fourth_sixth_tuple_bound {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 4)]
    (hp : 5 < p) (hB : B < p) (χ : DirichletCharacter ℂ (p ^ 4)) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ 4 else 0) +
      (if cubeTupleSingular p B w then 10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) else 0) +
      5 * (p : ℝ) ^ 2 := by
  let E := lastLayerReduction p 3
  let c := fun j => (shift B (w j) : ZMod (p ^ 4))
  let d := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (c 0) (c 1) (c 2)
  let g := splitCubic (c 3) (c 4) (c 5)
  let f₀ := splitCubic (d 0) (d 1) (d 2)
  let g₀ := splitCubic (d 3) (d 4) (d 5)
  have hmap_f : f.map E = f₀ := by simp [f, f₀, c, d, splitCubic]
  have hmap_g : g.map E = g₀ := by simp [g, g₀, c, d, splitCubic]
  have he : (criticalWronskian f g).map E = wronskian g₀ f₀ := by
    simp [criticalWronskian, wronskian, ← derivative_map, hmap_f, hmap_g, mul_comm]
  have hdegree : (((criticalWronskian f g).map E).natDegree : ℝ) ≤ 5 := by
    rw [he]
    exact_mod_cast natDegree_cubic_wronskian_le d
  by_cases hsingle : ∃ i, ∀ j, j ≠ i → w j ≠ w i
  · have hnz : (criticalWronskian f g).map E ≠ 0 := by
      rw [he]
      obtain ⟨i, hi⟩ := hsingle
      exact wronskian_splitCubic_ne_zero (by omega) d (i := i)
        (fun j hj h => hi j hj (shift_cast_injective hB.le h))
    rw [ite_eq_right (not_not_intro hsingle), zero_add, tupleCorrelation_eq_cube_rational]
    change ‖∑ x : ZMod (p ^ 4), rationalValue χ f g x‖ ≤ _
    by_cases hsing : cubeTupleSingular p B w
    · rw [ite_eq_left hsing]
      have hdegf : (f.map E).natDegree ≤ 3 := by
        rw [hmap_f]
        exact le_of_eq (natDegree_splitCubic _ _ _)
      have hdegg : (g.map E).natDegree ≤ 3 := by
        rw [hmap_g]
        exact le_of_eq (natDegree_splitCubic _ _ _)
      have hlocal := norm_rational_prime_fourth_le (by omega : 3 < p) χ hχ f g hdegf hdegg hnz
      calc
        _ ≤ ((criticalWronskian f g).map E).natDegree *
            ((p : ℝ) ^ 2 * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))) := hlocal
        _ ≤ 5 * ((p : ℝ) ^ 2 * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_right hdegree (by positivity)
        _ = 10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hsing, zero_add]
      have hsimple (u : ZMod p) (hf : (f.map E).eval u ≠ 0)
          (hg : (g.map E).eval u ≠ 0) (hW : ((criticalWronskian f g).map E).IsRoot u) :
          ¬ ((criticalWronskian f g).map E).derivative.IsRoot u := by
        intro hD
        rw [he] at hW hD hnz
        rw [hmap_f] at hf
        rw [hmap_g] at hg
        exact hsing ⟨hnz, u, hf, hg, hW, hD⟩
      exact (norm_rational_prime_power_le_simple_roots (a := 2) (b := 2)
        (by decide) (by decide) χ hχ f g E hnz hsimple).trans
          (mul_le_mul_of_nonneg_right hdegree (by positivity))
  · rw [ite_eq_left hsingle]
    exact (by simpa using tupleCorrelation_norm_le_q (r := 3) χ w :
      ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ 4).trans (by
        have hnonneg : 0 ≤ if cubeTupleSingular p B w then
            10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) else 0 := by
          split_ifs <;> positivity
        exact (le_add_of_nonneg_right hnonneg).trans (le_add_of_nonneg_right (by positivity)))

/-- The sum of absolute sixth-order correlations at a prime fourth power. -/
theorem sum_sixth_correlation_norm_prime_fourth {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 4)]
    (χ : DirichletCharacter ℂ (p ^ 4)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 4) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      900 * (p : ℝ) ^ 4 * (B : ℝ) ^ 3 := by
  have pp : p.Prime := Fact.out
  have hpR : 0 < (p : ℝ) := by exact_mod_cast pp.pos
  have hBp : B < p := by
    by_contra! h
    exact (not_lt_of_ge (hB.trans' (Nat.pow_le_pow_left h 6)))
      (Nat.pow_lt_pow_right pp.one_lt (by decide : 4 < 6))
  have hBR : (B : ℝ) ^ 6 ≤ (p : ℝ) ^ 4 := by exact_mod_cast hB
  by_cases hp : 5 < p
  · have hB2 : (B : ℝ) ^ 2 ≤ (p : ℝ) ^ ((4 : ℝ) / 3) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
      rw [← pow_mul, ← Real.rpow_mul_natCast hpR.le,
        show (4 : ℝ) / 3 * (3 : ℕ) = (4 : ℝ) by norm_num]
      rw [show (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ (4 : ℕ) from Real.rpow_natCast _ 4]
      exact hBR
    have hcombine : (p : ℝ) ^ ((2 : ℝ) / 3) * (p : ℝ) ^ ((4 : ℝ) / 3) = (p : ℝ) ^ 2 := by
      rw [← Real.rpow_add hpR, show (2 : ℝ) / 3 + 4 / 3 = (2 : ℝ) by norm_num]
      exact Real.rpow_natCast _ 2
    have hsing : (10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3)) * (B : ℝ) ^ 2 ≤
        10 * (p : ℝ) ^ 4 := by
      calc
        _ ≤ (10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3)) * (p : ℝ) ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = _ := by rw [mul_assoc, hcombine]; ring
    have hB3 : (B : ℝ) ^ 3 ≤ (p : ℝ) ^ 2 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      simpa only [← pow_mul] using hBR
    have hmain : 5 * (p : ℝ) ^ 2 * (B : ℝ) ^ 3 ≤ 5 * (p : ℝ) ^ 4 := by
      calc
        _ ≤ 5 * (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hB3 (by positivity)
        _ = _ := by ring
    have hsum := sum_sixth_correlation_norm_of_tuple_bound hp hBp.le χ (C := 10) (D := 5)
      (S := 10 * (p : ℝ) ^ 2 * (p : ℝ) ^ ((2 : ℝ) / 3)) (A := 5 * (p : ℝ) ^ 2)
      (by positivity) (by positivity)
      (by simpa only [Nat.cast_pow] using hsing) (by simpa only [Nat.cast_pow] using hmain)
      (fun w => by simpa only [Nat.cast_pow] using fourth_sixth_tuple_bound hp hBp χ hχ w)
    refine hsum.trans ?_
    norm_num [Nat.cast_pow]
    gcongr
    norm_num
  · have hBsmall : B ≤ 5 := by omega
    calc
      _ ≤ ∑ _w : Fin 6 → Fin B, ((p ^ 4 : ℕ) : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q (r := 3) χ w
      _ = (B : ℝ) ^ 6 * (p : ℝ) ^ 4 := by simp
      _ = (B : ℝ) ^ 3 * ((B : ℝ) ^ 3 * (p : ℝ) ^ 4) := by ring
      _ ≤ (B : ℝ) ^ 3 * ((5 : ℝ) ^ 3 * (p : ℝ) ^ 4) := by
        gcongr
        exact_mod_cast hBsmall
      _ ≤ _ := by nlinarith only [show 0 ≤ (p : ℝ) ^ 4 * (B : ℝ) ^ 3 by positivity]

theorem primitive_sixth_moment_prime_fourth {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 4)]
    (χ : DirichletCharacter ℂ (p ^ 4)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 4) :
    ∑ x : ZMod (p ^ 4), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ 4)))‖ ^ 6 ≤
      900 * (p : ℝ) ^ 4 * (B : ℝ) ^ 3 := by
  exact (moment_le_sum_correlation_norm (r := 3) χ).trans
    (sum_sixth_correlation_norm_prime_fourth χ hχ hB)

end

end Conjectures.Goldbach.PetrowYoungBurgessAux


namespace GoldbachBurgessPrimePower

open Finset Polynomial

theorem card_prime_cube_projected_singular_le {p : ℕ} [Fact p.Prime]
    (W : (ZMod (p ^ 3))[X]) (U : ZMod p → Prop)
    (hW : W.map (lastLayerReduction p 2) ≠ 0)
    (hNondegenerate : ∀ u : ZMod p, U u → (W.map (lastLayerReduction p 2)).eval u = 0 →
      (W.map (lastLayerReduction p 2)).derivative.eval u = 0 →
      (hasseDeriv 2 (W.map (lastLayerReduction p 2))).eval u ≠ 0) :
    ((univ : Finset (Fin (p ^ 2))).filter fun u =>
      U (u.val : ZMod p) ∧ (W.map (lastLayerReduction p 2)).derivative.eval (u.val : ZMod p) = 0 ∧
        W.eval (u.val : ZMod (p ^ 3)) = 0).card ≤
      2 * (W.map (lastLayerReduction p 2)).natDegree := by
  classical
  let E := lastLayerReduction p 2
  let P := W.map E
  let s := P.roots.toFinset
  let I (n : ℕ) : ℕ :=
    if U (n : ZMod p) ∧ P.derivative.eval (n : ZMod p) = 0 ∧ W.eval (n : ZMod (p ^ 3)) = 0 then 1 else 0
  change ((univ : Finset (Fin (p ^ 2))).filter _).card ≤ 2 * P.natDegree
  calc
    _ = ∑ u : Fin (p ^ 2), I u.val := by
      unfold I
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
    _ = ∑ u : Fin p, ∑ v : Fin p, I (u.val + p * v.val) := sum_fin_digits_of_eq (pow_two p) I
    _ ≤ ∑ u : Fin p, if (u.val : ZMod p) ∈ s then 2 else 0 := by
      apply sum_le_sum
      intro u _
      let x : ZMod (p ^ 3) := u.val
      let b : ZMod p := u.val
      let Y (v : Fin p) : ℕ := u.val + p * v.val
      let Z (v : Fin p) := W.eval (x + p * (v.val : ZMod (p ^ 3))) = 0
      have hY (v : Fin p) : (Y v : ZMod p) = b := by
        simp only [Y, Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,b]
      have hY₃ (v : Fin p) : (Y v : ZMod (p ^ 3)) = x + p * (v.val : ZMod (p ^ 3)) := by
        simp only [Y, x, Nat.cast_add, Nat.cast_mul]
      change (∑ v : Fin p, I (Y v)) ≤ if b ∈ s then 2 else 0
      simp only [I, hY, hY₃]
      change (∑ v : Fin p, if U b ∧ P.derivative.eval b = 0 ∧ Z v then 1 else 0) ≤ _
      by_cases hr : U b ∧ P.eval b = 0 ∧ P.derivative.eval b = 0
      · have hm : b ∈ s := by
          dsimp only [s]
          rw [Multiset.mem_toFinset, mem_roots (show P ≠ 0 from hW)]
          exact hr.2.1
        have hDer : E (W.derivative.eval x) = P.derivative.eval b := by
          rw [← Polynomial.eval_map_apply, ← derivative_map, map_natCast]
        have hHasse : E ((hasseDeriv 2 W).eval x) = (hasseDeriv 2 P).eval b := by
          rw [← Polynomial.eval_map_apply, ← hasseDeriv_map, map_natCast]
        have hH : E (W.derivative.eval x) = 0 → E ((hasseDeriv 2 W).eval x) ≠ 0 := by
          rw [hDer, hHasse]
          exact hNondegenerate b hr.1 hr.2.1
        have hc := card_prime_cube_linear_fibre W x hH
        dsimp only at hc
        change (univ.filter fun v : Fin p =>
          if E (W.derivative.eval x) = 0 then Z v else _).card ≤
          (if E (W.derivative.eval x) = 0 then 2 else 1) at hc
        simp only [hDer, hr.2.2, ite_true] at hc
        simp only [hr.1, hr.2.2, true_and, ite_eq_left hm]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact hc
      · have hnone (v : Fin p) : ¬ (U b ∧ P.derivative.eval b = 0 ∧ Z v) := by
          rintro ⟨hu, hd, he⟩
          have hzero : P.eval b = 0 := by
            have hred : E (x + p * (v.val : ZMod (p ^ 3))) = b := by
              simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, x, b]
            rw [← hred, Polynomial.eval_map_apply]
            exact (congrArg E he).trans (map_zero E)
          exact hr ⟨hu, hzero, hd⟩
        simp_rw [ite_eq_right (hnone _), sum_const_zero]
        split <;> omega
    _ ≤ _ := by
      rw [cube_fin_sum p (fun u : ZMod p => if u ∈ s then 2 else 0),
        ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, mul_comm]
      apply Nat.mul_le_mul_left
      exact (Multiset.toFinset_card_le P.roots).trans (P.card_roots')

private theorem card_cubic_unit_roots_mod_prime_cube_le {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) (f g : (ZMod (p ^ 3))[X])
    (hf : (f.map (lastLayerReduction p 2)).natDegree ≤ 3)
    (hg : (g.map (lastLayerReduction p 2)).natDegree ≤ 3)
    (hW : cubeWronskian f g ≠ 0) :
    letI : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let E := lastLayerReduction p 2
    ((univ : Finset (ZMod (p ^ 3))).filter fun z =>
      (criticalWronskian f g).IsRoot z ∧ E (f.eval z) ≠ 0 ∧ E (g.eval z) ≠ 0).card ≤
      2 * p * (cubeWronskian f g).natDegree := by
  classical
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let R := ZMod (p ^ 3)
  let E := lastLayerReduction p 2
  let W := criticalWronskian f g
  let P := cubeWronskian f g
  let S : Finset R := univ.filter fun z => W.IsRoot z ∧ E (f.eval z) ≠ 0 ∧ E (g.eval z) ≠ 0
  let I (n : ℕ) : ℝ := if (n : R) ∈ S then 1 else 0
  have hcard : (∑ n : Fin (p ^ 3), I n.val) = S.card := by
    simpa [I] using sum_fiber_natCast (q := p ^ 3) (m := p ^ 3) (n := 1) (by simp) S
  have hcast (u v w : Fin p) : E ((u.val + p * (v.val + p * w.val) : ℕ) : R) =
      (u.val : ZMod p) := by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hphase (u v w : Fin p) : let x : R := (u.val + p * v.val : ℕ)
      let D := E (W.derivative.eval (u.val : R))
      W.IsRoot ((u.val + p * (v.val + p * w.val) : ℕ) : R) →
      if D = 0 then W.eval x = 0 else (p : R) * W.eval x = 0 := by
    dsimp only
    let x : R := (u.val + p * v.val : ℕ)
    let y : R := (p : R) ^ 2 * (w.val : R)
    have hp3 : (p : R) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hy : y ^ 2 = 0 := by
      dsimp [y]
      have hp4 : (p : R) ^ 4 = 0 := by
        rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hp3, zero_mul]
      rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, hp4, zero_mul]
    have hxy : ((u.val + p * (v.val + p * w.val) : ℕ) : R) = x + y := by
      push_cast [x, y]
      ring
    intro hroot
    have h := hroot
    rw [IsRoot, hxy, Polynomial.eval_add_of_sq_eq_zero _ _ _ hy] at h
    change W.eval x + W.derivative.eval x * y = 0 at h
    by_cases hd : E (W.derivative.eval (u.val : R)) = 0
    · rw [ite_eq_left hd]
      have hE : E x = E (u.val : R) := by
        dsimp [x]
        rw [map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      have hD : E (W.derivative.eval x) = 0 := by
        rw [← eval_map_apply, hE, eval_map_apply, hd]
      have hz := (prime_cube_mul_sq_eq_zero_iff (W.derivative.eval x)).mpr hD
      have hmul : W.derivative.eval x * y = 0 := by
        dsimp [y]
        linear_combination (w.val : R) * hz
      rwa [hmul, add_zero] at h
    · rw [ite_eq_right hd]
      have hmul : (p : R) * y = 0 := by
        dsimp [y]
        linear_combination (w.val : R) * hp3
      linear_combination (p : R) * h - W.derivative.eval x * hmul
  suffices hsum : (∑ n : Fin (p ^ 3), I n.val) ≤ (2 * p * P.natDegree : ℕ) by
    rw [hcard] at hsum
    exact_mod_cast hsum
  rw [sum_fin_digits_of_eq (q := p ^ 3) (s := p ^ 2) (t := p) (by rw [pow_succ]) I]
  calc
    _ ≤ ∑ u : Fin p, if (u.val : ZMod p) ∈ P.roots.toFinset then (2 * (p : ℝ)) else 0 := by
      apply sum_le_sum
      intro u _
      let x : R := (u.val : R)
      let D := E (W.derivative.eval x)
      let Z (v : Fin p) : Prop :=
        if D = 0 then W.eval (x + p * (v.val : R)) = 0
        else (p : R) * W.eval (x + p * (v.val : R)) = 0
      rw [sum_fin_digits_of_eq (pow_two p) (fun m => I (u.val + p * m))]
      by_cases hu : P.IsRoot (u.val : ZMod p) ∧ (g.map E).eval (u.val : ZMod p) ≠ 0
      · have hPmap : P = criticalWronskian (f.map E) (g.map E) := by
          simp [P, E, cubeWronskian, criticalWronskian, ← derivative_map]
        have hH : D = 0 → E ((hasseDeriv 2 W).eval x) ≠ 0 := by
          have hEx : E x = (u.val : ZMod p) := map_natCast _ _
          have hDer : D = P.derivative.eval (u.val : ZMod p) := by
            rw [show D = E (W.derivative.eval x) from rfl, ← eval_map_apply, ← derivative_map, hEx]
            rfl
          rw [hDer, ← eval_map_apply, ← hasseDeriv_map, hEx]
          change P.derivative.eval (u.val : ZMod p) = 0 →
            (hasseDeriv 2 P).eval (u.val : ZMod p) ≠ 0
          have h := hu.1
          change P ≠ 0 at hW
          rw [hPmap] at hW h ⊢
          exact double_unit_root_hasse_ne_zero hp _ _ hf hg _ hu.2 hW h
        have hZ : (univ.filter Z).card ≤ 2 := by
          refine (card_prime_cube_linear_fibre W x hH).trans ?_
          split <;> decide
        rw [ite_eq_left (Multiset.mem_toFinset.mpr ((mem_roots hW).mpr hu.1))]
        calc
          _ ≤ ∑ v : Fin p, ∑ _w : Fin p, if Z v then (1 : ℝ) else 0 := by
            apply sum_le_sum
            intro v _
            apply sum_le_sum
            intro w _
            by_cases hm : ((u.val + p * (v.val + p * w.val) : ℕ) : R) ∈ S
            · have h := hphase u v w (mem_filter.mp hm).2.1
              have hz : Z v := by simpa only [Z, D, x, Nat.cast_add, Nat.cast_mul] using h
              simp only [I, ite_eq_left hm, ite_eq_left hz, le_refl]
            · have hnonneg : 0 ≤ (if Z v then (1 : ℝ) else 0) := by split <;> norm_num
              simpa only [I, ite_eq_right hm] using hnonneg
          _ = (univ.filter Z).card * (p : ℝ) := by
            simp_rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
            rw [← sum_filter, sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) (by positivity)
      · have hz (v w : Fin p) : I (u.val + p * (v.val + p * w.val)) = 0 := by
          apply ite_eq_right
          intro hm
          obtain ⟨_, hr, _, hg'⟩ := mem_filter.mp hm
          have hR := congrArg E (show W.eval _ = 0 from hr)
          rw [← eval_map_apply, hcast, map_zero] at hR
          rw [← eval_map_apply, hcast] at hg'
          exact hu ⟨hR, hg'⟩
        simp only [hz, sum_const_zero]
        split <;> positivity
    _ ≤ _ := by
      rw [cube_fin_sum p (fun u : ZMod p => if u ∈ P.roots.toFinset then 2 * (p : ℝ) else 0),
        ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      push_cast
      rw [mul_comm (2 * (p : ℝ))]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Multiset.toFinset_card_le P.roots).trans P.card_roots') (by positivity)

private theorem norm_cubic_prime_power_le_cube_roots {p a b : ℕ} [Fact p.Prime]
    (hp : 5 < p) (hb : 3 ≤ b) (hba : b ≤ a)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ (a + b)))[X]) (E : ZMod (p ^ (a + b)) →+* ZMod p)
    (hf : (f.map E).natDegree ≤ 3) (hg : (g.map E).natDegree ≤ 3)
    (hP : (criticalWronskian f g).map E ≠ 0) :
    let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤
      2 * ((criticalWronskian f g).map E).natDegree * (p : ℝ) ^ (a + b - 2) := by
  classical
  let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let D := ZMod.castHom (Nat.pow_dvd_pow p (by omega : 3 ≤ a + b)) (ZMod (p ^ 3))
  let F := f.map D
  let G := g.map D
  let E₃ := lastLayerReduction p 2
  have he : E₃.comp D = E := Subsingleton.elim _ _
  have hfE : F.map E₃ = f.map E := by dsimp [F]; rw [Polynomial.map_map, he]
  have hgE : G.map E₃ = g.map E := by dsimp [G]; rw [Polynomial.map_map, he]
  have hW : cubeWronskian F G = (criticalWronskian f g).map E := by
    change (lastLayerReduction p 2).comp D = E at he
    simp [cubeWronskian, F, G, criticalWronskian, ← derivative_map, Polynomial.map_map, he]
  let S := (univ : Finset (ZMod (p ^ 3))).filter fun z =>
    (criticalWronskian F G).IsRoot z ∧ E₃ (F.eval z) ≠ 0 ∧ E₃ (G.eval z) ≠ 0
  have hc : S.card ≤ 2 * p * ((criticalWronskian f g).map E).natDegree := by
    simpa [S, hW] using card_cubic_unit_roots_mod_prime_cube_le hp F G
      (by rwa [hfE]) (by rwa [hgE]) (hW ▸ hP)
  have hq : p ^ a = p ^ 3 * p ^ (a - 3) := by
    rw [← pow_add, show 3 + (a - 3) = a by omega]
  have hbound := norm_rational_prime_power_le_of_cover (by omega : 0 < b) hba hq χ hχ f g S
    (fun u h => by
      let x : ZMod (p ^ (a + b)) := u.val
      have hx : D x = (u.val : ZMod (p ^ 3)) := map_natCast _ _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hx]
      have hzero : D ((criticalWronskian f g).eval x) = 0 := by
        have hz : D (logarithmicSlope f g x) = 0 :=
          (zmod_castHom_eq_zero_iff_dvd_val _ _).mpr ((Nat.pow_dvd_pow p hb).trans h.2.2)
        have heval := congrArg D (slope_mul_eval_eq_critical f g h.1 h.2.1)
        change D (logarithmicSlope f g x * f.eval x * g.eval x) =
          D ((criticalWronskian f g).eval x) at heval
        rw [map_mul, map_mul, hz, zero_mul, zero_mul] at heval
        exact heval.symm
      have hDcrit : (criticalWronskian f g).map D = criticalWronskian F G := by
        simp [criticalWronskian, F, G, ← derivative_map]
      have hcrit : (criticalWronskian F G).eval (D x) = 0 := by
        rw [← hDcrit, eval_map_apply, hzero]
      refine ⟨hcrit, ?_, ?_⟩
      · rw [show F = f.map D from rfl, eval_map_apply, ← RingHom.comp_apply, he]
        exact (h.1.map E).ne_zero
      · rw [show G = g.map D from rfl, eval_map_apply, ← RingHom.comp_apply, he]
        exact (h.2.1.map E).ne_zero)
  refine hbound.trans ?_
  have hc' : (S.card : ℝ) ≤ 2 * (p : ℝ) * ((criticalWronskian f g).map E).natDegree := by
    exact_mod_cast hc
  rw [Nat.cast_pow]
  calc
    _ ≤ (p : ℝ) ^ b * ((p : ℝ) ^ (a - 3) *
        (2 * (p : ℝ) * ((criticalWronskian f g).map E).natDegree)) := by gcongr
    _ = (2 * ((criticalWronskian f g).map E).natDegree : ℝ) *
        ((p : ℝ) ^ b * (p : ℝ) ^ (a - 3) * p) := by ring
    _ = _ := by
      rw [← pow_add, ← pow_succ, show b + (a - 3) + 1 = a + b - 2 by omega]

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

private theorem prime_power_tuple_bound_medium {p a b B : ℕ} [Fact p.Prime]
    [NeZero (p ^ (a + b))] (hp : 5 < p) (hb : 3 ≤ b) (hba : b ≤ a) (hB : B ≤ p)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive) (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ (a + b) else 0) +
      (if cubeTupleSingular p B w then 10 * (p : ℝ) ^ (a + b - 2) else 0) +
      5 * (p : ℝ) ^ a := by
  let E := ZMod.castHom (dvd_pow_self p (by omega : a + b ≠ 0)) (ZMod p)
  let c := fun j => (shift B (w j) : ZMod (p ^ (a + b)))
  let d := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (c 0) (c 1) (c 2)
  let g := splitCubic (c 3) (c 4) (c 5)
  let f₀ := splitCubic (d 0) (d 1) (d 2)
  let g₀ := splitCubic (d 3) (d 4) (d 5)
  have hmap_f : f.map E = f₀ := by simp [f, f₀, c, d, splitCubic]
  have hmap_g : g.map E = g₀ := by simp [g, g₀, c, d, splitCubic]
  have he : (criticalWronskian f g).map E = wronskian g₀ f₀ := by
    simp [criticalWronskian, wronskian, ← derivative_map, hmap_f, hmap_g, mul_comm]
  have hdegree : (((criticalWronskian f g).map E).natDegree : ℝ) ≤ 5 := by
    rw [he]
    exact_mod_cast natDegree_cubic_wronskian_le d
  by_cases hsingle : ∃ i, ∀ j, j ≠ i → w j ≠ w i
  · have hnz : (criticalWronskian f g).map E ≠ 0 := by
      rw [he]
      obtain ⟨i, hi⟩ := hsingle
      exact wronskian_splitCubic_ne_zero (by omega) d (i := i)
        (fun j hj h => hi j hj (shift_cast_injective hB h))
    rw [ite_eq_right (not_not_intro hsingle), zero_add, tupleCorrelation_eq_cube_rational]
    change ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤ _
    by_cases hsing : cubeTupleSingular p B w
    · rw [ite_eq_left hsing]
      have hf : (f.map E).natDegree ≤ 3 := by simp [hmap_f, f₀, natDegree_splitCubic]
      have hg : (g.map E).natDegree ≤ 3 := by simp [hmap_g, g₀, natDegree_splitCubic]
      refine (norm_cubic_prime_power_le_cube_roots hp hb hba χ hχ f g E hf hg hnz).trans ?_
      have hs : 2 * ((criticalWronskian f g).map E).natDegree ≤ (10 : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hsing, zero_add]
      have hsimple (u : ZMod p) (hf : (f.map E).eval u ≠ 0)
          (hg : (g.map E).eval u ≠ 0) (hW : ((criticalWronskian f g).map E).IsRoot u) :
          ¬ ((criticalWronskian f g).map E).derivative.IsRoot u := by
        intro hD
        rw [he] at hW hD hnz
        rw [hmap_f] at hf
        rw [hmap_g] at hg
        exact hsing ⟨hnz, u, hf, hg, hW, hD⟩
      exact (norm_rational_prime_power_le_simple_roots (by omega) hba χ hχ f g E hnz hsimple).trans
        (mul_le_mul_of_nonneg_right hdegree (by positivity))
  · rw [ite_eq_left hsingle]
    exact (by simpa using tupleCorrelation_norm_le_q (r := 3) χ w :
      ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ (a + b)).trans (by
        have hnonneg : 0 ≤ if cubeTupleSingular p B w then 10 * (p : ℝ) ^ (a + b - 2) else 0 := by
          split_ifs <;> positivity
        exact (le_add_of_nonneg_right hnonneg).trans (le_add_of_nonneg_right (by positivity)))

/-- Sixth correlations at a prime power of exponent at least six for lengths
at most the underlying prime. -/
theorem sum_sixth_correlation_norm_prime_power_of_le {p n B : ℕ} [Fact p.Prime]
    [NeZero (p ^ n)] (hn : 6 ≤ n) (χ : DirichletCharacter ℂ (p ^ n))
    (hχ : χ.IsPrimitive) (hB : B ≤ p) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      820 * (p : ℝ) ^ n * (B : ℝ) ^ 3 := by
  obtain ⟨a, b, hab, hb, hba⟩ : ∃ a b : ℕ, n = a + b ∧ 3 ≤ b ∧ b ≤ a :=
    ⟨n - n / 2, n / 2, by omega, by omega, by omega⟩
  subst n
  by_cases hp : 5 < p
  · have hBp : (B : ℝ) ≤ p := by exact_mod_cast hB
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hS : 10 * (p : ℝ) ^ (a + b - 2) * (B : ℝ) ^ 2 ≤ 10 * (p : ℝ) ^ (a + b) := by
      have hpow : (p : ℝ) ^ (a + b - 2) * (p : ℝ) ^ 2 = (p : ℝ) ^ (a + b) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ a + b)]
      calc
        _ ≤ 10 * (p : ℝ) ^ (a + b - 2) * (p : ℝ) ^ 2 := by gcongr
        _ = _ := by rw [← hpow]; ring
    have hA : 5 * (p : ℝ) ^ a * (B : ℝ) ^ 3 ≤ 5 * (p : ℝ) ^ (a + b) := by
      have hB3 : (B : ℝ) ^ 3 ≤ (p : ℝ) ^ b :=
        (pow_le_pow_left₀ (by positivity) hBp 3).trans (pow_le_pow_right₀ hp1 hb)
      rw [pow_add, ← mul_assoc 5]
      exact mul_le_mul_of_nonneg_left hB3 (by positivity)
    have hsum := sum_sixth_correlation_norm_of_tuple_bound hp hB χ
      (S := 10 * (p : ℝ) ^ (a + b - 2)) (A := 5 * (p : ℝ) ^ a) (C := 10) (D := 5)
      (by positivity) (by positivity) (by simpa only [Nat.cast_pow] using hS)
      (by simpa only [Nat.cast_pow] using hA)
      (fun w => by
        simp only [Nat.cast_pow]
        exact prime_power_tuple_bound_medium hp hb hba hB χ hχ w)
    refine hsum.trans ?_
    norm_num [Nat.cast_pow]
    gcongr
    norm_num
  · have hBsmall : (B : ℝ) ≤ 5 := by exact_mod_cast (show B ≤ 5 by omega)
    calc
      _ ≤ ∑ _w : Fin 6 → Fin B, ((p ^ (a + b) : ℕ) : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q (r := 3) χ w
      _ = (B : ℝ) ^ 6 * (p : ℝ) ^ (a + b) := by simp
      _ = (B : ℝ) ^ 3 * ((B : ℝ) ^ 3 * (p : ℝ) ^ (a + b)) := by ring
      _ ≤ (B : ℝ) ^ 3 * ((5 : ℝ) ^ 3 * (p : ℝ) ^ (a + b)) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 by positivity]

theorem primitive_sixth_moment_prime_power_of_le {p n B : ℕ} [Fact p.Prime]
    [NeZero (p ^ n)] (hn : 6 ≤ n) (χ : DirichletCharacter ℂ (p ^ n))
    (hχ : χ.IsPrimitive) (hB : B ≤ p) :
    ∑ x : ZMod (p ^ n), ‖∑ v ∈ Icc 1 B, χ (x + (v : ZMod (p ^ n)))‖ ^ 6 ≤
      820 * (p : ℝ) ^ n * (B : ℝ) ^ 3 :=
  (moment_le_sum_correlation_norm (r := 3) χ).trans
    (sum_sixth_correlation_norm_prime_power_of_le hn χ hχ hB)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

/-- A prime power that exactly divides the conductor controls the full moment
when the length is within its Burgess range and at most its underlying prime. -/
theorem primitive_sixth_moment_of_coprime_prime_power {p k n B : ℕ}
    [Fact p.Prime] [NeZero n] (hk : 3 ≤ k) (hcop : (p ^ k).Coprime n)
    (χ : DirichletCharacter ℂ (p ^ k * n)) (hχ : χ.IsPrimitive)
    (hBp : B ≤ p) (hB : B ^ 6 ≤ p ^ k) :
    ∑ x : ZMod (p ^ k * n), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ k * n)))‖ ^ 6 ≤
      900 * ((p ^ k * n : ℕ) : ℝ) * (B : ℝ) ^ 3 := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hlocal (ψ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) :
      ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) ψ w‖ ≤
        900 * (p : ℝ) ^ k * (B : ℝ) ^ 3 := by
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | h
    · exact (sum_sixth_correlation_norm_prime_cube ψ hψ hB).trans (by gcongr; norm_num)
    · exact sum_sixth_correlation_norm_prime_fourth ψ hψ hB
    · exact sum_sixth_correlation_norm_prime_fifth ψ hψ hB
    · exact (sum_sixth_correlation_norm_prime_power_of_le h ψ hψ hBp).trans (by gcongr; norm_num)
  exact (sixth_moment_le_of_coprime_factor hcop χ hχ _ hlocal).trans (by
    rw [Nat.cast_mul, Nat.cast_pow]
    ring_nf
    rfl)

theorem primitive_sixth_moment_prime_sixth {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 6)]
    (χ : DirichletCharacter ℂ (p ^ 6)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 6) :
    ∑ x : ZMod (p ^ 6), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ 6)))‖ ^ 6 ≤
      820 * (p : ℝ) ^ 6 * (B : ℝ) ^ 3 :=
  primitive_sixth_moment_prime_power_of_le (by decide) χ hχ
    (le_of_not_gt fun hh => (not_lt_of_ge hB) (Nat.pow_lt_pow_left hh (by decide)))

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

private theorem petrow_norm_top_cubic_phase {p k n : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hk : 2 ≤ k) (hn : 0 < n) [NeZero (p ^ k)]
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (A B C : ZMod (p ^ k)) (hA : p ^ (k - 1) ∣ A.val) (hB : p ^ (k - 1) ∣ B.val)
    (hC : p ^ (k - 1) ∣ C.val) :
    ‖∑ y : Fin (p ^ n), χ (1 + A * y.val + B * (y.val : ZMod (p ^ k)) ^ 2 +
      C * (y.val : ZMod (p ^ k)) ^ 3)‖ ≤
      if C ≠ 0 then (p : ℝ) ^ (n - 1) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))
      else if B ≠ 0 then (p : ℝ) ^ (n - 1) * Real.sqrt p else (p : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hA hB hC ⊢
  let hp : p.Prime := Fact.out
  let R := ZMod (p ^ (k + 1))
  let T : R := (p ^ k : ℕ)
  let E := lastLayerReduction p k
  let ψ := lastLayerChar hp (by omega : 0 < k) χ
  have hψ : ψ.IsPrimitive := lastLayerChar_isPrimitive hp (by omega) χ hχ
  obtain ⟨a, rfl⟩ := (petrow_pow_dvd_val_iff (Nat.le_succ k) A).mp hA
  obtain ⟨b, rfl⟩ := (petrow_pow_dvd_val_iff (Nat.le_succ k) B).mp hB
  obtain ⟨c, rfl⟩ := (petrow_pow_dvd_val_iff (Nat.le_succ k) C).mp hC
  have hterm (y : Fin (p ^ (n + 1))) :
      1 + T * a * (y.val : R) + T * b * (y.val : R) ^ 2 + T * c * (y.val : R) ^ 3 =
        1 + T * (a * (y.val : R) + b * (y.val : R) ^ 2 + c * (y.val : R) ^ 3) := by ring
  change ‖∑ y : Fin (p ^ (n + 1)), χ (1 + T * a * y.val + T * b * (y.val : R) ^ 2 +
    T * c * (y.val : R) ^ 3)‖ ≤ _
  simp_rw [hterm]
  rw [petrow_content_phase_top (by omega) χ, norm_mul, Complex.norm_natCast, Nat.cast_pow]
  have hz (z : R) : T * z = 0 ↔ E z = 0 := by
    dsimp only [T, E]
    rw [petrow_pow_mul_eq_zero_iff hp (Nat.le_succ k), show k.succ - k = 1 by omega, pow_one]
    exact (zmod_castHom_eq_zero_iff_dvd_val _ _).symm
  have htwo : p ≠ 2 := by omega
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) hh)
  by_cases hc : T * c = 0
  · rw [ite_eq_right (not_not.mpr hc)]
    by_cases hb : T * b = 0
    · rw [ite_eq_right (not_not.mpr hb), show (p : ℝ) ^ (n + 1) = (p : ℝ) ^ n * p from pow_succ _ _]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : ZMod p, (1 : ℝ) := sum_le_sum fun _ _ => by simp
        _ = _ := by simp
    · rw [ite_eq_left hb]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he := quadratic_gauss_norm p ψ hψ htwo (E b) (E a) (mt (hz b).mpr hb)
      change ‖∑ z : ZMod p, ψ (E a * z + E b * z ^ 2 + E c * z ^ 3)‖ ≤ _
      simpa only [(hz c).mp hc, zero_mul, add_zero, add_comm (E a * _)] using he.le
  · rw [ite_eq_left hc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc' := mul_ne_zero hthree (mt (hz c).mpr hc)
    have he (z : ZMod p) : E a * z + E b * z ^ 2 + E c * z ^ 3 =
        E c * z ^ 3 + E b * z ^ 2 + E a * z := by ring
    change ‖∑ z : ZMod p, ψ (E a * z + E b * z ^ 2 + E c * z ^ 3)‖ ≤ _
    simp only [he]
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (p : ℝ)),
      show (2 : ℝ) / 3 * (6 : ℕ) = 4 by norm_num]
    rw [show (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ (4 : ℕ) from Real.rpow_natCast _ 4]
    exact (norm_additive_cubic_pow_six_le p htwo ψ hψ hc' (E b) (E a)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

private theorem petrow_norm_phase_cutoff {p k j u : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : 2 ≤ k) (hj : 0 < j) (hjk : j < k) (hu : u ≤ k)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (A B C V M : ZMod (p ^ k)) (hA : p ^ j ∣ A.val)
    (hB : B = V - ((p ^ j : ℕ) : ZMod (p ^ k)) * A * M)
    (hV : p ^ u ∣ V.val) (hC : p ^ u ∣ C.val) :
    ‖∑ y : Fin (p ^ (k - j)), χ (1 + A * y.val + B * (y.val : ZMod (p ^ k)) ^ 2 +
      C * (y.val : ZMod (p ^ k)) ^ 3)‖ ≤
      if p ^ u ∣ A.val then
        if 3 < p ∧ u = k - 1 then
          if C ≠ 0 then (p : ℝ) ^ (k - j - 1) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))
          else if V ≠ 0 then (p : ℝ) ^ (k - j - 1) * Real.sqrt p else (p : ℝ) ^ (k - j)
        else (p : ℝ) ^ (k - j)
      else 0 := by
  have hp : p.Prime := Fact.out
  by_cases ha : p ^ u ∣ A.val
  · rw [ite_eq_left ha]
    by_cases h : 3 < p ∧ u = k - 1
    · have hzero : ((p ^ j : ℕ) : ZMod (p ^ k)) * A = 0 := by
        rw [petrow_pow_mul_eq_zero_iff hp hjk.le]
        exact (Nat.pow_dvd_pow p (by omega : k - j ≤ u)).trans ha
      have he : B = V := by rw [hB, hzero, zero_mul, sub_zero]
      rw [ite_eq_left h, he]
      exact petrow_norm_top_cubic_phase h.1 hk (by omega) χ hχ A V C
        (h.2 ▸ ha) (h.2 ▸ hV) (h.2 ▸ hC)
    · rw [ite_eq_right h]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin (p ^ (k - j)), (1 : ℝ) := sum_le_sum fun _ _ => χ.norm_le_one _
        _ = _ := by simp
  · rw [ite_eq_right ha, petrow_phase_eq_zero_of_lt_cutoff hp hj hu χ hχ A B C V M hA hB hV hC ha,
      norm_zero]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

private theorem petrow_cubic_jet_nonzero {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : 0 < k) {A B D F G H U W G₁ G₂ : ZMod (p ^ k)}
    (hf : IsUnit F) (hg : IsUnit G) (hh : IsUnit H)
    (hA : A * (F * G) = W) (hB : B * (F * G) = U - G₁ * F * A)
    (hD : D * G = -(H * F⁻¹) - G₂ * A - G₁ * B)
    (hU : p ∣ U.val) (hW : p ∣ W.val) : ¬ p ∣ D.val := by
  let E := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hFG := (hf.mul hg).map E
  have hAz : E A = 0 := by
    have heq := congrArg E hA
    change E (A * (F * G)) = E W at heq
    have hz : E W = 0 := (zmod_castHom_eq_zero_iff_dvd_val _ _).mpr hW
    rw [map_mul, hz] at heq
    exact hFG.mul_left_eq_zero.mp (by simpa only [map_mul] using heq)
  have hBz : E B = 0 := by
    have heq := congrArg E hB
    change E (B * (F * G)) = E (U - G₁ * F * A) at heq
    have hz : E U = 0 := (zmod_castHom_eq_zero_iff_dvd_val _ _).mpr hU
    simp only [map_mul, map_sub, hz, hAz, mul_zero, sub_zero] at heq
    exact hFG.mul_left_eq_zero.mp (by simpa only [map_mul] using heq)
  intro hz
  have hDz : E D = 0 := (zmod_castHom_eq_zero_iff_dvd_val _ _).mpr hz
  have heq := congrArg E hD
  change E (D * G) = E (-(H * F⁻¹) - G₂ * A - G₁ * B) at heq
  simp only [map_mul, map_sub, map_neg, hAz, hBz, hDz, mul_zero, zero_mul,
    sub_zero, zero_eq_neg] at heq
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hinv : IsUnit F⁻¹ := IsUnit.of_mul_eq_one F (ZMod.inv_mul_of_unit _ hf)
  exact ((hh.mul hinv).map E).ne_zero (by simpa only [map_mul] using heq)

theorem petrow_norm_scaled_content_cell {p k μ j u d : ℕ} [Fact p.Prime]
    [NeZero (p ^ k)] (hk : 2 ≤ k) (hj : 0 < j) (hjk : j < k)
    (h₄ : k ≤ μ + 4 * j) (hu : u ≤ k) (h₂ : u ≤ μ + 2 * j + d) (h₃ : u ≤ μ + 3 * j)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (g h : (ZMod (p ^ k))[X]) (x : ZMod (p ^ k))
    (hg : g.natDegree ≤ 3) (hh : h.natDegree ≤ 2) (hg₃ : g.coeff 3 = 1) (cubic : Bool) :
    let R := ZMod (p ^ k)
    let f : R[X] := g + C ((p ^ μ : ℕ) : R) * h
    let W := criticalWronskian h g
    let U := (h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2
    let Slope := p ^ (u - (μ + j)) ∣ (W.eval x).val
    p ^ d ∣ U.val →
    (3 < p → u = k - 1 → Slope → IsUnit (g.eval x) →
      if cubic then μ + 3 * j = k - 1 ∧ IsUnit (h.eval x) ∧ p ∣ U.val ∧ p ∣ (W.eval x).val
      else k ≤ μ + 3 * j ∧ ¬ p ^ (k - (μ + 2 * j)) ∣ U.val) →
    ‖∑ y : Fin (p ^ (k - j)), rationalValue χ f g
      (x + ((p ^ j : ℕ) : R) * y.val)‖ ≤
      if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ Slope then
        if 3 < p ∧ u = k - 1 then (p : ℝ) ^ (k - j - 1) *
          (if cubic then 2 * (p : ℝ) ^ ((2 : ℝ) / 3) else Real.sqrt p)
        else (p : ℝ) ^ (k - j)
      else 0 := by
  intro R f W U Slope hU htop
  have hp : p.Prime := Fact.out
  by_cases hf : IsUnit (f.eval x) ∧ IsUnit (g.eval x)
  · let FG := f.eval x * g.eval x
    obtain ⟨A, B, D, V, hA, hB, hL, hQ, hV, hD, hsum⟩ :=
      petrow_scaled_cubic_content_block hp (by omega) hj h₄ χ g h x hg hh hg₃ hf.2 hf.1
    let L : R := ((p ^ (μ + j) : ℕ) : R) * A
    let Q : R := ((p ^ (μ + 2 * j) : ℕ) : R) * B
    let J : R := ((p ^ (μ + 3 * j) : ℕ) : R) * D
    let M : R := g.derivative.eval x * (g.eval x)⁻¹
    change L * FG = ((p ^ (μ + j) : ℕ) : R) * W.eval x at hL
    change Q = V - ((p ^ j : ℕ) : R) * L * M at hQ
    change V * FG = ((p ^ (μ + 2 * j) : ℕ) : R) * U at hV
    have hLj : p ^ j ∣ L.val := (petrow_pow_scale_dvd_val_iff hp hjk.le A).mpr
      (by rw [show j - (μ + j) = 0 by omega, pow_zero]; exact one_dvd _)
    have hLiff : p ^ u ∣ L.val ↔ Slope := by
      rw [← petrow_pow_dvd_val_mul_unit hu L FG (hf.1.mul hf.2), hL, petrow_pow_scale_dvd_val_iff hp hu]
    have hViff (v : ℕ) (hv : v ≤ k) : p ^ v ∣ V.val ↔ p ^ (v - (μ + 2 * j)) ∣ U.val := by
      rw [← petrow_pow_dvd_val_mul_unit hv V FG (hf.1.mul hf.2), hV, petrow_pow_scale_dvd_val_iff hp hv]
    have hVu : p ^ u ∣ V.val := (hViff _ hu).mpr ((Nat.pow_dvd_pow p (by omega)).trans hU)
    have hJu : p ^ u ∣ J.val := (petrow_pow_scale_dvd_val_iff hp hu D).mpr
      (by rw [Nat.sub_eq_zero_of_le h₃, pow_zero]; exact one_dvd _)
    rw [hsum, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_rationalValue_le_one χ f g x)).trans ?_
    have he := petrow_norm_phase_cutoff hk hj hjk hu χ hχ L Q J V M hLj hQ hVu hJu
    simp only [hf, true_and, hLiff] at he ⊢
    refine he.trans ?_
    by_cases hSlope : Slope
    · rw [ite_eq_left hSlope, ite_eq_left hSlope]
      by_cases ht : 3 < p ∧ u = k - 1
      · rw [ite_eq_left ht, ite_eq_left ht]
        have hcase := htop ht.1 ht.2 hSlope hf.2
        cases cubic with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hcase ⊢
          have hJ0 : J = 0 := by
            have hz : (((p ^ (μ + 3 * j) : ℕ)) : R) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hcase.1)
            change ((p ^ (μ + 3 * j) : ℕ) : R) * D = 0
            rw [hz, zero_mul]
          have hV0 : V ≠ 0 := by
            intro hz
            exact hcase.2 ((hViff k le_rfl).mp (by rw [hz, ZMod.val_zero]; exact dvd_zero _))
          rw [ite_eq_right (not_not.mpr hJ0), ite_eq_left hV0]
        | true =>
          simp only [ite_true] at hcase ⊢
          obtain ⟨htop', hH, hU₀, hW₀⟩ := hcase
          have hDnz := petrow_cubic_jet_nonzero (p := p) (by omega : 0 < k) hf.1 hf.2 hH hA hB hD hU₀ hW₀
          have hJ0 : J ≠ 0 := by
            intro hz
            apply hDnz
            have hh' := (petrow_pow_mul_eq_zero_iff hp (by omega : μ + 3 * j ≤ k) D).mp hz
            simpa only [show k - (μ + 3 * j) = 1 by omega, pow_one] using hh'
          rw [ite_eq_left hJ0]
      · rw [ite_eq_right ht, ite_eq_right ht]
    · rw [ite_eq_right hSlope, ite_eq_right hSlope]
  · rw [petrow_content_block_zero_of_nonunit hp (by omega) hj χ f g x hf, norm_zero,
      ite_eq_right (fun h => hf ⟨h.1, h.2.1⟩)]

end GoldbachBurgessPrimePower
