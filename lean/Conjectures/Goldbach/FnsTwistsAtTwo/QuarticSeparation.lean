import Mathlib

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.QuarticSeparation

open scoped BigOperators

variable {K : Type*} [Field K]

def quartic (a b x : K) : K := x ^ 4 + 6 * b * x ^ 2 - 8 * a * x - 3 * b ^ 2

/-- The three square roots of the cubic resolvent, with the product fixing their signs. -/
structure Resolvent (a b : K) where
  eta : K
  zeta : K
  r₀ : K
  r₁ : K
  r₂ : K
  zeta_quadratic : zeta ^ 2 + zeta + 1 = 0
  r₀_sq : r₀ ^ 2 = -b + eta
  r₁_sq : r₁ ^ 2 = -b + zeta * eta
  r₂_sq : r₂ ^ 2 = -b + zeta ^ 2 * eta
  prod : r₀ * r₁ * r₂ = a

private theorem cube_of_quadratic {z : K} (h : z ^ 2 + z + 1 = 0) : z ^ 3 = 1 := by
  linear_combination (z - 1) * h

private theorem cubeRadicands (b t z : K) (h : z ^ 2 + z + 1 = 0) :
    (-b + t) * (-b + z * t) * (-b + z ^ 2 * t) = t ^ 3 - b ^ 3 := by
  have h₃ := cube_of_quadratic h
  calc
    _ = -b ^ 3 + b ^ 2 * t * (z ^ 2 + z + 1) - b * t ^ 2 * (z ^ 2 + z + z ^ 3) +
        z ^ 3 * t ^ 3 := by ring
    _ = _ := by rw [h₃, h]; ring

theorem exists_resolvent [IsAlgClosed K] {a b t z : K} (ht : t ^ 3 = a ^ 2 + b ^ 3)
    (hz : z ^ 2 + z + 1 = 0) : ∃ R : Resolvent a b, R.eta = t ∧ R.zeta = z := by
  obtain ⟨r₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq (-b + t) (n := 2) (by decide)
  obtain ⟨r₁, h₁⟩ := IsAlgClosed.exists_pow_nat_eq (-b + z * t) (n := 2) (by decide)
  obtain ⟨r₂, h₂⟩ := IsAlgClosed.exists_pow_nat_eq (-b + z ^ 2 * t) (n := 2) (by decide)
  have hp : (r₀ * r₁ * r₂) ^ 2 = a ^ 2 := by
    rw [mul_pow, mul_pow, h₀, h₁, h₂, cubeRadicands b t z hz, ht, add_sub_cancel_right]
  have hsign : (r₀ * r₁ * r₂ - a) * (r₀ * r₁ * r₂ + a) = 0 := by linear_combination hp
  rcases mul_eq_zero.mp hsign with he | he
  · exact ⟨⟨t, z, r₀, r₁, r₂, hz, h₀, h₁, h₂, sub_eq_zero.mp he⟩, rfl, rfl⟩
  · have hp' : (-r₀) * r₁ * r₂ = a := by linear_combination -he
    exact ⟨⟨t, z, -r₀, r₁, r₂, hz, by simpa only [neg_sq] using h₀, h₁, h₂, hp'⟩, rfl, rfl⟩

namespace Resolvent

variable {a b : K} (R : Resolvent a b)

def root : Fin 4 → K :=
  ![R.r₀ + R.r₁ + R.r₂, R.r₀ - R.r₁ - R.r₂, -R.r₀ + R.r₁ - R.r₂, -R.r₀ - R.r₁ + R.r₂]

theorem sum_squares : R.r₀ ^ 2 + R.r₁ ^ 2 + R.r₂ ^ 2 = -3 * b := by
  linear_combination R.r₀_sq + R.r₁_sq + R.r₂_sq + R.eta * R.zeta_quadratic

private theorem sum_products :
    R.r₀ ^ 2 * R.r₁ ^ 2 + R.r₀ ^ 2 * R.r₂ ^ 2 + R.r₁ ^ 2 * R.r₂ ^ 2 = 3 * b ^ 2 := by
  rw [R.r₀_sq, R.r₁_sq, R.r₂_sq]
  have h₃ := cube_of_quadratic R.zeta_quadratic
  calc
    _ = 3 * b ^ 2 - 2 * b * R.eta * (R.zeta ^ 2 + R.zeta + 1) +
        R.eta ^ 2 * (R.zeta ^ 2 + R.zeta + R.zeta ^ 3) := by ring
    _ = _ := by rw [h₃, R.zeta_quadratic]; ring

theorem quartic_factor (x : K) : quartic a b x = ∏ i : Fin 4, (x - R.root i) := by
  let S := R.r₀ ^ 2 + R.r₁ ^ 2 + R.r₂ ^ 2
  let P := R.r₀ ^ 2 * R.r₁ ^ 2 + R.r₀ ^ 2 * R.r₂ ^ 2 + R.r₁ ^ 2 * R.r₂ ^ 2
  calc
    quartic a b x = x ^ 4 - 2 * S * x ^ 2 - 8 * (R.r₀ * R.r₁ * R.r₂) * x + S ^ 2 - 4 * P := by
      dsimp [S, P]
      rw [R.sum_squares, R.prod, R.sum_products]
      unfold quartic
      ring
    _ = _ := by simp [S, P, root, Fin.prod_univ_succ]; ring

theorem quartic_zero_iff (x : K) : quartic a b x = 0 ↔ ∃ i : Fin 4, x = R.root i := by
  classical
  rw [R.quartic_factor, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]

theorem quartic_zero (i : Fin 4) : quartic a b (R.root i) = 0 :=
  (R.quartic_zero_iff _).mpr ⟨i, rfl⟩

end Resolvent

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

private theorem val_sub_comm (x y : K) : v (x - y) = v (y - x) := by
  rw [← neg_sub y x, v.map_neg]

/-- Valuations of differences of the four signed roots reduce to the six sums and
differences of the three square roots. -/
private theorem Resolvent.root_difference_property {a b : K} (R : Resolvent a b) (H : Γ₀ → Prop)
    (h₀₁p : H (v (2 * (R.r₀ + R.r₁)))) (h₀₂p : H (v (2 * (R.r₀ + R.r₂))))
    (h₁₂p : H (v (2 * (R.r₁ + R.r₂)))) (h₀₁m : H (v (2 * (R.r₀ - R.r₁))))
    (h₀₂m : H (v (2 * (R.r₀ - R.r₂)))) (h₁₂m : H (v (2 * (R.r₁ - R.r₂))))
    {i j : Fin 4} (hij : i ≠ j) : H (v (R.root i - R.root j)) := by
  have h₀₁ : H (v (R.root 0 - R.root 1)) := by
    rw [show R.root 0 - R.root 1 = 2 * (R.r₁ + R.r₂) by simp [root]; ring]
    exact h₁₂p
  have h₀₂ : H (v (R.root 0 - R.root 2)) := by
    rw [show R.root 0 - R.root 2 = 2 * (R.r₀ + R.r₂) by simp [root]; ring]
    exact h₀₂p
  have h₀₃ : H (v (R.root 0 - R.root 3)) := by
    rw [show R.root 0 - R.root 3 = 2 * (R.r₀ + R.r₁) by simp [root]; ring]
    exact h₀₁p
  have h₁₂ : H (v (R.root 1 - R.root 2)) := by
    rw [show R.root 1 - R.root 2 = 2 * (R.r₀ - R.r₁) by simp [root]; ring]
    exact h₀₁m
  have h₁₃ : H (v (R.root 1 - R.root 3)) := by
    rw [show R.root 1 - R.root 3 = 2 * (R.r₀ - R.r₂) by simp [root]; ring]
    exact h₀₂m
  have h₂₃ : H (v (R.root 2 - R.root 3)) := by
    rw [show R.root 2 - R.root 3 = 2 * (R.r₁ - R.r₂) by simp [root]; ring]
    exact h₁₂m
  have hlt (i j : Fin 4) (hij : i < j) : H (v (R.root i - R.root j)) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (False.elim ((by decide : ¬ _) hij)) | exact h₀₁ | exact h₀₂ |
        exact h₀₃ | exact h₁₂ | exact h₁₃ | exact h₂₃
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [val_sub_comm v]
    exact hlt j i h

private theorem zeta_valuation {z : K} (h : z ^ 2 + z + 1 = 0) : v z = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
  rw [← map_pow, cube_of_quadratic h, map_one]

private theorem val_three [CharZero K] (h₂ : v (2 : K) < 1) : v (3 : K) = 1 := by
  rw [show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h₂]

private theorem zeta_differences [CharZero K] {z : K} (h : z ^ 2 + z + 1 = 0)
    (h₂ : v (2 : K) < 1) : v (1 - z) = 1 ∧ v (1 - z ^ 2) = 1 ∧ v (z - z ^ 2) = 1 := by
  have hz := zeta_valuation v h
  have h₁ : v (1 - z) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    rw [← map_pow, show (1 - z) ^ 2 = -3 * z by linear_combination h, map_mul, hz, mul_one]
    rw [v.map_neg, val_three v h₂]
  have hplus : v (1 + z) = 1 := by
    rw [show 1 + z = -(z ^ 2) by linear_combination h, v.map_neg, map_pow, hz, one_pow]
  refine ⟨h₁, ?_, ?_⟩
  · rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, map_mul, h₁, hplus, one_mul]
  · rw [show z - z ^ 2 = z * (1 - z) by ring, map_mul, hz, h₁, one_mul]

private theorem Resolvent.radicand_differences [CharZero K] {a b : K} (R : Resolvent a b)
    (h₂ : v (2 : K) < 1) :
    v (R.r₀ ^ 2 - R.r₁ ^ 2) = v R.eta ∧ v (R.r₀ ^ 2 - R.r₂ ^ 2) = v R.eta ∧
      v (R.r₁ ^ 2 - R.r₂ ^ 2) = v R.eta := by
  obtain ⟨h₁, h₂', h₃⟩ := zeta_differences v R.zeta_quadratic h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [R.r₀_sq, R.r₁_sq, show -b + R.eta - (-b + R.zeta * R.eta) =
      (1 - R.zeta) * R.eta by ring, map_mul, h₁, one_mul]
  · rw [R.r₀_sq, R.r₂_sq, show -b + R.eta - (-b + R.zeta ^ 2 * R.eta) =
      (1 - R.zeta ^ 2) * R.eta by ring, map_mul, h₂', one_mul]
  · rw [R.r₁_sq, R.r₂_sq, show -b + R.zeta * R.eta - (-b + R.zeta ^ 2 * R.eta) =
      (R.zeta - R.zeta ^ 2) * R.eta by ring, map_mul, h₃, one_mul]

theorem Resolvent.r_integral {a b : K} (R : Resolvent a b) (hb : v b ≤ 1) (he : v R.eta ≤ 1) :
    v R.r₀ ≤ 1 ∧ v R.r₁ ≤ 1 ∧ v R.r₂ ≤ 1 := by
  have hz := zeta_valuation v R.zeta_quadratic
  have hb' : v (-b) ≤ 1 := by simpa only [v.map_neg] using hb
  have h₁ : v (R.zeta * R.eta) ≤ 1 := by rw [map_mul, hz, one_mul]; exact he
  have h₂ : v (R.zeta ^ 2 * R.eta) ≤ 1 := by
    rw [map_mul, map_pow, hz, one_pow, one_mul]
    exact he
  have hi (x c : K) (h : x ^ 2 = -b + c) (hc : v c ≤ 1) : v x ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le
    rw [← map_pow, h, one_pow]
    exact v.map_add_le hb' hc
  exact ⟨hi _ _ R.r₀_sq he, hi _ _ R.r₁_sq h₁, hi _ _ R.r₂_sq h₂⟩

private theorem val_pair_of_sq_sub_unit {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (h : v (x ^ 2 - y ^ 2) = 1) : v (x - y) = 1 ∧ v (x + y) = 1 := by
  have hm := v.map_sub_le hx hy
  have hp := v.map_add_le hx hy
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, map_mul] at h
  refine ⟨le_antisymm hm ?_, le_antisymm hp ?_⟩
  · calc
      1 = v (x - y) * v (x + y) := h.symm
      _ ≤ v (x - y) * 1 := by gcongr
      _ = _ := mul_one _
  · calc
      1 = v (x - y) * v (x + y) := h.symm
      _ ≤ 1 * v (x + y) := by gcongr
      _ = _ := one_mul _

/-- An integral `b` and a unit `η` put the four roots at pairwise distance `v 2`. -/
theorem Resolvent.unit_separation [CharZero K] {a b : K} (R : Resolvent a b)
    (h₂ : v (2 : K) < 1) (hb : v b ≤ 1) (he : v R.eta = 1) {i j : Fin 4} (hij : i ≠ j) :
    v (R.root i - R.root j) = v (2 : K) := by
  obtain ⟨hr₀, hr₁, hr₂⟩ := R.r_integral v hb he.le
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := R.radicand_differences v h₂
  obtain ⟨hm₀₁, hp₀₁⟩ := val_pair_of_sq_sub_unit v hr₀ hr₁ (h₀₁.trans he)
  obtain ⟨hm₀₂, hp₀₂⟩ := val_pair_of_sq_sub_unit v hr₀ hr₂ (h₀₂.trans he)
  obtain ⟨hm₁₂, hp₁₂⟩ := val_pair_of_sq_sub_unit v hr₁ hr₂ (h₁₂.trans he)
  apply R.root_difference_property v (fun x => x = v (2 : K)) _ _ _ _ _ _ hij <;>
    simp [map_mul, hp₀₁, hp₀₂, hp₁₂, hm₀₁, hm₀₂, hm₁₂]

private theorem val_pair_of_sq_sub_two [CharZero K] {x y : K} (h₂ : v (2 : K) < 1)
    (hy : v y = 1) (h : v (x ^ 2 - y ^ 2) = v (2 : K)) :
    v (x - y) ^ 2 = v (2 : K) ∧ v (x + y) ^ 2 = v (2 : K) := by
  have ht : v (2 * y) = v (2 : K) := by rw [map_mul, hy, mul_one]
  have hs : x + y = (x - y) + 2 * y := by ring
  have h₂pos : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, map_mul] at h
  have hlarge : v (2 : K) < v (x - y) := by
    by_contra! he
    have he' : v (x + y) ≤ v (2 : K) := by
      rw [hs]
      exact v.map_add_le he ht.le
    have hle : v (x - y) * v (x + y) ≤ v (2 : K) * v (2 : K) := by gcongr
    rw [h] at hle
    have hlt := mul_lt_mul_of_pos_left h₂ h₂pos
    rw [mul_one] at hlt
    exact hlt.not_ge hle
  have happ : v (x + y) = v (x - y) := by
    rw [hs]
    exact v.map_add_eq_of_lt_left (ht.trans_lt hlarge)
  rw [happ, ← pow_two] at h
  exact ⟨h, happ.symm ▸ h⟩

/-- When `b` is a unit and `η` has the value of `2`, the squared separation is `(v 2)^3`.
This covers the representative with `(a,b,η) = (-3,-1,2)`. -/
theorem Resolvent.two_separation_sq [CharZero K] {a b : K} (R : Resolvent a b)
    (h₂ : v (2 : K) < 1) (hb : v b = 1) (he : v R.eta = v (2 : K))
    {i j : Fin 4} (hij : i ≠ j) : v (R.root i - R.root j) ^ 2 = v (2 : K) ^ 3 := by
  have hz := zeta_valuation v R.zeta_quadratic
  have hb' : v (-b) = 1 := by rwa [v.map_neg]
  have h₁ : v (R.zeta * R.eta) = v (2 : K) := by rw [map_mul, hz, one_mul, he]
  have h₂' : v (R.zeta ^ 2 * R.eta) = v (2 : K) := by
    rw [map_mul, map_pow, hz, one_pow, one_mul, he]
  have hunit {x c : K} (h : x ^ 2 = -b + c) (hc : v c = v (2 : K)) : v x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    rw [← map_pow, h, v.map_add_eq_of_lt_left (hc.trans_lt (h₂.trans_eq hb'.symm)), hb']
  have hr₁ := hunit R.r₁_sq h₁
  have hr₂ := hunit R.r₂_sq h₂'
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := R.radicand_differences v h₂
  obtain ⟨hm₀₁, hp₀₁⟩ := val_pair_of_sq_sub_two v h₂ hr₁ (h₀₁.trans he)
  obtain ⟨hm₀₂, hp₀₂⟩ := val_pair_of_sq_sub_two v h₂ hr₂ (h₀₂.trans he)
  obtain ⟨hm₁₂, hp₁₂⟩ := val_pair_of_sq_sub_two v h₂ hr₂ (h₁₂.trans he)
  have hmul (s : K) (hs : v s ^ 2 = v (2 : K)) : v (2 * s) ^ 2 = v (2 : K) ^ 3 := by
    rw [map_mul, mul_pow, hs, ← pow_succ]
  exact R.root_difference_property v (fun x => x ^ 2 = v (2 : K) ^ 3)
    (hmul _ hp₀₁) (hmul _ hp₀₂) (hmul _ hp₁₂) (hmul _ hm₀₁) (hmul _ hm₀₂)
    (hmul _ hm₁₂) hij

theorem Resolvent.two_separation [CharZero K] {a b : K} (R : Resolvent a b)
    (h₂ : v (2 : K) < 1) (hb : v b = 1) (he : v R.eta = v (2 : K))
    {t : Γ₀} (ht : t ^ 4 = v (2 : K)) {i j : Fin 4} (hij : i ≠ j) :
    v (R.root i - R.root j) = t ^ 6 := by
  apply (sq_eq_sq₀ zero_le zero_le).mp
  rw [R.two_separation_sq v h₂ hb he hij, ← ht, ← pow_mul, ← pow_mul]

theorem close_index_of_product_bound {roots : Fin 4 → K} {x : K} {u δ : Γ₀}
    (hu : 0 < u) (hδ : δ < u) (hsep : ∀ ⦃i j⦄, i ≠ j → v (roots i - roots j) = u)
    (h : v (∏ i : Fin 4, (x - roots i)) ≤ δ * u ^ 3) :
    ∃! j : Fin 4, v (x - roots j) ≤ δ := by
  classical
  have hδu : δ * u ^ 3 < u ^ 4 :=
    (mul_lt_mul_of_pos_right hδ (pow_pos hu 3)).trans_eq (pow_succ' u 3).symm
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, v (x - roots j) < u := by
    by_contra! hn
    have hle : u ^ 4 ≤ ∏ i : Fin 4, v (x - roots i) := by
      simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin 4 => u)
        (g := fun i => v (x - roots i)) (fun i _ => hn i))
    rw [← map_prod] at hle
    exact (h.trans_lt hδu).not_ge hle
  have hrest {i : Fin 4} (hi : i ≠ j) : v (x - roots i) = u := by
    have hd := hsep hi.symm
    rw [show x - roots i = (x - roots j) + (roots j - roots i) by ring]
    exact (v.map_add_eq_of_lt_right (hj.trans_eq hd.symm)).trans hd
  have hfactor : v (∏ i : Fin 4, (x - roots i)) = v (x - roots j) * u ^ 3 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have he : ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase j, v (x - roots i) =
        ∏ _i ∈ (Finset.univ : Finset (Fin 4)).erase j, u :=
      Finset.prod_congr rfl (fun i hi => hrest (Finset.ne_of_mem_erase hi))
    rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  have hj' : v (x - roots j) ≤ δ := by
    by_contra! hn
    rw [hfactor] at h
    exact (mul_lt_mul_of_pos_right hn (pow_pos hu 3)).not_ge h
  refine ⟨j, hj', ?_⟩
  intro i hi
  by_contra hn
  rw [hrest hn] at hi
  exact hδ.not_ge hi

/-- Beyond the pairwise separation of the roots, the quartic value determines
the distance to its unique close root. -/
theorem Resolvent.close_root {a b x : K} (R : Resolvent a b) {u δ : Γ₀}
    (hu : 0 < u) (hδ : δ < u) (hsep : ∀ ⦃i j⦄, i ≠ j → v (R.root i - R.root j) = u)
    (h : v (quartic a b x) ≤ δ * u ^ 3) :
    ∃! y : K, quartic a b y = 0 ∧ v (x - y) ≤ δ := by
  rw [R.quartic_factor] at h
  obtain ⟨j, hj, hjunique⟩ := close_index_of_product_bound v hu hδ hsep h
  refine ⟨R.root j, ⟨R.quartic_zero j, hj⟩, ?_⟩
  intro y hy
  obtain ⟨i, rfl⟩ := (R.quartic_zero_iff y).mp hy.1
  rw [hjunique i hy.2]

private theorem valuation_int_le_one (m : ℤ) : v (m : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases m with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

private theorem val_int_of_pow_dvd {m : ℤ} {n : ℕ} (h : (2 : ℤ) ^ n ∣ m) :
    v (m : K) ≤ v (2 : K) ^ n := by
  obtain ⟨r, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow]
  calc
    _ ≤ v (2 : K) ^ n * 1 := by gcongr; exact valuation_int_le_one v r
    _ = _ := mul_one _

/-- For integral radicands, the signed roots are integral and `x² - b` is divisible by `2`. -/
theorem Resolvent.root_integral_and_square_sub {a b : K} (R : Resolvent a b)
    (hb : v b ≤ 1) (he : v R.eta ≤ 1) (i : Fin 4) :
    v (R.root i) ≤ 1 ∧ v (R.root i ^ 2 - b) ≤ v (2 : K) := by
  obtain ⟨h₀, h₁, h₂⟩ := R.r_integral v hb he
  have hmul {s t : K} (hs : v s ≤ 1) (ht : v t ≤ 1) : v (s * t) ≤ 1 := by
    rw [map_mul, ← one_mul (1 : Γ₀)]
    gcongr
  have h (x y z : K) (hx : v x ≤ 1) (hy : v y ≤ 1) (hz : v z ≤ 1)
      (hs : x ^ 2 + y ^ 2 + z ^ 2 = -3 * b) :
      v (x + y + z) ≤ 1 ∧ v ((x + y + z) ^ 2 - b) ≤ v (2 : K) := by
    refine ⟨v.map_add_le (v.map_add_le hx hy) hz, ?_⟩
    rw [show (x + y + z) ^ 2 - b = 2 * (x * y + x * z + y * z - 2 * b) by
      linear_combination hs, map_mul]
    have h₂b : v (2 * b) ≤ 1 := hmul (by simpa using valuation_int_le_one v 2) hb
    have hp := v.map_sub_le (v.map_add_le (v.map_add_le (hmul hx hy) (hmul hx hz)) (hmul hy hz)) h₂b
    calc
      _ ≤ v (2 : K) * 1 := by gcongr
      _ = _ := mul_one _
  fin_cases i
  · exact h _ _ _ h₀ h₁ h₂ R.sum_squares
  · simpa [root, sub_eq_add_neg] using
        h R.r₀ (-R.r₁) (-R.r₂) h₀ (by rwa [v.map_neg]) (by rwa [v.map_neg])
          (by simpa only [neg_sq] using R.sum_squares)
  · simpa [root, sub_eq_add_neg] using
        h (-R.r₀) R.r₁ (-R.r₂) (by rwa [v.map_neg]) h₁ (by rwa [v.map_neg])
          (by simpa only [neg_sq] using R.sum_squares)
  · simpa [root, sub_eq_add_neg] using
        h (-R.r₀) (-R.r₁) R.r₂ (by rwa [v.map_neg]) (by rwa [v.map_neg]) h₂
          (by simpa only [neg_sq] using R.sum_squares)

theorem Resolvent.root_unit_of_b_unit [CharZero K] {a b : K} (R : Resolvent a b)
    (h₂ : v (2 : K) < 1) (ha : v a ≤ 1) (hb : v b = 1) (he : v R.eta ≤ 1) (i : Fin 4) :
    v (R.root i) = 1 := by
  let x := R.root i
  have hx : v x ≤ 1 := (R.root_integral_and_square_sub v hb.le he i).1
  by_contra hn
  have hlt := lt_of_le_of_ne hx hn
  have hpow {n : ℕ} (hn : n ≠ 0) : v (x ^ n) < 1 := by
    rw [map_pow]
    simpa only [one_pow] using pow_lt_pow_left₀ hlt zero_le hn
  have hmul {s t : K} (hs : v s ≤ 1) (ht : v t ≤ 1) : v (s * t) ≤ 1 := by
    rw [map_mul, ← one_mul (1 : Γ₀)]
    gcongr
  have hmul' {s t : K} (hs : v s ≤ 1) (ht : v t < 1) : v (s * t) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hs zero_le).trans_lt (by rwa [one_mul])
  have h₆ : v (6 * b * x ^ 2) < 1 := hmul'
    (hmul (by simpa using valuation_int_le_one v 6) hb.le) (hpow (by decide))
  have h₈ : v (8 * a * x) < 1 := hmul'
    (hmul (by simpa using valuation_int_le_one v 8) ha) hlt
  have hsum := v.map_sub_lt (v.map_add_lt (hpow (by decide : 4 ≠ 0)) h₆) h₈
  have hv : x ^ 4 + 6 * b * x ^ 2 - 8 * a * x = 3 * b ^ 2 := by
    have hq := R.quartic_zero i
    change quartic a b x = 0 at hq
    unfold quartic at hq
    linear_combination hq
  rw [hv, map_mul, map_pow, val_three v h₂, hb, one_pow, one_mul] at hsum
  exact lt_irrefl _ hsum

/-- A unit sufficiently close to a cube has a cube root at the same distance
from the given unit. -/
theorem exists_close_cube_root [CharZero K] [IsAlgClosed K] {c y z : K}
    (h₂ : v (2 : K) < 1) (hz : z ^ 2 + z + 1 = 0) (hy : v y = 1)
    (hc : v (c - y ^ 3) < 1) : ∃ s : K, s ^ 3 = c ∧ v (s - y) = v (c - y ^ 3) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 3) (by decide)
  have hz₃ := cube_of_quadratic hz
  have hw : ∃ w : K, w ^ 3 = c ∧ v (w - y) < 1 := by
    by_cases h₀ : v (r - y) < 1
    · exact ⟨r, hr, h₀⟩
    by_cases h₁ : v (z * r - y) < 1
    · exact ⟨z * r, by rw [mul_pow, hz₃, hr, one_mul], h₁⟩
    refine ⟨z ^ 2 * r, by rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by decide,
      pow_mul, hz₃, one_pow, hr, one_mul], ?_⟩
    by_contra! h₂'
    rw [← hr, ← cubeRadicands y r z hz, map_mul, map_mul] at hc
    have H₀ : 1 ≤ v (-y + r) := by simpa [sub_eq_add_neg, add_comm] using le_of_not_gt h₀
    have H₁ : 1 ≤ v (-y + z * r) := by simpa [sub_eq_add_neg, add_comm] using le_of_not_gt h₁
    have H₂ : 1 ≤ v (-y + z ^ 2 * r) := by simpa [sub_eq_add_neg, add_comm] using h₂'
    have H : 1 * 1 * 1 ≤ v (-y + r) * v (-y + z * r) * v (-y + z ^ 2 * r) := by gcongr
    simp only [one_mul] at H
    exact hc.not_ge H
  obtain ⟨s, hs, hnear⟩ := hw
  refine ⟨s, hs, ?_⟩
  have hvs : v s = 1 := by
    rw [show s = (s - y) + y by ring]
    exact (v.map_add_eq_of_lt_right (hnear.trans_eq hy.symm)).trans hy
  have h₁ : v (s + 2 * y) ≤ 1 := by
    apply v.map_add_le hvs.le
    rw [map_mul, hy, mul_one]
    exact h₂.le
  have hnear' : v ((s - y) * (s + 2 * y)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h₁ zero_le).trans_lt (by rwa [mul_one])
  have h₃ : v (3 * y ^ 2) = 1 := by rw [map_mul, map_pow, hy, one_pow, val_three v h₂, one_mul]
  have hu : v (s ^ 2 + s * y + y ^ 2) = 1 := by
    rw [show s ^ 2 + s * y + y ^ 2 = (s - y) * (s + 2 * y) + 3 * y ^ 2 by ring]
    exact (v.map_add_eq_of_lt_right (hnear'.trans_eq h₃.symm)).trans h₃
  rw [← hs, show s ^ 3 - y ^ 3 = (s - y) * (s ^ 2 + s * y + y ^ 2) by ring,
    map_mul, hu, mul_one]

private theorem pow_antitone {t : Γ₀} (ht : 0 < t) (ht' : t < 1) :
    Antitone fun n : ℕ => t ^ n := by
  intro m n h
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (pow_lt_pow_right_of_lt_one₀ ht ht' h).le

private theorem quartic_comparison_bound [CharZero K] {a b a' b' : ℤ} {x : K} {t : Γ₀}
    (ht : 0 < t) (ht' : t < 1) (h₂ : v (2 : K) = t ^ 4)
    (ha : (2 : ℤ) ^ 2 ∣ a' - a) (hb : (2 : ℤ) ^ 3 ∣ b' - b)
    {k l : ℕ} (hx : v x ≤ t ^ k) (hxb : v (x ^ 2 - (b : K)) ≤ t ^ l)
    (hq : quartic (a : K) (b : K) x = 0) :
    v (quartic (a' : K) (b' : K) x) ≤ t ^ min (16 + min l 8) (20 + k) := by
  let A := (a' : K) - (a : K)
  let B := (b' : K) - (b : K)
  let C := 2 * (x ^ 2 - (b : K)) - B
  have Hₐ : v A ≤ t ^ 8 := by
    dsimp [A]
    rw [← Int.cast_sub]
    simpa only [h₂, ← pow_mul] using val_int_of_pow_dvd v ha
  have Hᵦ : v B ≤ t ^ 12 := by
    dsimp [B]
    rw [← Int.cast_sub]
    simpa only [h₂, ← pow_mul] using val_int_of_pow_dvd v hb
  have Hc : v C ≤ t ^ (4 + min l 8) := by
    apply v.map_sub_le
    · rw [map_mul, h₂]
      calc
        _ ≤ t ^ 4 * t ^ l := by gcongr
        _ ≤ _ := by
          rw [← pow_add]
          exact pow_antitone ht ht' (by omega)
    · exact Hᵦ.trans (pow_antitone ht ht' (by omega))
  have H₂ : v (2 : K) < 1 := h₂.trans_lt
    (by simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 0 < 4))
  have H₈ : v (8 : K) = t ^ 12 := by
    rw [show (8 : K) = 2 ^ 3 by norm_num, map_pow, h₂, ← pow_mul]
  have Hleft : v (3 * B * C) ≤ t ^ (16 + min l 8) := by
    rw [map_mul, map_mul, val_three v H₂, one_mul]
    calc
      _ ≤ t ^ 12 * t ^ (4 + min l 8) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  have Hright : v (8 * A * x) ≤ t ^ (20 + k) := by
    rw [map_mul, map_mul, H₈]
    calc
      _ ≤ t ^ 12 * t ^ 8 * t ^ k := by gcongr
      _ = _ := by simp only [← pow_add]
  have heq : quartic (a' : K) (b' : K) x = 3 * B * C - 8 * A * x := by
    dsimp [quartic, A, B, C] at hq ⊢
    linear_combination hq
  rw [heq]
  exact v.map_sub_le
    (Hleft.trans (pow_antitone ht ht' (min_le_left _ _)))
    (Hright.trans (pow_antitone ht ht' (min_le_right _ _)))

/-- Modulo `4` in `a` and `8` in `b`, evaluation at a root changes by at least five
powers of `2`. This is the precision needed for the roots of unit value. -/
theorem Resolvent.congruent_quartic_bound [CharZero K] {a b a' b' : ℤ}
    (R : Resolvent (a : K) (b : K)) {t : Γ₀} (ht : 0 < t) (ht' : t < 1)
    (h₂ : v (2 : K) = t ^ 4) (he : v R.eta ≤ 1)
    (ha : (2 : ℤ) ^ 2 ∣ a' - a) (hb : (2 : ℤ) ^ 3 ∣ b' - b) (i : Fin 4) :
    v (quartic (a' : K) (b' : K) (R.root i)) ≤ t ^ 20 := by
  obtain ⟨hx, hxb⟩ := R.root_integral_and_square_sub v (valuation_int_le_one v b) he i
  rw [h₂] at hxb
  have hx' : v (R.root i) ≤ t ^ 0 := by rwa [pow_zero]
  have h := quartic_comparison_bound v ht ht' h₂ ha hb hx' hxb (R.quartic_zero i)
  norm_num at h
  exact h

private theorem even_b_root_bounds [CharZero K] {a b x : K} {t : Γ₀}
    (ht : 0 < t) (ht' : t < 1) (h₂ : v (2 : K) = t ^ 4)
    (ha : v a ≤ 1) (hb : v b = t ^ 4) (hx : v x ≤ 1) (hq : quartic a b x = 0) :
    v x = t ^ 2 ∧ v (x ^ 2 - b) ≤ t ^ 6 := by
  have H₂ : v (2 : K) < 1 := h₂.trans_lt
    (by simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 0 < 4))
  have h₃ := val_three v H₂
  have h₆ : v (6 : K) = t ^ 4 := by
    rw [show (6 : K) = 2 * 3 by norm_num, map_mul, h₂, h₃, mul_one]
  have h₈ : v (8 : K) = t ^ 12 := by
    rw [show (8 : K) = 2 ^ 3 by norm_num, map_pow, h₂, ← pow_mul]
  have h₃b : v (3 * b ^ 2) = t ^ 8 := by
    rw [map_mul, map_pow, h₃, one_mul, hb, ← pow_mul]
  have h₂b : v (2 * b) = t ^ 8 := by rw [map_mul, h₂, hb, ← pow_add]
  have h₂bb : v (2 * b ^ 2) = t ^ 12 := by
    rw [map_mul, map_pow, h₂, hb, ← pow_mul, ← pow_add]
  have h₆bx : v (6 * b * x ^ 2) = t ^ 8 * v x ^ 2 := by
    rw [map_mul, map_mul, map_pow, h₆, hb, ← pow_add]
  have h₈ax : v (8 * a * x) ≤ t ^ 12 := by
    rw [map_mul, map_mul, h₈]
    calc
      _ ≤ t ^ 12 * 1 * 1 := by gcongr
      _ = _ := by rw [mul_one, mul_one]
  have he : x ^ 4 - 3 * b ^ 2 = -(6 * b * x ^ 2) + 8 * a * x := by
    unfold quartic at hq
    linear_combination hq
  have hd : v (x ^ 4 - 3 * b ^ 2) ≤ t ^ 8 := by
    rw [he]
    apply v.map_add_le _ (h₈ax.trans (pow_antitone ht ht' (by decide : 8 ≤ 12)))
    rw [v.map_neg, h₆bx]
    calc
      _ ≤ t ^ 8 * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le hx 2) zero_le
      _ = _ := mul_one _
  have hxl : v x ≤ t ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) zero_le
    rw [← map_pow, ← pow_mul, show x ^ 4 = (x ^ 4 - 3 * b ^ 2) + 3 * b ^ 2 by ring]
    exact v.map_add_le hd h₃b.le
  have h₆bxb : v (6 * b * x ^ 2) ≤ t ^ 12 := by
    rw [h₆bx]
    calc
      _ ≤ t ^ 8 * (t ^ 2) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hdl : v (x ^ 4 - 3 * b ^ 2) < t ^ 8 := by
    rw [he]
    exact (v.map_add_le (by simpa only [v.map_neg] using h₆bxb) h₈ax).trans_lt
      (pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 8 < 12))
  have hx₄ : v (x ^ 4) = t ^ 8 := by
    rw [show x ^ 4 = (x ^ 4 - 3 * b ^ 2) + 3 * b ^ 2 by ring]
    exact (v.map_add_eq_of_lt_right (hdl.trans_eq h₃b.symm)).trans h₃b
  have hx₂ : v x = t ^ 2 := by
    refine le_antisymm hxl ?_
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) zero_le
    rw [← map_pow, ← pow_mul, hx₄]
  refine ⟨hx₂, ?_⟩
  have hp : v ((x ^ 2 - b) * (x ^ 2 + b)) ≤ t ^ 12 := by
    rw [show (x ^ 2 - b) * (x ^ 2 + b) = -(6 * b * x ^ 2) + 8 * a * x + 2 * b ^ 2 by
      unfold quartic at hq
      linear_combination hq]
    exact v.map_add_le (v.map_add_le (by simpa only [v.map_neg] using h₆bxb) h₈ax) h₂bb.le
  by_contra! hlarge
  have hlarge' := (pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 6 < 8)).trans hlarge
  have hplus : v (x ^ 2 + b) = v (x ^ 2 - b) := by
    rw [show x ^ 2 + b = (x ^ 2 - b) + 2 * b by ring]
    exact v.map_add_eq_of_lt_left (h₂b.trans_lt hlarge')
  rw [map_mul, hplus, ← pow_two, show t ^ 12 = (t ^ 6) ^ 2 by rw [← pow_mul]] at hp
  exact (pow_lt_pow_left₀ hlarge zero_le (by decide : 2 ≠ 0)).not_ge hp

/-- When `v b = v 2`, a root has value `t²` and the quartic comparison gains two
additional powers of `t`, where `t⁴ = v 2`. -/
theorem Resolvent.congruent_quartic_bound_even_b [CharZero K] {a b a' b' : ℤ}
    (R : Resolvent (a : K) (b : K)) {t : Γ₀} (ht : 0 < t) (ht' : t < 1)
    (h₂ : v (2 : K) = t ^ 4) (he : v R.eta ≤ 1) (hbv : v (b : K) = t ^ 4)
    (ha : (2 : ℤ) ^ 2 ∣ a' - a) (hb : (2 : ℤ) ^ 3 ∣ b' - b) (i : Fin 4) :
    v (R.root i) = t ^ 2 ∧ v (quartic (a' : K) (b' : K) (R.root i)) ≤ t ^ 22 := by
  have hint := (R.root_integral_and_square_sub v (valuation_int_le_one v b) he i).1
  obtain ⟨hx, hxb⟩ := even_b_root_bounds v ht ht' h₂ (valuation_int_le_one v a) hbv hint
    (R.quartic_zero i)
  refine ⟨hx, ?_⟩
  have h := quartic_comparison_bound v ht ht' h₂ ha hb hx.le hxb (R.quartic_zero i)
  norm_num at h
  exact h

theorem Resolvent.congruent_close_root [CharZero K] {a b a' b' : ℤ}
    (R : Resolvent (a : K) (b : K)) (S : Resolvent (a' : K) (b' : K)) {t : Γ₀}
    (ht : 0 < t) (ht' : t < 1) (h₂ : v (2 : K) = t ^ 4) (he : v R.eta ≤ 1)
    (he' : v S.eta = 1) (ha : (2 : ℤ) ^ 2 ∣ a' - a) (hb : (2 : ℤ) ^ 3 ∣ b' - b) (i : Fin 4) :
    ∃! y : K, quartic (a' : K) (b' : K) y = 0 ∧ v (R.root i - y) ≤ t ^ 8 := by
  have hv₂ : v (2 : K) < 1 := h₂.trans_lt
    (by simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 0 < 4))
  apply S.close_root v (u := v (2 : K)) (by rw [h₂]; exact pow_pos ht _)
    (by rw [h₂]; exact pow_lt_pow_right_of_lt_one₀ ht ht' (by decide))
    (fun _ _ h => S.unit_separation v hv₂ (valuation_int_le_one v b') he' h)
  rw [h₂, ← pow_mul, ← pow_add]
  exact R.congruent_quartic_bound v ht ht' h₂ he ha hb i

theorem Resolvent.congruent_close_root_even_b [CharZero K] {a b a' b' : ℤ}
    (R : Resolvent (a : K) (b : K)) (S : Resolvent (a' : K) (b' : K)) {t : Γ₀}
    (ht : 0 < t) (ht' : t < 1) (h₂ : v (2 : K) = t ^ 4) (he : v R.eta ≤ 1)
    (he' : v S.eta = 1) (hbv : v (b : K) = t ^ 4)
    (ha : (2 : ℤ) ^ 2 ∣ a' - a) (hb : (2 : ℤ) ^ 3 ∣ b' - b) (i : Fin 4) :
    v (R.root i) = t ^ 2 ∧ ∃! y : K, quartic (a' : K) (b' : K) y = 0 ∧ v (R.root i - y) ≤ t ^ 10 := by
  obtain ⟨hx, hq⟩ := R.congruent_quartic_bound_even_b v ht ht' h₂ he hbv ha hb i
  refine ⟨hx, ?_⟩
  have hv₂ : v (2 : K) < 1 := h₂.trans_lt
    (by simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ ht ht' (by decide : 0 < 4))
  apply S.close_root v (u := v (2 : K)) (by rw [h₂]; exact pow_pos ht _)
    (by rw [h₂]; exact pow_lt_pow_right_of_lt_one₀ ht ht' (by decide))
    (fun _ _ h => S.unit_separation v hv₂ (valuation_int_le_one v b') he' h)
  rw [h₂, ← pow_mul, ← pow_add]
  exact hq

end Valuation

end Conjectures.Goldbach.FnsTwistsAtTwoAux.QuarticSeparation
