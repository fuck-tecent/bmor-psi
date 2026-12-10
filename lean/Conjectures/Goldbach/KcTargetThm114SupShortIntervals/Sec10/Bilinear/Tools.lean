import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

/-! Block (b), KTb: elementary tools for the bilinear sums.
* `halfint_endpoints`: a closed real interval, on the integers `1 ≤ v < N`, is an open interval
  `(α, β)` with half-integer endpoints in `[1/2, N]`.
* `sum_bump0_dyadic`: `∑_{j ≤ log₂ N + 1} ϕ(a / 2^j) = 1` for `2 ≤ a ≤ N` (`ϕ = bump0`).
* `bump0_eq_zero_of_le`, `bump0_eq_zero_of_ge`: the support of `ϕ(a/Y)` is `(Y, 4Y)`.
* `card_le_of_ap`: a set of integers in `[u, w]` that are pairwise congruent modulo `a`
  has at most `(w - u)/a + 1` elements. -/

namespace KcSec10.Bil

open Finset

theorem half_lt_iff (v c : ℤ) : (c : ℝ) - 1 / 2 < (v : ℝ) ↔ c ≤ v := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 : v + 1 ≤ c := hc
    have h2 : (v : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast h1
    linarith
  · intro h
    have : (c : ℝ) ≤ v := by exact_mod_cast h
    linarith

theorem natCast_ne_half (k : ℤ) (v : ℕ) : (v : ℝ) ≠ (k : ℝ) - 1 / 2 := by
  intro h
  have h1 := half_lt_iff (v : ℤ) k
  have h2 := half_lt_iff (v : ℤ) (k + 1)
  push_cast at h1 h2
  rw [← h] at h1
  have : ¬ (k ≤ (v : ℤ)) := fun hk => (lt_irrefl _ (h1.mpr hk))
  have h3 : (v : ℤ) + 1 ≤ k := by omega
  have h4 : (v : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h3
  linarith

/-- Half-integer endpoints for a closed interval, on `1 ≤ v < N`. -/
theorem halfint_endpoints (N : ℕ) (hN : 1 ≤ N) (x y : ℝ) :
    ∃ α β : ℝ, 1 / 2 ≤ α ∧ α ≤ β ∧ β ≤ (N : ℝ) ∧
      (∀ v : ℕ, 1 ≤ v → v < N → ((α < (v : ℝ) ∧ (v : ℝ) < β) ↔ (x ≤ (v : ℝ) ∧ (v : ℝ) ≤ y))) ∧
      (∀ v : ℕ, (v : ℝ) ≠ α ∧ (v : ℝ) ≠ β) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set c : ℤ := ⌈x⌉ with hc
  set d : ℤ := ⌊y⌋ with hd
  set α : ℝ := min (max (((1 : ℤ) : ℝ) - 1 / 2) ((c : ℝ) - 1 / 2)) (((N : ℤ) : ℝ) - 1 / 2) with hα
  set β : ℝ := max α (min (((d + 1 : ℤ) : ℝ) - 1 / 2) (((N : ℤ) : ℝ) - 1 / 2)) with hβ
  have hα1 : 1 / 2 ≤ α := by
    rw [hα]; push_cast
    apply le_min
    · exact le_trans (by norm_num) (le_max_left _ _)
    · linarith
  have hαN : α ≤ (N : ℝ) := by
    rw [hα]; push_cast
    exact le_trans (min_le_right _ _) (by linarith)
  have hβN : β ≤ (N : ℝ) := by
    rw [hβ]
    apply max_le hαN
    push_cast
    exact le_trans (min_le_right _ _) (by linarith)
  refine ⟨α, β, hα1, le_max_left _ _, hβN, ?_, ?_⟩
  · intro v hv1 hvN
    have hvN' : (v : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hvN
    have hvr : (v : ℝ) = ((v : ℤ) : ℝ) := by norm_cast
    -- `α < v ↔ x ≤ v`
    have hA : α < (v : ℝ) ↔ x ≤ (v : ℝ) := by
      rw [hα, min_lt_iff, max_lt_iff, hvr, half_lt_iff, half_lt_iff, half_lt_iff, hc,
        Int.ceil_le]
      constructor
      · rintro (⟨-, h⟩ | h)
        · exact h
        · omega
      · intro h
        left
        exact ⟨by exact_mod_cast hv1, h⟩
    have hB : (v : ℝ) < min (((d + 1 : ℤ) : ℝ) - 1 / 2) (((N : ℤ) : ℝ) - 1 / 2) ↔ (v : ℝ) ≤ y := by
      rw [lt_min_iff]
      have e1 : (v : ℝ) < ((d + 1 : ℤ) : ℝ) - 1 / 2 ↔ (v : ℤ) ≤ d := by
        rw [hvr]
        constructor
        · intro h
          by_contra hcon
          push Not at hcon
          have : d + 1 ≤ (v : ℤ) := hcon
          have : ((d + 1 : ℤ) : ℝ) ≤ ((v : ℤ) : ℝ) := by exact_mod_cast this
          linarith
        · intro h
          have : ((v : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
          push_cast; linarith
      have e2 : (v : ℝ) < ((N : ℤ) : ℝ) - 1 / 2 := by
        have : ((v : ℤ) : ℝ) + 1 ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hvN'
        rw [hvr]; linarith
      rw [e1, hd, Int.le_floor]
      constructor
      · rintro ⟨h, -⟩; exact_mod_cast h
      · intro h; exact ⟨by exact_mod_cast h, e2⟩
    rw [hβ, lt_max_iff]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 (not_lt.mpr h1.le)
      · exact ⟨hA.mp h1, hB.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hA.mpr h1, Or.inr (hB.mpr h2)⟩
  · intro v
    have hαc : α = ((1 : ℤ) : ℝ) - 1 / 2 ∨ α = (c : ℝ) - 1 / 2 ∨ α = ((N : ℤ) : ℝ) - 1 / 2 := by
      rw [hα]
      rcases min_choice (max (((1 : ℤ) : ℝ) - 1 / 2) ((c : ℝ) - 1 / 2)) (((N : ℤ) : ℝ) - 1 / 2)
        with h | h
      · rw [h]
        rcases max_choice (((1 : ℤ) : ℝ) - 1 / 2) ((c : ℝ) - 1 / 2) with h' | h'
        · left; exact h'
        · right; left; exact h'
      · right; right; exact h
    have hvα : (v : ℝ) ≠ α := by
      rcases hαc with h | h | h <;> rw [h] <;> exact natCast_ne_half _ v
    refine ⟨hvα, ?_⟩
    rw [hβ]
    rcases max_choice α (min (((d + 1 : ℤ) : ℝ) - 1 / 2) (((N : ℤ) : ℝ) - 1 / 2)) with h | h
    · rw [h]; exact hvα
    · rw [h]
      rcases min_choice (((d + 1 : ℤ) : ℝ) - 1 / 2) (((N : ℤ) : ℝ) - 1 / 2) with h' | h' <;>
        rw [h'] <;> exact natCast_ne_half _ v

/-! ## The dyadic partition of unity -/

theorem rho_eq_one {y : ℝ} (hy : 2 ≤ y) : KcThm26.rho y = 1 := by
  unfold KcThm26.rho
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem rho_eq_zero {y : ℝ} (hy : y ≤ 1) : KcThm26.rho y = 0 := by
  unfold KcThm26.rho
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sum_bump0_dyadic (N a : ℕ) (ha2 : 2 ≤ a) (haN : a ≤ N) :
    ∑ j ∈ Finset.range (Nat.log 2 N + 2), KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 1 := by
  have e : ∀ j : ℕ, KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) =
      KcThm26.rho ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) - KcThm26.rho ((a : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
    intro j
    unfold KcThm26.bump0
    congr 2
    push_cast
    rw [pow_succ]
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_range_sub']
  have h1 : KcThm26.rho ((a : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) = 1 := by
    apply rho_eq_one
    simp only [pow_zero, Nat.cast_one, div_one]
    exact_mod_cast ha2
  have h2 : KcThm26.rho ((a : ℝ) / ((2 ^ (Nat.log 2 N + 2) : ℕ) : ℝ)) = 0 := by
    apply rho_eq_zero
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hle : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (Nat.log 2 N + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : (0 : ℝ) < ((2 ^ (Nat.log 2 N + 2) : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast (le_trans haN (le_of_lt (lt_of_lt_of_le hlt hle)))
  rw [h1, h2, sub_zero]

theorem bump0_eq_zero_of_le {a Y : ℝ} (hY : 0 < Y) (h : a ≤ Y) : KcThm26.bump0 (a / Y) = 0 := by
  unfold KcThm26.bump0
  have h1 : a / Y ≤ 1 := by rw [div_le_one hY]; exact h
  have h2 : a / Y / 2 ≤ 1 := by
    rcases le_or_gt 0 (a / Y) with h0 | h0 <;> linarith
  rw [rho_eq_zero h1, rho_eq_zero h2, sub_zero]

theorem bump0_eq_zero_of_ge {a Y : ℝ} (hY : 0 < Y) (h : 4 * Y ≤ a) : KcThm26.bump0 (a / Y) = 0 := by
  unfold KcThm26.bump0
  have h1 : 2 ≤ a / Y := by rw [le_div_iff₀ hY]; linarith
  have h2 : 2 ≤ a / Y / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hY]; linarith
  rw [rho_eq_one h1, rho_eq_one h2, sub_self]

theorem abs_bump0_le (y : ℝ) : |KcThm26.bump0 y| ≤ 1 := by
  unfold KcThm26.bump0 KcThm26.rho
  have h1 := Real.smoothTransition.nonneg (y - 1)
  have h2 := Real.smoothTransition.le_one (y - 1)
  have h3 := Real.smoothTransition.nonneg (y / 2 - 1)
  have h4 := Real.smoothTransition.le_one (y / 2 - 1)
  rw [abs_le]; constructor <;> linarith

/-! ## Counting in a residue class -/

theorem card_le_of_ap (a : ℕ) (ha : 0 < a) (u w : ℝ) (huw : u ≤ w) (S : Finset ℕ)
    (hS : ∀ n ∈ S, u ≤ (n : ℝ) ∧ (n : ℝ) ≤ w)
    (hmod : ∀ n ∈ S, ∀ n' ∈ S, (a : ℤ) ∣ (n : ℤ) - (n' : ℤ)) :
    (S.card : ℝ) ≤ (w - u) / (a : ℝ) + 1 := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (w - u) / (a : ℝ) := div_nonneg (by linarith) (by positivity)
    linarith
  · set n₀ := S.min' hne with hn₀
    have hn₀S : n₀ ∈ S := S.min'_mem hne
    have hu : u ≤ (n₀ : ℝ) := (hS n₀ hn₀S).1
    set K : ℕ := ⌊(w - u) / (a : ℝ)⌋₊ with hK
    have hsub : S ⊆ (Finset.range (K + 1)).image (fun j => n₀ + a * j) := by
      intro n hn
      have hle : n₀ ≤ n := S.min'_le n hn
      obtain ⟨j, hj⟩ := hmod n hn n₀ hn₀S
      have hj0 : 0 ≤ j := by
        by_contra h
        push Not at h
        have : (a : ℤ) * j < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast ha) h
        omega
      lift j to ℕ using hj0
      have hneq : n = n₀ + a * j := by
        have : (n : ℤ) = (n₀ : ℤ) + (a : ℤ) * (j : ℤ) := by linarith
        exact_mod_cast this
      rw [Finset.mem_image]
      refine ⟨j, ?_, hneq.symm⟩
      rw [Finset.mem_range, Nat.lt_succ_iff, hK]
      apply Nat.le_floor
      have hnw : (n : ℝ) ≤ w := (hS n hn).2
      have hcast : (n : ℝ) = (n₀ : ℝ) + (a : ℝ) * (j : ℝ) := by rw [hneq]; push_cast; ring
      rw [le_div_iff₀ (by exact_mod_cast ha)]
      nlinarith
    calc (S.card : ℝ) ≤ (((Finset.range (K + 1)).image (fun j => n₀ + a * j)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Finset.range (K + 1)).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (K : ℝ) + 1 := by rw [Finset.card_range]; push_cast; ring
      _ ≤ (w - u) / (a : ℝ) + 1 := by
        have hwu : 0 ≤ (w - u) / (a : ℝ) := by
          have : u ≤ w := le_trans hu (hS n₀ hn₀S).2
          exact div_nonneg (by linarith) (by positivity)
        linarith [Nat.floor_le hwu]

end KcSec10.Bil
