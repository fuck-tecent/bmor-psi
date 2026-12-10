import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift Section 3.1 Cauchy-Schwarz with density `ς`

Proves `KcShiftUnif.squareSigmaU : KcShiftUnif.SquareSigmaUStmt` by adapting
`KcShiftTII.HA.squareSigma` using `KcShiftUnif.x_large_unif` in place of `KcShiftTII.HA.x_large`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftUnif

open KcShiftTII KcShiftTII.HA

theorem squareSigmaU : SquareSigmaUStmt := by
  intro β θ₂ ζ δ C ζβ B₀ k hβ0 hβ1 hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large_unif (β := β) (θ₂ := θ₂) (ζ := ζ) (k := k)
    hβ0 hβ1 hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, _, _, hLk, hLN_all⟩ := hx₀ x hx
  intro N _ hNbd lam M₁ M₂ a₁ b₁ c₂ d₂ α βc hdata h _ c _ ς hς hcς K hK hQ
  have hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := hLN_all N hNbd
  obtain ⟨hF, hR, _⟩ := hdata
  obtain ⟨_, _, hX1, hX2, haM, hbM, hcM, hdM⟩ := hR
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith) hL20
  have hXNr : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have := rpow_three_quarters_ge hxpos
    linarith
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by exact_mod_cast hXNr
  have h5x : ((5 * M₁ * M₂ : ℕ) : ℝ) ≤ 5 * x := by push_cast; linarith
  have h5xn : 5 * M₁ * M₂ ≤ Nat.floor (5 * x) := Nat.le_floor h5x
  set J := Nat.floor (5 * x) with hJ
  have hmn : ∀ m ∈ Finset.Ioc a₁ b₁, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hup : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
    have hNabs' : N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self N
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (M₁ * M₂) : ℕ) : ℤ) := by exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have h5z : ((5 * M₁ * M₂ : ℕ) : ℤ) ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by exact_mod_cast h5xn
    push_cast at hlowz hupz hXz h5z ⊢
    constructor <;> linarith [neg_abs_le N, le_abs_self N]
  have hA : ∀ a, InA x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haJ
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  rw [sq_decomp x N k lam h c α βc _ _ J hmn hA]
  set V := Vmass x N k lam with hV
  have hV0 : 0 ≤ V := Vmass_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      if (AY x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        obtain ⟨a', ha'⟩ := hne
        have h1 := AY_le_exp hF hB hL1 ha'
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
          exact_mod_cast (AY_facts hF hB hL1 ha').1.1
        have hθ0 : 0 ≤ Real.log x ^ θ₂ := by positivity
        have h3 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by nlinarith
        have h4 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3
        linarith
      have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hYpos']
        have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
        have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hYle h0
        have hMM : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
        push_cast at this ⊢
        have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
        linarith
      have hcQ := hcς _ hQge
      rw [Nat.floor_div_eq_div] at hcQ
      have hCs := cauchy_scale_sigma x N k lam h c α βc a₁ b₁ c₂ d₂ M₁ M₂ ς hbM hdM
        (by omega) (2 ^ j) hY1 hcQ
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ^ 2 ≤
          Bd ^ 2 := by
        refine le_trans hCs ?_
        have hQj' : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
            K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by
          push_cast; exact hQj
        calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j)
            ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj' (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q = 0 :=
        fun q => SY_empty' _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scales (N := N) hF hB hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hcard0 : (0 : ℝ) ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) :=
    Nat.cast_nonneg _
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς := by rw [hX]; ring

end KcShiftUnif
