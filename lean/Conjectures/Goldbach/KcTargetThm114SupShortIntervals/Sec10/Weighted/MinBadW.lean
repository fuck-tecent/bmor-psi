import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadRowsAt
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadExt

/-! Lemma 5.4 with weights and the extra test (`MinBadAt_w` of scratch/KTe/weighted_spec.md,
Section 3): for every weight `W` and every extra test `ext` satisfying `ExtCond`, removing the
states that fail `GoodState ∧ ext` changes the weighted pairing by `O(D Y M₁ M₂ L^(-E))`.
Assembled from `pairTw_sub_pairAw_le` (BadW), `badRows_at` (BadRowsAt) and `extRows_at` (BadExt).
Owner KTa2b. -/

namespace KcSec10.W

open Finset KcThm26

/-- The good-state test with the extra test `ext` on the second ratio. -/
def goodExt (N k : ℕ) (lam : ℕ → ℝ) (Y D : ℕ) (ext : ℕ → ℝ → Prop) (g : ℕ)
    (u : (ℕ × ℕ) × ℕ) : Prop :=
  GoodState N k lam ((1 : ℝ) / 5) (-(7 : ℝ) / 10) Y D u.2 (rFib N g u.1) ∧
    ext u.2 (r2Fib N g u.1)

/-- Lemma 5.4_w (paper exponents of (G1)). -/
def MinBadWAt (θ₂ ζ ι A₀ : ℝ) (k : ℕ) (C E : ℝ) (η ψ : ℝ → ℝ) (B₀ K' Cμ CZ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ,
    Family N k lam B₀ θ₂ →
    ∀ M₁ M₂ x₁ x₂ y₁ y₂ Y D : ℕ,
      (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
      M₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * M₂ →
      1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) → (AY N k lam Y).Nonempty →
      1 ≤ D → D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
    ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log (N : ℝ) ^ C) → (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    ∀ W : TW, ∀ ext : ℕ → ℝ → Prop, ExtCond N k lam ι A₀ C E Y D K' Cμ CZ ext →
      ‖pairTw N k lam η ψ A₀ ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D
          ((Finset.Ioc x₁ x₂).filter (fun m =>
            (m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N))
          (Finset.Ioc y₁ y₂) α β W -
        pairAw N k lam η ψ A₀ ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D
          ((Finset.Ioc x₁ x₂).filter (fun m =>
            (m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N))
          (Finset.Ioc y₁ y₂) α β W (goodExt N k lam Y D ext)‖ ≤
        C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / Real.log (N : ℝ) ^ E

set_option maxHeartbeats 4000000 in
theorem minBadW_at (hFib : FiberEquiStmt) (θ₂ ζ ι ϱ : ℝ) (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1 / 2)
    (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (A₀ : ℝ) (hA₀ : 0 < A₀) (k : ℕ) (hk : 1 ≤ k) (C E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (B₀ : ℝ) (hB₀2 : 2 ≤ B₀)
    (hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 1) ≤ B₀)
    (K' Cμ CZ : ℝ) (hK' : 0 ≤ K') (hCμ : 0 ≤ Cμ) (hCZ : 0 ≤ CZ) :
    MinBadWAt θ₂ ζ ι A₀ k C E η ψ B₀ K' Cμ CZ := by
  classical
  intro δ hδ0 hδ1
  have hBR := badRows_at hFib θ₂ ζ ι ϱ hθ₂ hθ₂h hι hsum hϱ A₀ hA₀ k hk C E hC hE η ψ hη hψ B₀ hB₀2
    hB₀
  unfold BadRowsAt at hBR
  obtain ⟨N₁, hN₁, hR⟩ := hBR δ hδ0 hδ1
  have hER := extRows_at hFib θ₂ ι ϱ hθ₂ hθ₂h hι hsum hϱ A₀ hA₀ k hk C E hC hE η ψ hη hψ B₀ hB₀2
    K' Cμ CZ hK' hCμ hCZ
  unfold ExtRowsAt at hER
  obtain ⟨N₂, hN₂, hX⟩ := hER δ hδ0 hδ1
  refine ⟨1 + (63720 * Cμ + 1), by positivity, max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_⟩
  intro N hN lam hF M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hY1 hNY hAY hD1 hDhi
    α β hα hβ W ext hext
  have hb := hR N (le_trans (le_max_left _ _) hN) lam hF M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂
    hx₂ hy₁ hy₁₂ hy₂ hY1 hNY hAY hD1 hDhi
  have he := hX N (le_trans (le_max_right _ _) hN) lam hF M₁ M₂ Y D hM₁ hM₂ hY1 hNY hAY hD1 hDhi
    ext hext
  set L := Real.log (N : ℝ) with hLdef
  set J := ⌊L ^ ι⌋₊ with hJdef
  set I_M := (Finset.Ioc x₁ x₂).filter (fun m =>
    (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N) with hI_M
  set I_N := Finset.Ioc y₁ y₂ with hI_N
  have hL0 : 0 ≤ L := by
    rw [hLdef]; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hF0 : 0 ≤ L ^ C * L ^ C := mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hL0 _)
  have hαβ : ∀ m n, ‖α m * β n‖ ≤ L ^ C * L ^ C := fun m n => by
    rw [norm_mul]; exact mul_le_mul (hα m) (hβ n) (norm_nonneg _) (Real.rpow_nonneg hL0 _)
  let wG : ℕ → (ℕ × ℕ) × ℕ → ℝ := fun g u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧
        ¬ GoodState N k lam ((1 : ℝ) / 5) (-(7 : ℝ) / 10) Y D u.2 (rFib N g u.1)
      then (1 : ℝ) else 0
  let wE : ℕ → (ℕ × ℕ) × ℕ → ℝ := fun g u =>
    if ¬ ext u.2 (r2Fib N g u.1) then (1 : ℝ) else 0
  have hwG : ∀ g u, 0 ≤ wG g u := fun g u => by dsimp only [wG]; split_ifs <;> norm_num
  have hwE : ∀ g u, 0 ≤ wE g u := fun g u => by dsimp only [wE]; split_ifs <;> norm_num
  have hcover : ∀ g u, fD I_M I_N α β u ≠ 0 → ¬ goodExt N k lam Y D ext g u →
      1 ≤ wG g u + wE g u := by
    intro g u hf hg
    have hmem : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      unfold fD
      simp only [hc, if_false]
    unfold goodExt at hg
    by_cases hG : GoodState N k lam ((1 : ℝ) / 5) (-(7 : ℝ) / 10) Y D u.2 (rFib N g u.1)
    · have hx : ¬ ext u.2 (r2Fib N g u.1) := fun h => hg ⟨hG, h⟩
      have h1 : wE g u = 1 := by dsimp only [wE]; rw [if_pos hx]
      have h2 := hwG g u
      linarith
    · have h1 : wG g u = 1 := by dsimp only [wG]; rw [if_pos ⟨hmem, hG⟩]
      have h2 := hwE g u
      linarith
  have hmain := pairTw_sub_pairAw_le N k lam η ψ A₀ J M₁ M₂ Y D hD1 hψ.2.2.2.1 I_M I_N α β W
    (goodExt N k lam Y D ext) (L ^ C * L ^ C) hF0 hαβ wG wE hwG hwE hcover
  refine hmain.trans ?_
  calc _ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E +
        (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E := add_le_add hb he
    _ = (1 + (63720 * Cμ + 1)) * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E := by ring

end KcSec10.W
