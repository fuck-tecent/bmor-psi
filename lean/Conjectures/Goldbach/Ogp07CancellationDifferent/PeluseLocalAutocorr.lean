import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseAutocorr

/-!
# PeluseLocalAutocorr: Toeplitz Autocorrelation Parseval for Local U² Control

Bridges the autocorrelation energy identity `PeluseExt.sum_boxAvg_diff_l2_eq_autocorr` to the
Wave 2 fixed-frequency short-window average hypothesis `L1Interface.PeluseLocalU2Hyp` without
taking `sup_α` inside the `u`-sum:
1. `stepDft`: `2 H₀`-point `q₀`-step windowed DFT on `R_dft = 4 H₀` (zero wrap-around).
2. `sum_sq_norm_stepDft_eq_toeplitz`: exact Toeplitz identity
   `∑_x ‖stepDft u q₀ H₀ x r‖² = ∑_{|d| < 2 H₀} (2 H₀ - |d|) autocorr M u (q₀ d) eC(r d / (4 H₀))`.
3. `sum_sq_autocorr_le_of_stepDft`: finite Parseval on `Finset.range (4 * H₀)` yielding
   `H₀⁻¹ ∑_{|d| < H₀} ‖autocorr M u (q₀ d)‖² ≤ (4 M / H₀) * max_r ∑_x ‖stepDft u q₀ H₀ x r‖`.
4. `sum_stepDft_le_of_local_u2`: expands `q₀ ∣ t` into `q₀` fixed additive characters
   (outside the `x`-sum!) and extends `[1, 2 q₀ H₀]` to `[1, H]` with `H - 2 q₀ H₀ < 2 q₀`.
5. `sum_boxAvg_diff_l2_le_of_local_u2`: combines everything into
   `∑_h ∑_x ‖boxAvg q₀ H₀ F_h x‖² ≤ 16 q₀ M² (δ + 3 H / M + 4 q₀ / H)`.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseLocal

open Finset
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.PeluseExt
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Windowed Exponential Sum and Short-Window `u`-Average Adapter -/

/-- Short-window exponential sum of `u : ℤ → ℂ` on `(x, x + H]` at frequency `α`. -/
def winSum (u : ℤ → ℂ) (H : ℕ) (α : ℝ) (x : ℤ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))

lemma norm_winSum_le {u : ℤ → ℂ} (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1) (H : ℕ) (α : ℝ) (x : ℤ) :
    ‖winSum u H α x‖ ≤ (H : ℝ) := by
  unfold winSum
  calc
    ‖∑ t ∈ Finset.Icc 1 H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖
        ≤ ∑ t ∈ Finset.Icc 1 H, ‖u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _t ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
          rw [norm_mul, norm_eC, mul_one]; exact hu1 _
    _ = (H : ℝ) := by simp [Nat.card_Icc]

/-- Transfers the `L1Interface.PeluseLocalU2Hyp` short-window hypothesis on `f` (`Icc 0 (M - H)`)
to any truncation `u` matching `f` on `[1, L]` (`L ≤ M`, zero outside `[1, L]`), over the full
boundary-padded integer window range `Icc (1 - H) M`. Handles both `L = N` (`j = 0`) and
`L = M` (`j ≠ 0`) uniformly with at most `3 H²` boundary loss. -/
lemma sum_winSum_trunc_le {L M H : ℕ} (hLM : L ≤ M) (hHM : H ≤ M) {δ : ℝ}
    {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 0 < n → n ≤ M → ‖f n‖ ≤ 1)
    (hLoc : ∀ α : ℝ,
      ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
        δ * (H : ℝ) * (M : ℝ))
    (α : ℝ) :
    let u : ℤ → ℂ := fun n => if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then f n.toNat else 0
    ∑ x ∈ Finset.Icc (1 - (H : ℤ)) (M : ℤ), ‖winSum u H α x‖ ≤
      δ * (H : ℝ) * (M : ℝ) + 3 * (H : ℝ) ^ 2 := by
  intro u
  have hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1 := fun n => by
    dsimp only [u]
    split_ifs with hn
    · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 n.toNat (by omega) (by omega)
    · rw [norm_zero]; exact zero_le_one
  let S_all := Finset.Icc (1 - (H : ℤ)) (M : ℤ)
  let S_core := S_all.filter (fun x => (0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ))
  let S_zero := S_all.filter (fun x => (0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ (L : ℤ) ≤ x)
  let S_bdry := S_all.filter (fun x =>
    ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ)) ∧
    ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ (L : ℤ) ≤ x))
  have hPart :
      ∑ x ∈ S_all, ‖winSum u H α x‖ ≤
        (∑ x ∈ S_core, ‖winSum u H α x‖) + (∑ x ∈ S_zero, ‖winSum u H α x‖) +
          ∑ x ∈ S_bdry, ‖winSum u H α x‖ := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_all
      (fun x => (0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ))
      (fun x => ‖winSum u H α x‖)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (S_all.filter (fun x => ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ))))
      (fun x => (0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ (L : ℤ) ≤ x)
      (fun x => ‖winSum u H α x‖)).symm
    rw [h1, h2, ← add_assoc]
    have hSubZ :
        (S_all.filter (fun x => ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ)))).filter
          (fun x => (0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ (L : ℤ) ≤ x) ⊆ S_zero := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
    have hEqB :
        (S_all.filter (fun x => ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ x + (H : ℤ) ≤ (L : ℤ)))).filter
          (fun x => ¬ ((0 : ℤ) ≤ x ∧ x ≤ ((M - H : ℕ) : ℤ) ∧ (L : ℤ) ≤ x)) = S_bdry := by
      ext x; simp only [Finset.mem_filter, S_bdry]; tauto
    rw [hEqB]
    have hZle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => ‖winSum u H α x‖) hSubZ
      (fun _ _ _ => norm_nonneg _)
    linarith
  have hZero : ∑ x ∈ S_zero, ‖winSum u H α x‖ = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hLx : (L : ℤ) ≤ x := (Finset.mem_filter.mp hx).2.2.2
    have hW0 : winSum u H α x = 0 := by
      unfold winSum
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hNot : x + (t : ℤ) ∉ Finset.Icc (1 : ℤ) (L : ℤ) := by
        rw [Finset.mem_Icc]; omega
      dsimp only [u]
      simp only [hNot, ↓reduceIte, zero_mul]
    rw [hW0, norm_zero]
  have hCore : ∑ x ∈ S_core, ‖winSum u H α x‖ ≤ δ * (H : ℝ) * (M : ℝ) := by
    let img := S_core.image Int.toNat
    have hSub : img ⊆ Finset.Icc 0 (M - H) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hxMH, _⟩
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hInj : Set.InjOn Int.toNat (S_core : Set ℤ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : (0 : ℤ) ≤ x₁ := (Finset.mem_filter.mp hx₁).2.1
      have h2 : (0 : ℤ) ≤ x₂ := (Finset.mem_filter.mp hx₂).2.1
      omega
    have hEqImg :
        ∑ x ∈ S_core, ‖winSum u H α x‖ =
          ∑ v ∈ img, ‖∑ h ∈ Finset.Icc 1 H, f (v + h) * eC (α * ((v + h : ℕ) : ℝ))‖ := by
      dsimp only [img]
      rw [Finset.sum_image hInj]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, _, hxL⟩
      refine congrArg norm ?_
      unfold winSum
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htH⟩
      have hMemL : x + (t : ℤ) ∈ Finset.Icc (1 : ℤ) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hToNat : (x + (t : ℤ)).toNat = x.toNat + t := by omega
      have hCast : (((x + (t : ℤ) : ℤ) : ℝ)) = ((x.toNat + t : ℕ) : ℝ) := by
        have hInt : x + (t : ℤ) = ((x.toNat + t : ℕ) : ℤ) := by omega
        rw [hInt]; push_cast; rfl
      dsimp only [u]
      simp only [hMemL, ↓reduceIte, hToNat, hCast]
    rw [hEqImg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => norm_nonneg _)).trans (hLoc α)
  have hBdry : ∑ x ∈ S_bdry, ‖winSum u H α x‖ ≤ 3 * (H : ℝ) ^ 2 := by
    let B1 := Finset.Icc (1 - (H : ℤ)) (-1 : ℤ)
    let B2 := Finset.Icc (((M - H : ℕ) : ℤ) + 1) (M : ℤ)
    let B3 := Finset.Icc ((L : ℤ) - (H : ℤ) + 1) ((L : ℤ) - 1)
    have hSubB : S_bdry ⊆ B1 ∪ (B2 ∪ B3) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxAll, hNot1, hNot2⟩
      rcases Finset.mem_Icc.mp hxAll with ⟨hLo, hHi⟩
      by_cases hxNeg : x < 0
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hLo, by omega⟩)
      · by_cases hxBig : ((M - H : ℕ) : ℤ) < x
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hHi⟩))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          have h0 : (0 : ℤ) ≤ x := by omega
          have hMH : x ≤ ((M - H : ℕ) : ℤ) := by omega
          have hA : ¬ (x + (H : ℤ) ≤ (L : ℤ)) := fun h => hNot1 ⟨h0, hMH, h⟩
          have hB : ¬ ((L : ℤ) ≤ x) := fun h => hNot2 ⟨h0, hMH, h⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hCardB1 : B1.card ≤ H := by dsimp [B1]; rw [Int.card_Icc]; omega
    have hCardB2 : B2.card ≤ H := by dsimp [B2]; rw [Int.card_Icc]; omega
    have hCardB3 : B3.card ≤ H := by dsimp [B3]; rw [Int.card_Icc]; omega
    have hCardB : S_bdry.card ≤ 3 * H := by
      calc
        S_bdry.card ≤ (B1 ∪ (B2 ∪ B3)).card := Finset.card_le_card hSubB
        _ ≤ B1.card + (B2 ∪ B3).card := Finset.card_union_le _ _
        _ ≤ B1.card + (B2.card + B3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 3 * H := by omega
    calc
      ∑ x ∈ S_bdry, ‖winSum u H α x‖ ≤ ∑ _x ∈ S_bdry, (H : ℝ) :=
        Finset.sum_le_sum fun x _ => norm_winSum_le hu1 H α x
      _ = (S_bdry.card : ℝ) * (H : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * H : ℕ) : ℝ) * (H : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCardB) (Nat.cast_nonneg H)
      _ = 3 * (H : ℝ) ^ 2 := by push_cast; ring
  linarith

/-! ### 2. `2 H₀`-Window Step-`q₀` DFT and Exact Toeplitz Autocorrelation Identity -/

/-- `2 H₀`-point step-`q₀` windowed DFT of `u` at `x` evaluated at frequency `r / (4 H₀)`. -/
def stepDft (u : ℤ → ℂ) (q₀ H₀ : ℕ) (x : ℤ) (r : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (2 * H₀),
    u (x + (q₀ : ℤ) * (m : ℤ)) * eC (-(((r : ℝ) * (m : ℝ)) / ((4 * H₀ : ℕ) : ℝ)))

lemma norm_stepDft_le {u : ℤ → ℂ} (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1) (q₀ H₀ : ℕ) (x : ℤ) (r : ℕ) :
    ‖stepDft u q₀ H₀ x r‖ ≤ (2 * H₀ : ℝ) := by
  unfold stepDft
  calc
    ‖∑ m ∈ Finset.Icc 1 (2 * H₀),
        u (x + (q₀ : ℤ) * (m : ℤ)) * eC (-(((r : ℝ) * (m : ℝ)) / ((4 * H₀ : ℕ) : ℝ)))‖
        ≤ ∑ m ∈ Finset.Icc 1 (2 * H₀),
            ‖u (x + (q₀ : ℤ) * (m : ℤ)) * eC (-(((r : ℝ) * (m : ℝ)) / ((4 * H₀ : ℕ) : ℝ)))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (2 * H₀), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, norm_eC, mul_one]; exact hu1 _
    _ = (2 * H₀ : ℝ) := by simp [Nat.card_Icc]

/-- Cardinality of pairs `(m₁, m₂) ∈ [1, L]²` with `m₂ - m₁ = d` (`|d| < L`) equals `L - |d|`. -/
private lemma card_sub_pairs_Icc {L : ℕ} {d : ℤ}
    (hd : d ∈ Finset.Icc (1 - (L : ℤ)) ((L : ℤ) - 1)) :
    (((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).filter
      (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card = (L - d.natAbs) := by
  rcases Finset.mem_Icc.mp hd with ⟨hdLo, hdHi⟩
  let S := ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)
  let T := if 0 ≤ d then Finset.Icc 1 (L - d.natAbs) else Finset.Icc (1 + d.natAbs) L
  have hCardT : T.card = L - d.natAbs := by
    dsimp [T]
    split_ifs with h0
    · rw [Nat.card_Icc]; omega
    · rw [Nat.card_Icc]; omega
  rw [← hCardT]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpProd, hSub⟩
    rcases Finset.mem_product.mp hpProd with ⟨h1, h2⟩
    rcases Finset.mem_Icc.mp h1 with ⟨ha1, haL⟩
    rcases Finset.mem_Icc.mp h2 with ⟨hb1, hbL⟩
    dsimp only [T]
    split_ifs with h0
    · exact Finset.mem_Icc.mpr ⟨ha1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, haL⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext heq (by omega)
  · intro a ha
    dsimp only [T] at ha
    by_cases h0 : 0 ≤ d
    · simp only [eq_true h0, ↓reduceIte, Finset.mem_Icc] at ha
      refine ⟨(a, a + d.natAbs), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      omega
    · simp only [eq_false h0, ↓reduceIte, Finset.mem_Icc] at ha
      refine ⟨(a, a - d.natAbs), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      omega

/-- Exact Toeplitz autocorrelation identity: for `u` supported on `[1, M]`,
`∑_{x ∈ [1 - 2 q₀ H₀, M]} ‖stepDft u q₀ H₀ x r‖²` equals the weighted Fourier polynomial of
`d ↦ (2 H₀ - |d|) * autocorr M u (q₀ d)` over `d ∈ [1 - 2 H₀, 2 H₀ - 1]`. -/
lemma sum_sq_norm_stepDft_eq_toeplitz {M q₀ H₀ : ℕ} {u : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → u n = 0) (r : ℕ) :
    let S_W := Finset.Icc (1 - (2 * q₀ * H₀ : ℕ) : ℤ) (M : ℤ)
    let D_W := Finset.Icc (1 - (2 * H₀ : ℤ)) ((2 * H₀ : ℤ) - 1)
    ((∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ D_W,
        (((2 * H₀ - d.natAbs : ℕ) : ℝ) : ℂ) *
          autocorr M u ((q₀ : ℤ) * d) *
          eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
  intro S_W D_W
  let L : ℕ := 2 * H₀
  let I_L := Finset.Icc 1 L
  let I_M := Finset.Icc (1 : ℤ) (M : ℤ)
  have hStep1 :
      ((∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ I_L, ∑ m₂ ∈ I_L,
          autocorr M u ((q₀ : ℤ) * ((m₂ : ℤ) - (m₁ : ℤ))) *
            eC (((r : ℝ) * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
    have hExpand (x : ℤ) :
        ((‖stepDft u q₀ H₀ x r‖ ^ 2 : ℝ) : ℂ) =
          ∑ m₁ ∈ I_L, ∑ m₂ ∈ I_L,
            (u (x + (q₀ : ℤ) * (m₁ : ℤ)) * star (u (x + (q₀ : ℤ) * (m₂ : ℤ)))) *
              eC (((r : ℝ) * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold stepDft
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [map_mul, ← Complex.star_def, ← eC_neg, neg_neg]
      have hMulE :
          eC (-(((r : ℝ) * (m₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))) *
              eC (((r : ℝ) * (m₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) =
            eC (((r : ℝ) * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
        rw [← eC_add]
        congr 1; push_cast; ring
      calc
        u (x + (q₀ : ℤ) * (m₁ : ℤ)) * eC (-(((r : ℝ) * (m₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))) *
            (star (u (x + (q₀ : ℤ) * (m₂ : ℤ))) * eC (((r : ℝ) * (m₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)))
            = (u (x + (q₀ : ℤ) * (m₁ : ℤ)) * star (u (x + (q₀ : ℤ) * (m₂ : ℤ)))) *
                (eC (-(((r : ℝ) * (m₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))) *
                  eC (((r : ℝ) * (m₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hMulE]
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun x _ => hExpand x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rcases Finset.mem_Icc.mp hm₁ with ⟨hm₁1, hm₁L⟩
    have hSub : I_M.image (fun n => n - (q₀ : ℤ) * (m₁ : ℤ)) ⊆ S_W := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      have hProdLe : (q₀ : ℤ) * (m₁ : ℤ) ≤ ((2 * q₀ * H₀ : ℕ) : ℤ) := by
        have hNat : q₀ * m₁ ≤ 2 * q₀ * H₀ := by
          calc
            q₀ * m₁ ≤ q₀ * (2 * H₀) := Nat.mul_le_mul_left q₀ hm₁L
            _ = 2 * q₀ * H₀ := by ring
        exact_mod_cast hNat
      have hProd0 : (0 : ℤ) ≤ (q₀ : ℤ) * (m₁ : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hImg :
        autocorr M u ((q₀ : ℤ) * ((m₂ : ℤ) - (m₁ : ℤ))) =
          ∑ x ∈ I_M.image (fun n => n - (q₀ : ℤ) * (m₁ : ℤ)),
            u (x + (q₀ : ℤ) * (m₁ : ℤ)) * star (u (x + (q₀ : ℤ) * (m₂ : ℤ))) := by
      unfold autocorr
      rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : n - (q₀ : ℤ) * (m₁ : ℤ) + (q₀ : ℤ) * (m₁ : ℤ) = n := sub_add_cancel _ _
      have h2 : n - (q₀ : ℤ) * (m₁ : ℤ) + (q₀ : ℤ) * (m₂ : ℤ) =
          n + (q₀ : ℤ) * ((m₂ : ℤ) - (m₁ : ℤ)) := by ring
      rw [h1, h2]
    rw [hImg]
    refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
    have hNotIM : x + (q₀ : ℤ) * (m₁ : ℤ) ∉ I_M := fun hMem =>
      hxNot (Finset.mem_image.mpr ⟨x + (q₀ : ℤ) * (m₁ : ℤ), hMem, add_sub_cancel_right _ _⟩)
    rw [hSupp _ hNotIM, zero_mul]
  rw [hStep1, ← Finset.sum_product']
  have hMaps : ∀ p ∈ I_L ×ˢ I_L, (p.2 : ℤ) - (p.1 : ℤ) ∈ D_W := fun p hp => by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_Icc.mp h1 with ⟨ha1, haL⟩
    rcases Finset.mem_Icc.mp h2 with ⟨hb1, hbL⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hConst :
      ∑ p ∈ (I_L ×ˢ I_L).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
          autocorr M u ((q₀ : ℤ) * ((p.2 : ℤ) - (p.1 : ℤ))) *
            eC (((r : ℝ) * (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) =
        ∑ _p ∈ (I_L ×ˢ I_L).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
          autocorr M u ((q₀ : ℤ) * d) *
            eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hConst, Finset.sum_const, nsmul_eq_mul, card_sub_pairs_Icc hd]
  push_cast
  ring

/-! ### 3. Finite Parseval on `4 H₀` → `L²` Autocorrelation Bound -/

/-- Exact Parseval on `Finset.range (4 * H₀)` for the Toeplitz polynomial `Φ(r)`. -/
private lemma toeplitz_parseval_ident {M q₀ H₀ : ℕ} (hH₀ : 1 ≤ H₀) (u : ℤ → ℂ) :
    let D_W := Finset.Icc (1 - (2 * H₀ : ℤ)) ((2 * H₀ : ℤ) - 1)
    let c : ℤ → ℂ := fun d => (((2 * H₀ - d.natAbs : ℕ) : ℝ) : ℂ) * autocorr M u ((q₀ : ℤ) * d)
    ((∑ r ∈ Finset.range (4 * H₀),
        ‖∑ d ∈ D_W, c d * eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((4 * H₀ : ℕ) : ℂ) * ∑ d ∈ D_W, ((‖c d‖ ^ 2 : ℝ) : ℂ) := by
  intro D_W c
  have hR1 : 1 ≤ 4 * H₀ := by omega
  have hExpand (r : ℕ) :
      ((‖∑ d ∈ D_W, c d * eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ d₁ ∈ D_W, ∑ d₂ ∈ D_W,
          (c d₁ * star (c d₂)) *
            eC (((r : ℝ) * ((d₁ - d₂ : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [map_mul, ← Complex.star_def, ← eC_neg]
    have hMulE :
        eC (((r : ℝ) * (d₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) *
            eC (-(((r : ℝ) * (d₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))) =
          eC (((r : ℝ) * ((d₁ - d₂ : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) := by
      rw [← eC_add]; congr 1; push_cast; ring
    calc
      c d₁ * eC (((r : ℝ) * (d₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) *
          (star (c d₂) * eC (-(((r : ℝ) * (d₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ))))
          = (c d₁ * star (c d₂)) *
              (eC (((r : ℝ) * (d₁ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) *
                eC (-(((r : ℝ) * (d₂ : ℝ)) / ((4 * H₀ : ℕ) : ℝ)))) := by ring
      _ = _ := by rw [hMulE]
  rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun r _ => hExpand r), Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.sum_comm]
  have hInner :
      ∑ d₂ ∈ D_W, ∑ r ∈ Finset.range (4 * H₀),
          (c d₁ * star (c d₂)) *
            eC (((r : ℝ) * ((d₁ - d₂ : ℤ) : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) =
        ∑ d₂ ∈ D_W, if d₂ = d₁ then ((4 * H₀ : ℕ) : ℂ) * (c d₁ * star (c d₁)) else 0 := by
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [← Finset.mul_sum, sum_eC_div_range hR1 (d₁ - d₂)]
    have hDvdIff : ((4 * H₀ : ℕ) : ℤ) ∣ (d₁ - d₂) ↔ d₂ = d₁ := by
      rcases Finset.mem_Icc.mp hd₁ with ⟨h1Lo, h1Hi⟩
      rcases Finset.mem_Icc.mp hd₂ with ⟨h2Lo, h2Hi⟩
      constructor
      · rintro ⟨k, hk⟩
        have hAbs : -((4 * H₀ : ℕ) : ℤ) < d₁ - d₂ ∧ d₁ - d₂ < ((4 * H₀ : ℕ) : ℤ) := by
          push_cast; constructor <;> omega
        have hk0 : k = 0 := by
          by_contra hkNe
          rcases lt_or_gt_of_ne hkNe with hkNeg | hkPos
          · have : ((4 * H₀ : ℕ) : ℤ) * k ≤ -((4 * H₀ : ℕ) : ℤ) := by nlinarith
            omega
          · have : ((4 * H₀ : ℕ) : ℤ) ≤ ((4 * H₀ : ℕ) : ℤ) * k := by nlinarith
            omega
        subst hk0; omega
      · rintro rfl; simp
    by_cases heq : d₂ = d₁
    · subst heq
      simp only [hDvdIff, ↓reduceIte]; ring
    · simp only [hDvdIff, eq_false heq, ↓reduceIte, mul_zero]
  rw [hInner, Finset.sum_ite_eq' D_W d₁]
  simp only [hd₁, ↓reduceIte]
  congr 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Average of `Φ(r)` over `r ∈ range (4 * H₀)` equals `2 H₀ * autocorr M u 0`. -/
private lemma sum_toeplitz_avg {M q₀ H₀ : ℕ} (hH₀ : 1 ≤ H₀) (u : ℤ → ℂ) :
    let D_W := Finset.Icc (1 - (2 * H₀ : ℤ)) ((2 * H₀ : ℤ) - 1)
    let c : ℤ → ℂ := fun d => (((2 * H₀ - d.natAbs : ℕ) : ℝ) : ℂ) * autocorr M u ((q₀ : ℤ) * d)
    ∑ r ∈ Finset.range (4 * H₀),
        ∑ d ∈ D_W, c d * eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) =
      ((4 * H₀ : ℕ) : ℂ) * (((2 * H₀ : ℕ) : ℝ) : ℂ) * autocorr M u 0 := by
  intro D_W c
  have hR1 : 1 ≤ 4 * H₀ := by omega
  rw [Finset.sum_comm]
  have h0Mem : (0 : ℤ) ∈ D_W := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hInner :
      ∑ d ∈ D_W, ∑ r ∈ Finset.range (4 * H₀),
          c d * eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ)) =
        ∑ d ∈ D_W, if d = 0 then ((4 * H₀ : ℕ) : ℂ) * c 0 else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.mul_sum, sum_eC_div_range hR1 d]
    have hDvdIff : ((4 * H₀ : ℕ) : ℤ) ∣ d ↔ d = 0 := by
      rcases Finset.mem_Icc.mp hd with ⟨hLo, hHi⟩
      constructor
      · rintro ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkNe
          rcases lt_or_gt_of_ne hkNe with hkNeg | hkPos
          · have : ((4 * H₀ : ℕ) : ℤ) * k ≤ -((4 * H₀ : ℕ) : ℤ) := by nlinarith
            omega
          · have : ((4 * H₀ : ℕ) : ℤ) ≤ ((4 * H₀ : ℕ) : ℤ) * k := by nlinarith
            omega
        subst hk0; omega
      · rintro rfl; simp
    by_cases h0 : d = 0
    · subst h0; simp only [hDvdIff, ↓reduceIte]; ring
    · simp only [hDvdIff, eq_false h0, ↓reduceIte, mul_zero]
  rw [hInner, Finset.sum_ite_eq' D_W 0]
  simp only [h0Mem, ↓reduceIte]
  dsimp [c]
  simp only [mul_zero]
  ring

/-- Core Toeplitz autocorrelation bound: for `1`-bounded `u` supported on `[1, M]`,
if `∑_{x ∈ S_W} ‖stepDft u q₀ H₀ x r‖ ≤ B_dft` for every `r ∈ range (4 * H₀)`, then
`H₀⁻¹ ∑_{|d| < H₀} ‖autocorr M u (q₀ d)‖² ≤ (4 M / H₀) * B_dft`. -/
lemma sum_sq_autocorr_le_of_stepDft {M q₀ H₀ : ℕ} (hH₀ : 1 ≤ H₀)
    {u : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → u n = 0)
    (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1)
    {B_dft : ℝ} (hB0 : 0 ≤ B_dft)
    (hDft : ∀ r ∈ Finset.range (4 * H₀),
      ∑ x ∈ Finset.Icc (1 - (2 * q₀ * H₀ : ℕ) : ℤ) (M : ℤ), ‖stepDft u q₀ H₀ x r‖ ≤ B_dft) :
    ((H₀ : ℝ)⁻¹) * ∑ d ∈ Finset.Icc (1 - (H₀ : ℤ)) ((H₀ : ℤ) - 1),
        ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 ≤
      4 * (M : ℝ) / (H₀ : ℝ) * B_dft := by
  let S_W := Finset.Icc (1 - (2 * q₀ * H₀ : ℕ) : ℤ) (M : ℤ)
  let D_W := Finset.Icc (1 - (2 * H₀ : ℤ)) ((2 * H₀ : ℤ) - 1)
  let D_0 := Finset.Icc (1 - (H₀ : ℤ)) ((H₀ : ℤ) - 1)
  let Φ : ℕ → ℝ := fun r => ∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖ ^ 2
  let c : ℤ → ℂ := fun d => (((2 * H₀ - d.natAbs : ℕ) : ℝ) : ℂ) * autocorr M u ((q₀ : ℤ) * d)
  have hH₀pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  have hΦnn : ∀ r, 0 ≤ Φ r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΦle (r : ℕ) (hr : r ∈ Finset.range (4 * H₀)) : Φ r ≤ (2 * (H₀ : ℝ)) * B_dft := by
    calc
      Φ r = ∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖ * ‖stepDft u q₀ H₀ x r‖ :=
        Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ x ∈ S_W, (2 * (H₀ : ℝ)) * ‖stepDft u q₀ H₀ x r‖ :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (by simpa [Nat.cast_mul] using norm_stepDft_le hu1 q₀ H₀ x r)
            (norm_nonneg _)
      _ = (2 * (H₀ : ℝ)) * ∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (H₀ : ℝ)) * B_dft := mul_le_mul_of_nonneg_left (hDft r hr) (by positivity)
  have hSumΦ : ∑ r ∈ Finset.range (4 * H₀), Φ r ≤ ((4 * H₀ : ℕ) : ℝ) * (2 * (H₀ : ℝ)) * (M : ℝ) := by
    have hEqC :
        ((∑ r ∈ Finset.range (4 * H₀), Φ r : ℝ) : ℂ) =
          ((4 * H₀ : ℕ) : ℂ) * (((2 * H₀ : ℕ) : ℝ) : ℂ) * autocorr M u 0 := by
      rw [Complex.ofReal_sum]
      rw [Finset.sum_congr rfl fun r _ => sum_sq_norm_stepDft_eq_toeplitz (M := M) (q₀ := q₀) (H₀ := H₀) hSupp r]
      exact sum_toeplitz_avg hH₀ u
    have hR0 : ‖autocorr M u 0‖ ≤ (M : ℝ) := by
      unfold autocorr
      calc
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n * star (u (n + 0))‖
            ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖u n * star (u (n + 0))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (M : ℤ), (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              rw [norm_mul, norm_star]
              exact (mul_le_mul (hu1 n) (hu1 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (M : ℝ) := by
              have hC : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
              simp [hC]
    have hSumNN : 0 ≤ ∑ r ∈ Finset.range (4 * H₀), Φ r := Finset.sum_nonneg fun r _ => hΦnn r
    calc
      ∑ r ∈ Finset.range (4 * H₀), Φ r
          = ‖((∑ r ∈ Finset.range (4 * H₀), Φ r : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSumNN]
      _ = ‖((4 * H₀ : ℕ) : ℂ) * (((2 * H₀ : ℕ) : ℝ) : ℂ) * autocorr M u 0‖ := by rw [hEqC]
      _ = ((4 * H₀ : ℕ) : ℝ) * (2 * (H₀ : ℝ)) * ‖autocorr M u 0‖ := by
            rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            push_cast; ring
      _ ≤ ((4 * H₀ : ℕ) : ℝ) * (2 * (H₀ : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hR0 (by positivity)
  have hPars :
      ((4 * H₀ : ℕ) : ℝ) * ∑ d ∈ D_W, ‖c d‖ ^ 2 = ∑ r ∈ Finset.range (4 * H₀), (Φ r) ^ 2 := by
    have hC := toeplitz_parseval_ident (M := M) (q₀ := q₀) hH₀ u
    have hLHS :
        ((∑ r ∈ Finset.range (4 * H₀), (Φ r) ^ 2 : ℝ) : ℂ) =
          ((∑ r ∈ Finset.range (4 * H₀),
            ‖∑ d ∈ D_W, c d * eC (((r : ℝ) * (d : ℝ)) / ((4 * H₀ : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hEq := sum_sq_norm_stepDft_eq_toeplitz (M := M) (q₀ := q₀) (H₀ := H₀) hSupp r
      have hN : ‖((Φ r : ℝ) : ℂ)‖ = Φ r := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΦnn r)]
      rw [← hN, hEq]
    have hRHS :
        ((((4 * H₀ : ℕ) : ℝ) * ∑ d ∈ D_W, ‖c d‖ ^ 2 : ℝ) : ℂ) =
          ((4 * H₀ : ℕ) : ℂ) * ∑ d ∈ D_W, ((‖c d‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    exact Complex.ofReal_injective (hRHS.trans (hC.symm.trans hLHS.symm))
  have hSubD : D_0 ⊆ D_W := fun d hd => by
    rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hLow :
      ((4 * H₀ : ℕ) : ℝ) * ((H₀ : ℝ) ^ 2 * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2) ≤
        ((4 * H₀ : ℕ) : ℝ) * ∑ d ∈ D_W, ‖c d‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun d hd => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSubD (fun _ _ _ => sq_nonneg _))
    rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
    have hCoeff : H₀ ≤ 2 * H₀ - d.natAbs := by omega
    have hNormC : ‖c d‖ ^ 2 = ((2 * H₀ - d.natAbs : ℕ) : ℝ) ^ 2 * ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 := by
      dsimp [c]
      rw [norm_mul, mul_pow, Complex.norm_natCast]
    rw [hNormC]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg H₀) (by exact_mod_cast hCoeff) 2
  have hUp :
      ∑ r ∈ Finset.range (4 * H₀), (Φ r) ^ 2 ≤
        ((4 * H₀ : ℕ) : ℝ) * (4 * (H₀ : ℝ) ^ 2 * (M : ℝ) * B_dft) := by
    calc
      ∑ r ∈ Finset.range (4 * H₀), (Φ r) ^ 2
          = ∑ r ∈ Finset.range (4 * H₀), Φ r * Φ r := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ r ∈ Finset.range (4 * H₀), ((2 * (H₀ : ℝ)) * B_dft) * Φ r :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hΦle r hr) (hΦnn r)
      _ = ((2 * (H₀ : ℝ)) * B_dft) * ∑ r ∈ Finset.range (4 * H₀), Φ r := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * (H₀ : ℝ)) * B_dft) * (((4 * H₀ : ℕ) : ℝ) * (2 * (H₀ : ℝ)) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hSumΦ (by positivity)
      _ = ((4 * H₀ : ℕ) : ℝ) * (4 * (H₀ : ℝ) ^ 2 * (M : ℝ) * B_dft) := by ring
  have h4H₀pos : (0 : ℝ) < ((4 * H₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4 * H₀ by omega)
  have hMid :
      (H₀ : ℝ) ^ 2 * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 ≤
        4 * (H₀ : ℝ) ^ 2 * (M : ℝ) * B_dft :=
    le_of_mul_le_mul_left (hLow.trans (hPars.trans_le hUp)) h4H₀pos
  have hDiv :
      ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 ≤ 4 * (M : ℝ) * B_dft := by
    have hEq : 4 * (H₀ : ℝ) ^ 2 * (M : ℝ) * B_dft = (H₀ : ℝ) ^ 2 * (4 * (M : ℝ) * B_dft) := by ring
    rw [hEq] at hMid
    exact le_of_mul_le_mul_left hMid (sq_pos_of_pos hH₀pos)
  calc
    (H₀ : ℝ)⁻¹ * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2
        ≤ (H₀ : ℝ)⁻¹ * (4 * (M : ℝ) * B_dft) :=
          mul_le_mul_of_nonneg_left hDiv (inv_nonneg.mpr hH₀pos.le)
    _ = 4 * (M : ℝ) / (H₀ : ℝ) * B_dft := by ring

/-! ### 4. Character Expansion of `stepDft` into Fixed Additive Characters & Full Local U² Bound -/

private lemma stepDft_eq_avg_char {q₀ H₀ : ℕ} (hq₀ : 1 ≤ q₀) (hH₀ : 1 ≤ H₀)
    (u : ℤ → ℂ) (x : ℤ) (r : ℕ) :
    let αOf : ℕ → ℝ := fun a => (a : ℝ) / (q₀ : ℝ) - (r : ℝ) / ((4 * q₀ * H₀ : ℕ) : ℝ)
    stepDft u q₀ H₀ x r =
      (((q₀ : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ a ∈ Finset.range q₀,
          ∑ t ∈ Finset.Icc 1 (2 * q₀ * H₀), u (x + (t : ℤ)) * eC (αOf a * (t : ℝ)) := by
  intro αOf
  have hq₀Pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have hH₀Pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  let Lq : ℕ := 2 * q₀ * H₀
  rw [Finset.sum_comm, Finset.mul_sum]
  have hFilter :
      ∑ t ∈ Finset.Icc 1 Lq,
          (((q₀ : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ a ∈ Finset.range q₀, u (x + (t : ℤ)) * eC (αOf a * (t : ℝ)) =
        ∑ t ∈ (Finset.Icc 1 Lq).filter (fun t => q₀ ∣ t),
          u (x + (t : ℤ)) * eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hInner :
        ∑ a ∈ Finset.range q₀, u (x + (t : ℤ)) * eC (αOf a * (t : ℝ)) =
          u (x + (t : ℤ)) * eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ))) *
            ∑ a ∈ Finset.range q₀, eC (((a : ℝ) * ((t : ℤ) : ℝ)) / (q₀ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hSplit :
          eC (αOf a * (t : ℝ)) =
            eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ))) *
              eC (((a : ℝ) * ((t : ℤ) : ℝ)) / (q₀ : ℝ)) := by
        rw [← eC_add]; congr 1; dsimp [αOf]; push_cast; ring
      rw [hSplit]; ring
    rw [hInner, sum_eC_div_range hq₀ (t : ℤ)]
    have hDvdIff : (q₀ : ℤ) ∣ (t : ℤ) ↔ q₀ ∣ t := Int.ofNat_dvd
    by_cases hdvd : q₀ ∣ t
    · simp only [hDvdIff, eq_true hdvd, ↓reduceIte]
      have hq₀NeC : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq₀Pos.ne'
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      calc
        (q₀ : ℂ)⁻¹ * (u (x + (t : ℤ)) * eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ))) * (q₀ : ℂ))
            = ((q₀ : ℂ)⁻¹ * (q₀ : ℂ)) *
                (u (x + (t : ℤ)) * eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ)))) := by ring
        _ = u (x + (t : ℤ)) * eC (-(((r : ℝ) * (t : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ))) := by
              rw [inv_mul_cancel₀ hq₀NeC, one_mul]
    · simp only [hDvdIff, eq_false hdvd, ↓reduceIte, mul_zero]
  rw [hFilter]
  unfold stepDft
  refine Finset.sum_nbij (fun m => q₀ * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right q₀ m⟩
    calc
      q₀ * m ≤ q₀ * (2 * H₀) := Nat.mul_le_mul_left q₀ hm2
      _ = Lq := by dsimp [Lq]; ring
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (show 0 < q₀ by omega) heq
  · intro t ht
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htI, ⟨m, rfl⟩⟩
    rcases Finset.mem_Icc.mp htI with ⟨ht1, ht2⟩
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
    · by_contra hm0
      have : m = 0 := by omega
      subst this; simp at ht1
    · have hBound : q₀ * m ≤ q₀ * (2 * H₀) := by
        calc
          q₀ * m ≤ Lq := ht2
          _ = q₀ * (2 * H₀) := by dsimp [Lq]; ring
      exact Nat.le_of_mul_le_mul_left hBound (show 0 < q₀ by omega)
  · intro m _
    have hArg : ((q₀ * m : ℕ) : ℤ) = (q₀ : ℤ) * (m : ℤ) := by push_cast; rfl
    have hFrac :
        ((r : ℝ) * ((q₀ * m : ℕ) : ℝ)) / ((4 * q₀ * H₀ : ℕ) : ℝ) =
          ((r : ℝ) * (m : ℝ)) / ((4 * H₀ : ℕ) : ℝ) := by
      push_cast; field_simp [hq₀Pos.ne', hH₀Pos.ne']
    rw [hArg, hFrac]

private lemma norm_subwin_le_winSum_add {Lq H K_tail : ℕ} (hLqLeH : Lq ≤ H)
    (hTail : H - Lq ≤ K_tail) {u : ℤ → ℂ} (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1) (α : ℝ) (x : ℤ) :
    ‖∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * (t : ℝ))‖ ≤
      ‖winSum u H α x‖ + (K_tail : ℝ) := by
  have hShift :
      ‖∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * (t : ℝ))‖ =
        ‖∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖ := by
    have hEq :
        ∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ)) =
          eC (α * (x : ℝ)) * ∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * (t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hAdd : eC (α * ((x + (t : ℤ) : ℤ) : ℝ)) =
          eC (α * (x : ℝ)) * eC (α * (t : ℝ)) := by
        rw [← eC_add]; congr 1; push_cast; ring
      rw [hAdd]; ring
    rw [hEq, norm_mul, norm_eC, one_mul]
  rw [hShift]
  have hSplitH :
      winSum u H α x =
        (∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))) +
        ∑ t ∈ Finset.Icc (Lq + 1) H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ)) := by
    unfold winSum
    have hDisj : Disjoint (Finset.Icc 1 Lq) (Finset.Icc (Lq + 1) H) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have := (Finset.mem_Icc.mp ht1).2
      have := (Finset.mem_Icc.mp ht2).1
      omega
    have hUnion : Finset.Icc 1 H = Finset.Icc 1 Lq ∪ Finset.Icc (Lq + 1) H := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hUnion, Finset.sum_union hDisj]
  have hDiff :
      ∑ t ∈ Finset.Icc 1 Lq, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ)) =
        winSum u H α x -
        ∑ t ∈ Finset.Icc (Lq + 1) H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ)) := by
    rw [hSplitH, add_sub_cancel_right]
  have hTailBd :
      ‖∑ t ∈ Finset.Icc (Lq + 1) H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖ ≤
        (K_tail : ℝ) := by
    calc
      ‖∑ t ∈ Finset.Icc (Lq + 1) H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖
          ≤ ∑ t ∈ Finset.Icc (Lq + 1) H,
              ‖u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc (Lq + 1) H, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            rw [norm_mul, norm_eC, mul_one]; exact hu1 _
      _ = ((Finset.Icc (Lq + 1) H).card : ℝ) := by simp
      _ ≤ (K_tail : ℝ) := by
            have hC : (Finset.Icc (Lq + 1) H).card ≤ K_tail := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hC
  rw [hDiff]
  have hSub := norm_sub_le (winSum u H α x)
    (∑ t ∈ Finset.Icc (Lq + 1) H, u (x + (t : ℤ)) * eC (α * ((x + (t : ℤ) : ℤ) : ℝ)))
  linarith

/-- Exact character expansion of `stepDft u q₀ H₀ x r` into `q₀` fixed frequencies
`α_{r, a} = a / q₀ - r / (4 q₀ H₀)` (independent of `x`!), extended from `[1, 2 q₀ H₀]`
to `[1, H]` with `2 q₀ H₀ ≤ H` and `H - 2 q₀ H₀ < 2 q₀`. -/
lemma norm_stepDft_le_avg_winSum {q₀ H₀ H : ℕ} (hq₀ : 1 ≤ q₀) (hH₀ : 1 ≤ H₀)
    (hLqLeH : 2 * q₀ * H₀ ≤ H) (hTail : H - 2 * q₀ * H₀ < 2 * q₀)
    {u : ℤ → ℂ} (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1) (x : ℤ) (r : ℕ) :
    let αOf : ℕ → ℝ := fun a => (a : ℝ) / (q₀ : ℝ) - (r : ℝ) / ((4 * q₀ * H₀ : ℕ) : ℝ)
    ‖stepDft u q₀ H₀ x r‖ ≤
      ((q₀ : ℝ)⁻¹) * (∑ a ∈ Finset.range q₀, ‖winSum u H (αOf a) x‖) + 2 * (q₀ : ℝ) := by
  intro αOf
  have hq₀Pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  rw [stepDft_eq_avg_char hq₀ hH₀ u x r, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hq₀Pos.le)]
  have hEach (a : ℕ) :
      ‖∑ t ∈ Finset.Icc 1 (2 * q₀ * H₀), u (x + (t : ℤ)) * eC (αOf a * (t : ℝ))‖ ≤
        ‖winSum u H (αOf a) x‖ + 2 * (q₀ : ℝ) := by
    have h1 := norm_subwin_le_winSum_add hLqLeH hTail.le hu1 (αOf a) x
    push_cast at h1; exact h1
  calc
    (q₀ : ℝ)⁻¹ *
        ‖∑ a ∈ Finset.range q₀, ∑ t ∈ Finset.Icc 1 (2 * q₀ * H₀), u (x + (t : ℤ)) * eC (αOf a * (t : ℝ))‖
        ≤ (q₀ : ℝ)⁻¹ * ∑ a ∈ Finset.range q₀, (‖winSum u H (αOf a) x‖ + 2 * (q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hEach a))
            (inv_nonneg.mpr hq₀Pos.le)
    _ = (q₀ : ℝ)⁻¹ * (∑ a ∈ Finset.range q₀, ‖winSum u H (αOf a) x‖) + 2 * (q₀ : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
          congr 1
          field_simp [hq₀Pos.ne']

/-- **Main Local U² Autocorrelation Energy Bound**:
combines `PeluseExt.sum_boxAvg_diff_l2_eq_autocorr`, Toeplitz Parseval (`sum_sq_autocorr_le_of_stepDft`),
character expansion (`norm_stepDft_le_avg_winSum`), and the `L1Interface.PeluseLocalU2Hyp`
short-window hypothesis (`sum_winSum_trunc_le`) into a single quantitative upper bound with
ZERO `sup_α` inside the `x`-sum! -/
theorem sum_boxAvg_diff_l2_le_of_local_u2 {L M H q₀ H₀ : ℕ} {δ : ℝ}
    (hLM : L ≤ M) (hHM : H ≤ M) (hq₀ : 1 ≤ q₀) (hH₀ : 1 ≤ H₀)
    (hLqLeH : 2 * q₀ * H₀ ≤ H) (hTail : H - 2 * q₀ * H₀ < 2 * q₀)
    (hδ0 : 0 ≤ δ)
    {f : ℕ → ℂ} (hf1 : ∀ n : ℕ, 0 < n → n ≤ M → ‖f n‖ ≤ 1)
    (hLoc : ∀ α : ℝ,
      ∑ v ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f (v + h) * eC (α * ((v + h : ℕ) : ℝ))‖ ≤
        δ * (H : ℝ) * (M : ℝ)) :
    let u : ℤ → ℂ := fun n => if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then f n.toNat else 0
    ∑ h ∈ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1),
        ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
          ‖boxAvg q₀ H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 ≤
      16 * (q₀ : ℝ) * (M : ℝ) ^ 2 * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) := by
  intro u
  by_cases hM0 : M = 0
  · subst hM0
    have hH0 : H = 0 := by omega
    have h2pos : 1 ≤ 2 * q₀ * H₀ := by nlinarith
    omega
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hHPos : (0 : ℝ) < (H : ℝ) := by
    have : 1 ≤ H := by nlinarith
    exact_mod_cast (show 0 < H by omega)
  have hH₀Pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  have hq₀Pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have huSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → u n = 0 := fun n hn => by
    dsimp only [u]
    have hNotL : n ∉ Finset.Icc (1 : ℤ) (L : ℤ) := fun hMem => by
      rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
      exact hn (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    simp only [eq_false hNotL, ↓reduceIte]
  have hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1 := fun n => by
    dsimp only [u]
    split_ifs with hn
    · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 n.toNat (by omega) (by omega)
    · rw [norm_zero]; exact zero_le_one
  -- Step 1: exact autocorrelation identity + grouping by d = t - s
  have hStep1 :
      ∑ h ∈ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1),
          ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
            ‖boxAvg q₀ H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 ≤
        ((H₀ : ℝ)⁻¹) * ∑ d ∈ Finset.Icc (1 - (H₀ : ℤ)) ((H₀ : ℤ) - 1),
          ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 := by
    rw [sum_boxAvg_diff_l2_eq_autocorr (Z := M) (q := q₀) (H₀ := H₀) huSupp]
    rw [← Finset.sum_product']
    let I_H := Finset.Icc 1 H₀
    let D_0 := Finset.Icc (1 - (H₀ : ℤ)) ((H₀ : ℤ) - 1)
    have hMaps : ∀ p ∈ I_H ×ˢ I_H, (p.2 : ℤ) - (p.1 : ℤ) ∈ D_0 := fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Icc.mp h1 with ⟨ha1, haH⟩
      rcases Finset.mem_Icc.mp h2 with ⟨hb1, hbH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    have hFibLe :
        ∑ d ∈ D_0,
            ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
              ‖autocorr M u ((q₀ : ℤ) * ((p.2 : ℤ) - (p.1 : ℤ)))‖ ^ 2 ≤
          (H₀ : ℝ) * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hConst :
          ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
              ‖autocorr M u ((q₀ : ℤ) * ((p.2 : ℤ) - (p.1 : ℤ)))‖ ^ 2 =
            (((I_H ×ˢ I_H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card : ℝ) *
              ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hConst]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [card_sub_pairs_Icc hd]
      exact_mod_cast (Nat.sub_le H₀ d.natAbs)
    calc
      ((H₀ : ℝ) ^ 2)⁻¹ *
          ∑ d ∈ D_0,
            ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
              ‖autocorr M u ((q₀ : ℤ) * ((p.2 : ℤ) - (p.1 : ℤ)))‖ ^ 2
          ≤ ((H₀ : ℝ) ^ 2)⁻¹ * ((H₀ : ℝ) * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hFibLe (by positivity)
      _ = (H₀ : ℝ)⁻¹ * ∑ d ∈ D_0, ‖autocorr M u ((q₀ : ℤ) * d)‖ ^ 2 := by
            field_simp [hH₀Pos.ne']
  -- Step 2: uniform bound on ∑_{x ∈ S_W} ‖stepDft u q₀ H₀ x r‖ for all r
  let B_dft : ℝ := δ * (H : ℝ) * (M : ℝ) + 3 * (H : ℝ) ^ 2 + 4 * (q₀ : ℝ) * (M : ℝ)
  have hB0 : 0 ≤ B_dft := by dsimp [B_dft]; positivity
  have hDftBd : ∀ r ∈ Finset.range (4 * H₀),
      ∑ x ∈ Finset.Icc (1 - (2 * q₀ * H₀ : ℕ) : ℤ) (M : ℤ), ‖stepDft u q₀ H₀ x r‖ ≤ B_dft := by
    intro r _
    let S_W := Finset.Icc (1 - (2 * q₀ * H₀ : ℕ) : ℤ) (M : ℤ)
    let αOf : ℕ → ℝ := fun a => (a : ℝ) / (q₀ : ℝ) - (r : ℝ) / ((4 * q₀ * H₀ : ℕ) : ℝ)
    have hSubSW : S_W ⊆ Finset.Icc (1 - (H : ℤ)) (M : ℤ) := fun x hx => by
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hCardSW : S_W.card ≤ 2 * M := by
      have hLqM : 2 * (q₀ : ℤ) * (H₀ : ℤ) ≤ (M : ℤ) := by
        have h1 : ((2 * q₀ * H₀ : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast (hLqLeH.trans hHM)
        push_cast at h1; exact h1
      dsimp [S_W]; rw [Int.card_Icc]; omega
    calc
      ∑ x ∈ S_W, ‖stepDft u q₀ H₀ x r‖
          ≤ ∑ x ∈ S_W,
              (((q₀ : ℝ)⁻¹) * (∑ a ∈ Finset.range q₀, ‖winSum u H (αOf a) x‖) + 2 * (q₀ : ℝ)) :=
            Finset.sum_le_sum fun x _ => norm_stepDft_le_avg_winSum hq₀ hH₀ hLqLeH hTail hu1 x r
      _ = (q₀ : ℝ)⁻¹ * (∑ a ∈ Finset.range q₀, ∑ x ∈ S_W, ‖winSum u H (αOf a) x‖) +
            (S_W.card : ℝ) * (2 * (q₀ : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q₀ : ℝ)⁻¹ * (∑ _a ∈ Finset.range q₀, (δ * (H : ℝ) * (M : ℝ) + 3 * (H : ℝ) ^ 2)) +
            ((2 * M : ℕ) : ℝ) * (2 * (q₀ : ℝ)) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
                (Finset.sum_le_sum_of_subset_of_nonneg hSubSW (fun _ _ _ => norm_nonneg _)).trans
                  (sum_winSum_trunc_le hLM hHM hf1 hLoc (αOf a)))
                (inv_nonneg.mpr hq₀Pos.le))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hCardSW) (by positivity))
      _ = B_dft := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [B_dft]; push_cast; field_simp [hq₀Pos.ne']; ring
  -- Step 3: combine Toeplitz Parseval with H < 4 * q₀ * H₀ (i.e. 1 / H₀ ≤ 4 q₀ / H)
  have hStep2 := sum_sq_autocorr_le_of_stepDft hH₀ huSupp hu1 hB0 hDftBd
  have hHlt : (H : ℝ) ≤ 4 * (q₀ : ℝ) * (H₀ : ℝ) := by
    have hNat : H ≤ 4 * q₀ * H₀ := by
      have h1 : H < 2 * q₀ * H₀ + 2 * q₀ := by omega
      have h2 : 2 * q₀ ≤ 2 * q₀ * H₀ := Nat.le_mul_of_pos_right (2 * q₀) (by omega)
      have h4 : 4 * q₀ * H₀ = 2 * q₀ * H₀ + 2 * q₀ * H₀ := by ring
      omega
    exact_mod_cast hNat
  have hInvH₀ : (H₀ : ℝ)⁻¹ ≤ 4 * (q₀ : ℝ) / (H : ℝ) := by
    rw [le_div_iff₀ hHPos]
    have h1 := mul_le_mul_of_nonneg_left hHlt (inv_nonneg.mpr hH₀Pos.le)
    have hCancel : (H₀ : ℝ)⁻¹ * (4 * (q₀ : ℝ) * (H₀ : ℝ)) = 4 * (q₀ : ℝ) := by
      field_simp [hH₀Pos.ne']
    linarith
  calc
    ∑ h ∈ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1),
        ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
          ‖boxAvg q₀ H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2
        ≤ 4 * (M : ℝ) / (H₀ : ℝ) * B_dft := hStep1.trans hStep2
    _ = 4 * (M : ℝ) * (H₀ : ℝ)⁻¹ * B_dft := by ring
    _ ≤ 4 * (M : ℝ) * (4 * (q₀ : ℝ) / (H : ℝ)) * B_dft :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvH₀ (by positivity)) hB0
    _ = 16 * (q₀ : ℝ) * (M : ℝ) ^ 2 * (δ + 3 * (H : ℝ) / (M : ℝ) + 4 * (q₀ : ℝ) / (H : ℝ)) := by
          dsimp [B_dft]; field_simp [hMPos.ne', hHPos.ne']; ring

end

end Conjectures.Goldbach.Ogp07.PeluseLocal
