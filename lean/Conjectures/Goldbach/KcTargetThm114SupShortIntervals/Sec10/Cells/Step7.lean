import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadExt
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Switch
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Struct

/-! Proposition 10.17, Step 7: the third test (G3) satisfies the conditions `ExtCond` of the
weighted Lemma 5.4 (`KcSec10.W.minBadW_at`): periodicity, the measure bound of Lemma 10.16 and
the switching set of Lemma 10.16 (second assertion).  Block (e), owner KTe. -/

namespace KcSec10.Cells

open Finset MeasureTheory
open Classical

lemma G3_add_int (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ) (c : ℕ)
    (ρ : ℝ) (m : ℤ) : G3 N k lam T Y D d₁ γ₀ X c (ρ + m) ↔ G3 N k lam T Y D d₁ γ₀ X c ρ := by
  unfold G3
  simp only [G3sum_eq_trig, trig_add_int]

lemma card_G3triples_le {N k : ℕ} {lam : ℕ → ℝ} (hA : KcSec10.Bil.Adm k lam) (Y D : ℕ)
    (d₁ γ₀ ι : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀) (hι : 0 ≤ ι) (hL : 1 ≤ Real.log (N : ℝ))
    (c : ℕ) (hc : IsLabel N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ c) :
    ((G3triples N k lam Y D d₁ γ₀ c).card : ℝ) ≤
      2 ^ k * Real.log (N : ℝ) ^ ((k : ℝ) * ι) * Real.log (N : ℝ) ^ (2 * K0of d₁) *
        (9 * Real.log (N : ℝ) ^ (4 * K0of d₁ + γ₀ + 3)) := by
  set L := Real.log (N : ℝ)
  have hL0 : 0 < L := by linarith
  set K := K0of d₁
  have hK : 0 ≤ K := by simp only [K, K0of]; linarith
  have h1 : ((G3divs N k lam Y D c).card : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι) := by
    have := card_G3divs_le hA Y D _ c hc
    have h2 : ((G3divs N k lam Y D c).card : ℝ) ≤ (((⌊L ^ ι⌋₊ + 1) ^ k : ℕ) : ℝ) := by
      exact_mod_cast this
    exact h2.trans (floor_succ_pow_le L ι hL hι k)
  have h2 : ((Finset.Icc 1 ⌊L ^ (2 * K)⌋₊).card : ℝ) ≤ L ^ (2 * K) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.rpow_nonneg hL0.le _)
  set δ := deltaX N d₁ γ₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδL : δ * L ^ (4 * K + γ₀ + 3) = 1 := by
    simp only [δ, deltaX]
    rw [← Real.rpow_add hL0]
    have : -4 * K0of d₁ - γ₀ - 3 + (4 * K + γ₀ + 3) = 0 := by simp only [K]; ring
    rw [this, Real.rpow_zero]
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h3 : ((Finset.range (⌊8 / δ⌋₊ + 1)).card : ℝ) ≤ 9 * L ^ (4 * K + γ₀ + 3) := by
    rw [Finset.card_range]; push_cast
    have hf := Nat.floor_le (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 8) hδ))
    have hinv : 1 / δ = L ^ (4 * K + γ₀ + 3) := by
      rw [div_eq_iff hδ.ne', mul_comm, hδL]
    have h1d : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have : 8 / δ = 8 * (1 / δ) := by ring
    rw [← hinv]; linarith
  unfold G3triples
  rw [Finset.card_product, Finset.card_product]
  push_cast
  have p1 : (0 : ℝ) ≤ (G3divs N k lam Y D c).card := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ (Finset.Icc 1 ⌊L ^ (2 * K)⌋₊).card := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ (Finset.range (⌊8 / δ⌋₊ + 1)).card := Nat.cast_nonneg _
  calc ((G3divs N k lam Y D c).card : ℝ) * (((Finset.Icc 1 ⌊L ^ (2 * K)⌋₊).card : ℝ) *
        ((Finset.range (⌊8 / δ⌋₊ + 1)).card : ℝ))
      ≤ (2 ^ k * L ^ ((k : ℝ) * ι)) * (L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3))) :=
        mul_le_mul h1 (mul_le_mul h2 h3 p3 (Real.rpow_nonneg hL0.le _)) (mul_nonneg p2 p3)
          (by positivity)
    _ = _ := by ring

/-- **Step 7: (G3) satisfies `ExtCond`.**  With `Cμ = 2^(k+9)`, `CZ = 144 · 2^k` and
`K' = kι + 8K₀ + γ₀ + 3`, provided the mark exponent `B` exceeds
`kι + 10K₀ + γ₀ + 3 + E + 4C + 3A₀`. -/
theorem extCond_G3 {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family N k lam B θ₂)
    (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2) (hL20 : Real.exp 20 ≤ Real.log (N : ℝ)) (hk : 1 ≤ k)
    (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X ι A₀ C E : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀)
    (hι : 0 ≤ ι) (hD : 1 ≤ D)
    (hBbig : (k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 + (E + 4 * C + 3 * A₀) ≤ B) :
    KcSec10.W.ExtCond N k lam ι A₀ C E Y D ((k : ℝ) * ι + 8 * K0of d₁ + γ₀ + 3) (2 ^ (k + 9))
      (144 * 2 ^ k) (fun c ρ => G3 N k lam T Y D d₁ γ₀ X c ρ) := by
  intro c _ _ hc
  set L := Real.log (N : ℝ)
  have hL : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hL0 : 0 < L := by linarith
  have hc' : IsLabel N k lam ⌊L ^ ι⌋₊ c := hc
  refine ⟨fun ρ m => G3_add_int N k lam T Y D d₁ γ₀ X c ρ m, ?_, ?_⟩
  · refine (lemma1016_family hF hB hθ₂ hL20 hk T Y D d₁ γ₀ X ι hd₁ hγ₀ hι hD c hc').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  · obtain ⟨Z, hZc, hZ01, hZ⟩ := lemma1016_switch N k lam T Y D d₁ γ₀ X c hL
    refine ⟨Z, ?_, hZ01, hZ⟩
    have hA := adm_of_family hF hB hL20
    have htr := card_G3triples_le hA Y D d₁ γ₀ ι hd₁ hγ₀ hι hL c hc'
    set K := K0of d₁
    have hK : 0 ≤ K := by simp only [K, K0of]; linarith
    have hF2 : (⌊L ^ (2 * K)⌋₊ : ℝ) ≤ L ^ (2 * K) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
    have hZr : (Z.card : ℝ) ≤ ((G3triples N k lam Y D d₁ γ₀ c).card : ℝ) *
        (2 * ((⌊L ^ (2 * K)⌋₊ : ℝ) * (2 * (D : ℝ)) * (4 * (Y : ℝ)))) := by
      have := hZc; exact_mod_cast this
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have hfac : 2 * ((⌊L ^ (2 * K)⌋₊ : ℝ) * (2 * (D : ℝ)) * (4 * (Y : ℝ))) ≤
        16 * L ^ (2 * K) * (D : ℝ) * (Y : ℝ) := by
      have : (⌊L ^ (2 * K)⌋₊ : ℝ) * (D * Y) ≤ L ^ (2 * K) * (D * Y) :=
        mul_le_mul_of_nonneg_right hF2 (mul_nonneg hD0 hY0)
      nlinarith
    have hexp : L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (2 * K) =
        L ^ ((k : ℝ) * ι + 8 * K + γ₀ + 3) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    have hT0 : (0 : ℝ) ≤ ((G3triples N k lam Y D d₁ γ₀ c).card : ℝ) := Nat.cast_nonneg _
    calc (Z.card : ℝ) ≤ ((G3triples N k lam Y D d₁ γ₀ c).card : ℝ) *
          (16 * L ^ (2 * K) * (D : ℝ) * (Y : ℝ)) :=
          hZr.trans (mul_le_mul_of_nonneg_left hfac hT0)
      _ ≤ (2 ^ k * L ^ ((k : ℝ) * ι) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3))) *
          (16 * L ^ (2 * K) * (D : ℝ) * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right htr (by positivity)
      _ = 144 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) *
          L ^ (2 * K)) * (D : ℝ) * (Y : ℝ) := by ring
      _ = _ := by rw [hexp]

end KcSec10.Cells
