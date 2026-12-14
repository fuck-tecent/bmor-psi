import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Switch
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step7
namespace KcShift95.Switch
open Finset MeasureTheory Classical KcSec10.Cells
noncomputable section
lemma G3_add_int (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ) (c : ℕ)
    (ρ : ℝ) (m : ℤ) : Born.G3 H Nr k lam T Y D d₁ γ₀ X c (ρ + m) ↔ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ := by
  unfold Born.G3
  simp only [G3sum_eq_trig, trig_add_int]

/-- **Step 7: (G3) satisfies `ExtCond`.**  With `Cμ = 2^(k+9)`, `CZ = 144 · 2^k` and
`K' = kι + 8K₀ + γ₀ + 3`, provided the mark exponent `B` exceeds
`kι + 10K₀ + γ₀ + 3 + E + 4C + 3A₀`. -/
theorem extCond_G3 {H k : ℕ} (Nr : ℝ) {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family H k lam B θ₂)
    (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2) (hL20 : Real.exp 20 ≤ Real.log (H : ℝ)) (hk : 1 ≤ k)
    (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X ι A₀ C E : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀)
    (hι : 0 ≤ ι) (hD : 1 ≤ D)
    (hBbig : (k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 + (E + 4 * C + 3 * A₀) ≤ B) :
    KcSec10.W.ExtCond H k lam ι A₀ C E Y D ((k : ℝ) * ι + 8 * K0of d₁ + γ₀ + 3) (2 ^ (k + 9))
      (144 * 2 ^ k) (fun c ρ => Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ) := by
  intro c _ _ hc
  set L := Real.log (H : ℝ)
  have hL : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hL0 : 0 < L := by linarith
  have hc' : IsLabel H k lam ⌊L ^ ι⌋₊ c := hc
  refine ⟨fun ρ m => G3_add_int H Nr k lam T Y D d₁ γ₀ X c ρ m, ?_, ?_⟩
  · refine (Exceptional.lemma1016_family Nr hF hB hθ₂ hL20 hk T Y D d₁ γ₀ X ι hd₁ hγ₀ hι hD c hc').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  · obtain ⟨Z, hZc, hZ01, hZ⟩ := lemma1016_switch H Nr k lam T Y D d₁ γ₀ X c hL
    refine ⟨Z, ?_, hZ01, hZ⟩
    have hA := adm_of_family hF hB hL20
    have htr := card_G3triples_le hA Y D d₁ γ₀ ι hd₁ hγ₀ hι hL c hc'
    set K := K0of d₁
    have hK : 0 ≤ K := by simp only [K, K0of]; linarith
    have hF2 : (⌊L ^ (2 * K)⌋₊ : ℝ) ≤ L ^ (2 * K) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
    have hZr : (Z.card : ℝ) ≤ ((G3triples H k lam Y D d₁ γ₀ c).card : ℝ) *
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
    have hT0 : (0 : ℝ) ≤ ((G3triples H k lam Y D d₁ γ₀ c).card : ℝ) := Nat.cast_nonneg _
    calc (Z.card : ℝ) ≤ ((G3triples H k lam Y D d₁ γ₀ c).card : ℝ) *
          (16 * L ^ (2 * K) * (D : ℝ) * (Y : ℝ)) :=
          hZr.trans (mul_le_mul_of_nonneg_left hfac hT0)
      _ ≤ (2 ^ k * L ^ ((k : ℝ) * ι) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3))) *
          (16 * L ^ (2 * K) * (D : ℝ) * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right htr (by positivity)
      _ = 144 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) *
          L ^ (2 * K)) * (D : ℝ) * (Y : ℝ) := by ring
      _ = _ := by rw [hexp]

end
end KcShift95.Switch
