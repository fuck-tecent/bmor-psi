import Conjectures.Goldbach.Ogp01Maass.RationalTransport

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift

def Spectrum (q : ℕ) (v : ℕ → ℂ) (B : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, (∑ n ∈ range q, ‖c n‖) ≤ B ∧
    ∀ m : ℕ, 1 ≤ m → m < q → v m = ∑ n ∈ range q, c n * phase q (n * invLift q m)

def cost (q r : ℕ) (z : ℂ) : ℝ := 1 + Real.sqrt (1 / (cuspZero q r 0 z).im)

def CuspSpectrum (N : ℕ) (f : ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ q r : ℕ, q.Prime → N*r < q → 0 < r → ∀ z : ℂ, 0 < z.im → ∀ A : ℤ,
    Spectrum q (fun m => f (-1 / cuspZero q r (N * (A * invLift q m)) z)) (K * cost q r z)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

theorem atom_spectrum (H : Form χ f a) {K : ℝ} (hc : CuspSpectrum N f K) {q r : ℕ}
    {z : ℂ} (hq : q.Prime) (hNr : N*r < q) (hr : 0 < r) (hz : 0 < z.im) :
    Spectrum q (fun m : ℕ => f (r*((m:ℂ)/q + z))) (K * cost q r z) := by
  obtain ⟨c,hc₁,hc₂⟩ := hc q r hq hNr hr z hz (invLift q (-(N*r:ℤ)))
  refine ⟨fun n => χ (q:ZMod N)*c n, ?_, ?_⟩
  · refine le_trans (sum_le_sum ?_) hc₁
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · intro m hm hm'
    dsimp only at hc₂ ⊢
    rw [prime_sample H hq hNr hm hm' hr hz, hc₂ m hm hm',mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem spectrum_sum {q : ℕ} {s : Finset ℕ} {c : ℕ → ℂ} {F : ℕ → ℕ → ℂ} {B : ℕ → ℝ}
    (hs : ∀ i ∈ s, Spectrum q (F i) (B i)) :
    Spectrum q (fun m => ∑ i ∈ s, c i * F i m) (∑ i ∈ s, ‖c i‖ * B i) := by
  classical
  unfold Spectrum at hs
  choose! d hd he using hs
  refine ⟨fun n => ∑ i ∈ s, c i * d i n, ?_, ?_⟩
  · refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    simp_rw [norm_mul]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hd i hi) (norm_nonneg _)
  · intro m hm hm'
    simp_rw [sum_mul]
    rw [sum_comm (s := range q)]
    refine sum_congr rfl fun i hi => ?_
    rw [he i hi m hm hm',mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end MaassReduction.Harcos
end
