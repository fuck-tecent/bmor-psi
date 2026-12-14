import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/LongExpand.lean, Apache-2.0. -/

/-!
# Single inverse phase on the long interval

We use the row expansion and phase merger from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Part013 (Apache-2.0). The row filter
enforces coprimality with both cross factors before the inverses are
combined. The congruence between the two variables is retained.
-/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem long_row {N R e : ℕ} (hN : 0 < N) (H : ℤ) (ξ : ℤ → ℕ × ℕ → ℂ)
    (r : DispersionModulusRow) (h : ℤ × ℤ) (hr : 0 < r.r₂) (hr' : 0 < r.r₂') :
    r3SecondExponentialRowTerm 1 H (r3Congruent e (r5PhysU false N R e) (r5MS N)) ξ (fun _ => 1) r h =
      (ξ h.1 (r.r₁, r.r₂) * conj (ξ h.2 (r.r₁', r.r₂'))) *
        ∑ c ∈ (r5PhysU false N R e).filter
          (fun c => (r.r₁*r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
          ∑ n ∈ (Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime (c * r.r₂.lcm r.r₂')),
            dispersionInversePhase (c * r.r₂.lcm r.r₂')
              (H * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2)
              (n * (r.r₁*r.r₁')) := by
  unfold r3SecondExponentialRowTerm
  congr 1
  simp only [r3Congruent, r5MS, sum_filter, sum_product, one_mul, Complex.ofReal_one]
  refine sum_congr rfl fun c hc => ?_
  have hc' : 0 < c := hN.trans_le (by
    simpa only [r5WSize, Bool.false_eq_true, ite_false, mul_one] using
      (mem_Icc.mp (mem_filter.mp hc).1).1)
  have hmask (n : ℕ) : ((r.r₁ * r.r₁') * n).Coprime (c * r.r₂.lcm r.r₂') ↔
      (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂') ∧ n.Coprime (c * r.r₂.lcm r.r₂') :=
    Nat.coprime_mul_iff_left
  simp only [hmask]
  by_cases hρ : (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')
  · rw [ite_eq_left hρ]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n ≡ c [MOD e] ∧ n.Coprime (c * r.r₂.lcm r.r₂')
    · rw [ite_eq_left hn, ite_eq_left hn.1, ite_eq_left (And.intro hρ hn.2)]
      simp only [dispersionOriginalPhase, DispersionModulusRow.index, Nat.cast_one, mul_one]
      exact dispersionInversePhase_merge hc' hr hr' (hn.2.mul_left hρ) (H * r.f) h.1 h.2
    · rw [ite_eq_right hn]
      by_cases hnc : n ≡ c [MOD e]
      · rw [ite_eq_left hnc, ite_eq_right (fun ht => hn ⟨hnc, ht.2⟩)]
      · rw [ite_eq_right hnc]
  · simp [hρ]

end FIGold
