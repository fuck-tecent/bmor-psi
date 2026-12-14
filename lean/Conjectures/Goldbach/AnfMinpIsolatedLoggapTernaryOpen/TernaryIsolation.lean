import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryPrimePower

namespace Goldbach.IsolatedLoggap

open Filter
open scoped ArithmeticFunction


def HasPuncturedCover (B : ℝ) (r p : ℕ) : Prop :=
  ∀ v : ℤ, -(r : ℤ) ≤ v → v ≤ r → v ≠ 0 →
    ∃ d : ℕ, d.Prime ∧ (d : ℝ) ≤ B ∧ (d : ℤ) ∣ (p : ℤ) + v


def LogIsolated (K : ℝ) (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → K * Real.log p < |(q : ℝ) - p|

theorem logIsolated_of_puncturedCover {K B : ℝ} {N r p : ℕ} (hK : 0 ≤ K)
    (hp : p.Prime) (hpN : p ≤ N) (hlarge : B + r < p) (hr : K * Real.log N ≤ r)
    (hcover : HasPuncturedCover B r p) : LogIsolated K p := by
  intro q hq hqp
  by_contra! hclose
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (show (p : ℝ) ≤ N by exact_mod_cast hpN)
  have hdist : |(q : ℝ) - p| ≤ r := hclose.trans ((mul_le_mul_of_nonneg_left hlog hK).trans hr)
  let v := (q : ℤ) - p
  have hv : v ≠ 0 := by simpa [v, sub_eq_zero] using hqp
  have hvc : (v : ℝ) = (q : ℝ) - p := by simp [v]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
  have hlo' : -(r : ℤ) ≤ v := (Int.cast_le (R := ℝ)).mp
    (by simpa only [Int.cast_neg, Int.cast_natCast, hvc] using hlo)
  have hhi' : v ≤ r := (Int.cast_le (R := ℝ)).mp (by simpa only [Int.cast_natCast, hvc] using hhi)
  obtain ⟨d, hd, hdB, hdv⟩ := hcover v hlo' hhi' hv
  have hsum : (p : ℤ) + v = (q : ℤ) := by dsimp [v]; ring
  rw [hsum] at hdv
  have hdq := (Nat.prime_dvd_prime_iff_eq hd hq).mp (Int.natCast_dvd_natCast.mp hdv)
  rw [hdq] at hdB
  linarith only [hdB, hlo, hlarge]

theorem ternary_isolation_of_weighted_count {K B : ℝ} {N H r : ℕ}
    (hK : 0 ≤ K) (hN : 1 ≤ N) (hlarge : B + r ≤ H) (hr : K * Real.log N ≤ r)
    {T : Finset (ℕ × ℕ × ℕ)} (htotal : ∀ t ∈ T, t.1 + t.2.1 + t.2.2 = N)
    (hcover : ∀ t ∈ T, HasPuncturedCover B r t.1 ∧ HasPuncturedCover B r t.2.1 ∧
      HasPuncturedCover B r t.2.2)
    {f g w : ℕ → ℝ}
    (hf : ∀ m ≤ N, 0 ≤ f m ∧ f m ≤ Λ m)
    (hg : ∀ m ≤ N, 0 ≤ g m ∧ g m ≤ Λ m)
    (hw : ∀ m ≤ N, 0 ≤ w m ∧ w m ≤ Λ m)
    (hcount : ternaryRejectedBound N H < ∑ t ∈ T, f t.1 * g t.2.1 * w t.2.2) :
    ∃ p₁ p₂ p₃ : ℕ, N = p₁ + p₂ + p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      LogIsolated K p₁ ∧ LogIsolated K p₂ ∧ LogIsolated K p₃ := by
  obtain ⟨t, ht, ⟨h₁, hp₁⟩, ⟨h₂, hp₂⟩, ⟨h₃, hp₃⟩⟩ :=
    exists_ternary_primes_of_weight_exceeds_rejectedBound hN htotal hf hg hw hcount
  have hsum := htotal t ht
  obtain ⟨hc₁, hc₂, hc₃⟩ := hcover t ht
  have hsize {p : ℕ} (hh : H < p) : B + r < p := hlarge.trans_lt (by exact_mod_cast hh)
  exact ⟨t.1, t.2.1, t.2.2, hsum.symm, hp₁, hp₂, hp₃,
    logIsolated_of_puncturedCover hK hp₁ (by omega) (hsize h₁) hr hc₁,
    logIsolated_of_puncturedCover hK hp₂ (by omega) (hsize h₂) hr hc₂,
    logIsolated_of_puncturedCover hK hp₃ (by omega) (hsize h₃) hr hc₃⟩


theorem isolated_loggap_ternary_of_eventually
    (h : ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, Odd N →
      ∃ p₁ p₂ p₃ : ℕ, N = p₁ + p₂ + p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        LogIsolated K p₁ ∧ LogIsolated K p₂ ∧ LogIsolated K p₃) :
    ∀ K : ℝ, 0 < K → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ p₁ p₂ p₃ : ℕ, 2 * n + 1 = p₁ + p₂ + p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        LogIsolated K p₁ ∧ LogIsolated K p₂ ∧ LogIsolated K p₃ := by
  intro K hK
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h K hK)
  refine ⟨max 3 M, le_max_left _ _, fun n hn => hM (2 * n + 1) ?_ ?_⟩
  · have hnM := (le_max_right 3 M).trans hn
    omega
  · exact ⟨n, by omega⟩

end Goldbach.IsolatedLoggap
