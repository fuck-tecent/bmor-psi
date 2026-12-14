import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Brun
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Carry
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Trunc
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Residues

noncomputable section
namespace ProbeSieve
open Filter Real Finset

theorem upper_of
    (recip : ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ N^100 →
      (97/100:ℝ) * Real.log (Real.log (N:ℝ)) ≤ (∑ p ∈ ps N D, 1 / (p:ℝ)) ∧
      (∑ p ∈ ps N D, 1 / (p:ℝ)) ≤ 25 * Real.log (Real.log (N:ℝ)))
    (saving : ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (r : ℝ), 1 ≤ k → k ≤ 6 →
      (97/100:ℝ) * Real.log (Real.log (N:ℝ)) ≤ r → r ≤ 25 * Real.log (Real.log (N:ℝ)) →
      (Real.exp (-(k:ℝ)*r) + Real.exp (2*(k:ℝ)*r - depth N * Real.log 2)) *
        Real.log (N:ℝ)^k + 1 ≤ Real.log (N:ℝ) ^ (1/4:ℝ))
    (scale : ∀ᶠ N : ℕ in atTop, 1 ≤ cut N ∧ 10 ≤ (Real.log (N:ℝ))^2 ∧ ∀ B : ℕ, N ≤ B^2 →
      (cut N ^ (2 * depth N) + 12 * cut N) * Real.log (N:ℝ)^6 ≤ B) : Upper := by
  unfold Upper
  filter_upwards [recip, saving, scale, eventually_ge_atTop 2] with N hr hs hc hn
  intro B D k R S hB _ hD hD' hk hk' hv hS
  have hL : 1 ≤ Real.log (N:ℝ) := by
    have h := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
    nlinarith [hc.2.1]
  have hp (p : ℕ) (h : p ∈ ps N D) : Nat.Prime p ∧ (p:ℝ) ≤ cut N ∧ k ≤ p := by
    obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp h
    obtain ⟨h4,h3⟩ := Nat.mem_primesLE.mp h1
    refine ⟨h3, (Nat.le_floor_iff (by linarith [hc.1])).mp h4, ?_⟩
    have : 10 ≤ (p:ℝ) := hc.2.1.trans h2.le
    have : 10 ≤ p := by exact_mod_cast this
    omega
  have hres := residues B (ps N D) R k (fun p h => (hp p h).1) hv
  have hbr := brun B (ps N D) R k (depth N) (even_two_mul _) hres
  have ht := trunc (ps N D) k (depth N)
    (fun p h => ⟨(hp p h).2.2, (hp p h).1.pos⟩)
  have hca := carry (ps N D) (depth N) (cut N) hc.1
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
  have hmain := hbr.trans (add_le_add (mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg B)) hca)
  have hb := hS.trans (add_le_add_left hmain (12 * cut N))
  have he := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL hk') (show 0 ≤ cut N ^ (2*depth N) + 12 * cut N by
      have : 0 ≤ cut N := by linarith [hc.1]
      positivity)).trans (hc.2.2 B hB)
  have hh := hr D hD hD'
  have hf := mul_le_mul_of_nonneg_left (hs k _ hk hk' hh.1 hh.2) (Nat.cast_nonneg B)
  have h0 : 0 ≤ Real.log (N:ℝ) ^ k := pow_nonneg (by linarith) _
  linarith only [mul_le_mul_of_nonneg_right hb h0, he, hf]

end ProbeSieve
