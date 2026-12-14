import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SieveLog
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SieveMarkov
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.FullProduct

/-! Uniform truncated sieve mass. The choice of cutoff exponent is absolute. -/

noncomputable section
namespace PreGcd
open Finset Real Filter

theorem sieve_mass : ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
    ∀ᶠ R : ℕ in atTop, ∀ (W D : ℕ) (g : ℕ → ℝ),
      Suitable W → 1 ≤ D → massCond W D g →
      let P := primesTo ⌊(R:ℝ)^η⌋₊
      let L := ∑ J ∈ P.powerset.filter (fun J => (∏ p ∈ J, p) ≤ R), ∏ p ∈ J, g p / (1-g p)
      1/L ≤ C * loss D / density W / (Real.log R)^4 := by
  obtain ⟨C,hC,hfull⟩ := full_product
  refine ⟨1/16,2*C*32^4,by norm_num,by norm_num,by positivity,?_⟩
  filter_upwards [sieve_scale] with R h
  let z := ⌊(R:ℝ)^(1/16:ℝ)⌋₊
  obtain ⟨hR,hz,hlo,hhi⟩ := h
  intro W D g hW hD hg
  have hP : ∀ p ∈ primesTo z, 1 ≤ p ∧ 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hl := (mem_Icc.mp hi).1
    obtain ⟨h₁,h₂,_⟩ := hg p hp hl
    have hp' : (4:ℝ) < p := by exact_mod_cast (show 4 < p by omega)
    exact ⟨hp.one_le,h₁,h₂.trans_lt ((div_lt_one (by linarith)).mpr hp')⟩
  have hlog := (sieve_log hg hz).trans hhi
  refine (sieve_markov hR (primesTo z) g hP hlog).trans ?_
  refine (mul_le_mul_of_nonneg_left (hfull z hz W D g hW hD hg) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hR' : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hz' : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z from hz))
  have hloss : 0 ≤ loss D := by unfold loss; positivity
  have hdensity : 0 ≤ density W := by unfold density; positivity
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 2 * (C * loss D / density W) * (32 * Real.log z)^4 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR'.le hlo 4) (by positivity)
    _ = _ := by ring

end PreGcd
