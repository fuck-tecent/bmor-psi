import Conjectures.Goldbach.Anon05Sign.AsPBound

open GaussianChen GaussDisk Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace As05

theorem asLarge {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, ∀ F : GaussianInt → ℂ,
      (∀ z, ‖F z‖ ≤ 1) → (∀ z w, F (z*w) = F z * F w) →
      (∀ u, IsUnit u → F u = 1) →
      (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1-(F p).re)/N p) ≤ (ε/100)^2 * log (log X) →
      ∃ Y : ℝ, exp (log X ^ (1-ε)) ≤ Y ∧ Y ≤ X ∧
        Y / log X ^ 2 ≤ ‖∑ z ∈ (disk Y).erase 0, F z‖ := by
  have hlim := (tendsto_rpow_atTop (show 0 < ε/2 by linarith)).comp tendsto_log_atTop
  filter_upwards [p_mass,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_gt_atTop 30000)] with X hm hx hl hh
  change 30000 < log X ^ (ε/2) at hh
  intro F hf hm' hu hd
  have hl0 : 0 < log X := by linarith
  let M := log X ^ (1-ε)
  have hM : 1 ≤ M := Real.one_le_rpow hl (by linarith)
  by_contra! hno
  have hb (T : ℝ) (ht : T ≤ X) :
      ‖H (fac F (gPrimaryPrimes ⌊X⌋₊)) T‖ ≤ 150*M := by
    rw [fac_all F hm' hu ht]
    exact H_upper F hf hx hl hM (fun t he ht => (hno t he ht).le) T ht
  have hs (p : G) (hp : p ∈ gPrimaryPrimes ⌊X⌋₊) :=
    (mem_gPrimaryPrimes.mp hp).1
  have hB : 0 ≤ 150*M := by positivity
  have ht := H_strip_all F hs hB hb _ (Nat.floor_le (show 0 ≤ X by linarith))
  have hi := (H_lower hx).trans (ht.trans
    (mul_le_mul_of_nonneg_left (p_saving he hl F hf hm hd) hB))
  have heq : M * log X ^ (ε/2) * log X ^ (ε/2) = log X := by
    unfold M
    rw [← Real.rpow_add hl0,← Real.rpow_add hl0,
      show 1-ε+ε/2+ε/2=1 by ring,Real.rpow_one]
  have hf' := mul_lt_mul_of_pos_left hh (show 0 < M * log X ^ (ε/2) by positivity)
  linarith only [hf',heq,hi]

end As05
