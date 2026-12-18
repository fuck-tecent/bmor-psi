import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Budget
import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Window

namespace OriginBV
open Finset Real Filter

lemma uniform_psi {A C : ℝ} (hA : 0 < A) (hc : 0 < C) {X : ℕ}
    (hx : 1 ≤ (X : ℝ)) (hl : 1 ≤ log (X : ℝ)) (hL : log (X : ℝ) ^ (A + 2) ≤ scale X)
    (h : ∀ Y : ℕ, X ≤ Y → ∃ B : ℕ → ℝ, Point Y B ∧
      ∑ q ∈ Icc 1 (cutoff Y), B q ≤ C * Y / log (Y : ℝ) ^ (A + (A + 2))) :
    ∃ U : ℕ → ℝ, (∀ q ∈ Icc 1 (cutoff X), ∀ a : ℕ, Nat.Coprime a q →
      ∀ t : ℝ, X ≤ t → t ≤ 2 * X → |psi q a t - t / q.totient| ≤ U q) ∧
      ∑ q ∈ Icc 1 (cutoff X), U q ≤ (8 * C + 12) * X / log (X : ℝ) ^ A := by
  obtain ⟨N, H, hn, hp, hN, hH⟩ := steps hx hl hL
  choose B hb hs using fun j => h (node X H j) (node_bounds X H j).1
  refine ⟨fun q => (∑ j ∈ range (N + 2), B j q) + H * (1 / (q.totient : ℝ)), ?_, ?_⟩
  · intro q hq a ha t ht ht'
    exact interpolate hp hN (sum_nodes B hb q hq a ha) ht ht'
  · rw [sum_add_distrib]
    exact (add_le_add (mesh_budget hA hc hl hn B hb hs (zero_lt_one.trans_le hx))
      (totient_budget hx hl hH)).trans_eq (by ring)

lemma window_bound {X T q a : ℕ} {U E : ℝ} (hX : 2 ≤ (X : ℝ))
    (hl : 1 ≤ log (X : ℝ)) (ht : X ≤ T) (ht' : T ≤ 5 * X / 4)
    (hu : ∀ t : ℝ, X ≤ t → t ≤ 2 * X → |psi q a t - t / q.totient| ≤ U)
    (he : ∀ t : ℝ, t ≤ 2 * X → |psi q a t - theta q a t| ≤ E) :
    |(((Ioc T (5 * T / 4)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) -
      ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (q.totient : ℝ)) / log t| ≤ 3 * (U + E) := by
  have hy : (X : ℝ) ≤ T := by exact_mod_cast ht
  have hx : 4 * (T : ℝ) ≤ 5 * X := by exact_mod_cast (show 4 * T ≤ 5 * X by omega)
  rw [← count_difference q a T (hX.trans hy)]
  refine abel_bound hX hl hy (by linarith) (by linarith) ?_
  intro t h1 h2
  unfold thetaError
  rw [show theta q a t - t / q.totient =
    (psi q a t - t / q.totient) - (psi q a t - theta q a t) by ring]
  exact (abs_sub _ _).trans (add_le_add (hu t h1 h2) (he t h2))

lemma large_log : ∀ᶠ X : ℕ in atTop, 1 ≤ log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

end OriginBV
