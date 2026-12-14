import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.CorrScaled
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.CorrRoots
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Variance
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Diagonal

/-! Two applications of the sieve can be matched without a fixed-pattern asymptotic. -/

namespace FixedCluster
open Finset Filter
noncomputable section

namespace RangeData
variable {X K k U B b : ℕ} {C ε δ : ℝ} {E : Finset ℕ}
  {f F : ℤ → ℝ} {g : ℕ → ℝ}

theorem avg (r : RangeData X K B C ε) (hb : b < wh X) (ι : Fin k ↪ Fin K)
    (hU : U*K ≤ X/100) (hw : U*K < wh X) (hk : k ≤ K)
    (hE : E ⊆ Icc X (2*X)) (hz : (scale X)^998 ≤ (E.card:ℝ))
    (hmod : ∀ N ∈ E, ∀ M ∈ E, N % wh X = M % wh X)
    (hd : 0 < δ) (hδ : δ ≤ 1) (hε : 33*ε ≤ δ^2/1000)
    (hf : Poly (cut X) (shortLevel X) (univ.image (leftRoots K U)) C ε f)
    (hF : Poly (cut X) (fullLevel X) (univ.image (rightRoots U ι)) C ε F)
    (hg : ∀ n ∈ block X b, 0 ≤ g n ∧ g n ≤ f n) :
    |(∑ N ∈ E, ∑ n ∈ block X b, g n * F ((N:ℤ)-n)) -
      E.card * (∑ n ∈ block X b, g n)| ≤ δ * E.card * (block X b).card := by
  have he := r.he
  refine weighted_variance (ε := 33 * ε) (block X b) E (fun n => f n) g
    (fun N n => F ((N:ℤ)-n)) hd hδ (by positivity) hε hg
    (r.one hb hf (short_pos r.hx1) (short_le_full r.hx1)) ?_ ?_ ?_
  · intro N hN
    obtain ⟨V, hv, hv', ht⟩ := corrRoots_one ι r.hx hU hk (hE hN)
    have ht₂ := r.two hb hf (hF.reflect N) hv hv' ht
    exact ht₂
  · intro N hN M hM hne
    obtain ⟨V, hv, hv', h₁, h₂, h₃⟩ :=
      corrRoots_two ι r.hx hU hw hk (hE hN) (hE hM) (hmod N hN M hM) hne
    have ht₃ := r.three hb hf (hF.reflect N) (hF.reflect M) hv hv' h₁ h₂ h₃
    exact ht₃
  · intro N _
    have hdg := r.diag (b := b) hz hf (hF.reflect N)
    exact hdg

theorem fourth (r : RangeData X K B C ε) (hb : b < wh X) (ι : Fin k ↪ Fin K)
    (hf : Poly (cut X) (shortLevel X) (univ.image (leftRoots K U)) C ε f)
    (hF : Poly (cut X) (shortLevel X) (univ.image (rightRoots U ι)) C ε F)
    (hg : ∀ n ∈ block X b, 0 ≤ g n ∧ g n ≤ f n) (N : ℕ) :
    (∑ n ∈ block X b, (g n * F ((N:ℤ) - n))^2) ≤
      40 * (lg X : ℝ)^B * (block X b).card := by
  refine le_trans (sum_le_sum ?_) (r.four hb hf (hF.reflect N))
  intro n hn
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hg n hn).1 (hg n hn).2 _) (sq_nonneg _)

end RangeData

end
end FixedCluster
