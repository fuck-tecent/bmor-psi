import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Weights

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


def Params.Y (z : Params) := Real.exp (z.L/z.U^2)
def Params.sift (z : Params) (A : ℝ) := (primes z.Y) \ (primes (z.L^A))

lemma primes_mono {x y : ℝ} (h : x ≤ y) : primes x ⊆ primes y := by
  intro p hp
  obtain ⟨ha,hb⟩ := ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp hp
  exact ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr
    ⟨ha,hb.trans (Nat.floor_mono h)⟩

lemma mass_sdiff (S T : Finset ℕ) : mass S ≤ mass (S \ T) + mass T := by
  have he : S \ T = S \ (S ∩ T) := by ext; simp
  rw [he]
  exact le_trans (le_of_eq (sum_sdiff (inter_subset_left (s₁:=S) (s₂:=T))
    (f:=fun p : ℕ => 1/(p:ℝ))).symm) (add_le_add le_rfl (mass_mono inter_subset_right))

lemma in_sift {z : Params} {p : ℕ} {A : ℝ} (hl : 0 < z.L) :
    p ∈ z.sift A ↔ p.Prime ∧ z.L^A < (p:ℝ) ∧ (p:ℝ) ≤ z.Y := by
  change p ∈ (primes z.Y \ primes (z.L^A) : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,in_primes (by exact Real.exp_nonneg _ : 0 ≤ z.Y),in_primes (by positivity : 0 ≤ z.L^A)]
  simp only [not_and,not_le]
  exact ⟨fun h => ⟨h.1.1,h.2 h.1.1,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,fun _ => h.2.1⟩⟩

lemma W_loss {z : Params} {A : ℝ} {f g : ℕ → ℂ} (hf : Raw f)
    (hy : z.Y ≤ z.X) (J : Finset ℕ) :
    W z f g ≤ (∑ p ∈ z.sift A, penalty z f g J p / (p:ℝ)) +
      mass J + mass (primes z.X) - mass (primes z.Y) + mass (primes (z.L^A)) := by
  let P := z.sift A
  have hs : P ⊆ primes z.X := sdiff_subset.trans (primes_mono hy)
  let D := fun p => penalty z f g ∅ p / (p:ℝ)
  have h1 : (∑ p ∈ primes z.X \ P, D p) ≤ mass (primes z.X \ P) := by
    refine sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (by positivity)
    exact (pen_bd hf z g ∅
      (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (mem_sdiff.mp hp).1).1).2
  have h2 : (∑ p ∈ P, D p) ≤ (∑ p ∈ P, penalty z f g J p / (p:ℝ)) + mass J := by
    calc
      _ ≤ ∑ p ∈ P, (penalty z f g J p / (p:ℝ) + if p ∈ J then 1/(p:ℝ) else 0) := by
        refine sum_le_sum fun p hp => ?_
        by_cases h : p ∈ J
        · rw [ite_eq_left h]
          have hh := (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (hs hp)).1
          exact (div_le_div_of_nonneg_right (pen_bd hf z g ∅ hh).2 (by positivity : (0:ℝ) ≤ p)).trans
            (le_add_of_nonneg_left (div_nonneg (pen_bd hf z g J hh).1 (by positivity)))
        simp [D,penalty,h]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter]
        exact add_le_add le_rfl (mass_mono fun p hp => (mem_filter.mp hp).2)
  have h3 : mass (primes z.Y) ≤ mass P + mass (primes (z.L^A)) := mass_sdiff _ _
  have h4 : mass (primes z.X \ P) + mass P = mass (primes z.X) := sum_sdiff hs
  have h5 : (∑ p ∈ primes z.X \ P, D p) + (∑ p ∈ P, D p) = W z f g := sum_sdiff hs
  change W z f g ≤ (∑ p ∈ P, penalty z f g J p / (p:ℝ)) + _ + _ - _ + _
  linarith only [h1,h2,h3,h4,h5]
end Ogp.Amp
