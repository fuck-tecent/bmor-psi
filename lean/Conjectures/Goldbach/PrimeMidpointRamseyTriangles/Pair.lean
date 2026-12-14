import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Assemble
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Inversion
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.PrimeFourier

/-!
A prime-pair estimate uniform in the subset of one residue class modulo six.
Both the discarded part of the model and the prime approximation error
cost at most one quarter of the main term.
-/

noncomputable section
namespace PrimeMid
open Finset Filter

private theorem quarter_losses {z m t v : ℝ} (hm : z - t ≤ m) (ht : t ≤ z / 4)
    (hv : |v - m| ≤ z / 4) : z / 2 ≤ v := by
  linarith only [hm, ht, (abs_le.mp hv).1]

theorem pair_bound (grh : GRH) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/400) : PairBound τ := by
  obtain ⟨C₀, _, hTail⟩ := tail_bound
  unfold PairBound
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_params ht ht' C₀,
      prime_model_fourier grh] with X hX hp hf
  intro A hA hZ
  obtain ⟨hD, hDR, hRX, hRD, hbudget, hprice⟩ := hp
  obtain ⟨hb₁, hb₂⟩ := hbudget (A.card : ℝ) hZ
  have ht₁ := (hTail hA hD hDR hRD).trans hb₁
  have hm := Assembly.lower hA hD hDR hRX
  have hinv := inversion (H := fun n => w n - model (radius X) n) hX hA hf
  have herr := mass_abs_le (H := fun n => w n - model (radius X) n) hinv (by positivity)
    (cutoff X τ)
  have he := herr.trans hb₂
  rw [mass_sub] at he
  refine pair_count_of_mass hX hA hprice ?_
  exact quarter_losses hm ht₁ he

end PrimeMid
