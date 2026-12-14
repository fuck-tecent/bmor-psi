import Conjectures.Goldbach.ZwsSharp.Energy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: ReflectedSums, Asymptotic. Grouped and scoped for this proof. -/
/- ReflectedSums.lean -/
section
noncomputable section
namespace SpectralChen
open scoped Classical

def validRows (N : ℕ) (rows : Finset ℕ) :=
  rows.filter (fun m => Partner m ∧ (N-m).Prime)

def R₁ (N : ℕ) := ((Finset.range N).filter fun m => m.Prime ∧ (N-m).Prime).card
def R₂ (N : ℕ) := ((Finset.range N).filter fun m =>
  m.primeFactorsList.length = 2 ∧ (N-m).Prime).card
def ROut (N : ℕ) := (validRows N (Finset.range N \ center N)).card
def RCenter (N : ℕ) := (validRows N (center N)).card

theorem validRows_sum (N : ℕ) (rows : Finset ℕ) :
    ((validRows N rows).card : ℝ) =
    ∑ m ∈ rows, partnerWeight m * primeWeight (N-m) := by
  unfold validRows
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : Partner m <;> simp [partnerWeight, primeWeight, h]

theorem exact_count (N : ℕ) : R₁ N + R₂ N = ROut N + RCenter N := by
  suffices h : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N by exact_mod_cast h
  unfold R₁ R₂ ROut RCenter
  have hsub : center N ⊆ Finset.range N := Finset.filter_subset _ _
  rw [validRows_sum, validRows_sum, Finset.sum_sdiff hsub, ← Finset.sum_boole,
    ← Finset.sum_boole, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hp : Partner m ↔ m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
    rw [Partner, prime_iff_length, semiprime_iff_length]
  by_cases hy : (N-m).Prime
  · by_cases h : m.primeFactorsList.length = 1
    · simp [partnerWeight, primeWeight, hp, h, prime_iff_length.mpr h, hy]
    · simp [partnerWeight, primeWeight, hp, h, mt prime_iff_length.mp h, hy]
  · simp [primeWeight, hy]

theorem represents_of_center_pos {N : ℕ} (h : 0 < RCenter N) : Represents N := by
  obtain ⟨m, hm⟩ := Finset.card_pos.mp h
  obtain ⟨hc, hp, hy⟩ := Finset.mem_filter.mp hm
  obtain ⟨hlt, hu, _, _⟩ := mem_center.mp hc
  exact ⟨N-m, hy, by omega, by rwa [Nat.sub_sub_self hlt.le]⟩

def pairMean (N : ℕ) (H : ℝ) (f : ℕ → ℕ → ℝ) :=
  (∑ m ∈ center N, f m (N-m)) / H

theorem pairMean_nonneg {N : ℕ} {H : ℝ} {f : ℕ → ℕ → ℝ} (hH : 0 < H)
    (hf : ∀ m ∈ center N, 0 ≤ f m (N-m)) : 0 ≤ pairMean N H f :=
  div_nonneg (Finset.sum_nonneg hf) hH.le

namespace WaveData

variable (w : WaveData) (N : ℕ) (H : ℝ)

def crossPrime := pairMean N H (fun m y => w.F m * primeWeight y)
def longMoment := pairMean N H w.highCost
def shortMoment := pairMean N H (fun m y => (w.G m + w.G₂ m) * w.U y ^ 2)
def signedMoment := pairMean N H (fun m y => w.G m * (w.U y * w.V y))
def shortG := pairMean N H (fun m y => w.G m * w.U y ^ 2)
def defectMoment := pairMean N H w.defect

theorem defect_eq : w.defectMoment N H = w.signedMoment N H - w.shortG N H := by
  unfold defectMoment signedMoment shortG pairMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold defect
  ring

theorem total_energy : pairMean N H w.energy = w.shortMoment N H + w.defectMoment N H := by
  unfold shortMoment defectMoment pairMean
  simp_rw [energy_split, Finset.sum_add_distrib, add_div]

def net := 3/20 * w.crossPrime N H - w.shortMoment N H - w.defectMoment N H -
  3/10 * w.longMoment N H

end WaveData

namespace LocalBounds

variable {N : ℕ} {H : ℝ} {w : WaveData}

theorem energy_bound (hw : LocalBounds N w) (hN : 5 ≤ N) (hH : 0 < H) :
    3/20 * pairMean N H (fun m y => w.excess m * primeWeight y) ≤
      w.shortMoment N H + w.defectMoment N H + 3/10 * w.longMoment N H := by
  unfold WaveData.shortMoment WaveData.defectMoment WaveData.longMoment pairMean
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hH.le
  apply Finset.sum_le_sum
  intro m hm
  rw [← mul_assoc]
  exact hw.pointwise_energy hN m (reflect_center hm)

theorem all_returns (hw : LocalBounds N w) (hN : 5 ≤ N) (H : ℝ) :
    w.b * (3/20) * ((RCenter N : ℝ) / H) = w.net N H +
      pairMean N H (w.layer 2) + pairMean N H (w.layer 3) + pairMean N H w.highSquare +
      3/20 * pairMean N H (fun m y => w.J m * primeWeight y) := by
  unfold WaveData.net WaveData.crossPrime WaveData.shortMoment WaveData.defectMoment
    WaveData.longMoment pairMean RCenter
  rw [validRows_sum]
  simp only [← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_div_assoc]
  exact hw.pointwise_returns hN hm

theorem net_le (hw : LocalBounds N w) (hN : 5 ≤ N) (hH : 0 < H) :
    w.net N H ≤ w.b * (3/20) * ((RCenter N : ℝ) / H) := by
  rw [hw.all_returns hN H]
  have h2 := pairMean_nonneg (f := w.layer 2) hH
    (fun m hm => hw.small_layer_nonneg (by decide) m (reflect_center hm))
  have h3 := pairMean_nonneg (f := w.layer 3) hH
    (fun m hm => hw.small_layer_nonneg (by decide) m (reflect_center hm))
  have h4 := pairMean_nonneg (N := N) (f := w.highSquare) hH
    (fun m _ => w.high_nonneg m _)
  have hJ := pairMean_nonneg (N := N) (f := fun m y => w.J m * primeWeight y) hH
    (fun _ hm => hw.left_nonneg hm)
  linarith only [h2, h3, h4, hJ]

end LocalBounds
end SpectralChen
end
end


/- Asymptotic.lean -/
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def scale (σ : ℕ → ℝ) (N : ℕ) : ℝ :=
  σ N * N / (2 * Real.log N ^ 2)

theorem scale_pos {σ : ℕ → ℝ} {N : ℕ} (hN : 1 < N) (hσ : 0 < σ N) :
    0 < scale σ N := by
  have h : 1 < (N : ℝ) := by exact_mod_cast hN
  have hp := Real.log_pos h
  have hn : 0 < (N : ℝ) := by linarith
  unfold scale
  positivity

structure FourErrors (w : WaveData) (N : ℕ) (H B M : ℝ) : Prop where
  cross : |w.crossPrime N H - 1| < 0.0001
  short : |w.shortMoment N H - B| < 0.0001
  defect : |w.defectMoment N H| < 0.0001
  long : |w.longMoment N H - M| < 0.0001

section Finite

variable {N : ℕ} {w : WaveData} {H B M : ℝ}

theorem net_of_errors (hB : B ≤ 0.12762) (hM : M ≤ 0.06926)
    (herr : FourErrors w N H B M) : 0.00135 < w.net N H := by
  unfold WaveData.net
  linarith only [hB, hM, (abs_lt.mp herr.cross).1, (abs_lt.mp herr.short).2,
    (abs_lt.mp herr.defect).2, (abs_lt.mp herr.long).2]

theorem represents_of_net (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (h : 0 < w.net N H) : Represents N := by
  apply represents_of_center_pos
  have hp := lt_of_lt_of_le h (hw.net_le hN hH)
  by_contra! hz
  have he : RCenter N = 0 := by omega
  simp [he] at hp

theorem represents_of_errors (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) (herr : FourErrors w N H B M) :
    Represents N :=
  represents_of_net hN hw hH (lt_trans (by norm_num) (net_of_errors hB hM herr))

theorem center_lower (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (hnet : 0.00135 < w.net N H) : H / 45 < (RCenter N : ℝ) := by
  have hu := hw.net_le hN hH
  have hr : 0 ≤ (RCenter N : ℝ) / H := by positivity
  have h : 1/45 < (RCenter N : ℝ) / H := by
    linarith only [hu, hnet, mul_le_mul_of_nonneg_right hw.b_le hr]
  replace h := (lt_div_iff₀ hH).mp h
  linarith

theorem quantitative_of_errors {σ : ℕ → ℝ} (hN : 5 ≤ N) (hw : LocalBounds N w)
    (hσ : 0 < σ N) (hB : B ≤ 0.12762) (hM : M ≤ 0.06926)
    (herr : FourErrors w N (scale σ N) B M) :
    (ROut N : ℝ) + σ N * N / (90 * Real.log N ^ 2) < (R₁ N : ℝ) + R₂ N := by
  have hc := center_lower hN hw (scale_pos (by omega) hσ) (net_of_errors hB hM herr)
  have he : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hd : σ N * N / (90 * Real.log N ^ 2) = scale σ N / 45 := by
    unfold scale
    rw [div_div]
    ring
  rw [he, hd]
  exact add_lt_add_right hc _

end Finite

def evenInfinity : Filter ℕ := atTop ⊓ principal {N | Even N}

theorem eventually_even_iff {p : ℕ → Prop} : (∀ᶠ N in evenInfinity, p N) ↔
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → p N := by
  rw [evenInfinity, eventually_inf_principal, eventually_atTop]
  rfl

theorem eventually_even_ge (k : ℕ) : ∀ᶠ N in evenInfinity, k ≤ N :=
  eventually_even_iff.mpr ⟨k, fun _ h _ => h⟩

structure FourLimits (σ : ℕ → ℝ) (w : ℕ → WaveData) (B M : ℝ) : Prop where
  cross : Tendsto (fun N => (w N).crossPrime N (scale σ N)) evenInfinity (𝓝 1)
  short : Tendsto (fun N => (w N).shortMoment N (scale σ N)) evenInfinity (𝓝 B)
  defect : Tendsto (fun N => (w N).defectMoment N (scale σ N)) evenInfinity (𝓝 0)
  long : Tendsto (fun N => (w N).longMoment N (scale σ N)) evenInfinity (𝓝 M)

structure MomentLimits (σ : ℕ → ℝ) (w : ℕ → WaveData) (B D M : ℝ) : Prop where
  cross : Tendsto (fun N => (w N).crossPrime N (scale σ N)) evenInfinity (𝓝 1)
  short : Tendsto (fun N => (w N).shortMoment N (scale σ N)) evenInfinity (𝓝 B)
  signed : Tendsto (fun N => (w N).signedMoment N (scale σ N)) evenInfinity (𝓝 D)
  shortG : Tendsto (fun N => (w N).shortG N (scale σ N)) evenInfinity (𝓝 D)
  long : Tendsto (fun N => (w N).longMoment N (scale σ N)) evenInfinity (𝓝 M)

variable {σ : ℕ → ℝ} {w : ℕ → WaveData} {B D M : ℝ}

theorem MomentLimits.four (h : MomentLimits σ w B D M) : FourLimits σ w B M := by
  refine ⟨h.cross, h.short, ?_, h.long⟩
  simp only [WaveData.defect_eq]
  simpa only [sub_self] using h.signed.sub h.shortG

theorem FourLimits.net (h : FourLimits σ w B M) :
    Tendsto (fun N => (w N).net N (scale σ N)) evenInfinity (𝓝 (3/20 - B - 3/10*M)) := by
  have hn := (((h.cross.const_mul (3/20)).sub h.short).sub h.defect).sub
    (h.long.const_mul (3/10))
  simpa only [WaveData.net, mul_one, sub_zero] using hn

private theorem eventually_error {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto f evenInfinity (𝓝 c)) :
    ∀ᶠ N in evenInfinity, |f N - c| < 0.0001 := by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h 0.0001 (by norm_num)

theorem FourLimits.errors (h : FourLimits σ w B M) :
    ∀ᶠ N in evenInfinity, FourErrors (w N) N (scale σ N) B M := by
  filter_upwards [eventually_error h.cross, eventually_error h.short,
    eventually_error h.defect, eventually_error h.long] with N hc hs hd hl
  exact ⟨hc, hs, by simpa only [sub_zero] using hd, hl⟩

theorem quantitative_of_moments (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N)) (hlim : FourLimits σ w B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∀ᶠ N in evenInfinity, (ROut N : ℝ) + σ N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N := by
  filter_upwards [eventually_even_ge 5, hw, hσ, hlim.errors] with N hN hwN hs he
  exact quantitative_of_errors hN hwN hs hB hM he

theorem eventuallyChen_of_moments (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N)) (hlim : FourLimits σ w B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen := by
  apply eventually_even_iff.mp
  filter_upwards [eventually_even_ge 5, hw, hσ, hlim.errors] with N hN hwN hs he
  exact represents_of_errors hN hwN (scale_pos (by omega) hs) hB hM he

end SpectralChen
end
end
