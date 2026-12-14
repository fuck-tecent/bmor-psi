import Conjectures.Goldbach.ZwsSpectral.EnergyGroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Conjectures.Goldbach.ZwsSpectral.BasicGroup
import Conjectures.Goldbach.ZwsSpectral.MellinPoleGroup
import Mathlib.Data.Nat.Totient

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- ReflectedSums.lean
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

-- Asymptotic.lean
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

-- Exhaustion.lean
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

theorem exhaust_tendsto {f X T : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z t : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z)) (hT : Tendsto T evenInfinity (𝓝 t))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ τ : ℝ, 0 < τ → ∃ C : ℝ, ∀ j, ∀ᶠ N in evenInfinity,
       2*τ*|f N - g j N| ≤ C*(X N-Y j N) + τ^2 * T N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε / (|t|+1)
  have hp : 0 < τ := by unfold τ; positivity
  have he : τ * (|t|+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hlt : τ^2*t < 2*τ*ε := by
    have hu : τ * t < ε := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self t) hp.le]
    nlinarith [mul_lt_mul_of_pos_left hu hp, mul_pos hp hε]
  obtain ⟨C,hC⟩ := htail τ hp
  have hl : Tendsto (fun j => C*(z - x j) + τ^2*t + 2*τ*|b j-B|) atTop (𝓝 (τ^2*t)) := by
    have h := ((((tendsto_const_nhds (x := z)).sub htight).const_mul C).add_const (τ^2*t)).add
      ((hb.sub_const B).abs.const_mul (2*τ))
    simpa using h
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hlt)).exists
  have hlim : Tendsto (fun N => C*(X N-Y j N) + τ^2 * T N + 2*τ*|g j N-B|) evenInfinity
      (𝓝 (C*(z - x j) + τ^2*t + 2*τ*|b j-B|)) :=
    (((hX.sub (hY j)).const_mul C).add (hT.const_mul (τ^2))).add
       (((hg j).sub_const B).abs.const_mul (2*τ))
  filter_upwards [hC j, hlim.eventually (gt_mem_nhds hj)] with N hN hN'
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*τ by positivity)
  calc
    2*τ*|f N-B| ≤ 2*τ*(|f N-g j N|+|g j N-B|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hN _
    _ < 2*τ*ε := hN'

theorem exhaust_nonneg {f X : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ j, ∀ᶠ N in evenInfinity, |f N - g j N| ≤ X N-Y j N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply exhaust_tendsto hX (tendsto_const_nhds (x := (0:ℝ))) hY htight hg hb
  intro τ hτ
  refine ⟨2*τ, fun j => ?_⟩
  filter_upwards [htail j] with N hN
  simp only [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

end SpectralChen
end
end

-- CompactTransfer.lean
section
noncomputable section
namespace SpectralChen
open scoped Classical

def compactRow (j N m : ℕ) : Prop :=
  m.primeFactorsList.Nodup ∧ m.primeFactorsList.length ≤ j+1 ∧
  ∀ p ∈ m.primeFactorsList, 1/((j:ℝ)+2) ≤ Wave.len N p

theorem compactRow_mono {i j N m : ℕ} (h : i ≤ j) (hi : compactRow i N m) :
    compactRow j N m := by
  obtain ⟨hd,hl,hmin⟩ := hi
  refine ⟨hd, by omega, fun p hp => le_trans ?_ (hmin p hp)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

def onRows (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N m then f m y else 0

def onCols (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N y then f m y else 0

theorem mean_abs_le {N : ℕ} {H : ℝ} (hH : 0 < H)
    {f g : ℕ → ℕ → ℝ} (h : ∀ m y, |f m y| ≤ g m y) :
    |pairMean N H f| ≤ pairMean N H g := by
  unfold pairMean
  rw [abs_div, abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => h m _)

theorem mean_sub (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y - g m y) = pairMean N H f - pairMean N H g := by
  simp only [pairMean,Finset.sum_sub_distrib,sub_div]

theorem mean_add (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y + g m y) = pairMean N H f + pairMean N H g := by
  simp only [pairMean,Finset.sum_add_distrib,add_div]

theorem mean_mul (N : ℕ) (H c : ℝ) (f : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => c * f m y) = c * pairMean N H f := by
  simp only [pairMean,← Finset.mul_sum,mul_div_assoc]

namespace WaveData

variable (w : WaveData)
def BU (m y : ℕ) := w.B m ^ 2 * w.U y ^ 2
def AU (m y : ℕ) := w.A m ^ 2 * w.U y ^ 2
def AV (m y : ℕ) := w.A m ^ 2 * w.V y ^ 2
def paid (m y : ℕ) := (w.G m + w.G₂ m) * w.U y ^ 2

def controlled (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m y, |f m y| ≤ |w.B m * w.U y| * (|w.A m| * (|w.U y| + |w.V y|))

theorem paid_controlled (hs : 1 ≤ w.s) : w.controlled w.paid := by
  intro m y
  rw [paid,abs_mul,abs_of_nonneg (add_nonneg (w.G_nonneg m hs) (w.G₂_nonneg m)),
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ |w.F m| * w.U y ^ 2 :=
      mul_le_mul_of_nonneg_right (w.cost_le m hs) (sq_nonneg _)
    _ = |w.B m * w.U y| * (|w.A m| * |w.U y|) := by
      rw [F,abs_mul,abs_mul,← sq_abs (w.U y)]
      ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

theorem defect_controlled (hs : 1 ≤ w.s) : w.controlled w.defect := by
  intro m y
  rw [defect, abs_mul, abs_of_nonneg (w.G_nonneg m hs),abs_mul]
  have hG := (le_add_of_nonneg_right (w.G₂_nonneg m)).trans (w.cost_le m hs)
  have hD : |w.V y - w.U y| ≤ |w.U y| + |w.V y| := by
    rw [add_comm]
    exact abs_sub _ _
  calc
    _ ≤ |w.F m| * (|w.U y| * (|w.U y| + |w.V y|)) := by gcongr
    _ = _ := by rw [F,abs_mul,abs_mul]; ring

theorem young {f : ℕ → ℕ → ℝ} (hf : w.controlled f) {τ : ℝ} (hτ : 0 < τ) (m y : ℕ) :
    2*τ*|f m y| ≤ w.BU m y + τ^2 * (2*(w.AU m y+w.AV m y)) := by
  let p := |w.B m * w.U y|
  let q := |w.A m| * (|w.U y| + |w.V y|)
  have hp : p^2 = w.BU m y := by dsimp [p,BU]; rw [sq_abs,mul_pow]
  have hq : q^2 ≤ 2*(w.AU m y+w.AV m y) := by
    dsimp [q,AU,AV]
    rw [mul_pow,sq_abs]
    have ht := sq_nonneg (|w.U y| - |w.V y|)
    rw [sub_sq,sq_abs,sq_abs] at ht
    rw [add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (sq_nonneg (w.A m)) ht]
  calc
    _ ≤ 2*τ*(p*q) := mul_le_mul_of_nonneg_left (hf m y) (by positivity)
    _ ≤ p^2 + τ^2*q^2 := by linarith only [sq_nonneg (p-τ*q)]
    _ ≤ _ := by rw [hp]; gcongr

theorem row_tail {f : ℕ → ℕ → ℝ} (hf : w.controlled f)
    {τ H : ℝ} (hτ : 0 < τ) (hH : 0 < H) (j N : ℕ) :
    2*τ*|pairMean N H f - pairMean N H (onRows j N f)| ≤
      (pairMean N H w.BU - pairMean N H (onRows j N w.BU)) +
        τ^2 * (2*(pairMean N H w.AU + pairMean N H w.AV)) := by
  rw [← mean_sub, ← abs_of_pos (show 0 < 2*τ by positivity), ← abs_mul,
    ← mean_mul,← mean_sub,← mean_add,← mean_mul,← mean_mul,← mean_add]
  apply mean_abs_le hH
  intro m y
  rw [abs_mul,abs_of_pos (show 0 < 2*τ by positivity)]
  by_cases h : compactRow j N m
  · simp only [onRows,ite_eq_left h,sub_self,abs_zero,mul_zero,zero_add]
    unfold AU AV
    positivity
  · simp only [onRows,ite_eq_right h,sub_zero]
    exact w.young hf hτ m y

theorem col_tail {H : ℝ} (hH : 0 < H) (j N : ℕ) :
    |w.longMoment N H - pairMean N H (onCols j N w.highCost)| ≤
      pairMean N H w.AV - pairMean N H (onCols j N w.AV) := by
  rw [longMoment,← mean_sub,← mean_sub]
  apply mean_abs_le hH
  intro m y
  unfold onCols
  by_cases h : compactRow j N y
  · simp [h]
  · simp only [ite_eq_right h,sub_zero,highCost,AV]
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity

end WaveData
end SpectralChen
end
end

-- Concrete.lean
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def H (N : ℕ) := scale singularSeries N

theorem H_pos {N : ℕ} (hn : 1 < N) : 0 < H N :=
  scale_pos hn (singularSeries_pos N)

theorem waves_eventually : ∀ᶠ N in evenInfinity, LocalBounds N (reflectedWaves N) :=
  (eventually_even_ge 1024).mono fun _ hn => reflected_bounds hn

abbrev Observable := WaveData → ℕ → ℕ → ℝ

def total (f : Observable) (N : ℕ) := pairMean N (H N) (f (reflectedWaves N))
def rowMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onRows j N (f (reflectedWaves N)))
def colMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onCols j N (f (reflectedWaves N)))

structure Sections where
  bSq : ℕ → ℝ
  vSq : ℕ → ℝ
  paid : ℕ → ℝ
  high : ℕ → ℝ

structure ShapeLimits (s : Sections) (K B M : ℝ) : Prop where
  bSq : Tendsto s.bSq atTop (𝓝 (Wave.b / Wave.a))
  vSq : Tendsto s.vSq atTop (𝓝 K)
  paid : Tendsto s.paid atTop (𝓝 B)
  high : Tendsto s.high atTop (𝓝 M)

structure CompactMoments (s : Sections) (K : ℝ) : Prop where
  prime : Tendsto (fun N => (reflectedWaves N).crossPrime N (H N)) evenInfinity (𝓝 1)
  totalBU : Tendsto (total WaveData.BU) evenInfinity (𝓝 (Wave.b / Wave.a))
  totalAU : Tendsto (total WaveData.AU) evenInfinity (𝓝 1)
  totalAV : Tendsto (total WaveData.AV) evenInfinity (𝓝 K)
  rowBU : ∀ j, Tendsto (rowMean WaveData.BU j) evenInfinity (𝓝 (s.bSq j))
  colAV : ∀ j, Tendsto (colMean WaveData.AV j) evenInfinity (𝓝 (s.vSq j))
  rowPaid : ∀ j, Tendsto (rowMean WaveData.paid j) evenInfinity (𝓝 (s.paid j))
  rowDefect : ∀ j, Tendsto (rowMean WaveData.defect j) evenInfinity (𝓝 0)
  colHigh : ∀ j, Tendsto (colMean WaveData.highCost j) evenInfinity (𝓝 (s.high j))

namespace CompactMoments
variable {s : Sections} {K B M : ℝ}

theorem row_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    {f : Observable} (hf : ∀ w : WaveData, 1 ≤ w.s → w.controlled (f w))
    {b : ℕ → ℝ} {z : ℝ} (hg : ∀ j, Tendsto (rowMean f j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (total f) evenInfinity (𝓝 z) := by
  apply exhaust_tendsto h.totalBU ((h.totalAU.add h.totalAV).const_mul 2)
    h.rowBU hc.bSq hg hb
  intro τ hτ
  refine ⟨1, fun j => ?_⟩
  filter_upwards [eventually_even_ge 1024] with N hN
  rw [one_mul]
  exact (reflectedWaves N).row_tail (hf _ (reflected_bounds hN).s_ge) hτ
    (H_pos (by omega)) j N

theorem col_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    Tendsto (total WaveData.highCost) evenInfinity (𝓝 M) := by
  apply exhaust_nonneg h.totalAV h.colAV hc.vSq h.colHigh hc.high
  intro j
  filter_upwards [eventually_even_ge 2] with N hN
  exact (reflectedWaves N).col_tail (H_pos hN) j N

theorem four (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    FourLimits singularSeries reflectedWaves B M := by
  refine ⟨h.prime, ?_, ?_, h.col_limit hc⟩
  · exact h.row_limit hc WaveData.paid_controlled h.rowPaid hc.paid
  · exact h.row_limit hc WaveData.defect_controlled (b := fun _ => 0)
      h.rowDefect tendsto_const_nhds

theorem quantitative (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
        (R₁ N : ℝ) + R₂ N :=
  eventually_even_iff.mp (quantitative_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM)

theorem ordinary (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen :=
  eventuallyChen_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM

end CompactMoments
end SpectralChen
end
end

-- Progressions.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Wave Wave.Cut
open scoped Classical

abbrev Sample := ℕ → ℕ → ℝ

def bracket (f g : Sample) (N : ℕ) : ℝ :=
  pairMean N (H N) (fun m y => f N m * g N y)

lemma reflect_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ center N, f m (N-m)) = ∑ m ∈ center N, f (N-m) m := by
  refine Finset.sum_bij' (fun m _ => N-m) (fun m _ => N-m)
    (fun _ hm => reflect_center hm) (fun _ hm => reflect_center hm) ?_ ?_ ?_
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · intro m hm
    rw [Nat.sub_sub_self (mem_center.mp hm).1.le]

theorem bracket_swap (f g : Sample) (N : ℕ) : bracket f g N = bracket g f N := by
  unfold bracket pairMean
  rw [reflect_sum N (fun m y => f N m * g N y)]
  simp only [mul_comm]

lemma center_nonzero {N m : ℕ} (hm : m ∈ center N) : m ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_center.mp hm
  omega

structure Band where
  fst : Cut
  snd : Cut

namespace Band
def size (b : Band) : ℝ := b.fst.stop + b.snd.stop
def weight (b : Band) : Sample := fun N m => b.fst.read N m * b.snd.read N m
def cf (b : Band) (N q : ℕ) : ℝ := b.fst.coeff b.snd N q

def mods (b : Band) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ q.Coprime N ∧ len N q < b.size)

theorem mem {b : Band} {N q : ℕ} :
    q ∈ b.mods N ↔ (1 ≤ q ∧ q ≤ N) ∧ (Squarefree q ∧ q.Coprime N ∧ len N q < b.size) := by
  simp [mods]

theorem cf_bound (b : Band) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |b.cf N q| ≤ C * (q.divisors.card : ℝ)^2 := coeff_bound _ _

theorem support (b : Band) {N m q : ℕ} (hm : m ∈ center N) (hd : q ∈ m.divisors)
    (hn : b.cf N q ≠ 0) : q ∈ b.mods N := by
  obtain ⟨hs,ht⟩ := coeff_support hn
  obtain ⟨hlt,_,_,hc⟩ := mem_center.mp hm
  have hdv := Nat.dvd_of_mem_divisors hd
  exact mem.mpr ⟨⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (center_nonzero hm)) hdv).trans hlt.le⟩,
      hs,hc.of_dvd_left hdv,ht⟩

theorem expand (b : Band) {N m : ℕ} (hm : m ∈ center N) :
    b.weight N m = ∑ q ∈ b.mods N, if q ∣ m then b.cf N q else 0 := by
  rw [← Finset.sum_filter,weight,read_mul]
  symm
  apply Finset.sum_subset
  · exact fun q hq => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, center_nonzero hm⟩
  intro q hd hn
  by_contra h
  apply hn
  exact Finset.mem_filter.mpr ⟨b.support hm hd h,Nat.dvd_of_mem_divisors hd⟩

def AB : Band := ⟨pA,pB⟩
def UV : Band := ⟨pU,pV⟩
def UU : Band := ⟨pU,pU⟩
def AA : Band := ⟨pA,pA⟩
def BB : Band := ⟨pB,pB⟩
def VV : Band := ⟨pV,pV⟩

theorem sizes :
    AB.size = 1/2 - gap ∧ UV.size = 1/2 - gap ∧
    UU.size ≤ 1/2 - gap ∧ AA.size ≤ 1/2 - gap ∧
    BB.size < 1 ∧ VV.size < 1 ∧ 0 < gap := by
  norm_num [size,AB,UV,UU,AA,BB,VV,pA,pB,pU,pV,linear,a,b,c,e,gap]

theorem actual {N m : ℕ} (hm : m ∈ center N) :
    AB.weight N m = (reflectedWaves N).F m ∧
    UV.weight N m = (reflectedWaves N).U m * (reflectedWaves N).V m ∧
    UU.weight N m = (reflectedWaves N).U m ^ 2 ∧
    AA.weight N m = (reflectedWaves N).A m ^ 2 ∧
    BB.weight N m = (reflectedWaves N).B m ^ 2 ∧
    VV.weight N m = (reflectedWaves N).V m ^ 2 := by
  have h := center_nonzero hm
  simp [weight,AB,UV,UU,AA,BB,VV,WaveData.F,reflectedWaves,readA N h,readB N h,
    readU N h,readV N h,sq]

end Band

def progression (f : Sample) (N q : ℕ) : ℝ :=
  ∑ m ∈ center N, if q ∣ N-m then f N m else 0

theorem by_modulus (f : Sample) (b : Band) (N : ℕ) :
    bracket f b.weight N =
      (∑ q ∈ b.mods N, b.cf N q * progression f N q) / H N := by
  unfold bracket pairMean
  congr 1
  simp only [progression,Finset.mul_sum]
  rw [Finset.sum_comm (s := b.mods N)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [b.expand (reflect_center hm),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp [mul_comm]

def intersections (N l q : ℕ) : ℕ :=
  ((center N).filter fun m => l ∣ m ∧ q ∣ N-m).card

theorem inter_coprime {N l q : ℕ} (h : 0 < intersections N l q) : l.Coprime q := by
  obtain ⟨m,hm⟩ := Finset.card_pos.mp h
  obtain ⟨hc,hl,hq⟩ := Finset.mem_filter.mp hm
  have ht := mem_center.mp hc
  have hv : m.Coprime (N-m) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpy
    have hd := Nat.dvd_add hpm hpy
    rw [Nat.add_sub_of_le ht.1.le] at hd
    exact hp.not_dvd_one (ht.2.2.2.symm.gcd_eq_one ▸ Nat.dvd_gcd hd hpm)
  exact (hv.of_dvd_left hl).of_dvd_right hq

theorem prog_product (a : Band) (N q : ℕ) :
    progression a.weight N q =
      ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ) := by
  unfold progression
  trans ∑ m ∈ center N, ∑ l ∈ a.mods N, if l ∣ m ∧ q ∣ N-m then a.cf N l else 0
  · refine Finset.sum_congr rfl fun m hm => ?_
    by_cases h : q ∣ N-m
    · simp [h,a.expand hm]
    · simp [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem by_pair (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      (∑ q ∈ b.mods N, b.cf N q *
        ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ)) / H N := by
  rw [by_modulus]
  simp_rw [prog_product]

end SpectralChen.Matrix
end
end
