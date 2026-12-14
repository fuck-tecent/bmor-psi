import Mathlib
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriScale
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

/- TriBump -/
section

/-! A common nonnegative cutoff and its Fourier transform for both completions. -/
open scoped ContDiff FourierTransform SchwartzMap
open MeasureTheory

noncomputable section
namespace Tri

private def bump : ContDiffBump (3/2 : ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

def W : ℝ → ℝ := bump

def Wc (x : ℝ) : ℂ := (W x : ℂ)

def Wh (x : ℝ) : ℂ := 𝓕 Wc x

theorem W_nonneg (x : ℝ) : 0 ≤ W x := bump.nonneg

theorem W_le_one (x : ℝ) : W x ≤ 1 := bump.le_one

theorem W_one {x : ℝ} (h : x ∈ Set.Icc (1 : ℝ) 2) : W x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1/2 : ℝ) ≤ x - 3/2 ∧ x - 3/2 ≤ 1/2
  constructor <;> linarith [h.1, h.2]

theorem W_support' : Function.support W ⊆ Set.Icc (1/2 : ℝ) (5/2) := by
  rw [W, bump.support_eq]
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  change -(1 : ℝ) < x - 3/2 ∧ x - 3/2 < 1 at hx
  constructor <;> linarith [hx.1, hx.2]

theorem W_support : Function.support W ⊆ Set.Icc (1/2 : ℝ) 4 :=
  W_support'.trans (Set.Icc_subset_Icc le_rfl (by norm_num))

theorem W_smooth : ContDiff ℝ ∞ W := bump.contDiff

theorem W_compact : HasCompactSupport W := bump.hasCompactSupport

theorem W_integrable : Integrable W :=
  W_smooth.continuous.integrable_of_hasCompactSupport W_compact

theorem Wc_one {x : ℝ} (h : x ∈ Set.Icc (1 : ℝ) 2) : Wc x = 1 := by
  rw [Wc, W_one h, Complex.ofReal_one]

theorem Wc_support : Function.support Wc ⊆ Set.Icc (1/2 : ℝ) 4 :=
  fun _ hx => W_support (fun h => hx (by simp [Wc,h]))

theorem Wc_norm_le (x : ℝ) : ‖Wc x‖ ≤ 1 := by
  rw [Wc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg _)]
  exact W_le_one x

theorem Wc_smooth : ContDiff ℝ ∞ Wc :=
  Complex.ofRealCLM.contDiff.comp W_smooth

theorem Wc_compact : HasCompactSupport Wc :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc Wc_support

theorem Wc_integrable : Integrable Wc :=
  Wc_smooth.continuous.integrable_of_hasCompactSupport Wc_compact

def Wsch : 𝓢(ℝ,ℂ) := Wc_compact.toSchwartzMap Wc_smooth

theorem Wsch_eq : (Wsch : ℝ → ℂ) = Wc := rfl

theorem Wsch_fourier (x : ℝ) : 𝓕 Wsch x = Wh x := rfl

theorem Wh_smooth : ContDiff ℝ ∞ Wh := (𝓕 Wsch).smooth ⊤

theorem Wh_decay (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1+|x|)^n * ‖Wh x‖ ≤ C := by
  have h (x : ℝ) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (n,0)) (le_refl n) (le_refl 0) (𝓕 Wsch) x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Wsch_fourier] at h
  exact ⟨_,lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    ((by positivity : 0 ≤ (1+|(0:ℝ)|)^n * ‖Wh 0‖).trans (h 0))),
    fun x => (h x).trans (le_add_of_nonneg_left zero_le_one)⟩

end Tri
end

end

/- TriData -/
section

/-! First dispersion about the progression modulo q. -/
namespace Tri
open Finset
noncomputable section

def rough (x n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (x:ℝ)^(0.0676:ℝ) ≤ p

def hit (A q n m : ℕ) : ℂ := if Nat.ModEq q (m*n) A then 1 else 0

def row (A q s n m : ℕ) : ℂ :=
  if n.Coprime (q*s) then hit A (q*s) n m - hit A q n m / (s:ℂ) else 0

def qset (x Q : ℕ) : Finset ℕ :=
  (Ico Q (2*Q)).filter fun q => q.Coprime (2*x)

def sset (x D : ℕ) : Finset ℕ :=
  (Ico D (2*D)).filter fun s => s.Prime ∧ s.Coprime (2*x)

def mset (R : ℝ) : Finset ℕ := (Icc 1 ⌊2*R⌋₊).filter fun m => R ≤ (m:ℝ)

def wide (R : ℝ) : Finset ℕ := Icc 1 ⌊4*R⌋₊

def corr (x q s t n y : ℕ) (R : ℝ) : ℂ :=
  ∑ m ∈ wide R, Wc ((m:ℝ)/R) * row (2*x) q s n m * star (row (2*x) q t y m)

def block (x q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (n m : ℕ) : ℂ :=
  ∑ s ∈ S, a s * row (2*x) q s n m

def pair (x q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (n y : ℕ) (R : ℝ) : ℂ :=
  ∑ s ∈ S, ∑ t ∈ S, a s * star (a t) * corr x q s t n y R

def budget (x Q U : ℕ) : ℝ := M x U * (U:ℝ)^2 / Q

def ValidR (x U : ℕ) (R : ℝ) : Prop := M x U / 2 ≤ R ∧ R ≤ M x U

def modes (x D Q U : ℕ) := Slope.freq ⌊L x * B x D Q U⌋₊

def xTotal (x : ℕ) (T S N I : Finset ℕ) (w a b c : ℕ → ℂ) : ℂ :=
  ∑ q ∈ T, ∑ s ∈ S, ∑ n ∈ N, ∑ m ∈ I,
    w q * a s * b n * c m * row (2*x) q s n m

def CoreAt (x D Q U : ℕ) : Prop :=
  ∀ (R : ℝ), ValidR x U R →
  ∀ (T S N I : Finset ℕ), T ⊆ qset x Q → S ⊆ sset x D → N ⊆ Ico U (2*U) →
    (∀ n ∈ N, rough x n) → I ⊆ mset R →
  ∀ (w a b c : ℕ → ℂ), (∀ q ∈ T, ‖w q‖ ≤ 1) → (∀ s ∈ S, ‖a s‖ ≤ 1) →
    (∀ n ∈ N, ‖b n‖ ≤ 1) → (∀ m ∈ I, ‖c m‖ ≤ 1) →
    ‖xTotal x T S N I w a b c‖ ≤ (x:ℝ) / (L x)^50

end
end Tri

end
