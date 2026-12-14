import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Weighted
import Conjectures.Goldbach.Ogp03IntervalOne.Natural
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp

open ErdosStraus.PrimeEstimates.Mertens

structure Params where
  X : ℝ
  δ : ℝ
  θ : ℝ
  κ : ℝ
  c : ℝ

def Params.L (z : Params) := Real.log z.X
def Params.U (z : Params) := Real.log z.L
def Params.forced (z : Params) (g : ℕ → ℂ) := Large z.L z.δ g
def Params.band (z : Params) (p : ℕ) : Prop :=
  ∃ i : ℕ, let w := (8*z.c)^i * z.L^z.κ
           z.c*w ≤ z.L^z.θ ∧ Real.exp w < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (z.c*w)

def primes (x : ℝ) := primesUpTo ⌊x⌋₊
lemma in_primes {x : ℝ} {p : ℕ} (hx : 0 ≤ x) : p ∈ primes x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  rw [primes,mem_primesUpTo,Nat.le_floor_iff hx]

lemma primes_eq (x : ℝ) : primes x = (Icc 2 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  rw [primes, mem_primesUpTo, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

def penalty (z : Params) (f g : ℕ → ℂ) (A : Finset ℕ) (p : ℕ) : ℝ :=
  if z.forced g ∧ z.band p ∧ p ∉ A then 1 else 1-‖f p‖

def W (z : Params) (f g : ℕ → ℂ) : ℝ :=
  ∑ p ∈ primes z.X, penalty z f g ∅ p / (p:ℝ)

def target (z : Params) (f g : ℕ → ℂ) := Real.exp (-W z f g-W z g f)

lemma W_eq (z : Params) (f g : ℕ → ℂ) :
    W z f g = ∑ p ∈ (Icc 2 ⌊z.X⌋₊).filter Nat.Prime,
      (1-‖f p‖+(if Large z.L z.δ g ∧ z.band p then ‖f p‖ else 0))/p := by
  rw [W,primes_eq]
  refine sum_congr rfl fun p _ => ?_
  simp only [penalty,Params.forced,notMem_empty,not_false_eq_true,and_true]
  split_ifs <;> ring

lemma target_pos (z : Params) (f g : ℕ → ℂ) : 0 < target z f g :=
  Real.exp_pos _

lemma target_symm (z : Params) (f g : ℕ → ℂ) : target z f g = target z g f := by
  unfold target
  congr 1
  ring

lemma pen_bd {f : ℕ → ℂ} (hf : Raw f) (z : Params) (g : ℕ → ℂ) (A : Finset ℕ)
    {p : ℕ} (hp : p.Prime) : 0 ≤ penalty z f g A p ∧ penalty z f g A p ≤ 1 := by
  unfold penalty
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨sub_nonneg.mpr (hf.1 p hp.pos), sub_le_self _ (norm_nonneg _)⟩

def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1 / (p:ℝ)

lemma mass_mono {S T : Finset ℕ} (hst : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => by positivity

lemma W_bd {f : ℕ → ℂ} (hf : Raw f) (z : Params) (g : ℕ → ℂ) :
    W z f g ≤ mass (primes z.X) := by
  refine sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (by positivity)
  exact (pen_bd hf z g ∅ (mem_primesUpTo.mp hp).1).2

/-- A uniform two-sided version of the reciprocal prime sum estimate. -/
def Mertens (C : ℝ) : Prop := ∀ x : ℝ, 2 ≤ x →
  |mass (primes x) - Real.log (Real.log x)| ≤ C

lemma have_mertens : ∃ C : ℝ, 1 ≤ C ∧ Mertens C := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨1 + C/Real.log 2 + |mertensSecondConstant|,by linarith [abs_nonneg mertensSecondConstant, div_nonneg hC.le h2.le],fun x hx => ?_⟩
  have hl := Real.log_le_log (by norm_num) hx
  have hb := (h x hx).trans (div_le_div_of_nonneg_left hC.le h2 hl)
  change |primeReciprocalSum ⌊x⌋₊ - Real.log (Real.log x)| ≤ _
  rw [abs_le] at hb ⊢
  constructor <;> linarith [le_abs_self mertensSecondConstant,neg_le_abs mertensSecondConstant]

lemma small_le {z : Params} {C : ℝ} (hm : Mertens C) (hx : 2 ≤ z.X)
    {f g : ℕ → ℂ} (hf : Raw f) (hg : Raw g) :
    1 / z.L^2 ≤ Real.exp (2*C) * target z f g := by
  have hl : 0 < z.L := Real.log_pos (by linarith)
  rw [target,← Real.exp_add,one_div,← Real.exp_log (by positivity : 0 < z.L^2),
    ← Real.exp_neg,Real.exp_le_exp,Real.log_pow]
  push_cast
  have h := (abs_le.mp (hm _ hx)).2
  change mass (primes z.X) - Real.log z.L ≤ C at h
  linarith [W_bd hf z g,W_bd hg z f]
end Ogp.Amp
