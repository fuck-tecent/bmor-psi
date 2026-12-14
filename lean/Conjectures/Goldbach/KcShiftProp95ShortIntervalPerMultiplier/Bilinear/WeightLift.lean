import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.Square
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step1
namespace KcShift95.Bilinear
open Finset Classical
open KcShiftTII KcSec10.Cells KcShift95.Reduction
noncomputable section

def cellWeight (h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (a v : ℕ) : ℂ :=
  h a * (KcSec10.W.cellInd T a v : ℂ)

def linKernel (N : ℤ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (T : ℕ → ℝ × ℝ) (Y a : ℕ) (q : ℤ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂.filter (fun n => ((m*n:ℕ):ℤ)-N = (a:ℤ)*q),
    ((η ((a:ℝ)/(Y:ℝ)):ℝ):ℂ)*(KcSec10.W.cellInd T a (m*n):ℂ)*α m*β n

lemma SYc_lin (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y q : ℕ) :
    SYc x N k lam η (cellWeight h T) I₁ I₂ α β Y q =
      lin (AY x N k lam Y) (linKernel N η I₁ I₂ α β T Y) h (q:ℤ) := by
  unfold SYc lin linKernel cellWeight
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

def Qpos (x : ℝ) : Finset ℤ := (Icc 1 ⌊5*x⌋₊).map Nat.castEmbedding

lemma QYc_lin (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) :
    QYc x N k lam η (cellWeight h T) I₁ I₂ α β Y =
      (l2 (Qpos x) (lin (AY x N k lam Y) (linKernel N η I₁ I₂ α β T Y) h))^2 := by
  rw [l2_sq]
  simp only [QYc,Qpos,sum_map,SYc_lin]
  rfl

lemma cellWeight_indicator (U : Finset ℕ) (T : ℕ → ℝ × ℝ) :
    cellWeight (fun a => if a ∈ U then 1 else 0) T =
      fun a n => ((KcSec10.W.setInd U a*KcSec10.W.cellInd T a n:ℝ):ℂ) := by
  funext a n
  simp only [cellWeight,KcSec10.W.setInd]
  split_ifs <;> simp

theorem weighted_square (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ)
    (U₀ : Finset ℕ) (K : ℝ) (hh : ∀ a, ‖h a‖ ≤ 1) (hs : ∀ a, a ∉ U₀ → h a = 0)
    (hU : ∀ U ⊆ U₀, QYc x N k lam η
      (fun a n => ((KcSec10.W.setInd U a*KcSec10.W.cellInd T a n:ℝ):ℂ)) I₁ I₂ α β Y ≤ K) :
    QYc x N k lam η (cellWeight h T) I₁ I₂ α β Y ≤ 16*K := by
  set S := AY x N k lam Y
  set G := linKernel N η I₁ I₂ α β T Y
  have hu : ∀ U ⊆ U₀, l2 (Qpos x) (lin S G (fun a => if a ∈ U then 1 else 0)) ≤ Real.sqrt K := by
    intro U hU0
    have hhU := hU U hU0
    rw [← cellWeight_indicator,QYc_lin] at hhU
    exact (Real.sqrt_sq (l2_nonneg _ _)).symm.le.trans (Real.sqrt_le_sqrt hhU)
  have hK : 0 ≤ K := by
    have ht := hU ∅ (empty_subset _)
    exact (sum_nonneg (fun _ _ => sq_nonneg _) : 0 ≤ QYc x N k lam η _ I₁ I₂ α β Y).trans ht
  have hbound := complex_reduce S U₀ G (Qpos x) (Real.sqrt K) hu h hh hs
  rw [QYc_lin]
  have hw := pow_le_pow_left₀ (l2_nonneg (Qpos x) (lin S G h)) hbound 2
  exact hw.trans_eq (by rw [mul_pow,Real.sq_sqrt hK]; norm_num)
end
end KcShift95.Bilinear
