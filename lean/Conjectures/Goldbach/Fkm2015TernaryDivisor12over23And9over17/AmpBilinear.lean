import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpFourier
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperPeriod

/-! Inversion of the bilinear phase with two real trapezoidal weights. -/
noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

def wave (T α : ℝ) (x : ℤ) : ℂ := (chi T x : ℂ) * expo (α * x)

def freq {q : ℕ} [NeZero q] (T α : ℝ) (u : ZMod q) : ℂ :=
  ∑ x ∈ band T, wave T α x * phase (u * (x:ZMod q))

def boxTwist {q : ℕ} [NeZero q] (T S α β : ℝ) (a : ZMod q) : ℂ :=
  ∑ x ∈ band T, ∑ y ∈ band S,
    wave T α x * wave S β y * phase (a * ((x:ZMod q)*(y:ZMod q)))

variable {q : ℕ} [NeZero q]

theorem freq_int (T α : ℝ) (u : ℤ) :
    freq T α (u:ZMod q) = hat T (α + u/q) := by
  unfold freq hat
  refine sum_congr rfl fun x _ => ?_
  rw [wave, ← Int.cast_mul, ← expo_phase, mul_assoc, ← expo_add]
  push_cast
  congr 2
  ring

theorem expand_freq {D : ℕ} (h : q ≤ D) (T α : ℝ) (F : ZMod q → ℂ) :
    ∑ u : ZMod q, freq T α u * F u =
      ∑ u ∈ Icc (-D:ℤ) D, twHat q T α u * F u := by
  rw [sum_chi_period h]
  simp only [freq_int, twHat, mul_assoc]

theorem box_twist_dual {A R : ZMod q} (h : A*R=1) (T S α β : ℝ) :
    q * boxTwist T S α β A =
      ∑ u : ZMod q, ∑ v : ZMod q, freq T α u * freq S β v * phase (-(R*(u*v))) := by
  let H := fun (x y : ℤ) (u v : ZMod q) =>
    wave T α x * wave S β y * (phase ((x:ZMod q)*u) * phase ((y:ZMod q)*v) * phase (-(R*(u*v))))
  have e₁ (x y : ℤ) :
      q * (wave T α x * wave S β y * phase (A * ((x:ZMod q)*(y:ZMod q)))) =
        ∑ u : ZMod q, ∑ v : ZMod q, H x y u v := by
    unfold H
    rw [show (∑ u : ZMod q, ∑ v : ZMod q, wave T α x * wave S β y *
          (phase ((x:ZMod q)*u) * phase ((y:ZMod q)*v) * phase (-(R*(u*v))))) =
        wave T α x * wave S β y * (∑ u : ZMod q, ∑ v : ZMod q,
          phase ((x:ZMod q)*u) * phase ((y:ZMod q)*v) * phase (-(R*(u*v)))) by simp only [Finset.mul_sum]]
    rw [bilinear_atom h]
    ring
  have e₂ (u v : ZMod q) :
      freq T α u * freq S β v * phase (-(R*(u*v))) =
        ∑ x ∈ band T, ∑ y ∈ band S, H x y u v := by
    rw [freq, freq, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    unfold H
    rw [mul_comm u (x:ZMod q), mul_comm v (y:ZMod q)]
    ring
  unfold boxTwist
  simp only [Finset.mul_sum, e₁, e₂]
  calc
    _ = ∑ x ∈ band T, ∑ u : ZMod q, ∑ v : ZMod q, ∑ y ∈ band S, H x y u v := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem box_twist_band {D : ℕ} (hq : q ≤ D) {A R : ZMod q} (h : A*R=1) (T S α β : ℝ) :
    q * boxTwist T S α β A =
      ∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D,
        twHat q T α u * twHat q S β v * phase (-(R*((u:ZMod q)*(v:ZMod q)))) := by
  rw [box_twist_dual h]
  have e (u : ZMod q) :
      (∑ v : ZMod q, freq T α u * freq S β v * phase (-(R*(u*v)))) =
        freq T α u * ∑ v : ZMod q, freq S β v * phase (-(R*(u*v))) := by
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [e]
  rw [expand_freq hq]
  refine sum_congr rfl fun u _ => ?_
  rw [expand_freq hq]
  simp only [Finset.mul_sum, mul_assoc]

end Dwork.FKM
