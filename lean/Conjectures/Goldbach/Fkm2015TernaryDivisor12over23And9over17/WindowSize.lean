import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CyclicWindow

/-!
Uniform sizes for the cyclic smoothing. A thousand shifts have total
displacement at most U even on the shortest side of a hard box.
-/

noncomputable section
open Finset Filter

namespace Dwork.FKM

structure WindowSize (X q U : ℕ) : Prop where
  short : 2 * U ≤ q
  pos : 1 ≤ width X U
  total : 1000 * width X U ≤ U
  lo : (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) / 2 ≤ (width X U : ℝ)
  hi : (width X U : ℝ) ≤ (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ))

theorem eventually_windowSize :
    ∀ᶠ X : ℕ in atTop, ∀ {q U : ℕ},
    (X : ℝ) ^ (51 / 100 : ℝ) ≤ q → (X : ℝ) ^ (216 / 1000 : ℝ) ≤ U →
    (U : ℝ) ≤ (X : ℝ) ^ (48 / 100 : ℝ) → WindowSize X q U := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1000)]
    with X hx hg
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := by positivity
  have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 10000 : ℝ) := le_trans (by norm_num) hg
  intro q U hq hu hu'
  have hmin : (2 : ℝ) ≤ (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) := by
    calc
      _ ≤ (X : ℝ) ^ (216 / 1000 + -(1 / 10000) : ℝ) :=
        h2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      _ ≤ _ := by rw [Real.rpow_add hx0]; gcongr
  have hup : (width X U : ℝ) ≤ (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) :=
    Nat.floor_le (by positivity)
  have hdo : (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) < (width X U : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨?_, ?_, ?_, by linarith, hup⟩
  · have h : (2 : ℝ) * U ≤ q := by
      calc
        _ ≤ (X : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add hx0]
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 10000 : ℝ) +
            48 / 100 ≤ 51 / 100)).trans hq
    exact_mod_cast h
  · have h : (1 : ℝ) ≤ (width X U : ℝ) := by linarith
    exact_mod_cast h
  · have h : (1000 : ℝ) * width X U ≤ U := by
      calc
        _ ≤ (X : ℝ) ^ (1 / 10000 : ℝ) *
            ((U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ))) :=
          mul_le_mul hg hup (by positivity) (by positivity)
        _ = _ := by
          rw [mul_left_comm, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one]
    exact_mod_cast h

theorem eventually_windowSizes :
    ∀ᶠ X : ℕ in atTop, ∀ {q U V W : ℕ}, HardRange X q U V W →
      WindowSize X q U ∧ WindowSize X q V ∧ WindowSize X q W := by
  filter_upwards [eventually_windowSize] with X h q U V W hR
  have huv : (U : ℝ) ≤ V := by exact_mod_cast hR.uv
  have hvw : (V : ℝ) ≤ W := by exact_mod_cast hR.vw
  exact ⟨h hR.qlo hR.ulo (huv.trans (hvw.trans hR.whi)),
    h hR.qlo (hR.ulo.trans huv) (hvw.trans hR.whi),
    h hR.qlo (hR.ulo.trans (huv.trans hvw)) hR.whi⟩

end Dwork.FKM
