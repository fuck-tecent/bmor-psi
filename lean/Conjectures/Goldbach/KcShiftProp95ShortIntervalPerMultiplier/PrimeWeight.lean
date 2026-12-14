import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Lem94
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIc
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical Filter
open KcShiftP71 KcShiftP71.T2 KcSec10 KcSec10.Bil KcSec10.TypeI
noncomputable section

def logWeight (H : ℕ) (t : ℝ) : ℝ :=
  min 1 (Real.log (max 1 t)/Real.log (5*(H:ℝ)))

lemma logWeight_range {H : ℕ} (hH : 1 ≤ H) (t : ℝ) :
    0 ≤ logWeight H t ∧ logWeight H t ≤ 1 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  exact ⟨le_min zero_le_one (div_nonneg (Real.log_nonneg (le_max_left _ _))
    (Real.log_nonneg (by linarith))), min_le_left _ _⟩

lemma logWeight_mono {H : ℕ} (hH : 1 ≤ H) : Monotone (logWeight H) := by
  intro s t hst
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  exact min_le_min_left _ (div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max_left _ hst))
    (Real.log_nonneg (by linarith)))

lemma logWeight_eq {H : ℕ} (hH : 1 ≤ H) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 5*(H:ℝ)) :
    logWeight H t = Real.log t/Real.log (5*(H:ℝ)) := by
  unfold logWeight
  rw [max_eq_right ht, min_eq_right]
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  apply (div_le_iff₀ (Real.log_pos (by linarith))).mpr
  rw [one_mul]
  exact Real.log_le_log (by linarith) ht'

theorem logWeight_sigma : ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
    SigmaStarBd ⌊5*(H:ℝ)⌋₊ (cP (logWeight H)) (K*Real.log (H:ℝ)^(-(1:ℝ)/2)) := by
  obtain ⟨C,hC,N₀,hN₀⟩ := sigmaStar_cPr
  refine ⟨Real.sqrt C,Real.sqrt_pos_of_pos hC,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with H hH
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hh : (2:ℝ) ≤ H := by exact_mod_cast hH2
  have he : ⌊5*(H:ℝ)⌋₊ = 5*H := by exact_mod_cast Nat.floor_natCast (5*H)
  have hfive : N₀ ≤ 5*H := by have : N₀ ≤ H := (le_max_right _ _).trans hH; omega
  have hL := Real.log_pos (show (1:ℝ) < H by linarith)
  have hL5 := Real.log_le_log (show (0:ℝ)<H by linarith) (show (H:ℝ) ≤ 5*H by linarith)
  have hpos : (0:ℝ) < Real.log (5*(H:ℝ)) := hL.trans_le hL5
  have hK : Real.sqrt (C / Real.log ((5*H:ℕ):ℝ)) ≤ Real.sqrt C*Real.log (H:ℝ)^(-(1:ℝ)/2) := by
    push_cast
    calc Real.sqrt (C/Real.log (5*(H:ℝ))) ≤ Real.sqrt (C/Real.log (H:ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC.le hL hL5)
      _ = _ := by
        rw [Real.sqrt_div hC.le, div_eq_mul_inv]
        rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hL.le,← Real.sqrt_eq_rpow]
  have hσ := hN₀ (5*H) hfive
  rw [he]
  refine ⟨by positivity,fun x y hxy => ?_⟩
  calc
    _ = ∑ q ∈ (Icc 1 (5*H)).filter (fun q : ℕ => x ≤ (q:ℝ) ∧ (q:ℝ) ≤ y),
          ‖cPr (5*H) q‖^2 := by
        refine sum_congr rfl fun q hq => ?_
        obtain ⟨hq1,hq5⟩ := mem_Icc.mp (mem_filter.mp hq).1
        have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
        have hq5' : (q:ℝ) ≤ 5*H := by exact_mod_cast hq5
        rw [cP,cPr,logWeight_eq (by omega) hq1' hq5']
        push_cast
        by_cases hp : q.Prime <;> simp [hp,hq5]
    _ ≤ _ := (hσ.2 x y hxy).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hσ.1 hK _) (Real.sqrt_nonneg _ |>.trans hxy))

lemma nScales_loglog {H k : ℕ} {lam : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ Real.log (Real.log (H:ℝ))) (hadm : Adm k lam)
    (hlam : ∑ i : Fin k, lam ((i:ℕ)+1) ≤ K*Real.log (Real.log (H:ℝ))) :
    (nScales H k lam:ℝ) ≤ (2*K/Real.log 2+1)*Real.log (Real.log (H:ℝ)) := by
  let A := 2*K*Real.log (Real.log (H:ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have h := nScales_le H k lam (Real.exp A) (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hA)
    (fun a ha => (le_exp_Lam hadm ha).trans (Real.exp_le_exp.mpr (by unfold A; linarith)))
  rw [Real.logb,Real.log_exp] at h
  exact h.trans (by unfold A; calc
    2*K*Real.log (Real.log (H:ℝ))/Real.log 2+1
      ≤ 2*K*Real.log (Real.log (H:ℝ))/Real.log 2+Real.log (Real.log (H:ℝ)) := by linarith
    _ = _ := by ring)

end
end KcShift95.Bilinear
