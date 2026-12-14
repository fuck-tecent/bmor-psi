import Conjectures.Tfc.Tf047.Window
import Conjectures.Tfc.Tf047.Scales
import Conjectures.Tfc.Tf047.RootsBase
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

def Selection : Prop :=
  ∀ {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ} (a : State s C), (∀ i,s.q i=4) →
    ∀ (x y : ℕ → Space N) (b : ℕ → ℝ) (t u v : ℝ), (∀ i,0<b i) →
    Tendsto b atTop (𝓝 0) → Tendsto (fun i => b i ^ s.α i) atTop (𝓝 (Real.exp (-t))) →
    Tendsto (fun i => (b i/4)^s.α i) atTop (𝓝 (Real.exp (-t))) →
    (∀ᶠ i in atTop, ‖x i-y i‖ ≤ 2*b i) → SmallBall a x b u → SmallBall a y b v →
    1/4 ≤ u → v ≤ 1/4 → u=pin t ∧ v=pout t

variable {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ}

theorem sample (sel : Selection) (a : State s C) (hq : ∀ i,s.q i=4)
    (F : ℕ → ℝ → ℝ) (R : ℕ → ℝ) (hf : ∀ i x, F i ‖x‖ = a.ρ i x)
    (hf' : ∀ i, AntitoneOn (F i) (Ici 0)) (e : Space N) (he : ‖e‖=1)
    (hr : ∀ᶠ i in atTop, 0 < R i ∧ F i (R i) = 1/4)
    (tr : Tendsto R atTop (𝓝 (unitRadius N)))
    (t : ℕ → ℝ) (T u v : ℝ) (ht : 0<T) (tt : Tendsto t atTop (𝓝 T))
    (il : Tendsto (fun i => F i (max (R i - Real.exp (-(t i-s.α i*Real.log 2)/s.α i)) 0)) atTop (𝓝 u))
    (iu : Tendsto (fun i => F i (max (R i - Real.exp (-(t i+s.α i*Real.log 2)/s.α i)) 0)) atTop (𝓝 u))
    (ol : Tendsto (fun i => F i (max (R i + Real.exp (-(t i-s.α i*Real.log 2)/s.α i)) 0)) atTop (𝓝 v))
    (ou : Tendsto (fun i => F i (max (R i + Real.exp (-(t i+s.α i*Real.log 2)/s.α i)) 0)) atTop (𝓝 v)) :
    u=pin T ∧ v=pout T := by
  let b := fun i => Real.exp (-t i/s.α i)
  have hb (i) : 0 < b i := Real.exp_pos _
  obtain ⟨tb,tx,ty⟩ := scales s.ha s.ta ht tt
  have hbr : ∀ᶠ i in atTop, b i < R i := tb.eventually_lt tr (unitRadius_pos N)
  simp_rw [left_shift (s.ha _)] at il ol
  simp_rw [right_shift (s.ha _)] at iu ou
  refine sel a hq (fun i => (R i-b i) • e) (fun i => (R i+b i) • e) b T u v hb tb tx ty ?_ ?_ ?_ ?_ ?_
  · filter_upwards with i
    rw [← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith [hb i]⟩
  · refine window a F hf hf' e he _ _ _ _ _ il iu ?_
    filter_upwards [hbr] with i hi
    dsimp [b] at *
    have h := Real.exp_pos (-t i/s.α i)
    exact ⟨by linarith,by linarith,by linarith⟩
  · refine window a F hf hf' e he _ _ _ _ _ ou ol ?_
    filter_upwards [hbr] with i hi
    dsimp [b] at *
    have h := Real.exp_pos (-t i/s.α i)
    exact ⟨by linarith,by linarith,by linarith⟩
  · apply ge_of_tendsto il
    filter_upwards [hr] with i hi
    rw [← hi.2]
    exact hf' i (mem_Ici.mpr (le_max_right _ _)) hi.1.le (max_le (by linarith [Real.exp_pos (-t i/s.α i)]) hi.1.le)
  · apply le_of_tendsto ol
    filter_upwards [hr] with i hi
    rw [← hi.2]
    exact hf' i hi.1.le (mem_Ici.mpr (le_max_right _ _)) (le_trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos _).le)) (le_max_left _ _))
end TF47
