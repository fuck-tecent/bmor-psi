import Conjectures.Tfc.Route256.LimitMass
import Conjectures.Tfc.Route256.LimitRestoration
import Conjectures.Tfc.Route256.RadialExtraction
import Conjectures.Tfc.Route256.InteractionLimit
namespace GroundTilt
open MeasureTheory TfcRoute251 RedRadius Filter
open scoped Topology
theorem radial_minimum (f : ℕ → ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (hm : ∀ n, Measurable (f n)) (hd : ∀ n, AntitoneOn (f n) (Set.Ioi 0))
    (hn : ∀ n r, 0 < r → 0 ≤ f n r)
    (hw : ∀ n, admissibleFun (fun x : X3 => f n ‖x‖))
    (b2 : ∀ n, mass2 (fun x : X3 => f n ‖x‖) ≤ B) (b4 : ∀ n, massQ 4 (fun x : X3 => f n ‖x‖) ≤ B)
    (hL : Tendsto (fun n => TfcRoute251.EFun (fun x : X3 => f n ‖x‖)) atTop (𝓝 minimumEnergy)) :
    ∃ u : X3 → ℝ, admissibleFun u ∧ (∀ x, 0 ≤ u x) ∧ TfcRoute251.EFun u = minimumEnergy := by
  let w := fun n (x : X3) => f n ‖x‖
  obtain ⟨l,g,hl,_,mg,ng,hae,hρ,hlim⟩ := ground_radial_extract f B B hB hB hd hn (fun j => (hw j).1) b2 (fun j => (hw j).2.1) b4
  let u := fun x : X3 => g ‖x‖
  have hE : Tendsto (fun j => TfcRoute251.EFun (w (l j))) atTop (𝓝 minimumEnergy) := hL.comp hl.tendsto_atTop
  have ident (n) : TfcRoute251.CFun (w n) = 4*TfcRoute251.EFun (w n) ∧ TfcRoute251.DFun (w n) = 9*TfcRoute251.EFun (w n) := by
    have hp := (hw n).2.2.2
    change TfcRoute251.PFun (w n) = 0 at hp
    unfold TfcRoute251.PFun at hp
    unfold TfcRoute251.EFun
    constructor <;> linarith
  have hC : Tendsto (fun j => TfcRoute251.CFun (w (l j))) atTop (𝓝 (4*minimumEnergy)) := by simp_rw [fun n => (ident n).1]; exact hE.const_mul 4
  have hD : Tendsto (fun j => TfcRoute251.DFun (w (l j))) atTop (𝓝 (9*minimumEnergy)) := by simp_rw [fun n => (ident n).2]; exact hE.const_mul 9
  obtain ⟨had,hmass⟩ := limit_mass (fun j => (hm (l j)).comp continuous_norm.measurable) (mg.comp continuous_norm.measurable)
    (fun j => ⟨(hw (l j)).1,(hw (l j)).2.1⟩) hae hB (fun j => b2 (l j)) (fun j => b4 (l j)) hC
  have hb (j) : normT (density (w (l j))) ≤ (B+B)^(2/3:ℝ) := by
    rw [norm_density (hw _).1 (hw _).2.1]
    apply Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _ (by norm_num)
    have h2 := (hw (l j)).1
    have h4 := (hw (l j)).2.1
    have h := integral_mono (integrable_rpow_between (r := (9/4:ℝ)) (by norm_num) (by norm_num) h2 h4)
      ((integrable_sq_of_memLp h2).add (integrable_rpow_of_memLp (by norm_num : (0:ℝ)<4) h4))
      (fun x => rpow_le_sq_add_rpow (abs_nonneg (w (l j) x)) (by norm_num) (by norm_num))
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_sq_of_memLp h2) (integrable_rpow_of_memLp (by norm_num : (0:ℝ)<4) h4)] at h
    exact h.trans (add_le_add (b2 _) (b4 _))
  have hlim' := interaction_limit (u := u) hρ (fun j => density_mem (hw (l j)).1 (hw (l j)).2.1) hb hlim
  have heq := tendsto_nhds_unique hlim' hD
  have hnz : TfcTf000.NonzeroAE u := by
    intro hz
    have hzero : TfcRoute251.DFun u = 0 := by
      unfold TfcRoute251.DFun
      calc _ = ∫ _ : X3, (0:ℝ) := integral_congr_ae (by filter_upwards [hz] with x hx; change u x = 0 at hx; simp [hx])
           _ = 0 := by simp
    linarith [minimum_energy_pos]
  obtain ⟨ha,he⟩ := limit_attains had hnz hmass heq
  exact ⟨u,ha,fun x => ng _,he⟩
end GroundTilt
