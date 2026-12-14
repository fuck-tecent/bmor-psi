import Conjectures.Goldbach.Ogp05Divisor.AdAData
import Conjectures.Goldbach.Anon05Sign.AsPFinish

open GaussDisk Real Filter Finset
open scoped Classical
noncomputable section
namespace Dv05Aux

lemma phase_diff (u : ℝ) {z : G} (h0 : z ≠ 0) (h1 : z+1 ≠ 0) :
    phase (u * ((omega (z+1) : ℝ) - omega z)) = F (-u) z * F u (z+1) := by
  rw [F,ite_eq_right h0,F,ite_eq_right h1,phase,phase,phase,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma total_corr (X : ℕ) (u : ℝ) :
    total X u = corr X (F (-u)) (F u) 1 1 0 / ((As05.S X).card : ℂ) := by
  unfold total corr
  refine congrArg (fun c : ℂ => c / ((As05.S X).card : ℂ)) ?_
  rw [show coset (X : ℝ) 1 0 = disk X by simp [coset],
    As05.S_sum X (fun z => F (-u) z * F u (z+1)) (by simp [F]) (by simp [F])]
  refine sum_congr rfl ?_
  intro w hw
  exact phase_diff u (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2

lemma large_scales {c v l d : ℝ} (_hc : 0 < c) (hv : 1 ≤ v) (hl : 1 ≤ l)
    (he : log l = v) (hd : c*v^(1/4:ℝ) ≤ d)
    (hlog : log v ≤ (min (1/200000:ℝ) (c/40)*b)*v^(1/4:ℝ)) :
    v ^ (1/b) ≤ min (l^(1/200000:ℝ)) (exp (d/40)) := by
  have hv0 : 0 < v := by linarith
  have hl0 : 0 < l := by linarith
  have hb := b_pos
  have hu : log v * (1/b) ≤ min (1/200000:ℝ) (c/40)*v^(1/4:ℝ) := by
    rw [←div_eq_mul_one_div,div_le_iff₀ hb]
    exact hlog.trans_eq (by ring)
  have hlow := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hhigh := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [Real.rpow_def_of_pos hv0,Real.rpow_def_of_pos hl0,he]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith only [hlow,Real.rpow_le_self_of_one_le hv (by norm_num : (1/4:ℝ)≤1)]
  · linarith only [hhigh,hd]

lemma large_log (c : ℝ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, log (V X) ≤ min (1/200000:ℝ) (c/40)*b*(V X)^(1/4:ℝ) := by
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := b_pos
  have hpos : 0 < min (1/200000:ℝ) (c/40)*b := by positivity
  filter_upwards [hV.eventually (eventually_ge_atTop 1),
    hV.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).bound hpos)]
    with X hX h
  have hv : 0 < V X := by linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (V X)^(1/4:ℝ))] at h
  exact (le_norm_self _).trans h

theorem large (hall : As05.AsDiskAll)
    (hd : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |u| → c * V X ^ (1/4:ℝ) ≤ D X (log X) X X (F u) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |t| → ‖total X t‖ ≤ C / V X := by
  obtain ⟨c,hc,hsep⟩ := hd
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u hu hu'
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast (show 3≤X by omega)
  have hl1 : 1 ≤ log (X:ℝ) := by linarith
  have hsep'' := hsep' (-u) (by rwa [abs_neg]) (by rwa [abs_neg])
  let L := min ((log X)^(1/200000:ℝ)) (exp (D X (log X) X X (F (-u)) 0 / 40))
  have hL : V X ^ (1/b) ≤ L := large_scales hc hv hl1 rfl hsep'' hlog
  have hb := b_pos
  have hL1 : 1 ≤ L^(1/100:ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hv (by positivity)).trans hL) (by norm_num)
  have hq := Real.rpow_le_self_of_one_le hl1 (by norm_num : (4/200000:ℝ)≤1)
  have hs' := As05.shift_size hx3 hl hs
  have hbase := hdisk X (log X) X X (F (-u)) (F u) 0 0 hx3 (F_B _) (F_B _)
    (F_U _) hq hs' 1 1 N_one.ge (N_one.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then F (-u) z*F u (z+1) else 0‖/(π*X) ≤
    K*L^(-b) at hbase
  rw [corr_sum] at hbase
  have h := As05.shift_decay (by linarith : 0<(X:ℝ)) hK hv (by positivity) hL hbase
  rw [one_div,inv_mul_cancel₀ hb.ne',Real.rpow_one] at h
  have hlb := As05.S_lower hx
  have hpos : 0 < ((As05.S X).card:ℝ) := by linarith
  have hv0 : 0 < V X := by linarith
  rw [total_corr,norm_div,Complex.norm_natCast,div_le_iff₀ hpos]
  apply h.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlb (by positivity)) hv0.le

end Dv05Aux
