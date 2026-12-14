import Mathlib
open MeasureTheory Filter Topology
namespace TF081
set_option maxHeartbeats 500000 in
theorem pass {U V D : ℕ → ℝ → ℝ} {v d : ℝ → ℝ} {C : ℝ}
    (ui : ∀ n, Integrable (U n) volume) (vi : ∀ n, Integrable (V n) volume)
    (di : ∀ n, Integrable (D n) volume) (vi' : Integrable v volume) (di' : Integrable d volume)
    (hu : ∀ n, (∫ s,U n s) ≤ C)
    (hv : ∀ a : ℝ, (∫ s,v s)<a → ∀ᶠ n in atTop, (∫ s,V n s)≤a)
    (hd : ∀ n, (∫ s,D n s)=0)
    (hpt : ∀ n s ε, 0 ≤ U n s*ε^2 + D n s*ε + V n s)
    (hU : ∀ n s, 0 ≤ U n s)
    (hV : ∀ᵐ s ∂volume, ∀ a, a<v s → ∀ᶠ n in atTop, a≤V n s)
    (hD : ∀ᵐ s ∂volume, Tendsto (fun n=>D n s) atTop (𝓝 (d s))) : (∫ s,d s)=0 := by
  have hC := (integral_nonneg (hU 0)).trans (hu 0)
  have ineq (ε : ℝ) : (∫ s,d s)*ε ≤ C*ε^2 := by
    let F := fun n s => U n s*ε^2 + D n s*ε + V n s
    have hF (n) : Integrable (F n) volume :=
      (((ui n).mul_const _).add ((di n).mul_const _)).add (vi n)
    have hi : Integrable (fun s => d s*ε + v s) volume := (di'.mul_const _).add vi'
    have hl : ENNReal.ofReal (∫ s,d s*ε + v s) ≤ ENNReal.ofReal (C*ε^2 + ∫ s,v s) := by
      calc
        _ ≤ ∫⁻ s, ENNReal.ofReal (d s*ε + v s) := by
          have hp := hi.pos_part
          apply (ENNReal.ofReal_le_ofReal (integral_mono hi hp (fun s => le_max_left _ _))).trans
          rw [ofReal_integral_eq_lintegral_ofReal hp (.of_forall fun s => le_max_right _ _)]
          simp [ENNReal.ofReal_max]
        _ ≤ ∫⁻ s, liminf (fun n => ENNReal.ofReal (F n s)) atTop := by
          apply lintegral_mono_ae
          filter_upwards [hV,hD] with s hs ht
          by_cases hh : liminf (fun n => ENNReal.ofReal (F n s)) atTop = ⊤
          · rw [hh]; exact le_top
          apply ENNReal.ofReal_le_of_le_toReal
          apply le_of_forall_lt_imp_le_of_dense
          intro r hr
          rw [← ENNReal.ofReal_le_iff_le_toReal hh]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          obtain ⟨a,ha,ha'⟩ := exists_between (show r-d s*ε < v s by linarith)
          filter_upwards [hs a ha',(ht.mul_const ε).eventually (lt_mem_nhds
            (show r-a < d s*ε by linarith))] with n hn hn'
          apply ENNReal.ofReal_le_ofReal
          dsimp [F]
          linarith [mul_nonneg (hU n s) (sq_nonneg ε)]
        _ ≤ liminf (fun n => ∫⁻ s, ENNReal.ofReal (F n s)) atTop :=
          lintegral_liminf_le' (fun n => (hF n).aemeasurable.ennreal_ofReal)
        _ ≤ _ := by
          have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (C*ε^2+a))
              (𝓝[>] (∫ s,v s)) (𝓝 (ENNReal.ofReal (C*ε^2+∫ s,v s))) :=
            ENNReal.tendsto_ofReal (tendsto_const_nhds.add nhdsWithin_le_nhds)
          apply ge_of_tendsto ht
          filter_upwards [self_mem_nhdsWithin] with a ha
          refine liminf_le_of_frequently_le (Eventually.frequently ?_)
          filter_upwards [hv a ha] with n hn
          change (∫⁻ s, ENNReal.ofReal (F n s)) ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (.of_forall fun s => hpt n s ε)]
          dsimp [F]
          have hi' : Integrable (fun s => U n s*ε^2 + D n s*ε) volume :=
            ((ui n).mul_const _).add ((di n).mul_const _)
          rw [integral_add hi' (vi n),
            integral_add (f:=fun s => U n s*ε^2) (g:=fun s => D n s*ε)
              ((ui n).mul_const _) ((di n).mul_const _),
            integral_mul_const, integral_mul_const,hd]
          apply ENNReal.ofReal_le_ofReal
          linarith [mul_le_mul_of_nonneg_right (hu n) (sq_nonneg ε)]
    rw [integral_add (di'.mul_const _) vi',integral_mul_const] at hl
    have hv0 : 0 ≤ ∫ s,v s := by
      by_contra! h
      obtain ⟨a,ha,hb⟩ := exists_between h
      obtain ⟨n,hn⟩ := (hv a ha).exists
      exact hb.not_ge ((integral_nonneg (fun s => show 0 ≤ V n s by
        simpa using hpt n s 0)).trans hn)
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*ε^2+∫ s,v s)).mp hl]
  have hx := ineq ((∫ s,d s)/(C+1))
  field_simp at hx
  nlinarith
end TF081
