import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf042.CriticalValue
import Conjectures.Tfc.Tf042.SelectionProfiles
import Conjectures.Tfc.Tf039.CriticalProfileAttainment

open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof Filter Topology Set MeasureTheory
open Tf042Selection.Selection033 (maxer maxer_iff bounded_global)
open Dot042 (offset)

namespace TF52
variable {N : ℕ} {p : ℝ}

theorem hasMaxer (hn : 2 ≤ N) (hp : 1 < p) (_hu : p < 2) :
    ∃ g : Profile N, maxer (offset N) (2/p) g := by
  have hN : 1 ≤ N := by omega
  obtain ⟨_,_,g,hr,hf,_⟩ := critical_supremum_finite_attained hN hp
  exact ⟨g,(maxer_iff hN hp (offset N)).mpr ⟨hf,bounded_global hN hp hf hr⟩⟩

theorem entropy_nn {t : ℝ} {f : Profile N} (hp : 1 < p) (ch : Champion p t f) :
    0 ≤ entropy f := by
  change 0 ≤ ∫ x, ent (f x) ∂lebesgue N
  by_cases hi : Integrable (fun x => ent (f x)) (lebesgue N)
  · have hp' := zero_lt_one.trans hp
    have hm : 0 < 2/p := by positivity
    have hu : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
    have im : Integrable (fun x => |f x|^(2/p)) (lebesgue N) := by
      by_contra h
      exact one_ne_zero (ch.mass.symm.trans (integral_undef h))
    have i2 : Integrable (fun x => |f x|^2) (lebesgue N) := by
      by_contra h
      exact one_ne_zero (ch.unit.symm.trans (integral_undef h))
    have h := integral_mono_ae (i2.sub im) (hi.const_mul (2-2/p)) (by
      filter_upwards [ch.nn] with x hx
      change |f x|^2 - |f x|^(2/p) ≤ (2-2/p)*ent (f x)
      rw [abs_of_nonneg hx]
      rcases hx.eq_or_lt with hz|hz
      · simp [← hz,ent,Real.zero_rpow hm.ne']
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz (2/p-2))
      rw [Real.log_rpow hz] at hlog
      have he : f x ^ (2/p-2) * f x ^ 2 = f x ^ (2/p) := by
        rw [← Real.rpow_two,← Real.rpow_add hz,sub_add_cancel]
      have hmul := mul_le_mul_of_nonneg_right hlog (sq_nonneg (f x))
      rw [sub_mul (f x ^ (2/p-2)) 1,he] at hmul
      unfold ent
      linarith only [hmul])
    simp only [Pi.sub_apply,integral_sub i2 im,integral_const_mul] at h
    change massL2 f - localLq (2/p) f ≤ _ at h
    rw [ch.unit,ch.mass,sub_self] at h
    exact nonneg_of_mul_nonneg_right h hu
  · rw [integral_undef hi]

theorem value {t : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (_hu : p < 2) (ht : ∀ i, 0 ≤ t i)
    (tz : Tendsto t atTop (𝓝 0)) (ch : ∀ i, Champion p (t i) (f i))
    (hg : maxer (offset N) (2/p) g) :
    Tendsto (fun i => J (t i) (f i)) atTop (𝓝 (criticalForm g)) ∧
    Tendsto (fun i => criticalForm (f i)) atTop (𝓝 (criticalForm g)) := by
  have hN : 1 ≤ N := by omega
  obtain ⟨hm,G,ha,hG⟩ := (maxer_iff hN hp (offset N)).mp hg
  have base : Base p g := ⟨hm.1.nonnegative,hm.1.memLp_m,hm.1.memLp_two,hm.1.moment_two,hm.2.1⟩
  have height : Height g (max 1 (G 0)) := by
    refine ⟨le_max_left _ _,?_⟩
    filter_upwards [hG] with x hx
    exact hx.trans_le ((ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg x)) (norm_nonneg x)).trans (le_max_right _ _))
  have hi := (base.raw hp).bounded_ent hp height
  have lo (i : ℕ) : J (t i) g ≤ J (t i) (f i) := by
    rw [← base.objective_unit hm.1.moment_m]
    exact (ch i).win g (base.raw hp) (fun _ => hi)
  have mid (i : ℕ) : J (t i) (f i) ≤ criticalForm (f i) :=
    sub_le_self _ (mul_nonneg (ht i) (entropy_nn hp (ch i)))
  have up (i : ℕ) : criticalForm (f i) ≤ criticalForm g := by
    have c := ch i
    have h := hm.2.2 (f i) ⟨c.nn,c.lm,c.l2,c.mass,c.unit⟩
    simpa only [extendedEnergy,ite_eq_left c.near,ite_eq_left hm.2.1,WithBot.coe_le_coe] using h
  have l : Tendsto (fun i => J (t i) g) atTop (𝓝 (criticalForm g)) := by
    simpa only [J,zero_mul,sub_zero] using (tz.mul_const (entropy g)).const_sub (criticalForm g)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds lo
    (fun i => (mid i).trans (up i)), tendsto_of_tendsto_of_tendsto_of_le_of_le l
      tendsto_const_nhds (fun i => (lo i).trans (mid i)) up⟩

end TF52
