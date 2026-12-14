import Conjectures.Erdos.P838.TreeWalk

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {C : Setup} {X : State} {a : Trace} {B : Finset ℕ} {i : Pt}

lemma State.singleton (h : X.s = {i}) : X.μ i = 1 := by
  have hs := X.law.total
  simpa only [h,sum_singleton] using hs

lemma State.single_avg (h : X.s = {i}) (f : Pt → ℝ) : X.avg f = f i := by
  rw [avg,h,sum_singleton,singleton h,one_mul]

lemma Setup.budget_failure (C : Setup) :
    Random.mass C.p C.I (fun B => ¬ C.fits B) ≤ 1/8 := by
  let cap := C.step + 4*C.w
  have hp := C.sm.pos
  have he := C.sm.ep
  have hl := C.sm.scale
  have hb (r : ℕ) (_ : r ∈ C.I) : C.budget r ≤ cap := bandBudget_le C.d.step_pos.le r
  have ht : (∑ r ∈ C.I, C.budget r) ≤ C.q * cap := by
    refine (sum_le_sum hb).trans ?_
    rw [sum_const,nsmul_eq_mul,Setup.I,card_range]
  have hh := Random.selected_budget_tail_of_bounded C.sm.pos.le C.sm.prob
    (show 0 < C.p*C.η*C.L by positivity) C.sm.cap0 C.I C.budget
    (fun r _ => bandBudget_nonneg C.d.step_pos.le C.d.width_pos.le r) hb
    (le_refl (∑ r ∈ C.I, C.budget r))
  refine (Random.mass_mono C.sm.pos.le C.sm.prob (fun _ _ h => le_of_not_ge h)).trans
    (hh.trans (le_trans ?_ C.sm.budget))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht C.sm.cap0) C.sm.pos.le) (sq_nonneg _)

namespace Ready

lemma time_nonneg (a : Trace) (C : Setup) (X : State) :
    0 ≤ C.d.timePot C.m C.τ a.t X / C.T :=
  div_nonneg (C.d.timePot_nonneg _ C.sm.dense _ _) (Nat.cast_nonneg _)

lemma extra_nonneg (h : Ready C X a) : 0 ≤ 2/C.η * a.leftOver C X :=
  mul_nonneg (div_nonneg (by norm_num) C.sm.ep.le)
    (add_nonneg (C.d.extraPot_nonneg _ _ C.sm.tol.le X) (X.avg_nonneg h.bal))

lemma err_moment (h : Ready C X a) : C.coeff * a.moment C X ≤ a.err C X :=
  le_add_of_nonneg_left (add_nonneg (time_nonneg a C X) h.extra_nonneg)

lemma miss (h : Ready C X a) (ht : a.t = C.T) (hx : X.s.card ≠ 1) : 1 ≤ a.err C X := by
  have hh := C.d.timePot_ge C.m C.sm.dense a.t X
  rw [unfinished_spec,ite_eq_right hx,mul_one,ht] at hh
  have htime : 1 ≤ C.d.timePot C.m C.τ a.t X / C.T := by
    rw [ht,le_div_iff₀ (by exact_mod_cast C.sm.steps : (0:ℝ) < C.T),one_mul]
    exact hh
  exact le_trans htime ((le_add_of_nonneg_right h.extra_nonneg).trans
    (le_add_of_nonneg_right (mul_nonneg C.coeff_nonneg (a.moment_nonneg C X))))

lemma excess (_h : Ready C X a) (hx : X.s = {i}) (hb : C.η/2 < a.bal C X i) :
    1 ≤ a.err C X := by
  have hm : a.bal C X i ≤ a.leftOver C X := by
    rw [Trace.leftOver,State.single_avg hx]
    exact le_add_of_nonneg_left (C.d.extraPot_nonneg _ _ C.sm.tol.le _)
  have hh : 1 ≤ 2/C.η * a.leftOver C X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ C.sm.ep]
    linarith
  exact hh.trans ((le_add_of_nonneg_left (time_nonneg a C X)).trans
    (le_add_of_nonneg_right (mul_nonneg C.coeff_nonneg (a.moment_nonneg C X))))

lemma singleton_cost (h : Ready C X a) (hx : X.s = {i}) :
    (∑ r ∈ C.I, (a.z a.t r i)^2) ≤ 2 * a.moment C X := by
  have hi : i ∈ X.s := hx.symm ▸ mem_singleton_self i
  rw [Trace.moment,mul_sum]
  apply sum_le_sum
  intro r hr
  rw [State.single_avg hx]
  have hh := h.nonneg i hi r hr a.t le_rfl
  have hm : Real.exp (a.z a.t r i) ≤
      Real.exp (a.z a.t r i) * heightAt (C.rel r) X.s i :=
    le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_heightAt hi)
  linarith only [hh,hm,Real.quadratic_le_exp_of_nonneg hh]

lemma bad_trajectory (h : Ready C X a) (hx : X.s = {i}) :
    Random.mass C.p C.I (fun B => ¬a.ok C i B) ≤ C.coeff * a.moment C X := by
  have hi : i ∈ X.s := hx.symm ▸ mem_singleton_self i
  have hs : 0 < C.η/4 := div_pos C.sm.ep (by norm_num)
  have hh := Random.trajectory_deviation_le C.sm.pos C.sm.prob hs C.I a.t
    (fun k r => a.z k r i) (h.mono i hi) (h.nonneg i hi) (h.full hi)
  have hsub (B : Finset ℕ) (_ : B ∈ C.I.powerset) (hb : ¬a.ok C i B) :
      ∃ k ≤ a.t, 2 * (C.p*(C.η/4)) <
        |Random.selectedError C.p C.I (fun r => a.z k r i) B| := by
    unfold Trace.ok at hb
    push Not at hb
    exact hb
  refine (Random.mass_mono C.sm.pos.le C.sm.prob hsub).trans (hh.trans ?_)
  unfold Setup.coeff varianceCoeff
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hm := h.singleton_cost hx
  have hf := Nat.floor_le (div_nonneg C.sm.scale.le hs.le)
  have hp := C.sm.pos
  calc
    _ ≤ 2*(C.L / (C.η/4) + 1) * (C.p * (2 * a.moment C X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hf _) (by norm_num))
        (mul_le_mul_of_nonneg_left hm hp.le) (by positivity)
        (mul_nonneg (by norm_num) (add_nonneg (div_nonneg C.sm.scale.le hs.le) (by norm_num)))
    _ = _ := by ring

lemma end_factor (h : Ready C X a) (hx : X.s = {i}) (hb : a.bal C X i ≤ C.η/2)
    (hB : B ⊆ C.I) (hok : a.ok C i B) :
    C.unit ≤ a.ρ B (a.W B i) ∧ a.ρ B (a.W B i) ≤ 1 := by
  have hi : i ∈ X.s := hx.symm ▸ mem_singleton_self i
  have hh : |a.total B i - C.p * a.total C.I i| ≤ 2 * (C.p*(C.η/4)) := hok a.t le_rfl
  have h0 := h.bal i hi
  rw [Trace.bal,State.singleton hx,Real.log_one,add_zero] at hb h0
  have h1 := mul_le_mul_of_nonneg_left hb C.sm.pos.le
  have h2 := mul_nonneg C.sm.pos.le h0
  rw [h.factor _ hB _ hi,Setup.unit,Real.exp_le_exp,Real.exp_le_one_iff]
  constructor
  · linarith only [h1,(abs_le.mp hh).1]
  · linarith only [h2,(abs_le.mp hh).2,mul_pos C.sm.pos C.sm.ep]

lemma end_worth (h : Ready C X a) (hx : X.s = {i}) (hb : a.bal C X i ≤ C.η/2)
    (hB : B ⊆ C.I) (hok : a.ok C i B) (hf : C.fits B) :
    C.unit ≤ a.worthB C X B := by
  have hi : i ∈ X.s := hx.symm ▸ mem_singleton_self i
  have hd := h.screen B hB i hi hb hok
  have hfib : fiber X.s (a.W B) (a.W B i) = {i} := by
    ext j
    simp only [mem_fiber,hx,mem_singleton]
    exact ⟨fun hh => hh.1,fun he => ⟨he,congrArg _ he⟩⟩
  obtain ⟨hs,ht⟩ := h.end_factor hx hb hB hok
  rw [Trace.worthB,ite_eq_left hf,value,hx,image_singleton,sum_singleton,←hx,hfib]
  exact hs.trans (worth_single _ (State.singleton hx) (C.unit_pos.le.trans hs) ht hd)

lemma terminal (h : Ready C X a) (ht : a.t = C.T) : 7/8 * C.unit ≤ a.bound C X := by
  have hv := h.V_nonneg.trans h.adjusted_ge
  have hbad (he : 1 ≤ a.err C X) : 7/8 * C.unit ≤ a.bound C X := by
    exact (mul_le_of_le_one_left C.unit_pos.le (by norm_num : (7:ℝ)/8 ≤ 1)).trans
      ((le_mul_of_one_le_right C.unit_pos.le he).trans (le_add_of_nonneg_left hv))
  by_cases hh : X.s.card = 1
  · obtain ⟨i,hx⟩ := card_eq_one.mp hh
    by_cases hb : a.bal C X i ≤ C.η/2
    · have hcost (B : Finset ℕ) (hB : B ⊆ C.I) : C.unit ≤ a.worthB C X B +
          (if ¬C.fits B then C.unit else 0) + (if ¬a.ok C i B then C.unit else 0) := by
        have h0 := h.worthB_nonneg hB
        have hu := C.unit_pos
        by_cases hf : C.fits B <;> by_cases hok : a.ok C i B <;>
          simp only [hf,hok,not_true_eq_false,not_false_eq_true,ite_false,ite_true,add_zero]
        · exact h.end_worth hx hb hB hok hf
        all_goals linarith
      have hmean := Random.expect_le C.sm.pos.le C.sm.prob hcost
      rw [Random.expect_const,Random.expect_add,Random.expect_add] at hmean
      have hcond (E : Finset ℕ → Prop) :
          Random.expect C.p C.I (fun B => if ¬E B then C.unit else 0) =
          Random.mass C.p C.I (fun B => ¬E B) * C.unit := by
        simp only [Random.mass,Random.expect,sum_filter,mul_ite,mul_zero,sum_mul,ite_mul,zero_mul]
      rw [hcond C.fits,hcond (a.ok C i)] at hmean
      have hbudget := mul_le_mul_of_nonneg_right C.budget_failure C.unit_pos.le
      have herr := mul_le_mul_of_nonneg_right ((h.bad_trajectory hx).trans h.err_moment) C.unit_pos.le
      unfold Trace.bound
      have ha := h.adjusted_ge
      unfold Trace.V at ha
      linarith only [ha,hbudget,herr,hmean]
    exact hbad (h.excess hx (lt_of_not_ge hb))
  exact hbad (h.miss ht hh)

end Ready
end Erdos838.Tree
