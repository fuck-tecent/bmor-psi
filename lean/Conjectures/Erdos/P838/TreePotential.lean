import Conjectures.Erdos.P838.TreeEval
import Conjectures.Erdos.P838.BandProgress

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {C : Setup} {X : State} {a : Trace} {B : Finset ℕ}
    {Z : Sensor X} {r : ℕ} {A : Plan X} {F : Finset CutBit}

lemma State.avg_congr (X : State) {f g : Pt → ℝ} (h : ∀ i ∈ X.s, f i = g i) :
    X.avg f = X.avg g := sum_congr rfl fun _ hi => congrArg _ (h _ hi)

lemma State.avg_add (X : State) (f g : Pt → ℝ) :
    X.avg (fun i => f i + g i) = X.avg f + X.avg g := by simp only [avg,mul_add,sum_add_distrib]

lemma State.avg_sub (X : State) (f g : Pt → ℝ) :
    X.avg (fun i => f i - g i) = X.avg f - X.avg g := by simp only [avg,mul_sub,sum_sub_distrib]

lemma State.avg_nonneg (X : State) {f : Pt → ℝ} (h : ∀ i ∈ X.s, 0 ≤ f i) : 0 ≤ X.avg f :=
  sum_nonneg fun i hi => mul_nonneg (X.law.pos i hi).le (h i hi)

namespace Trace

def moment (a : Trace) (C : Setup) (X : State) :=
  ∑ r ∈ C.I, X.avg (fun i => Real.exp (a.z a.t r i) * heightAt (C.rel r) X.s i)

def leftOver (a : Trace) (C : Setup) (X : State) :=
  C.d.extraPot C.m C.τ C.κ X + X.avg (a.bal C X)

def err (a : Trace) (C : Setup) (X : State) :=
  C.d.timePot C.m C.τ a.t X / C.T + 2/C.η * a.leftOver C X + C.coeff * a.moment C X

def bound (a : Trace) (C : Setup) (X : State) := a.adjusted C X + C.unit * a.err C X

lemma moment_nonneg (a : Trace) (C : Setup) (X : State) : 0 ≤ a.moment C X :=
  sum_nonneg fun _ _ => X.avg_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (heightAt_nonneg _ _ _)

lemma moment_idle (a : Trace) (C : Setup) (Z : Sensor X) :
    Z.E (fun o => a.idle.moment C (Z.step o)) ≤ a.moment C X := by
  unfold moment
  rw [Z.E_sum]
  apply sum_le_sum
  intro r _
  simp only [idle,edit,Nat.not_succ_le_self,ite_false,add_zero]
  exact Z.heightAt_inactive _ _ (fun _ _ => Real.exp_nonneg _)

lemma moment_push (h : Ready C X a) (t : Trial C Z r A F) :
    Z.E (fun o => (a.push C A r F).moment C (Z.step o)) ≤ a.moment C X := by
  unfold moment
  rw [Z.E_sum]
  apply sum_le_sum
  intro s _
  by_cases he : s = r
  · subst s
    let w (i : Pt) := Real.exp (a.z a.t r i)
    have hw (i : Pt) (hi : i ∈ X.s) (j : Pt) (hj : j ∈ X.s) (he : C.rel r i j) :
        w i = w j := congrArg Real.exp (h.same r t.mem i hi j hj he)
    refine le_trans ?_ (Z.heightAt_active A (C.rel_symm r)
      (fun i hi j hj h => Or.inl (t.lift i hi j hj h)) t.shrink w
      (fun _ _ => Real.exp_nonneg _) hw)
    apply Z.E_mon
    intro o ho
    apply (Z.step o).avg_le
    intro i hi
    simp only [push,edit,Nat.not_succ_le_self,ite_false,ite_true,Plan.charge,w,←sub_eq_add_neg]
    rw [Real.exp_sub,Real.exp_log (A.positive (A.mem (Z.smaller o ho hi)))]
  · simp only [push,edit,Nat.not_succ_le_self,ite_false,he,add_zero]
    exact Z.heightAt_inactive _ _ (fun _ _ => Real.exp_nonneg _)

lemma left_idle {Z : Sensor X} (a : Trace)
    (he : Z.E (fun o => C.d.extraPot C.m C.τ C.κ (Z.step o)) +
      expectedGain Z ≤ C.d.extraPot C.m C.τ C.κ X) :
    Z.E (fun o => a.idle.leftOver C (Z.step o)) ≤ a.leftOver C X := by
  have heq (o : Event) :
      (Z.step o).avg (a.idle.bal C (Z.step o)) =
      (Z.step o).avg (a.bal C X) + (Z.step o).avg (posteriorGain X (Z.step o)) := by
    rw [←State.avg_add]
    apply State.avg_congr
    intro i _
    unfold bal posteriorGain
    rw [idle_total]
    ring
  have hgain : Z.E (fun o => (Z.step o).avg (posteriorGain X (Z.step o))) = expectedGain Z := rfl
  simp_rw [leftOver,Z.E_add,heq,Z.E_add,Z.E_avg,hgain]
  linarith only [he]

lemma left_push (a : Trace) (t : Trial C Z r A F)
    (he : Z.E (fun o => C.d.extraPot C.m C.τ C.κ (Z.step o)) +
      expectedGain Z - X.avg A.charge ≤ C.d.extraPot C.m C.τ C.κ X) :
    Z.E (fun o => (a.push C A r F).leftOver C (Z.step o)) ≤ a.leftOver C X := by
  have heq (o : Event) :
      (Z.step o).avg ((a.push C A r F).bal C (Z.step o)) =
      (Z.step o).avg (a.bal C X) + (Z.step o).avg (posteriorGain X (Z.step o)) -
        (Z.step o).avg A.charge := by
    rw [←State.avg_add,←State.avg_sub]
    apply State.avg_congr
    intro i _
    exact bal_eq (by rw [push_total,ite_eq_left t.mem]) _
  have hgain : Z.E (fun o => (Z.step o).avg (posteriorGain X (Z.step o))) = expectedGain Z := rfl
  simp_rw [leftOver,Z.E_add,heq,Z.E_sub,Z.E_add,Z.E_avg,hgain]
  linarith only [he]

lemma bound_le {b : Trace} (ht : b.t = a.t + 1)
    (htime : Z.E (fun o => C.d.timePot C.m C.τ (a.t+1) (Z.step o)) ≤ C.d.timePot C.m C.τ a.t X)
    (he : Z.E (fun o => b.leftOver C (Z.step o)) ≤ a.leftOver C X)
    (hm : Z.E (fun o => b.moment C (Z.step o)) ≤ a.moment C X)
    (hv : Z.E (fun o => b.adjusted C (Z.step o)) ≤ a.adjusted C X + C.loss) :
    Z.E (fun o => b.bound C (Z.step o)) ≤ a.bound C X + C.loss := by
  have hh : Z.E (fun o => b.err C (Z.step o)) ≤ a.err C X := by
    unfold err
    rw [ht,Z.E_add,Z.E_add,Z.E_scale,Z.E_scale,Z.E_div]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right htime (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) C.sm.ep.le)))
      (mul_le_mul_of_nonneg_left hm C.coeff_nonneg)
  unfold bound
  rw [Z.E_add,Z.E_scale,add_right_comm (a.adjusted C X)]
  exact add_le_add hv (mul_le_mul_of_nonneg_left hh C.unit_pos.le)

end Trace
end Erdos838.Tree
