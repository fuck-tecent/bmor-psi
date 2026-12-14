import Conjectures.NoThreeInLine.Density1505AllLargeN.Foundations

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- JointScan -/
namespace Radial1505
/-! A finite joint law for a history-dependent Bernoulli sweep. Each
terminal history records all skips, failures and successes in reverse order,
together with the conditional inclusion probability at each visit. -/

namespace Wavefront.JointScan

open Finset

abbrev Point := ℕ × ℕ
abbrev Chance := {p : ℝ // 0 ≤ p ∧ p ≤ 1}

inductive Decision where
  | skipped | failure | success
  deriving DecidableEq

structure Visit where
  point : Point
  chance : ℝ
  result : Decision

structure State (n : ℕ) where
  history : List Visit
  sites : Finset Point
  legal : Legal n sites

def initial (n : ℕ) : State n := ⟨[], ∅, by simp [Legal]⟩

/-- A rule may reconstruct any adaptive state from the ordered history.
`none` skips the trial, including after a global stop. -/
abbrev Rule (n : ℕ) := State n → Point → Option Chance

inductive Tree (A : Type) where
  | leaf (v : A)
  | trial (p : Chance) (failure success : Tree A)

namespace Tree

noncomputable def expect {A : Type} : Tree A → (A → ℝ) → ℝ
  | .leaf s, f => f s
  | .trial p l r, f => (1-p.val)*l.expect f + p.val*r.expect f

def support {A B : Type} [DecidableEq B] (f : A → B) : Tree A → Finset B
  | .leaf s => {f s}
  | .trial _ l r => l.support f ∪ r.support f

theorem expect_const {A : Type} (t : Tree A) (c : ℝ) : t.expect (fun _ => c) = c := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_nonneg {A : Type} (t : Tree A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ t.expect f := by
  induction t with
  | leaf s => exact h s
  | trial p l r hl hr =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) hl) (mul_nonneg p.property.1 hr)

theorem expect_add {A : Type} (t : Tree A) (f g : A → ℝ) :
    t.expect (fun a => f a + g a) = t.expect f + t.expect g := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_sum {A B : Type} (t : Tree A) (L : Finset B) (f : A → B → ℝ) :
    t.expect (fun a => ∑ i ∈ L, f a i) = ∑ i ∈ L, t.expect (fun a => f a i) := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr,Finset.mul_sum,Finset.sum_add_distrib]

theorem expect_scale {A : Type} (t : Tree A) (f : A → ℝ) (c : ℝ) :
    t.expect (fun a => f a*c) = t.expect f*c := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_congr_support {A B : Type} [DecidableEq B] (t : Tree A)
    (m : A → B) (f g : B → ℝ) (h : ∀ s ∈ t.support m, f s = g s) :
    t.expect (fun a => f (m a)) = t.expect (fun a => g (m a)) := by
  induction t with
  | leaf s => exact h _ (mem_singleton_self _)
  | trial p l r hl hr =>
    rw [expect, expect, hl (fun s hs => h s (mem_union_left _ hs)),
      hr (fun s hs => h s (mem_union_right _ hs))]

theorem support_forall {A B : Type} [DecidableEq B] (t : Tree A) (m : A → B)
    {P : B → Prop} (hp : ∀ a, P (m a)) : ∀ b ∈ t.support m, P b := by
  induction t with
  | leaf s => simpa [support] using hp s
  | trial p l r hl hr =>
    intro b hb
    rcases mem_union.mp hb with hh | hh
    · exact hl b hh
    · exact hr b hh

/-- Marginalizing the path law over repeated terminal configurations
preserves expectations of all functions of the configuration. -/
theorem push_sum {A B : Type} [DecidableEq B] (t : Tree A) (m : A → B) (g : B → ℝ) :
    (∑ b ∈ t.support m, t.expect (fun a => if m a = b then 1 else 0)*g b) =
      t.expect (fun a => g (m a)) := by
  calc
    _ = ∑ b ∈ t.support m, t.expect (fun a => (if m a = b then 1 else 0)*g b) :=
      sum_congr rfl fun b _ => (expect_scale t _ _).symm
    _ = t.expect (fun a => ∑ b ∈ t.support m, (if m a = b then 1 else 0)*g b) :=
      (expect_sum t _ _).symm
    _ = _ := by
      apply expect_congr_support t m (fun s => ∑ b ∈ t.support m,
        (if s = b then 1 else 0)*g b) g
      intro s hs
      simp [ite_mul, hs]

end Tree

/-- Blocks both illegal insertions and repeated attempts to insert a site. -/
noncomputable def scan {n : ℕ} (rule : Rule n) : List Point → State n → Tree (State n)
  | [], s => .leaf s
  | x :: tail, s => by
    classical
    let skip := scan rule tail {s with history := ⟨x,0,.skipped⟩ :: s.history}
    exact if h : x ∉ s.sites ∧ Legal n (insert x s.sites) then
      match rule s x with
      | none => skip
      | some p => .trial p
          (scan rule tail {s with history := ⟨x,p.val,.failure⟩ :: s.history})
          (scan rule tail ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,h.2⟩)
    else skip

noncomputable def boardLaw {n : ℕ} (rule : Rule n) (order : List Point) : BoardLaw n :=
  let t := scan rule order (initial n)
  let m := State.sites (n := n)
  {support := t.support m
   prob := fun b => t.expect (fun a => if m a = b then 1 else 0)
   nonneg := fun b _ => t.expect_nonneg (fun a => by split_ifs <;> norm_num)
   normalized := by simpa [Tree.expect_const] using t.push_sum m (fun _ => 1)
   legal := t.support_forall m State.legal}

theorem law_mean {n : ℕ} (rule : Rule n) (order : List Point) :
    (boardLaw rule order).mean = (scan rule order (initial n)).expect (fun s => (s.sites.card:ℝ)) :=
  Tree.push_sum _ _ _

def board (n : ℕ) : Finset Point := (range n) ×ˢ (range n)

/-- Integer squared distance of the midpoint from (1,1), in units of 1/(2n). -/
def radiusKey (n : ℕ) (x : Point) : ℕ :=
  (2*n - (2*x.1+1))^2 + (2*n - (2*x.2+1))^2

noncomputable def radialOrder (n : ℕ) : List Point :=
  (board n).toList.mergeSort (fun a b => decide (radiusKey n b ≤ radiusKey n a))

theorem radialOrder_nodup (n : ℕ) : (radialOrder n).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_radialOrder (n : ℕ) (x : Point) :
    x ∈ radialOrder n ↔ x.1 < n ∧ x.2 < n := by simp [radialOrder, board]

theorem radialOrder_sorted (n : ℕ) :
    (radialOrder n).Pairwise (fun a b => radiusKey n b ≤ radiusKey n a) := by
  have h := List.pairwise_mergeSort
    (le := fun (a b : Point) => decide (radiusKey n b ≤ radiusKey n a))
    (by
      intro a b c hab hbc
      simpa using le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    (by intro a b; simpa using le_total (radiusKey n b) (radiusKey n a))
    (board n).toList
  simpa [radialOrder] using h

noncomputable def marginal {n : ℕ} (L : BoardLaw n) (x : Point) : ℝ :=
  ∑ S ∈ L.support, L.prob S * (if x ∈ S then 1 else 0)

theorem marginal_as_expect {n : ℕ} (rule : Rule n) (order : List Point) (x : Point) :
    marginal (boardLaw rule order) x =
      (scan rule order (initial n)).expect (fun s => if x ∈ s.sites then 1 else 0) :=
  Tree.push_sum _ _ _

theorem sum_marginals {n : ℕ} (L : BoardLaw n) :
    ∑ x ∈ board n, marginal L x = L.mean := by
  unfold marginal BoardLaw.mean
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [← mul_sum]
  congr 1
  have hs : S ⊆ board n := fun x hx => by simpa [board] using (L.legal S hS).1 x hx
  simp [Finset.inter_eq_right.mpr hs]

noncomputable def deficit (target : Point → ℝ) (history : List Visit) : ℝ :=
  (history.map (fun v => target v.point - v.chance)).sum

/-- Exact compensator identity. A skipped point contributes its entire
target mass to the deficit and each other point contributes its target
minus its actual conditional probability of acceptance. -/
theorem scan_balance {n : ℕ} (rule : Rule n) (target : Point → ℝ)
    (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => (o.sites.card:ℝ) + deficit target o.history) =
      (s.sites.card:ℝ) + deficit target s.history + (order.map target).sum := by
  classical
  induction order generalizing s with
  | nil => simp [scan,Tree.expect]
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [deficit]; ring
      | some p =>
        simp only [Tree.expect]
        rw [ih, ih]
        simp only [card_insert_of_notMem h.1, Nat.cast_add, Nat.cast_one,
          deficit, List.map_cons, List.sum_cons]
        ring
    · rw [dite_eq_right h]
      rw [ih]; simp [deficit]; ring

theorem mean_deficit {n : ℕ} (rule : Rule n) (target : Point → ℝ) (order : List Point) :
    (order.map target).sum - (boardLaw rule order).mean =
      (scan rule order (initial n)).expect (fun o => deficit target o.history) := by
  have h := scan_balance rule target order (initial n)
  rw [Tree.expect_add] at h
  rw [law_mean]
  simp only [initial, card_empty, Nat.cast_zero, deficit, List.map_nil, List.sum_nil, add_zero,
    zero_add] at h ⊢
  linarith

end Wavefront.JointScan
end Radial1505

/- JointScanStopping -/
namespace Radial1505
/-! Stopped compensation on the actual finite Bernoulli histories. -/

namespace Wavefront.JointScan

open Finset

noncomputable def probabilityRule {n : ℕ} (active : State n → Point → Prop)
    (mass : Point → ℝ) (weight : State n → Point → ℝ) : Rule n := by
  classical
  exact fun s x => if h : active s x ∧ 0 ≤ mass x * weight s x ∧ mass x * weight s x ≤ 1 then
    some ⟨mass x * weight s x,h.2⟩ else none

theorem probabilityRule_active {n : ℕ} (active : State n → Point → Prop)
    (mass : Point → ℝ) (weight : State n → Point → ℝ) (s : State n) (x : Point)
    (ha : active s x) (h : 0 ≤ mass x * weight s x ∧ mass x * weight s x ≤ 1) :
    probabilityRule active mass weight s x = some ⟨mass x * weight s x,h⟩ := by
  simp [probabilityRule,ha,h]

theorem Tree.expect_sub {A : Type} (t : Tree A) (f g : A → ℝ) :
    t.expect (fun a => f a - g a) = t.expect f - t.expect g := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [Tree.expect,hl,hr]; ring

/-- Sum of conditional inclusion chances recorded at one site.
For a sweep without repetitions this consists of exactly one term. -/
noncomputable def chances (v : Point) (history : List Visit) : ℝ :=
  (history.map (fun h => if v = h.point then h.chance else 0)).sum

theorem site_balance {n : ℕ} (rule : Rule n) (v : Point) (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => (if v ∈ o.sites then (1:ℝ) else 0) -
        chances v o.history) =
      (if v ∈ s.sites then (1:ℝ) else 0) - chances v s.history := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [chances]
      | some p =>
        simp only [Tree.expect]
        rw [ih,ih]
        by_cases hv : v = x
        · subst v; simp [h.1,chances]; ring
        · simp [hv,chances]; ring
    · rw [dite_eq_right h,ih]; simp [chances]

theorem marginal_as_chances {n : ℕ} (rule : Rule n) (order : List Point) (v : Point) :
    marginal (boardLaw rule order) v =
      (scan rule order (initial n)).expect (fun o => chances v o.history) := by
  have h := site_balance rule v order (initial n)
  rw [Tree.expect_sub] at h
  simpa [marginal_as_expect, initial, chances, sub_eq_zero] using h

abbrev Coeff := List Visit → Point → ℝ

/-- Product of the paper's conditional-mean-one factors. The coefficient uses
only the history strictly before the current trial. Taking coefficient zero
after a stopping time freezes the weight exactly at the time of stopping. -/
noncomputable def stoppedWeight (a : Coeff) : List Visit → ℝ
  | [] => 1
  | v :: past => stoppedWeight a past * match v.result with
    | .skipped => 1
    | .failure => 1 / (1 - a past v.point * v.chance)
    | .success => (1 - a past v.point) / (1 - a past v.point * v.chance)

theorem stoppedWeight_freeze (a : Coeff) (v : Visit) (past : List Visit)
    (h : a past v.point = 0) : stoppedWeight a (v :: past) = stoppedWeight a past := by
  cases he : v.result <;> simp [stoppedWeight,he,h]

theorem denom_ne_zero {n : ℕ} (rule : Rule n) (a : Coeff)
    (ha : ∀ s x, a s x ≤ 1) (hp : ∀ s x p, rule s x = some p → p.val < 1)
    (s : State n) (x : Point) (p : Chance) (hg : rule s x = some p) :
    1 - a s.history x * p.val ≠ 0 := by
  have h := mul_le_mul_of_nonneg_right (ha s.history x) p.property.1
  have h' := hp s x p hg
  linarith

theorem stoppedWeight_mean {n : ℕ} (rule : Rule n) (a : Coeff)
    (hd : ∀ s x p, rule s x = some p → 1 - a s.history x * p.val ≠ 0)
    (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => stoppedWeight a o.history) = stoppedWeight a s.history := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [stoppedWeight]
      | some p =>
        simp only [Tree.expect]
        rw [ih,ih]
        simp only [stoppedWeight]
        simp only [← mul_div_assoc, ← add_div]
        rw [div_eq_iff (hd s x p hr)]
        ring
    · rw [dite_eq_right h,ih]; simp [stoppedWeight]

/-- The loss at v is the mean of its saved mass minus its actual chance.
On a path where v is tried at chance mass[v] times its frozen weight, the
integrand vanishes. A skipped site has zero actual chance. -/
theorem site_loss {n : ℕ} (rule : Rule n) (a : Coeff)
    (hd : ∀ s x p, rule s x = some p → 1 - a s.history x * p.val ≠ 0)
    (mass : Point → ℝ) (order : List Point) (v : Point) :
    mass v - marginal (boardLaw rule order) v =
      (scan rule order (initial n)).expect
        (fun o => stoppedWeight a o.history * mass v - chances v o.history) := by
  rw [Tree.expect_sub,Tree.expect_scale,stoppedWeight_mean rule a hd,
    marginal_as_chances]
  simp [initial,stoppedWeight]

/-- Summing the stopped losses over the entire board gives exactly the
expected shortfall in cardinality. Each site's stopping rule may be different. -/
theorem board_loss {n : ℕ} (rule : Rule n) (a : Point → Coeff)
    (hd : ∀ v s x p, rule s x = some p → 1 - a v s.history x * p.val ≠ 0)
    (mass : Point → ℝ) (order : List Point) :
    (∑ v ∈ board n, mass v) - (boardLaw rule order).mean =
      (scan rule order (initial n)).expect (fun o =>
        ∑ v ∈ board n, (stoppedWeight (a v) o.history * mass v - chances v o.history)) := by
  rw [← sum_marginals, ← Finset.sum_sub_distrib, Tree.expect_sum]
  exact Finset.sum_congr rfl fun v _ => site_loss rule (a v) (hd v) mass order v

end Wavefront.JointScan
end Radial1505

/- JointScanRetirement -/
namespace Radial1505
/-! The exact saved-mass identity for the rule p[v] = m[v] W[v]. -/

namespace Wavefront.JointScan

open Finset

def tried (v : Point) : List Visit → Bool
  | [] => false
  | e :: past => (decide (v = e.point) && decide (e.result ≠ .skipped)) || tried v past

/-- Every target is frozen at its own trial and forever after that trial.
Any earlier retirement or cancellation can also be encoded by zero raw coefficient. -/
noncomputable def untilTrial (raw : Point → Coeff) (v : Point) : Coeff := fun past x =>
  if x = v ∨ tried v past = true then 0 else raw v past x

noncomputable def compensatedRule {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) : Rule n :=
  probabilityRule (fun s x => active s x ∧ tried x s.history = false) m
    (fun s x => stoppedWeight (untilTrial raw x) s.history)

theorem compensatedRule_some {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) {s : State n} {x : Point} {p : Chance}
    (h : compensatedRule active m raw s x = some p) :
    tried x s.history = false ∧ p.val = stoppedWeight (untilTrial raw x) s.history * m x := by
  classical
  unfold compensatedRule probabilityRule at h
  split at h
  next h' =>
    have hp := Option.some.inj h
    exact ⟨h'.1.2, by rw [← hp]; exact mul_comm _ _⟩
  next => contradiction

private def Recorded (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (past : List Visit) : Prop :=
  chances v past = if tried v past then stoppedWeight (untilTrial raw v) past * m v else 0

private theorem record_skip (m : Point → ℝ) (raw : Point → Coeff) (v x : Point) (past : List Visit)
    (h : Recorded m raw v past) : Recorded m raw v (⟨x,0,.skipped⟩ :: past) := by
  simpa [Recorded,chances,tried,stoppedWeight] using h

private theorem record_trial (m : Point → ℝ) (raw : Point → Coeff) (v x : Point) (past : List Visit)
    (p : ℝ) (d : Decision) (hd : d ≠ .skipped)
    (hx : tried x past = false) (hp : p = stoppedWeight (untilTrial raw x) past * m x)
    (h : Recorded m raw v past) : Recorded m raw v (⟨x,p,d⟩ :: past) := by
  unfold Recorded at h ⊢
  by_cases hv : v = x
  · subst x
    have hf := stoppedWeight_freeze (untilTrial raw v) ⟨v,p,d⟩ past (by simp [untilTrial])
    simp [hx] at h
    simp only [chances, List.map_cons,List.sum_cons,tried,decide_true,
      decide_eq_true hd,Bool.true_and,Bool.true_or, hf, ite_true]
    change p + chances v past = _
    rw [h,add_zero,hp]
  · change (if v = x then p else 0) + chances v past = _
    rw [ite_eq_right hv,zero_add,h]
    by_cases ht : tried v past = true
    · have hf := stoppedWeight_freeze (untilTrial raw v) ⟨x,p,d⟩ past (by simp [untilTrial,ht])
      simp [tried,hv,ht,hf]
    · simp [tried,hv,ht]

private theorem scan_recorded {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (order : List Point) (s : State n)
    (hs : Recorded m raw v s.history) :
    (scan (compensatedRule active m raw) order s).expect (fun o => chances v o.history) =
    (scan (compensatedRule active m raw) order s).expect (fun o =>
      if tried v o.history then stoppedWeight (untilTrial raw v) o.history * m v else 0) := by
  classical
  induction order generalizing s with
  | nil => exact hs
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : compensatedRule active m raw s x with
      | none => exact ih _ (record_skip _ _ _ _ _ hs)
      | some p =>
        have hh := compensatedRule_some active m raw hr
        simp only [Tree.expect]
        rw [ih _ (record_trial m raw v x _ p.val .failure (by decide) hh.1 hh.2 hs),
          ih _ (record_trial m raw v x _ p.val .success (by decide) hh.1 hh.2 hs)]
    · rw [dite_eq_right h]
      exact ih _ (record_skip _ _ _ _ _ hs)

theorem compensated_marginal {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (order : List Point) :
    marginal (boardLaw (compensatedRule active m raw) order) v =
      (scan (compensatedRule active m raw) order (initial n)).expect (fun o =>
        if tried v o.history then stoppedWeight (untilTrial raw v) o.history * m v else 0) := by
  rw [marginal_as_chances]
  exact scan_recorded _ _ _ _ _ _ (by simp [Recorded,initial,chances,tried])

/-- The expected size shortfall equals the expected sum of the saved
weights at precisely the sites whose trial was skipped. The probability,
frozen weights, success indicators and skip events all live on one joint tree. -/
theorem compensated_retirement_loss {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (order : List Point)
    (hd : ∀ v s x p, compensatedRule active m raw s x = some p →
      1 - untilTrial raw v s.history x * p.val ≠ 0) :
    (∑ v ∈ board n, m v) - (boardLaw (compensatedRule active m raw) order).mean =
      (scan (compensatedRule active m raw) order (initial n)).expect (fun o =>
        ∑ v ∈ board n, if tried v o.history then 0 else
          stoppedWeight (untilTrial raw v) o.history * m v) := by
  rw [← sum_marginals, ← Finset.sum_sub_distrib, Tree.expect_sum]
  apply sum_congr rfl
  intro v _
  let t := scan (compensatedRule active m raw) order (initial n)
  let f := fun o : State n => stoppedWeight (untilTrial raw v) o.history * m v
  have hmean : t.expect f = m v := by
    dsimp only [t,f]
    rw [Tree.expect_scale, stoppedWeight_mean _ _ (hd v)]
    simp [initial,stoppedWeight]
  rw [compensated_marginal]
  nth_rw 1 [← hmean]
  change t.expect f - t.expect (fun o => if tried v o.history then f o else 0) =
    t.expect (fun o => if tried v o.history then 0 else f o)
  rw [← Tree.expect_sub]
  congr 1
  funext o
  by_cases hh : tried v o.history = true <;> simp [hh]

end Wavefront.JointScan
end Radial1505

/- JointScanPath -/
namespace Radial1505
namespace Wavefront.JointScan

open Finset

inductive Step {n : ℕ} (rule : Rule n) (x : Point) (s : State n) : State n → Prop where
  | skip (h : ¬(x ∉ s.sites ∧ Legal n (insert x s.sites)) ∨ rule s x = none) :
    Step rule x s {s with history := ⟨x,0,.skipped⟩ :: s.history}
  | failure (p : Chance) (h : rule s x = some p) :
    Step rule x s {s with history := ⟨x,p.val,.failure⟩ :: s.history}
  | success (p : Chance) (h : rule s x = some p) (h' : Legal n (insert x s.sites)) :
    Step rule x s ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,h'⟩

inductive Path {n : ℕ} (rule : Rule n) : List Point → State n → State n → Prop where
  | nil (s : State n) : Path rule [] s s
  | cons {x : Point} {tail : List Point} {s s' o : State n} :
    Step rule x s s' → Path rule tail s' o → Path rule (x::tail) s o

theorem path_of_support {n : ℕ} (rule : Rule n) (order : List Point) (s o : State n)
    [DecidableEq (State n)] (ho : o ∈ (scan rule order s).support id) : Path rule order s o := by
  classical
  induction order generalizing s with
  | nil =>
    simpa [scan,Tree.support] using (show o = s → Path rule [] s o from fun h =>
      h ▸ Path.nil o) (by simpa [scan,Tree.support] using ho)
  | cons x tail ih =>
    rw [scan] at ho
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h] at ho
      cases hr : rule s x with
      | none =>
        rw [hr] at ho
        exact .cons (.skip (Or.inr hr)) (ih _ ho)
      | some p =>
        rw [hr] at ho
        rcases mem_union.mp ho with hf | hs
        · exact .cons (.failure p hr) (ih _ hf)
        · exact .cons (.success p hr h.2) (ih _ hs)
    · rw [dite_eq_right h] at ho
      exact .cons (.skip (Or.inl h)) (ih _ ho)

theorem Step.history_points {n : ℕ} {rule : Rule n} {x : Point} {s o : State n}
    (h : Step rule x s o) :
    o.history.map Visit.point = x :: s.history.map Visit.point := by cases h <;> rfl

theorem Path.history_points {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (h : Path rule order s o) :
    o.history.map Visit.point = order.reverse ++ s.history.map Visit.point := by
  induction h with
  | nil => simp
  | cons hs _ ih => rw [ih,hs.history_points]; simp

theorem Path.invariant {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (h : Path rule order s o) {P : State n → Prop} (hs : P s)
    (step : ∀ x S S', Step rule x S S' → P S → P S') : P o := by
  induction h with
  | nil => exact hs
  | cons he _ ih => exact ih (step _ _ _ he hs)

end Wavefront.JointScan
end Radial1505

/- JointScanGeometry -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset

def col (a b c : Point) : Prop :=
  ((b.1 : ℤ)-a.1)*((c.2 : ℤ)-a.2) = ((b.2 : ℤ)-a.2)*((c.1 : ℤ)-a.1)

theorem col_swap {a b c : Point} (h : col a b c) : col a c b := by
  unfold col at *
  linear_combination -h

theorem col_cycle {a b c : Point} (h : col a b c) : col b c a := by
  unfold col at *
  linear_combination h

def selected : List Visit → Finset Point
  | [] => ∅
  | e :: past => if e.result = .success then insert e.point (selected past) else selected past

theorem tried_of_mem_selected {v : Point} {past : List Visit} (h : v ∈ selected past) :
    tried v past = true := by
  induction past with
  | nil => simp [selected] at h
  | cons e past ih =>
    by_cases he : e.result = .success
    · simp [selected,he] at h
      rcases h with rfl | h
      · simp [tried,he]
      · simp [tried,ih h]
    · simp [selected,he] at h
      simp [tried,ih h]

def blocks (S : Finset Point) (v : Point) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ col v a b

theorem legal_insert {n : ℕ} {S : Finset Point} {v : Point} (hs : Legal n S)
    (hv : v.1 < n ∧ v.2 < n) (hb : ¬blocks S v) : Legal n (insert v S) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hv
    · exact hs.1 _ ha
  · intro a ha b hb' c hc hab hac hbc he
    change col a b c at he
    by_cases h₁ : a = v
    · subst v
      exact hb ⟨b,(mem_insert.mp hb').resolve_left hab.symm,c,
        (mem_insert.mp hc).resolve_left hac.symm,hbc,he⟩
    have haS := (mem_insert.mp ha).resolve_left h₁
    by_cases h₂ : b = v
    · subst v
      exact hb ⟨c,(mem_insert.mp hc).resolve_left hbc.symm,a,haS,hac.symm,col_cycle he⟩
    have hbS := (mem_insert.mp hb').resolve_left h₂
    by_cases h₃ : c = v
    · subst v
      exact hb ⟨a,haS,b,hbS,hab,col_cycle (col_cycle he)⟩
    exact hs.2 _ haS _ hbS _ ((mem_insert.mp hc).resolve_left h₃) hab hac hbc he

def lineHeight (a b : Point) : ℕ :=
  let dx := ((a.1 : ℤ)-b.1).natAbs
  let dy := ((a.2 : ℤ)-b.2).natAbs
  max dx dy / dx.gcd dy

noncomputable def occupied (v x : Point) (past : List Visit) : Prop :=
  ∃ y ∈ selected past, col v x y

/-- Equation (3) uses one occupied earlier site on the join, or half
protection on an empty short line, or zero on an empty long line. -/
noncomputable def geom (H : ℕ) (v : Point) (past : List Visit) (x : Point) : ℝ := by
  classical
  exact if occupied v x past then 1 else if lineHeight v x ≤ H then 1/2 else 0

theorem geom_range (H : ℕ) (v : Point) (past : List Visit) (x : Point) :
    geom H v past x = 0 ∨ geom H v past x = 1/2 ∨ geom H v past x = 1 := by
  unfold geom
  split_ifs <;> simp

theorem geom_bounds (H : ℕ) (v : Point) (past : List Visit) (x : Point) :
    0 ≤ geom H v past x ∧ geom H v past x ≤ 1 := by
  rcases geom_range H v past x with h|h|h <;> rw [h] <;> norm_num

theorem occupied_of_new_block {v x : Point} {past : List Visit}
    (hi : blocks (insert x (selected past)) v) (hp : ¬blocks (selected past) v) :
    occupied v x past := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := hi
  by_cases ha' : a = x
  · subst x
    exact ⟨b,(mem_insert.mp hb).resolve_left hab.symm,he⟩
  have haS := (mem_insert.mp ha).resolve_left ha'
  by_cases hb' : b = x
  · subst x
    exact ⟨a,haS,col_swap he⟩
  exact (hp ⟨_,haS,_,(mem_insert.mp hb).resolve_left hb',hab,he⟩).elim

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanLedger -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

inductive Phase where
  | live | dead | retired | cancelled | finished
  deriving DecidableEq

structure Account where
  phase : Phase
  weight : ℝ

structure Policy where
  H : ℕ
  limit : ℝ
  cancel : List Visit → Bool

noncomputable def factor (b : ℝ) (e : Visit) : ℝ :=
  match e.result with
  | .skipped => 1
  | .failure => 1 / (1 - b*e.chance)
  | .success => (1-b) / (1 - b*e.chance)

theorem factor_zero (e : Visit) : factor 0 e = 1 := by cases h : e.result <;> simp [factor,h]

noncomputable def coef (P : Policy) (v : Point) (past : List Visit) (x : Point) (q : Phase) : ℝ :=
  if x = v ∨ tried v past = true then 0 else if q = .live then geom P.H v past x else 0

theorem coef_bounds (P : Policy) (v : Point) (past : List Visit) (x : Point) (q : Phase) :
    0 ≤ coef P v past x q ∧ coef P v past x q ≤ 1 := by
  unfold coef
  split_ifs <;> first | exact geom_bounds _ _ _ _ | norm_num

noncomputable def nextPhase (P : Policy) (v : Point) (e : Visit) (past : List Visit)
    (q : Phase) (w : ℝ) : Phase :=
  if q ≠ .live then q
  else if e.point = v ∧ e.result ≠ .skipped then .finished
  else if w = 0 then .dead
  else if P.limit ≤ w then .retired
  else if P.cancel (e :: past) then .cancelled else .live

noncomputable def ledger (P : Policy) (v : Point) : List Visit → Account
  | [] => ⟨.live,1⟩
  | e :: past =>
    let prev := ledger P v past
    let w := prev.weight * factor (coef P v past e.point prev.phase) e
    ⟨nextPhase P v e past prev.phase w,w⟩

noncomputable def raw (P : Policy) (v : Point) : Coeff := fun past x =>
  if (ledger P v past).phase = .live then geom P.H v past x else 0

theorem coef_eq (P : Policy) (v x : Point) (past : List Visit) :
    untilTrial (raw P) v past x = coef P v past x (ledger P v past).phase := rfl

theorem weight_eq (P : Policy) (v : Point) (past : List Visit) :
    stoppedWeight (untilTrial (raw P) v) past = (ledger P v past).weight := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    rw [stoppedWeight,ih]
    rfl

def valid (past : List Visit) : Prop := ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1

theorem valid_cons (e : Visit) (past : List Visit) :
    valid (e::past) ↔ (0 ≤ e.chance ∧ e.chance ≤ 1) ∧ valid past := by simp [valid]

theorem weight_nonneg (P : Policy) (v : Point) (past : List Visit) (hv : valid past) :
    0 ≤ (ledger P v past).weight := by
  induction past with
  | nil => exact zero_le_one
  | cons e past ih =>
    obtain ⟨he,hp⟩ := (valid_cons _ _).mp hv
    have hb := coef_bounds P v past e.point (ledger P v past).phase
    have hd := sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_right hb.2 he.1)
      ((one_mul _).trans_le he.2))
    apply mul_nonneg (ih hp)
    cases h : e.result with
    | skipped => simp [factor,h]
    | failure => exact (show 0 ≤ factor _ e from by
        simpa only [factor,h] using (div_nonneg (zero_le_one : (0:ℝ) ≤ 1) hd))
    | success => simpa only [factor,h] using (div_nonneg (sub_nonneg.mpr hb.2) hd)

theorem live_step {P : Policy} {v : Point} {e : Visit} {past : List Visit}
    (h : (ledger P v (e::past)).phase = .live) :
    (ledger P v past).phase = .live ∧ (ledger P v (e::past)).weight ≠ 0 ∧
      (ledger P v (e::past)).weight < P.limit := by
  change nextPhase _ _ _ _ _ _ = _ at h
  unfold nextPhase at h
  split_ifs at h <;> simp_all [ledger]

theorem live_bounds {P : Policy} (hK : 1 < P.limit) {v : Point} {past : List Visit}
    (h : (ledger P v past).phase = .live) :
    (ledger P v past).weight < P.limit := by
  cases past with
  | nil => exact hK
  | cons e past => exact (live_step h).2.2

theorem live_unblocked (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .live) (ht : tried v past = false) :
    ¬blocks (selected past) v := by
  induction past with
  | nil => simp [blocks,selected]
  | cons e past ih =>
    have hh := live_step h
    have hfalse : tried v past = false := by simpa [tried] using (Bool.or_eq_false_iff.mp ht).2
    have hu := ih hh.1 hfalse
    by_cases hs : e.result = .success
    · have hne : e.point ≠ v := by
        intro he; simp [tried,hs,he] at ht
      rw [selected,ite_eq_left hs]
      intro hb
      have hoc := occupied_of_new_block hb hu
      apply hh.2.1
      simp [ledger,coef,hne,hfalse,hh.1,geom,hoc,factor,hs]
    · simpa [selected,hs] using hu

theorem dead_zero (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .dead) : (ledger P v past).weight = 0 := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simp [ledger,ih h]
    · assumption

theorem finished_tried (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .finished) : tried v past = true := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simp [tried,ih h]
    · rename_i hown
      simp [tried,hown.1,hown.2]

theorem saturation (P : Policy) (v : Point) (past : List Visit)
    (hb : blocks (selected past) v) (ht : tried v past = false) :
    (ledger P v past).weight = 0 ∨ (ledger P v past).phase = .retired ∨
      (ledger P v past).phase = .cancelled := by
  cases h : (ledger P v past).phase with
  | live => exact (live_unblocked P v past h ht hb).elim
  | dead => exact Or.inl (dead_zero P v past h)
  | retired | cancelled => simp
  | finished => simp [finished_tried P v past h] at ht

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanMixed -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open Wavefront.Sweep (factor)

def Good (past : List Visit) : Prop :=
  ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1 / 2

theorem good_cons {past : List Visit} (hg : Good past) (e : Visit)
    (he : 0 ≤ e.chance ∧ e.chance ≤ 1 / 2) : Good (e :: past) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact he
  · exact hg _ hf

abbrev Fee := List Visit → Point → ℝ → ℝ

noncomputable def total (fee : Fee) : List Visit → ℝ
  | [] => 0
  | v :: past => total fee past + if v.result = .skipped then 0 else fee past v.point v.chance

/-- Discount by the fees incurred on this history, charging a trial before
its outcome is revealed. All future costs may depend on the actual outcome. -/
theorem discounted_scan {n : ℕ} (rule : Rule n) (Y : List Visit → ℝ) (fee : Fee)
    (hp : ∀ s x p, rule s x = some p → p.val ≤ 1/2)
    (hskip : ∀ h x, Good h → Y (⟨x,0,.skipped⟩ :: h) ≤ Y h)
    (hstep : ∀ (s : State n) x p, Good s.history → rule s x = some p →
      (1-p.val)*Y (⟨x,p.val,.failure⟩ :: s.history) +
        p.val*Y (⟨x,p.val,.success⟩ :: s.history) ≤
          Y s.history * Real.exp (fee s.history x p.val))
    (order : List Point) (s : State n) (hs : Good s.history) :
    (scan rule order s).expect (fun o => Y o.history * Real.exp (- total fee o.history)) ≤
      Y s.history * Real.exp (-total fee s.history) := by
  classical
  induction order generalizing s with
  | nil => exact le_rfl
  | cons x tail ih =>
    have hk := (ih {s with history := ⟨x,0,.skipped⟩ :: s.history}
      (good_cons hs _ (by norm_num))).trans
      (show Y (⟨x,0,.skipped⟩ :: s.history) * Real.exp (-total fee (⟨x,0,.skipped⟩ :: s.history))
          ≤ Y s.history * Real.exp (-total fee s.history) by
        simpa [total] using mul_le_mul_of_nonneg_right (hskip _ x hs) (Real.exp_pos _).le)
    rw [scan]
    split
    next hx =>
      cases hr : rule s x with
      | none => exact hk
      | some p =>
        have hg (d : Decision) := good_cons hs (⟨x,p.val,d⟩ : Visit) ⟨p.property.1,hp s x p hr⟩
        have h0 := ih {s with history := ⟨x,p.val,.failure⟩ :: s.history} (hg .failure)
        have h1 := ih ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,hx.2⟩ (hg .success)
        refine (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr p.property.2))
          (mul_le_mul_of_nonneg_left h1 p.property.1)).trans ?_
        simp only [total,reduceCtorEq,ite_false]
        rw [← mul_assoc, ← mul_assoc, ← add_mul]
        apply (mul_le_mul_of_nonneg_right (hstep s x p hs hr) (Real.exp_pos _).le).trans_eq
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    next => exact hk

theorem expect_mono_support {A : Type} [DecidableEq A] (T : Tree A) {f g : A → ℝ}
    (h : ∀ o ∈ T.support id, f o ≤ g o) : T.expect f ≤ T.expect g := by
  induction T with
  | leaf s => exact h s (mem_singleton_self _)
  | trial p l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl fun o ho => h o (mem_union_left _ ho))
      (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hr fun o ho => h o (mem_union_right _ ho)) p.property.1)

theorem good_leaves {n : ℕ} (rule : Rule n)
    (hp : ∀ s x p, rule s x = some p → p.val ≤ 1/2)
    [DecidableEq (State n)] (order : List Point) (s : State n) (hs : Good s.history) :
    ∀ o ∈ (scan rule order s).support id,
      Good o.history := by
  classical
  induction order generalizing s with
  | nil => simpa [scan, Tree.support] using hs
  | cons x tail ih =>
    rw [scan]
    split
    next hx =>
      cases hr : rule s x with
      | none => exact ih _ (good_cons hs _ (by norm_num))
      | some p =>
        intro o ho
        rcases mem_union.mp ho with ho|ho
        · exact ih _ (good_cons hs _ ⟨p.property.1,hp s x p hr⟩) o ho
        · exact ih _ (good_cons hs _ ⟨p.property.1,hp s x p hr⟩) o ho
    next => exact ih _ (good_cons hs _ (by norm_num))

noncomputable def observable (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i : Point) (h : List Visit) : ℝ :=
  if i ∈ take ∧ tried i h = true then
    if i ∈ Paper.selected h then 1/m i else 0
  else stoppedWeight (untilTrial a i) h

noncomputable def value (S take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (h : List Visit) : ℝ := ∏ i ∈ S, observable take m a i h

theorem until_bounds {a : Point → Coeff}
    (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1) (i x : Point) (h : List Visit) :
    0 ≤ untilTrial a i h x ∧ untilTrial a i h x ≤ 1 := by
  unfold untilTrial
  split
  · norm_num
  · exact ha _ _ _

theorem factor_bounds {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ factor p c 0 ∧ 0 ≤ factor p c 1 ∧ factor p c 1 ≤ 1 := by
  have hd : 0 < 1 - c*p := by nlinarith [mul_le_mul_of_nonneg_right hc.2 hp]
  refine ⟨div_nonneg (by simp) hd.le,div_nonneg (by simpa using sub_nonneg.mpr hc.2) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hc.1 (show 0 ≤ 1-p by linarith)]

theorem weight_nonneg {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (i : Point) (h : List Visit) (hg : Good h) : 0 ≤ stoppedWeight (untilTrial a i) h := by
  induction h with
  | nil => exact zero_le_one
  | cons e h ih =>
    have he := hg e (List.mem_cons_self ..)
    have hf := factor_bounds he.1 he.2 (until_bounds ha i e.point h)
    apply mul_nonneg (ih fun f hf => hg f (List.mem_cons_of_mem _ hf))
    cases hd : e.result
    · exact zero_le_one
    · simpa [factor] using hf.1
    · simpa [factor] using hf.2.1

theorem obs_nonneg (take : Finset Point) {m : Point → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (i : Point) (h : List Visit) (hg : Good h) : 0 ≤ observable take m a i h := by
  simp only [observable]
  split
  · split
    · exact div_nonneg zero_le_one (hm i)
    · exact le_rfl
  · exact weight_nonneg ha i h hg

theorem obs_skip (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i x : Point) (h : List Visit) :
    observable take m a i (⟨x,0,.skipped⟩::h) = observable take m a i h := by
  simp [observable,tried,Paper.selected,stoppedWeight]

private theorem ordinary (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i x : Point) (h : List Visit) (p : ℝ) (hi : ¬ (i ∈ take ∧ i = x)) (d : Decision)
    (hd : d ≠ .skipped) :
    observable take m a i (⟨x,p,d⟩::h) =
      observable take m a i h * factor p (untilTrial a i h x) (if d = .success then 1 else 0) := by
  by_cases hit : i ∈ take
  · have hix : i ≠ x := fun he => hi ⟨hit,he⟩
    by_cases ht : tried i h = true
    · cases d <;> simp_all [observable,tried,Paper.selected,untilTrial,factor]
    · cases d <;> simp_all [observable,tried,stoppedWeight,factor]
  · cases d <;> simp_all [observable,stoppedWeight,factor]

noncomputable def affected (S : Finset Point) (a : Point → Coeff)
    (h : List Visit) (x : Point) : Finset Point := by
  classical exact S.filter (fun i => untilTrial a i h x ≠ 0)

noncomputable def fee (S take : Finset Point) (a : Point → Coeff) : Fee := fun h x p =>
  if x ∈ S ∩ take then 0 else 4*p*((affected S a h x).card.choose 2 : ℝ)



private theorem shared_finset (S : Finset Point) (c : Point → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    (1-p)*(∏ i ∈ S, factor p (c i) 0) + p*(∏ i ∈ S, factor p (c i) 1) ≤
      Real.exp (4*p*((S.filter (fun i => c i ≠ 0)).card.choose 2 : ℝ)) := by
  classical
  let A := S.filter (fun i => c i ≠ 0)
  let e := A.equivFin.symm
  have he (X : ℝ) :
      (∏ i : Fin A.card, factor p (c (e i)) X) = ∏ i ∈ S, factor p (c i) X := by
    calc
      _ = ∏ i : A, factor p (c i) X := e.prod_comp _
      _ = ∏ i ∈ A, factor p (c i) X := prod_coe_sort A (fun i : Point => factor p (c i) X)
      _ = _ := by
        apply prod_subset (filter_subset _ _)
        intro i hi hin
        have hci : c i = 0 := by simpa [A,hi] using hin
        simp [hci,factor]
  simpa only [he] using Wavefront.Sweep.shared_trial (fun i : Fin A.card => c (e i))
    hp hp' (fun i => hc _)

private theorem ordinary_product (S take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (x : Point) (h : List Visit) (p : ℝ) (hh : x ∉ S ∩ take) (d : Decision)
    (hd : d ≠ .skipped) :
    value S take m a (⟨x,p,d⟩ :: h) =
      value S take m a h * ∏ i ∈ S,
        factor p (untilTrial a i h x) (if d = .success then 1 else 0) := by
  unfold value
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  apply ordinary _ _ _ _ _ _ _ _ _ hd
  rintro ⟨hit,rfl⟩
  exact hh (mem_inter.mpr ⟨hi,hit⟩)

theorem conditional {n : ℕ} (active : State n → Point → Prop) (S take : Finset Point)
    (m : Point → ℝ) (raw a : Point → Coeff) (hm : ∀ i, 0 ≤ m i)
    (hpos : ∀ i ∈ take, 0 < m i) (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (same : ∀ i ∈ take, ∀ h x, a i h x = raw i h x)
    (s : State n) (x : Point) (p : Chance) (hg : Good s.history)
    (hr : compensatedRule active m raw s x = some p) (hp : p.val ≤ 1/2) :
    (1-p.val)*value S take m a (⟨x,p.val,.failure⟩ :: s.history) +
        p.val*value S take m a (⟨x,p.val,.success⟩ :: s.history) ≤
      value S take m a s.history * Real.exp (fee S take a s.history x p.val) := by
  classical
  have hn (U : Finset Point) : 0 ≤ value U take m a s.history :=
    prod_nonneg fun i _ => obs_nonneg take hm ha i _ hg
  by_cases hx : x ∈ S ∩ take
  · obtain ⟨hxS,hxt⟩ := mem_inter.mp hx
    obtain ⟨ht,hpW⟩ := compensatedRule_some active m raw hr
    have hbefore : x ∉ Paper.selected s.history := fun h =>
      (by simpa [ht] using Paper.tried_of_mem_selected h : False)
    have hraw : untilTrial a x = untilTrial raw x := by
      funext h y
      simp only [untilTrial,same x hxt]
    have hown : p.val * (1/m x) = observable take m a x s.history := by
      simp [observable,ht,hraw,hpW,(hpos x hxt).ne']
    have hfail : observable take m a x (⟨x,p.val,.failure⟩ :: s.history) = 0 := by
      simp [observable,tried,Paper.selected,hxt,hbefore]
    have hpass : observable take m a x (⟨x,p.val,.success⟩ :: s.history) = 1/m x := by
      simp [observable,tried,Paper.selected,hxt]
    have hsplit (h : List Visit) : value S take m a h =
        value (S.erase x) take m a h * observable take m a x h :=
      (prod_erase_mul _ _ hxS).symm
    rw [hsplit _,hsplit _,hsplit _,hfail,hpass, mul_zero,mul_zero,zero_add]
    simp only [fee,hx,ite_true,Real.exp_zero,mul_one]
    rw [ordinary_product _ _ _ _ _ _ _ (by simp) _ (by decide)]
    simp only [ite_true, ← hown]
    have hprod : (∏ i ∈ S.erase x, factor p.val (untilTrial a i s.history x) 1) ≤ 1 :=
      prod_le_one₀ (fun i _ => (factor_bounds p.property.1 hp (until_bounds ha i x _)).2.1)
        (fun i _ => (factor_bounds p.property.1 hp (until_bounds ha i x _)).2.2)
    calc
      _ = (value (S.erase x) take m a s.history * (p.val * (1/m x))) *
          (∏ i ∈ S.erase x, factor p.val (untilTrial a i s.history x) 1) := by ring
      _ ≤ _ := mul_le_of_le_one_right
        (mul_nonneg (hn _) (mul_nonneg p.property.1 (div_nonneg zero_le_one (hm _)))) hprod
  · rw [ordinary_product _ _ _ _ _ _ _ hx _ (by decide),
        ordinary_product _ _ _ _ _ _ _ hx _ (by decide)]
    simp only [reduceCtorEq,ite_false,ite_true,fee,hx]
    have hb := shared_finset S (fun i => untilTrial a i s.history x) p.val p.property.1 hp
      (fun i => until_bounds ha i x _)
    change _ ≤ value S take m a s.history * Real.exp _
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (hn S))
    ring



/-- Per-pair history charge. Each pair is charged only on those actual
trials when both of its coefficients are nonzero and the current site
is not itself being used as a selection observable. -/
noncomputable def common (S take pair : Finset Point) (a : Point → Coeff) : Fee := fun h x p =>
  if x ∈ S ∩ take then 0 else if pair ⊆ affected S a h x then p else 0

theorem fee_eq_pairs (S take : Finset Point) (a : Point → Coeff)
    (h : List Visit) (x : Point) (p : ℝ) :
    fee S take a h x p = 4 * ∑ pair ∈ S.powersetCard 2, common S take pair a h x p := by
  classical
  by_cases hx : x ∈ S ∩ take
  · simp [fee,common,hx]
  · let A := affected S a h x
    have hAS : A ⊆ S := filter_subset _ _
    have he : (S.powersetCard 2).filter (fun u => u ⊆ A) = A.powersetCard 2 := by
      ext u
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hAS,h.2⟩,h.1⟩⟩
    simp only [fee,common,hx,ite_false]
    change 4*p*(A.card.choose 2 : ℝ) =
      4 * ∑ u ∈ S.powersetCard 2, if u ⊆ A then p else 0
    rw [← sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul]
    ring

theorem total_eq_pairs (S take : Finset Point) (a : Point → Coeff) (h : List Visit) :
    total (fee S take a) h =
      4 * ∑ pair ∈ S.powersetCard 2, total (common S take pair a) h := by
  induction h with
  | nil => simp [total]
  | cons e h ih =>
    by_cases hd : e.result = .skipped
    · simpa only [total,hd,ite_true,add_zero] using ih
    · simp only [total,hd,ite_false,ih,fee_eq_pairs,sum_add_distrib,mul_add]

/-- At terminal time a requested normalized probability or indicator is
zero on paths where the site did not undergo a trial. The other weights
can be retained even on those paths (e.g. the paper's Z). -/
noncomputable def terminalObs (required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (i : Point) (h : List Visit) : ℝ :=
  if i ∈ required ∪ take ∧ tried i h = false then 0 else observable take m a i h

noncomputable def terminal (S required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (h : List Visit) : ℝ := ∏ i ∈ S, terminalObs required take m a i h

theorem terminal_selection (required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (i : Point) (hi : i ∈ take) (h : List Visit) :
    terminalObs required take m a i h = if i ∈ Paper.selected h then 1/m i else 0 := by
  by_cases ht : tried i h = true
  · simp [terminalObs,observable,ht,hi]
  · have hs : i ∉ Paper.selected h := fun h => ht (Paper.tried_of_mem_selected h)
    simp_all [terminalObs]

theorem terminal_bounds (S required take : Finset Point) {m : Point → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1) (h : List Visit)
    (hg : Good h) : 0 ≤ terminal S required take m a h ∧
        terminal S required take m a h ≤ value S take m a h := by
  have hh (i : Point) : 0 ≤ terminalObs required take m a i h ∧
      terminalObs required take m a i h ≤ observable take m a i h := by
    unfold terminalObs
    split <;> simp [obs_nonneg take hm ha i h hg]
  exact ⟨prod_nonneg fun i _ => (hh i).1,prod_le_prod₀ (fun i _ => (hh i).1)
    (fun i _ => (hh i).2)⟩

/-- Lemma 3 on one joint tree: arbitrary simultaneous mixtures of stopped
factors, line-deleted factors, and actual selected-point indicators divided
by their site mass. Budgets may vary with the pair and are tested on actual
terminal histories of this one scan. -/
theorem moment {n : ℕ} [DecidableEq (State n)] (active : State n → Point → Prop)
    (S required take : Finset Point) (m : Point → ℝ) (raw a : Point → Coeff)
    (hm : ∀ i, 0 ≤ m i) (hpos : ∀ i ∈ take, 0 < m i)
    (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (same : ∀ i ∈ take, ∀ h x, a i h x = raw i h x)
    (hp : ∀ s x p, compensatedRule active m raw s x = some p → p.val ≤ 1/2)
    (order : List Point) (budget : Finset Point → ℝ)
    (hc : ∀ o ∈ (scan (compensatedRule active m raw) order (initial n)).support id,
      ∀ pair ∈ S.powersetCard 2, total (common S take pair a) o.history ≤ budget pair) :
    (scan (compensatedRule active m raw) order (initial n)).expect
      (fun o => terminal S required take m a o.history) ≤
        Real.exp (4 * ∑ pair ∈ S.powersetCard 2, budget pair) := by
  classical
  let T := scan (compensatedRule active m raw) order (initial n)
  let Y := value S take m a
  let cost := total (fee S take a)
  let B := 4 * ∑ pair ∈ S.powersetCard 2, budget pair
  have hinit : Good (initial n).history := by simp [Good,initial]
  have hdisc : T.expect (fun o => Y o.history * Real.exp (-cost o.history)) ≤ 1 := by
    apply (discounted_scan _ Y (fee S take a) hp ?_ ?_ order (initial n) hinit).trans_eq
    · simp [Y,value,observable,tried,initial,stoppedWeight,total]
    · intro h x _
      simp [Y,value,obs_skip]
    · intro s x p hg hr
      exact conditional active S take m raw a hm hpos ha same s x p hg hr (hp s x p hr)
  calc
    _ ≤ T.expect (fun o => (Y o.history * Real.exp (-cost o.history)) * Real.exp B) := by
      apply expect_mono_support
      intro o ho
      have hg := good_leaves _ hp order (initial n) hinit o ho
      have ht := terminal_bounds S required take hm ha _ hg
      have hY := ht.1.trans ht.2
      have hcost : cost o.history ≤ B := by
        dsimp only [cost,B]
        rw [total_eq_pairs]
        exact mul_le_mul_of_nonneg_left (sum_le_sum (hc o ho)) (by norm_num)
      rw [mul_assoc, ← Real.exp_add]
      exact ht.2.trans (le_mul_of_one_le_right hY (Real.one_le_exp (by linarith)))
    _ = T.expect (fun o => Y o.history * Real.exp (-cost o.history)) * Real.exp B :=
      T.expect_scale _ _
    _ ≤ _ := by simpa [B] using mul_le_mul_of_nonneg_right hdisc (Real.exp_pos B).le

/-- Markov bound on any event where the selected joint product reaches t. -/
theorem probability_le {A : Type} [DecidableEq A] (T : Tree A)
    (E : A → Prop) [DecidablePred E] (Y : A → ℝ) {t K : ℝ} (ht : 0 < t)
    (hn : ∀ o ∈ T.support id, 0 ≤ Y o)
    (hE : ∀ o ∈ T.support id, E o → t ≤ Y o) (hmean : T.expect Y ≤ K) :
    T.expect (fun o => if E o then (1:ℝ) else 0) ≤ K/t := by
  apply (le_div_iff₀ ht).mpr
  rw [← Tree.expect_scale]
  apply le_trans (expect_mono_support T ?_) hmean
  intro o ho
  by_cases he : E o
  · simpa [he] using hE o ho he
  · simpa [he] using hn o ho

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanPaper -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset

def enabled {n : ℕ} (P : Policy) (m : Point → ℝ) (s : State n) (x : Point) : Prop :=
  (ledger P x s.history).phase = .live ∧ m x * (ledger P x s.history).weight < 1

noncomputable def paperRule {n : ℕ} (P : Policy) (m : Point → ℝ) : Rule n :=
  compensatedRule (enabled P m) m (raw P)

theorem paperRule_lt {n : ℕ} (P : Policy) (m : Point → ℝ) {s : State n} {x : Point}
    {p : Chance} (h : paperRule P m s x = some p) : p.val < 1 := by
  classical
  unfold paperRule compensatedRule probabilityRule at h
  split at h
  next h' =>
    have hp := Option.some.inj h
    rw [← hp]
    simpa [weight_eq] using h'.1.1.2
  next => contradiction

theorem denominator {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (s : State n) (x : Point) (p : Chance) (h : paperRule P m s x = some p) :
    1 - untilTrial (raw P) v s.history x * p.val ≠ 0 :=
  denom_ne_zero (paperRule P m) _ (fun past y => (coef_bounds P v past y _).2)
    (fun _ _ _ hh => paperRule_lt P m hh) s x p h

variable {n : ℕ}

def Small (P : Policy) (m : Point → ℝ) (n : ℕ) : Prop :=
  1 < P.limit ∧ ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit < 1

theorem may_try (P : Policy) (m : Point → ℝ) (hsmall : Small P m n) (s : State n)
    (hs : s.sites = selected s.history) (hval : valid s.history)
    (x : Point) (hx : x ∈ board n) (h : (ledger P x s.history).phase = .live)
    (ht : tried x s.history = false) :
    (x ∉ s.sites ∧ Legal n (insert x s.sites)) ∧ ∃ p, paperRule P m s x = some p := by
  have hw := weight_nonneg P x s.history hval
  have hm := hsmall.2 x hx
  have hlt : m x * (ledger P x s.history).weight < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (live_bounds hsmall.1 h).le hm.1) hm.2
  have hv : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  refine ⟨⟨?_,legal_insert s.legal hv (hs ▸ live_unblocked P x s.history h ht)⟩,?_⟩
  · intro hm'
    have := tried_of_mem_selected (hs ▸ hm')
    simp [ht] at this
  · let p : Chance := ⟨_,mul_nonneg hm.1 hw,hlt.le⟩
    refine ⟨p,?_⟩
    unfold paperRule compensatedRule
    have hg : 0 ≤ m x * stoppedWeight (untilTrial (raw P) x) s.history ∧
        m x * stoppedWeight (untilTrial (raw P) x) s.history ≤ 1 := by
      rw [weight_eq]; exact p.property
    simpa only [p,weight_eq] using probabilityRule_active
      (fun S y => enabled P m S y ∧ tried y S.history = false) m
      (fun S y => stoppedWeight (untilTrial (raw P) y) S.history) s x
      ⟨⟨h,hlt⟩,ht⟩ hg

def Traced (P : Policy) (n : ℕ) (past : List Visit) : Prop :=
  ∀ v ∈ board n, v ∈ past.map Visit.point → tried v past = false → (ledger P v past).phase ≠ .live

structure Coherent (P : Policy) (s : State n) : Prop where
  selected_eq : s.sites = selected s.history
  valid : valid s.history
  traced : Traced P n s.history

private theorem traced_cons (P : Policy) (past : List Visit) (e : Visit)
    (hprev : Traced P n past) (hskip : e.result = .skipped → e.point ∈ board n →
      tried e.point past = false → (ledger P e.point past).phase ≠ .live) :
    Traced P n (e::past) := by
  intro v hv hseen hfalse hlive
  have ht := (Bool.or_eq_false_iff.mp hfalse).2
  have hl := (live_step hlive).1
  rcases List.mem_cons.mp hseen with he | ho
  · change v = e.point at he
    subst v
    by_cases hsk : e.result = .skipped
    · exact hskip hsk hv ht hl
    · simp [tried,hsk] at hfalse
  · exact hprev v hv ho ht hl

theorem coherent_step {P : Policy} {m : Point → ℝ} (hsmall : Small P m n)
    (x : Point) (s o : State n) (h : Step (paperRule P m) x s o) (hi : Coherent P s) :
    Coherent P o := by
  cases h with
  | skip h =>
    refine ⟨by simpa [selected] using hi.selected_eq, (valid_cons _ _).mpr ⟨by norm_num, hi.valid⟩,
      traced_cons P _ _ hi.traced ?_⟩
    intro _ hx ht hl
    obtain ⟨hg,p,hp⟩ := may_try P m hsmall s hi.selected_eq hi.valid x hx hl ht
    rcases h with hn | hn
    · exact hn hg
    · simp [hn] at hp
  | failure p hp =>
    exact ⟨by simpa [selected] using hi.selected_eq,(valid_cons _ _).mpr ⟨p.property, hi.valid⟩,
      traced_cons P _ _ hi.traced (by simp)⟩
  | success p hp hg =>
    exact ⟨by simp [selected,hi.selected_eq],(valid_cons _ _).mpr ⟨p.property, hi.valid⟩,
      traced_cons P _ _ hi.traced (by simp)⟩

theorem terminal_coherent (P : Policy) (m : Point → ℝ) (hsmall : Small P m n)
    (order : List Point) (o : State n) (h : Path (paperRule P m) order (initial n) o) :
    Coherent P o := by
  exact h.invariant ⟨rfl,by simp [initial,valid],by simp [Traced,initial]⟩
    (coherent_step hsmall)

theorem skipped_nonzero (P : Policy) (m : Point → ℝ) (hsmall : Small P m n)
    (order : List Point) (v : Point) (hv : v ∈ board n) (hv' : v ∈ order) (o : State n)
    (h : Path (paperRule P m) order (initial n) o) (ht : tried v o.history = false)
    (hw : (ledger P v o.history).weight ≠ 0) :
    (ledger P v o.history).phase = .retired ∨ (ledger P v o.history).phase = .cancelled := by
  have hi := terminal_coherent P m hsmall order o h
  have seen : v ∈ o.history.map Visit.point := by simp [h.history_points,initial,hv']
  have hn := hi.traced v hv seen ht
  cases hg : (ledger P v o.history).phase with
  | live => contradiction
  | dead => exact (hw (dead_zero P v _ hg)).elim
  | retired | cancelled => simp
  | finished => simp [finished_tried P v _ hg] at ht

theorem expect_le_of_support {A : Type} [DecidableEq A] (t : Tree A) (f g : A → ℝ)
    (h : ∀ a ∈ t.support id, f a ≤ g a) : t.expect f ≤ t.expect g := by
  induction t with
  | leaf a => exact h a (mem_singleton_self _)
  | trial p l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl (fun a ha => h a (mem_union_left _ ha)))
      (sub_nonneg.mpr p.property.2)) (mul_le_mul_of_nonneg_left
        (hr (fun a ha => h a (mem_union_right _ ha))) p.property.1)

noncomputable def phaseMass (P : Policy) (m : Point → ℝ) (s : State n) (q : Phase) : ℝ :=
  ∑ v ∈ board n, if (ledger P v s.history).phase = q then (ledger P v s.history).weight * m v else 0

/-- In the actual decreasing-radius sweep the only positive lost masses
are the weights frozen at retirement or at cancellation. -/
theorem paper_loss (P : Policy) (m : Point → ℝ) (hsmall : Small P m n) :
    (∑ v ∈ board n, m v) - (boardLaw (paperRule (n := n) P m) (radialOrder n)).mean ≤
      (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => phaseMass P m o .retired) +
      (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => phaseMass P m o .cancelled) := by
  classical
  rw [← Tree.expect_add]
  change _ - (boardLaw (compensatedRule _ _ _) _).mean ≤ _
  rw [compensated_retirement_loss _ _ _ _ (denominator P m)]
  apply expect_le_of_support
  intro o ho
  have hpath := path_of_support (paperRule P m) (radialOrder n) (initial n) o ho
  have hi := terminal_coherent P m hsmall _ _ hpath
  unfold phaseMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [weight_eq]
  have hnn := mul_nonneg (weight_nonneg P v _ hi.valid) (hsmall.2 v hv).1
  have hv' : v ∈ radialOrder n := (mem_radialOrder _ _).mpr (by simpa [board] using hv)
  by_cases ht : tried v o.history = true
  · simp only [ht,ite_true]
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · have hh : tried v o.history = false := Bool.eq_false_iff.mpr ht
    by_cases hw : (ledger P v o.history).weight = 0
    · simp [hh,hw]
    · rcases skipped_nonzero P m hsmall _ v hv hv' o hpath hh hw with he | he <;> simp [hh,he]

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanTests -/
namespace Radial1505
/-! Equations (5) and (6) are computed from the actual reversed visit log.
The first failure stops the entire remaining sweep, including sites not
lying on the line or pair which caused the cancellation. -/

namespace Wavefront.JointScan.Paper

open Finset

structure LineState where
  F : ℝ
  S : ℝ

noncomputable def occupation (v w : Point) (past : List Visit) : ℕ := by
  classical
  exact ((selected past).filter (col v w)).card

/-- F is the conditional line factor up to saturation, S the sum of p/F
over all trials on the line, including the final increment. -/
noncomputable def lineTrace (H : ℕ) (v w : Point) : List Visit → LineState
  | [] => ⟨1,0⟩
  | e :: past => by
    classical
    let b := lineTrace H v w past
    let j := occupation v w past
    let a : ℝ := if j = 0 then (if lineHeight v w ≤ H then 1/2 else 0) else 1
    exact if e.result ≠ .skipped ∧ col v w e.point then
      ⟨if j < 2 then b.F * factor a e else b.F, b.S + e.chance/b.F⟩ else b

noncomputable def lineMass (n : ℕ) (m : Point → ℝ) (v w : Point) : ℝ := by
  classical
  exact ∑ x ∈ (board n).filter (col v w), m x

noncomputable def pairIncrement (P : Policy) (v w : Point) (e : Visit) (past : List Visit) : ℝ := by
  classical
  exact if e.result ≠ .skipped ∧ ¬ col v w e.point ∧
      v ∉ past.map Visit.point ∧ w ∉ past.map Visit.point ∧
      (ledger P v past).phase = .live ∧ (ledger P w past).phase = .live ∧
      0 < geom P.H v past e.point ∧ 0 < geom P.H w past e.point then e.chance else 0

noncomputable def pairTrace (P : Policy) (v w : Point) : List Visit → ℝ
  | [] => 0
  | e :: past => pairTrace P v w past + pairIncrement P v w e past

def occurred (P : Policy) : List Visit → Prop
  | [] => False
  | e :: past => P.cancel (e::past) = true ∨ occurred P past

def quiet (P : Policy) : Policy := {P with cancel := fun _ => false}

theorem quiet_ledger (P : Policy) (v : Point) (past : List Visit) (h : ¬occurred P past) :
    ledger P v past = ledger (quiet P) v past := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    have ht : ¬occurred P past := fun hc => h (Or.inr hc)
    have hn : P.cancel (e::past) = false := Bool.eq_false_iff.mpr (fun hc => h (Or.inl hc))
    have he := ih ht
    have hc (q) : coef P v past e.point q = coef (quiet P) v past e.point q := rfl
    have hh (q w) : nextPhase P v e past q w = nextPhase (quiet P) v e past q w := by
      simp [nextPhase,quiet,hn]
    simp only [ledger,he,hc,hh]

theorem quiet_increment (P : Policy) (v w : Point) (e : Visit) (past : List Visit)
    (h : ¬occurred P past) :
    pairIncrement P v w e past = pairIncrement (quiet P) v w e past := by
  classical
  have hv := congrArg Account.phase (quiet_ledger P v past h)
  have hw := congrArg Account.phase (quiet_ledger P w past h)
  have hH : (quiet P).H = P.H := rfl
  unfold pairIncrement
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; simpa only [←hv,←hw,hH] using h₁
  · exfalso; apply h₁; simpa only [hv,hw,hH] using h₂
  · rfl

/-- Includes the very trial causing cancellation. Earlier phases can be
computed using the policy with cancellation disabled up to that step. -/
theorem quiet_pairTrace (P : Policy) (v w : Point) (e : Visit) (past : List Visit)
    (h : ¬occurred P past) :
    pairTrace P v w (e::past) = pairTrace (quiet P) v w (e::past) := by
  rw [pairTrace,pairTrace,quiet_increment P v w e past h]
  congr 1
  induction past with
  | nil => rfl
  | cons d past ih =>
    have ht : ¬occurred P past := fun hc => h (Or.inr hc)
    rw [pairTrace,pairTrace,quiet_increment P v w d past ht,ih ht]

theorem occurred_not_live (P : Policy) (v : Point) (past : List Visit) (hc : occurred P past) :
    (ledger P v past).phase ≠ .live := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    intro hl
    rcases hc with hh|hh
    · change nextPhase _ _ _ _ _ _ = _ at hl
      simp only [nextPhase,hh,ite_true] at hl
      split_ifs at hl
      simp_all
    · exact ih hh (live_step hl).1

theorem every_later_trial_skipped {n : ℕ} (P : Policy) (m : Point → ℝ) (s : State n)
    (hc : occurred P s.history) (x : Point) : paperRule P m s x = none := by
  classical
  have hl := occurred_not_live P x s.history hc
  simp [paperRule, compensatedRule,probabilityRule,enabled,hl]

def noCancel (H : ℕ) (K : ℝ) : Policy := ⟨H,K,fun _ => false⟩

/-- The first comparison is the test on each affine line, and the second
is the common-trial test on each pair of distinct sites. -/
def breaches (n : ℕ) (ε : ℝ) (m : Point → ℝ) (P : Policy) (past : List Visit) : Prop :=
  ∃ v ∈ board n, ∃ w ∈ board n, v ≠ w ∧
    (lineMass n m v w + 1/Real.log n < (lineTrace P.H v w past).S ∨
      (n:ℝ) ^ (-ε/2) < pairTrace P v w past)

noncomputable def criterion (n : ℕ) (ε : ℝ) (m : Point → ℝ) : Policy := by
  classical
  let K := (n:ℝ) ^ (1-ε)
  exact ⟨3,K,fun past => decide (breaches n ε m (noCancel 3 K) past)⟩

theorem criterion_height (n : ℕ) (ε : ℝ) (m : Point → ℝ) : (criterion n ε m).H = 3 := rfl

theorem criterion_test (n : ℕ) (ε : ℝ) (m : Point → ℝ) (e : Visit) (past : List Visit)
    (h : ¬occurred (criterion n ε m) past) :
    (criterion n ε m).cancel (e::past) = true ↔ breaches n ε m (criterion n ε m) (e::past) := by
  classical
  let P := criterion n ε m
  change decide (breaches n ε m (quiet P) (e::past)) = true ↔ breaches n ε m P (e::past)
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [← quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩

theorem criterion_halts {n : ℕ} (ε : ℝ) (m : Point → ℝ) (s : State n)
    {e : Visit} {past : List Visit} (hs : s.history = e::past)
    (h : ¬occurred (criterion n ε m) past) (hbad : breaches n ε m (criterion n ε m) (e::past))
    (x : Point) : paperRule (criterion n ε m) m s x = none := by
  apply every_later_trial_skipped
  rw [hs]
  exact Or.inl ((criterion_test n ε m e past h).mpr hbad)

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanWeightBound -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset

def Half : List Visit → Prop := fun past => ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1/2

theorem half_cons (e : Visit) (past : List Visit) :
    Half (e::past) ↔ (0 ≤ e.chance ∧ e.chance ≤ 1/2) ∧ Half past := by simp [Half]

theorem half_valid {past : List Visit} (h : Half past) : valid past :=
  fun e he => ⟨(h e he).1, (h e he).2.trans (by norm_num)⟩

theorem factor_le_two (b : ℝ) (e : Visit) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : factor b e ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  cases he : e.result with
  | skipped => norm_num [factor,he]
  | failure =>
    simp only [factor,he]
    apply (div_le_iff₀ hd).mpr
    linarith [hp.2]
  | success =>
    simp only [factor,he]
    apply (div_le_iff₀ hd).mpr
    linarith [hp.2,hb.1]

theorem weight_le_two_limit (P : Policy) (v : Point) (past : List Visit)
    (hK : 1 < P.limit) (hp : Half past) : (ledger P v past).weight ≤ 2*P.limit := by
  induction past with
  | nil => change 1 ≤ 2*P.limit; linarith
  | cons e past ih =>
    obtain ⟨he,hp'⟩ := (half_cons _ _).mp hp
    by_cases h : (ledger P v past).phase = .live
    · have hlt := live_bounds hK h
      have hnn := weight_nonneg P v past (half_valid hp')
      have hf := factor_le_two _ e (coef_bounds P v past e.point (ledger P v past).phase) he
      exact (mul_le_mul_of_nonneg_left hf hnn).trans (by linarith)
    · simpa [ledger,coef,h,factor_zero] using ih hp'

theorem paperRule_half {n : ℕ} (P : Policy) (m : Point → ℝ) {s : State n} {x : Point}
    {p : Chance} (hK : 1 < P.limit) (hm : 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    (h : paperRule P m s x = some p) : p.val ≤ 1/2 := by
  classical
  unfold paperRule compensatedRule probabilityRule at h
  split at h
  next h' =>
    have he := Option.some.inj h
    rw [← he]
    change m x * stoppedWeight (untilTrial (raw P) x) s.history ≤ 1/2
    rw [weight_eq]
    exact (mul_le_mul_of_nonneg_left (live_bounds hK h'.1.1.1).le hm.1).trans hm.2
  next => contradiction

theorem path_half {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    {order : List Point} {s o : State n} (h : Path (paperRule P m) order s o)
    (hx : ∀ x ∈ order, x ∈ board n) (hp : Half s.history) : Half o.history := by
  induction h with
  | nil => exact hp
  | @cons x tail s s' o hs _ ih =>
    apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hmass := hm x (hx _ (List.mem_cons_self ..))
    cases hs with
    | skip => exact (half_cons _ _).mpr ⟨by norm_num,hp⟩
    | failure p hh | success p hh _ =>
      exact (half_cons _ _).mpr ⟨⟨p.property.1,paperRule_half P m hK hmass hh⟩,hp⟩

theorem cancelled_implies_occurred (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .cancelled) : occurred P past := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · exact Or.inr (ih h)
    · exact Or.inl (by assumption)

noncomputable def cancelIndicator (P : Policy) (past : List Visit) : ℝ := by
  classical
  exact if occurred P past then 1 else 0

theorem cancel_mass_le {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    {o : State n} (h : Path (paperRule P m) (radialOrder n) (initial n) o) :
    phaseMass P m o .cancelled ≤ cancelIndicator P o.history * (2*P.limit*(∑ v ∈ board n, m v)) := by
  classical
  have hp := path_half hK hm h (fun x hx => by simpa [board] using (mem_radialOrder _ _).mp hx)
    (by simp [initial,Half])
  by_cases hc : occurred P o.history
  · simp only [cancelIndicator,hc,ite_true,one_mul,phaseMass,Finset.mul_sum]
    apply sum_le_sum
    intro v hv
    split_ifs
    · exact mul_le_mul_of_nonneg_right (weight_le_two_limit P v _ hK hp) (hm v hv).1
    · exact mul_nonneg (by linarith) (hm v hv).1
  · simp only [cancelIndicator,hc,ite_false,zero_mul,phaseMass]
    apply le_of_eq
    apply sum_eq_zero
    intro v hv
    rw [ite_eq_right (fun he => hc (cancelled_implies_occurred _ _ _ he))]

theorem cancel_expect_le {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2) :
    (scan (paperRule P m) (radialOrder n) (initial n)).expect (fun o => phaseMass P m o .cancelled)
      ≤ (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => cancelIndicator P o.history) * (2*P.limit*(∑ v ∈ board n, m v)) := by
  classical
  rw [← Tree.expect_scale]
  apply expect_le_of_support
  intro o ho
  exact cancel_mass_le hK hm (path_of_support _ _ _ _ ho)

end Wavefront.JointScan.Paper
end Radial1505
