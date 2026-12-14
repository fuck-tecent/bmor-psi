import Conjectures.NoThreeInLine.Density1505AllLargeN.Trials

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- JointScanMixedPaper -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)

abbrev Mask := Point → Point → Bool

/-- Drop factors on the specified support separately for each observable. -/
noncomputable def masked (P : Policy) (mask : Mask) (i : Point) : Coeff := fun h x =>
  if mask i x then 0 else Paper.raw P i h x

theorem masked_bounds (P : Policy) (mask : Mask) (i : Point) (h : List Visit) (x : Point) :
    0 ≤ masked P mask i h x ∧ masked P mask i h x ≤ 1 := by
  simp only [masked,Paper.raw]
  split_ifs <;> first | exact Paper.geom_bounds .. | norm_num

theorem masked_active {P : Policy} {mask : Mask} {v x : Point} {h : List Visit}
    (hn : untilTrial (masked P mask) v h x ≠ 0) :
    tried v h = false ∧ (Paper.ledger P v h).phase = .live ∧
      0 < Paper.geom P.H v h x ∧ mask v x = false := by
  have hh := hn
  unfold untilTrial masked Paper.raw at hh
  split_ifs at hh with ht hm hl <;> try contradiction
  exact ⟨Bool.eq_false_iff.mpr (fun z => ht (Or.inr z)),hl,
    lt_of_le_of_ne (Paper.geom_bounds ..).1 (Ne.symm hh),Bool.eq_false_iff.mpr hm⟩

noncomputable def lineChance (v w : Point) : Fee := fun _ x p => by
  classical exact if Paper.col v w x then p else 0

private theorem charged_increment {n : ℕ} (P : Policy) (mask : Mask) (S take : Finset Point)
    (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n) (onLine : Bool)
    (allow : ∀ x, Paper.col v w x → mask v x = false → mask w x = false → onLine = true)
    (s : State n) (hs : Paper.Coherent P s) (x : Point) (p : ℝ) (hp : 0 ≤ p)
    (d : Decision) (hd : d ≠ .skipped) :
    common S take {v,w} (masked P mask) s.history x p ≤
      Paper.pairIncrement P v w ⟨x,p,d⟩ s.history +
        (if onLine then lineChance v w s.history x p else 0) := by
  classical
  have hline : 0 ≤ (if onLine then lineChance v w s.history x p else 0) := by
    simp only [lineChance]; split_ifs <;> positivity
  have hpair : 0 ≤ Paper.pairIncrement P v w ⟨x,p,d⟩ s.history := by
    simp only [Paper.pairIncrement]; split_ifs <;> positivity
  unfold common
  split
  · exact add_nonneg hpair hline
  split
  next hsub =>
    have hv' := masked_active ((mem_filter.mp (hsub (show v ∈ ({v,w} : Finset Point) by simp))).2)
    have hw' := masked_active ((mem_filter.mp (hsub (show w ∈ ({v,w} : Finset Point) by simp))).2)
    have hvseen : v ∉ s.history.map Visit.point := fun h => hs.traced v hv h hv'.1 hv'.2.1
    have hwseen : w ∉ s.history.map Visit.point := fun h => hs.traced w hw h hw'.1 hw'.2.1
    by_cases hcol : Paper.col v w x
    · simp [allow x hcol hv'.2.2.2 hw'.2.2.2,lineChance,hcol,hpair]
    · simp [Paper.pairIncrement,hd,hcol,hvseen,hwseen,hv'.2.1,hw'.2.1,hv'.2.2.1,hw'.2.2.1,
        hline]
  next => exact add_nonneg hpair hline

/-- Sum of actual jointly active nonzero charges is controlled by the
paper's off-line cancellation test and, only if retained, the chance
accumulated on the joining line. -/
theorem charged_pair {n : ℕ} (P : Policy) (m : Point → ℝ) (small : Paper.Small P m n)
    (mask : Mask) (S take : Finset Point) (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n)
    (onLine : Bool)
    (allow : ∀ x, Paper.col v w x → mask v x = false → mask w x = false → onLine = true)
    (order : List Point) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    total (common S take {v,w} (masked P mask)) o.history ≤
      Paper.pairTrace P v w o.history + (if onLine then total (lineChance v w) o.history else 0) := by
  classical
  let Invariant := fun s : State n => Paper.Coherent P s ∧
    total (common S take {v,w} (masked P mask)) s.history ≤
      Paper.pairTrace P v w s.history + (if onLine then total (lineChance v w) s.history else 0)
  have init : Invariant (initial n) := by
    refine ⟨⟨rfl,by simp [initial,Paper.valid],by simp [Paper.Traced,initial]⟩,?_⟩
    simp [initial,total,Paper.pairTrace]
  apply (path.invariant init ?_).2
  intro x s s' he hs
  refine ⟨Paper.coherent_step small x s s' he hs.1,?_⟩
  have ht := hs.2
  have step (p : Chance) (d : Decision) (hd : d ≠ .skipped) :=
    charged_increment P mask S take v w hv hw onLine allow s hs.1 x p.val p.property.1 d hd
  cases he with
  | skip he => simpa [Paper.pairTrace,Paper.pairIncrement,total] using ht
  | failure p hr =>
    have H := step p .failure (by decide)
    cases onLine <;> simp only [total,Paper.pairTrace,reduceCtorEq,ite_false,Bool.false_eq_true,
      ite_true,add_zero] at H ht ⊢ <;> linarith
  | success p hr hlegal =>
    have H := step p .success (by decide)
    cases onLine <;> simp only [total,Paper.pairTrace,reduceCtorEq,ite_false,Bool.false_eq_true,
      ite_true,add_zero] at H ht ⊢ <;> linarith



private theorem balance_step {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (v x : Point) (s o : State n) (he : Step (compensatedRule active m raw) x s o)
    (hi : chances v s.history = if tried v s.history then
      stoppedWeight (untilTrial raw v) s.history * m v else 0) :
    chances v o.history = if tried v o.history then
      stoppedWeight (untilTrial raw v) o.history * m v else 0 := by
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped)
      (hp : compensatedRule active m raw s x = some p) :
      chances v (⟨x,p.val,d⟩ :: s.history) = if tried v (⟨x,p.val,d⟩ :: s.history) then
        stoppedWeight (untilTrial raw v) (⟨x,p.val,d⟩ :: s.history) * m v else 0 := by
    obtain ⟨htx,hpw⟩ := compensatedRule_some active m raw hp
    by_cases h : v = x
    · subst v
      have hf := stoppedWeight_freeze (untilTrial raw x) ⟨x,p.val,d⟩ s.history (by simp [untilTrial])
      simp [htx] at hi
      simp only [chances,List.map_cons,List.sum_cons,ite_true,tried,decide_true,
        decide_eq_true hd,Bool.true_and,Bool.true_or,hf]
      change p.val + chances x s.history = _
      rw [hi,add_zero,hpw]
    · change (if v = x then p.val else 0) + chances v s.history = _
      rw [ite_eq_right h,zero_add,hi]
      by_cases ht : tried v s.history = true
      · have hf := stoppedWeight_freeze (untilTrial raw v) ⟨x,p.val,d⟩ s.history (by simp [untilTrial,ht])
        simp [tried,h,ht,hf]
      · simp [tried,h,ht]
  cases he with
  | skip he => simpa [chances,tried,stoppedWeight] using hi
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem balance_on_path {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (v : Point) (order : List Point) (o : State n)
    (path : Path (compensatedRule active m raw) order (initial n) o) :
    chances v o.history = if tried v o.history then
      stoppedWeight (untilTrial raw v) o.history * m v else 0 :=
  path.invariant (by simp [initial,chances,tried]) (balance_step active m raw v)

/-- Exact pre-trial mass identity for the second paper observable. -/
theorem terminal_chance {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (required take : Finset Point) (v : Point)
    (hr : v ∈ required) (ht : v ∉ take) (hm : m v ≠ 0) (order : List Point) (o : State n)
    (path : Path (compensatedRule active m raw) order (initial n) o) :
    terminalObs required take m raw v o.history = chances v o.history / m v := by
  rw [balance_on_path active m raw v order o path]
  cases h : tried v o.history <;> simp [terminalObs,observable,hr,ht,h,hm]

/-- Every factor is assigned to exactly one of the retained and omitted
subproducts. No division at a saturated line is used in this identity. -/
theorem factor_split (P : Policy) (mask : Mask) (v : Point) (h : List Visit) :
    stoppedWeight (untilTrial (Paper.raw P) v) h =
      stoppedWeight (untilTrial (masked P mask) v) h *
        stoppedWeight (untilTrial (masked P (fun i x => !(mask i x))) v) h := by
  induction h with
  | nil => simp [stoppedWeight]
  | cons e past ih =>
    have eval (c : Point → Coeff) :
        stoppedWeight (untilTrial c v) (e::past) =
           stoppedWeight (untilTrial c v) past * Paper.factor (untilTrial c v past e.point) e := rfl
    simp only [eval,ih]
    by_cases hsel : mask v e.point = true
    · have hL : untilTrial (masked P mask) v past e.point = 0 := by
        simp [untilTrial,masked,hsel]
      have hR : untilTrial (masked P (fun i x => !(mask i x))) v past e.point =
          untilTrial (Paper.raw P) v past e.point := by simp [untilTrial,masked,hsel]
      rw [hL,hR,Paper.factor_zero,mul_one]; ring
    · have hL : untilTrial (masked P mask) v past e.point =
          untilTrial (Paper.raw P) v past e.point := by simp [untilTrial,masked,hsel]
      have hR : untilTrial (masked P (fun i x => !(mask i x))) v past e.point = 0 := by
        simp [untilTrial,masked,hsel]
      rw [hL,hR,Paper.factor_zero,mul_one]; ring

/-- Nonzero terminal trial weight implies all its omitted subproducts are
nonzero. Thus the quotient below is justified even when other paths have
already hit a saturated line. -/
private theorem tried_weight_ne {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (order : List Point) (o : State n)
    (path : Path (Paper.paperRule P m) order (initial n) o) (ht : tried v o.history = true) :
    stoppedWeight (untilTrial (Paper.raw P) v) o.history ≠ 0 := by
  let I := fun s : State n => tried v s.history = true →
    stoppedWeight (untilTrial (Paper.raw P) v) s.history ≠ 0
  have hi : I (initial n) := by simp [I,initial,tried]
  apply path.invariant hi ?_ ht
  intro x s s' he hs
  have child (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p)
      (ht' : tried v (⟨x,p.val,d⟩::s.history) = true) :
      stoppedWeight (untilTrial (Paper.raw P) v) (⟨x,p.val,d⟩::s.history) ≠ 0 := by
    by_cases h : v = x
    · subst v
      have hl : (Paper.ledger P x s.history).phase = .live := by
        classical
        unfold Paper.paperRule compensatedRule probabilityRule at hp
        split at hp
        next h => exact h.1.1.1
        next => contradiction
      rw [stoppedWeight_freeze _ _ _ (by simp [untilTrial]),Paper.weight_eq]
      cases he : s.history with
      | nil => simp [Paper.ledger]
      | cons e past => rw [he] at hl; exact (Paper.live_step hl).2.1
    · have ht0 : tried v s.history = true := by simpa [tried,h] using ht'
      rw [stoppedWeight_freeze _ _ _ (by simp [untilTrial,ht0])]
      exact hs ht0
  cases he with
  | skip h => simpa [I,tried,stoppedWeight] using hs
  | failure p hp => exact child p .failure (by decide) hp
  | success p hp _ => exact child p .success (by decide) hp

theorem terminal_omitted {n : ℕ} (P : Policy) (m : Point → ℝ) (mask : Mask)
    (required take : Finset Point) (v : Point) (hr : v ∈ required) (ht : v ∉ take)
    (hm : m v ≠ 0) (order : List Point) (o : State n)
    (path : Path (Paper.paperRule P m) order (initial n) o) :
    terminalObs required take m (masked P mask) v o.history =
      chances v o.history / (m v * stoppedWeight
        (untilTrial (masked P (fun i x => !(mask i x))) v) o.history) := by
  rw [balance_on_path (Paper.enabled P m) m (Paper.raw P) v order o path]
  cases h : tried v o.history with
  | false => simp [terminalObs,hr,h]
  | true =>
    have hsplit := factor_split P mask v o.history
    have hn := tried_weight_ne P m v order o path h
    rw [hsplit,mul_ne_zero_iff] at hn
    simp only [terminalObs,observable,ht,h,false_and,and_false,ite_false,
      Bool.true_eq_false,ite_true]
    rw [eq_div_iff (mul_ne_zero hm hn.2),hsplit]
    ring

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanPairLimit -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

/-- All recorded probabilities of actual trials at x are bounded by m(x)K
before retirement, including the last trial causing a test failure. -/
theorem trial_chance_le {n : ℕ} (P : Policy) (m : Point → ℝ) (hK : 1 < P.limit)
    {s : State n} {x : Point} {p : Chance} (hm : 0 ≤ m x)
    (hp : paperRule P m s x = some p) : p.val ≤ m x * P.limit := by
  have hw := (compensatedRule_some (enabled P m) m (raw P) hp).2
  have hl : (ledger P x s.history).phase = .live := by
    classical
    unfold paperRule compensatedRule probabilityRule at hp
    split at hp
    next h => exact h.1.1.1
    next => contradiction
  rw [hw,weight_eq,mul_comm]
  exact mul_le_mul_of_nonneg_left (live_bounds hK hl).le hm

theorem pairTrace_before_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w)
    (h : List Visit) (hc : ¬occurred (criterion n ε m) h) :
    pairTrace (criterion n ε m) v w h ≤ (n:ℝ)^(-ε/2) := by
  cases h with
  | nil => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  | cons e past =>
    have hp : ¬occurred (criterion n ε m) past := fun b => hc (Or.inr b)
    have hnext : ¬breaches n ε m (criterion n ε m) (e::past) :=
      fun b => hc (Or.inl ((criterion_test n ε m e past hp).mpr b))
    exact le_of_not_gt (fun b => hnext ⟨v,hv,w,hw,hne,Or.inr b⟩)

private theorem pairIncrement_le (P : Policy) (v w : Point) (e : Visit) (h : List Visit)
    (hp : 0 ≤ e.chance) : pairIncrement P v w e h ≤ e.chance := by
  unfold pairIncrement
  split
  · exact le_rfl
  · exact hp

/-- Once a breach has occurred every later turn is skipped. Hence the
overshoot is at most the single last probability, even when the identity
of the failing pair changes between paths. -/
theorem pairTrace_overshoot {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w) (β : ℝ) (hβ : 0 ≤ β)
    (hK : 1 < (criterion n ε m).limit) (order : List Point)
    (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ β)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    pairTrace (criterion n ε m) v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
  let P := criterion n ε m
  have run (order : List Point) (s o : State n) (pth : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * P.limit ≤ β)
      (hs : pairTrace P v w s.history ≤ (n:ℝ)^(-ε/2) + β) :
      pairTrace P v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
    induction pth with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      have cb (p : Chance) (d : Decision) (hp : paperRule P m s x = some p) :
          pairTrace P v w (⟨x,p.val,d⟩ :: s.history) ≤ (n:ℝ)^(-ε/2) + β := by
        have hquiet : ¬occurred P s.history := by
          intro h
          have := every_later_trial_skipped P m s h x
          simp [this] at hp
        have hc := pairTrace_before_breach ε m v w hv hw hne s.history hquiet
        have hm' := hm x (List.mem_cons_self ..)
        have h1 := (pairIncrement_le P v w (⟨x,p.val,d⟩ : Visit) s.history p.property.1).trans
          ((trial_chance_le P m hK hm'.1 hp).trans hm'.2)
        exact add_le_add hc h1
      cases step with
      | skip h => simpa [pairTrace,pairIncrement] using hs
      | failure p hp => exact cb p .failure hp
      | success p hp _ => exact cb p .success hp
  exact run order (initial n) o path hm (by
    simp only [initial,pairTrace]
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ)

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanCorrelation -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)

private def restricted {n : ℕ} (active : State n → Point → Prop) (A : Finset Point)
    (s : State n) (x : Point) : Prop := active s x ∧ x ∈ A

private theorem restricted_at {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (s : State n) (x : Point) (hx : x ∈ A) :
    compensatedRule (restricted active A) m raw s x = compensatedRule active m raw s x := by
  classical
  unfold compensatedRule probabilityRule restricted
  split_ifs <;> first | rfl | tauto

private theorem restricted_scan {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (order : List Point)
    (h : ∀ x ∈ order, x ∈ A) (s : State n) :
    scan (compensatedRule (restricted active A) m raw) order s =
      scan (compensatedRule active m raw) order s := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [scan, scan]
    simp only [restricted_at active m raw A s x (h x (List.mem_cons_self ..)),hh]

/-- On the actual cancellation-controlled board scan, every pair pays the
off-line tolerance and one possible overshoot. Its joining line is charged
only when both observables retain factors there. -/
theorem criterion_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ x, 0 ≤ m x)
    (S required take : Finset Point) (hS : S ⊆ board n) (hpos : ∀ i ∈ take, 0 < m i)
    (mask : Mask) (htake : ∀ i ∈ take, ∀ x, mask i x = false)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (onLine : Finset Point → Bool) (bound : Finset Point → ℝ)
    (allow : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ x, Paper.col v w x →
      mask v x = false → mask w x = false → onLine {v,w} = true)
    (hline : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → onLine {v,w} = true →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance v w) o.history ≤ bound {v,w}) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => terminal S required take m (masked (Paper.criterion n ε m) mask) o.history) ≤
      Real.exp (4 * ∑ u ∈ S.powersetCard 2, ((n:ℝ)^(-ε/2) + β +
        if onLine u then bound u else 0)) := by
  classical
  let P := Paper.criterion n ε m
  let A : State n → Point → Prop := restricted (Paper.enabled P m) (board n)
  have he := restricted_scan (Paper.enabled P m) m (Paper.raw P) (board n) order hboard (initial n)
  change (scan (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order (initial n)).expect _ ≤ _
  rw [← he]
  apply moment A S required take m (Paper.raw P) (masked P mask) hm hpos (masked_bounds P mask)
  · intro i hi h x
    simp [masked,htake i hi]
  · intro s x p hp
    by_cases hx : x ∈ board n
    · rw [show A = restricted (Paper.enabled P m) (board n) from rfl,restricted_at _ _ _ _ _ _ hx] at hp
      exact ((Paper.trial_chance_le P m small.1 (hm x) hp).trans (hcap x hx)).trans hhalf
    · unfold A restricted compensatedRule probabilityRule at hp
      split at hp
      next h => exact (hx h.1.1.2).elim
      next => contradiction
  · intro o ho pair hpair
    rw [show A = restricted (Paper.enabled P m) (board n) from rfl,he] at ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hpair
    obtain ⟨v,w,hne,rfl⟩ := card_eq_two.mp hcard
    have hv : v ∈ S := hsub (by simp)
    have hw : w ∈ S := hsub (by simp)
    have c := charged_pair P m small mask S take v w (hS hv) (hS hw) (onLine {v,w})
      (allow v hv w hw hne) order o path
    refine c.trans (add_le_add (Paper.pairTrace_overshoot ε m v w (hS hv) (hS hw) hne β hβ
      small.1 order (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o path) ?_)
    cases hc : onLine {v,w}
    · simp
    · simpa using hline v hv w hw hne hc o path

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanLineFactor -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

theorem col_of_same {v w a b c : Point} (hn : v ≠ w)
    (ha : col v w a) (hb : col v w b) (hc : col v w c) : col a b c := by
  unfold col at *
  by_cases hx : (w.1:ℤ)-v.1 = 0
  · have hy : (w.2:ℤ)-v.2 ≠ 0 := by
      intro hz; exact hn (Prod.ext (by omega) (by omega))
    apply mul_left_cancel₀ hy
    linear_combination ((b.2:ℤ)-a.2)*hc - ((c.2:ℤ)-a.2)*hb + ((c.2:ℤ)-b.2)*ha
  · apply mul_left_cancel₀ hx
    linear_combination ((b.1:ℤ)-a.1)*hc - ((c.1:ℤ)-a.1)*hb + ((c.1:ℤ)-b.1)*ha

theorem trial_unsaturated {n : ℕ} (P : Policy) (m : Point → ℝ) {v w x : Point} (hn : v ≠ w)
    (hc : col v w x) (s : State n) (p : Chance) (hg : paperRule P m s x = some p) :
    occupation v w s.history < 2 := by
  classical
  have hl : (ledger P x s.history).phase = .live := by
    unfold paperRule compensatedRule probabilityRule at hg
    split at hg
    next h => exact h.1.1.1
    next => contradiction
  have ht := (compensatedRule_some (enabled P m) m (raw P) hg).1
  have hu := live_unblocked P x s.history hl ht
  apply Nat.lt_of_not_ge
  intro h
  have hcard : 1 < ((selected s.history).filter (col v w)).card := h
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  exact hu ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hab,
    col_of_same hn hc (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩

def Fresh : List Visit → Prop
  | [] => True
  | e::past => (e.result = .success → e.point ∉ selected past) ∧ Fresh past

theorem path_fresh {n : ℕ} {P : Policy} {m : Point → ℝ} {s o : State n} {order : List Point}
    (path : Path (paperRule P m) order s o) (hf : Fresh s.history) : Fresh o.history := by
  apply path.invariant (P := fun o => Fresh o.history) hf
  intro x s o st hi
  cases st with
  | skip | failure => exact ⟨by simp,hi⟩
  | success p hp _ =>
    refine ⟨fun _ h => ?_,hi⟩
    have ht := (compensatedRule_some (enabled P m) m (raw P) hp).1
    simp [tried_of_mem_selected h] at ht

theorem occupation_cons (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past) :
    occupation v w (e::past) = occupation v w past +
      (if e.result = .success ∧ col v w e.point then 1 else 0) := by
  classical
  by_cases he : e.result = .success
  · have hx : e.point ∉ ((selected past).filter (col v w)) := fun h => hf he (mem_filter.mp h).1
    by_cases hc : col v w e.point <;> simp [occupation,selected,he,hc,filter_insert,hx]
  · simp [occupation,selected,he]

private theorem fail_factor_ge_one (b : ℝ) (e : Visit) (he : e.result = .failure)
    (hb : 0 ≤ b ∧ b ≤ 1) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : 1 ≤ factor b e := by
  have ht := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  simp only [factor,he]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_nonneg hb.1 hp.1]

private theorem first_factor_ge_half (b : ℝ) (e : Visit) (he : e.result = .success)
    (hb : 0 ≤ b ∧ b ≤ 1/2) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : 1/2 ≤ factor b e := by
  have ht := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith [hb.2]) hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  simp only [factor,he]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_nonneg hb.1 hp.1,hb.2]

/-- Every failure increases F before saturation. A first success on a short
line can reduce it by at most a factor of two. -/
theorem unsaturated_factor (H : ℕ) (v w : Point) (past : List Visit)
    (hf : Fresh past) (hp : Half past) :
    (occupation v w past = 0 → 1 ≤ (lineTrace H v w past).F) ∧
      (occupation v w past = 1 → 1/2 ≤ (lineTrace H v w past).F) := by
  classical
  induction past with
  | nil => simp [occupation,selected,lineTrace]
  | cons e past ih =>
    have hj := occupation_cons v w e past hf.1
    obtain ⟨hpp,hp'⟩ := (half_cons _ _).mp hp
    obtain ⟨ih0,ih1⟩ := ih hf.2 hp'
    by_cases hh : e.result ≠ .skipped ∧ col v w e.point
    · have hskip := hh.1
      cases he : e.result with
      | skipped => contradiction
      | failure =>
        simp [he] at hj
        rw [hj]
        constructor
        · intro hz
          rw [lineTrace,ite_eq_left hh]
          simp only [hz,Nat.zero_lt_succ,ite_true]
          have hb : 0 ≤ (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ∧
              (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ≤ 1 := by split_ifs <;> norm_num
          have hge := ih0 hz
          exact hge.trans (le_mul_of_one_le_right (by linarith)
            (fail_factor_ge_one _ e he hb hpp))
        · intro hz
          rw [lineTrace,ite_eq_left hh]
          simp only [ite_true,hz,show (1:ℕ) < 2 by decide, Nat.one_ne_zero,ite_false]
          have hge := ih1 hz
          exact hge.trans (le_mul_of_one_le_right (by linarith)
            (fail_factor_ge_one 1 e he (by norm_num) hpp))
      | success =>
        simp [he,hh.2] at hj
        constructor
        · intro hz; omega
        · intro hz
          have hj0 : occupation v w past = 0 := by omega
          rw [lineTrace,ite_eq_left hh]
          simp only [ite_true,hj0,Nat.zero_lt_succ]
          have hb : 0 ≤ (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ∧
              (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ≤ 1/2 := by split_ifs <;> norm_num
          have hfac := first_factor_ge_half _ e he hb hpp
          exact (by simpa using
            mul_le_mul (ih0 hj0) hfac (by norm_num : (0:ℝ) ≤ 1/2) (by linarith [ih0 hj0]))
    · have hn : ¬(e.result = .success ∧ col v w e.point) := by
        intro h; exact hh ⟨by simp [h.1],h.2⟩
      simp [hn] at hj
      simpa only [lineTrace,hh,ite_false,hj] using And.intro ih0 ih1

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanLineLimit -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset

theorem lineTrace_before_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w)
    (hC : 0 ≤ lineMass n m v w + 1/Real.log n) (past : List Visit)
    (hc : ¬occurred (criterion n ε m) past) :
    (lineTrace 3 v w past).S ≤ lineMass n m v w + 1/Real.log n := by
  cases past with
  | nil => exact hC
  | cons e past =>
    have ht : ¬occurred (criterion n ε m) past := fun b => hc (Or.inr b)
    have hnb := fun b => hc (Or.inl ((criterion_test n ε m e past ht).mpr b))
    exact le_of_not_gt (fun b => hnb ⟨v,hv,w,hw,hn,Or.inl b⟩)

theorem lineTrace_overshoot {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w)
    (hC : 0 ≤ lineMass n m v w + 1/Real.log n) (β : ℝ) (hb : 0 ≤ β ∧ β ≤ 1/2)
    (hK : 1 < (criterion n ε m).limit) (order : List Point)
    (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ β)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    (lineTrace 3 v w o.history).S ≤ lineMass n m v w + 1/Real.log n + 2*β := by
  classical
  let P := criterion n ε m
  let C := lineMass n m v w + 1/Real.log n
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * P.limit ≤ β)
      (hf : Fresh s.history) (hh : Half s.history)
      (hs : (lineTrace 3 v w s.history).S ≤ C + 2*β) : (lineTrace 3 v w o.history).S ≤ C+2*β := by
    induction path with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      have hmass := hm x (List.mem_cons_self ..)
      have htry (p : Chance) (hg : paperRule P m s x = some p) : p.val ≤ β :=
        (trial_chance_le P m hK hmass.1 hg).trans hmass.2
      have hhalf (p : Chance) (hg : paperRule P m s x = some p) {d : Decision} :
          Half (⟨x,p.val,d⟩ :: s.history) :=
        (half_cons _ _).mpr ⟨⟨p.property.1,(htry p hg).trans hb.2⟩,hh⟩
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          (lineTrace 3 v w (⟨x,p.val,d⟩ :: s.history)).S ≤ C + 2*β := by
        by_cases hc : col v w x
        · have g : ¬occurred P s.history := by
            intro h
            have he := every_later_trial_skipped P m s h x
            simp [he] at hg
          have hpre := lineTrace_before_breach ε m v w hv hw hn hC s.history g
          have hocc := trial_unsaturated P m hn hc s p hg
          obtain ⟨h₀,h₁⟩ := unsaturated_factor 3 v w s.history hf hh
          have hF : 1/2 ≤ (lineTrace 3 v w s.history).F := by
            rcases (show occupation v w s.history = 0 ∨ occupation v w s.history = 1 by omega)
              with h | h
            · linarith [h₀ h]
            · exact h₁ h
          have hi : p.val/(lineTrace 3 v w s.history).F ≤ 2*β := by
            apply (div_le_iff₀ (by linarith : 0 < (lineTrace 3 v w s.history).F)).mpr
            linarith [mul_le_mul_of_nonneg_left hF (by linarith [hb.1] : 0 ≤ 2*β),htry p hg]
          simpa [lineTrace,hd,hc,C] using add_le_add hpre hi
        · simpa [lineTrace,hc] using hs
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
        (path_fresh (.cons step (.nil _)) hf)
      · cases step with
        | skip => exact (half_cons _ _).mpr ⟨by norm_num, hh⟩
        | failure p hg | success p hg _ => exact hhalf p hg
      · cases step with
        | skip => simpa [lineTrace] using hs
        | failure p hg => exact cb p .failure (by decide) hg
        | success p hg _ => exact cb p .success (by decide) hg
  exact run order (initial n) o path hm trivial (by simp [Half,initial]) (by
    change 0 ≤ C+2*β; dsimp [C]; linarith [hb.1])

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanLineRatio -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

def Ratios (H : ℕ) (v w : Point) (past : List Visit) : Prop :=
  let t := lineTrace H v w past
  let j := occupation v w past
  (lineHeight v w ≤ H → t.F * (2-t.S) = 2-(j:ℝ)) ∧
    (H < lineHeight v w → j < 2 → 1 ≤ t.S + 1/t.F)

private theorem affine_update {f s p b X A : ℝ} (hf : f ≠ 0) (hd : 1-b*p ≠ 0)
    (hprev : f*(2-s) = A) (ha : b*A = 1) :
    (f*((1-b*X)/(1-b*p)))*(2-(s+p/f)) = A-X := by
  calc
    _ = ((f*(2-s)-p)*(1-b*X))/(1-b*p) := by
      field_simp [hf,hd]; ring
    _ = _ := by
      rw [hprev,div_eq_iff hd]
      linear_combination (p-X)*ha

private theorem off_ratios (H : ℕ) (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past)
    (hh : ¬(e.result ≠ .skipped ∧ col v w e.point)) (h : Ratios H v w past) :
    Ratios H v w (e::past) := by
  have hno : ¬(e.result = .success ∧ col v w e.point) :=
    fun ht => hh ⟨by simp [ht.1],ht.2⟩
  have hj : occupation v w (e::past) = occupation v w past := by
    rw [occupation_cons _ _ _ _ hf,ite_eq_right hno,add_zero]
  have ht : lineTrace H v w (e::past) = lineTrace H v w past := by
    rw [lineTrace,ite_eq_right hh]
  simpa only [Ratios,ht,hj] using h

private theorem on_ratios (H : ℕ) (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past)
    (hg : Fresh past) (hhalf : Half past) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2)
    (hh : e.result ≠ .skipped ∧ col v w e.point) (hj : occupation v w past < 2)
    (hprev : Ratios H v w past) : Ratios H v w (e::past) := by
  let j := occupation v w past
  let t := lineTrace H v w past
  let X : ℝ := if e.result = .success then 1 else 0
  let b : ℝ := if j = 0 then (if lineHeight v w ≤ H then 1/2 else 0) else 1
  have hj' : j = 0 ∨ j = 1 := by dsimp [j]; omega
  have hfpos : 0 < t.F := by
    obtain ⟨h0,h1⟩ := unsaturated_factor H v w past hg hhalf
    rcases hj' with hz|hz
    · exact lt_of_lt_of_le zero_lt_one (h0 hz)
    · exact lt_of_lt_of_le (by norm_num) (h1 hz)
  have hF : (lineTrace H v w (e::past)).F = t.F * factor b e := by
    rw [lineTrace,ite_eq_left hh]; simp only [hj,ite_true]; rfl
  have hS : (lineTrace H v w (e::past)).S = t.S + e.chance/t.F := by
    rw [lineTrace,ite_eq_left hh]
  have hcnt := occupation_cons v w e past hf
  have hnum : (occupation v w (e::past) : ℝ) = (j:ℝ) + X := by
    rw [hcnt,Nat.cast_add]
    by_cases hw : e.result = .success <;> simp [j,X,hw,hh.2]
  have hb : 0 ≤ b ∧ b ≤ 1 := by dsimp [b]; split_ifs <;> norm_num
  have hd : 1-b*e.chance ≠ 0 := by
    have h := mul_le_mul_of_nonneg_right hb.2 hp.1; linarith [hp.2]
  have hfac : factor b e = (1-b*X)/(1-b*e.chance) := by
    cases he : e.result with
    | skipped => exact (hh.1 he).elim
    | success | failure => simp [factor,X,he]
  constructor
  · intro hs
    rw [hF,hS,hnum,hfac]
    have ha : b*(2-(j:ℝ)) = 1 := by rcases hj' with hz|hz <;> norm_num [b,hz,hs]
    simpa only [sub_add_eq_sub_sub] using affine_update (X := X) hfpos.ne' hd (hprev.1 hs) ha
  · intro hl hnext
    rw [hF,hS]
    have hi := hprev.2 hl hj
    change 1 ≤ t.S + 1/t.F at hi
    rcases hj' with hz|ho
    · have hb0 : b = 0 := by simp [b,hz,hl.not_ge]
      rw [hb0,factor_zero,mul_one]
      linarith [div_nonneg hp.1 hfpos.le]
    · have hnot : e.result ≠ .success := by
        intro he
        have hj1 : occupation v w past = 1 := ho
        simp [he,hh.2,hj1] at hcnt
        omega
      have he : e.result = .failure := by
        cases he : e.result <;> simp_all
      have hb1 : b = 1 := by simp [b,ho]
      have hd' : 1-e.chance ≠ 0 := by linarith [hp.2]
      have heq : t.S+e.chance/t.F + 1/(t.F*factor b e) = t.S + 1/t.F := by
        rw [hb1]
        simp only [factor,he,one_mul]
        field_simp [hfpos.ne',hd']
        ring
      rwa [heq]

/-- In every actual history, short lines have F(2-S)=2-N and a long
unsaturated line has S+1/F≥1. -/
theorem line_ratios {n : ℕ} (P : Policy) (m : Point → ℝ) (v w : Point) (hn : v ≠ w)
    (hK : 1 < P.limit) (order : List Point) (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ 1/2)
    (o : State n) (path : Path (paperRule P m) order (initial n) o) :
    Ratios P.H v w o.history := by
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ 1/2) (hf : Fresh s.history) (hp : Half s.history)
      (hs : Ratios P.H v w s.history) : Ratios P.H v w o.history := by
    induction path with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      have hmass := hm x (List.mem_cons_self ..)
      have htry (p : Chance) (hg : paperRule P m s x = some p) :
          0 ≤ p.val ∧ p.val ≤ 1/2 := ⟨p.property.1,paperRule_half P m hK hmass hg⟩
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          Ratios P.H v w (⟨x,p.val,d⟩ :: s.history) := by
        have hnew : d = .success → x ∉ selected s.history := by
          intro _ hx
          have ht := (compensatedRule_some (enabled P m) m (raw P) hg).1
          simp [tried_of_mem_selected hx] at ht
        by_cases hc : col v w x
        · exact on_ratios _ _ _ _ _ hnew hf hp (htry p hg) ⟨hd,hc⟩
            (trial_unsaturated P m hn hc s p hg) hs
        · exact off_ratios _ _ _ _ _ hnew (fun h => hc h.2) hs
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (path_fresh (.cons step (.nil _)) hf)
      · cases step with
        | skip => exact (half_cons _ _).mpr ⟨by norm_num,hp⟩
        | failure p hg | success p hg _ => exact (half_cons _ _).mpr ⟨htry p hg,hp⟩
      · cases step with
        | skip => exact off_ratios _ _ _ _ _ (by simp) (by simp) hs
        | failure p hg => exact cb p .failure (by decide) hg
        | success p hg _ => exact cb p .success (by decide) hg
  exact run order (initial n) o path hm trivial (by simp [initial,Half])
    (by norm_num [initial,Ratios,lineTrace,occupation,selected])

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanLineSpending -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset

private theorem snoc_path {n : ℕ} {rule : Rule n} {pre : List Point} {x : Point} {s o u : State n}
    (h : Path rule pre s o) (step : Step rule x o u) : Path rule (pre ++ [x]) s u := by
  induction h with
  | nil => exact .cons step (.nil _)
  | cons hs _ ih => exact .cons hs (ih step)

theorem factor_upper {H : ℕ} {v w : Point} {past : List Visit} {δ : ℝ} (hd : 0 < δ)
    (hr : Ratios H v w past) (hF : 0 < (lineTrace H v w past).F) (hj : occupation v w past < 2)
    (hs : lineHeight v w ≤ H → δ ≤ 2-(lineTrace H v w past).S)
    (hl : H < lineHeight v w → δ ≤ 1-(lineTrace H v w past).S) :
    (lineTrace H v w past).F ≤ 2/δ := by
  apply (le_div_iff₀ hd).mpr
  by_cases h : lineHeight v w ≤ H
  · have h₁ := mul_le_mul_of_nonneg_left (hs h) hF.le
    rw [hr.1 h] at h₁
    exact h₁.trans (sub_le_self _ (Nat.cast_nonneg _))
  · have h₁ := hr.2 (lt_of_not_ge h) hj
    have h₂ := hl (lt_of_not_ge h)
    have h₃ : δ ≤ 1 / (lineTrace H v w past).F := by linarith
    have h₄ := (le_div_iff₀ hF).mp h₃
    linarith only [h₄,show δ*(lineTrace H v w past).F = (lineTrace H v w past).F*δ from mul_comm ..]

/-- Every on-line trial sees F bounded by 2/δ where the previous S
threshold stays δ below two on a short line or one on a long line. -/
theorem pretrial_factor_bound {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w x : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (hc : col v w x)
    (δ : ℝ) (hd : 0 < δ) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ 3 → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : 3 < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (criterion n ε m).limit) (hm : ∀ y ∈ board n, 0 ≤ m y ∧
      m y * (criterion n ε m).limit ≤ 1/2) (pre : List Point) (hboard : ∀ y ∈ pre, y ∈ board n)
    (s : State n) (reach : Path (paperRule (criterion n ε m) m) pre (initial n) s)
    (p : Chance) (hg : paperRule (criterion n ε m) m s x = some p) :
    0 < (lineTrace 3 v w s.history).F ∧ (lineTrace 3 v w s.history).F ≤ 2/δ := by
  let P := criterion n ε m
  have hr := line_ratios P m v w hn hK pre (fun y hy => hm y (hboard y hy)) s reach
  have hq : ¬occurred P s.history := by
    intro h
    have he := every_later_trial_skipped P m s h x
    change paperRule P m s x = some p at hg
    simp [he] at hg
  have ht := lineTrace_before_breach ε m v w hv hw hn hC s.history hq
  have hj := trial_unsaturated P m hn hc s p hg
  have hf := path_fresh reach trivial
  have hp := path_half hK hm reach hboard (by simp [Half,initial])
  have hf' := unsaturated_factor 3 v w s.history hf hp
  have hpos : 0 < (lineTrace 3 v w s.history).F := by
    rcases (show occupation v w s.history = 0 ∨ occupation v w s.history = 1 by omega) with hz|hz
    · linarith [hf'.1 hz]
    · linarith [hf'.2 hz]
  exact ⟨hpos,factor_upper hd hr hpos hj (fun h => by linarith [hs h]) (fun h => by linarith [hl h])⟩

/-- Equation (7) for the actual line-trial probabilities. The line factor
in the mixed-moment fee is controlled by its pre-trial bound, and the sum
contains the final, possibly threshold-crossing trial. -/
theorem line_chance_budget {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (δ β : ℝ)
    (hd : 0 < δ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ 3 → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : 3 < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (criterion n ε m).limit) (hm : ∀ y ∈ board n,
      0 ≤ m y ∧ m y * (criterion n ε m).limit ≤ β) (order : List Point) (hboard : ∀ y ∈ order, y ∈ board n)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    Mixed.total (Mixed.lineChance v w) o.history ≤ (2/δ)*(lineMass n m v w + 1/Real.log n + 2*β) := by
  classical
  let P := criterion n ε m
  let charge := Mixed.total (Mixed.lineChance v w)
  let C := 2/δ
  have hhalf (y) (hy : y ∈ board n) := And.intro (hm y hy).1 ((hm y hy).2.trans hβ.2)
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hboard : ∀ y ∈ order, y ∈ board n) (pre : List Point) (hbpre : ∀ y ∈ pre, y ∈ board n)
      (reach : Path (paperRule P m) pre (initial n) s)
      (h₀ : charge s.history ≤ C*(lineTrace 3 v w s.history).S) :
      charge o.history ≤ C*(lineTrace 3 v w o.history).S := by
    induction path generalizing pre with
    | nil => exact h₀
    | @cons x tail s s' o step rest ih =>
      have hx := hboard x (List.mem_cons_self ..)
      have cb (p : Chance) (d : Decision) (htr : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          charge (⟨x,p.val,d⟩ :: s.history) ≤ C*(lineTrace 3 v w (⟨x,p.val,d⟩ :: s.history)).S := by
        by_cases hc : col v w x
        · obtain ⟨hf,hupper⟩ := pretrial_factor_bound ε m v w x hv hw hn hc δ hd hC hs hl hK
            hhalf pre hbpre s reach p hg
          have hinc : p.val ≤ C*(p.val/(lineTrace 3 v w s.history).F) := by
            rw [← mul_div_assoc,le_div_iff₀ hf]
            dsimp [C]
            simpa only [mul_comm p.val] using mul_le_mul_of_nonneg_right hupper p.property.1
          simpa [charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc,mul_add] using add_le_add h₀ hinc
        · simpa [charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc] using h₀
      apply ih (fun y hy => hboard y (List.mem_cons_of_mem _ hy)) (pre ++ [x])
        (fun y hy => by rcases List.mem_append.mp hy with h|h
                        · exact hbpre y h
                        · simpa only [List.mem_singleton.mp h] using hx)
        (snoc_path reach step)
      cases step with
      | skip => simpa [charge,Mixed.total,lineTrace] using h₀
      | failure p hg => exact cb p .failure (by decide) hg
      | success p hg _ => exact cb p .success (by decide) hg
  have he := run order (initial n) o path hboard [] (by simp) (.nil _) (by simp [charge,Mixed.total,lineTrace,initial])
  exact he.trans (mul_le_mul_of_nonneg_left (lineTrace_overshoot ε m v w hv hw hn hC β hβ hK order
    (fun y hy => hm y (hboard y hy)) o path) (by dsimp [C];positivity))

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanMomentSum -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset

/-- Distinct-site mixed moments suffice for a power of a sum. When a new
index repeats a previous one, use the pathwise bound b. At most k old
indices can be chosen at each extension, regardless of earlier choices. -/
theorem sum_moment {A : Type} [DecidableEq A] (T : Tree A) (S : Finset Point)
    (Y : Point → A → ℝ) (mass : Point → ℝ) (k : ℕ) {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hm : ∀ i ∈ S, 0 ≤ mass i)
    (hY : ∀ o ∈ T.support id, ∀ i ∈ S, 0 ≤ Y i o ∧ Y i o ≤ b)
    (mixed : ∀ U ⊆ S, U.card ≤ k →
      T.expect (fun o => ∏ i ∈ U, Y i o) ≤ J * ∏ i ∈ U, mass i) :
    T.expect (fun o => (∑ i ∈ S, Y i o)^k) ≤ J*((∑ i ∈ S, mass i) + k*b)^k := by
  classical
  let C := (∑ i ∈ S, mass i) + k*b
  have hC : 0 ≤ C := add_nonneg (sum_nonneg hm) (mul_nonneg (Nat.cast_nonneg _) hb)
  have extend (r : ℕ) (U : Finset Point) (hu : U ⊆ S) (hk : U.card + r ≤ k) :
      T.expect (fun o => (∏ i ∈ U, Y i o)*(∑ i ∈ S, Y i o)^r) ≤
        (J * ∏ i ∈ U, mass i) * C^r := by
    induction r generalizing U with
    | zero => simpa using mixed U hu (by omega)
    | succ r ih =>
      let y := fun o => ∑ i ∈ S, Y i o
      let g := fun o => ∏ i ∈ U, Y i o
      let D := (J * ∏ i ∈ U, mass i) * C^r
      have hD : 0 ≤ D := mul_nonneg (mul_nonneg hJ (prod_nonneg fun i hi => hm i (hu hi)))
        (pow_nonneg hC _)
      have hU := ih U hu (by omega)
      have term (i : Point) (hi : i ∈ S) :
          T.expect (fun o => (g o * Y i o) * (y o)^r) ≤
            D * (if i ∈ U then b else mass i) := by
        by_cases h : i ∈ U
        · rw [ite_eq_left h]
          calc
            _ ≤ T.expect (fun o => ((g o)*(y o)^r)*b) := by
              apply expect_mono_support
              intro o ho
              have hn : 0 ≤ g o * (y o)^r := mul_nonneg
                (prod_nonneg fun j hj => (hY o ho j (hu hj)).1)
                (pow_nonneg (sum_nonneg fun j hj => (hY o ho j hj).1) _)
              calc
                _ = (g o * (y o)^r) * Y i o := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (hY o ho i hi).2 hn
            _ = T.expect (fun o => g o * (y o)^r) * b := T.expect_scale _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right hU hb
        · rw [ite_eq_right h]
          have ht := ih (insert i U) (insert_subset hi hu) (by simp [h]; omega)
          have he : (fun o => (g o * Y i o) * y o ^ r) =
              (fun o => (∏ j ∈ insert i U, Y j o) * (∑ j ∈ S, Y j o)^r) := by
            funext o
            simp only [prod_insert h,g,y]
            ring
          rw [he]
          refine ht.trans_eq ?_
          simp only [prod_insert h,D]
          ring
      have hsplit : (fun o => (∏ i ∈ U, Y i o)*(∑ i ∈ S, Y i o)^(r+1)) =
          (fun o => ∑ i ∈ S, ((g o * Y i o)*(y o)^r)) := by
        funext o
        simp only [← sum_mul,← mul_sum,g,y,pow_succ]
        ring
      rw [hsplit,Tree.expect_sum]
      apply (sum_le_sum term).trans
      rw [← mul_sum]
      have hfloor :
          (∑ i ∈ S, if i ∈ U then b else mass i) ≤ C := by
        calc
          _ ≤ ∑ i ∈ S, ((if i ∈ U then b else 0) + mass i) := by
            apply sum_le_sum
            intro i hi
            split_ifs <;> linarith [hm i hi]
          _ = (U.card : ℝ)*b + ∑ i ∈ S, mass i := by
            rw [sum_add_distrib,← sum_filter]
            have hf : S.filter (fun i => i ∈ U) = U := by
              ext i
              simp only [mem_filter]
              exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
            rw [hf,sum_const,nsmul_eq_mul]
          _ ≤ C := by
            have hh : (U.card:ℝ) ≤ k := by exact_mod_cast (show U.card ≤ k by omega)
            dsimp [C]
            linarith [mul_le_mul_of_nonneg_right hh hb]
      exact (mul_le_mul_of_nonneg_left hfloor hD).trans_eq (by simp [D,pow_succ,mul_assoc])
  simpa [C] using extend k ∅ (empty_subset _) (by simp)
end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanLineMoment -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset

/-- Two distinct points on a carrier determine the same carrier. -/
theorem carrier_of_two {a b v w x : Point} (hv : Paper.col a b v) (hw : Paper.col a b w)
    (hne : v ≠ w) (hx : Paper.col v w x) : Paper.col a b x := by
  let A := (b.1:ℤ)-a.1
  let B := (b.2:ℤ)-a.2
  let u := (w.1:ℤ)-v.1
  let t := (w.2:ℤ)-v.2
  let p := (x.1:ℤ)-v.1
  let q := (x.2:ℤ)-v.2
  have h0 : A*t = B*u := by
    dsimp [A,B,t,u]
    unfold Paper.col at hv hw
    linear_combination hw-hv
  have h1 : u*q=t*p := hx
  have hh : A*q = B*p := by
    by_cases h : u = 0
    · have ht : t ≠ 0 := by
        intro ht
        apply hne
        apply Prod.ext <;> dsimp [u,t] at * <;> omega
      apply mul_left_cancel₀ ht
      linear_combination (q)*h0 + B*h1
    · apply mul_left_cancel₀ h
      linear_combination p*h0 + A*h1
  unfold Paper.col at hv ⊢
  dsimp [A,B,p,q] at hh
  linear_combination hv+hh

noncomputable def omitCarrier (a b : Point) : Mask := by
  classical exact fun _ x => decide (Paper.col a b x)

noncomputable def lineTerm (P : Paper.Policy) (m : Point → ℝ) (a b i : Point)
    (h : List Visit) : ℝ :=
  (if tried i h then stoppedWeight (untilTrial (masked P (omitCarrier a b)) i) h else 0)*m i

private theorem product_lineTerm (P : Paper.Policy) (m : Point → ℝ) (a b : Point)
    (U : Finset Point) (h : List Visit) :
    (∏ i ∈ U, lineTerm P m a b i h) =
      terminal U U ∅ m (masked P (omitCarrier a b)) h * ∏ i ∈ U, m i := by
  rw [terminal,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  cases ht : tried i h <;> simp [lineTerm,terminalObs,observable,hi,ht]

/-- Fixed-line high moment after deleting this line from every variable.
The sole pathwise input on the line terms is their pointwise bound b. -/
theorem line_sum_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (S : Finset Point) (hS : S ⊆ board n) (hcol : ∀ i ∈ S, Paper.col a b i)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ o ∈ (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).support id,
      ∀ i ∈ S, 0 ≤ lineTerm (Paper.criterion n ε m) m a b i o.history ∧
        lineTerm (Paper.criterion n ε m) m a b i o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (∑ i ∈ S, lineTerm (Paper.criterion n ε m) m a b i o.history)^k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*((∑ i ∈ S, m i) + k*B)^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let δ := (n:ℝ)^(-ε/2)+β
  have hδ : 0 ≤ δ := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ
  apply sum_moment T S (fun i o => lineTerm P m a b i o.history) m k hB (Real.exp_pos _).le
    (fun i _ => hm i) ht
  intro U hu hk
  have allow : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → ∀ x, Paper.col v w x →
      omitCarrier a b v x = false → omitCarrier a b w x = false → false = true := by
    intro v hv w hw hne x hx hm _
    have h := carrier_of_two (hcol v (hu hv)) (hcol w (hu hw)) hne hx
    simp [omitCarrier,h] at hm
  have hh := criterion_moment ε m small hm U U ∅ (hu.trans hS) (by simp) (omitCarrier a b)
    (by simp) order hboard β hβ hhalf hcap (fun _ => false) (fun _ => 0) allow (by simp)
  have he : T.expect (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history) ≤
      Real.exp (4 * (U.card.choose 2 : ℝ)*δ) := by
    simpa [T,P,δ,card_powersetCard,mul_assoc,mul_add] using hh
  have hrw : (fun o : State n => ∏ i ∈ U, lineTerm P m a b i o.history) =
      (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history * ∏ i ∈ U, m i) := by
    funext o
    exact product_lineTerm ..
  rw [hrw,Tree.expect_scale]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hm i)
  apply he.trans (Real.exp_le_exp.mpr ?_)
  have hc : (U.card.choose 2 : ℝ) ≤ k.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanLineAccounting -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)
open scoped Classical

private def primHeight (x y : ℕ) := max x y / x.gcd y

private theorem scale_height (a b k : ℕ) (hk : k ≠ 0) :
    primHeight (k*a) (k*b) = primHeight a b := by
  unfold primHeight
  rw [Nat.mul_max_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hk)]

private theorem equal_height {a b c d : ℕ} (h : a*d=b*c) (hn : a ≠ 0 ∨ b ≠ 0)
    (hn' : c ≠ 0 ∨ d ≠ 0) : primHeight a b = primHeight c d := by
  by_cases ha : a = 0
  · subst a
    have hb := hn.resolve_left (by simp)
    have hc : c = 0 := by simpa [hb] using h.symm
    subst c
    have hd := hn'.resolve_left (by simp)
    simp [primHeight,Nat.div_self (Nat.pos_of_ne_zero hb),Nat.div_self (Nat.pos_of_ne_zero hd)]
  · have hc : c ≠ 0 := by
      intro hh
      subst c
      simp [ha,hn'.resolve_left (by simp)] at h
    rw [← scale_height a b c hc,← scale_height c d a ha]
    rw [Nat.mul_comm c a, Nat.mul_comm c b, ← h]

theorem carrier_height {a b v x : Point} (hab : a ≠ b) (hvx : v ≠ x)
    (hv : Paper.col a b v) (hx : Paper.col a b x) :
    Paper.lineHeight v x = Paper.lineHeight a b := by
  let vx := (v.1:ℤ)-x.1
  let vy := (v.2:ℤ)-x.2
  let ax := (a.1:ℤ)-b.1
  let ay := (a.2:ℤ)-b.2
  have he : vx*ay = vy*ax := by
    dsimp [vx,ay,vy,ax]
    unfold Paper.col at hv hx
    linear_combination hv-hx
  apply equal_height
  · simpa only [Int.natAbs_mul] using congrArg Int.natAbs he
  · by_contra! h
    simp [Int.natAbs_eq_zero] at h
    exact hvx (Prod.ext (by omega) (by omega))
  · by_contra! h
    simp [Int.natAbs_eq_zero] at h
    exact hab (Prod.ext (by omega) (by omega))

theorem carrier_geom {a b v x : Point} (hab : a ≠ b) (hvx : v ≠ x)
    (hv : Paper.col a b v) (hx : Paper.col a b x) (H : ℕ) (h : List Visit) :
    Paper.geom H v h x = if Paper.occupation a b h = 0 then
      (if Paper.lineHeight a b ≤ H then 1/2 else 0) else 1 := by
  classical
  have he : Paper.occupied v x h ↔ Paper.occupation a b h ≠ 0 := by
    rw [Paper.occupation, ← Nat.pos_iff_ne_zero,Finset.card_pos]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact ⟨y,mem_filter.mpr ⟨hy,carrier_of_two hv hx hvx hy'⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      exact ⟨y,hy1,Paper.col_of_same hab hv hx hy2⟩
  simp only [Paper.geom,he,carrier_height hab hvx hv hx]
  split_ifs <;> simp_all

noncomputable def keptLine (P : Policy) (a b v : Point) (h : List Visit) : ℝ :=
  stoppedWeight (untilTrial (masked P (fun i x => !(omitCarrier a b i x))) v) h

noncomputable def share (P : Policy) (a b v : Point) : List Visit → ℝ
  | [] => 0
  | e :: past => share P a b v past +
      (if e.point = v ∧ e.result ≠ .skipped then e.chance / (Paper.lineTrace P.H a b past).F else 0)

private theorem kept_update (P : Policy) (a b v : Point) (h : List Visit) (e : Visit) :
    keptLine P a b v (e::h) = keptLine P a b v h * Paper.factor
      (untilTrial (masked P (fun i x => !(omitCarrier a b i x))) v h e.point) e := rfl

/-- While v is still live and untried, its deleted subproduct is exactly
the common line account before the current update. -/
private theorem kept_step {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (x : Point) (s o : State n)
    (he : Step (Paper.paperRule P m) x s o)
    (hi : (Paper.ledger P v s.history).phase = .live → tried v s.history = false →
      keptLine P a b v s.history = (Paper.lineTrace P.H a b s.history).F)
    (hl' : (Paper.ledger P v o.history).phase = .live) (ht' : tried v o.history = false) :
    keptLine P a b v o.history = (Paper.lineTrace P.H a b o.history).F := by
  classical
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p)
      (hl : (Paper.ledger P v (⟨x,p.val,d⟩ :: s.history)).phase = .live)
      (ht : tried v (⟨x,p.val,d⟩ :: s.history) = false) :
      keptLine P a b v (⟨x,p.val,d⟩ :: s.history) =
        (Paper.lineTrace P.H a b (⟨x,p.val,d⟩ :: s.history)).F := by
    have hprev := (Paper.live_step hl).1
    have ht0 := (Bool.or_eq_false_iff.mp ht).2
    have hvx : v ≠ x := by intro hh; simp [tried,hh,hd] at ht
    rw [kept_update,hi hprev ht0]
    by_cases hc : Paper.col a b x
    · have hocc := Paper.trial_unsaturated P m hab hc s p hp
      simp [Paper.lineTrace,hd,hc,hocc,untilTrial,hvx.symm,ht0,masked,omitCarrier,
        Paper.raw,hprev,carrier_geom hab hvx hv hc]
    · simp [Paper.lineTrace,hc,untilTrial,hvx.symm,ht0,masked,omitCarrier,Paper.factor_zero]
  cases he with
  | skip he =>
    rw [kept_update]
    simpa [Paper.factor,Paper.lineTrace] using hi (Paper.live_step hl').1 (by simpa [tried] using ht')
  | failure p hp => exact branch p .failure (by decide) hp hl' ht'
  | success p hp _ => exact branch p .success (by decide) hp hl' ht'



private structure AccountOk (P : Policy) (m : Point → ℝ) (a b v : Point) (β : ℝ)
    (h : List Visit) : Prop where
  kept : (Paper.ledger P v h).phase = .live → tried v h = false →
    keptLine P a b v h = (Paper.lineTrace P.H a b h).F
  equal : lineTerm P m a b v h = share P a b v h
  bounds : 0 ≤ lineTerm P m a b v h ∧ lineTerm P m a b v h ≤ 2*β

private theorem update_account {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (β : ℝ) (x : Point) (s o : State n)
    (he : Step (Paper.paperRule P m) x s o) (hf : Paper.Fresh s.history) (hh : Paper.Half s.history)
    (hcap : ∀ p : Chance, Paper.paperRule P m s x = some p → p.val ≤ β)
    (hi : AccountOk P m a b v β s.history) : AccountOk P m a b v β o.history := by
  classical
  suffices h : lineTerm P m a b v o.history = share P a b v o.history ∧
      0 ≤ lineTerm P m a b v o.history ∧ lineTerm P m a b v o.history ≤ 2*β from
    ⟨kept_step P m a b v hab hv x s o he hi.kept,h.1,h.2⟩
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
      let h := (⟨x,p.val,d⟩ : Visit)::s.history
      lineTerm P m a b v h = share P a b v h ∧
        0 ≤ lineTerm P m a b v h ∧ lineTerm P m a b v h ≤ 2*β := by
    dsimp only
    by_cases h : v = x
    · subst v
      obtain ⟨ht,hpw⟩ := compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp
      have hl : (Paper.ledger P x s.history).phase = .live := by
        unfold Paper.paperRule compensatedRule probabilityRule at hp
        split at hp
        next h => exact h.1.1.1
        next => contradiction
      have hn := Paper.trial_unsaturated P m hab hv s p hp
      have hF : 1/2 ≤ (Paper.lineTrace P.H a b s.history).F := by
        have hfb := Paper.unsaturated_factor P.H a b s.history hf hh
        rcases (show Paper.occupation a b s.history = 0 ∨ Paper.occupation a b s.history = 1 by omega)
          with h|h
        · linarith [hfb.1 h]
        · exact hfb.2 h
      have hkept := hi.kept hl ht
      have hsplit := factor_split P (omitCarrier a b) x s.history
      change _ = _ * keptLine P a b x s.history at hsplit
      have hfreeze := stoppedWeight_freeze (untilTrial (masked P (omitCarrier a b)) x)
        ⟨x,p.val,d⟩ s.history (by simp [untilTrial])
      have hterm : lineTerm P m a b x (⟨x,p.val,d⟩::s.history) =
          p.val/(Paper.lineTrace P.H a b s.history).F := by
        simp only [lineTerm,tried,decide_true,decide_eq_true hd,Bool.true_and,Bool.true_or,ite_true,hfreeze]
        rw [eq_div_iff (by linarith : (Paper.lineTrace P.H a b s.history).F ≠ 0),hpw,hsplit,hkept]
        ring
      have hz : share P a b x s.history = 0 := by simpa [lineTerm,ht] using hi.equal.symm
      rw [hterm]
      refine ⟨by simp [share,hd,hz],div_nonneg p.property.1 (by linarith),?_⟩
      apply (div_le_iff₀ (by linarith : 0 < (Paper.lineTrace P.H a b s.history).F)).mpr
      have hb : 0 ≤ β := p.property.1.trans (hcap p hp)
      nlinarith [hcap p hp,mul_nonneg hb (sub_nonneg.mpr hF)]
    · have hterm : lineTerm P m a b v (⟨x,p.val,d⟩::s.history) = lineTerm P m a b v s.history := by
        by_cases ht : tried v s.history = true
        · have hfz := stoppedWeight_freeze (untilTrial (masked P (omitCarrier a b)) v)
            ⟨x,p.val,d⟩ s.history (by simp [untilTrial,ht])
          simp [lineTerm,tried,h,ht,hfz]
        · simp [lineTerm,tried,h,ht]
      simpa [share,Ne.symm h,hterm] using And.intro hi.equal hi.bounds
  cases he with
  | skip he => simpa [lineTerm,tried,stoppedWeight,share] using And.intro hi.equal hi.bounds
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem path_lineTerm {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (β : ℝ) (hβ : 0 ≤ β) (hh : β ≤ 1/2)
    (hK : 1 < P.limit) (order : List Point) (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ β)
    (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    lineTerm P m a b v o.history = share P a b v o.history ∧
        0 ≤ lineTerm P m a b v o.history ∧ lineTerm P m a b v o.history ≤ 2*β := by
  have run (order : List Point) (s o : State n) (p : Path (Paper.paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ β)
      (hf : Paper.Fresh s.history) (hhist : Paper.Half s.history)
      (hi : AccountOk P m a b v β s.history) : AccountOk P m a b v β o.history := by
    induction p with
    | nil => exact hi
    | @cons x tail s s' o step rest ih =>
      have hm' := hm x (List.mem_cons_self ..)
      have cap (p : Chance) (hp : Paper.paperRule P m s x = some p) :=
        (Paper.trial_chance_le P m hK hm'.1 hp).trans hm'.2
      have hu := update_account P m a b v hab hv β x s s' step hf hhist cap hi
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) _ _ hu
      · exact Paper.path_fresh (Path.cons step (Path.nil s')) hf
      · cases step with
        | skip => exact (Paper.half_cons _ _).mpr ⟨by norm_num,hhist⟩
        | failure p hp | success p hp _ =>
          exact (Paper.half_cons _ _).mpr ⟨⟨p.property.1,(cap _ hp).trans hh⟩,hhist⟩
  have hi : AccountOk P m a b v β (initial n).history := by
    constructor
    · simp [initial,keptLine,stoppedWeight,Paper.lineTrace]
    · simp [initial,lineTerm,tried,share]
    · simp [initial,lineTerm,tried,hβ]
  have result := run order (initial n) o path hm (by trivial) (by simp [initial,Paper.Half]) hi
  exact ⟨result.equal,result.bounds⟩




private theorem share_sum {n : ℕ} (P : Policy) (a b : Point) (h : List Visit)
    (hb : ∀ e ∈ h, e.point ∈ board n) :
    (∑ i ∈ (board n).filter (Paper.col a b), share P a b i h) = (Paper.lineTrace P.H a b h).S := by
  classical
  induction h with
  | nil => simp [share,Paper.lineTrace]
  | cons e past ih =>
    have ih' := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    simp only [share,sum_add_distrib,ih']
    by_cases hd : e.result = .skipped
    · simp [hd,Paper.lineTrace]
    · have hboard := hb e (List.mem_cons_self ..)
      by_cases hc : Paper.col a b e.point <;> simp [hd,Paper.lineTrace,hc,hboard]

/-- Equation (118) for the actual cancellation test S, including the
last increment that triggers cancellation. The sitewise bound 2β and
every mixed-moment hypothesis have been discharged on the same scan. -/
theorem lineTrace_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S ^ k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        (Paper.lineMass n m a b + k*(2*β))^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let S := (board n).filter (Paper.col a b)
  have hS (i : Point) (hi : i ∈ S) : Paper.col a b i := (mem_filter.mp hi).2
  have hc (o : State n) (ho : o ∈ T.support id) (i : Point) (hi : i ∈ S) :=
    path_lineTerm P m a b i hab (hS i hi) β hβ hhalf small.1 order
      (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o (path_of_support _ _ _ _ ho)
  have high := line_sum_moment ε m small hm a b S (filter_subset _ _) hS order hboard
    β hβ hhalf hcap k (2*β) (by linarith) (fun o ho i hi => (hc o ho i hi).2)
  apply le_trans (expect_mono_support T ?_) high
  intro o ho
  have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
  have hb (e : Visit) (he : e ∈ o.history) : e.point ∈ board n := by
    have hh := List.mem_map_of_mem (f := Visit.point) he
    rw [path.history_points] at hh
    exact hboard _ (by simpa [initial] using hh)
  have equal : (Paper.lineTrace P.H a b o.history).S = ∑ i ∈ S, lineTerm P m a b i o.history := by
    rw [←share_sum P a b o.history hb]
    apply sum_congr rfl
    intro i hi
    exact (hc o ho i hi).1.symm
  exact le_of_eq (congrArg (fun z : ℝ => z^k) equal)

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanLemmaThree -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open scoped Classical

private theorem mass_swap (n : ℕ) (m : Point → ℝ) (v w : Point) :
    Paper.lineMass n m w v = Paper.lineMass n m v w := by
  classical
  unfold Paper.lineMass
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro _
  unfold Paper.col
  constructor <;> intro h <;> linear_combination -h

/-- Symmetric representing value for the joining line of a two-point set. -/
noncomputable def joinMass (n : ℕ) (m : Point → ℝ) (u : Finset Point) : ℝ :=
  (∑ v ∈ u, ∑ w ∈ u, if v = w then 0 else Paper.lineMass n m v w)/2

theorem joinMass_pair (n : ℕ) (m : Point → ℝ) {v w : Point} (h : v ≠ w) :
    joinMass n m {v,w} = Paper.lineMass n m v w := by
  simp [joinMass,h,Ne.symm h,mass_swap n m v w]

noncomputable def paysLine (mask : Mask) (u : Finset Point) : Bool := by
  classical exact decide (∃ v ∈ u, ∃ w ∈ u, v ≠ w ∧
    ∃ x, Paper.col v w x ∧ mask v x = false ∧ mask w x = false)

/-- Full finite mixed-moment bound of Lemma 3 on the actual stopped scan.
All assumptions concern deterministic masses, capacity margins and the
prechosen set of line deletions. -/
theorem finite_lemma_three {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (S required take : Finset Point) (hS : S ⊆ board n) (hpos : ∀ i ∈ take, 0 < m i)
    (mask : Mask) (htake : ∀ i ∈ take, ∀ x, mask i x = false)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hC : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => terminal S required take m (masked (Paper.criterion n ε m) mask) o.history) ≤
      Real.exp (4 * ∑ u ∈ S.powersetCard 2, ((n:ℝ)^(-ε/2) + β +
        if paysLine mask u then (2/δ)*(joinMass n m u + 1/Real.log n + 2*β) else 0)) := by
  classical
  apply criterion_moment ε m small hm S required take hS hpos mask htake order hboard
    β hβ.1 hβ.2 hcap (paysLine mask) (fun u => (2/δ)*(joinMass n m u + 1/Real.log n + 2*β))
  · intro v _ w _ h x hx hv hw
    exact decide_eq_true ⟨v,by simp,w,by simp,h,x,hx,hv,hw⟩
  · intro v hv w hw h _ o path
    rw [joinMass_pair n m h]
    exact Paper.line_chance_budget ε m v w (hS hv) (hS hw) h δ β hd hβ
      (hC v hv w hw h) (short v hv w hw h) (long v hv w hw h) small.1
      (fun x hx => ⟨hm x,hcap x hx⟩) order hboard o path

/-- Markov's inequality at any positive threshold for a single actual
running line test, with no probabilistic premises. Taking an even power
keeps it applicable to every real-valued integrand. -/
theorem lineTrace_tail {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => if t < (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
      Real.exp (4*((2*k).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        ((Paper.lineMass n m a b + (2*k:ℕ)*(2*β))/t)^(2*k) := by
  classical
  let T := scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)
  let Y := fun o : State n => (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S
  have high := lineTrace_moment ε m small hm a b hab order hboard β hβ hhalf hcap (2*k)
  have he := probability_le T (fun o => t < Y o) (fun o => Y o ^ (2*k))
    (pow_pos ht (2*k)) (fun o _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (fun o _ hh => pow_le_pow_left₀ ht.le hh.le _) high
  simpa only [div_pow,mul_div_assoc,T,Y] using he

end Wavefront.JointScan.Mixed
end Radial1505
