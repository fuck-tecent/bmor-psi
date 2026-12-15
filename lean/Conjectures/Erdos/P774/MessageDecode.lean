import Mathlib
import Conjectures.Erdos.P774.Defs
import Conjectures.Erdos.P774.NumericBounds

namespace Conjectures.Erdos.P774

noncomputable section

open scoped Classical

abbrev OutsideTable (P : Params) (i : Layer P) :=
  { j : Layer P // j ≠ i } → Trial P → Point P.A → Label P

abbrev LayerTable (P : Params) := Trial P → Point P.A → Label P

def tableSplit (P : Params) (i : Layer P) : Table P ≃ OutsideTable P i × LayerTable P where
  toFun C := (fun j => C j.val, C i)
  invFun pair j := if hj : j ≠ i then pair.1 ⟨j, hj⟩ else pair.2
  left_inv C := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  right_inv pair := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp

@[simp] theorem tableSplit_fst (P : Params) (i : Layer P) (C : Table P)
    (j : Layer P) (hj : j ≠ i) (t : Trial P) (x : Point P.A) :
    (tableSplit P i C).1 ⟨j, hj⟩ t x = C j t x := rfl

@[simp] theorem tableSplit_snd (P : Params) (i : Layer P) (C : Table P)
    (t : Trial P) (x : Point P.A) : (tableSplit P i C).2 t x = C i t x := rfl

abbrev Cell (P : Params) (u : ℕ) := Fin u × Trial P

structure Message (P : Params) (u v : ℕ) where
  cells : Finset (Cell P u)
  hcard : cells.card ≤ P.b ^ 2 * v
  annot : Cell P u → Label P × Bool
  hdefault : ∀ z, z ∉ cells → annot z = (⟨0, P.b_pos⟩, false)

variable {P : Params} {u v : ℕ}

private abbrev PaddedCells (P : Params) (u size : ℕ) :=
  { cells : Finset (Cell P u ⊕ Fin size) // cells.card = size }

private def padCells (μ : Message P u v) : PaddedCells P u (P.b ^ 2 * v) :=
  let extra := Finset.univ.map (Fin.castLEEmb (Nat.sub_le (P.b ^ 2 * v) μ.cells.card))
  ⟨μ.cells.disjSum extra, by
    rw [Finset.card_disjSum, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_of_le μ.hcard⟩

private def slotOrder {size : ℕ} (slots : PaddedCells P u size) : ↥slots.val ≃ Fin size :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe slots.val).trans slots.property)

private def slotValues {size : ℕ} (slots : PaddedCells P u size)
    (values : Cell P u → Label P × Bool) (idx : Fin size) : Label P × Bool :=
  Sum.elim values (fun _ => (⟨0, P.b_pos⟩, false)) ((slotOrder slots).symm idx).val

private def messageCode (μ : Message P u v) :
    PaddedCells P u (P.b ^ 2 * v) × (Fin (P.b ^ 2 * v) → Label P × Bool) :=
  (padCells μ, slotValues (padCells μ) μ.annot)

private theorem messageCode_injective : Function.Injective (messageCode (P := P) (u := u) (v := v)) := by
  intro left right heq
  obtain ⟨hslots, hvalues⟩ := Prod.mk.inj heq
  have hcells : left.cells = right.cells := by
    ext z
    have hmem : Sum.inl z ∈ (padCells left).val ↔ Sum.inl z ∈ (padCells right).val := by
      rw [hslots]
    simpa only [padCells, Finset.inl_mem_disjSum] using hmem
  have hannot : left.annot = right.annot := by
    funext z
    by_cases hz : z ∈ left.cells
    · let slot : ↥(padCells left).val := ⟨Sum.inl z, Finset.inl_mem_disjSum.mpr hz⟩
      rw [← hslots] at hvalues
      have hval := congrFun hvalues (slotOrder (padCells left) slot)
      simp only [slotValues, Equiv.symm_apply_apply] at hval
      exact hval
    · rw [left.hdefault z hz, right.hdefault z (hcells ▸ hz)]
  cases left
  cases right
  simp_all only

instance : Fintype (Message P u v) := Fintype.ofInjective messageCode messageCode_injective

theorem card_message_le (P : Params) (u v : ℕ) (hv : 1 ≤ v) (huv : u ≤ 2 * v) :
    (Fintype.card (Message P u v) : ℝ) ≤ Real.exp ((P.r : ℝ) * (v : ℝ)) := by
  let size := P.b ^ 2 * v
  have hcount : Fintype.card (Message P u v) ≤
      Nat.choose (2 * P.r * u + size) size * (2 * P.b) ^ size := by
    refine (Fintype.card_le_of_injective messageCode messageCode_injective).trans_eq ?_
    simp only [PaddedCells, Cell, Trial, Label, Fintype.card_prod, Fintype.card_finset_len,
      Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, size]
    rw [Nat.mul_comm u, Nat.mul_comm P.b 2]
  refine le_trans ?_ (message_count_bound P.m u v P.m_ge hv huv)
  exact_mod_cast hcount

def rankOf (L : List (Point P.A)) (x : Point P.A) : ℕ := L.idxOf x

def isMarkedAt (μ : Message P u v) (arrI : List (Point P.A)) (t : Trial P)
    (x : Point P.A) : Prop :=
  x ∈ arrI ∧ ∃ h : arrI.idxOf x < u, (⟨arrI.idxOf x, h⟩, t) ∈ μ.cells

def markedLabel (μ : Message P u v) (arrI : List (Point P.A)) (t : Trial P)
    (x : Point P.A) : Label P :=
  if h : arrI.idxOf x < u then (μ.annot (⟨arrI.idxOf x, h⟩, t)).1 else ⟨0, P.b_pos⟩

def markedBit (μ : Message P u v) (arrI : List (Point P.A)) (t : Trial P)
    (x : Point P.A) : Bool :=
  if h : arrI.idxOf x < u then (μ.annot (⟨arrI.idxOf x, h⟩, t)).2 else false

def projectState (P : Params) (i : Layer P) (u v : ℕ) (μ : Message P u v)
    (st : State P) : State P where
  arr := st.arr
  live j t := if j ≠ i then st.live j t
    else (st.live i t).filter (isMarkedAt μ (st.arr i.castSucc) t)

def decInitState (P : Params) (i : Layer P) (u v : ℕ) (μ : Message P u v) : State P :=
  projectState P i u v μ (initState P)

def decEligible (P : Params) (i : Layer P) (u v : ℕ) (Cout : OutsideTable P i)
    (μ : Message P u v) (st : State P) (row : Row P) : Prop :=
  if h : row.layer ≠ i then
    (∀ x ∈ supp row.f, x ∈ pop st row.layer ∧ x ∈ st.live row.layer row.trial ∧
      Cout ⟨row.layer, h⟩ row.trial x = row.label) ∧ HasExtWitness P (U st) row.layer row.f
  else
    (∀ x ∈ supp row.f, x ∈ pop st i ∧ x ∈ st.live i row.trial ∧
      isMarkedAt μ (st.arr i.castSucc) row.trial x ∧
      markedLabel μ (st.arr i.castSucc) row.trial x = row.label) ∧ HasExtWitness P (U st) i row.f

def decMoved (P : Params) (i : Layer P) (u v : ℕ) (μ : Message P u v)
    (st : State P) (row : Row P) : Finset (Point P.A) :=
  if row.layer ≠ i then moved st row
  else (supp row.f).filter fun x => markedBit μ (st.arr i.castSucc) row.trial x = true

def decCancelled (P : Params) (i : Layer P) (u v : ℕ) (μ : Message P u v)
    (st : State P) (row : Row P) (j : Layer P) : Finset (Point P.A) :=
  if row.layer ≠ i then cancelled st row j
  else if j = i then (supp row.f).filter fun x => markedBit μ (st.arr i.castSucc) row.trial x = false
  else ∅

def decApplyRow (P : Params) (i : Layer P) (u v : ℕ) (μ : Message P u v)
    (st : State P) (row : Row P) : State P :=
  let inc (j : Bin P) := if row.layer.succ = j then decMoved P i u v μ st row else ∅
  let arr' (j : Bin P) := st.arr j ++ (inc j).sort (· ≤ ·)
  { arr := arr'
    live := fun j t =>
      let base := (st.live j t \ inc j.succ) \
        (if t = row.trial then decCancelled P i u v μ st row j else ∅)
      if j ≠ i then base ∪ inc j.castSucc
      else base ∪ (inc j.castSucc).filter (isMarkedAt μ (arr' i.castSucc) t) }

def decNextStep (P : Params) (i : Layer P) (u v : ℕ) (Cout : OutsideTable P i)
    (μ : Message P u v) (st : State P) : Option (Row P × State P) :=
  let rows := Finset.univ.filter (decEligible P i u v Cout μ st)
  if h : rows.Nonempty then
    let row := rows.min' h
    some (row, decApplyRow P i u v μ st row)
  else none

def decRun (P : Params) (i : Layer P) (u v : ℕ) (Cout : OutsideTable P i)
    (μ : Message P u v) : ℕ → State P → State P
  | 0, st => st
  | n + 1, st =>
    match decNextStep P i u v Cout μ st with
    | none => st
    | some (_, after) => decRun P i u v Cout μ n after

def decodedState (P : Params) (i : Layer P) (u v : ℕ) (Cout : OutsideTable P i)
    (μ : Message P u v) : State P :=
  decRun P i u v Cout μ (maxSteps P + 1) (decInitState P i u v μ)

def decodedU (P : Params) (i : Layer P) (u v : ℕ) (Cout : OutsideTable P i)
    (μ : Message P u v) : Bin P → Finset (Point P.A) := U (decodedState P i u v Cout μ)

theorem List.idxOf_prefix {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} {x : α}
    (hp : xs <+: ys) (hx : x ∈ xs) : ys.idxOf x = xs.idxOf x := by
  obtain ⟨tail, rfl⟩ := hp
  exact List.idxOf_append_of_mem hx

variable {i : Layer P} {μ : Message P u v} {C : Table P} {row : Row P} {st st_end : State P}

private theorem mark_stable {xs ys : List (Point P.A)} {x : Point P.A} {t : Trial P}
    (hp : xs <+: ys) (hx : x ∈ xs) : isMarkedAt μ xs t x ↔ isMarkedAt μ ys t x := by
  unfold isMarkedAt
  rw [List.idxOf_prefix hp hx, and_iff_right hx, and_iff_right (hp.mem hx)]

structure ReplayStep (i : Layer P) (μ : Message P u v) (st_end : State P)
    (row : Row P) (st : State P) : Prop where
  grows : st.arr i.castSucc <+: st_end.arr i.castSucc
  live : ∀ t, st.live i t ⊆ pop st i
  hidden : row.layer = i → ¬ isTransferStep P st row →
    ∀ x ∈ supp row.f \ protectedSet st i, ¬ isMarkedAt μ (st.arr i.castSucc) row.trial x
  transfer : row.layer = i → isTransferStep P st row →
    ∀ x ∈ supp row.f, isMarkedAt μ (st.arr i.castSucc) row.trial x ∧
      markedLabel μ (st.arr i.castSucc) row.trial x = row.label ∧
      markedBit μ (st.arr i.castSucc) row.trial x = decide (x ∈ protectedSet st i)

private theorem same_state {before after : State P} (ha : before.arr = after.arr)
    (hl : ∀ j t, before.live j t = after.live j t) : before = after := by
  have he : before.live = after.live := funext fun j => funext (hl j)
  cases before
  cases after
  congr

private theorem hidden_project (hs : ReplayStep i μ st_end row st)
    (hi : row.layer = i) (hn : ¬ isTransferStep P st row) :
    projectState P i u v μ (applyRow P st row) = projectState P i u v μ st := by
  have hempty (bin : Bin P) : incoming st row bin = ∅ := by simp [incoming, moved, hn]
  have harr : (applyRow P st row).arr = st.arr := by funext bin; simp [applyRow, hempty]
  apply same_state
  · exact harr
  intro j t
  by_cases hj : j = i
  · subst j
    simp only [projectState, harr, ne_eq, not_true_eq_false, ite_false]
    by_cases ht : t = row.trial
    · subst t
      ext x
      simp only [applyRow, hempty, Finset.sdiff_empty, Finset.union_empty, cancelled, hi,
        ite_true, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hx.1, fun hc => hs.hidden hi hn x (Finset.mem_sdiff.mpr hc) hx.2⟩, hx.2⟩⟩
    · simp [applyRow, hempty, ht]
  · simp [projectState, hj, applyRow, hempty, cancelled, hi, Ne.symm hj]

private theorem decEligible_outside (hi : row.layer ≠ i) :
    decEligible P i u v (tableSplit P i C).1 μ (projectState P i u v μ st) row ↔
      Eligible P C st row := by
  rw [decEligible, dite_eq_left hi]
  simp only [projectState, ite_eq_left hi, tableSplit_fst]
  rfl

private theorem eligible_of_project (hp : st.arr i.castSucc <+: st_end.arr i.castSucc)
    (hlabel : ∀ x t, isMarkedAt μ (st_end.arr i.castSucc) t x →
      markedLabel μ (st_end.arr i.castSucc) t x = C i t x)
    (he : decEligible P i u v (tableSplit P i C).1 μ (projectState P i u v μ st) row) :
    Eligible P C st row := by
  by_cases hi : row.layer ≠ i
  · exact (decEligible_outside hi).mp he
  rw [decEligible, dite_eq_right hi] at he
  rw [Eligible, not_ne_iff.mp hi]
  refine ⟨?_, he.2⟩
  intro x hx
  obtain ⟨hpop, hlive, hmark, hval⟩ := he.1 x hx
  simp only [projectState, ne_eq, not_true_eq_false, ite_false, Finset.mem_filter] at hlive
  have hfinal := hlabel x row.trial ((mark_stable hp hlive.2.1).mp hlive.2)
  unfold markedLabel at hfinal
  rw [List.idxOf_prefix hp hlive.2.1] at hfinal
  exact ⟨hpop, hlive.1, hfinal.symm.trans hval⟩

private theorem visible_eligible (hs : ReplayStep i μ st_end row st)
    (he : Eligible P C st row) (hv : row.layer = i → isTransferStep P st row) :
    decEligible P i u v (tableSplit P i C).1 μ (projectState P i u v μ st) row := by
  by_cases hi : row.layer ≠ i
  · exact (decEligible_outside hi).mpr he
  rw [decEligible, dite_eq_right hi]
  have heq := not_ne_iff.mp hi
  rw [Eligible, heq] at he
  refine ⟨?_, he.2⟩
  intro x hx
  obtain ⟨hm, hval, _⟩ := hs.transfer heq (hv heq) x hx
  refine ⟨(he.1 x hx).1, ?_, hm, hval⟩
  simp only [projectState, ne_eq, not_true_eq_false, ite_false, Finset.mem_filter]
  exact ⟨(he.1 x hx).2.1, hm⟩

private theorem protected_outside (μ : Message P u v) (st : State P) {j : Layer P}
    (hj : j ≠ i) : protectedSet (projectState P i u v μ st) j = protectedSet st j := by
  simp only [protectedSet, liveTrials, projectState, ite_eq_left hj]
  rfl

private theorem visible_effects (hs : ReplayStep i μ st_end row st)
    (hv : row.layer = i → isTransferStep P st row) :
    decMoved P i u v μ (projectState P i u v μ st) row = moved st row ∧
    decCancelled P i u v μ (projectState P i u v μ st) row = cancelled st row := by
  by_cases hi : row.layer ≠ i
  · constructor
    · have hsame : isTransferStep P (projectState P i u v μ st) row ↔ isTransferStep P st row := by
        simp only [isTransferStep, protected_outside μ st hi]
      rw [decMoved, ite_eq_left hi]
      unfold moved
      by_cases ht : isTransferStep P st row
      · rw [ite_eq_left (hsame.mpr ht), ite_eq_left ht, protected_outside μ st hi]
      · rw [ite_eq_right (mt hsame.mp ht), ite_eq_right ht]
    · funext j
      by_cases hj : row.layer = j
      · subst j
        simp only [decCancelled, ite_eq_left hi, cancelled, protected_outside μ st hi]
      · simp only [decCancelled, ite_eq_left hi, cancelled, ite_eq_right hj]
  have heq := not_ne_iff.mp hi
  have hbit := hs.transfer heq (hv heq)
  constructor
  · rw [decMoved, ite_eq_right hi, moved, ite_eq_left (hv heq), heq]
    ext x
    rw [Finset.mem_filter, Finset.mem_inter]
    refine and_congr_right fun hx => ?_
    change markedBit μ (st.arr i.castSucc) row.trial x = true ↔ x ∈ protectedSet st i
    rw [(hbit x hx).2.2, decide_eq_true_eq]
  · funext j
    rw [decCancelled, ite_eq_right hi, cancelled, heq]
    by_cases hj : j = i
    · subst j
      ext x
      rw [ite_eq_left (Eq.refl i), ite_eq_left (Eq.refl i), Finset.mem_filter, Finset.mem_sdiff]
      refine and_congr_right fun hx => ?_
      change markedBit μ (st.arr i.castSucc) row.trial x = false ↔ x ∉ protectedSet st i
      rw [(hbit x hx).2.2, decide_eq_false_iff_not]
    · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj)]

private theorem filter_arrivals {α : Type} [DecidableEq α]
    (live gone lost added : Finset α) (old fresh : α → Prop) [DecidablePred old]
    [DecidablePred fresh] (h : ∀ x ∈ live, old x ↔ fresh x) :
    ((live.filter old \ gone) \ lost) ∪ added.filter fresh =
      (((live \ gone) \ lost) ∪ added).filter fresh := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  by_cases hx : x ∈ live
  · rw [h x hx]
    tauto
  · simp [hx]

private theorem visible_project (hs : ReplayStep i μ st_end row st)
    (hv : row.layer = i → isTransferStep P st row) :
    decApplyRow P i u v μ (projectState P i u v μ st) row =
      projectState P i u v μ (applyRow P st row) := by
  obtain ⟨hm, hc⟩ := visible_effects hs hv
  unfold decApplyRow
  rw [hm, hc]
  apply same_state
  · rfl
  intro j t
  by_cases hj : j ≠ i
  · simp only [projectState, ite_eq_left hj, applyRow, incoming]
  · have heq := not_ne_iff.mp hj
    subst j
    simp only [projectState, ite_eq_right hj, applyRow, incoming]
    apply filter_arrivals
    intro x hx
    have hmem : x ∈ st.arr i.castSucc := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hs.live t hx)).1
    exact mark_stable ⟨_, rfl⟩ hmem

private theorem next_minimum {after : State P} (hn : nextStep P C st = some (row, after)) :
    after = applyRow P st row ∧ Eligible P C st row ∧ ∀ other, Eligible P C st other → row ≤ other := by
  unfold nextStep at hn
  dsimp only at hn
  split at hn
  · rename_i hrows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
    exact ⟨rfl, (Finset.mem_filter.mp (Finset.min'_mem _ hrows)).2,
      fun other he => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ other, he⟩)⟩
  · contradiction

private theorem dec_next_minimum {Cout : OutsideTable P i}
    (he : decEligible P i u v Cout μ st row)
    (hmin : ∀ other, decEligible P i u v Cout μ st other → row ≤ other) :
    decNextStep P i u v Cout μ st = some (row, decApplyRow P i u v μ st row) := by
  let rows := Finset.univ.filter (decEligible P i u v Cout μ st)
  have hr : row ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hn : rows.Nonempty := ⟨row, hr⟩
  have hfirst : rows.min' hn = row := le_antisymm (Finset.min'_le _ _ hr)
    (hmin _ (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2)
  unfold decNextStep
  dsimp only
  rw [dite_eq_left hn]
  change some (rows.min' hn, decApplyRow P i u v μ st (rows.min' hn)) = _
  rw [hfirst]

private theorem terminal_project (hstop : nextStep P C st_end = none)
    (hlabel : ∀ x t, isMarkedAt μ (st_end.arr i.castSucc) t x →
      markedLabel μ (st_end.arr i.castSucc) t x = C i t x) (budget : ℕ) :
    decRun P i u v (tableSplit P i C).1 μ budget (projectState P i u v μ st_end) =
      projectState P i u v μ st_end := by
  have hn : decNextStep P i u v (tableSplit P i C).1 μ (projectState P i u v μ st_end) = none := by
    unfold decNextStep
    dsimp only
    split
    · rename_i hrows
      obtain ⟨other, hother⟩ := hrows
      have he := eligible_of_project (List.prefix_refl _) hlabel (Finset.mem_filter.mp hother).2
      have hex : (Finset.univ.filter (Eligible P C st_end)).Nonempty :=
        ⟨other, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      simp [nextStep, hex] at hstop
    · rfl
  cases budget with
  | zero => rfl
  | succ budget => rw [decRun, hn]

theorem lemma4_replay {fuel decFuel : ℕ} {st₀ : State P} {trace : List (Row P × State P)}
    (hrun : runTrace P C fuel st₀ = (trace, st_end)) (hstop : nextStep P C st_end = none)
    (hsteps : ∀ row st, (row, st) ∈ trace → ReplayStep i μ st_end row st)
    (hlabel : ∀ x t, isMarkedAt μ (st_end.arr i.castSucc) t x →
      markedLabel μ (st_end.arr i.castSucc) t x = C i t x)
    (hbudget : trace.length ≤ decFuel) :
    decRun P i u v (tableSplit P i C).1 μ decFuel (projectState P i u v μ st₀) =
      projectState P i u v μ st_end := by
  induction trace generalizing st₀ fuel decFuel with
  | nil =>
    have heq : st₀ = st_end := by
      cases fuel with
      | zero => exact (Prod.mk.inj hrun).2
      | succ fuel =>
        rw [runTrace] at hrun
        split at hrun
        · exact (Prod.mk.inj hrun).2
        · simp at hrun
    subst st₀
    exact terminal_project hstop hlabel decFuel
  | cons head tail ih =>
    cases fuel with
    | zero => simp [runTrace] at hrun
    | succ fuel =>
      rw [runTrace] at hrun
      split at hrun
      · simp at hrun
      · rename_i row after hn
        obtain ⟨hafter, he, hmin⟩ := next_minimum hn
        subst after
        simp only [Prod.mk.injEq, List.cons.injEq] at hrun
        obtain ⟨⟨rfl, htail⟩, hend⟩ := hrun
        have hs := hsteps row st₀ List.mem_cons_self
        have hr : runTrace P C fuel (applyRow P st₀ row) = (tail, st_end) := Prod.ext htail hend
        have replay (budget : ℕ) (hb : tail.length ≤ budget) :=
          ih (decFuel := budget) hr (fun other before hmem =>
            hsteps other before (List.mem_cons_of_mem _ hmem)) hb
        rw [List.length_cons] at hbudget
        by_cases hide : row.layer = i ∧ ¬ isTransferStep P st₀ row
        · rw [← hidden_project hs hide.1 hide.2]
          exact replay decFuel (by omega)
        · have hv : row.layer = i → isTransferStep P st₀ row := fun hi =>
            Classical.byContradiction fun hn => hide ⟨hi, hn⟩
          have hnext := dec_next_minimum (visible_eligible hs he hv) (fun other hel =>
            hmin other (eligible_of_project hs.grows hlabel hel))
          cases decFuel with
          | zero => omega
          | succ budget =>
            rw [decRun, hnext]
            simpa only [visible_project hs hv] using replay budget (by omega)

theorem lemma4_replay_U {fuel decFuel : ℕ} {st₀ : State P} {trace : List (Row P × State P)}
    (hrun : runTrace P C fuel st₀ = (trace, st_end)) (hstop : nextStep P C st_end = none)
    (hsteps : ∀ row st, (row, st) ∈ trace → ReplayStep i μ st_end row st)
    (hlabel : ∀ x t, isMarkedAt μ (st_end.arr i.castSucc) t x →
      markedLabel μ (st_end.arr i.castSucc) t x = C i t x)
    (hbudget : trace.length ≤ decFuel) :
    U (decRun P i u v (tableSplit P i C).1 μ decFuel (projectState P i u v μ st₀)) = U st_end := by
  rw [lemma4_replay hrun hstop hsteps hlabel hbudget]
  rfl

private theorem trace_budget (P : Params) (C : Table P) (fuel : ℕ) (st : State P) :
    (runTrace P C fuel st).1.length ≤ fuel := by
  induction fuel generalizing st with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [runTrace]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem lemma4_decodedU (hstop : nextStep P C (finalState P C) = none)
    (hsteps : ∀ row st, (row, st) ∈ finalTrace P C → ReplayStep i μ (finalState P C) row st)
    (hlabel : ∀ x t, isMarkedAt μ ((finalState P C).arr i.castSucc) t x →
      markedLabel μ ((finalState P C).arr i.castSucc) t x = C i t x) :
    decodedU P i u v (tableSplit P i C).1 μ = U (finalState P C) := by
  exact lemma4_replay_U (fuel := maxSteps P + 1) (st₀ := initState P) rfl hstop hsteps hlabel
    (trace_budget P C (maxSteps P + 1) (initState P))

end

end Conjectures.Erdos.P774
