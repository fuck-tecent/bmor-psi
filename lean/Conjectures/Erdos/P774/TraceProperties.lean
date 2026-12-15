import Mathlib
import Conjectures.Erdos.P774.Defs

namespace Conjectures.Erdos.P774

noncomputable section
open scoped Classical

private structure ValidState (P : Params) (st : State P) : Prop where
  arr_nodup : ∀ j, (st.arr j).Nodup
  U_zero : U st 0 = Finset.univ
  U_mono : ∀ i : Layer P, U st i.succ ⊆ U st i.castSucc
  live_sub_pop : ∀ i t, st.live i t ⊆ pop st i
  live_card_ge_r : ∀ i x, x ∈ pop st i → P.r ≤ (liveTrials st i x).card

variable {P : Params} {C : Table P} {st : State P} {row : Row P}

@[local simp] private theorem mem_liveTrials {i : Layer P} {t : Trial P} {x : Point P.A} :
    t ∈ liveTrials st i x ↔ x ∈ st.live i t := by simp [liveTrials]

@[local simp] private theorem U_initState (P : Params) (j : Bin P) :
    U (initState P) j = if j.val = 0 then Finset.univ else ∅ := by
  simp only [U, initState]
  split <;> simp

private theorem valid_initState (P : Params) : ValidState P (initState P) := by
  constructor
  · intro j
    simp only [initState]
    split <;> simp
  · simp
  · intro i
    simp
  · intro i t
    simp only [pop, U_initState, Fin.val_castSucc, Fin.val_succ]
    by_cases h : i.val = 0 <;> simp [initState, h]
  · intro i x hx
    by_cases h : i.val = 0
    · simp [liveTrials, initState, h, Trial]
      omega
    · simp [pop, h] at hx

private theorem arr_prefix_applyRow (P : Params) (st : State P) (row : Row P) (j : Bin P) :
    st.arr j <+: (applyRow P st row).arr j := ⟨_, rfl⟩

private theorem U_applyRow (P : Params) (st : State P) (row : Row P) (j : Bin P) :
    U (applyRow P st row) j = U st j ∪ incoming st row j := by
  simp [U, applyRow]

private theorem incoming_spec {j : Bin P} {x : Point P.A} (hx : x ∈ incoming st row j) :
    row.layer.succ = j ∧ x ∈ supp row.f ∧ x ∈ protectedSet st row.layer := by
  unfold incoming moved at hx
  split at hx
  · rename_i h
    split at hx
    · exact ⟨h, Finset.mem_inter.mp hx⟩
    · simp at hx
  · simp at hx

private theorem incoming_new {j : Bin P} {x : Point P.A} (hx : x ∈ incoming st row j) :
    x ∉ U st j := by
  obtain ⟨rfl, _, hp⟩ := incoming_spec hx
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2

private theorem departing_spec {i : Layer P} {x : Point P.A}
    (hx : x ∈ incoming st row i.succ) :
    x ∈ pop st i ∧ (liveTrials st i x).card ≤ P.r := by
  obtain ⟨he, _, hp⟩ := incoming_spec hx
  have eq : row.layer = i := Fin.ext (Nat.succ.inj (congrArg Fin.val he))
  subst i
  exact Finset.mem_filter.mp hp

private theorem cancel_spec (he : Eligible P C st row) {i : Layer P} {x : Point P.A}
    (hx : x ∈ cancelled st row i) : x ∈ pop st i ∧ row.trial ∈ liveTrials st i x ∧
      P.r < (liveTrials st i x).card := by
  unfold cancelled at hx
  split at hx
  · rename_i hi
    subst i
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hp, ht, _⟩ := he.1 x hs
    exact ⟨hp, mem_liveTrials.mpr ht, lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩)⟩
  · simp at hx

private theorem live_after (st : State P) (row : Row P) (i : Layer P) (x : Point P.A) :
    liveTrials (applyRow P st row) i x =
      if x ∈ incoming st row i.castSucc then Finset.univ
      else if x ∈ incoming st row i.succ then ∅
      else if x ∈ cancelled st row i then (liveTrials st i x).erase row.trial
      else liveTrials st i x := by
  ext t
  by_cases ht : t = row.trial <;> by_cases ha : x ∈ incoming st row i.castSucc <;>
    by_cases hb : x ∈ incoming st row i.succ <;> by_cases hc : x ∈ cancelled st row i <;>
    simp [applyRow, ht, ha, hb, hc]

private theorem valid_applyRow (hv : ValidState P st) (he : Eligible P C st row) :
    ValidState P (applyRow P st row) := by
  constructor
  · intro j
    apply List.nodup_append.mpr
    refine ⟨hv.arr_nodup j, Finset.sort_nodup _ _, ?_⟩
    intro x hx y hy heq
    subst y
    exact incoming_new (by simpa using hy : x ∈ incoming st row j) (by simpa [U] using hx)
  · rw [U_applyRow, hv.U_zero]
    ext
    simp
  · intro i
    rw [U_applyRow, U_applyRow]
    intro x hx
    apply Finset.mem_union_left
    rcases Finset.mem_union.mp hx with ho | hm
    · exact hv.U_mono i ho
    · exact (Finset.mem_sdiff.mp (departing_spec hm).1).1
  · intro i t x hx
    simp only [applyRow, Finset.mem_union, Finset.mem_sdiff] at hx
    simp only [pop, U_applyRow, Finset.mem_sdiff, Finset.mem_union]
    rcases hx with ⟨⟨ho, hn⟩, _⟩ | ha
    · obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hv.live_sub_pop i t ho)
      exact ⟨Or.inl hu, not_or.mpr ⟨hd, hn⟩⟩
    · have hn := incoming_new ha
      exact ⟨Or.inr ha, not_or.mpr ⟨fun h => hn (hv.U_mono i h),
        fun h => hn (Finset.mem_sdiff.mp (departing_spec h).1).1⟩⟩
  · intro i x hx
    simp only [pop, U_applyRow, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    rw [live_after, ite_eq_right hx.2.2]
    split
    · simp [Trial]
      omega
    · rename_i ha
      split
      · rename_i hc
        obtain ⟨_, ht, hlt⟩ := cancel_spec he hc
        rw [Finset.card_erase_of_mem ht]
        omega
      · exact hv.live_card_ge_r i x (Finset.mem_sdiff.mpr ⟨hx.1.resolve_right ha, hx.2.1⟩)

private def reserve (st : State P) (i : Layer P) (x : Point P.A) : ℕ :=
  if x ∈ U st i.castSucc then (liveTrials st i x).card else 2 * P.r

private def balance (st : State P) (i : Layer P) (x : Point P.A) : ℕ :=
  reserve st i x + if x ∈ U st i.succ then P.r else 0

private def charge (st : State P) (row : Row P) (i : Layer P) (x : Point P.A) : ℕ :=
  if x ∈ cancelled st row i then 1 else 0

private theorem reserve_change (hv : ValidState P st) (he : Eligible P C st row)
    (i : Layer P) (x : Point P.A) :
    reserve (applyRow P st row) i x + charge st row i x +
      (if x ∈ incoming st row i.succ then P.r else 0) = reserve st i x := by
  unfold reserve charge
  simp only [U_applyRow, Finset.mem_union, live_after]
  by_cases hd : x ∈ incoming st row i.succ
  · obtain ⟨hp, hb⟩ := departing_spec hd
    have hu := (Finset.mem_sdiff.mp hp).1
    have ha : x ∉ incoming st row i.castSucc := fun h => incoming_new h hu
    have hc : x ∉ cancelled st row i := fun h => (cancel_spec he h).2.2.not_ge hb
    have eq := le_antisymm hb (hv.live_card_ge_r i x hp)
    simp [ha, hd, hu, hc, eq]
  · by_cases hc : x ∈ cancelled st row i
    · obtain ⟨hp, ht, hlt⟩ := cancel_spec he hc
      have hu := (Finset.mem_sdiff.mp hp).1
      have ha : x ∉ incoming st row i.castSucc := fun h => incoming_new h hu
      simp [ha, hd, hc, hu, Finset.card_erase_of_mem ht]
      omega
    · by_cases ha : x ∈ incoming st row i.castSucc
      · simp [ha, hd, hc, incoming_new ha, Trial]
      · simp [ha, hd, hc]

private theorem balance_change (hv : ValidState P st) (he : Eligible P C st row)
    (i : Layer P) (x : Point P.A) :
    balance (applyRow P st row) i x + charge st row i x = balance st i x := by
  have h := reserve_change hv he i x
  unfold balance
  simp only [U_applyRow, Finset.mem_union]
  by_cases hd : x ∈ incoming st row i.succ
  · simp only [hd, incoming_new hd, or_true, ite_true, ite_false] at h ⊢
    omega
  · simp only [hd, or_false, ite_false] at h ⊢
    omega

private theorem potential_eq (hv : ValidState P st) :
    potential P st = ∑ i : Layer P, ∑ x : Point P.A, reserve st i x := by
  unfold potential
  apply Finset.sum_congr rfl
  intro i _
  have live_sum : (∑ t : Trial P, (st.live i t).card) =
      ∑ x : Point P.A, (liveTrials st i x).card := by
    calc
      _ = ∑ t : Trial P, ∑ x : Point P.A, if x ∈ st.live i t then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        have hu : Finset.univ.filter (fun x => x ∈ st.live i t) = st.live i t := by
          ext
          simp
        rw [← Finset.sum_filter, hu, Finset.sum_const, smul_eq_mul, mul_one]
      _ = _ := by rw [Finset.sum_comm]; simp [liveTrials]
  rw [live_sum, ← smul_eq_mul, ← Finset.sum_const]
  rw [show Finset.univ \ U st i.castSucc = Finset.univ.filter
    (fun x : Point P.A => x ∉ U st i.castSucc) by ext; simp, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ U st i.castSucc
  · simp [reserve, hx]
  · have hz : liveTrials st i x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      exact hx (Finset.mem_sdiff.mp (hv.live_sub_pop i t (mem_liveTrials.mp ht))).1
    simp [reserve, hx, hz]

private theorem reserve_init (P : Params) (i : Layer P) (x : Point P.A) :
    reserve (initState P) i x = 2 * P.r := by
  simp only [reserve, U_initState, Fin.val_castSucc]
  by_cases h : i.val = 0 <;> simp [initState, h, liveTrials, Trial]

private theorem potential_initState (P : Params) :
    potential P (initState P) = 2 * P.r * P.A.card * P.L := by
  rw [potential_eq (valid_initState P)]
  simp only [reserve_init, Finset.sum_const, Finset.card_univ, pointCard, Layer,
    Fintype.card_fin, smul_eq_mul]
  ring

private theorem removed_exists (row : Row P) (st : State P) :
    ∃ x, x ∈ cancelled st row row.layer ∨ x ∈ incoming st row row.layer.succ := by
  by_cases ht : isTransferStep P st row
  · have hp : (supp row.f ∩ protectedSet st row.layer).Nonempty := by
      by_contra hn
      have hz := Finset.not_nonempty_iff_eq_empty.mp hn
      have hs := Finset.card_pos.mpr row.hsupp
      simp only [isTransferStep, hz, Finset.card_empty, Nat.mul_zero] at ht
      omega
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, Or.inr (by simpa [incoming, moved, ht] using hx)⟩
  · by_contra! hn
    apply ht
    have hs : supp row.f ⊆ protectedSet st row.layer := by
      intro x hx
      by_contra hh
      exact (hn x).1 (by simp [cancelled, hx, hh])
    unfold isTransferStep
    rw [Finset.inter_eq_left.mpr hs]
    exact Nat.le_mul_of_pos_left _ (pow_pos P.b_pos _)

private theorem potential_applyRow_lt (hv : ValidState P st) (he : Eligible P C st row) :
    potential P (applyRow P st row) < potential P st := by
  rw [potential_eq (valid_applyRow hv he), potential_eq hv]
  have hle : ∀ i x, reserve (applyRow P st row) i x ≤ reserve st i x := by
    intro i x
    have := reserve_change hv he i x
    omega
  apply Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun x _ => hle i x)
  refine ⟨row.layer, Finset.mem_univ _, Finset.sum_lt_sum (fun x _ => hle _ x) ?_⟩
  obtain ⟨x, hx⟩ := removed_exists row st
  refine ⟨x, Finset.mem_univ _, ?_⟩
  have h := reserve_change hv he row.layer x
  have hr := P.r_pos
  rcases hx with hc | hd
  · simp [charge, hc] at h
    omega
  · rw [ite_eq_left hd] at h
    omega

private theorem nextStep_some {after : State P} (hs : nextStep P C st = some (row, after)) :
    Eligible P C st row ∧ after = applyRow P st row := by
  unfold nextStep at hs
  dsimp only at hs
  split at hs
  · rename_i hn
    have hm := Finset.min'_mem _ hn
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.1]
    exact ⟨(Finset.mem_filter.mp hm).2, hs.2.symm⟩
  · contradiction

private def cancellationCount (trace : List (Row P × State P)) (i : Layer P) (x : Point P.A) : ℕ :=
  (trace.filter fun step => decide (step.1.layer = i ∧
    x ∈ supp step.1.f \ protectedSet step.2 i)).length

private theorem count_cons (tail : List (Row P × State P)) (i : Layer P) (x : Point P.A) :
    cancellationCount ((row, st) :: tail) i x = cancellationCount tail i x + charge st row i x := by
  by_cases hi : row.layer = i
  · by_cases hx : x ∈ supp row.f \ protectedSet st i <;>
      simp only [cancellationCount, List.filter_cons, decide_eq_true_eq, charge, cancelled,
        hi, ite_true, true_and, hx, ite_false, List.length_cons, Nat.add_zero]
  · simp [cancellationCount, hi, charge, cancelled]

private theorem run_account (C : Table P) (n : ℕ) (hv : ValidState P st) :
    ValidState P (runTrace P C n st).2 ∧
    (∀ step ∈ (runTrace P C n st).1, Eligible P C step.2 step.1) ∧
    ∀ i x, balance (runTrace P C n st).2 i x +
      cancellationCount (runTrace P C n st).1 i x = balance st i x := by
  induction n generalizing st with
  | zero => simp [runTrace, hv, cancellationCount]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs, hv, cancellationCount]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨he, rfl⟩ := nextStep_some hs
      obtain ⟨hvalid, hsteps, hac⟩ := ih (valid_applyRow hv he)
      simp only [runTrace, hs, List.mem_cons]
      refine ⟨hvalid, ?_, ?_⟩
      · rintro step (rfl | hm)
        · exact he
        · exact hsteps step hm
      · intro i x
        rw [count_cons, ← Nat.add_assoc, hac, balance_change hv he]

private theorem row_eligible {s : Row P × State P} (hs : s ∈ finalTrace P C) :
    Eligible P C s.2 s.1 :=
  (run_account C (maxSteps P + 1) (valid_initState P)).2.1 s hs

private theorem departed_exact_r_cancellations (P : Params) (C : Table P) (i : Layer P) (x : Point P.A)
    (hx : x ∈ U (finalState P C) i.succ) : cancellationCount (finalTrace P C) i x = P.r := by
  have hv : ValidState P (finalState P C) := (run_account C (maxSteps P + 1) (valid_initState P)).1
  have hzero : liveTrials (finalState P C) i x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    exact (Finset.mem_sdiff.mp (hv.live_sub_pop i t (mem_liveTrials.mp ht))).2 hx
  have hf : balance (finalState P C) i x = P.r := by
    simp [balance, reserve, hx, hv.U_mono i hx, hzero]
  have hi : balance (initState P) i x = 2 * P.r := by simp [balance, reserve_init]
  have h : balance (finalState P C) i x + cancellationCount (finalTrace P C) i x =
      balance (initState P) i x := (run_account C (maxSteps P + 1) (valid_initState P)).2.2 i x
  omega

private theorem run_length (C : Table P) (fuel : ℕ) (hv : ValidState P st) :
    (runTrace P C fuel st).1.length ≤ potential P st := by
  induction fuel generalizing st with
  | zero => simp [runTrace]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨he, rfl⟩ := nextStep_some hs
      simp only [runTrace, hs, List.length_cons]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (valid_applyRow hv he))
        (potential_applyRow_lt hv he))

theorem finalTrace_length_le (P : Params) (C : Table P) :
    (finalTrace P C).length ≤ maxSteps P := by
  exact (run_length C (maxSteps P + 1) (valid_initState P)).trans (potential_initState P).le

private theorem run_prefix (C : Table P) (fuel : ℕ) (st : State P) (j : Bin P) :
    st.arr j <+: (runTrace P C fuel st).2.arr j ∧
      ∀ s ∈ (runTrace P C fuel st).1, s.2.arr j <+: (runTrace P C fuel st).2.arr j := by
  induction fuel generalizing st with
  | zero => simp [runTrace]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨_, rfl⟩ := nextStep_some hs
      obtain ⟨hp, ht⟩ := ih (applyRow P st r)
      have ha := (arr_prefix_applyRow P st r j).trans hp
      simp only [runTrace, hs, List.mem_cons]
      refine ⟨ha, ?_⟩
      rintro s (rfl | hm)
      · exact ha
      · exact ht s hm

theorem finalTrace_arr_prefix (P : Params) (C : Table P) {step : Row P × State P}
    (hmem : step ∈ finalTrace P C) (j : Bin P) : step.2.arr j <+: (finalState P C).arr j :=
  (run_prefix C (maxSteps P + 1) (initState P) j).2 step hmem

theorem finalTrace_U_sub (P : Params) (C : Table P) {step : Row P × State P}
    (hmem : step ∈ finalTrace P C) (j : Bin P) : U step.2 j ⊆ U (finalState P C) j := by
  intro x hx
  obtain ⟨ys, hy⟩ := finalTrace_arr_prefix P C hmem j
  simp only [U, List.mem_toFinset] at hx ⊢
  rw [← hy]
  exact List.mem_append_left _ hx

private theorem dead_after (r : Row P) {i : Layer P} {t : Trial P} {x : Point P.A}
    (hu : x ∈ U st i.castSucc) (hd : x ∉ st.live i t) :
    x ∈ U (applyRow P st r) i.castSucc ∧ x ∉ (applyRow P st r).live i t := by
  rw [U_applyRow]
  refine ⟨Finset.mem_union_left _ hu, ?_⟩
  intro hx
  rcases Finset.mem_union.mp hx with ho | ha
  · exact hd (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ho).1).1
  · exact incoming_new ha hu

theorem runTrace_dead_stays_dead (P : Params) (C : Table P) (fuel : ℕ) (st : State P)
    (i : Layer P) (t : Trial P) (x : Point P.A) (hu : x ∈ U st i.castSucc)
    (hd : x ∉ st.live i t) :
    (∀ s ∈ (runTrace P C fuel st).1, x ∈ U s.2 i.castSucc ∧ x ∉ s.2.live i t) ∧
      x ∈ U (runTrace P C fuel st).2 i.castSucc ∧ x ∉ (runTrace P C fuel st).2.live i t := by
  induction fuel generalizing st with
  | zero => simp [runTrace, hu, hd]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs, hu, hd]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨_, rfl⟩ := nextStep_some hs
      obtain ⟨ha, hb⟩ := dead_after r hu hd
      obtain ⟨ht, hf⟩ := ih _ ha hb
      simp only [runTrace, hs, List.mem_cons]
      refine ⟨?_, hf⟩
      rintro s (rfl | hm)
      · exact ⟨hu, hd⟩
      · exact ht s hm

def transferRows (P : Params) (C : Table P) (i : Layer P) : List (Row P × State P) :=
  (finalTrace P C).filter fun s => decide (s.1.layer = i ∧ isTransferStep P s.2 s.1)

def hiddenRows (P : Params) (C : Table P) (i : Layer P) (t : Trial P) (c : Label P) :
    List (Row P × State P) :=
  (finalTrace P C).filter fun s => decide (s.1.layer = i ∧ s.1.trial = t ∧ s.1.label = c ∧
    ¬ isTransferStep P s.2 s.1)

def allHiddenRows (P : Params) (C : Table P) (i : Layer P) : List (Row P × State P) :=
  (finalTrace P C).filter fun s => decide (s.1.layer = i ∧ ¬ isTransferStep P s.2 s.1)

variable {i : Layer P} {t : Trial P} {c : Label P} {s a b : Row P × State P}

theorem mem_transferRows : s ∈ transferRows P C i ↔
    s ∈ finalTrace P C ∧ s.1.layer = i ∧ isTransferStep P s.2 s.1 := by
  simp only [transferRows, List.mem_filter, decide_eq_true_eq]

theorem mem_hiddenRows : s ∈ hiddenRows P C i t c ↔
    s ∈ finalTrace P C ∧ s.1.layer = i ∧ s.1.trial = t ∧ s.1.label = c ∧
      ¬ isTransferStep P s.2 s.1 := by
  simp only [hiddenRows, List.mem_filter, decide_eq_true_eq]

theorem mem_allHiddenRows : s ∈ allHiddenRows P C i ↔
    s ∈ finalTrace P C ∧ s.1.layer = i ∧ ¬ isTransferStep P s.2 s.1 := by
  simp only [allHiddenRows, List.mem_filter, decide_eq_true_eq]

private def killed (s : Row P × State P) :=
  if isTransferStep P s.2 s.1 then supp s.1.f else supp s.1.f \ protectedSet s.2 s.1.layer

private theorem killed_dead (he : Eligible P C st row) {x : Point P.A}
    (hx : x ∈ killed (row, st)) :
    x ∈ U (applyRow P st row) row.layer.castSucc ∧
    x ∉ (applyRow P st row).live row.layer row.trial := by
  simp only [killed] at hx
  have hs : x ∈ supp row.f := by
    split at hx
    · exact hx
    · exact (Finset.mem_sdiff.mp hx).1
  have hu := (Finset.mem_sdiff.mp (he.1 x hs).1).1
  rw [U_applyRow]
  refine ⟨Finset.mem_union_left _ hu, ?_⟩
  intro h
  rcases Finset.mem_union.mp h with ho | ha
  · have hn : x ∉ cancelled st row row.layer := by
      simpa only [ite_true] using (Finset.mem_sdiff.mp ho).2
    have hp : x ∈ protectedSet st row.layer := by
      by_contra hh
      exact hn (by simp [cancelled, hs, hh])
    split at hx
    · rename_i ht
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ho).1).2
        (by simp [incoming, moved, ht, hs, hp])
    · exact (Finset.mem_sdiff.mp hx).2 hp
  · exact incoming_new ha hu

private theorem run_order (P : Params) (C : Table P) (fuel : ℕ) (st : State P) :
    (runTrace P C fuel st).1.Pairwise (fun a b =>
      ∀ x ∈ killed a, x ∉ b.2.live a.1.layer a.1.trial) := by
  induction fuel generalizing st with
  | zero => simp [runTrace]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨he, rfl⟩ := nextStep_some hs
      simp only [runTrace, hs, List.pairwise_cons]
      refine ⟨?_, ih _⟩
      intro later hm x hx
      obtain ⟨hu, hd⟩ := killed_dead he hx
      exact ((runTrace_dead_stays_dead P C n _ _ _ _ hu hd).1 later hm).2

private theorem pair_strengthen {α : Type} {l : List α} {R S : α → α → Prop}
    (h : l.Pairwise R) (p : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun b hb => p a (by simp) b (List.mem_cons_of_mem _ hb)
      (ha b hb), ih hl (fun b hb c hc => p b (List.mem_cons_of_mem _ hb) c
        (List.mem_cons_of_mem _ hc))⟩

private theorem pair_order {α : Type} {l : List α} {R : α → α → Prop} {a b : α}
    (h : l.Pairwise R) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | htail
    · exact Or.inl (hu b ((List.mem_cons.mp hb).resolve_left (Ne.symm hne)))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr (hu a htail)
    exact ih hl htail hb

private def separated (a b : Row P × State P) : Prop :=
  a.1.layer = b.1.layer → a.1.trial = b.1.trial → Disjoint (killed a) (supp b.1.f)

private theorem final_separated (P : Params) (C : Table P) :
    (finalTrace P C).Pairwise separated := by
  apply pair_strengthen (run_order P C (maxSteps P + 1) (initState P))
  intro a _ b hb h hi ht
  apply Finset.disjoint_left.mpr
  intro x hx hy
  apply h x hx
  rw [hi, ht]
  exact ((row_eligible hb).1 x hy).2.1

theorem transfer_cells_disjoint (P : Params) (C : Table P) (i : Layer P) :
    (transferRows P C i).Pairwise (fun a b => a.1.trial = b.1.trial →
      Disjoint (supp a.1.f) (supp b.1.f)) := by
  have h : (transferRows P C i).Pairwise separated := (final_separated P C).filter _
  apply pair_strengthen h
  intro a ha b hb hab ht
  obtain ⟨_, hai, hm⟩ := mem_transferRows.mp ha
  have hbi := (mem_transferRows.mp hb).2.1
  simpa only [killed, hm, ite_true] using hab (hai.trans hbi.symm) ht

theorem hidden_cancel_disjoint_transfer (ha : a ∈ allHiddenRows P C i)
    (hb : b ∈ transferRows P C i) (ht : b.1.trial = a.1.trial) {x : Point P.A}
    (hx : x ∈ supp a.1.f \ protectedSet a.2 i) : x ∉ supp b.1.f := by
  obtain ⟨ha, hai, han⟩ := mem_allHiddenRows.mp ha
  obtain ⟨hb, hbi, hbt⟩ := mem_transferRows.mp hb
  have hne : a ≠ b := by rintro rfl; exact han hbt
  intro hy
  rcases pair_order (final_separated P C) ha hb hne with h | h
  · exact Finset.disjoint_left.mp (h (hai.trans hbi.symm) ht.symm)
      (by simpa [killed, han, hai] using hx) hy
  · exact Finset.disjoint_left.mp (h (hbi.trans hai.symm) ht)
      (by simpa [killed, hbt] using hy) (Finset.mem_sdiff.mp hx).1

private theorem hidden_pairs {l : List (Row P × State P)} (hl : l.Pairwise separated)
    (hm : ∀ s ∈ l, s.1.layer = i ∧ s.1.trial = t ∧ ¬ isTransferStep P s.2 s.1) :
    l.Pairwise (fun a b => Disjoint (supp a.1.f \ protectedSet a.2 i)
      (supp b.1.f \ protectedSet b.2 i)) := by
  apply pair_strengthen hl
  intro a ha b hb h
  obtain ⟨hai, hat, han⟩ := hm a ha
  obtain ⟨hbi, hbt, _⟩ := hm b hb
  have hd := h (hai.trans hbi.symm) (hat.trans hbt.symm)
  simp only [killed, han, ite_false, hai] at hd
  exact hd.mono_right Finset.sdiff_subset

theorem hidden_cancels_pairwise_disjoint (P : Params) (C : Table P) (i : Layer P) (t : Trial P) :
    (((allHiddenRows P C i).filter fun s => decide (s.1.trial = t)).map
      (fun s => supp s.1.f \ protectedSet s.2 i)).Pairwise Disjoint := by
  rw [List.pairwise_map]
  apply hidden_pairs (t := t) (((final_separated P C).filter _).filter _)
  intro s hs
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hs
  obtain ⟨_, hi, hn⟩ := mem_allHiddenRows.mp hm
  exact ⟨hi, of_decide_eq_true ht, hn⟩

theorem hiddenRows_cancels_pairwise_disjoint (P : Params) (C : Table P) (i : Layer P)
    (t : Trial P) (c : Label P) :
    ((hiddenRows P C i t c).map (fun s => supp s.1.f \ protectedSet s.2 i)).Pairwise Disjoint := by
  rw [List.pairwise_map]
  apply hidden_pairs (t := t) ((final_separated P C).filter _)
  intro s hs
  obtain ⟨_, hi, ht, _, hn⟩ := mem_hiddenRows.mp hs
  exact ⟨hi, ht, hn⟩

theorem hiddenRows_valid (hs : s ∈ hiddenRows P C i t c) :
    s.1.layer = i ∧ ¬ isTransferStep P s.2 s.1 ∧ HasExtWitness P (U s.2) i s.1.f ∧
    (∀ j, U s.2 j ⊆ U (finalState P C) j) ∧ supp s.1.f ⊆ U s.2 i.castSucc := by
  obtain ⟨hm, hi, _, _, hn⟩ := mem_hiddenRows.mp hs
  have he := row_eligible hm
  refine ⟨hi, hn, hi ▸ he.2, finalTrace_U_sub P C hm, ?_⟩
  intro x hx
  rw [← hi]
  exact (Finset.mem_sdiff.mp (he.1 x hx).1).1

private theorem mem_fold_union {α : Type} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ u ∈ l, x ∈ u := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem card_fold_union {α : Type} [DecidableEq α] {l : List (Finset α)}
    (h : l.Pairwise Disjoint) : (l.foldr (· ∪ ·) (∅ : Finset α)).card = (l.map Finset.card).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    have hu : Disjoint u (l.foldr (· ∪ ·) ∅) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨v, hv, hmem⟩ := mem_fold_union.mp hy
      exact Finset.disjoint_left.mp (hd v hv) hx hmem
    simp only [List.foldr_cons, Finset.card_union_of_disjoint hu, ih ht, List.map_cons,
      List.sum_cons]

theorem hiddenRows_card_le (P : Params) (C : Table P) (i : Layer P) (t : Trial P) (c : Label P) :
    ((hiddenRows P C i t c).map (fun s => (supp s.1.f \ protectedSet s.2 i).card)).sum ≤
      (U (finalState P C) i.castSucc).card := by
  have h := card_fold_union (hiddenRows_cancels_pairwise_disjoint P C i t c)
  rw [List.map_map] at h
  rw [← show _ = ((hiddenRows P C i t c).map
    (fun s => (supp s.1.f \ protectedSet s.2 i).card)).sum from h]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_fold_union.mp hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
  obtain ⟨_, _, _, hsub, hsup⟩ := hiddenRows_valid hs
  exact hsub _ (hsup (Finset.mem_sdiff.mp hxu).1)

private theorem run_moved_count (P : Params) (C : Table P) (i : Layer P) (fuel : ℕ) (st : State P) :
    (((runTrace P C fuel st).1.filter fun s => decide (s.1.layer = i ∧ isTransferStep P s.2 s.1)).map
      (fun s => (supp s.1.f ∩ protectedSet s.2 i).card)).sum + (U st i.succ).card =
      (U (runTrace P C fuel st).2 i.succ).card := by
  induction fuel generalizing st with
  | zero => simp [runTrace]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none => simp [runTrace, hs]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨_, rfl⟩ := nextStep_some hs
      have hd : Disjoint (U st i.succ) (incoming st r i.succ) :=
        Finset.disjoint_left.mpr fun _ hx hy => incoming_new hy hx
      simp only [runTrace, hs, List.filter_cons, decide_eq_true_eq]
      rw [← ih (applyRow P st r), U_applyRow, Finset.card_union_of_disjoint hd]
      have he : r.layer.succ = i.succ ↔ r.layer = i :=
        ⟨fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)), fun h => congrArg Fin.succ h⟩
      by_cases hi : r.layer = i
      · by_cases ht : isTransferStep P st r <;>
          simp only [incoming, moved, hi, ht, true_and, ite_true, ite_false,
            List.map_cons, List.sum_cons, Finset.card_empty] <;> omega
      · simp only [incoming, he, hi, false_and, ite_false, Finset.card_empty, Nat.add_zero]

theorem transfer_moved_sum_eq (P : Params) (C : Table P) (i : Layer P) :
    ((transferRows P C i).map (fun s => (supp s.1.f ∩ protectedSet s.2 i).card)).sum =
      (U (finalState P C) i.succ).card := by
  have h := run_moved_count P C i (maxSteps P + 1) (initState P)
  have hz : U (initState P) i.succ = ∅ := by simp
  rw [hz, Finset.card_empty, Nat.add_zero] at h
  exact h

private def rowCells (s : Row P × State P) : Finset (Point P.A × Trial P) :=
  (supp s.1.f).image fun x => (x, s.1.trial)

private theorem mem_rowCells {x : Point P.A} :
    (x, t) ∈ rowCells s ↔ s.1.trial = t ∧ x ∈ supp s.1.f := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, hy⟩
  · rintro ⟨ht, hx⟩
    exact Finset.mem_image.mpr ⟨x, hx, Prod.ext rfl ht⟩

theorem transfer_cells_pairwise_disjoint (P : Params) (C : Table P) (i : Layer P) :
    ((transferRows P C i).map (fun s => (supp s.1.f).image
      (fun x => (x, s.1.trial)))).Pairwise Disjoint := by
  rw [List.pairwise_map]
  apply (transfer_cells_disjoint P C i).imp
  intro a b h
  apply Finset.disjoint_left.mpr
  rintro ⟨x, t⟩ hx hy
  obtain ⟨ha, hxa⟩ := mem_rowCells.mp hx
  obtain ⟨hb, hxb⟩ := mem_rowCells.mp hy
  exact Finset.disjoint_left.mp (h (ha.trans hb.symm)) hxa hxb

def markedCells (P : Params) (C : Table P) (i : Layer P) : Finset (Point P.A × Trial P) :=
  ((transferRows P C i).map (fun s => (supp s.1.f).image
    (fun x => (x, s.1.trial)))).foldr (· ∪ ·) ∅

theorem mem_markedCells {x : Point P.A} : (x, t) ∈ markedCells P C i ↔
    ∃ s ∈ transferRows P C i, s.1.trial = t ∧ x ∈ supp s.1.f := by
  change (x, t) ∈ ((transferRows P C i).map rowCells).foldr (· ∪ ·) ∅ ↔ _
  rw [mem_fold_union]
  constructor
  · rintro ⟨u, hu, hx⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    exact ⟨s, hs, mem_rowCells.mp hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨rowCells s, List.mem_map.mpr ⟨s, hs, rfl⟩, mem_rowCells.mpr hx⟩

theorem markedCells_unique {x : Point P.A} (h : (x, t) ∈ markedCells P C i) :
    ∃! s, s ∈ transferRows P C i ∧ s.1.trial = t ∧ x ∈ supp s.1.f := by
  obtain ⟨a, ha, ht, hx⟩ := mem_markedCells.mp h
  refine ⟨a, ⟨ha, ht, hx⟩, ?_⟩
  rintro b ⟨hb, hu, hy⟩
  by_contra hn
  rcases pair_order (transfer_cells_disjoint P C i) hb ha hn with hd | hd
  · exact Finset.disjoint_left.mp (hd (hu.trans ht.symm)) hy hx
  · exact Finset.disjoint_left.mp (hd (ht.trans hu.symm)) hx hy

theorem transfer_label_eq {x : Point P.A} (hs : s ∈ transferRows P C i)
    (ht : s.1.trial = t) (hx : x ∈ supp s.1.f) : s.1.label = C i t x := by
  obtain ⟨hm, hi, _⟩ := mem_transferRows.mp hs
  have he := row_eligible hm
  rw [← hi, ← ht]
  exact (he.1 x hx).2.2.symm

theorem markedCells_card_eq (P : Params) (C : Table P) (i : Layer P) :
    (markedCells P C i).card = ((transferRows P C i).map fun s => (supp s.1.f).card).sum := by
  unfold markedCells
  rw [card_fold_union (transfer_cells_pairwise_disjoint P C i), List.map_map]
  have h : ∀ s : Row P × State P, (rowCells s).card = (supp s.1.f).card := by
    intro s
    exact Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)
  change ((transferRows P C i).map (fun s => (rowCells s).card)).sum = _
  simp only [h]

theorem transfer_cells_card_le (P : Params) (C : Table P) (i : Layer P) :
    (markedCells P C i).card ≤ P.b ^ 2 * (U (finalState P C) i.succ).card := by
  rw [markedCells_card_eq, ← transfer_moved_sum_eq]
  have aux : ∀ l : List (Row P × State P), (∀ s ∈ l, s ∈ transferRows P C i) →
      (l.map (fun s => (supp s.1.f).card)).sum ≤
        P.b ^ 2 * (l.map (fun s => (supp s.1.f ∩ protectedSet s.2 i).card)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      obtain ⟨_, hi, ht⟩ := mem_transferRows.mp (hl a (by simp))
      unfold isTransferStep at ht
      rw [hi] at ht
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add ht (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
  exact aux _ fun _ h => h

def F_hidden (P : Params) (C : Table P) (i : Layer P) (t : Trial P) (c : Label P)
    (x : Point P.A) : ℤ :=
  ((hiddenRows P C i t c).map (fun s =>
    if x ∈ supp s.1.f \ protectedSet s.2 i then s.1.f x else 0)).sum

private def loss (i : Layer P) (s : Row P × State P) := supp s.1.f \ protectedSet s.2 i

private theorem single_loss (i : Layer P) (x : Point P.A) (l : List (Row P × State P))
    (h : (l.map (loss i)).Pairwise Disjoint) :
    let z := (l.map fun s => if x ∈ loss i s then s.1.f x else 0).sum
    ((∀ s ∈ l, x ∉ loss i s) ∧ z = 0) ∨ (∃ s ∈ l, x ∈ loss i s ∧ z = s.1.f x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases ih h.2 with ⟨hn, hz⟩ | ⟨s, hs, hx, hz⟩
    · by_cases ha : x ∈ loss i a
      · exact Or.inr ⟨a, by simp, ha, by simp [ha, hz]⟩
      · left
        refine ⟨?_, by simp [ha, hz]⟩
        rintro s hs
        rcases List.mem_cons.mp hs with rfl | hm
        · exact ha
        · exact hn s hm
    · have ha : x ∉ loss i a := fun hy =>
        Finset.disjoint_left.mp (h.1 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) hy hx
      exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hx, by simp [ha, hz]⟩

private theorem hidden_value (P : Params) (C : Table P) (i : Layer P) (t : Trial P)
    (c : Label P) (x : Point P.A) :
    ((∀ s ∈ hiddenRows P C i t c, x ∉ loss i s) ∧ F_hidden P C i t c x = 0) ∨
      ∃ s ∈ hiddenRows P C i t c, x ∈ loss i s ∧ F_hidden P C i t c x = s.1.f x :=
  single_loss i x _ (hiddenRows_cancels_pairwise_disjoint P C i t c)

theorem F_hidden_ternary (P : Params) (C : Table P) (i : Layer P) (t : Trial P)
    (c : Label P) (x : Point P.A) : F_hidden P C i t c x = -1 ∨
      F_hidden P C i t c x = 0 ∨ F_hidden P C i t c x = 1 := by
  rcases hidden_value P C i t c x with ⟨_, hz⟩ | ⟨s, _, _, he⟩
  · exact Or.inr (Or.inl hz)
  · rw [he]
    exact s.1.htern x

theorem F_hidden_support (P : Params) (C : Table P) (i : Layer P) (t : Trial P)
    (c : Label P) (x : Point P.A) (hx : F_hidden P C i t c x ≠ 0) :
    x ∈ U (finalState P C) i.castSucc ∧ C i t x = c := by
  rcases hidden_value P C i t c x with ⟨_, hz⟩ | ⟨s, hs, hm, _⟩
  · exact (hx hz).elim
  obtain ⟨ha, hi, ht, hc, _⟩ := mem_hiddenRows.mp hs
  obtain ⟨_, _, _, hu, hp⟩ := hiddenRows_valid hs
  have hsupp := (Finset.mem_sdiff.mp hm).1
  refine ⟨hu _ (hp hsupp), ?_⟩
  have he := row_eligible ha
  rw [← hi, ← ht, ← hc]
  exact (he.1 x hsupp).2.2

theorem F_hidden_disjoint (P : Params) (C : Table P) (i : Layer P) (t : Trial P)
    {c d : Label P} (hne : c ≠ d) : Disjoint (supp (F_hidden P C i t c))
      (supp (F_hidden P C i t d)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((F_hidden_support P C i t c x (mem_supp.mp hx)).2.symm.trans
    (F_hidden_support P C i t d x (mem_supp.mp hy)).2)

theorem F_hidden_card_eq (P : Params) (C : Table P) (i : Layer P) (t : Trial P) (c : Label P) :
    (Finset.univ.filter fun x => F_hidden P C i t c x ≠ 0).card =
      ((hiddenRows P C i t c).map fun s => (supp s.1.f \ protectedSet s.2 i).card).sum := by
  have he : (Finset.univ.filter fun x => F_hidden P C i t c x ≠ 0) =
      ((hiddenRows P C i t c).map (loss i)).foldr (· ∪ ·) (∅ : Finset (Point P.A)) := by
    ext x
    rw [Finset.mem_filter, mem_fold_union]
    rcases hidden_value P C i t c x with ⟨hn, hz⟩ | ⟨s, hs, hx, hv⟩
    · constructor
      · exact fun h => (h.2 hz).elim
      · rintro ⟨u, hu, hxu⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
        exact (hn s hs hxu).elim
    · have hne := mem_supp.mp (Finset.mem_sdiff.mp hx).1
      exact ⟨fun _ => ⟨loss i s, List.mem_map.mpr ⟨s, hs, rfl⟩, hx⟩,
        fun _ => ⟨Finset.mem_univ _, hv.symm ▸ hne⟩⟩
  rw [he, card_fold_union (show ((hiddenRows P C i t c).map (loss i)).Pairwise Disjoint from
    hiddenRows_cancels_pairwise_disjoint P C i t c), List.map_map]
  rfl

private theorem split_by_color (P : Params) (l : List (Row P × State P))
    (w : Row P × State P → ℕ) :
    (∑ t : Trial P, ∑ c : Label P, ((l.filter fun s =>
      decide (s.1.trial = t ∧ s.1.label = c)).map w).sum) = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have aux (t : Trial P) (c : Label P) :
        (((a :: l).filter fun s => decide (s.1.trial = t ∧ s.1.label = c)).map w).sum =
          (if a.1.trial = t then if a.1.label = c then w a else 0 else 0) +
          ((l.filter fun s => decide (s.1.trial = t ∧ s.1.label = c)).map w).sum := by
      by_cases ht : a.1.trial = t <;> by_cases hc : a.1.label = c <;>
        simp only [List.filter_cons, decide_eq_true_eq, ht, hc, true_and, false_and,
          ite_true, ite_false, List.map_cons, List.sum_cons, zero_add]
    simp only [aux, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single_of_mem a.1.trial (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]

theorem F_hidden_card_sum (P : Params) (C : Table P) (i : Layer P) :
    (∑ t : Trial P, ∑ c : Label P, (Finset.univ.filter fun x => F_hidden P C i t c x ≠ 0).card) =
      ((allHiddenRows P C i).map fun s => (supp s.1.f \ protectedSet s.2 i).card).sum := by
  have hf (t : Trial P) (c : Label P) : hiddenRows P C i t c =
      (allHiddenRows P C i).filter (fun s => decide (s.1.trial = t ∧ s.1.label = c)) := by
    unfold hiddenRows allHiddenRows
    rw [List.filter_filter]
    congr 1
    funext s
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto
  simp only [F_hidden_card_eq, hf]
  exact split_by_color P _ _

private theorem count_loss (l : List (Row P × State P)) (i : Layer P) (x : Point P.A) :
    cancellationCount (s :: l) i x = cancellationCount l i x +
      if s.1.layer = i ∧ x ∈ loss i s then 1 else 0 := by
  unfold cancellationCount loss
  rw [List.filter_cons]
  simp only [decide_eq_true_eq]
  split <;> simp_all only [List.length_cons, Nat.add_zero]

private theorem charge_bound (l : List (Row P × State P)) (i : Layer P) (V : Finset (Point P.A)) :
    (∑ x ∈ V, cancellationCount l i x) ≤
      (((l.filter fun s => decide (s.1.layer = i ∧ isTransferStep P s.2 s.1)).map
        fun s => (supp s.1.f).card).sum) +
      (((l.filter fun s => decide (s.1.layer = i ∧ ¬ isTransferStep P s.2 s.1)).map
        fun s => (loss i s).card).sum) := by
  induction l with
  | nil => simp [cancellationCount]
  | cons a l ih =>
    simp only [count_loss, Finset.sum_add_distrib, List.filter_cons, decide_eq_true_eq]
    by_cases hi : a.1.layer = i
    · have hle : (∑ x ∈ V, if x ∈ loss i a then 1 else 0) ≤ (loss i a).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
      have hsub : (loss i a).card ≤ (supp a.1.f).card := Finset.card_le_card Finset.sdiff_subset
      by_cases ht : isTransferStep P a.2 a.1 <;>
        simp only [hi, ht, true_and, not_true_eq_false, not_false_eq_true, ite_true,
          ite_false, List.map_cons, List.sum_cons] <;> omega
    · simpa only [hi, false_and, ite_false, Finset.sum_const_zero, Nat.add_zero] using ih

theorem F_hidden_total_card (P : Params) (C : Table P) (i : Layer P) :
    (P.r * (U (finalState P C) i.succ).card : ℝ) / 2 ≤
      ∑ t : Trial P, ∑ c : Label P,
        ((Finset.univ.filter (fun x => F_hidden P C i t c x ≠ 0)).card : ℝ) := by
  let V := U (finalState P C) i.succ
  have hc : (∑ x ∈ V, cancellationCount (finalTrace P C) i x) = P.r * V.card := by
    rw [Finset.sum_congr rfl (fun x h => departed_exact_r_cancellations P C i x h),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hbound : P.r * V.card ≤ (markedCells P C i).card +
      ∑ t : Trial P, ∑ c : Label P, (Finset.univ.filter fun x => F_hidden P C i t c x ≠ 0).card := by
    rw [← hc, markedCells_card_eq, F_hidden_card_sum]
    exact charge_bound (finalTrace P C) i V
  have hb : 2 * P.b ^ 2 ≤ P.r := by
    have h2 : 2 ≤ P.b ^ 2 := le_trans P.b_ge_two (by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ P.b_pos)
    calc
      _ ≤ P.b ^ 2 * P.b ^ 2 := Nat.mul_le_mul_right _ h2
      _ = P.r := by rw [← pow_add]; rfl
  have hm : 2 * (markedCells P C i).card ≤ P.r * V.card := by
    apply le_trans (Nat.mul_le_mul_left 2 (transfer_cells_card_le P C i))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have hnat : P.r * V.card ≤ (∑ t : Trial P, ∑ c : Label P,
      (Finset.univ.filter fun x => F_hidden P C i t c x ≠ 0).card) * 2 := by omega
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast hnat

end

end Conjectures.Erdos.P774
