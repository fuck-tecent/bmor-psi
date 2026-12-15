import Mathlib
import Conjectures.Erdos.P774.Defs

namespace Conjectures.Erdos.P774

noncomputable section
open scoped Classical

structure ValidState (P : Params) (st : State P) : Prop where
  arr_nodup : ∀ j, (st.arr j).Nodup
  U_zero : U st 0 = Finset.univ
  U_mono : ∀ i : Layer P, U st i.succ ⊆ U st i.castSucc
  live_sub_pop : ∀ i t, st.live i t ⊆ pop st i
  live_card_ge_r : ∀ i x, x ∈ pop st i → P.r ≤ (liveTrials st i x).card

variable {P : Params} {C : Table P} {st : State P} {row : Row P}

@[simp] theorem mem_liveTrials {i : Layer P} {t : Trial P} {x : Point P.A} :
    t ∈ liveTrials st i x ↔ x ∈ st.live i t := by simp [liveTrials]

@[simp] theorem U_initState (P : Params) (j : Bin P) :
    U (initState P) j = if j.val = 0 then Finset.univ else ∅ := by
  simp only [U, initState]
  split <;> simp

theorem valid_initState (P : Params) : ValidState P (initState P) := by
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

theorem arr_prefix_applyRow (P : Params) (st : State P) (row : Row P) (j : Bin P) :
    st.arr j <+: (applyRow P st row).arr j := ⟨_, rfl⟩

theorem U_applyRow (P : Params) (st : State P) (row : Row P) (j : Bin P) :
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

theorem valid_applyRow (hv : ValidState P st) (he : Eligible P C st row) :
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

theorem potential_initState (P : Params) :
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

theorem potential_applyRow_lt (hv : ValidState P st) (he : Eligible P C st row) :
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

theorem nextStep_some {after : State P} (hs : nextStep P C st = some (row, after)) :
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

theorem nextStep_none (hs : nextStep P C st = none) : ∀ r, ¬ Eligible P C st r := by
  unfold nextStep at hs
  dsimp only at hs
  split at hs
  · contradiction
  · rename_i hn
    exact fun r hr => hn ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩

def cancellationCount (trace : List (Row P × State P)) (i : Layer P) (x : Point P.A) : ℕ :=
  (trace.filter fun step => decide (step.1.layer = i ∧
    x ∈ supp step.1.f \ protectedSet step.2 i)).length

private theorem count_cons (tail : List (Row P × State P)) (i : Layer P) (x : Point P.A) :
    cancellationCount ((row, st) :: tail) i x = cancellationCount tail i x + charge st row i x := by
  by_cases hi : row.layer = i
  · by_cases hx : x ∈ supp row.f \ protectedSet st i <;>
      simp only [cancellationCount, List.filter_cons, decide_eq_true_eq, charge, cancelled,
        hi, ite_true, true_and, hx, ite_false, List.length_cons, Nat.add_zero]
  · simp [cancellationCount, hi, charge, cancelled]

private structure TraceFacts (P : Params) (C : Table P) (n : ℕ) (st : State P) : Prop where
  valid : ValidState P (runTrace P C n st).2
  stops : potential P st < n → ∀ r, ¬ Eligible P C (runTrace P C n st).2 r
  steps : ∀ step ∈ (runTrace P C n st).1, ValidState P step.2 ∧ Eligible P C step.2 step.1
  prefix_arr : ∀ j, st.arr j <+: (runTrace P C n st).2.arr j
  accounts : ∀ i x, balance (runTrace P C n st).2 i x +
    cancellationCount (runTrace P C n st).1 i x = balance st i x

private theorem trace_facts (C : Table P) (n : ℕ) (hv : ValidState P st) : TraceFacts P C n st := by
  induction n generalizing st with
  | zero =>
    constructor
    · exact hv
    · intro h
      omega
    · simp [runTrace]
    · intro j
      exact List.prefix_refl _
    · simp [runTrace, cancellationCount]
  | succ n ih =>
    cases hs : nextStep P C st with
    | none =>
      constructor
      · simpa [runTrace, hs] using hv
      · intro _
        simpa [runTrace, hs] using nextStep_none hs
      · simp [runTrace, hs]
      · simp [runTrace, hs]
      · simp [runTrace, hs, cancellationCount]
    | some pair =>
      obtain ⟨r, after⟩ := pair
      obtain ⟨he, rfl⟩ := nextStep_some hs
      have facts := ih (valid_applyRow hv he)
      constructor
      · simpa [runTrace, hs] using facts.valid
      · intro h
        have hlt := potential_applyRow_lt hv he
        simpa [runTrace, hs] using facts.stops (by omega)
      · intro step hstep
        simp only [runTrace, hs, List.mem_cons] at hstep
        rcases hstep with rfl | hm
        · exact ⟨hv, he⟩
        · exact facts.steps step hm
      · intro j
        simp only [runTrace, hs]
        exact (arr_prefix_applyRow P st r j).trans (facts.prefix_arr j)
      · intro i x
        simp only [runTrace, hs, count_cons, ← Nat.add_assoc]
        rw [facts.accounts, balance_change hv he]

theorem valid_finalState (P : Params) (C : Table P) : ValidState P (finalState P C) :=
  (trace_facts C (maxSteps P + 1) (valid_initState P)).valid

theorem no_eligible_finalState (P : Params) (C : Table P) :
    ∀ row : Row P, ¬ Eligible P C (finalState P C) row :=
  (trace_facts C (maxSteps P + 1) (valid_initState P)).stops
    (by rw [potential_initState]; exact Nat.lt_succ_self _)

theorem finalTrace_step (hs : (row, st) ∈ finalTrace P C) :
    ValidState P st ∧ Eligible P C st row ∧ ∀ j, st.arr j <+: (applyRow P st row).arr j := by
  obtain ⟨hv, he⟩ := (trace_facts C (maxSteps P + 1) (valid_initState P)).steps (row, st) hs
  exact ⟨hv, he, arr_prefix_applyRow P st row⟩

theorem departed_exact_r_cancellations (P : Params) (C : Table P) (i : Layer P) (x : Point P.A)
    (hx : x ∈ U (finalState P C) i.succ) : cancellationCount (finalTrace P C) i x = P.r := by
  have hv := valid_finalState P C
  have hzero : liveTrials (finalState P C) i x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    exact (Finset.mem_sdiff.mp (hv.live_sub_pop i t (mem_liveTrials.mp ht))).2 hx
  have hf : balance (finalState P C) i x = P.r := by
    simp [balance, reserve, hx, hv.U_mono i hx, hzero]
  have hi : balance (initState P) i x = 2 * P.r := by simp [balance, reserve_init]
  have h : balance (finalState P C) i x + cancellationCount (finalTrace P C) i x =
      balance (initState P) i x := (trace_facts C (maxSteps P + 1) (valid_initState P)).accounts i x
  omega

theorem overflow_witness_triple (P : Params) (C : Table P)
    (h : (U (finalState P C) (Fin.last P.L)).Nonempty) :
    ∃ i : Layer P, let u := (U (finalState P C) i.castSucc).card
                   let v := (U (finalState P C) i.succ).card
                   1 ≤ v ∧ v ≤ u ∧ u ≤ 2 * v ∧ P.A.card < 2 ^ (i.val + 1) * v ∧
                    ∀ j : Bin P, 2 ^ j.val * (U (finalState P C) j).card ≤ 2 ^ (i.val + 1) * v := by
  let s := finalState P C
  let score := fun j : Bin P => 2 ^ j.val * (U s j).card
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hn : P.A.card < score j := lt_of_lt_of_le P.card_lt_pow_L
    ((Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr h)).trans (hj (Fin.last P.L) (Finset.mem_univ _)))
  have hv : ValidState P s := valid_finalState P C
  have hnz : j ≠ 0 := by
    rintro rfl
    simp [score, hv.U_zero] at hn
  let i : Layer P := ⟨j.val - 1, by have hp : j.val ≠ 0 := fun e => hnz (Fin.ext e); omega⟩
  have he : i.succ = j := by
    have hp : j.val ≠ 0 := fun e => hnz (Fin.ext e)
    apply Fin.ext
    change j.val - 1 + 1 = j.val
    omega
  rw [← he] at hn
  have hmax : ∀ k, score k ≤ score i.succ := fun k => he.symm ▸ hj k (Finset.mem_univ _)
  refine ⟨i, ?_, Finset.card_le_card (hv.U_mono i), ?_, hn, hmax⟩
  · by_contra! hz
    have hz' : (U s i.succ).card = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp hz).le
    simp [score, hz'] at hn
  · have hm := hmax i.castSucc
    change 2 ^ i.val * (U s i.castSucc).card ≤ 2 ^ (i.val + 1) * (U s i.succ).card at hm
    rw [pow_succ, Nat.mul_assoc] at hm
    exact Nat.le_of_mul_le_mul_left hm (by positivity)

private theorem live_choice (hv : ValidState P st) (h : U st (Fin.last P.L) = ∅)
    (x : Point P.A) : ∃ i : Layer P, ∃ t : Trial P, x ∈ pop st i ∧ x ∈ st.live i t := by
  let bins := Finset.univ.filter (fun j : Bin P => x ∈ U st j)
  have hb : bins.Nonempty := ⟨0, by simp [bins, hv.U_zero]⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image bins Fin.val hb
  have hx := (Finset.mem_filter.mp hj).2
  have hjlt : j.val < P.L := by
    by_contra hn
    have he : j = Fin.last P.L := Fin.ext (show j.val = P.L by omega)
    rw [he, h] at hx
    simp at hx
  let i : Layer P := ⟨j.val, hjlt⟩
  have hp : x ∈ pop st i := by
    refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
    intro ha
    have hle : j.val + 1 ≤ j.val := hm i.succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (P.r_pos.trans_le (hv.live_card_ge_r i x hp))
  exact ⟨i, t, hp, mem_liveTrials.mp ht⟩

private theorem score_bound {i j : Layer P} {k a : ℕ}
    (h : 2 ^ (P.L - j.val) * a ≤ 2 ^ (P.L - i.val) * k) : ExtBound i j k a := by
  unfold ExtBound
  split
  · rw [show P.L - i.val = P.L - j.val + (j.val - i.val) by omega,
      pow_add, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · rw [show P.L - j.val = P.L - i.val + (i.val - j.val) by omega,
      pow_add, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)

private def piece (loc : Point P.A → Layer P) (f : Point P.A → ℤ) (i : Layer P)
    (x : Point P.A) : ℤ := if loc x = i then f x else 0

private theorem piece_ternary (loc : Point P.A → Layer P) {f : Point P.A → ℤ}
    (hf : IsTernary f) (i : Layer P) : IsTernary (piece loc f i) := by
  intro x
  unfold piece
  split
  · exact hf x
  · simp

private theorem piece_mem {loc : Point P.A → Layer P} {f : Point P.A → ℤ}
    {i : Layer P} {x : Point P.A} : x ∈ supp (piece loc f i) ↔ loc x = i ∧ x ∈ supp f := by
  by_cases h : loc x = i <;> simp [piece, h]

private theorem piece_norm (loc : Point P.A → Layer P) {f : Point P.A → ℤ}
    (hf : IsTernary f) (i : Layer P) (s : Finset (Point P.A))
    (hs : supp (piece loc f i) ⊆ s) :
    (∑ x ∈ s, (piece loc f i x).natAbs) = (supp (piece loc f i)).card := by
  rw [← Finset.sum_subset hs (f := fun x => (piece loc f i x).natAbs) (by
    intro x _ hx
    have hz : piece loc f i x = 0 := by simpa using hx
    simp [hz])]
  calc
    _ = ∑ _x ∈ supp (piece loc f i), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hn := mem_supp.mp hx
      rcases piece_ternary loc hf i x with hl | hz | hr
      · simp [hl]
      · exact (hn hz).elim
      · simp [hr]
    _ = _ := by simp

private theorem sum_on_support (f : Point P.A → ℤ) (s : Finset (Point P.A))
    (hs : supp f ⊆ s) : (∑ x ∈ s, f x * (x.val : ℤ)) = ∑ x, f x * (x.val : ℤ) := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have hz : f x = 0 := by
    by_contra hn
    exact hx (hs (mem_supp.mpr hn))
  simp [hz]

private theorem piece_relation (loc : Point P.A → Layer P) (f : Point P.A → ℤ)
    (i : Layer P) (hs : ∀ j, supp (piece loc f j) ⊆ U st j.castSucc)
    (hr : ∀ x ∈ supp f, (loc x).val % P.g = i.val % P.g)
    (hz : (∑ x ∈ supp f, f x * (x.val : ℤ)) = 0) :
    (∑ x ∈ supp (piece loc f i), piece loc f i x * (x.val : ℤ)) +
      ∑ j ∈ Jset P i, ∑ y ∈ U st j.castSucc, piece loc f j y * (y.val : ℤ) = 0 := by
  let val := fun j => ∑ x : Point P.A, piece loc f j x * (x.val : ℤ)
  have hj : i ∉ Jset P i := by simp [Jset]
  have hsum : (∑ j ∈ Jset P i, ∑ y ∈ U st j.castSucc, piece loc f j y * (y.val : ℤ)) =
      ∑ j ∈ Jset P i, val j := by
    exact Finset.sum_congr rfl fun j _ => sum_on_support _ _ (hs j)
  rw [hsum, sum_on_support _ _ (Finset.Subset.refl _)]
  change val i + ∑ j ∈ Jset P i, val j = 0
  rw [← Finset.sum_insert hj]
  unfold val
  rw [Finset.sum_comm]
  rw [sum_on_support _ _ (Finset.Subset.refl _)] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro x _
  by_cases hx : x ∈ supp f
  · have hm : loc x ∈ insert i (Jset P i) := by
      by_cases he : loc x = i
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he, hr x hx⟩))
    rw [Finset.sum_eq_single_of_mem (loc x) hm]
    · simp [piece]
    · intro j _ hn
      simp [piece, Ne.symm hn]
  · have he : f x = 0 := by simpa using hx
    simp [piece, he]

theorem no_overflow_dissociated_coloring (P : Params) (C : Table P)
    (h : U (finalState P C) (Fin.last P.L) = ∅) :
    ∃ χ : Point P.A → Color P, ∀ col : Color P, ∀ f : Point P.A → ℤ, IsTernary f →
      (∀ x ∈ supp f, χ x = col) → (∑ x ∈ supp f, f x * (x.val : ℤ)) = 0 → supp f = ∅ := by
  let s := finalState P C
  choose loc pick hpop hlive using live_choice (valid_finalState P C) h
  let χ : Point P.A → Color P := fun x =>
    (⟨(loc x).val % P.g, Nat.mod_lt _ P.g_pos⟩, pick x, C (loc x) (pick x) x)
  refine ⟨χ, ?_⟩
  intro col f hf hc hz
  by_contra hn
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  let score := fun j : Layer P => 2 ^ (P.L - j.val) * (supp (piece loc f j)).card
  have hpos : 0 < score (loc x) := Nat.mul_pos (by positivity)
    (Finset.card_pos.mpr ⟨x, piece_mem.mpr ⟨rfl, hx⟩⟩)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ score
    (show (Finset.univ : Finset (Layer P)).Nonempty from ⟨loc x, Finset.mem_univ _⟩)
  have hi : (supp (piece loc f i)).Nonempty := by
    have hlt := hpos.trans_le (hmax (loc x) (Finset.mem_univ _))
    apply Finset.card_pos.mp
    exact Nat.pos_of_mul_pos_left hlt
  have hsub : ∀ j, supp (piece loc f j) ⊆ U s j.castSucc := by
    intro j y hy
    obtain ⟨rfl, _⟩ := piece_mem.mp hy
    exact (Finset.mem_sdiff.mp (hpop y)).1
  have hcol : ∀ y ∈ supp f, (loc y).val % P.g = col.1.val ∧ pick y = col.2.1 ∧
      C (loc y) (pick y) y = col.2.2 := by
    intro y hy
    have eq := hc y hy
    exact ⟨congrArg (fun c : Color P => c.1.val) eq,
      congrArg (fun c : Color P => c.2.1) eq, congrArg (fun c : Color P => c.2.2) eq⟩
  obtain ⟨a, ha⟩ := hi
  obtain ⟨hai, haf⟩ := piece_mem.mp ha
  have hr : ∀ y ∈ supp f, (loc y).val % P.g = i.val % P.g := by
    intro y hy
    rw [← hai]
    exact (hcol y hy).1.trans (hcol a haf).1.symm
  let r : Row P := ⟨i, col.2.1, col.2.2, piece loc f i, piece_ternary loc hf i, ⟨a, ha⟩⟩
  apply no_eligible_finalState P C r
  constructor
  · change ∀ y ∈ supp (piece loc f i), y ∈ pop s i ∧ y ∈ s.live i col.2.1 ∧
        C i col.2.1 y = col.2.2
    intro y hy
    obtain ⟨hyi, hyf⟩ := piece_mem.mp hy
    obtain ⟨_, ht, he⟩ := hcol y hyf
    rw [← hyi, ← ht]
    exact ⟨hpop y, hlive y, he⟩
  · refine ⟨piece loc f, ?_, piece_relation loc f i hsub hr hz⟩
    intro j _
    refine ⟨fun y hy => hsub j (mem_supp.mpr hy), ?_⟩
    change ExtBound i j (supp (piece loc f i)).card
      (∑ y ∈ U s j.castSucc, (piece loc f j y).natAbs)
    rw [piece_norm loc hf j _ (hsub j)]
    exact score_bound (hmax j (Finset.mem_univ _))

end

end Conjectures.Erdos.P774
