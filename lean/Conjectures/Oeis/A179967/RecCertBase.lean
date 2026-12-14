import Conjectures.Oeis.A179967.HalfGraphBulk2
import Conjectures.Oeis.A179967.EulerClosure
import Conjectures.Oeis.A179967.Core
import Mathlib.Data.Matrix.Mul

noncomputable section

namespace A179967RecCert

open scoped Matrix
open A179967Paths
open A179967HalfGraphBulk

/-! ## Bridge Between `A179967EulerClosure` and `A179967HalfGraphBulk` -/

noncomputable def toEulerEnd : A179967HalfGraphBulk.EndType → A179967EulerClosure.EndType
  | .dead => .dead
  | .u => .U
  | .v => .V

noncomputable def toEulerState (s : State8) : A179967EulerClosure.State8 where
  uu := s.uu
  uv := s.uv
  vu := s.vu
  vv := s.vv
  su := s.su
  ut := s.ut
  sv := s.sv
  vt := s.vt

noncomputable def closeKUV (s : State8) : ℕ :=
  A179967EulerClosure.closeKUV (toEulerState s)

lemma toEulerEnd_injective : Function.Injective toEulerEnd := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

lemma kuvCompat_iff_bipartiteStep (t h : EndType) :
    KUVCompat t h ↔ A179967EulerClosure.BipartiteStep (toEulerEnd t) (toEulerEnd h) := by
  cases t <;> cases h <;> simp [KUVCompat, A179967EulerClosure.BipartiteStep, toEulerEnd]

lemma sigOf_toEulerEnd {k : ℕ} (ht : Fin k → EndType × EndType) :
    A179967EulerClosure.sigOf (fun i => toEulerEnd (ht i).1) (fun i => toEulerEnd (ht i).2) =
      toEulerState (sigOfHT ht) := by
  have hpair : ∀ a b : EndType,
      A179967EulerClosure.countPair
        (fun i => toEulerEnd (ht i).1) (fun i => toEulerEnd (ht i).2)
        (toEulerEnd a) (toEulerEnd b) =
      (Finset.univ.filter fun i : Fin k => ht i = (a, b)).card := by
    intro a b
    unfold A179967EulerClosure.countPair
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toEulerEnd_injective.eq_iff,
      Prod.ext_iff]
  apply A179967EulerClosure.State8.ext
  · exact hpair .u .u
  · exact hpair .u .v
  · exact hpair .v .u
  · exact hpair .v .v
  · exact hpair .dead .u
  · exact hpair .u .dead
  · exact hpair .dead .v
  · exact hpair .v .dead

noncomputable def validCompPermEquivEuler {k : ℕ} (ht : Fin k → EndType × EndType) :
    ValidCompPerm ht ≃
      A179967EulerClosure.ValidGluing
        (fun i => toEulerEnd (ht i).1) (fun i => toEulerEnd (ht i).2) where
  toFun σ := ⟨σ.val, fun i => (kuvCompat_iff_bipartiteStep _ _).mp (σ.property i.val (by omega))⟩
  invFun σ := ⟨σ.val, fun j hj => (kuvCompat_iff_bipartiteStep _ _).mpr (σ.property ⟨j, by omega⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem a_eq_sum_stateBox_closeKUV (n : ℕ) (hn : 6 ≤ n) :
    OMA.S_oeis_a179967.a n =
      ∑ s ∈ stateBox, ((bulkStep^[n - 6]) countH0) s * closeKUV s := by
  classical
  refine a_eq_sum_stateBox n hn closeKUV ?_
  intro F
  let k := Fintype.card F.paths
  let e : Fin k ≃ F.paths := (Fintype.equivFin F.paths).symm
  let ht : Fin k → EndType × EndType := forestHT F ∘ e
  have hsig : sigOfHT ht = F.sig := (sigOfHT_comp_equiv e (forestHT F)).trans (sigOfHT_forestHT F)
  have hk : 0 < k := by
    have hmem : (⟨0, by omega⟩ : Vertex n) ∈ (Finset.univ : Finset (Vertex n)) := Finset.mem_univ _
    rcases (F.cover ⟨0, by omega⟩).mpr hmem with ⟨p, hp, _⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩
  have hord : ValidCompOrdering (forestHT F) ≃ ValidCompOrdering ht :=
    { toFun := fun L =>
        ⟨L.val.map e.symm, L.property.1.map e.symm.injective,
          fun i => List.mem_map.mpr ⟨e i, L.property.2.1 (e i), e.symm_apply_apply i⟩,
          (isChain_map_iff e.symm (fun u v => by simp [ht]) L.val).mpr L.property.2.2⟩
      invFun := fun L =>
        ⟨L.val.map e, L.property.1.map e.injective,
          fun j => List.mem_map.mpr ⟨e.symm j, L.property.2.1 (e.symm j), e.apply_symm_apply j⟩,
          (isChain_map_iff e (fun u v => by simp [ht]) L.val).mpr L.property.2.2⟩
      left_inv := fun L => Subtype.ext (by simp [List.map_map])
      right_inv := fun L => Subtype.ext (by simp [List.map_map]) }
  rw [Fintype.card_congr (validGluingEquivCompOrdering n F),
      Fintype.card_congr hord,
      Fintype.card_congr (validCompOrderingEquivPerm ht),
      Fintype.card_congr (validCompPermEquivEuler ht)]
  have hnd : ∀ c : Fin k, ¬ (toEulerEnd (ht c).1 = .dead ∧ toEulerEnd (ht c).2 = .dead) := by
    intro c ⟨h1, h2⟩
    have h1' : (ht c).1 = .dead := toEulerEnd_injective h1
    have h2' : (ht c).2 = .dead := toEulerEnd_injective h2
    exact F.no_dead_dead (e c).val (e c).property ⟨h1', h2'⟩
  have hstart :
      (A179967EulerClosure.sigOf (fun i => toEulerEnd (ht i).1)
        (fun i => toEulerEnd (ht i).2)).su +
      (A179967EulerClosure.sigOf (fun i => toEulerEnd (ht i).1)
        (fun i => toEulerEnd (ht i).2)).sv ≤ 1 := by
    rw [sigOf_toEulerEnd, hsig]
    exact F.su_add_sv_le_one
  have hend :
      (A179967EulerClosure.sigOf (fun i => toEulerEnd (ht i).1)
        (fun i => toEulerEnd (ht i).2)).ut +
      (A179967EulerClosure.sigOf (fun i => toEulerEnd (ht i).1)
        (fun i => toEulerEnd (ht i).2)).vt ≤ 1 := by
    rw [sigOf_toEulerEnd, hsig]
    exact F.ut_add_vt_le_one
  rw [A179967EulerClosure.card_validGluing_eq_closeKUV _ _ hk hnd hstart hend,
      sigOf_toEulerEnd, hsig]
  rfl

/-! ## Exact `H_0` Bipartite Core-Sum Invariant (`uu + uv + vu + vv = 7`) -/

noncomputable def isC7H0 (x : Fin 21) : Bool :=
  decide (h0EndType x = .dead)

lemma h0Edge_bipartite {x y : Fin 21} (h : H0Edge x y) :
    isC7H0 x = !isC7H0 y := by
  unfold H0Edge at h
  unfold isC7H0 h0EndType
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    (split_ifs <;> first | rfl | omega)

lemma h0Path_balance :
    ∀ (p : List (Fin 21)), p ≠ [] → p.IsChain H0Edge →
      p.countP (fun x => !isC7H0 x) +
        (if pathHeadType h0EndType p = .dead then 1 else 0) +
        (if pathTailType h0EndType p = .dead then 1 else 0) =
      p.countP isC7H0 + 1
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by
    simp only [List.countP_singleton, pathHeadType_cons, pathTailType_singleton, isC7H0]
    by_cases hx : h0EndType x = .dead <;> simp [hx]
  | x :: y :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have hbip := h0Edge_bipartite hch.1
    have ih := h0Path_balance (y :: rest) (List.cons_ne_nil y rest) hch.2
    rw [pathTailType_cons_of_ne_nil h0EndType x (List.cons_ne_nil y rest)]
    simp only [List.countP_cons, pathHeadType_cons] at ih ⊢
    cases hx : isC7H0 x <;> cases hy : isC7H0 y
    · rw [hx, hy] at hbip; cases hbip
    · have hxd : h0EndType x ≠ .dead := by simpa [isC7H0] using hx
      have hyd : h0EndType y = .dead := by simpa [isC7H0] using hy
      simp only [hy, hxd, hyd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      omega
    · have hxd : h0EndType x = .dead := by simpa [isC7H0] using hx
      have hyd : h0EndType y ≠ .dead := by simpa [isC7H0] using hy
      simp only [hy, hxd, hyd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      omega
    · rw [hx, hy] at hbip; cases hbip

lemma list_countP_eq_card_filter_toFinset {α : Type*} [DecidableEq α] (P : α → Bool) :
    ∀ (l : List α), l.Nodup →
      l.countP P = (l.toFinset.filter (fun x => P x = true)).card
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons, list_countP_eq_card_filter_toFinset P xs hnd.2]
    rw [List.toFinset_cons, Finset.filter_insert]
    have hx : x ∉ xs.toFinset.filter (fun y => P y = true) := by simp [hnd.1]
    cases hP : P x
    · simp
    · simp [Finset.card_insert_of_notMem hx]

lemma validH0Forest_sum_countP (F : ValidH0Forest) (P : Fin 21 → Bool) :
    ∑ p ∈ F.paths, p.countP P = (Finset.univ.filter (fun x : Fin 21 => P x = true)).card := by
  have h1 : ∀ p ∈ F.paths, p.countP P = (p.toFinset.filter (fun x => P x = true)).card :=
    fun p hp => list_countP_eq_card_filter_toFinset P p (F.nodup p hp)
  rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hP⟩; exact hP
    · intro hP
      rcases (F.cover x).mpr (Finset.mem_univ x) with ⟨p, hp, hxp⟩
      exact ⟨p, hp, hxp, hP⟩
  · intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxp hxq
    simp only [Finset.mem_filter, List.mem_toFinset] at hxp hxq
    exact F.disjoint p hp q hq hpq hxp.1 hxq.1

lemma validH0Forest_paths_card (F : ValidH0Forest) :
    F.paths.card =
      F.sig.uu + F.sig.uv + F.sig.vu + F.sig.vv +
      F.sig.su + F.sig.ut + F.sig.sv + F.sig.vt := by
  have h1 : ∀ p ∈ F.paths, (1 : ℕ) =
      (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .u then 1 else 0) +
      (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .v then 1 else 0) +
      (if pathHeadType h0EndType p = .v ∧ pathTailType h0EndType p = .u then 1 else 0) +
      (if pathHeadType h0EndType p = .v ∧ pathTailType h0EndType p = .v then 1 else 0) +
      (if pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .u then 1 else 0) +
      (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .dead then 1 else 0) +
      (if pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .v then 1 else 0) +
      (if pathHeadType h0EndType p = .v ∧ pathTailType h0EndType p = .dead then 1 else 0) := by
    intro p hp
    cases hh : pathHeadType h0EndType p <;> cases ht : pathTailType h0EndType p
    · exact absurd ⟨hh, ht⟩ (F.no_dead_dead p hp)
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  have hsum := Finset.sum_congr rfl h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_boole,
    Nat.cast_id] at hsum
  exact hsum

theorem validH0Forest_core_sum (F : ValidH0Forest) :
    F.sig.uu + F.sig.uv + F.sig.vu + F.sig.vv = 7 := by
  have hsum :
      ∑ p ∈ F.paths,
        (p.countP (fun x => !isC7H0 x) +
          (if pathHeadType h0EndType p = .dead then 1 else 0) +
          (if pathTailType h0EndType p = .dead then 1 else 0)) =
      ∑ p ∈ F.paths, (p.countP isC7H0 + 1) :=
    Finset.sum_congr rfl fun p hp => h0Path_balance p (F.nonempty p hp) (F.chain p hp)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [validH0Forest_sum_countP F (fun x => !isC7H0 x),
      validH0Forest_sum_countP F isC7H0,
      F.dead_head_eq_su_add_sv,
      F.dead_tail_eq_ut_add_vt,
      validH0Forest_paths_card F] at hsum
  have h14 : (Finset.univ.filter (fun x : Fin 21 => (!isC7H0 x) = true)).card = 14 := by decide
  have h7 : (Finset.univ.filter (fun x : Fin 21 => isC7H0 x = true)).card = 7 := by decide
  rw [h14, h7] at hsum
  omega

/-! ## Dead-State Closure, `bulkStepList`, and `bulkDual` -/

noncomputable def zeroState : State8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

noncomputable def ValidState (s : State8) : Prop :=
  s.su + s.sv ≤ 1 ∧ s.ut + s.vt ≤ 1

noncomputable def DeadState (s : State8) : Prop :=
  s.vv + 2 ≤ s.uu + s.su + s.ut ∨
  s.uu + 2 ≤ s.vv + s.sv + s.vt

noncomputable def boundedStateBool (s : State8) : Bool :=
  Nat.ble (s.uu + s.uv + s.vu) 7 &&
  Nat.ble (s.uv + s.vu + s.vv + s.sv + s.vt) 7 &&
  Nat.ble (s.su + s.sv) 1 &&
  Nat.ble (s.ut + s.vt) 1

noncomputable def validStateBool (s : State8) : Bool :=
  Nat.ble (s.su + s.sv) 1 && Nat.ble (s.ut + s.vt) 1

noncomputable def deadStateBool (s : State8) : Bool :=
  Nat.ble (s.vv + 2) (s.uu + s.su + s.ut) ||
  Nat.ble (s.uu + 2) (s.vv + s.sv + s.vt)

theorem boundedStateBool_eq_true (s : State8) :
    boundedStateBool s = true ↔ BoundedState s := by
  simp [boundedStateBool, BoundedState, Nat.ble_eq, and_assoc]

theorem validStateBool_eq_true (s : State8) : validStateBool s = true ↔ ValidState s := by
  simp [validStateBool, ValidState, Nat.ble_eq]

theorem deadStateBool_eq_true (s : State8) : deadStateBool s = true ↔ DeadState s := by
  simp [deadStateBool, DeadState, Nat.ble_eq]

noncomputable def beqState8 (a b : State8) : Bool :=
  a.uu == b.uu && a.uv == b.uv && a.vu == b.vu && a.vv == b.vv &&
  a.su == b.su && a.ut == b.ut && a.sv == b.sv && a.vt == b.vt

lemma beqState8_eq_true (a b : State8) : beqState8 a b = true ↔ a = b := by
  cases a; cases b
  simp [beqState8, State8.mk.injEq, and_assoc]

noncomputable def beqListState8 : List State8 → List State8 → Bool
  | [], [] => true
  | a :: as, b :: bs => beqState8 a b && beqListState8 as bs
  | _, _ => false

lemma beqListState8_eq_true :
    ∀ (l1 l2 : List State8), beqListState8 l1 l2 = true ↔ l1 = l2
  | [], [] => by simp [beqListState8]
  | [], _ :: _ => by simp [beqListState8]
  | _ :: _, [] => by simp [beqListState8]
  | a :: as, b :: bs => by
    simp only [beqListState8, Bool.and_eq_true, beqState8_eq_true, List.cons.injEq]
    rw [beqListState8_eq_true as bs]

noncomputable def beqEdgeList : List (State8 × ℕ) → List (State8 × ℕ) → Bool
  | [], [] => true
  | (a, c) :: xs, (b, d) :: ys => beqState8 a b && (c == d) && beqEdgeList xs ys
  | _, _ => false

lemma beqEdgeList_eq_true :
    ∀ (l1 l2 : List (State8 × ℕ)), beqEdgeList l1 l2 = true ↔ l1 = l2
  | [], [] => by simp [beqEdgeList]
  | [], _ :: _ => by simp [beqEdgeList]
  | _ :: _, [] => by simp [beqEdgeList]
  | (a, c) :: xs, (b, d) :: ys => by
    simp only [beqEdgeList, Bool.and_eq_true, beqState8_eq_true, beq_iff_eq,
      List.cons.injEq, Prod.mk.injEq, and_assoc]
    rw [beqEdgeList_eq_true xs ys]

lemma coreKUV_eq_zero_of_balance {uu uv vu vv su ut sv vt : ℕ}
    (hs : su + sv = 1) (ht : ut + vt = 1)
    (hbad : vv + 2 ≤ uu + su + ut ∨ uu + 2 ≤ vv + sv + vt) :
    A179967EulerClosure.coreKUV uu uv vu vv (decide (sv = 1)) (decide (ut = 1)) = 0 := by
  unfold A179967EulerClosure.coreKUV
  cases hsv : decide (sv = 1) <;> cases hut : decide (ut = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hsv hut
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

lemma closeWithStart_eq_zero_of_dead {uu uv vu vv su ut sv vt : ℕ}
    (hs : su + sv = 1) (ht : ut + vt ≤ 1)
    (hd : vv + 2 ≤ uu + su + ut ∨ uu + 2 ≤ vv + sv + vt) :
    A179967EulerClosure.closeWithStart uu uv vu vv (decide (sv = 1)) ut vt = 0 := by
  unfold A179967EulerClosure.closeWithStart
  by_cases ht0 : ut + vt = 0
  · simp only [ht0, ↓reduceIte]
    have hne : uu + uv + vu + vv ≠ 0 := by rcases hd with h1 | h2 <;> omega
    simp only [hne, ↓reduceIte]
    have h1 : (if uu = 0 then 0 else uu * A179967EulerClosure.coreKUV (uu - 1) uv vu vv (decide (sv = 1)) true) = 0 := by
      split_ifs with huu
      · rfl
      · have hz := coreKUV_eq_zero_of_balance (uu := uu - 1) (uv := uv) (vu := vu) (vv := vv)
          (su := su) (ut := 1) (sv := sv) (vt := 0) hs (by omega)
          (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
        have hz' : A179967EulerClosure.coreKUV (uu - 1) uv vu vv (decide (sv = 1)) true = 0 := by
          simpa using hz
        rw [hz', mul_zero]
    have h2 : (if uv = 0 then 0 else uv * A179967EulerClosure.coreKUV uu (uv - 1) vu vv (decide (sv = 1)) true) = 0 := by
      split_ifs with huv
      · rfl
      · have hz := coreKUV_eq_zero_of_balance (uu := uu) (uv := uv - 1) (vu := vu) (vv := vv)
          (su := su) (ut := 1) (sv := sv) (vt := 0) hs (by omega)
          (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
        have hz' : A179967EulerClosure.coreKUV uu (uv - 1) vu vv (decide (sv = 1)) true = 0 := by
          simpa using hz
        rw [hz', mul_zero]
    have h3 : (if vu = 0 then 0 else vu * A179967EulerClosure.coreKUV uu uv (vu - 1) vv (decide (sv = 1)) false) = 0 := by
      split_ifs with hvu
      · rfl
      · have hz := coreKUV_eq_zero_of_balance (uu := uu) (uv := uv) (vu := vu - 1) (vv := vv)
          (su := su) (ut := 0) (sv := sv) (vt := 1) hs (by omega)
          (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
        have hz' : A179967EulerClosure.coreKUV uu uv (vu - 1) vv (decide (sv = 1)) false = 0 := by
          simpa using hz
        rw [hz', mul_zero]
    have h4 : (if vv = 0 then 0 else vv * A179967EulerClosure.coreKUV uu uv vu (vv - 1) (decide (sv = 1)) false) = 0 := by
      split_ifs with hvv
      · rfl
      · have hz := coreKUV_eq_zero_of_balance (uu := uu) (uv := uv) (vu := vu) (vv := vv - 1)
          (su := su) (ut := 0) (sv := sv) (vt := 1) hs (by omega)
          (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
        have hz' : A179967EulerClosure.coreKUV uu uv vu (vv - 1) (decide (sv = 1)) false = 0 := by
          simpa using hz
        rw [hz', mul_zero]
    rw [h1, h2, h3, h4]
  · simp only [ht0, ↓reduceIte]
    exact coreKUV_eq_zero_of_balance hs (by omega) hd

theorem closeKUV_eq_zero_of_dead (s : State8) (hv : ValidState s) (hd : DeadState s) :
    closeKUV s = 0 := by
  rcases hv with ⟨hs, ht⟩
  unfold closeKUV A179967EulerClosure.closeKUV toEulerState A179967EulerClosure.State8.totalComps
  dsimp only
  by_cases htot0 : s.uu + s.uv + s.vu + s.vv + s.su + s.ut + s.sv + s.vt = 0
  · simp [htot0]
  · simp only [htot0, ↓reduceIte]
    by_cases hs0 : s.su + s.sv = 0
    · simp only [hs0, ↓reduceIte]
      have htot1 : s.uu + s.uv + s.vu + s.vv + s.su + s.ut + s.sv + s.vt ≠ 1 := by
        rcases hd with hA | hB <;> omega
      simp only [htot1, ↓reduceIte]
      have h1 : (if s.uu = 0 then 0 else s.uu * A179967EulerClosure.closeWithStart (s.uu - 1) s.uv s.vu s.vv false s.ut s.vt) = 0 := by
        split_ifs with huu
        · rfl
        · have hz := closeWithStart_eq_zero_of_dead (uu := s.uu - 1) (uv := s.uv) (vu := s.vu)
            (vv := s.vv) (su := 1) (ut := s.ut) (sv := 0) (vt := s.vt) rfl ht
            (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
          have hz' : A179967EulerClosure.closeWithStart (s.uu - 1) s.uv s.vu s.vv false s.ut s.vt = 0 := by
            simpa using hz
          rw [hz', mul_zero]
      have h2 : (if s.uv = 0 then 0 else s.uv * A179967EulerClosure.closeWithStart s.uu (s.uv - 1) s.vu s.vv true s.ut s.vt) = 0 := by
        split_ifs with huv
        · rfl
        · have hz := closeWithStart_eq_zero_of_dead (uu := s.uu) (uv := s.uv - 1) (vu := s.vu)
            (vv := s.vv) (su := 0) (ut := s.ut) (sv := 1) (vt := s.vt) rfl ht
            (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
          have hz' : A179967EulerClosure.closeWithStart s.uu (s.uv - 1) s.vu s.vv true s.ut s.vt = 0 := by
            simpa using hz
          rw [hz', mul_zero]
      have h3 : (if s.vu = 0 then 0 else s.vu * A179967EulerClosure.closeWithStart s.uu s.uv (s.vu - 1) s.vv false s.ut s.vt) = 0 := by
        split_ifs with hvu
        · rfl
        · have hz := closeWithStart_eq_zero_of_dead (uu := s.uu) (uv := s.uv) (vu := s.vu - 1)
            (vv := s.vv) (su := 1) (ut := s.ut) (sv := 0) (vt := s.vt) rfl ht
            (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
          have hz' : A179967EulerClosure.closeWithStart s.uu s.uv (s.vu - 1) s.vv false s.ut s.vt = 0 := by
            simpa using hz
          rw [hz', mul_zero]
      have h4 : (if s.vv = 0 then 0 else s.vv * A179967EulerClosure.closeWithStart s.uu s.uv s.vu (s.vv - 1) true s.ut s.vt) = 0 := by
        split_ifs with hvv
        · rfl
        · have hz := closeWithStart_eq_zero_of_dead (uu := s.uu) (uv := s.uv) (vu := s.vu)
            (vv := s.vv - 1) (su := 0) (ut := s.ut) (sv := 1) (vt := s.vt) rfl ht
            (by rcases hd with hA | hB; exact Or.inl (by omega); exact Or.inr (by omega))
          have hz' : A179967EulerClosure.closeWithStart s.uu s.uv s.vu (s.vv - 1) true s.ut s.vt = 0 := by
            simpa using hz
          rw [hz', mul_zero]
      rw [h1, h2, h3, h4]
    · simp only [hs0, ↓reduceIte]
      exact closeWithStart_eq_zero_of_dead (by omega) ht hd

noncomputable def bulkStepList (s : State8) : List (State8 × ℕ) :=
  let uu1 := s.uu + 1
  let l1 : List (State8 × ℕ) :=
    if s.ut + s.vt == 0 then
      ({ s with ut := 1, vt := 0 }, uu1) ::
      (if 0 < s.vu then [({ s with uu := uu1, vu := s.vu - 1, ut := 0, vt := 1 }, s.vu)] else [])
    else []
  let l2 : List (State8 × ℕ) :=
    if s.su + s.sv == 0 then
      ({ s with su := 1, sv := 0 }, uu1) ::
      (if 0 < s.uv then [({ s with uu := uu1, uv := s.uv - 1, su := 0, sv := 1 }, s.uv)] else [])
    else []
  let diag := uu1 * (s.uu + s.uv + s.ut + s.vu + s.su)
  let l3 : List (State8 × ℕ) := if 0 < diag then [(s, diag)] else []
  let l4 : List (State8 × ℕ) :=
    if 0 < s.vu then
      if 0 < s.uv then
        [({ s with uu := uu1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 }, s.vu * s.uv)]
      else []
    else []
  let l5 : List (State8 × ℕ) :=
    if 0 < s.vu then
      if s.ut == 1 && s.vt == 0 then
        [({ s with uu := uu1, vu := s.vu - 1, ut := 0, vt := 1 }, s.vu)]
      else []
    else []
  let l6 : List (State8 × ℕ) :=
    if s.su == 1 && s.sv == 0 then
      if 0 < s.uv then
        [({ s with uu := uu1, uv := s.uv - 1, su := 0, sv := 1 }, s.uv)]
      else []
    else []
  l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6

theorem bulkStepList_dead (s t : State8) (c : ℕ) (hv : ValidState s) (hd : DeadState s)
    (hmem : (t, c) ∈ bulkStepList s) : ValidState t ∧ DeadState t := by
  rcases hv with ⟨hs, ht⟩
  unfold bulkStepList at hmem
  dsimp only at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · split_ifs at h1 with h0 hvu
    · simp only [beq_iff_eq] at h0
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · refine ⟨⟨hs, by dsimp; omega⟩, ?_⟩
        rcases hd with hA | hB
        · exact Or.inl (by dsimp; omega)
        · exact Or.inr (by dsimp; omega)
      · refine ⟨⟨hs, by dsimp; omega⟩, ?_⟩
        rcases hd with hA | hB
        · exact Or.inl (by dsimp; omega)
        · exact Or.inr (by dsimp; omega)
    · simp only [beq_iff_eq] at h0
      simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩
      refine ⟨⟨hs, by dsimp; omega⟩, ?_⟩
      rcases hd with hA | hB
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)
    · simp at h1
  · split_ifs at h2 with h0 huv
    · simp only [beq_iff_eq] at h0
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · refine ⟨⟨by dsimp; omega, ht⟩, ?_⟩
        rcases hd with hA | hB
        · exact Or.inl (by dsimp; omega)
        · exact Or.inr (by dsimp; omega)
      · refine ⟨⟨by dsimp; omega, ht⟩, ?_⟩
        rcases hd with hA | hB
        · exact Or.inl (by dsimp; omega)
        · exact Or.inr (by dsimp; omega)
    · simp only [beq_iff_eq] at h0
      simp only [List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, _⟩
      refine ⟨⟨by dsimp; omega, ht⟩, ?_⟩
      rcases hd with hA | hB
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)
    · simp at h2
  · split_ifs at h3 with hdiag
    · simp only [List.mem_singleton, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, _⟩
      exact ⟨⟨hs, ht⟩, hd⟩
    · simp at h3
  · split_ifs at h4 with hvu huv
    · simp only [List.mem_singleton, Prod.mk.injEq] at h4
      rcases h4 with ⟨rfl, _⟩
      refine ⟨⟨hs, ht⟩, ?_⟩
      rcases hd with hA | hB
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)
    · simp at h4
    · simp at h4
  · split_ifs at h5 with hvu hut1
    · simp only [Bool.and_eq_true, beq_iff_eq] at hut1
      simp only [List.mem_singleton, Prod.mk.injEq] at h5
      rcases h5 with ⟨rfl, _⟩
      refine ⟨⟨hs, by dsimp; omega⟩, ?_⟩
      rcases hd with hA | hB
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)
    · simp at h5
    · simp at h5
  · split_ifs at h6 with hsu1 huv
    · simp only [Bool.and_eq_true, beq_iff_eq] at hsu1
      simp only [List.mem_singleton, Prod.mk.injEq] at h6
      rcases h6 with ⟨rfl, _⟩
      refine ⟨⟨by dsimp; omega, ht⟩, ?_⟩
      rcases hd with hA | hB
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)
    · simp at h6
    · simp at h6

noncomputable def bulkDual (f : State8 → ℤ) (s : State8) : ℤ :=
  ((bulkStepList s).map fun p => (p.2 : ℤ) * f p.1).sum

theorem bulkDual_dead (s : State8) (hv : ValidState s) (hd : DeadState s) (m : ℕ) :
    (bulkDual^[m]) (fun t => (closeKUV t : ℤ)) s = 0 := by
  induction m generalizing s with
  | zero =>
    simp [closeKUV_eq_zero_of_dead s hv hd]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((bulkStepList s).map fun p =>
      (p.2 : ℤ) * (bulkDual^[m]) (fun t => (closeKUV t : ℤ)) p.1).sum = 0
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨t, c⟩, hmem, rfl⟩
    have htd := bulkStepList_dead s t c hv hd hmem
    dsimp only
    rw [ih t htd.1 htd.2, mul_zero]

/-! ## Exact Adjoint Identity Between `bulkStep` and `bulkDual` -/

lemma sum_finset_ite_eq (S : Finset State8) (P : Prop) [Decidable P]
    (t : State8) (c : ℕ) (f : State8 → ℤ) (ht : P → t ∈ S) :
    (∑ s' ∈ S, ((if P ∧ s' = t then c else 0 : ℕ) : ℤ) * f s') =
      if P then (c : ℤ) * f t else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd (ht hP) hnot
  · simp [hP]

lemma sum_finset_bulkStepCoeff_eq_bulkDual (S : Finset State8)
    (hS : ∀ t : State8, t.uu ≤ 7 ∧ t.uv ≤ 7 ∧ t.vu ≤ 7 ∧ t.vv ≤ 7 ∧
      t.su ≤ 1 ∧ t.ut ≤ 1 ∧ t.sv ≤ 1 ∧ t.vt ≤ 1 → t ∈ S)
    (s : State8) (hs : BoundedState s) (f : State8 → ℤ) :
    ∑ s' ∈ S, (bulkStepCoeff s s' : ℤ) * f s' = bulkDual f s := by
  rcases hs with ⟨hb1, hb2, hb3, hb4⟩
  have hL :
      ∑ s' ∈ S, (bulkStepCoeff s s' : ℤ) * f s' =
        (if s.ut + s.vt = 0 then ((s.uu + 1 : ℕ) : ℤ) * f { s with ut := 1, vt := 0 } else 0) +
        (if s.ut + s.vt = 0 ∧ 0 < s.vu then (s.vu : ℤ) * f { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } else 0) +
        (if s.su + s.sv = 0 then ((s.uu + 1 : ℕ) : ℤ) * f { s with su := 1, sv := 0 } else 0) +
        (if s.su + s.sv = 0 ∧ 0 < s.uv then (s.uv : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } else 0) +
        (((s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su) : ℕ) : ℤ) * f s +
        (if 0 < s.vu ∧ 0 < s.uv then ((s.vu * s.uv : ℕ) : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 } else 0) +
        (if 0 < s.vu ∧ s.ut = 1 ∧ s.vt = 0 then (s.vu : ℤ) * f { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } else 0) +
        (if s.su = 1 ∧ s.sv = 0 ∧ 0 < s.uv then (s.uv : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } else 0) := by
    have hcoeff : ∀ s' : State8, (bulkStepCoeff s s' : ℤ) * f s' =
        ((if s.ut + s.vt = 0 ∧ s' = { s with ut := 1, vt := 0 } then s.uu + 1 else 0 : ℕ) : ℤ) * f s' +
        ((if (s.ut + s.vt = 0 ∧ 0 < s.vu) ∧ s' = { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } then s.vu else 0 : ℕ) : ℤ) * f s' +
        ((if s.su + s.sv = 0 ∧ s' = { s with su := 1, sv := 0 } then s.uu + 1 else 0 : ℕ) : ℤ) * f s' +
        ((if (s.su + s.sv = 0 ∧ 0 < s.uv) ∧ s' = { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } then s.uv else 0 : ℕ) : ℤ) * f s' +
        ((if True ∧ s' = s then (s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su) else 0 : ℕ) : ℤ) * f s' +
        ((if (0 < s.vu ∧ 0 < s.uv) ∧ s' = { s with uu := s.uu + 1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 } then s.vu * s.uv else 0 : ℕ) : ℤ) * f s' +
        ((if (0 < s.vu ∧ s.ut = 1 ∧ s.vt = 0) ∧ s' = { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } then s.vu else 0 : ℕ) : ℤ) * f s' +
        ((if (s.su = 1 ∧ s.sv = 0 ∧ 0 < s.uv) ∧ s' = { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } then s.uv else 0 : ℕ) : ℤ) * f s' := by
      intro s'
      unfold bulkStepCoeff vStepCoeff addU
      simp only [Nat.add_sub_cancel, Nat.succ_pos', true_and, gt_iff_lt, and_assoc,
        Nat.cast_add, add_mul]
    rw [Finset.sum_congr rfl (fun s' _ => hcoeff s')]
    simp only [Finset.sum_add_distrib]
    have hT1 := sum_finset_ite_eq S (s.ut + s.vt = 0)
      { s with ut := 1, vt := 0 } (s.uu + 1) f (fun _ => hS _ (by dsimp; omega))
    have hT2 := sum_finset_ite_eq S (s.ut + s.vt = 0 ∧ 0 < s.vu)
      { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } s.vu f
      (fun h => hS _ (by dsimp; have := h.2; omega))
    have hT3 := sum_finset_ite_eq S (s.su + s.sv = 0)
      { s with su := 1, sv := 0 } (s.uu + 1) f (fun _ => hS _ (by dsimp; omega))
    have hT4 := sum_finset_ite_eq S (s.su + s.sv = 0 ∧ 0 < s.uv)
      { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } s.uv f
      (fun h => hS _ (by dsimp; have := h.2; omega))
    have hT5 := sum_finset_ite_eq S True
      s ((s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su)) f (fun _ => hS _ (by omega))
    have hT6 := sum_finset_ite_eq S (0 < s.vu ∧ 0 < s.uv)
      { s with uu := s.uu + 1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 } (s.vu * s.uv) f
      (fun h => hS _ (by dsimp; have := h.1; have := h.2; omega))
    have hT7 := sum_finset_ite_eq S (0 < s.vu ∧ s.ut = 1 ∧ s.vt = 0)
      { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } s.vu f
      (fun h => hS _ (by dsimp; have := h.1; omega))
    have hT8 := sum_finset_ite_eq S (s.su = 1 ∧ s.sv = 0 ∧ 0 < s.uv)
      { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } s.uv f
      (fun h => hS _ (by dsimp; have := h.2.2; omega))
    rw [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
    simp only [↓reduceIte]
  rw [hL]
  unfold bulkDual bulkStepList
  dsimp only
  simp only [List.map_append, List.sum_append]
  have h1 :
      (((if s.ut + s.vt == 0 then
          ({ s with ut := 1, vt := 0 }, s.uu + 1) ::
          (if 0 < s.vu then [({ s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 }, s.vu)] else [])
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (if s.ut + s.vt = 0 then ((s.uu + 1 : ℕ) : ℤ) * f { s with ut := 1, vt := 0 } else 0) +
      (if s.ut + s.vt = 0 ∧ 0 < s.vu then (s.vu : ℤ) * f { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } else 0) := by
    by_cases h0 : s.ut + s.vt = 0
    · have h0b : (s.ut + s.vt == 0) = true := beq_iff_eq.mpr h0
      rw [h0b]
      by_cases hvu : 0 < s.vu
      · simp only [h0, hvu, and_self, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
      · simp only [h0, hvu, and_false, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
    · have h0b : (s.ut + s.vt == 0) = false := beq_eq_false_iff_ne.mpr h0
      rw [h0b]
      simp only [h0, Bool.false_eq_true, false_and, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
  have h2 :
      (((if s.su + s.sv == 0 then
          ({ s with su := 1, sv := 0 }, s.uu + 1) ::
          (if 0 < s.uv then [({ s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 }, s.uv)] else [])
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (if s.su + s.sv = 0 then ((s.uu + 1 : ℕ) : ℤ) * f { s with su := 1, sv := 0 } else 0) +
      (if s.su + s.sv = 0 ∧ 0 < s.uv then (s.uv : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } else 0) := by
    by_cases h0 : s.su + s.sv = 0
    · have h0b : (s.su + s.sv == 0) = true := beq_iff_eq.mpr h0
      rw [h0b]
      by_cases huv : 0 < s.uv
      · simp only [h0, huv, and_self, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
      · simp only [h0, huv, and_false, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
    · have h0b : (s.su + s.sv == 0) = false := beq_eq_false_iff_ne.mpr h0
      rw [h0b]
      simp only [h0, Bool.false_eq_true, false_and, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
  have h3 :
      (((if 0 < (s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su) then
          [(s, (s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su))]
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (((s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su) : ℕ) : ℤ) * f s := by
    by_cases hd : 0 < (s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su)
    · simp [hd]
    · have h0 : (s.uu + 1) * (s.uu + s.uv + s.ut + s.vu + s.su) = 0 := by omega
      simp [h0]
  have h4 :
      (((if 0 < s.vu then
          if 0 < s.uv then
            [({ s with uu := s.uu + 1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 }, s.vu * s.uv)]
          else []
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (if 0 < s.vu ∧ 0 < s.uv then ((s.vu * s.uv : ℕ) : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, vu := s.vu - 1, vv := s.vv + 1 } else 0) := by
    by_cases hvu : 0 < s.vu <;> by_cases huv : 0 < s.uv <;> simp [hvu, huv]
  have h5 :
      (((if 0 < s.vu then
          if s.ut == 1 && s.vt == 0 then
            [({ s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 }, s.vu)]
          else []
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (if 0 < s.vu ∧ s.ut = 1 ∧ s.vt = 0 then (s.vu : ℤ) * f { s with uu := s.uu + 1, vu := s.vu - 1, ut := 0, vt := 1 } else 0) := by
    by_cases hvu : 0 < s.vu <;> by_cases hut : s.ut = 1 <;> by_cases hvt : s.vt = 0 <;>
      simp [hvu, hut, hvt]
  have h6 :
      (((if s.su == 1 && s.sv == 0 then
          if 0 < s.uv then
            [({ s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 }, s.uv)]
          else []
        else []).map fun p => (p.2 : ℤ) * f p.1).sum) =
      (if s.su = 1 ∧ s.sv = 0 ∧ 0 < s.uv then (s.uv : ℤ) * f { s with uu := s.uu + 1, uv := s.uv - 1, su := 0, sv := 1 } else 0) := by
    by_cases hsu : s.su = 1 <;> by_cases hsv : s.sv = 0 <;> by_cases huv : 0 < s.uv <;>
      simp [hsu, hsv, huv]
  rw [h1, h2, h3, h4, h5, h6]
  ring

theorem sum_stateBox_bulkStepCoeff_eq_bulkDual (s : State8) (hs : BoundedState s)
    (f : State8 → ℤ) :
    ∑ s' ∈ stateBox, (bulkStepCoeff s s' : ℤ) * f s' = bulkDual f s :=
  sum_finset_bulkStepCoeff_eq_bulkDual stateBox (fun t ht => (mem_stateBox t).mpr ht) s hs f

theorem sum_stateBox_bulkStep_mul (vec : State8 → ℕ)
    (hvec : ∀ s, ¬ BoundedState s → vec s = 0) (f : State8 → ℤ) :
    ∑ s' ∈ stateBox, (bulkStep vec s' : ℤ) * f s' =
      ∑ s ∈ stateBox, (vec s : ℤ) * bulkDual f s := by
  have hstep : ∀ s' ∈ stateBox, (bulkStep vec s' : ℤ) =
      ∑ s ∈ stateBox, (vec s : ℤ) * (bulkStepCoeff s s' : ℤ) := by
    intro s' _
    rw [bulkStep_eq_sum_stateBox hvec s']
    push_cast
    rfl
  calc ∑ s' ∈ stateBox, (bulkStep vec s' : ℤ) * f s'
      = ∑ s' ∈ stateBox, (∑ s ∈ stateBox, (vec s : ℤ) * (bulkStepCoeff s s' : ℤ)) * f s' :=
        Finset.sum_congr rfl (fun s' hs' => by rw [hstep s' hs'])
    _ = ∑ s ∈ stateBox, (vec s : ℤ) * (∑ s' ∈ stateBox, (bulkStepCoeff s s' : ℤ) * f s') := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ s ∈ stateBox, (vec s : ℤ) * bulkDual f s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hb : BoundedState s
        · rw [sum_stateBox_bulkStepCoeff_eq_bulkDual s hb f]
        · rw [hvec s hb, Nat.cast_zero, zero_mul, zero_mul]

theorem sum_stateBox_bulkStep_iter (m : ℕ) (f : State8 → ℤ) :
    ∑ s ∈ stateBox, (((bulkStep^[m]) countH0) s : ℤ) * f s =
      ∑ s ∈ stateBox, (countH0 s : ℤ) * (bulkDual^[m]) f s := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    rw [sum_stateBox_bulkStep_mul _ (fun s hs => bulkStep_iter_eq_zero_of_not_bounded m hs) f]
    exact ih (bulkDual f)

/-! ## Fast Verified Binary Tree Lookup and Kernel Evaluation Helpers -/

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

noncomputable def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

noncomputable def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: xs =>
    let p := splitEvenOdd xs
    (x :: p.1, y :: p.2)

noncomputable def splitEvenOddCPS {α β : Type} : List α → (List α → List α → β) → β
  | [], k => k [] []
  | [x], k => k [x] []
  | x :: y :: xs, k => splitEvenOddCPS xs fun es os => k (x :: es) (y :: os)

lemma splitEvenOddCPS_eq {α β : Type} :
    ∀ (l : List α) (k : List α → List α → β),
      splitEvenOddCPS l k = k (splitEvenOdd l).1 (splitEvenOdd l).2
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: xs, k => splitEvenOddCPS_eq xs (fun es os => k (_ :: es) (_ :: os))

noncomputable def BTree.ofList {α : Type} (d : α) : ℕ → List α → BTree α
  | 0, l => .leaf (l.headD d)
  | k + 1, l =>
    splitEvenOddCPS l fun e o =>
      .node (BTree.ofList d k e) (BTree.ofList d k o)

noncomputable def forceBTree {α β : Type} : BTree α → (BTree α → β) → β
  | .leaf v, k => k (.leaf v)
  | .node l r, k => forceBTree l fun l' => forceBTree r fun r' => k (.node l' r')

lemma forceBTree_eq {α β : Type} :
    ∀ (t : BTree α) (k : BTree α → β), forceBTree t k = k t
  | .leaf _, _ => rfl
  | .node l r, k => by
    simp only [forceBTree, forceBTree_eq]

lemma splitEvenOdd_getD_even {α : Type} (d : α) :
    ∀ (l : List α) (j : ℕ), (splitEvenOdd l).1.getD j d = l.getD (2 * j) d
  | [], _ => rfl
  | [x], 0 => rfl
  | [x], _ + 1 => rfl
  | x :: _ :: _, 0 => rfl
  | _ :: _ :: xs, j + 1 => by
    have h := splitEvenOdd_getD_even d xs j
    simpa [splitEvenOdd, Nat.mul_add] using h

lemma splitEvenOdd_getD_odd {α : Type} (d : α) :
    ∀ (l : List α) (j : ℕ), (splitEvenOdd l).2.getD j d = l.getD (2 * j + 1) d
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: _, 0 => rfl
  | _ :: _ :: xs, j + 1 => by
    have h := splitEvenOdd_getD_odd d xs j
    simpa [splitEvenOdd, Nat.mul_add] using h

theorem BTree.get_ofList {α : Type} (d : α) :
    ∀ (k : ℕ) (l : List α) (i : ℕ), i < 2 ^ k → (BTree.ofList d k l).get i = l.getD i d
  | 0, l, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    cases l <;> rfl
  | k + 1, l, i, hi => by
    have hdiv : i / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    unfold BTree.ofList BTree.get
    rw [splitEvenOddCPS_eq]
    by_cases he : i % 2 = 0
    · simp only [beq_iff_eq.mpr he, ↓reduceIte]
      rw [BTree.get_ofList d k (splitEvenOdd l).1 (i / 2) hdiv, splitEvenOdd_getD_even]
      congr 1
      omega
    · have hne : (i % 2 == 0) = false := beq_eq_false_iff_ne.mpr he
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [BTree.get_ofList d k (splitEvenOdd l).2 (i / 2) hdiv, splitEvenOdd_getD_odd]
      congr 1
      omega

noncomputable def forceInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat 0 => k 0
  | Int.ofNat (m + 1) => k (Int.ofNat (m + 1))
  | Int.negSucc 0 => k (-1)
  | Int.negSucc (m + 1) => k (Int.negSucc (m + 1))

lemma forceInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

noncomputable def forceIntList {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | x :: xs, k => forceInt x fun x' => forceIntList xs fun xs' => k (x' :: xs')

lemma forceIntList_eq {α : Type} (l : List ℤ) (k : List ℤ → α) :
    forceIntList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [forceIntList, forceInt_eq, ih]

lemma getD_replicate {α : Type} (x : α) :
    ∀ (n i : ℕ), (List.replicate n x).getD i x = x
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => getD_replicate x n i

/-! ## Exact 229-State Live Space, Sparse Edges (680 nnz), and `wLive` -/

noncomputable def liveStatesList : List State8 := [
  ⟨0, 0, 6, 1, 0, 0, 0, 0⟩, ⟨0, 0, 6, 1, 0, 1, 0, 0⟩, ⟨0, 0, 6, 1, 1, 0, 0, 0⟩, ⟨0, 0, 6, 1, 1, 1, 0, 0⟩,
  ⟨0, 0, 7, 0, 0, 0, 0, 0⟩, ⟨0, 0, 7, 0, 0, 1, 0, 0⟩, ⟨0, 0, 7, 0, 1, 0, 0, 0⟩, ⟨0, 1, 5, 1, 0, 0, 0, 0⟩,
  ⟨0, 1, 5, 1, 0, 1, 0, 0⟩, ⟨0, 1, 5, 1, 1, 0, 0, 0⟩, ⟨0, 1, 5, 1, 1, 1, 0, 0⟩, ⟨0, 1, 6, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 6, 0, 0, 1, 0, 0⟩, ⟨0, 1, 6, 0, 1, 0, 0, 0⟩, ⟨0, 2, 4, 1, 0, 0, 0, 0⟩, ⟨0, 2, 4, 1, 0, 1, 0, 0⟩,
  ⟨0, 2, 4, 1, 1, 0, 0, 0⟩, ⟨0, 2, 4, 1, 1, 1, 0, 0⟩, ⟨0, 2, 5, 0, 0, 0, 0, 0⟩, ⟨0, 2, 5, 0, 0, 1, 0, 0⟩,
  ⟨0, 2, 5, 0, 1, 0, 0, 0⟩, ⟨0, 3, 3, 1, 0, 0, 0, 0⟩, ⟨0, 3, 3, 1, 0, 1, 0, 0⟩, ⟨0, 3, 3, 1, 1, 0, 0, 0⟩,
  ⟨0, 3, 3, 1, 1, 1, 0, 0⟩, ⟨0, 3, 4, 0, 0, 0, 0, 0⟩, ⟨0, 3, 4, 0, 0, 1, 0, 0⟩, ⟨0, 3, 4, 0, 1, 0, 0, 0⟩,
  ⟨0, 4, 2, 1, 0, 0, 0, 0⟩, ⟨0, 4, 2, 1, 0, 1, 0, 0⟩, ⟨0, 4, 2, 1, 1, 0, 0, 0⟩, ⟨0, 4, 2, 1, 1, 1, 0, 0⟩,
  ⟨0, 4, 3, 0, 0, 0, 0, 0⟩, ⟨0, 4, 3, 0, 0, 1, 0, 0⟩, ⟨0, 4, 3, 0, 1, 0, 0, 0⟩, ⟨0, 5, 1, 1, 0, 0, 0, 0⟩,
  ⟨0, 5, 1, 1, 0, 1, 0, 0⟩, ⟨0, 5, 1, 1, 1, 0, 0, 0⟩, ⟨0, 5, 1, 1, 1, 1, 0, 0⟩, ⟨0, 5, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, 5, 2, 0, 0, 1, 0, 0⟩, ⟨0, 5, 2, 0, 1, 0, 0, 0⟩, ⟨0, 6, 0, 1, 0, 0, 0, 0⟩, ⟨0, 6, 0, 1, 0, 1, 0, 0⟩,
  ⟨0, 6, 0, 1, 1, 0, 0, 0⟩, ⟨0, 6, 0, 1, 1, 1, 0, 0⟩, ⟨0, 6, 1, 0, 0, 0, 0, 0⟩, ⟨0, 6, 1, 0, 0, 1, 0, 0⟩,
  ⟨0, 6, 1, 0, 1, 0, 0, 0⟩, ⟨0, 7, 0, 0, 0, 0, 0, 0⟩, ⟨0, 7, 0, 0, 0, 1, 0, 0⟩, ⟨0, 7, 0, 0, 1, 0, 0, 0⟩,
  ⟨1, 0, 4, 2, 0, 0, 0, 0⟩, ⟨1, 0, 4, 2, 0, 1, 0, 0⟩, ⟨1, 0, 4, 2, 1, 0, 0, 0⟩, ⟨1, 0, 4, 2, 1, 1, 0, 0⟩,
  ⟨1, 0, 5, 1, 0, 0, 0, 0⟩, ⟨1, 0, 5, 1, 0, 0, 0, 1⟩, ⟨1, 0, 5, 1, 0, 0, 1, 0⟩, ⟨1, 0, 5, 1, 0, 1, 0, 0⟩,
  ⟨1, 0, 5, 1, 0, 1, 1, 0⟩, ⟨1, 0, 5, 1, 1, 0, 0, 0⟩, ⟨1, 0, 5, 1, 1, 0, 0, 1⟩, ⟨1, 0, 6, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, 6, 0, 0, 0, 0, 1⟩, ⟨1, 0, 6, 0, 0, 0, 1, 0⟩, ⟨1, 1, 3, 2, 0, 0, 0, 0⟩, ⟨1, 1, 3, 2, 0, 1, 0, 0⟩,
  ⟨1, 1, 3, 2, 1, 0, 0, 0⟩, ⟨1, 1, 3, 2, 1, 1, 0, 0⟩, ⟨1, 1, 4, 1, 0, 0, 0, 0⟩, ⟨1, 1, 4, 1, 0, 0, 0, 1⟩,
  ⟨1, 1, 4, 1, 0, 0, 1, 0⟩, ⟨1, 1, 4, 1, 0, 1, 0, 0⟩, ⟨1, 1, 4, 1, 0, 1, 1, 0⟩, ⟨1, 1, 4, 1, 1, 0, 0, 0⟩,
  ⟨1, 1, 4, 1, 1, 0, 0, 1⟩, ⟨1, 1, 5, 0, 0, 0, 0, 0⟩, ⟨1, 1, 5, 0, 0, 0, 0, 1⟩, ⟨1, 1, 5, 0, 0, 0, 1, 0⟩,
  ⟨1, 2, 2, 2, 0, 0, 0, 0⟩, ⟨1, 2, 2, 2, 0, 1, 0, 0⟩, ⟨1, 2, 2, 2, 1, 0, 0, 0⟩, ⟨1, 2, 2, 2, 1, 1, 0, 0⟩,
  ⟨1, 2, 3, 1, 0, 0, 0, 0⟩, ⟨1, 2, 3, 1, 0, 0, 0, 1⟩, ⟨1, 2, 3, 1, 0, 0, 1, 0⟩, ⟨1, 2, 3, 1, 0, 1, 0, 0⟩,
  ⟨1, 2, 3, 1, 0, 1, 1, 0⟩, ⟨1, 2, 3, 1, 1, 0, 0, 0⟩, ⟨1, 2, 3, 1, 1, 0, 0, 1⟩, ⟨1, 2, 4, 0, 0, 0, 0, 0⟩,
  ⟨1, 2, 4, 0, 0, 0, 0, 1⟩, ⟨1, 2, 4, 0, 0, 0, 1, 0⟩, ⟨1, 3, 1, 2, 0, 0, 0, 0⟩, ⟨1, 3, 1, 2, 0, 1, 0, 0⟩,
  ⟨1, 3, 1, 2, 1, 0, 0, 0⟩, ⟨1, 3, 1, 2, 1, 1, 0, 0⟩, ⟨1, 3, 2, 1, 0, 0, 0, 0⟩, ⟨1, 3, 2, 1, 0, 0, 0, 1⟩,
  ⟨1, 3, 2, 1, 0, 0, 1, 0⟩, ⟨1, 3, 2, 1, 0, 1, 0, 0⟩, ⟨1, 3, 2, 1, 0, 1, 1, 0⟩, ⟨1, 3, 2, 1, 1, 0, 0, 0⟩,
  ⟨1, 3, 2, 1, 1, 0, 0, 1⟩, ⟨1, 3, 3, 0, 0, 0, 0, 0⟩, ⟨1, 3, 3, 0, 0, 0, 0, 1⟩, ⟨1, 3, 3, 0, 0, 0, 1, 0⟩,
  ⟨1, 4, 0, 2, 0, 0, 0, 0⟩, ⟨1, 4, 0, 2, 0, 1, 0, 0⟩, ⟨1, 4, 0, 2, 1, 0, 0, 0⟩, ⟨1, 4, 0, 2, 1, 1, 0, 0⟩,
  ⟨1, 4, 1, 1, 0, 0, 0, 0⟩, ⟨1, 4, 1, 1, 0, 0, 0, 1⟩, ⟨1, 4, 1, 1, 0, 0, 1, 0⟩, ⟨1, 4, 1, 1, 0, 1, 0, 0⟩,
  ⟨1, 4, 1, 1, 0, 1, 1, 0⟩, ⟨1, 4, 1, 1, 1, 0, 0, 0⟩, ⟨1, 4, 1, 1, 1, 0, 0, 1⟩, ⟨1, 4, 2, 0, 0, 0, 0, 0⟩,
  ⟨1, 4, 2, 0, 0, 0, 0, 1⟩, ⟨1, 4, 2, 0, 0, 0, 1, 0⟩, ⟨1, 5, 0, 1, 0, 0, 0, 0⟩, ⟨1, 5, 0, 1, 0, 0, 0, 1⟩,
  ⟨1, 5, 0, 1, 0, 0, 1, 0⟩, ⟨1, 5, 0, 1, 0, 1, 0, 0⟩, ⟨1, 5, 0, 1, 0, 1, 1, 0⟩, ⟨1, 5, 0, 1, 1, 0, 0, 0⟩,
  ⟨1, 5, 0, 1, 1, 0, 0, 1⟩, ⟨1, 5, 1, 0, 0, 0, 0, 0⟩, ⟨1, 5, 1, 0, 0, 0, 0, 1⟩, ⟨1, 5, 1, 0, 0, 0, 1, 0⟩,
  ⟨1, 6, 0, 0, 0, 0, 0, 0⟩, ⟨1, 6, 0, 0, 0, 0, 0, 1⟩, ⟨1, 6, 0, 0, 0, 0, 1, 0⟩, ⟨2, 0, 2, 3, 0, 0, 0, 0⟩,
  ⟨2, 0, 2, 3, 0, 1, 0, 0⟩, ⟨2, 0, 2, 3, 1, 0, 0, 0⟩, ⟨2, 0, 2, 3, 1, 1, 0, 0⟩, ⟨2, 0, 3, 2, 0, 0, 0, 0⟩,
  ⟨2, 0, 3, 2, 0, 0, 0, 1⟩, ⟨2, 0, 3, 2, 0, 0, 1, 0⟩, ⟨2, 0, 3, 2, 0, 1, 0, 0⟩, ⟨2, 0, 3, 2, 0, 1, 1, 0⟩,
  ⟨2, 0, 3, 2, 1, 0, 0, 0⟩, ⟨2, 0, 3, 2, 1, 0, 0, 1⟩, ⟨2, 0, 4, 1, 0, 0, 0, 0⟩, ⟨2, 0, 4, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 4, 1, 0, 0, 1, 0⟩, ⟨2, 0, 4, 1, 0, 0, 1, 1⟩, ⟨2, 1, 1, 3, 0, 0, 0, 0⟩, ⟨2, 1, 1, 3, 0, 1, 0, 0⟩,
  ⟨2, 1, 1, 3, 1, 0, 0, 0⟩, ⟨2, 1, 1, 3, 1, 1, 0, 0⟩, ⟨2, 1, 2, 2, 0, 0, 0, 0⟩, ⟨2, 1, 2, 2, 0, 0, 0, 1⟩,
  ⟨2, 1, 2, 2, 0, 0, 1, 0⟩, ⟨2, 1, 2, 2, 0, 1, 0, 0⟩, ⟨2, 1, 2, 2, 0, 1, 1, 0⟩, ⟨2, 1, 2, 2, 1, 0, 0, 0⟩,
  ⟨2, 1, 2, 2, 1, 0, 0, 1⟩, ⟨2, 1, 3, 1, 0, 0, 0, 0⟩, ⟨2, 1, 3, 1, 0, 0, 0, 1⟩, ⟨2, 1, 3, 1, 0, 0, 1, 0⟩,
  ⟨2, 1, 3, 1, 0, 0, 1, 1⟩, ⟨2, 2, 0, 3, 0, 0, 0, 0⟩, ⟨2, 2, 0, 3, 0, 1, 0, 0⟩, ⟨2, 2, 0, 3, 1, 0, 0, 0⟩,
  ⟨2, 2, 0, 3, 1, 1, 0, 0⟩, ⟨2, 2, 1, 2, 0, 0, 0, 0⟩, ⟨2, 2, 1, 2, 0, 0, 0, 1⟩, ⟨2, 2, 1, 2, 0, 0, 1, 0⟩,
  ⟨2, 2, 1, 2, 0, 1, 0, 0⟩, ⟨2, 2, 1, 2, 0, 1, 1, 0⟩, ⟨2, 2, 1, 2, 1, 0, 0, 0⟩, ⟨2, 2, 1, 2, 1, 0, 0, 1⟩,
  ⟨2, 2, 2, 1, 0, 0, 0, 0⟩, ⟨2, 2, 2, 1, 0, 0, 0, 1⟩, ⟨2, 2, 2, 1, 0, 0, 1, 0⟩, ⟨2, 2, 2, 1, 0, 0, 1, 1⟩,
  ⟨2, 3, 0, 2, 0, 0, 0, 0⟩, ⟨2, 3, 0, 2, 0, 0, 0, 1⟩, ⟨2, 3, 0, 2, 0, 0, 1, 0⟩, ⟨2, 3, 0, 2, 0, 1, 0, 0⟩,
  ⟨2, 3, 0, 2, 0, 1, 1, 0⟩, ⟨2, 3, 0, 2, 1, 0, 0, 0⟩, ⟨2, 3, 0, 2, 1, 0, 0, 1⟩, ⟨2, 3, 1, 1, 0, 0, 0, 0⟩,
  ⟨2, 3, 1, 1, 0, 0, 0, 1⟩, ⟨2, 3, 1, 1, 0, 0, 1, 0⟩, ⟨2, 3, 1, 1, 0, 0, 1, 1⟩, ⟨2, 4, 0, 1, 0, 0, 0, 0⟩,
  ⟨2, 4, 0, 1, 0, 0, 0, 1⟩, ⟨2, 4, 0, 1, 0, 0, 1, 0⟩, ⟨2, 4, 0, 1, 0, 0, 1, 1⟩, ⟨3, 0, 0, 4, 0, 0, 0, 0⟩,
  ⟨3, 0, 0, 4, 0, 1, 0, 0⟩, ⟨3, 0, 0, 4, 1, 0, 0, 0⟩, ⟨3, 0, 0, 4, 1, 1, 0, 0⟩, ⟨3, 0, 1, 3, 0, 0, 0, 0⟩,
  ⟨3, 0, 1, 3, 0, 0, 0, 1⟩, ⟨3, 0, 1, 3, 0, 0, 1, 0⟩, ⟨3, 0, 1, 3, 0, 1, 0, 0⟩, ⟨3, 0, 1, 3, 0, 1, 1, 0⟩,
  ⟨3, 0, 1, 3, 1, 0, 0, 0⟩, ⟨3, 0, 1, 3, 1, 0, 0, 1⟩, ⟨3, 0, 2, 2, 0, 0, 0, 0⟩, ⟨3, 0, 2, 2, 0, 0, 0, 1⟩,
  ⟨3, 0, 2, 2, 0, 0, 1, 0⟩, ⟨3, 0, 2, 2, 0, 0, 1, 1⟩, ⟨3, 1, 0, 3, 0, 0, 0, 0⟩, ⟨3, 1, 0, 3, 0, 0, 0, 1⟩,
  ⟨3, 1, 0, 3, 0, 0, 1, 0⟩, ⟨3, 1, 0, 3, 0, 1, 0, 0⟩, ⟨3, 1, 0, 3, 0, 1, 1, 0⟩, ⟨3, 1, 0, 3, 1, 0, 0, 0⟩,
  ⟨3, 1, 0, 3, 1, 0, 0, 1⟩, ⟨3, 1, 1, 2, 0, 0, 0, 0⟩, ⟨3, 1, 1, 2, 0, 0, 0, 1⟩, ⟨3, 1, 1, 2, 0, 0, 1, 0⟩,
  ⟨3, 1, 1, 2, 0, 0, 1, 1⟩, ⟨3, 2, 0, 2, 0, 0, 0, 0⟩, ⟨3, 2, 0, 2, 0, 0, 0, 1⟩, ⟨3, 2, 0, 2, 0, 0, 1, 0⟩,
  ⟨3, 2, 0, 2, 0, 0, 1, 1⟩, ⟨4, 0, 0, 3, 0, 0, 0, 0⟩, ⟨4, 0, 0, 3, 0, 0, 0, 1⟩, ⟨4, 0, 0, 3, 0, 0, 1, 0⟩,
  ⟨4, 0, 0, 3, 0, 0, 1, 1⟩
]

noncomputable def liveStates (i : Fin 229) : State8 :=
  liveStatesList.getD i.val zeroState

noncomputable def liveEdgesRaw : List (List (ℕ × ℕ)) := [
  [(1, 1), (57, 6), (2, 1), (0, 6)], [(3, 1), (1, 7), (57, 6)],
  [(3, 1), (62, 6), (2, 7)], [(3, 8), (62, 6)],
  [(5, 1), (64, 7), (6, 1), (4, 7)], [(5, 8), (64, 7)],
  [(6, 8)], [(8, 1), (71, 5), (9, 1), (58, 1), (7, 6), (52, 5)],
  [(10, 1), (60, 1), (8, 7), (53, 5), (71, 5)], [(10, 1), (76, 5), (9, 7), (54, 5), (58, 1)],
  [(10, 8), (55, 5), (76, 5), (60, 1)], [(12, 1), (78, 6), (13, 1), (65, 1), (11, 7), (56, 6)],
  [(12, 8), (59, 6), (78, 6)], [(13, 8), (61, 6), (65, 1)],
  [(15, 1), (85, 4), (16, 1), (72, 2), (14, 6), (66, 8)], [(17, 1), (74, 2), (15, 7), (67, 8), (85, 4)],
  [(17, 1), (90, 4), (16, 7), (68, 8), (72, 2)], [(17, 8), (69, 8), (90, 4), (74, 2)],
  [(19, 1), (92, 5), (20, 1), (79, 2), (18, 7), (70, 10)], [(19, 8), (73, 10), (92, 5)],
  [(20, 8), (75, 10), (79, 2)], [(22, 1), (99, 3), (23, 1), (86, 3), (21, 6), (80, 9)],
  [(24, 1), (88, 3), (22, 7), (81, 9), (99, 3)], [(24, 1), (104, 3), (23, 7), (82, 9), (86, 3)],
  [(24, 8), (83, 9), (104, 3), (88, 3)], [(26, 1), (106, 4), (27, 1), (93, 3), (25, 7), (84, 12)],
  [(26, 8), (87, 12), (106, 4)], [(27, 8), (89, 12), (93, 3)],
  [(29, 1), (113, 2), (30, 1), (100, 4), (28, 6), (94, 8)], [(31, 1), (102, 4), (29, 7), (95, 8), (113, 2)],
  [(31, 1), (118, 2), (30, 7), (96, 8), (100, 4)], [(31, 8), (97, 8), (118, 2), (102, 4)],
  [(33, 1), (120, 3), (34, 1), (107, 4), (32, 7), (98, 12)], [(33, 8), (101, 12), (120, 3)],
  [(34, 8), (103, 12), (107, 4)], [(36, 1), (123, 1), (37, 1), (114, 5), (35, 6), (108, 5)],
  [(38, 1), (116, 5), (36, 7), (109, 5), (123, 1)], [(38, 1), (128, 1), (37, 7), (110, 5), (114, 5)],
  [(38, 8), (111, 5), (128, 1), (116, 5)], [(40, 1), (130, 2), (41, 1), (121, 5), (39, 7), (112, 10)],
  [(40, 8), (115, 10), (130, 2)], [(41, 8), (117, 10), (121, 5)],
  [(43, 1), (44, 1), (124, 6), (42, 6)], [(45, 1), (126, 6), (43, 7)],
  [(45, 1), (44, 7), (124, 6)], [(45, 8), (126, 6)],
  [(47, 1), (133, 1), (48, 1), (131, 6), (46, 7), (122, 6)], [(47, 8), (125, 6), (133, 1)],
  [(48, 8), (127, 6), (131, 6)], [(50, 1), (51, 1), (134, 7), (49, 7)],
  [(50, 8)], [(51, 8), (134, 7)],
  [(53, 2), (140, 4), (54, 2), (52, 10)], [(55, 2), (53, 12), (140, 4)],
  [(55, 2), (145, 4), (54, 12)], [(55, 14), (145, 4)],
  [(59, 2), (147, 5), (61, 2), (56, 12)], [(62, 2), (57, 12)],
  [(60, 2), (149, 5), (58, 12)], [(59, 14), (147, 5)],
  [(60, 14), (149, 5)], [(61, 14)],
  [(62, 14)], [(63, 14)],
  [(64, 14)], [(65, 14)],
  [(67, 2), (155, 3), (68, 2), (141, 1), (66, 10), (135, 3)], [(69, 2), (143, 1), (67, 12), (136, 3), (155, 3)],
  [(69, 2), (160, 3), (68, 12), (137, 3), (141, 1)], [(69, 14), (138, 3), (160, 3), (143, 1)],
  [(73, 2), (162, 4), (75, 2), (148, 1), (70, 12), (139, 4)], [(76, 2), (149, 1), (71, 12), (140, 4)],
  [(74, 2), (164, 4), (72, 12), (141, 4)], [(73, 14), (142, 4), (162, 4)],
  [(74, 14), (143, 4), (164, 4)], [(75, 14), (144, 4), (148, 1)],
  [(76, 14), (145, 4), (149, 1)], [(77, 14), (146, 5)],
  [(78, 14), (147, 5)], [(79, 14), (148, 5)],
  [(81, 2), (170, 2), (82, 2), (156, 2), (80, 10), (150, 4)], [(83, 2), (158, 2), (81, 12), (151, 4), (170, 2)],
  [(83, 2), (175, 2), (82, 12), (152, 4), (156, 2)], [(83, 14), (153, 4), (175, 2), (158, 2)],
  [(87, 2), (177, 3), (89, 2), (163, 2), (84, 12), (154, 6)], [(90, 2), (164, 2), (85, 12), (155, 6)],
  [(88, 2), (179, 3), (86, 12), (156, 6)], [(87, 14), (157, 6), (177, 3)],
  [(88, 14), (158, 6), (179, 3)], [(89, 14), (159, 6), (163, 2)],
  [(90, 14), (160, 6), (164, 2)], [(91, 14), (161, 8)],
  [(92, 14), (162, 8)], [(93, 14), (163, 8)],
  [(95, 2), (181, 1), (96, 2), (171, 3), (94, 10), (165, 3)], [(97, 2), (173, 3), (95, 12), (166, 3), (181, 1)],
  [(97, 2), (186, 1), (96, 12), (167, 3), (171, 3)], [(97, 14), (168, 3), (186, 1), (173, 3)],
  [(101, 2), (188, 2), (103, 2), (178, 3), (98, 12), (169, 6)], [(104, 2), (179, 3), (99, 12), (170, 6)],
  [(102, 2), (190, 2), (100, 12), (171, 6)], [(101, 14), (172, 6), (188, 2)],
  [(102, 14), (173, 6), (190, 2)], [(103, 14), (174, 6), (178, 3)],
  [(104, 14), (175, 6), (179, 3)], [(105, 14), (176, 9)],
  [(106, 14), (177, 9)], [(107, 14), (178, 9)],
  [(109, 2), (110, 2), (182, 4), (108, 10)], [(111, 2), (184, 4), (109, 12)],
  [(111, 2), (110, 12), (182, 4)], [(111, 14), (184, 4)],
  [(115, 2), (192, 1), (117, 2), (189, 4), (112, 12), (180, 4)], [(118, 2), (190, 4), (113, 12), (181, 4)],
  [(116, 2), (194, 1), (114, 12), (182, 4)], [(115, 14), (183, 4), (192, 1)],
  [(116, 14), (184, 4), (194, 1)], [(117, 14), (185, 4), (189, 4)],
  [(118, 14), (186, 4), (190, 4)], [(119, 14), (187, 8)],
  [(120, 14), (188, 8)], [(121, 14), (189, 8)],
  [(125, 2), (127, 2), (193, 5), (122, 12)], [(128, 2), (194, 5), (123, 12)],
  [(126, 2), (124, 12)], [(125, 14)],
  [(126, 14)], [(127, 14), (193, 5)],
  [(128, 14), (194, 5)], [(129, 14), (191, 5)],
  [(130, 14), (192, 5)], [(131, 14), (193, 5)],
  [(132, 14)], [(133, 14)],
  [(134, 14)], [(136, 3), (200, 2), (137, 3), (135, 12)],
  [(138, 3), (136, 15), (200, 2)], [(138, 3), (205, 2), (137, 15)],
  [(138, 18), (205, 2)], [(142, 3), (207, 3), (144, 3), (139, 15)],
  [(145, 3), (140, 15)], [(143, 3), (209, 3), (141, 15)],
  [(142, 18), (207, 3)], [(143, 18), (209, 3)],
  [(144, 18)], [(145, 18)],
  [(146, 18)], [(147, 18)],
  [(148, 18)], [(149, 18)],
  [(151, 3), (211, 1), (152, 3), (201, 1), (150, 12), (195, 1)], [(153, 3), (203, 1), (151, 15), (196, 1), (211, 1)],
  [(153, 3), (216, 1), (152, 15), (197, 1), (201, 1)], [(153, 18), (198, 1), (216, 1), (203, 1)],
  [(157, 3), (218, 2), (159, 3), (208, 1), (154, 15), (199, 2)], [(160, 3), (209, 1), (155, 15), (200, 2)],
  [(158, 3), (220, 2), (156, 15), (201, 2)], [(157, 18), (202, 2), (218, 2)],
  [(158, 18), (203, 2), (220, 2)], [(159, 18), (204, 2), (208, 1)],
  [(160, 18), (205, 2), (209, 1)], [(161, 18), (206, 3)],
  [(162, 18), (207, 3)], [(163, 18), (208, 3)],
  [(164, 18), (209, 3)], [(166, 3), (167, 3), (212, 2), (165, 12)],
  [(168, 3), (214, 2), (166, 15)], [(168, 3), (167, 15), (212, 2)],
  [(168, 18), (214, 2)], [(172, 3), (222, 1), (174, 3), (219, 2), (169, 15), (210, 2)],
  [(175, 3), (220, 2), (170, 15), (211, 2)], [(173, 3), (224, 1), (171, 15), (212, 2)],
  [(172, 18), (213, 2), (222, 1)], [(173, 18), (214, 2), (224, 1)],
  [(174, 18), (215, 2), (219, 2)], [(175, 18), (216, 2), (220, 2)],
  [(176, 18), (217, 4)], [(177, 18), (218, 4)],
  [(178, 18), (219, 4)], [(179, 18), (220, 4)],
  [(183, 3), (185, 3), (223, 3), (180, 15)], [(186, 3), (224, 3), (181, 15)],
  [(184, 3), (182, 15)], [(183, 18)],
  [(184, 18)], [(185, 18), (223, 3)],
  [(186, 18), (224, 3)], [(187, 18), (221, 3)],
  [(188, 18), (222, 3)], [(189, 18), (223, 3)],
  [(190, 18), (224, 3)], [(191, 18)],
  [(192, 18)], [(193, 18)],
  [(194, 18)], [(196, 4), (197, 4), (195, 12)],
  [(198, 4), (196, 16)], [(198, 4), (197, 16)],
  [(198, 20)], [(202, 4), (226, 1), (204, 4), (199, 16)],
  [(205, 4), (200, 16)], [(203, 4), (228, 1), (201, 16)],
  [(202, 20), (226, 1)], [(203, 20), (228, 1)],
  [(204, 20)], [(205, 20)],
  [(206, 20)], [(207, 20)],
  [(208, 20)], [(209, 20)],
  [(213, 4), (215, 4), (227, 1), (210, 16)], [(216, 4), (228, 1), (211, 16)],
  [(214, 4), (212, 16)], [(213, 20)],
  [(214, 20)], [(215, 20), (227, 1)],
  [(216, 20), (228, 1)], [(217, 20), (225, 1)],
  [(218, 20), (226, 1)], [(219, 20), (227, 1)],
  [(220, 20), (228, 1)], [(221, 20)],
  [(222, 20)], [(223, 20)],
  [(224, 20)], [(225, 20)],
  [(226, 20)], [(227, 20)],
  [(228, 20)]
]

noncomputable def liveEdges (i : Fin 229) : List (Fin 229 × ℕ) :=
  (liveEdgesRaw.getD i.val []).map fun p => (Fin.ofNat 229 p.1, p.2)

noncomputable def wLiveNatList : List ℕ := [
  720, 720, 720, 720, 5040, 0, 5040, 120, 120, 120, 120, 0,
  0, 0, 48, 48, 48, 48, 0, 0, 0, 36, 36, 36,
  36, 0, 0, 0, 48, 48, 48, 48, 0, 0, 0, 120,
  120, 120, 120, 0, 0, 0, 720, 720, 720, 720, 0, 0,
  0, 5040, 5040, 0, 240, 240, 240, 240, 840, 720, 120, 120,
  120, 720, 720, 720, 720, 720, 96, 96, 96, 96, 168, 120,
  48, 48, 48, 120, 120, 120, 120, 120, 72, 72, 72, 72,
  84, 48, 36, 36, 36, 48, 48, 48, 48, 48, 96, 96,
  96, 96, 84, 36, 48, 48, 48, 36, 36, 36, 36, 36,
  240, 240, 240, 240, 168, 48, 120, 120, 120, 48, 48, 48,
  48, 48, 840, 120, 720, 720, 720, 120, 120, 120, 120, 120,
  720, 720, 720, 144, 144, 144, 144, 336, 240, 96, 96, 96,
  240, 240, 240, 240, 240, 240, 108, 108, 108, 108, 168, 96,
  72, 72, 72, 96, 96, 96, 96, 96, 96, 144, 144, 144,
  144, 168, 72, 96, 96, 96, 72, 72, 72, 72, 72, 72,
  336, 96, 240, 240, 240, 96, 96, 96, 96, 96, 96, 240,
  240, 240, 240, 144, 144, 144, 144, 252, 144, 108, 108, 108,
  144, 144, 144, 144, 144, 144, 252, 108, 144, 144, 144, 108,
  108, 108, 108, 108, 108, 144, 144, 144, 144, 144, 144, 144,
  144
]

noncomputable def wLiveList : List ℤ := wLiveNatList.map Int.ofNat

noncomputable def wLive (i : Fin 229) : ℤ :=
  (wLiveNatList.getD i.val 0 : ℤ)

noncomputable def validFlags9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1),
   (0, 1, 0, 0), (0, 1, 1, 0), (1, 0, 0, 0), (1, 0, 0, 1), (1, 1, 0, 0)]

noncomputable def enumLive229 : List State8 :=
  (List.range 8).flatMap fun uu =>
  (List.range (8 - uu)).flatMap fun uv =>
  (List.range (8 - uu - uv)).flatMap fun vu =>
    let vv := 7 - uu - uv - vu
    validFlags9.flatMap fun fl =>
      let s : State8 := ⟨uu, uv, vu, vv, fl.1, fl.2.1, fl.2.2.1, fl.2.2.2⟩
      if boundedStateBool s && !deadStateBool s then [s] else []

/-! ## Sparse Transfer Matrix and Transpose Duality -/

noncomputable def edgeWeight (i j : Fin 229) : ℤ :=
  ((liveEdges i).map fun e => if e.1 = j then (e.2 : ℤ) else 0).sum

noncomputable def TMat : Matrix (Fin 229) (Fin 229) ℤ :=
  Matrix.of fun j i => edgeWeight i j

lemma sum_edge_indicator (z : Fin 229 → ℤ) :
    ∀ (l : List (Fin 229 × ℕ)),
      ∑ j : Fin 229, ((l.map fun e => if e.1 = j then (e.2 : ℤ) else 0).sum) * z j =
        (l.map fun e => (e.2 : ℤ) * z e.1).sum
  | [] => by simp
  | e :: es => by
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [sum_edge_indicator z es]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem transpose_mulVec_eq_sparse (z : Fin 229 → ℤ) (i : Fin 229) :
    (TMatᵀ *ᵥ z) i = ((liveEdges i).map fun e => (e.2 : ℤ) * z e.1).sum := by
  change ∑ j : Fin 229, edgeWeight i j * z j = _
  exact sum_edge_indicator z (liveEdges i)

theorem dotProduct_TMat_mulVec (z u : Fin 229 → ℤ) :
    ∑ i : Fin 229, z i * (TMat *ᵥ u) i = ∑ i : Fin 229, (TMatᵀ *ᵥ z) i * u i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dotProduct_TMat_pow (z u : Fin 229 → ℤ) (m : ℕ) :
    ∑ i : Fin 229, z i * ((TMat ^ m) *ᵥ u) i = ∑ i : Fin 229, ((TMatᵀ ^ m) *ᵥ z) i * u i := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, dotProduct_TMat_mulVec, ih, Matrix.mulVec_mulVec,
      ← pow_succ]

/-! ## Kernel-Verified Soundness: Completeness, Injectivity, `wLive`, and `liveEdges` -/

noncomputable def state8ToList (s : State8) : List ℕ :=
  [s.uu, s.uv, s.vu, s.vv, s.su, s.ut, s.sv, s.vt]

noncomputable def ltNatList : List ℕ → List ℕ → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if a == b then ltNatList as bs else Nat.blt a b

noncomputable def ltState8 (a b : State8) : Bool :=
  ltNatList (state8ToList a) (state8ToList b)

lemma ltNatList_trans :
    ∀ (as bs cs : List ℕ), ltNatList as bs = true → ltNatList bs cs = true →
      ltNatList as cs = true
  | [], _, _, h, _ => by simp [ltNatList] at h
  | _ :: _, [], _, h, _ => by simp [ltNatList] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltNatList] at h
  | a :: as, b :: bs, c :: cs, hab, hbc => by
    unfold ltNatList at hab hbc ⊢
    by_cases h1 : a = b
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at hab
      by_cases h2 : a = c
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte] at hbc ⊢
        exact ltNatList_trans as bs cs hab hbc
      · have hne : (a == c) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
        exact hbc
    · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr h1
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq] at hab
      by_cases h2 : b = c
      · subst h2
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq]
        exact hab
      · have hne2 : (b == c) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hne2, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq] at hbc
        have hne3 : (a == c) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hne3, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq]
        omega

lemma ltNatList_irrefl : ∀ (as : List ℕ), ltNatList as as = false
  | [] => rfl
  | a :: as => by
    simp only [ltNatList, beq_self_eq_true, ↓reduceIte]
    exact ltNatList_irrefl as

lemma ltState8_trans {a b c : State8} (hab : ltState8 a b = true)
    (hbc : ltState8 b c = true) : ltState8 a c = true :=
  ltNatList_trans (state8ToList a) (state8ToList b) (state8ToList c) hab hbc

lemma ltState8_irrefl (a : State8) : ltState8 a a = false :=
  ltNatList_irrefl (state8ToList a)

noncomputable def isSortedState8 : List State8 → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => ltState8 a b && isSortedState8 (b :: xs)

lemma isSortedState8_lt :
    ∀ (l : List State8), isSortedState8 l = true →
      ∀ (i j : ℕ), i < j → j < l.length → ltState8 (l.getD i zeroState) (l.getD j zeroState) = true
  | [], _, _, _, _, hj => by simp at hj
  | [_], _, _, _, hij, hj => by simp at hj; omega
  | a :: b :: xs, h, i, j, hij, hj => by
    simp only [isSortedState8, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => exact h.1
        | succ j'' =>
          have hj' : j'' + 1 < (b :: xs).length := by simp at hj ⊢; omega
          have hbj := isSortedState8_lt (b :: xs) h.2 0 (j'' + 1) (by omega) hj'
          exact ltState8_trans h.1 hbj
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact isSortedState8_lt (b :: xs) h.2 i' j' (by omega) (by simp at hj ⊢; omega)

theorem enumLive229_eq : beqListState8 enumLive229 liveStatesList = true := by decide +kernel
theorem liveStatesList_length : liveStatesList.length = 229 := by decide +kernel
theorem liveEdgesRaw_length : liveEdgesRaw.length = 229 := by decide +kernel
theorem wLiveNatList_length : wLiveNatList.length = 229 := by decide +kernel
theorem liveStatesList_sorted : isSortedState8 liveStatesList = true := by decide +kernel
theorem liveStatesList_all_bounded : liveStatesList.all boundedStateBool = true := by decide +kernel

theorem liveStates_bounded (i : Fin 229) : BoundedState (liveStates i) := by
  have hmem : liveStates i ∈ liveStatesList := by
    unfold liveStates
    have hlt : i.val < liveStatesList.length := by rw [liveStatesList_length]; exact i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hb := List.all_eq_true.mp liveStatesList_all_bounded (liveStates i) hmem
  exact (boundedStateBool_eq_true _).mp hb

theorem liveStates_injective : Function.Injective liveStates := by
  intro i j hij
  by_contra hne
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have h := isSortedState8_lt liveStatesList liveStatesList_sorted i.val j.val hlt
      (by rw [liveStatesList_length]; exact j.isLt)
    change ltState8 (liveStates i) (liveStates j) = true at h
    rw [hij, ltState8_irrefl] at h
    exact Bool.false_ne_true h
  · have h := isSortedState8_lt liveStatesList liveStatesList_sorted j.val i.val hgt
      (by rw [liveStatesList_length]; exact i.isLt)
    change ltState8 (liveStates j) (liveStates i) = true at h
    rw [hij, ltState8_irrefl] at h
    exact Bool.false_ne_true h

theorem mem_liveStates_of_bounded_sum7_not_dead (s : State8)
    (hb : BoundedState s) (hsum : s.uu + s.uv + s.vu + s.vv = 7) (hnd : ¬ DeadState s) :
    ∃ i : Fin 229, liveStates i = s := by
  have heq_enum : enumLive229 = liveStatesList := (beqListState8_eq_true _ _).mp enumLive229_eq
  have hmem_enum : s ∈ enumLive229 := by
    rcases hb with ⟨h1, h2, h3, h4⟩
    have hbb : boundedStateBool s = true := (boundedStateBool_eq_true s).mpr ⟨h1, h2, h3, h4⟩
    have hdb : deadStateBool s = false := by
      cases hd : deadStateBool s
      · rfl
      · exact absurd ((deadStateBool_eq_true s).mp hd) hnd
    have hvv : 7 - s.uu - s.uv - s.vu = s.vv := by omega
    have hs_mk : (⟨s.uu, s.uv, s.vu, 7 - s.uu - s.uv - s.vu, s.su, s.ut, s.sv, s.vt⟩ : State8) = s := by
      apply State8.ext
      · rfl
      · rfl
      · rfl
      · exact hvv
      · rfl
      · rfl
      · rfl
      · rfl
    have hfl : (s.su, s.ut, s.sv, s.vt) ∈ validFlags9 := by
      have hsu : s.su = 0 ∨ s.su = 1 := by omega
      have hut : s.ut = 0 ∨ s.ut = 1 := by omega
      have hsv : s.sv = 0 ∨ s.sv = 1 := by omega
      have hvt : s.vt = 0 ∨ s.vt = 1 := by omega
      rcases hsu with hsu | hsu <;> rcases hut with hut | hut <;>
        rcases hsv with hsv | hsv <;> rcases hvt with hvt | hvt <;>
        first | omega | (rw [hsu, hut, hsv, hvt]; decide)
    unfold enumLive229
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨s.uu, by omega, s.uv, by omega, s.vu, by omega,
            (s.su, s.ut, s.sv, s.vt), hfl, ?_⟩
    rw [hs_mk, hbb, hdb]
    simp
  have hmem : s ∈ liveStatesList := heq_enum ▸ hmem_enum
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hlt, hget⟩
  refine ⟨⟨idx, liveStatesList_length ▸ hlt⟩, ?_⟩
  unfold liveStates
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hget

lemma list_getD_eq_of_map_eq {α β : Type} [BEq β] [LawfulBEq β] (f : α → β)
    (da : α) (db : β) :
    ∀ (l1 : List α) (l2 : List β), (l1.map f == l2) = true →
      ∀ i < l1.length, l2.getD i db = f (l1.getD i da)
  | [], [], _, _, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, b :: bs, h, i, hi => by
    simp only [List.map_cons, beq_iff_eq, List.cons.injEq] at h
    cases i with
    | zero => exact h.1.symm
    | succ i' =>
      exact list_getD_eq_of_map_eq f da db as bs (beq_iff_eq.mpr h.2) i' (by simp at hi; omega)

theorem wLiveNatList_check :
    (liveStatesList.map closeKUV == wLiveNatList) = true := by decide +kernel

theorem wLive_sound (i : Fin 229) : wLive i = (closeKUV (liveStates i) : ℤ) := by
  unfold wLive liveStates
  congr 1
  exact list_getD_eq_of_map_eq closeKUV zeroState 0 liveStatesList wLiveNatList
    wLiveNatList_check i.val (by rw [liveStatesList_length]; exact i.isLt)

noncomputable def liveStatesTree : BTree State8 := BTree.ofList zeroState 8 liveStatesList

noncomputable def checkLiveEdgeRow (stTree : BTree State8) (s : State8) (edges : List (ℕ × ℕ)) : Bool :=
  let livePart := (bulkStepList s).filter fun p => !(validStateBool p.1 && deadStateBool p.1)
  edges.all (fun e => Nat.blt e.1 229) &&
  beqEdgeList livePart (edges.map fun e => (stTree.get e.1, e.2))

noncomputable def checkAllLiveRowsAux (stTree : BTree State8) : List State8 → List (List (ℕ × ℕ)) → Bool
  | [], [] => true
  | s :: ss, es :: ess => checkLiveEdgeRow stTree s es && checkAllLiveRowsAux stTree ss ess
  | _, _ => false

theorem checkAllLiveRows_ok :
    forceBTree liveStatesTree (fun t => checkAllLiveRowsAux t liveStatesList liveEdgesRaw) = true := by
  decide +kernel

theorem checkAllLiveRows_ok' :
    checkAllLiveRowsAux liveStatesTree liveStatesList liveEdgesRaw = true := by
  simpa only [forceBTree_eq] using checkAllLiveRows_ok

lemma checkAllLiveRowsAux_getD (stTree : BTree State8) :
    ∀ (ss : List State8) (ess : List (List (ℕ × ℕ))),
      checkAllLiveRowsAux stTree ss ess = true →
      ∀ i < ss.length, checkLiveEdgeRow stTree (ss.getD i zeroState) (ess.getD i []) = true
  | [], [], _, _, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [checkAllLiveRowsAux] at h
  | _ :: _, [], h, _, _ => by simp [checkAllLiveRowsAux] at h
  | s :: ss, es :: ess, h, i, hi => by
    simp only [checkAllLiveRowsAux, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact checkAllLiveRowsAux_getD stTree ss ess h.2 i' (by simp at hi; omega)

lemma liveEdgesRaw_bounds (i : Fin 229) :
    ∀ e ∈ liveEdgesRaw.getD i.val [], e.1 < 229 := by
  have hrow := checkAllLiveRowsAux_getD liveStatesTree liveStatesList liveEdgesRaw
    checkAllLiveRows_ok' i.val (by rw [liveStatesList_length]; exact i.isLt)
  simp only [checkLiveEdgeRow, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hrow
  exact hrow.1

theorem liveEdges_sound (i : Fin 229) :
    ((bulkStepList (liveStates i)).filter fun p => !(validStateBool p.1 && deadStateBool p.1)) =
      (liveEdges i).map (fun e => (liveStates e.1, e.2)) := by
  have hrow := checkAllLiveRowsAux_getD liveStatesTree liveStatesList liveEdgesRaw
    checkAllLiveRows_ok' i.val (by rw [liveStatesList_length]; exact i.isLt)
  simp only [checkLiveEdgeRow, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq,
    beqEdgeList_eq_true] at hrow
  change ((bulkStepList (liveStatesList.getD i.val zeroState)).filter
    fun p => !(validStateBool p.1 && deadStateBool p.1)) = _
  rw [hrow.2]
  unfold liveEdges
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have hlt : e.1 < 229 := hrow.1 e he
  dsimp only [Function.comp_apply, liveStates, liveStatesTree]
  rw [BTree.get_ofList zeroState 8 liveStatesList e.1 (by omega)]
  have hmod : (Fin.ofNat 229 e.1).val = e.1 := Nat.mod_eq_of_lt hlt
  rw [hmod]

lemma list_sum_map_filter_split {α : Type} (P : α → Bool) (f : α → ℤ) :
    ∀ (l : List α),
      (l.map f).sum = ((l.filter (fun x => !P x)).map f).sum + ((l.filter P).map f).sum
  | [] => by simp
  | x :: xs => by
    cases h : P x
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true]
      rw [list_sum_map_filter_split P f xs]
      ring
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [list_sum_map_filter_split P f xs]
      ring

theorem bulkDual_eq_sparse_of_dead_zero (f : State8 → ℤ)
    (hf : ∀ s, ValidState s → DeadState s → f s = 0) (i : Fin 229) :
    bulkDual f (liveStates i) = (TMatᵀ *ᵥ (fun j => f (liveStates j))) i := by
  rw [transpose_mulVec_eq_sparse]
  unfold bulkDual
  let P : State8 × ℕ → Bool := fun p => validStateBool p.1 && deadStateBool p.1
  rw [list_sum_map_filter_split P]
  have hdeadZero :
      (((bulkStepList (liveStates i)).filter P).map fun p => (p.2 : ℤ) * f p.1).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨t, c⟩, hmem, rfl⟩
    rw [List.mem_filter] at hmem
    have hvd : ValidState t ∧ DeadState t := by
      simpa [P, Bool.and_eq_true, validStateBool_eq_true, deadStateBool_eq_true] using hmem.2
    dsimp only
    rw [hf t hvd.1 hvd.2, mul_zero]
  rw [hdeadZero, add_zero, liveEdges_sound i, List.map_map]
  rfl

theorem bulkDual_live (m : ℕ) (i : Fin 229) :
    (bulkDual^[m]) (fun t => (closeKUV t : ℤ)) (liveStates i) = ((TMatᵀ ^ m) *ᵥ wLive) i := by
  induction m generalizing i with
  | zero =>
    simp [wLive_sound i]
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    rw [bulkDual_eq_sparse_of_dead_zero _ (fun t hv hd => bulkDual_dead t hv hd m) i]
    congr 1
    funext j
    exact ih j


end A179967RecCert
