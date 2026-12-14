import Conjectures.Oeis.A179967.RecCertBase
import Conjectures.Oeis.A179967.Reductions

noncomputable section

namespace A179967RecCert

open scoped Matrix
open A179967Paths
open A179967HalfGraphBulk

noncomputable def stepSparseRow (zTree : BTree ℤ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (j, c) :: es => (c : ℤ) * zTree.get j + stepSparseRow zTree es

private lemma stepSparseRow_eq (z : List ℤ) (zVec : Fin 229 → ℤ)
    (hz : ∀ j : Fin 229, z.getD j.val 0 = zVec j) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 < 229) →
      stepSparseRow (BTree.ofList 0 8 z) es =
        ((es.map fun p => (Fin.ofNat 229 p.1, p.2)).map fun e => (e.2 : ℤ) * zVec e.1).sum
  | [], _ => rfl
  | (j, c) :: es, hb => by
    have hj : j < 229 := hb (j, c) (List.mem_cons_self ..)
    have hmod : (Fin.ofNat 229 j).val = j := Nat.mod_eq_of_lt hj
    have hget : z.getD j 0 = zVec (Fin.ofNat 229 j) := by
      simpa only [hmod] using hz (Fin.ofNat 229 j)
    simp only [stepSparseRow, List.map_cons, List.sum_cons]
    rw [BTree.get_ofList 0 8 z j (by omega), hget]
    rw [stepSparseRow_eq z zVec hz es (fun e he => hb e (List.mem_cons_of_mem _ he))]

private lemma wLiveList_length : wLiveList.length = 229 := by
  simp [wLiveList, wLiveNatList_length]

private lemma wLiveList_getD (i : Fin 229) : wLiveList.getD i.val 0 = wLive i := by
  unfold wLiveList wLive
  have hlt : i.val < wLiveNatList.length := by rw [wLiveNatList_length]; exact i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]

/-! ## Final Identification `a (m + 6) = wLive · (TMat ^ m *ᵥ uH0)` -/

noncomputable def uH0 (i : Fin 229) : ℤ :=
  (countH0 (liveStates i) : ℤ)

theorem a_add_six_eq_transfer (m : ℕ) :
    (OMA.S_oeis_a179967.a (m + 6) : ℤ) =
      ∑ i : Fin 229, wLive i * ((TMat ^ m) *ᵥ uH0) i := by
  rw [a_eq_sum_stateBox_closeKUV (m + 6) (by omega)]
  have hsub : m + 6 - 6 = m := by omega
  rw [hsub]
  push_cast
  rw [sum_stateBox_bulkStep_iter m (fun t => (closeKUV t : ℤ))]
  have hsubset : (Finset.univ : Finset (Fin 229)).image liveStates ⊆ stateBox := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact (liveStates_bounded i).mem_stateBox
  rw [← Finset.sum_subset hsubset]
  · rw [Finset.sum_image (fun i _ j _ hij => liveStates_injective hij)]
    rw [dotProduct_TMat_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bulkDual_live m i, mul_comm]
    rfl
  · intro s _ hs_not_img
    by_cases hc : countH0 s = 0
    · simp [hc]
    · have hpos : 0 < Fintype.card { F : ValidH0Forest // F.sig = s } := by
        unfold countH0 at hc; omega
      rcases Fintype.card_pos_iff.mp hpos with ⟨⟨F, hF⟩⟩
      have hb : BoundedState s := hF ▸ validH0Forest_bounded F
      have hsum : s.uu + s.uv + s.vu + s.vv = 7 := hF ▸ validH0Forest_core_sum F
      have hv : ValidState s := ⟨hb.2.2.1, hb.2.2.2⟩
      by_cases hd : DeadState s
      · rw [bulkDual_dead s hv hd m, mul_zero]
      · exfalso
        rcases mem_liveStates_of_bounded_sum7_not_dead s hb hsum hd with ⟨i, hi⟩
        exact hs_not_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)


/-! ## Exact 5-Step Transfer Evaluation for a(6)..a(10) -/

noncomputable def dotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

private lemma dotList_eq_sum :
    ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
      dotList a b = ∑ i : Fin n, a.getD i.val 0 * b.getD i.val 0
  | 0, [], [], _, _ => by simp [dotList]
  | n + 1, x :: xs, y :: ys, ha, hb => by
    simp only [List.length_cons, Nat.succ.injEq] at ha hb
    rw [Fin.sum_univ_succ]
    simp only [dotList, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    rw [dotList_eq_sum n xs ys ha hb]

noncomputable def u0LiveNatList : List ℕ := [
  642, 127, 127, 0, 1, 0, 0, 3852, 762, 762,
  0, 7, 0, 0, 9630, 1905, 1905, 0, 21, 0,
  0, 12840, 2540, 2540, 0, 35, 0, 0, 9630, 1905,
  1905, 0, 35, 0, 0, 3852, 762, 762, 0, 21,
  0, 0, 642, 127, 127, 0, 7, 0, 0, 1,
  0, 0, 9713910, 5512005, 5512005, 1236480, 414651, 81855, 81855, 81855,
  15681, 81855, 15681, 642, 127, 127, 38855640, 22048020, 22048020, 4945920,
  2073255, 409275, 409275, 409275, 78405, 409275, 78405, 3852, 762, 762,
  58283460, 33072030, 33072030, 7418880, 4146510, 818550, 818550, 818550, 156810, 818550,
  156810, 9630, 1905, 1905, 38855640, 22048020, 22048020, 4945920, 4146510, 818550,
  818550, 818550, 156810, 818550, 156810, 12840, 2540, 2540, 9713910, 5512005,
  5512005, 1236480, 2073255, 409275, 409275, 409275, 78405, 409275, 78405, 9630,
  1905, 1905, 414651, 81855, 81855, 81855, 15681, 81855, 15681, 3852,
  762, 762, 642, 127, 127, 821395728, 962646150, 962646150, 568766292, 238206342,
  131153668, 131153668, 131153668, 65716452, 131153668, 65716452, 9713910, 5512005, 5512005, 1236480,
  1642791456, 1925292300, 1925292300, 1137532584, 714619026, 393461004, 393461004, 393461004, 197149356, 393461004,
  197149356, 38855640, 22048020, 22048020, 4945920, 821395728, 962646150, 962646150, 568766292, 714619026,
  393461004, 393461004, 393461004, 197149356, 393461004, 197149356, 58283460, 33072030, 33072030, 7418880,
  238206342, 131153668, 131153668, 131153668, 65716452, 131153668, 65716452, 38855640, 22048020, 22048020,
  4945920, 9713910, 5512005, 5512005, 1236480, 1491105036, 2907267002, 2907267002, 3154999080, 2836919894,
  3017383626, 3017383626, 3017383626, 2852208690, 3017383626, 2852208690, 821395728, 962646150, 962646150, 568766292,
  2836919894, 3017383626, 3017383626, 3017383626, 2852208690, 3017383626, 2852208690, 1642791456, 1925292300, 1925292300,
  1137532584, 821395728, 962646150, 962646150, 568766292, 1491105036, 2907267002, 2907267002, 3154999080
]

noncomputable def u0LiveList : List ℤ := u0LiveNatList.map Int.ofNat

noncomputable def u0Live (i : Fin 229) : ℤ :=
  (u0LiveNatList.getD i.val 0 : ℤ)

private theorem u0LiveNatList_length : u0LiveNatList.length = 229 := by decide +kernel

private lemma u0LiveList_length : u0LiveList.length = 229 := by
  simp [u0LiveList, u0LiveNatList_length]

private lemma u0LiveList_getD (i : Fin 229) : u0LiveList.getD i.val 0 = u0Live i := by
  unfold u0LiveList u0Live
  have hlt : i.val < u0LiveNatList.length := by rw [u0LiveNatList_length]; exact i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]

noncomputable def stepTList (z : List ℤ) : List ℤ :=
  forceBTree (BTree.ofList 0 8 z) fun zTree =>
    liveEdgesRaw.map (stepSparseRow zTree)

private lemma stepTList_length (z : List ℤ) : (stepTList z).length = 229 := by
  simp [stepTList, forceBTree_eq, liveEdgesRaw_length]

private lemma stepTList_getD (z : List ℤ) (zVec : Fin 229 → ℤ)
    (hz : ∀ j : Fin 229, z.getD j.val 0 = zVec j) (i : Fin 229) :
    (stepTList z).getD i.val 0 = (TMatᵀ *ᵥ zVec) i := by
  rw [transpose_mulVec_eq_sparse]
  unfold stepTList liveEdges
  rw [forceBTree_eq]
  have hlt : i.val < liveEdgesRaw.length := by rw [liveEdgesRaw_length]; exact i.isLt
  have hget : (liveEdgesRaw.map (stepSparseRow (BTree.ofList 0 8 z))).getD i.val 0 =
      stepSparseRow (BTree.ofList 0 8 z) (liveEdgesRaw.getD i.val []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  rw [hget]
  exact stepSparseRow_eq z zVec hz (liveEdgesRaw.getD i.val []) (liveEdgesRaw_bounds i)

noncomputable def evalTransferList : ℕ → List ℤ → List ℤ
  | 0, v => [dotList v u0LiveList]
  | k + 1, v =>
    let cur := dotList v u0LiveList
    forceIntList (stepTList v) fun v' => cur :: evalTransferList k v'

noncomputable def expectedFive : List ℤ :=
  [13291588850304, 272770133833728, 5592974244848640, 114589457811509760, 2346003227357153280]

private lemma evalTransferList_getD :
    ∀ (k : ℕ) (v : List ℤ) (vVec : Fin 229 → ℤ),
      v.length = 229 → (∀ j : Fin 229, v.getD j.val 0 = vVec j) →
      ∀ m ≤ k, (evalTransferList k v).getD m 0 = ∑ i : Fin 229, ((TMatᵀ ^ m) *ᵥ vVec) i * u0Live i
  | 0, v, vVec, hlen, hv, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [evalTransferList, List.getD_cons_zero, pow_zero, Matrix.one_mulVec]
    rw [dotList_eq_sum 229 v u0LiveList hlen u0LiveList_length]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i, u0LiveList_getD i]
  | k + 1, v, vVec, hlen, hv, m, hm => by
    simp only [evalTransferList, forceIntList_eq]
    cases m with
    | zero =>
      simp only [List.getD_cons_zero, pow_zero, Matrix.one_mulVec]
      rw [dotList_eq_sum 229 v u0LiveList hlen u0LiveList_length]
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i, u0LiveList_getD i]
    | succ m' =>
      simp only [List.getD_cons_succ]
      rw [evalTransferList_getD k (stepTList v) (TMatᵀ *ᵥ vVec)
        (stepTList_length v) (stepTList_getD v vVec hv) m' (by omega)]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ, ← Matrix.mulVec_mulVec]

private theorem evalTransferList_check_5 :
    evalTransferList 4 wLiveList = expectedFive := by decide +kernel

theorem initial_five_int (m : ℕ) (hm : m ≤ 4) :
    ∑ i : Fin 229, wLive i * ((TMat ^ m) *ᵥ u0Live) i = expectedFive.getD m 0 := by
  rw [dotProduct_TMat_pow]
  have h := evalTransferList_getD 4 wLiveList wLive wLiveList_length wLiveList_getD m hm
  rw [evalTransferList_check_5] at h
  exact h.symm

/-! ## Klein-4 Symmetry, U-Touch Bound, and Packed Canonical Bridge for H_0 -/

noncomputable def h0Tag (x : Fin 21) : ℕ := if x.1 < 7 then 0 else if x.1 < 14 then 2 else 1

noncomputable def h0AdjR (a b : Fin 21) : Prop :=
  (a.1 / 7 + 1 = b.1 / 7 ∧ a.1 % 7 ≤ b.1 % 7) ∨ (b.1 / 7 + 1 = a.1 / 7 ∧ b.1 % 7 ≤ a.1 % 7)

noncomputable def h0CountR (k : ℕ) : ℕ :=
  Nat.card { P : Finset (List (Fin 21)) //
    (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain h0AdjR) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q) ∧
    (∀ v : Fin 21, ∃ p ∈ P, v ∈ p) ∧
    (∑ p ∈ P, 8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0))) = k }

noncomputable def packState8 (s : State8) : ℕ :=
  s.uu + 8 * (s.uv + 8 * (s.ut + 8 * (s.vu + 8 * (s.vv + 8 * (s.vt + 8 * (s.su + 8 * s.sv))))))

noncomputable def revState8 (s : State8) : State8 :=
  ⟨s.uu, s.vu, s.uv, s.vv, s.ut, s.su, s.vt, s.sv⟩

noncomputable def swapState8 (s : State8) : State8 :=
  ⟨s.vv, s.vu, s.uv, s.uu, s.sv, s.vt, s.su, s.ut⟩

private lemma h0AdjR_iff_H0Edge (a b : Fin 21) : h0AdjR a b ↔ H0Edge a b := by
  unfold h0AdjR H0Edge
  have ha := a.isLt
  have hb := b.isLt
  omega

private lemma h0Edge_symm {a b : Fin 21} (h : H0Edge a b) : H0Edge b a := by
  unfold H0Edge at h ⊢
  omega

private lemma isChain_congr {α : Type*} {R₁ R₂ : α → α → Prop}
    (hR : ∀ a b, R₁ a b ↔ R₂ a b) : ∀ l : List α, l.IsChain R₁ ↔ l.IsChain R₂
  | [] => by simp
  | [_] => by simp
  | a :: b :: xs => by
    rw [List.isChain_cons_cons, List.isChain_cons_cons, hR a b, isChain_congr hR (b :: xs)]

private lemma headD_eq_head {α : Type*} (d : α) :
    ∀ (l : List α) (h : l ≠ []), l.headD d = l.head h
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

private lemma getLastD_eq_getLast {α : Type*} (d : α) :
    ∀ (l : List α) (h : l ≠ []), l.getLastD d = l.getLast h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: xs, _ => getLastD_eq_getLast d (y :: xs) (List.cons_ne_nil y xs)

private lemma h0Tag_eq_0_iff (x : Fin 21) : h0Tag x = 0 ↔ h0EndType x = .u := by
  unfold h0Tag h0EndType
  split_ifs <;> simp

private lemma h0Tag_eq_1_iff (x : Fin 21) : h0Tag x = 1 ↔ h0EndType x = .v := by
  unfold h0Tag h0EndType
  split_ifs <;> simp

private lemma h0Tag_eq_2_iff (x : Fin 21) : h0Tag x = 2 ↔ h0EndType x = .dead := by
  unfold h0Tag h0EndType
  split_ifs <;> simp

private lemma h0Tag_lt_3 (x : Fin 21) : h0Tag x < 3 := by
  unfold h0Tag
  split_ifs <;> omega

private lemma base8_step {a b x y : ℕ} (ha : a < 8) (hb : b < 8) (h : a + 8 * x = b + 8 * y) :
    a = b ∧ x = y := ⟨by omega, by omega⟩

private lemma partition_tag_head_card_le_7 (P : Finset (List (Fin 21)))
    (hne : ∀ p ∈ P, p ≠ [])
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q)
    (a b : ℕ) (ha : a < 3) :
    (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card ≤ 7 := by
  let S := P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)
  let T := Finset.univ.filter (fun v : Fin 21 => h0Tag v = a)
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.headD 0) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1⟩
    · intro p hp q hq hpq
      by_contra hne_pq
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
      have hmp : p.headD 0 ∈ p := by
        rw [headD_eq_head 0 p (hne p hpP)]
        exact List.head_mem (hne p hpP)
      have hmq : q.headD 0 ∈ q := by
        rw [headD_eq_head 0 q (hne q hqP)]
        exact List.head_mem (hne q hqP)
      dsimp only at hpq
      rw [← hpq] at hmq
      exact hdisj p hpP q hqP hne_pq hmp hmq
  have hT7 : (Finset.univ.filter (fun v : Fin 21 => h0Tag v = a)).card = 7 := by
    interval_cases a <;> decide
  exact hle.trans (le_of_eq hT7)

private lemma sum_pow8_tag_eq (P : Finset (List (Fin 21))) :
    let c (a b : ℕ) := (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card
    ∑ p ∈ P, 8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0)) =
      c 0 0 + 8 * (c 0 1 + 8 * (c 0 2 + 8 * (c 1 0 + 8 * (c 1 1 + 8 * (c 1 2 + 8 * (c 2 0 + 8 * (c 2 1 + 8 * c 2 2))))))) := by
  intro c
  have hpt : ∀ p ∈ P,
      8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0)) =
        (if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * (if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0)))))))) := by
    intro p _
    have h1 := h0Tag_lt_3 (p.headD 0)
    have h2 := h0Tag_lt_3 (p.getLastD 0)
    generalize h0Tag (p.headD 0) = a at h1 ⊢
    generalize h0Tag (p.getLastD 0) = b at h2 ⊢
    interval_cases a <;> interval_cases b <;> decide
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  rfl

private lemma filter_tag_eq_pathsOfType (P : Finset (List (Fin 21))) (hne : ∀ p ∈ P, p ≠ [])
    (a b : ℕ) (ea eb : EndType)
    (ha : ∀ x, h0Tag x = a ↔ h0EndType x = ea)
    (hb : ∀ x, h0Tag x = b ↔ h0EndType x = eb) :
    (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card =
      (pathsOfType h0EndType P ea eb).card := by
  congr 1
  ext p
  simp only [pathsOfType, Finset.mem_filter]
  constructor
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [pathHeadType_eq_head h0EndType (hne p hp), ← headD_eq_head 0 p (hne p hp)]
      exact (ha _).mp h1
    · rw [pathTailType_eq_getLast h0EndType (hne p hp), ← getLastD_eq_getLast 0 p (hne p hp)]
      exact (hb _).mp h2
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [pathHeadType_eq_head h0EndType (hne p hp), ← headD_eq_head 0 p (hne p hp)] at h1
      exact (ha _).mpr h1
    · rw [pathTailType_eq_getLast h0EndType (hne p hp), ← getLastD_eq_getLast 0 p (hne p hp)] at h2
      exact (hb _).mpr h2

theorem countH0_eq_h0CountR (s : State8)
    (h1 : s.uu ≤ 7) (h2 : s.uv ≤ 7) (h3 : s.vu ≤ 7) (h4 : s.vv ≤ 7)
    (h5 : s.su + s.sv ≤ 1) (h6 : s.ut + s.vt ≤ 1) :
    countH0 s = h0CountR (packState8 s) := by
  unfold countH0 h0CountR
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨F, hF⟩ =>
        ⟨F.paths,
          fun p hp => ⟨F.nonempty p hp, F.nodup p hp, (isChain_congr h0AdjR_iff_H0Edge p).mpr (F.chain p hp)⟩,
          F.disjoint,
          fun v => (F.cover v).mpr (Finset.mem_univ v),
          by
            rw [sum_pow8_tag_eq F.paths]
            have h00 := filter_tag_eq_pathsOfType F.paths F.nonempty 0 0 .u .u h0Tag_eq_0_iff h0Tag_eq_0_iff
            have h01 := filter_tag_eq_pathsOfType F.paths F.nonempty 0 1 .u .v h0Tag_eq_0_iff h0Tag_eq_1_iff
            have h02 := filter_tag_eq_pathsOfType F.paths F.nonempty 0 2 .u .dead h0Tag_eq_0_iff h0Tag_eq_2_iff
            have h10 := filter_tag_eq_pathsOfType F.paths F.nonempty 1 0 .v .u h0Tag_eq_1_iff h0Tag_eq_0_iff
            have h11 := filter_tag_eq_pathsOfType F.paths F.nonempty 1 1 .v .v h0Tag_eq_1_iff h0Tag_eq_1_iff
            have h12 := filter_tag_eq_pathsOfType F.paths F.nonempty 1 2 .v .dead h0Tag_eq_1_iff h0Tag_eq_2_iff
            have h20 := filter_tag_eq_pathsOfType F.paths F.nonempty 2 0 .dead .u h0Tag_eq_2_iff h0Tag_eq_0_iff
            have h21 := filter_tag_eq_pathsOfType F.paths F.nonempty 2 1 .dead .v h0Tag_eq_2_iff h0Tag_eq_1_iff
            have h22 : (F.paths.filter (fun p => h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 2)).card = 0 := by
              rw [filter_tag_eq_pathsOfType F.paths F.nonempty 2 2 .dead .dead h0Tag_eq_2_iff h0Tag_eq_2_iff]
              unfold pathsOfType
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro p hp
              exact F.no_dead_dead p hp
            dsimp only
            rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
            have hsig : F.sig = s := hF
            have huu : (pathsOfType h0EndType F.paths .u .u).card = s.uu := by rw [← hsig]; rfl
            have huv : (pathsOfType h0EndType F.paths .u .v).card = s.uv := by rw [← hsig]; rfl
            have hut : (pathsOfType h0EndType F.paths .u .dead).card = s.ut := by rw [← hsig]; rfl
            have hvu : (pathsOfType h0EndType F.paths .v .u).card = s.vu := by rw [← hsig]; rfl
            have hvv : (pathsOfType h0EndType F.paths .v .v).card = s.vv := by rw [← hsig]; rfl
            have hvt : (pathsOfType h0EndType F.paths .v .dead).card = s.vt := by rw [← hsig]; rfl
            have hsu : (pathsOfType h0EndType F.paths .dead .u).card = s.su := by rw [← hsig]; rfl
            have hsv : (pathsOfType h0EndType F.paths .dead .v).card = s.sv := by rw [← hsig]; rfl
            rw [huu, huv, hut, hvu, hvv, hvt, hsu, hsv]
            unfold packState8
            ring⟩
      invFun := fun ⟨P, hP1, hPdisj, hPcov, hPsum⟩ =>
        let hne : ∀ p ∈ P, p ≠ [] := fun p hp => (hP1 p hp).1
        let c (a b : ℕ) := (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card
        have hc_lt : ∀ a b, a < 3 → c a b < 8 := fun a b ha =>
          Nat.lt_succ_of_le (partition_tag_head_card_le_7 P hne hPdisj a b ha)
        have heq_p : c 0 0 + 8 * (c 0 1 + 8 * (c 0 2 + 8 * (c 1 0 + 8 * (c 1 1 + 8 * (c 1 2 + 8 * (c 2 0 + 8 * (c 2 1 + 8 * c 2 2))))))) =
            s.uu + 8 * (s.uv + 8 * (s.ut + 8 * (s.vu + 8 * (s.vv + 8 * (s.vt + 8 * (s.su + 8 * (s.sv + 8 * 0))))))) := by
          have hs := sum_pow8_tag_eq P
          dsimp only at hs
          rw [← hs, hPsum]
          unfold packState8
          ring
        have hb0 := base8_step (hc_lt 0 0 (by omega)) (by omega) heq_p
        have hb1 := base8_step (hc_lt 0 1 (by omega)) (by omega) hb0.2
        have hb2 := base8_step (hc_lt 0 2 (by omega)) (by omega) hb1.2
        have hb3 := base8_step (hc_lt 1 0 (by omega)) (by omega) hb2.2
        have hb4 := base8_step (hc_lt 1 1 (by omega)) (by omega) hb3.2
        have hb5 := base8_step (hc_lt 1 2 (by omega)) (by omega) hb4.2
        have hb6 := base8_step (hc_lt 2 0 (by omega)) (by omega) hb5.2
        have hb7 := base8_step (hc_lt 2 1 (by omega)) (by omega) hb6.2
        have hdd : ∀ p ∈ P, ¬ (pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .dead) := by
          have hc22 : (pathsOfType h0EndType P .dead .dead).card = 0 := by
            rw [← filter_tag_eq_pathsOfType P hne 2 2 .dead .dead h0Tag_eq_2_iff h0Tag_eq_2_iff]
            exact hb7.2
          unfold pathsOfType at hc22
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc22
          exact hc22
        have hdh : (P.filter (fun p => pathHeadType h0EndType p = .dead)).card ≤ 1 := by
          have hpart : (P.filter (fun p => pathHeadType h0EndType p = .dead)).card =
              (pathsOfType h0EndType P .dead .u).card + (pathsOfType h0EndType P .dead .v).card := by
            have h1 : ∀ p ∈ P,
                (if pathHeadType h0EndType p = .dead then 1 else 0) =
                (if pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .u then 1 else 0) +
                (if pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .v then 1 else 0) := by
              intro p hp
              cases hh : pathHeadType h0EndType p <;> cases ht : pathTailType h0EndType p
              · exact absurd ⟨hh, ht⟩ (hdd p hp)
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
            have hsum := Finset.sum_congr rfl h1
            simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
            exact hsum
          rw [hpart,
              ← filter_tag_eq_pathsOfType P hne 2 0 .dead .u h0Tag_eq_2_iff h0Tag_eq_0_iff,
              ← filter_tag_eq_pathsOfType P hne 2 1 .dead .v h0Tag_eq_2_iff h0Tag_eq_1_iff]
          change c 2 0 + c 2 1 ≤ 1
          omega
        have hdt : (P.filter (fun p => pathTailType h0EndType p = .dead)).card ≤ 1 := by
          have hpart : (P.filter (fun p => pathTailType h0EndType p = .dead)).card =
              (pathsOfType h0EndType P .u .dead).card + (pathsOfType h0EndType P .v .dead).card := by
            have h1 : ∀ p ∈ P,
                (if pathTailType h0EndType p = .dead then 1 else 0) =
                (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .dead then 1 else 0) +
                (if pathHeadType h0EndType p = .v ∧ pathTailType h0EndType p = .dead then 1 else 0) := by
              intro p hp
              cases hh : pathHeadType h0EndType p <;> cases ht : pathTailType h0EndType p
              · exact absurd ⟨hh, ht⟩ (hdd p hp)
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
            have hsum := Finset.sum_congr rfl h1
            simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
            exact hsum
          rw [hpart,
              ← filter_tag_eq_pathsOfType P hne 0 2 .u .dead h0Tag_eq_0_iff h0Tag_eq_2_iff,
              ← filter_tag_eq_pathsOfType P hne 1 2 .v .dead h0Tag_eq_1_iff h0Tag_eq_2_iff]
          change c 0 2 + c 1 2 ≤ 1
          omega
        ⟨{ paths := P
           nonempty := hne
           nodup := fun p hp => (hP1 p hp).2.1
           chain := fun p hp => (isChain_congr h0AdjR_iff_H0Edge p).mp (hP1 p hp).2.2
           disjoint := hPdisj
           cover := fun v => ⟨fun _ => Finset.mem_univ v, fun _ => hPcov v⟩
           no_dead_dead := hdd
           dead_head_le_one := hdh
           dead_tail_le_one := hdt },
         by
          apply State8.ext
          · change (pathsOfType h0EndType P .u .u).card = s.uu
            rw [← filter_tag_eq_pathsOfType P hne 0 0 .u .u h0Tag_eq_0_iff h0Tag_eq_0_iff]; exact hb0.1
          · change (pathsOfType h0EndType P .u .v).card = s.uv
            rw [← filter_tag_eq_pathsOfType P hne 0 1 .u .v h0Tag_eq_0_iff h0Tag_eq_1_iff]; exact hb1.1
          · change (pathsOfType h0EndType P .v .u).card = s.vu
            rw [← filter_tag_eq_pathsOfType P hne 1 0 .v .u h0Tag_eq_1_iff h0Tag_eq_0_iff]; exact hb3.1
          · change (pathsOfType h0EndType P .v .v).card = s.vv
            rw [← filter_tag_eq_pathsOfType P hne 1 1 .v .v h0Tag_eq_1_iff h0Tag_eq_1_iff]; exact hb4.1
          · change (pathsOfType h0EndType P .dead .u).card = s.su
            rw [← filter_tag_eq_pathsOfType P hne 2 0 .dead .u h0Tag_eq_2_iff h0Tag_eq_0_iff]; exact hb6.1
          · change (pathsOfType h0EndType P .u .dead).card = s.ut
            rw [← filter_tag_eq_pathsOfType P hne 0 2 .u .dead h0Tag_eq_0_iff h0Tag_eq_2_iff]; exact hb2.1
          · change (pathsOfType h0EndType P .dead .v).card = s.sv
            rw [← filter_tag_eq_pathsOfType P hne 2 1 .dead .v h0Tag_eq_2_iff h0Tag_eq_1_iff]; exact hb7.1
          · change (pathsOfType h0EndType P .v .dead).card = s.vt
            rw [← filter_tag_eq_pathsOfType P hne 1 2 .v .dead h0Tag_eq_1_iff h0Tag_eq_2_iff]; exact hb5.1⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (ValidForest.ext rfl)
      right_inv := fun ⟨_, _, _, _, _⟩ => Subtype.ext rfl }

private lemma validH0Forest_u_touch_le_7 (F : ValidH0Forest) :
    F.sig.uu + F.sig.uv + F.sig.vu + F.sig.su + F.sig.ut ≤ 7 := by
  let UPaths := F.paths.filter (fun p => pathHeadType h0EndType p = .u ∨ pathTailType h0EndType p = .u)
  have hpart : UPaths.card = F.sig.uu + F.sig.uv + F.sig.vu + F.sig.su + F.sig.ut := by
    have h1 : ∀ p ∈ F.paths,
        (if pathHeadType h0EndType p = .u ∨ pathTailType h0EndType p = .u then 1 else 0) =
        (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .u then 1 else 0) +
        (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .v then 1 else 0) +
        (if pathHeadType h0EndType p = .v ∧ pathTailType h0EndType p = .u then 1 else 0) +
        (if pathHeadType h0EndType p = .dead ∧ pathTailType h0EndType p = .u then 1 else 0) +
        (if pathHeadType h0EndType p = .u ∧ pathTailType h0EndType p = .dead then 1 else 0) := by
      intro p _
      cases pathHeadType h0EndType p <;> cases pathTailType h0EndType p <;> simp
    have hsum := Finset.sum_congr rfl h1
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    exact hsum
  let pickU (p : List (Fin 21)) : Fin 21 := if h0EndType (p.headD 0) = .u then p.headD 0 else p.getLastD 0
  let TV := Finset.univ.filter (fun v : Fin 21 => h0EndType v = .u)
  have hle : UPaths.card ≤ TV.card := by
    refine Finset.card_le_card_of_injOn pickU ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hne := F.nonempty p hp'.1
      have hh : pathHeadType h0EndType p = h0EndType (p.headD 0) := by
        rw [pathHeadType_eq_head h0EndType hne, headD_eq_head 0 p hne]
      have ht : pathTailType h0EndType p = h0EndType (p.getLastD 0) := by
        rw [pathTailType_eq_getLast h0EndType hne, getLastD_eq_getLast 0 p hne]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold pickU
      split_ifs with hu
      · exact hu
      · rcases hp'.2 with h1 | h2
        · exact absurd (hh ▸ h1) hu
        · exact ht ▸ h2
    · intro p hp q hq hpq
      by_contra hne_pq
      have hpP := (Finset.mem_filter.mp hp).1
      have hqP := (Finset.mem_filter.mp hq).1
      have hmp : pickU p ∈ p := by
        unfold pickU
        split_ifs
        · rw [headD_eq_head 0 p (F.nonempty p hpP)]; exact List.head_mem _
        · rw [getLastD_eq_getLast 0 p (F.nonempty p hpP)]; exact List.getLast_mem _
      have hmq : pickU q ∈ q := by
        unfold pickU
        split_ifs
        · rw [headD_eq_head 0 q (F.nonempty q hqP)]; exact List.head_mem _
        · rw [getLastD_eq_getLast 0 q (F.nonempty q hqP)]; exact List.getLast_mem _
      exact F.disjoint p hpP q hqP hne_pq hmp (hpq ▸ hmq)
  have hTV7 : TV.card = 7 := by decide
  omega

theorem countH0_eq_zero_of_u_gt_7 (s : State8)
    (hgt : 7 < s.uu + s.uv + s.vu + s.su + s.ut) : countH0 s = 0 := by
  unfold countH0
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨F, hF⟩ => ?_⟩
  have hle := validH0Forest_u_touch_le_7 F
  rw [hF] at hle
  omega

private lemma isChain_append_singleton_h1 {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (a : α), l.IsChain R → (∀ x, l.getLast? = some x → R x a) → (l ++ [a]).IsChain R
  | [], _, _, _ => List.isChain_singleton _
  | [x], a, _, h => by simpa [List.isChain_cons_cons] using h x rfl
  | x :: y :: xs, a, hch, h => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
    rw [List.isChain_cons_cons] at hch
    refine ⟨hch.1, isChain_append_singleton_h1 (y :: xs) a hch.2 ?_⟩
    intro z hz
    exact h z (by simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil y xs)] using hz)

private lemma isChain_reverse_h0 : ∀ (l : List (Fin 21)), l.IsChain H0Edge → l.reverse.IsChain H0Edge
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: xs, hch => by
    rw [List.isChain_cons_cons] at hch
    rw [List.reverse_cons]
    refine isChain_append_singleton_h1 (y :: xs).reverse x (isChain_reverse_h0 (y :: xs) hch.2) ?_
    intro z hz
    rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])] at hz
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz
    exact h0Edge_symm hch.1

private lemma pathHeadType_reverse {V : Type*} (ty : V → EndType) (p : List V) (hp : p ≠ []) :
    pathHeadType ty p.reverse = pathTailType ty p := by
  refine List.reverseRecOn p (fun h => absurd rfl h) (fun xs a _ _ => ?_) hp
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [pathHeadType_cons, pathTailType_append_of_ne_nil ty xs (List.cons_ne_nil a []), pathTailType_singleton]

private lemma pathTailType_reverse {V : Type*} (ty : V → EndType) (p : List V) (hp : p ≠ []) :
    pathTailType ty p.reverse = pathHeadType ty p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a xs =>
    rw [List.reverse_cons, pathTailType_append_of_ne_nil ty xs.reverse (List.cons_ne_nil a []),
        pathTailType_singleton, pathHeadType_cons]

private noncomputable def revForest (F : ValidH0Forest) : ValidH0Forest where
  paths := F.paths.image List.reverse
  nonempty := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact List.reverse_ne_nil_iff.mpr (F.nonempty p hp)
  nodup := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact List.nodup_reverse.mpr (F.nodup p hp)
  chain := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact isChain_reverse_h0 p (F.chain p hp)
  disjoint := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (congrArg List.reverse h)
    intro x hx1 hx2
    exact F.disjoint p₁ hp₁ p₂ hp₂ hpne (List.mem_reverse.mp hx1) (List.mem_reverse.mp hx2)
  cover := by
    intro v
    constructor
    · intro _; exact Finset.mem_univ v
    · intro hv
      rcases (F.cover v).mpr hv with ⟨p, hp, hvp⟩
      exact ⟨p.reverse, Finset.mem_image_of_mem List.reverse hp, List.mem_reverse.mpr hvp⟩
  no_dead_dead := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [pathHeadType_reverse h0EndType p (F.nonempty p hp),
        pathTailType_reverse h0EndType p (F.nonempty p hp)]
    intro ⟨h1, h2⟩
    exact F.no_dead_dead p hp ⟨h2, h1⟩
  dead_head_le_one := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.reverse_injective]
    have hcongr :
        F.paths.filter (fun p => pathHeadType h0EndType p.reverse = .dead) =
        F.paths.filter (fun p => pathTailType h0EndType p = .dead) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [pathHeadType_reverse h0EndType p (F.nonempty p hp)] at h⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [pathHeadType_reverse h0EndType p (F.nonempty p hp)]⟩
    rw [hcongr]
    exact F.dead_tail_le_one
  dead_tail_le_one := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.reverse_injective]
    have hcongr :
        F.paths.filter (fun p => pathTailType h0EndType p.reverse = .dead) =
        F.paths.filter (fun p => pathHeadType h0EndType p = .dead) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [pathTailType_reverse h0EndType p (F.nonempty p hp)] at h⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [pathTailType_reverse h0EndType p (F.nonempty p hp)]⟩
    rw [hcongr]
    exact F.dead_head_le_one

private lemma revForest_revForest (F : ValidH0Forest) : revForest (revForest F) = F := by
  apply ValidForest.ext
  change (F.paths.image List.reverse).image List.reverse = F.paths
  rw [Finset.image_image]
  ext p
  simp

private lemma revForest_sig (F : ValidH0Forest) : (revForest F).sig = revState8 F.sig := by
  have hc : ∀ a b : EndType,
      (pathsOfType h0EndType (revForest F).paths a b).card =
      (pathsOfType h0EndType F.paths b a).card := by
    intro a b
    unfold pathsOfType
    change ((F.paths.image List.reverse).filter (fun p => pathHeadType h0EndType p = a ∧ pathTailType h0EndType p = b)).card = _
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.reverse_injective]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h1, h2⟩
      rw [pathHeadType_reverse h0EndType p (F.nonempty p hp)] at h1
      rw [pathTailType_reverse h0EndType p (F.nonempty p hp)] at h2
      exact ⟨hp, h2, h1⟩
    · rintro ⟨hp, h1, h2⟩
      rw [pathHeadType_reverse h0EndType p (F.nonempty p hp),
          pathTailType_reverse h0EndType p (F.nonempty p hp)]
      exact ⟨hp, h2, h1⟩
  apply State8.ext <;> exact hc _ _

theorem countH0_rev (s : State8) : countH0 (revState8 s) = countH0 s := by
  unfold countH0
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨F, hF⟩ => ⟨revForest F, by rw [revForest_sig, hF]; cases s; rfl⟩
      invFun := fun ⟨F, hF⟩ => ⟨revForest F, by rw [revForest_sig, hF]⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (revForest_revForest F)
      right_inv := fun ⟨F, _⟩ => Subtype.ext (revForest_revForest F) }

private noncomputable def flipV (x : Fin 21) : Fin 21 := ⟨20 - x.val, by omega⟩

private lemma flipV_flipV (x : Fin 21) : flipV (flipV x) = x :=
  Fin.ext (by dsimp [flipV]; omega)

private lemma flipV_injective : Function.Injective flipV :=
  Function.LeftInverse.injective flipV_flipV

private noncomputable def flipEnd : EndType → EndType
  | .dead => .dead
  | .u => .v
  | .v => .u

private lemma h0EndType_flipV (x : Fin 21) : h0EndType (flipV x) = flipEnd (h0EndType x) := by
  unfold h0EndType flipV flipEnd
  dsimp only
  have hx := x.isLt
  split_ifs <;> first | rfl | omega

private lemma h0Edge_flipV (a b : Fin 21) : H0Edge (flipV a) (flipV b) ↔ H0Edge a b := by
  unfold H0Edge flipV
  have ha := a.isLt
  have hb := b.isLt
  dsimp only
  omega

private lemma map_ne_nil_of_ne_nil {α β : Type*} (f : α → β) :
    ∀ {p : List α}, p ≠ [] → p.map f ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => List.cons_ne_nil _ _

private noncomputable def swapForest (F : ValidH0Forest) : ValidH0Forest where
  paths := F.paths.image (List.map flipV)
  nonempty := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact map_ne_nil_of_ne_nil flipV (F.nonempty p hp)
  nodup := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (F.nodup p hp).map flipV_injective
  chain := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (isChain_map_iff flipV h0Edge_flipV p).mpr (F.chain p hp)
  disjoint := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (congrArg (List.map flipV) h)
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨y₁, hy₁, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨y₂, hy₂, heq⟩
    have hy : y₂ = y₁ := flipV_injective heq
    exact F.disjoint p₁ hp₁ p₂ hp₂ hpne hy₁ (hy ▸ hy₂)
  cover := by
    intro v
    constructor
    · intro _; exact Finset.mem_univ v
    · intro _
      rcases (F.cover (flipV v)).mpr (Finset.mem_univ _) with ⟨p, hp, hvp⟩
      refine ⟨p.map flipV, Finset.mem_image_of_mem (List.map flipV) hp, ?_⟩
      exact List.mem_map.mpr ⟨flipV v, hvp, flipV_flipV v⟩
  no_dead_dead := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [pathHeadType_map (fun x => flipEnd (h0EndType x)) h0EndType flipV h0EndType_flipV p,
        pathTailType_map (fun x => flipEnd (h0EndType x)) h0EndType flipV h0EndType_flipV p]
    intro ⟨h1, h2⟩
    have hne := F.nonempty p hp
    rw [pathHeadType_eq_head _ hne] at h1
    rw [pathTailType_eq_getLast _ hne] at h2
    have h1' : pathHeadType h0EndType p = .dead := by
      rw [pathHeadType_eq_head h0EndType hne]
      cases h : h0EndType (p.head hne) <;> simp [h, flipEnd] at h1 ⊢
    have h2' : pathTailType h0EndType p = .dead := by
      rw [pathTailType_eq_getLast h0EndType hne]
      cases h : h0EndType (p.getLast hne) <;> simp [h, flipEnd] at h2 ⊢
    exact F.no_dead_dead p hp ⟨h1', h2'⟩
  dead_head_le_one := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.map_injective_iff.mpr flipV_injective)]
    have hcongr :
        F.paths.filter (fun p => pathHeadType h0EndType (p.map flipV) = .dead) =
        F.paths.filter (fun p => pathHeadType h0EndType p = .dead) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩
        rw [pathHeadType_eq_head h0EndType (map_ne_nil_of_ne_nil flipV (F.nonempty p hp)),
            List.head_map, h0EndType_flipV] at h
        refine ⟨hp, ?_⟩
        rw [pathHeadType_eq_head h0EndType (F.nonempty p hp)]
        cases h0 : h0EndType (p.head (F.nonempty p hp)) <;> simp [h0, flipEnd] at h ⊢
      · rintro ⟨hp, h⟩
        refine ⟨hp, ?_⟩
        rw [pathHeadType_eq_head h0EndType (F.nonempty p hp)] at h
        rw [pathHeadType_eq_head h0EndType (map_ne_nil_of_ne_nil flipV (F.nonempty p hp)),
            List.head_map, h0EndType_flipV, h]
        rfl
    rw [hcongr]
    exact F.dead_head_le_one
  dead_tail_le_one := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.map_injective_iff.mpr flipV_injective)]
    have hcongr :
        F.paths.filter (fun p => pathTailType h0EndType (p.map flipV) = .dead) =
        F.paths.filter (fun p => pathTailType h0EndType p = .dead) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩
        rw [pathTailType_eq_getLast h0EndType (map_ne_nil_of_ne_nil flipV (F.nonempty p hp)),
            List.getLast_map, h0EndType_flipV] at h
        refine ⟨hp, ?_⟩
        rw [pathTailType_eq_getLast h0EndType (F.nonempty p hp)]
        cases h0 : h0EndType (p.getLast (F.nonempty p hp)) <;> simp [h0, flipEnd] at h ⊢
      · rintro ⟨hp, h⟩
        refine ⟨hp, ?_⟩
        rw [pathTailType_eq_getLast h0EndType (F.nonempty p hp)] at h
        rw [pathTailType_eq_getLast h0EndType (map_ne_nil_of_ne_nil flipV (F.nonempty p hp)),
            List.getLast_map, h0EndType_flipV, h]
        rfl
    rw [hcongr]
    exact F.dead_tail_le_one

private lemma swapForest_swapForest (F : ValidH0Forest) : swapForest (swapForest F) = F := by
  apply ValidForest.ext
  change (F.paths.image (List.map flipV)).image (List.map flipV) = F.paths
  rw [Finset.image_image]
  ext p
  simp only [Finset.mem_image, Function.comp_apply, List.map_map]
  have hid : flipV ∘ flipV = id := funext flipV_flipV
  simp [hid]

private lemma flipEnd_eq_iff (a b : EndType) : flipEnd a = b ↔ a = flipEnd b := by
  cases a <;> cases b <;> simp [flipEnd]

private lemma swapForest_sig (F : ValidH0Forest) : (swapForest F).sig = swapState8 F.sig := by
  have hc : ∀ a b : EndType,
      (pathsOfType h0EndType (swapForest F).paths a b).card =
      (pathsOfType h0EndType F.paths (flipEnd a) (flipEnd b)).card := by
    intro a b
    unfold pathsOfType
    change ((F.paths.image (List.map flipV)).filter
      (fun p => pathHeadType h0EndType p = a ∧ pathTailType h0EndType p = b)).card = _
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.map_injective_iff.mpr flipV_injective)]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hne := F.nonempty p hp
      rw [pathHeadType_eq_head h0EndType (map_ne_nil_of_ne_nil flipV hne), List.head_map, h0EndType_flipV,
          flipEnd_eq_iff] at h1
      rw [pathTailType_eq_getLast h0EndType (map_ne_nil_of_ne_nil flipV hne), List.getLast_map, h0EndType_flipV,
          flipEnd_eq_iff] at h2
      rw [pathHeadType_eq_head h0EndType hne, pathTailType_eq_getLast h0EndType hne]
      exact ⟨hp, h1, h2⟩
    · rintro ⟨hp, h1, h2⟩
      have hne := F.nonempty p hp
      rw [pathHeadType_eq_head h0EndType hne, ← flipEnd_eq_iff] at h1
      rw [pathTailType_eq_getLast h0EndType hne, ← flipEnd_eq_iff] at h2
      rw [pathHeadType_eq_head h0EndType (map_ne_nil_of_ne_nil flipV hne), List.head_map, h0EndType_flipV,
          pathTailType_eq_getLast h0EndType (map_ne_nil_of_ne_nil flipV hne), List.getLast_map, h0EndType_flipV]
      exact ⟨hp, h1, h2⟩
  apply State8.ext <;> exact hc _ _

theorem countH0_swap (s : State8) : countH0 (swapState8 s) = countH0 s := by
  unfold countH0
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨F, hF⟩ => ⟨swapForest F, by rw [swapForest_sig, hF]; cases s; rfl⟩
      invFun := fun ⟨F, hF⟩ => ⟨swapForest F, by rw [swapForest_sig, hF]⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (swapForest_swapForest F)
      right_inv := fun ⟨F, _⟩ => Subtype.ext (swapForest_swapForest F) }

/-! ## Unpacking the 66 Canonical H_0 Values and Matching All 229 Live States -/

private lemma foldl_pack_inj (B : ℕ) (f g : ℕ → ℕ) :
    ∀ (l : List ℕ) (a1 a2 : ℕ),
      (∀ k ∈ l, f k < B) → (∀ k ∈ l, g k < B) →
      l.foldl (fun a k => a * B + f k) a1 = l.foldl (fun a k => a * B + g k) a2 →
      a1 = a2 ∧ ∀ k ∈ l, f k = g k
  | [], a1, a2, _, _, h => ⟨h, fun _ hk => False.elim (List.not_mem_nil hk)⟩
  | x :: xs, a1, a2, hf, hg, h => by
    simp only [List.foldl_cons] at h
    have ih := foldl_pack_inj B f g xs (a1 * B + f x) (a2 * B + g x)
      (fun k hk => hf k (List.mem_cons_of_mem x hk))
      (fun k hk => hg k (List.mem_cons_of_mem x hk)) h
    have hfx : f x < B := hf x (List.mem_cons_self ..)
    have hgx : g x < B := hg x (List.mem_cons_self ..)
    have hB : 0 < B := by omega
    have h1 := ih.1
    have hdiv : (a1 * B + f x) / B = (a2 * B + g x) / B := congrArg (· / B) h1
    have hmod : (a1 * B + f x) % B = (a2 * B + g x) % B := congrArg (· % B) h1
    rw [Nat.mul_comm a1 B, Nat.mul_add_div hB, Nat.div_eq_of_lt hfx, add_zero,
        Nat.mul_comm a2 B, Nat.mul_add_div hB, Nat.div_eq_of_lt hgx, add_zero] at hdiv
    rw [Nat.mul_comm a1 B, Nat.mul_add_mod, Nat.mod_eq_of_lt hfx,
        Nat.mul_comm a2 B, Nat.mul_add_mod, Nat.mod_eq_of_lt hgx] at hmod
    refine ⟨hdiv, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact hmod
    · exact ih.2 k hmem

noncomputable def canon66Pairs : List (ℕ × ℕ) := [
  (7232, 127), (6728, 762), (6224, 1905), (5720, 2540),
  (5216, 1905), (1568, 35), (4712, 762), (1064, 21),
  (4208, 127), (560, 7), (56, 1), (10305, 5512005),
  (6721, 81855), (301569, 15681), (9801, 22048020), (6217, 409275),
  (301065, 78405), (9297, 33072030), (271441, 7418880), (5713, 818550),
  (300561, 156810), (8793, 22048020), (270937, 4945920), (5145, 4146510),
  (5209, 818550), (300057, 156810), (1561, 12840), (8289, 5512005),
  (270433, 1236480), (4641, 2073255), (4705, 409275), (299553, 78405),
  (1057, 9630), (4137, 414651), (4201, 81855), (299049, 15681),
  (553, 3852), (49, 642), (13378, 962646150), (9794, 131153668),
  (304642, 65716452), (12874, 1925292300), (275018, 1137532584), (9290, 393461004),
  (304138, 197149356), (12370, 962646150), (274514, 568766292), (8722, 714619026),
  (8786, 393461004), (303634, 197149356), (5138, 58283460), (8218, 238206342),
  (8282, 131153668), (303130, 65716452), (4634, 38855640), (4130, 9713910),
  (16451, 2907267002), (278595, 3154999080), (12867, 3017383626), (307715, 2852208690),
  (12299, 2836919894), (12363, 3017383626), (307211, 2852208690), (8715, 1642791456),
  (8211, 821395728), (12292, 1491105036)
]

noncomputable def canon66Keys : List ℕ := canon66Pairs.map Prod.fst

noncomputable def canon66LookupAux (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k', v) :: rest => if k == k' then v else canon66LookupAux k rest

noncomputable def canon66Lookup (k : ℕ) : ℕ := canon66LookupAux k canon66Pairs

noncomputable def csCanon : List ℕ :=
  let q (a b c d e f g h : ℕ) := a+8*(b+8*(f+8*(c+8*(d+8*(h+8*(e+8*g))))))
  let r := List.range
  (r 8).flatMap fun a => (r (8-a)).flatMap fun b => (r (8-a-b)).flatMap fun c => let d:=7-a-b-c; (r 3).flatMap fun x => (r 3).flatMap fun y => let e:=x % 2; let g:=x/2; let f:=y % 2; let h:=y/2; let k:=q a b c d e f g h; if e+f≤d ∧ g+h≤a ∧ a+e+f≤d+1 ∧ d+g+h≤a+1 ∧ k≤q a c b d f e h g ∧ k≤q d c b a g h e f ∧ k≤q d b c a h g f e then [k] else []

private theorem csCanon_eq : (csCanon == canon66Keys) = true := by decide +kernel

private theorem canon66_pack_ok :
    (canon66Keys.foldl (fun a k => a * 3155000000 + canon66Lookup k) 0 == 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036) = true := by
  decide +kernel

private theorem canon66_lt_ok :
    canon66Keys.all (fun k => decide (canon66Lookup k < 3155000000)) = true := by
  decide +kernel

noncomputable def canon66MatchAux (k u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (k', v) :: rest => if k == k' then v == u else canon66MatchAux k u rest

private lemma canon66MatchAux_spec (k u : ℕ) :
    ∀ l : List (ℕ × ℕ), canon66MatchAux k u l = true →
      k ∈ l.map Prod.fst ∧ canon66LookupAux k l = u
  | [], h => by simp [canon66MatchAux] at h
  | (k', v) :: rest, h => by
    unfold canon66MatchAux at h
    unfold canon66LookupAux
    by_cases heq : k = k'
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢
      exact ⟨List.mem_cons_self .., h⟩
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ih := canon66MatchAux_spec k u rest h
      exact ⟨List.mem_cons_of_mem k' ih.1, ih.2⟩

noncomputable def checkOneLive229 (s : State8) (u : ℕ) : Bool :=
  let okBounds := Nat.ble s.uu 7 && Nat.ble s.uv 7 && Nat.ble s.vu 7 && Nat.ble s.vv 7 &&
    Nat.ble (s.su + s.sv) 1 && Nat.ble (s.ut + s.vt) 1
  if !okBounds then false
  else if Nat.blt 7 (s.uu + s.uv + s.vu + s.su + s.ut) then u == 0
  else
    let k0 := packState8 s
    let k1 := packState8 (revState8 s)
    let k2 := packState8 (swapState8 s)
    let k3 := packState8 (revState8 (swapState8 s))
    canon66MatchAux k0 u canon66Pairs ||
    canon66MatchAux k1 u canon66Pairs ||
    canon66MatchAux k2 u canon66Pairs ||
    canon66MatchAux k3 u canon66Pairs

noncomputable def checkAllLive229 : List State8 → List ℕ → Bool
  | [], [] => true
  | s :: ss, u :: us => checkOneLive229 s u && checkAllLive229 ss us
  | _, _ => false

private theorem checkAllLive229_ok :
    checkAllLive229 liveStatesList u0LiveNatList = true := by decide +kernel

private lemma checkAllLive229_getD :
    ∀ (ss : List State8) (us : List ℕ), checkAllLive229 ss us = true →
      ∀ i < ss.length, checkOneLive229 (ss.getD i zeroState) (us.getD i 0) = true
  | [], [], _, _, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [checkAllLive229] at h
  | _ :: _, [], h, _, _ => by simp [checkAllLive229] at h
  | s :: ss, u :: us, h, i, hi => by
    simp only [checkAllLive229, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact checkAllLive229_getD ss us h.2 i' (by simp at hi; omega)

theorem main_from_pack
    (hpack : csCanon.foldl (fun a k => a * 3155000000 + h0CountR k) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036)
    (hlt : ∀ k ∈ csCanon, h0CountR k < 3155000000) :
    OMA.S_oeis_a179967.a 6 = 13291588850304 ∧
    OMA.S_oeis_a179967.a 7 = 272770133833728 ∧
    OMA.S_oeis_a179967.a 8 = 5592974244848640 ∧
    OMA.S_oeis_a179967.a 9 = 114589457811509760 ∧
    OMA.S_oeis_a179967.a 10 = 2346003227357153280 := by
  have hcs_eq : csCanon = canon66Keys := beq_iff_eq.mp csCanon_eq
  rw [hcs_eq] at hpack hlt
  have hcanon_eq : ∀ k ∈ canon66Keys, h0CountR k = canon66Lookup k := by
    have hpack_ref : canon66Keys.foldl (fun a k => a * 3155000000 + canon66Lookup k) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036 :=
      beq_iff_eq.mp canon66_pack_ok
    have hlt_ref : ∀ k ∈ canon66Keys, canon66Lookup k < 3155000000 := fun k hk =>
      of_decide_eq_true (List.all_eq_true.mp canon66_lt_ok k hk)
    exact (foldl_pack_inj 3155000000 h0CountR canon66Lookup canon66Keys 0 0 hlt hlt_ref
      (hpack.trans hpack_ref.symm)).2
  have hu_eq : uH0 = u0Live := by
    funext i
    unfold uH0 u0Live
    congr 1
    have hchk := checkAllLive229_getD liveStatesList u0LiveNatList checkAllLive229_ok i.val
      (by rw [liveStatesList_length]; exact i.isLt)
    change checkOneLive229 (liveStates i) (u0LiveNatList.getD i.val 0) = true at hchk
    set s := liveStates i
    set u := u0LiveNatList.getD i.val 0
    unfold checkOneLive229 at hchk
    dsimp only at hchk
    cases hbdB : (Nat.ble s.uu 7 && Nat.ble s.uv 7 && Nat.ble s.vu 7 && Nat.ble s.vv 7 &&
        Nat.ble (s.su + s.sv) 1 && Nat.ble (s.ut + s.vt) 1)
    · rw [hbdB] at hchk; simp at hchk
    · rw [hbdB] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbdB
      rcases hbdB with ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩
      cases hgtB : Nat.blt 7 (s.uu + s.uv + s.vu + s.su + s.ut)
      · rw [hgtB] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk
        rcases hchk with (((h0 | h1) | h2) | h3)
        · have ⟨hm, hv⟩ := canon66MatchAux_spec _ _ canon66Pairs h0
          rw [countH0_eq_h0CountR s b1 b2 b3 b4 b5 b6, hcanon_eq _ hm, canon66Lookup, hv]
        · have ⟨hm, hv⟩ := canon66MatchAux_spec _ _ canon66Pairs h1
          rw [← countH0_rev s, countH0_eq_h0CountR (revState8 s) b1 b3 b2 b4 b6 b5, hcanon_eq _ hm, canon66Lookup, hv]
        · have ⟨hm, hv⟩ := canon66MatchAux_spec _ _ canon66Pairs h2
          rw [← countH0_swap s, countH0_eq_h0CountR (swapState8 s) b4 b3 b2 b1 (by dsimp [swapState8]; omega) (by dsimp [swapState8]; omega), hcanon_eq _ hm, canon66Lookup, hv]
        · have ⟨hm, hv⟩ := canon66MatchAux_spec _ _ canon66Pairs h3
          rw [← countH0_swap s, ← countH0_rev (swapState8 s),
              countH0_eq_h0CountR (revState8 (swapState8 s)) b4 b2 b3 b1
                (by dsimp [revState8, swapState8]; omega) (by dsimp [revState8, swapState8]; omega),
              hcanon_eq _ hm, canon66Lookup, hv]
      · rw [hgtB] at hchk
        simp only [↓reduceIte, beq_iff_eq] at hchk
        have hgt : 7 < s.uu + s.uv + s.vu + s.su + s.ut := Nat.blt_eq.mp hgtB
        rw [countH0_eq_zero_of_u_gt_7 s hgt, hchk]
  have ha_val : ∀ m ≤ 4, (OMA.S_oeis_a179967.a (m + 6) : ℤ) = expectedFive.getD m 0 := by
    intro m hm
    rw [a_add_six_eq_transfer m, hu_eq, initial_five_int m hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := ha_val 0 (by omega); exact Int.ofNat.inj h
  · have h := ha_val 1 (by omega); exact Int.ofNat.inj h
  · have h := ha_val 2 (by omega); exact Int.ofNat.inj h
  · have h := ha_val 3 (by omega); exact Int.ofNat.inj h
  · have h := ha_val 4 (by omega); exact Int.ofNat.inj h


end A179967RecCert

theorem A179967RecCert.h4_r1_h2_r1_h1 : OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H1
  intro _ _ _ _ _ _ _ h
  exact A179967RecCert.main_from_pack h.1 h.2
