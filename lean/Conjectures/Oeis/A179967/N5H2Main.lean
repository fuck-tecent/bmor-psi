import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.BSTCert
import Conjectures.Oeis.A179967.N5H2Chk

noncomputable section

namespace A179967N5H2

open A179967BSTCore
open A179967EulerClosure
open A179967CutList
open A179967DirPrefixDP
open A179967BSTCert


open A179967DirPrefixDP

noncomputable def Edge5 (u v : Fin 19) : Prop := (5 : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|
instance (u v : Fin 19) : Decidable (Edge5 u v) := by unfold Edge5; infer_instance

theorem edge5_iff (u v : Fin 19) : Edge5 u v ↔ u.val + 5 < v.val ∨ v.val + 5 < u.val := by
  unfold Edge5; constructor
  · intro h; rcases le_total (u.val : ℤ) (v.val : ℤ) with huv | hvu
    · left; rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h; omega
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h; omega
  · rintro (h1 | h2)
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (u.val : ℤ) ≤ v.val by omega))]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (v.val : ℤ) ≤ u.val by omega))]; omega

theorem edge5_symm (u v : Fin 19) : Edge5 u v ↔ Edge5 v u := by unfold Edge5; rw [abs_sub_comm]

noncomputable def IsKUV19 (u v : Fin 19) : Prop := (u.val < 6 ∧ 13 ≤ v.val) ∨ (13 ≤ u.val ∧ v.val < 6)
instance (u v : Fin 19) : Decidable (IsKUV19 u v) := by unfold IsKUV19; infer_instance

noncomputable def emb17 (x : Fin 17) : Fin 19 :=
  if x.val < 6 then ⟨x.val, by omega⟩ else if x.val < 11 then ⟨x.val + 1, by omega⟩ else ⟨x.val + 2, by omega⟩

theorem emb17_inj : Function.Injective emb17 := by
  intro x y hxy; have hv := congrArg Fin.val hxy; unfold emb17 at hv
  apply Fin.ext; split_ifs at hv <;> simp only at hv <;> omega

theorem emb17_ne_6 (x : Fin 17) : emb17 x ≠ (6 : Fin 19) := by
  intro h; have hv := congrArg Fin.val h; unfold emb17 at hv; split_ifs at hv <;> simp only at hv <;> omega

theorem emb17_ne_12 (x : Fin 17) : emb17 x ≠ (12 : Fin 19) := by
  intro h; have hv := congrArg Fin.val h; unfold emb17 at hv; split_ifs at hv <;> simp only at hv <;> omega

noncomputable def unemb17 (v : Fin 19) : Fin 17 :=
  if h1 : v.val < 6 then ⟨v.val, by omega⟩
  else if h2 : v.val < 12 then ⟨v.val - 1, by omega⟩
  else ⟨v.val - 2, by have := v.isLt; omega⟩

theorem emb17_unemb17 {v : Fin 19} (h6 : v ≠ (6 : Fin 19)) (h12 : v ≠ (12 : Fin 19)) : emb17 (unemb17 v) = v := by
  have h6v : v.val ≠ 6 := fun h => h6 (Fin.ext h)
  have h12v : v.val ≠ 12 := fun h => h12 (Fin.ext h)
  apply Fin.ext; unfold emb17 unemb17; have hv := v.isLt; split_ifs <;> simp only at * <;> omega

theorem unemb17_emb17 (x : Fin 17) : unemb17 (emb17 x) = x :=
  (show ∀ y : Fin 17, unemb17 (emb17 y) = y by decide) x

noncomputable def adjB1 (u v : Fin 17) : Prop := Edge5 (emb17 u) (emb17 v) ∧ ¬ IsKUV19 (emb17 u) (emb17 v)
instance (u v : Fin 17) : Decidable (adjB1 u v) := by unfold adjB1; infer_instance

noncomputable def sigB1 (x : Fin 17) : Fin 3 := if x.val < 6 then 0 else if 11 ≤ x.val then 1 else 2
noncomputable def endType17 (x : Fin 17) : EndType := if x.val < 6 then .U else if 11 ≤ x.val then .V else .dead
noncomputable def endTypeOfFin3 : Fin 3 → EndType | ⟨0, _⟩ => .U | ⟨1, _⟩ => .V | ⟨2, _⟩ => .dead
noncomputable def fin3OfEndType : EndType → Fin 3 | .U => 0 | .V => 1 | .dead => 2

theorem endType17_eq (x : Fin 17) : endType17 x = endTypeOfFin3 (sigB1 x) := by
  unfold endType17 sigB1; split_ifs <;> rfl

theorem endTypeOfFin3_eq_iff (a : Fin 3) (e : EndType) : endTypeOfFin3 a = e ↔ fin3OfEndType e = a := by
  fin_cases a <;> cases e <;> decide

instance (a b : EndType) : Decidable (BipartiteStep a b) := by unfold BipartiteStep; infer_instance

theorem head_map_emb17 (p : DirPath adjB1) :
    (p.verts.map emb17).head (by simp [p.ne_nil]) = emb17 p.head := by
  rcases p with ⟨verts, hne, _, _⟩
  cases verts with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem getLast_map_emb17 (p : DirPath adjB1) :
    (p.verts.map emb17).getLast (by simp [p.ne_nil]) = emb17 p.tail := by
  rw [List.getLast_map (by simp [p.ne_nil])]; rfl

theorem sigB1_ne2_of_lt6 (x : Fin 17) (h : (emb17 x).val < 6) : sigB1 x ≠ 2 :=
  (show ∀ y : Fin 17, (emb17 y).val < 6 → sigB1 y ≠ 2 by decide) x h

theorem sigB1_ne2_of_ge13 (x : Fin 17) (h : 13 ≤ (emb17 x).val) : sigB1 x ≠ 2 :=
  (show ∀ y : Fin 17, 13 ≤ (emb17 y).val → sigB1 y ≠ 2 by decide) x h

theorem sigB1_ne2_of_isKUV_l (x : Fin 17) (v : Fin 19) (h : IsKUV19 (emb17 x) v) : sigB1 x ≠ 2 :=
  (show ∀ (y : Fin 17) (w : Fin 19), IsKUV19 (emb17 y) w → sigB1 y ≠ 2 by decide) x v h

theorem sigB1_ne2_of_isKUV_r (u : Fin 19) (x : Fin 17) (h : IsKUV19 u (emb17 x)) : sigB1 x ≠ 2 :=
  (show ∀ (w : Fin 19) (y : Fin 17), IsKUV19 w (emb17 y) → sigB1 y ≠ 2 by decide) u x h

theorem endType17_U_of_lt6 (x : Fin 17) (h : (emb17 x).val < 6) : endType17 x = .U :=
  (show ∀ y : Fin 17, (emb17 y).val < 6 → endType17 y = .U by decide) x h

theorem endType17_V_of_ge13 (x : Fin 17) (h : 13 ≤ (emb17 x).val) : endType17 x = .V :=
  (show ∀ y : Fin 17, 13 ≤ (emb17 y).val → endType17 y = .V by decide) x h

theorem bip_of_isKUV19 (x y : Fin 17) :
    IsKUV19 (emb17 x) (emb17 y) ↔ BipartiteStep (endType17 x) (endType17 y) :=
  (show ∀ a b : Fin 17, IsKUV19 (emb17 a) (emb17 b) ↔ BipartiteStep (endType17 a) (endType17 b) by decide) x y

theorem edge5_of_isKUV19 (u v : Fin 19) (h : IsKUV19 u v) : Edge5 u v :=
  (show ∀ a b : Fin 19, IsKUV19 a b → Edge5 a b by decide) u v h

theorem edge_12_of_U (x : Fin 17) (h : endType17 x = .U) :
    Edge5 12 (emb17 x) ∧ emb17 x ≠ 18 :=
  (show ∀ y : Fin 17, endType17 y = .U → Edge5 12 (emb17 y) ∧ emb17 y ≠ 18 by decide) x h

theorem edge_6_of_V (x : Fin 17) (h : endType17 x = .V) :
    Edge5 (emb17 x) 6 ∧ emb17 x ≠ 0 :=
  (show ∀ y : Fin 17, endType17 y = .V → Edge5 (emb17 y) 6 ∧ emb17 y ≠ 0 by decide) x h

noncomputable def orderB1Fn (x : Fin 17) : Fin 17 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 11
  | 4 => 2 | 5 => 7 | 6 => 12
  | 7 => 3 | 8 => 8 | 9 => 13
  | 10 => 4 | 11 => 9 | 12 => 14
  | 13 => 5 | 14 => 10 | 15 => 15 | 16 => 16 | _ => 0

noncomputable def orderB1Inv (x : Fin 17) : Fin 17 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 7 | 4 => 10 | 5 => 13
  | 6 => 2 | 7 => 5 | 8 => 8 | 9 => 11 | 10 => 14
  | 11 => 3 | 12 => 6 | 13 => 9 | 14 => 12 | 15 => 15 | 16 => 16 | _ => 0

noncomputable def orderB1 : Equiv.Perm (Fin 17) := ⟨orderB1Fn, orderB1Inv, by decide, by decide⟩

noncomputable def stepInfoB1 : ℕ → Fin 3 → Bool × Fin 3
  | 0 | 1 | 4 | 7 | 10 | 13 => infoU
  | 2 | 5 | 8 | 11 | 14 => infoC
  | _ => infoV

noncomputable def newSigB1 : ℕ → Fin 3
  | 0 | 1 | 4 | 7 | 10 | 13 => 0
  | 2 | 5 | 8 | 11 | 14 => 2
  | _ => 1

noncomputable def schedB1 : DirSigSchedule adjB1 orderB1 (Fin 3) where
  headSig _ := sigB1; tailSig _ := sigB1
  stepHead := stepInfoB1; stepTail := stepInfoB1
  newHead := newSigB1; newTail := newSigB1
  adjHead_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 17), (orderB1.symm u).val < s.val →
      ((stepInfoB1 s.val (sigB1 u)).1 = true ↔ adjB1 (orderB1 s) u) by decide) ⟨s, hs⟩ u hu
  adjTail_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 17), (orderB1.symm u).val < s.val →
      ((stepInfoB1 s.val (sigB1 u)).1 = true ↔ adjB1 u (orderB1 s)) by decide) ⟨s, hs⟩ u hu
  nextHead_spec s hs u _ := (show ∀ (s : Fin 17) (a : Fin 3), (stepInfoB1 s.val a).2 = a by decide) ⟨s, hs⟩ (sigB1 u)
  nextTail_spec s hs u _ := (show ∀ (s : Fin 17) (a : Fin 3), (stepInfoB1 s.val a).2 = a by decide) ⟨s, hs⟩ (sigB1 u)
  newHead_spec s hs := (show ∀ (s : Fin 17), sigB1 (orderB1 s) = newSigB1 s.val by decide) ⟨s, hs⟩
  newTail_spec s hs := (show ∀ (s : Fin 17), sigB1 (orderB1 s) = newSigB1 s.val by decide) ⟨s, hs⟩

noncomputable def canConsumeB1 : ℕ → Bool
  | 3 | 6 | 9 | 12 | 15 | 16 => true
  | _ => false

noncomputable def keepB1 (s : ℕ) (M : Multiset (Fin 3 × Fin 3)) : Bool :=
  if s < 17 then
    decide (countHead (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB1 17 s ∧
      countTail (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB1 17 s)
  else
    decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)

noncomputable def termValidB1 (M : Multiset (Fin 3 × Fin 3)) : Prop :=
  countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M

theorem keepB1_of_canReach :
    ∀ s ≤ 17, ∀ M, AllSigsInImage schedB1 s M → CanReach schedB1 termValidB1 s M → keepB1 s M = true := by
  intro s hs M himg hreach; unfold keepB1
  split_ifs with hlt
  · have hdl := canReach_deadline_bound schedB1 termValidB1 (fun _ a => a = 2) canConsumeB1 1
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 17), (orderB1.symm u).val < k.val → sigB1 u = 2 →
          adjB1 (orderB1 k) u → canConsumeB1 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 17), (orderB1.symm u).val < k.val → sigB1 u = 2 →
          adjB1 u (orderB1 k) → canConsumeB1 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun _ _ hv => ⟨hv.1, hv.2.1⟩) himg hreach
    exact decide_eq_true (by simpa [countHead, countTail] using hdl)
  · have hseq : s = 17 := by omega
    subst hseq; exact decide_eq_true (by simpa [termValidB1] using canReach_final_termValid schedB1 termValidB1 hreach)

noncomputable def HasEdge19 (a b : Fin 19) (L : List (Fin 19)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < L.length), L[j] = a ∧ L[j + 1] = b

noncomputable def H2Perm :=
  { p : Equiv.Perm (Fin 19) //
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)) }

noncomputable instance : Fintype H2Perm := by classical unfold H2Perm; infer_instance

noncomputable def H2List :=
  { L : List (Fin 19) //
    L.Nodup ∧ (∀ v : Fin 19, v ∈ L) ∧ L.IsChain Edge5 ∧
    HasEdge19 6 12 L ∧ ¬ HasEdge19 0 6 L ∧ ¬ HasEdge19 12 18 L }

theorem h2List_length (L : H2List) : L.val.length = 19 := by
  have hfin : L.val.toFinset = Finset.univ := by ext v; simp [L.property.2.1 v]
  have hc := List.toFinset_card_of_nodup L.property.1
  rw [hfin, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm

noncomputable def h2PermEquivList : H2Perm ≃ H2List where
  toFun p :=
    let L := List.ofFn p.val
    have hlen : L.length = 19 := List.length_ofFn
    have hget : ∀ (j : ℕ) (hj : j < L.length), L[j] = p.val ⟨j, by omega⟩ := fun j hj => by
      dsimp only [L]; rw [List.getElem_ofFn]
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p.val j.castSucc = a ∧ p.val j.succ = b) ↔ HasEdge19 a b L := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega, by rw [hget]; exact h1, by rw [hget]; exact h2⟩,
       fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩, by rw [hget] at h1; exact h1, by rw [hget] at h2; exact h2⟩⟩
    ⟨L, List.nodup_ofFn.mpr p.val.injective, fun v => List.mem_ofFn.mpr (p.val.surjective v),
      by rw [List.isChain_ofFn]; intro i hi; exact (edge5_symm _ _).mpr (p.property.1 ⟨i + 1, by omega⟩ ⟨i, by omega⟩ rfl),
      (hhe 6 12).mp p.property.2.1, fun h => p.property.2.2.1 ((hhe 0 6).mpr h), fun h => p.property.2.2.2 ((hhe 12 18).mpr h)⟩
  invFun L :=
    let hlen := h2List_length L
    let f : Fin 19 → Fin 19 := fun i => L.val[i.val]'(by omega)
    let p : Equiv.Perm (Fin 19) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff L.property.1).mp hij))
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p j.castSucc = a ∧ p j.succ = b) ↔ HasEdge19 a b L.val := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega, h1, h2⟩, fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩, h1, h2⟩⟩
    ⟨p, fun i j hij => by
        have hch := List.isChain_iff_getElem.mp L.property.2.2.1 j.val (by omega)
        have hi : i.val = j.val + 1 := hij.symm
        unfold Edge5 at hch; simpa [p, f, hi, abs_sub_comm] using hch,
      (hhe 6 12).mpr L.property.2.2.2.1, fun h => L.property.2.2.2.2.1 ((hhe 0 6).mp h),
      fun h => L.property.2.2.2.2.2 ((hhe 12 18).mp h)⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro i
    change (List.ofFn p.val)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = p.val i
    rw [List.getElem_ofFn]
  right_inv L := by
    apply Subtype.ext; apply List.ext_getElem
    · simp [h2List_length L]
    · intro i h1 h2
      change (List.ofFn (fun k : Fin 19 => L.val[k.val]'(by rw [h2List_length L]; exact k.isLt)))[i]'h1 = L.val[i]'h2
      rw [List.getElem_ofFn]

noncomputable instance : Fintype H2List := Fintype.ofEquiv H2Perm h2PermEquivList

noncomputable def cutB1 (u v : Fin 19) : Bool := decide (IsKUV19 u v ∨ v = (6 : Fin 19) ∨ u = (12 : Fin 19))

noncomputable def ValidB1Forest :=
  { F : LinearForest adjB1 Finset.univ //
    termValidB1 (F.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail))) }

noncomputable instance : Fintype ValidB1Forest := by classical unfold ValidB1Forest; infer_instance

noncomputable def headB1 (F : ValidB1Forest) : Option F.val.paths → EndType
  | none => .U | some p => endType17 p.val.head

noncomputable def tailB1 (F : ValidB1Forest) : Option F.val.paths → EndType
  | none => .V | some p => endType17 p.val.tail

noncomputable def partOfOpt (F : ValidB1Forest) : Option F.val.paths → List (Fin 19)
  | none => [(6 : Fin 19), (12 : Fin 19)] | some p => p.val.verts.map emb17

theorem partOfOpt_inj (F : ValidB1Forest) : Function.Injective (partOfOpt F) := by
  intro a b h; cases a with
  | none => cases b with
    | none => rfl
    | some q =>
      have h6 : (6 : Fin 19) ∈ partOfOpt F (some q) := h ▸ by simp [partOfOpt]
      rcases List.mem_map.mp h6 with ⟨x, _, hx⟩; exact False.elim (emb17_ne_6 x hx)
  | some p => cases b with
    | none =>
      have h6 : (6 : Fin 19) ∈ partOfOpt F (some p) := h.symm ▸ by simp [partOfOpt]
      rcases List.mem_map.mp h6 with ⟨x, _, hx⟩; exact False.elim (emb17_ne_6 x hx)
    | some q => congr 1; apply Subtype.ext; apply DirPath.ext; exact List.map_injective_iff.mpr emb17_inj h

theorem partOfOpt_ne_nil (F : ValidB1Forest) (x : Option F.val.paths) : partOfOpt F x ≠ [] := by
  cases x with | none => simp [partOfOpt] | some p => simp [partOfOpt, p.val.ne_nil]

theorem hasEdge19_of_mem_flatten {a b : Fin 19} {parts : List (List (Fin 19))}
    {p : List (Fin 19)} (hp : p ∈ parts) (h : HasEdge19 a b p) : HasEdge19 a b parts.flatten := by
  induction parts with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hqs
    · rcases h with ⟨j, hj, h1, h2⟩
      exact ⟨j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp [List.flatten_cons, List.getElem_append_left (by omega : j < p.length), h1],
        by simp [List.flatten_cons, List.getElem_append_left hj, h2]⟩
    · rcases ih hqs with ⟨j, hj, h1, h2⟩
      exact ⟨q.length + j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp [List.flatten_cons, List.getElem_append_right (Nat.le_add_right _ _), h1],
        by simp [List.flatten_cons, List.getElem_append_right (show q.length ≤ q.length + j + 1 by omega), show q.length + j + 1 - q.length = j + 1 by omega, h2]⟩

theorem boundary_hasEdge {parts : List (List (Fin 19))} {i : ℕ} (hi : i + 1 < parts.length)
    (h1 : parts[i]'(by omega) ≠ []) (h2 : parts[i + 1]'hi ≠ []) :
    HasEdge19 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2) parts.flatten := by
  have hs : parts = parts.take i ++ [parts[i]'(by omega), parts[i + 1]'hi] ++ parts.drop (i + 2) := by
    conv_lhs => rw [← List.take_append_drop i parts]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]; simp [List.append_assoc]
  have hqi := (List.dropLast_append_getLast h1).symm
  have hqi1 := (List.cons_head_tail h2).symm
  have hfl : parts.flatten = ((parts.take i).flatten ++ (parts[i]'(by omega)).dropLast) ++
      (parts[i]'(by omega)).getLast h1 :: (parts[i + 1]'hi).head h2 ::
        ((parts[i + 1]'hi).tail ++ (parts.drop (i + 2)).flatten) := by
    conv_lhs => rw [hs, List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil]
    conv_lhs => rw [hqi, hqi1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  set pref := (parts.take i).flatten ++ (parts[i]'(by omega)).dropLast
  refine ⟨pref.length, by rw [hfl]; simp only [List.length_append, List.length_cons]; omega, ?_, ?_⟩
  · simp [hfl]
  · simp [hfl, List.getElem_append_right (show pref.length ≤ pref.length + 1 by omega)]

theorem exists_part_612 {L : H2List} : [(6 : Fin 19), (12 : Fin 19)] ∈ cutList cutB1 L.val := by
  set parts := cutList cutB1 L.val
  have hflat := cutList_flatten cutB1 L.val
  have hne := cutList_mem_ne_nil cutB1 L.val
  have hint := cutList_isChain_internal cutB1 L.property.2.2.1
  have hbnd := cutList_isChain_boundary cutB1 L.val
  rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 6) with ⟨p, hp, h6p⟩
  have hcut_in6 : ∀ a : Fin 19, cutB1 a 6 = true := fun _ => by simp [cutB1]
  have hcut_out12 : ∀ b : Fin 19, cutB1 12 b = true := fun _ => by simp [cutB1]
  have hhead6 : ∃ rest, p = (6 : Fin 19) :: rest := by
    cases hp_eq : p with
    | nil => exact absurd hp_eq (hne p hp)
    | cons x xs =>
      subst hp_eq
      rcases List.mem_cons.mp h6p with rfl | h6xs
      · exact ⟨xs, rfl⟩
      · rcases List.getElem_of_mem h6xs with ⟨j, hj, hj6⟩
        have hch := List.isChain_iff_getElem.mp (hint (x :: xs) hp) j (by simp; omega)
        have hget : (x :: xs)[j + 1]'(by simp; omega) = (6 : Fin 19) := by simpa using hj6
        rw [hget, hcut_in6] at hch; exact Bool.noConfusion hch.2
  rcases hhead6 with ⟨rest, rfl⟩
  rcases L.property.2.2.2.1 with ⟨idx, hidx, hL6, hL12⟩
  rcases List.append_of_mem hp with ⟨p1, p2, hp_split⟩
  have hfl : L.val = p1.flatten ++ (6 : Fin 19) :: (rest ++ p2.flatten) := by
    rw [← hflat, hp_split, List.flatten_append, List.flatten_cons, List.cons_append]
  have hlen_fl : L.val.length = p1.flatten.length + 1 + (rest ++ p2.flatten).length := by
    rw [hfl, List.length_append, List.length_cons]; omega
  have hidx_eq : idx = p1.flatten.length :=
    (List.Nodup.getElem_inj_iff L.property.1).mp (hL6.trans (by simp [hfl] : L.val[p1.flatten.length]'(by rw [hfl]; simp) = 6).symm)
  have hnext12 : (rest ++ p2.flatten)[0]'(by omega) = (12 : Fin 19) := by
    have h12' : L.val[p1.flatten.length + 1]'(by omega) = (12 : Fin 19) := by simpa [hidx_eq] using hL12
    simpa [hfl, List.getElem_append_right (show p1.flatten.length ≤ p1.flatten.length + 1 by omega)] using h12'
  cases rest with
  | nil =>
    cases p2 with
    | nil => simp only [List.flatten_nil, List.append_nil, List.length_nil] at hlen_fl; omega
    | cons q qs =>
      cases hq : q with
      | nil => exact absurd hq (hne q (by rw [hp_split]; simp))
      | cons y ys =>
        have hy12 : y = (12 : Fin 19) := by simpa [hq] using hnext12
        subst hy12; rw [hp_split, hq] at hbnd
        rcases (List.isChain_cons_cons.mp (List.isChain_append.mp hbnd).2.1).1 with ⟨_, _, hcut⟩
        exact False.elim (by simp [show cutB1 6 12 = false by decide] at hcut)
  | cons y ys =>
    have hy12 : y = (12 : Fin 19) := by simpa using hnext12
    subst hy12
    cases ys with
    | nil => exact hp
    | cons z zs =>
      have h12z := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (hint _ hp)).2).1.2
      rw [hcut_out12] at h12z; exact Bool.noConfusion h12z

noncomputable def h2ToSigmaSpec (L : H2List) :
    { x : Σ F : ValidB1Forest, GluingList (headB1 F) (tailB1 F) //
      x.2.val.map (partOfOpt x.1) = cutList cutB1 L.val ∧
      ∀ p : DirPath adjB1, p ∈ x.1.val.paths ↔ p.verts.map emb17 ∈ cutList cutB1 L.val ∧ p.verts.map emb17 ≠ [(6 : Fin 19), (12 : Fin 19)] } := by
  classical
  set parts := cutList cutB1 L.val
  have hflat : parts.flatten = L.val := cutList_flatten cutB1 L.val
  have hne : ∀ p ∈ parts, p ≠ [] := cutList_mem_ne_nil cutB1 L.val
  have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
  have hparts_nd : parts.Nodup := List.Pairwise.imp_of_mem (fun {p _} hp _ hd heq => by
    subst heq; rcases List.exists_mem_of_ne_nil p (hne p hp) with ⟨x, hx⟩; exact hd hx hx) hnd_all.2
  have hint : ∀ p ∈ parts, p.IsChain (fun a b => Edge5 a b ∧ cutB1 a b = false) := cutList_isChain_internal cutB1 L.property.2.2.1
  have hbnd : parts.IsChain (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), cutB1 (p.getLast hp) (q.head hq) = true) := cutList_isChain_boundary cutB1 L.val
  have h612 : [(6 : Fin 19), (12 : Fin 19)] ∈ parts := exists_part_612
  have hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → List.Disjoint p q := fun p hp q hq hne_pq => by
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
    · subst heq; exact absurd rfl hne_pq
    · exact (List.pairwise_iff_getElem.mp hnd_all.2 j i hj hi hgt).symm
  have hno612 : ∀ p ∈ parts, p ≠ [(6 : Fin 19), (12 : Fin 19)] → (6 : Fin 19) ∉ p ∧ (12 : Fin 19) ∉ p :=
    fun p hp hne612 => ⟨fun h6 => hdisj p hp _ h612 hne612 h6 (by simp), fun h12 => hdisj p hp _ h612 hne612 h12 (by simp)⟩
  let liftPath : (p : List (Fin 19)) → p ∈ parts → p ≠ [(6 : Fin 19), (12 : Fin 19)] → DirPath adjB1 :=
    fun p hp hne612 =>
      let ⟨h6, h12⟩ := hno612 p hp hne612
      { verts := p.map unemb17
        ne_nil := by simp [hne p hp]
        nodup := (List.nodup_map_iff_inj_on (hnd_all.1 p hp)).mpr fun a ha b hb hab => by
          rw [← emb17_unemb17 (fun h => h6 (h ▸ ha)) (fun h => h12 (h ▸ ha)),
              ← emb17_unemb17 (fun h => h6 (h ▸ hb)) (fun h => h12 (h ▸ hb)), hab]
        chain := List.isChain_iff_getElem.mpr fun i hi => by
          simp only [List.length_map] at hi; simp only [List.getElem_map]
          have hch := List.isChain_iff_getElem.mp (hint p hp) i hi
          have ha_m := List.getElem_mem (show i < p.length by omega); have hb_m := List.getElem_mem hi
          rw [adjB1, emb17_unemb17 (fun h => h6 (h ▸ ha_m)) (fun h => h12 (h ▸ ha_m)),
              emb17_unemb17 (fun h => h6 (h ▸ hb_m)) (fun h => h12 (h ▸ hb_m))]
          exact ⟨hch.1, fun hk => Bool.noConfusion ((by simp [cutB1, hk] : cutB1 _ _ = true).symm.trans hch.2)⟩ }
  have hlift_map : ∀ p (hp : p ∈ parts) (hne612 : p ≠ [(6 : Fin 19), (12 : Fin 19)]),
      (liftPath p hp hne612).verts.map emb17 = p := fun p hp hne612 => by
    have ⟨h6, h12⟩ := hno612 p hp hne612; simp only [liftPath, List.map_map]
    conv_rhs => rw [← List.map_id p]
    exact List.map_congr_left fun a ha => emb17_unemb17 (fun h => h6 (h ▸ ha)) (fun h => h12 (h ▸ ha))
  let Fraw : LinearForest adjB1 Finset.univ :=
    { paths := (parts.attach.filter (fun x => decide (x.val ≠ [(6 : Fin 19), (12 : Fin 19)]))).map
        (fun x => if h : x.val ≠ [(6 : Fin 19), (12 : Fin 19)] then liftPath x.val x.property h else DirPath.singleton adjB1 0) |>.toFinset
      pairwise_disjoint := fun p1 hp1 p2 hp2 hne12 x hx1 hx2 => by
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq] at hp1 hp2
        rcases hp1 with ⟨⟨q1, hq1⟩, hq1n, rfl⟩; rcases hp2 with ⟨⟨q2, hq2⟩, hq2n, rfl⟩
        split_ifs at hne12 hx1 hx2
        have hqn : q1 ≠ q2 := fun heq => hne12 (DirPath.ext (by simp [liftPath, heq]))
        exact hdisj q1 hq1 q2 hq2 hqn (by rw [← hlift_map q1 hq1 hq1n]; exact List.mem_map_of_mem hx1)
          (by rw [← hlift_map q2 hq2 hq2n]; exact List.mem_map_of_mem hx2)
      subset_verts := fun _ _ _ _ => Finset.mem_univ _
      cover := fun v _ => by
        rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 (emb17 v)) with ⟨q, hq, hvq⟩
        have hqn : q ≠ [(6 : Fin 19), (12 : Fin 19)] := fun heq => by
          subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvq
          rcases hvq with h6 | h12 <;> [exact emb17_ne_6 v h6; exact emb17_ne_12 v h12]
        exact ⟨liftPath q hq hqn, by simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]; exact ⟨⟨q, hq⟩, hqn, by split_ifs with h; rfl; exact absurd hqn h⟩,
          List.mem_map.mpr ⟨emb17 v, hvq, unemb17_emb17 v⟩⟩ }
  have hFraw_iff : ∀ p : DirPath adjB1, p ∈ Fraw.paths ↔ p.verts.map emb17 ∈ parts ∧ p.verts.map emb17 ≠ [(6 : Fin 19), (12 : Fin 19)] := fun p => by
    simp only [Fraw, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨⟨q, hq⟩, hqn, hpeq⟩ => by subst hpeq; split_ifs; rw [hlift_map q hq hqn]; exact ⟨hq, hqn⟩,
      fun ⟨hm, hne'⟩ => ⟨⟨p.verts.map emb17, hm⟩, hne', by split_ifs with h; (apply DirPath.ext; simp only [liftPath, List.map_map]; rw [show unemb17 ∘ emb17 = id from funext unemb17_emb17, List.map_id]); exact absurd hne' h⟩⟩
  have hstep_bip : ∀ i (hi : i + 1 < parts.length),
      ∃ (h1 : parts[i]'(by omega) ≠ []) (h2 : parts[i + 1]'hi ≠ []),
        ((parts[i]'(by omega) = [(6 : Fin 19), (12 : Fin 19)] → ((parts[i + 1]'hi).head h2).val < 6) ∧
         (parts[i + 1]'hi = [(6 : Fin 19), (12 : Fin 19)] → 13 ≤ ((parts[i]'(by omega)).getLast h1).val) ∧
         (parts[i]'(by omega) ≠ [(6 : Fin 19), (12 : Fin 19)] → parts[i + 1]'hi ≠ [(6 : Fin 19), (12 : Fin 19)] →
           IsKUV19 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2))) := fun i hi => by
    rcases List.isChain_iff_getElem.mp hbnd i hi with ⟨h1, h2, hcut⟩
    have hbe := boundary_hasEdge hi h1 h2; rw [hflat] at hbe
    rcases hbe with ⟨j, hj, hg1, hg2⟩
    have he5 : Edge5 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2) := by
      simpa [hg1, hg2] using List.isChain_iff_getElem.mp L.property.2.2.1 j hj
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · intro hq1
      have hlast : (parts[i]'(by omega)).getLast h1 = (12 : Fin 19) := by simp [hq1]
      have hq2n : parts[i + 1]'hi ≠ [(6 : Fin 19), (12 : Fin 19)] := fun h => by have := (List.Nodup.getElem_inj_iff hparts_nd).mp (hq1.trans h.symm); omega
      have hbn6 : (parts[i + 1]'hi).head h2 ≠ (6 : Fin 19) := fun h => (hno612 _ (List.getElem_mem hi) hq2n).1 (h ▸ List.head_mem h2)
      have hbn18 : (parts[i + 1]'hi).head h2 ≠ (18 : Fin 19) := fun h => L.property.2.2.2.2.2 ⟨j, hj, hg1.trans hlast, hg2.trans h⟩
      rw [hlast, edge5_iff] at he5
      have : ((parts[i + 1]'hi).head h2).val ≠ 6 := fun h => hbn6 (Fin.ext h)
      have : ((parts[i + 1]'hi).head h2).val ≠ 18 := fun h => hbn18 (Fin.ext h)
      have := ((parts[i + 1]'hi).head h2).isLt; omega
    · intro hq2
      have hhd : (parts[i + 1]'hi).head h2 = (6 : Fin 19) := by simp [hq2]
      have hq1n : parts[i]'(by omega) ≠ [(6 : Fin 19), (12 : Fin 19)] := fun h => by have := (List.Nodup.getElem_inj_iff hparts_nd).mp (h.trans hq2.symm); omega
      have han12 : (parts[i]'(by omega)).getLast h1 ≠ (12 : Fin 19) := fun h => (hno612 _ (List.getElem_mem _) hq1n).2 (h ▸ List.getLast_mem h1)
      have han0 : (parts[i]'(by omega)).getLast h1 ≠ (0 : Fin 19) := fun h => L.property.2.2.2.2.1 ⟨j, hj, hg1.trans h, hg2.trans hhd⟩
      rw [hhd, edge5_iff] at he5
      have : ((parts[i]'(by omega)).getLast h1).val ≠ 12 := fun h => han12 (Fin.ext h)
      have : ((parts[i]'(by omega)).getLast h1).val ≠ 0 := fun h => han0 (Fin.ext h)
      have := ((parts[i]'(by omega)).getLast h1).isLt; omega
    · intro hq1 hq2
      have ha12 : (parts[i]'(by omega)).getLast h1 ≠ (12 : Fin 19) := fun h => (hno612 _ (List.getElem_mem _) hq1).2 (h ▸ List.getLast_mem h1)
      have hb6 : (parts[i + 1]'hi).head h2 ≠ (6 : Fin 19) := fun h => (hno612 _ (List.getElem_mem _) hq2).1 (h ▸ List.head_mem h2)
      simp only [cutB1, decide_eq_true_eq, ha12, hb6, or_false] at hcut; exact hcut
  have hF_tv : termValidB1 (Fraw.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail))) := by
    have hhd_nd : ∀ i (hi : i < parts.length), 0 < i → ∀ p : DirPath adjB1, p.verts.map emb17 = parts[i] → sigB1 p.head ≠ 2 := by
      intro i hi hpos p hp_eq; rcases hstep_bip (i - 1) (by omega) with ⟨h1, h2, hA, _, hC⟩
      have hidx : i - 1 + 1 = i := by omega
      have hq2n : parts[i] ≠ [(6 : Fin 19), (12 : Fin 19)] := fun h => by
        rcases List.mem_map.mp (by rw [hp_eq, h]; simp : (6 : Fin 19) ∈ p.verts.map emb17) with ⟨x, _, hx⟩; exact emb17_ne_6 x hx
      have hhd_eq : (parts[i - 1 + 1]'(by omega)).head h2 = emb17 p.head := by
        simpa [hidx, ← hp_eq] using head_map_emb17 p
      by_cases hq1 : parts[i - 1]'(by omega) = [(6 : Fin 19), (12 : Fin 19)]
      · have hlt := hA hq1; rw [hhd_eq] at hlt; exact sigB1_ne2_of_lt6 p.head hlt
      · have hk := hC hq1 (by simpa [hidx] using hq2n); rw [hhd_eq] at hk; exact sigB1_ne2_of_isKUV_r _ p.head hk
    have htl_nd : ∀ i (hi : i + 1 < parts.length), ∀ p : DirPath adjB1, p.verts.map emb17 = parts[i]'(by omega) → sigB1 p.tail ≠ 2 := by
      intro i hi p hp_eq; rcases hstep_bip i hi with ⟨h1, h2, _, hB, hC⟩
      have hq1n : parts[i]'(by omega) ≠ [(6 : Fin 19), (12 : Fin 19)] := fun h => by
        rcases List.mem_map.mp (by rw [hp_eq, h]; simp : (6 : Fin 19) ∈ p.verts.map emb17) with ⟨x, _, hx⟩; exact emb17_ne_6 x hx
      have htl_eq : (parts[i]'(by omega)).getLast h1 = emb17 p.tail := by
        simpa [← hp_eq] using getLast_map_emb17 p
      by_cases hq2 : parts[i + 1]'hi = [(6 : Fin 19), (12 : Fin 19)]
      · have hge := hB hq2; rw [htl_eq] at hge; exact sigB1_ne2_of_ge13 p.tail hge
      · have hk := hC hq1n hq2; rw [htl_eq] at hk; exact sigB1_ne2_of_isKUV_l p.tail _ hk
    have hlen2 : 2 ≤ parts.length := by
      rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 0) with ⟨q0, hq0, h0q0⟩
      have hq0n : q0 ≠ [(6 : Fin 19), (12 : Fin 19)] := fun h => by rw [h] at h0q0; simp at h0q0
      rcases List.getElem_of_mem h612 with ⟨i1, hi1, h1⟩; rcases List.getElem_of_mem hq0 with ⟨i2, hi2, h2⟩
      have : i1 ≠ i2 := fun h => hq0n (h2.symm.trans (h ▸ h1)); omega
    refine ⟨?_, ?_, ?_⟩
    · unfold countHead countPredHead; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => sigB1 p.head = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1).1 with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1).1 with ⟨i2, hi2, he2⟩
      have hi10 : i1 = 0 := by by_contra h; exact hhd_nd i1 hi1 (Nat.pos_of_ne_zero h) p1 he1.symm hp1.2
      have hi20 : i2 = 0 := by by_contra h; exact hhd_nd i2 hi2 (Nat.pos_of_ne_zero h) p2 he2.symm hp2.2
      subst hi10; subst hi20; exact DirPath.ext (List.map_injective_iff.mpr emb17_inj (he1.symm.trans he2))
    · unfold countTail countPredTail; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => sigB1 p.tail = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1).1 with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1).1 with ⟨i2, hi2, he2⟩
      have hi1l : i1 + 1 = parts.length := by by_contra h; exact htl_nd i1 (by omega) p1 he1.symm hp1.2
      have hi2l : i2 + 1 = parts.length := by by_contra h; exact htl_nd i2 (by omega) p2 he2.symm hp2.2
      have hi12 : i1 = i2 := by omega
      exact DirPath.ext (List.map_injective_iff.mpr emb17_inj (he1.symm.trans (by simpa [hi12] using he2)))
    · intro hmem; rw [Multiset.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rcases Prod.mk.inj hpeq with ⟨hph, hpt⟩
      rcases List.getElem_of_mem ((hFraw_iff p).mp hp).1 with ⟨i, hi, hei⟩
      by_cases hi0 : 0 < i
      · exact hhd_nd i hi hi0 p hei.symm hph
      · exact htl_nd i (by omega) p hei.symm hpt
  let F : ValidB1Forest := ⟨Fraw, hF_tv⟩
  let glList : List (Option F.val.paths) := parts.attach.map fun x =>
    if h : x.val = [(6 : Fin 19), (12 : Fin 19)] then none
    else some ⟨liftPath x.val x.property h, by rw [hFraw_iff, hlift_map x.val x.property h]; exact ⟨x.property, h⟩⟩
  have hgl_map : glList.map (partOfOpt F) = parts := by
    simp only [glList, List.map_map]
    conv_rhs => rw [← List.map_id parts, ← List.attach_map_val]
    exact List.map_congr_left fun x _ => by
      simp only [Function.comp_def, id_eq]; split_ifs with h
      · exact h.symm
      · exact hlift_map x.val x.property h
  have hgl_nd : glList.Nodup := List.Nodup.of_map (partOfOpt F) (hgl_map ▸ hparts_nd)
  have hgl_cov : ∀ o : Option F.val.paths, o ∈ glList := fun o => by
    have hm : partOfOpt F o ∈ parts := match o with | none => h612 | some p => ((hFraw_iff p.val).mp p.property).1
    rw [← hgl_map, List.mem_map] at hm; rcases hm with ⟨o', ho', heq⟩; exact (partOfOpt_inj F heq) ▸ ho'
  have hgl_ch : glList.IsChain (fun a b => BipartiteStep (tailB1 F a) (headB1 F b)) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      have hlen : glList.length = parts.length := by simpa using congrArg List.length hgl_map
      have hget : ∀ k (hk : k < glList.length), partOfOpt F (glList[k]'hk) = parts[k]'(by omega) := fun k hk => by
        have h := congrArg (·[k]?) hgl_map
        rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      rcases hstep_bip i (by omega) with ⟨h1, h2, hA, hB, hC⟩
      have hgi := hget i (by omega)
      have hgi1 := hget (i + 1) hi
      cases ha : glList[i]'(by omega) with
      | none => cases hb : glList[i + 1]'hi with
        | none => have := (List.Nodup.getElem_inj_iff hgl_nd).mp (ha.trans hb.symm); omega
        | some pb =>
          have hlt := hA (by rw [← hgi, ha]; rfl)
          have hhd : (parts[i + 1]'(by omega)).head h2 = emb17 pb.val.head := by
            simpa [← hgi1, hb, partOfOpt] using head_map_emb17 pb.val
          rw [hhd] at hlt; right; exact ⟨rfl, endType17_U_of_lt6 pb.val.head hlt⟩
      | some pa => cases hb : glList[i + 1]'hi with
        | none =>
          have hge := hB (by rw [← hgi1, hb]; rfl)
          have htl : (parts[i]'(by omega)).getLast h1 = emb17 pa.val.tail := by
            simpa [← hgi, ha, partOfOpt] using getLast_map_emb17 pa.val
          rw [htl] at hge; right; exact ⟨endType17_V_of_ge13 pa.val.tail hge, rfl⟩
        | some pb =>
          have hk := hC (by rw [← hgi, ha]; exact ((hFraw_iff pa.val).mp pa.property).2)
            (by rw [← hgi1, hb]; exact ((hFraw_iff pb.val).mp pb.property).2)
          have htl : (parts[i]'(by omega)).getLast h1 = emb17 pa.val.tail := by
            simpa [← hgi, ha, partOfOpt] using getLast_map_emb17 pa.val
          have hhd : (parts[i + 1]'(by omega)).head h2 = emb17 pb.val.head := by
            simpa [← hgi1, hb, partOfOpt] using head_map_emb17 pb.val
          rw [htl, hhd] at hk; exact (bip_of_isKUV19 pa.val.tail pb.val.head).mp hk
  exact ⟨⟨F, ⟨glList, hgl_nd, hgl_cov, hgl_ch⟩⟩, hgl_map, hFraw_iff⟩

noncomputable def h2ToSigma (L : H2List) : Σ F : ValidB1Forest, GluingList (headB1 F) (tailB1 F) :=
  (h2ToSigmaSpec L).val

theorem h2_step_prop (F : ValidB1Forest) (a b : Option F.val.paths) (hne : a ≠ b)
    (hbip : BipartiteStep (tailB1 F a) (headB1 F b)) :
    let u := (partOfOpt F a).getLast (partOfOpt_ne_nil F a)
    let v := (partOfOpt F b).head (partOfOpt_ne_nil F b)
    Edge5 u v ∧ cutB1 u v = true ∧ ¬ (u = 0 ∧ v = 6) ∧ ¬ (u = 12 ∧ v = 18) := by
  cases a with
  | none => cases b with
    | none => exact absurd rfl hne
    | some pb =>
      have hbu : endType17 pb.val.head = .U := by rcases hbip with ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; exact h]
      have ⟨he5, hne18⟩ := edge_12_of_U pb.val.head hbu
      have hhd : (partOfOpt F (some pb)).head (partOfOpt_ne_nil F (some pb)) = emb17 pb.val.head :=
        head_map_emb17 pb.val
      have hgl : (partOfOpt F none).getLast (partOfOpt_ne_nil F none) = (12 : Fin 19) := rfl
      dsimp only; rw [hgl, hhd]
      exact ⟨he5, by simp [cutB1], fun ⟨h1, _⟩ => absurd h1 (by decide), fun ⟨_, h2⟩ => hne18 h2⟩
  | some pa => cases b with
    | none =>
      have hav : endType17 pa.val.tail = .V := by rcases hbip with ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; exact h]
      have ⟨he5, hne0⟩ := edge_6_of_V pa.val.tail hav
      have htl : (partOfOpt F (some pa)).getLast (partOfOpt_ne_nil F (some pa)) = emb17 pa.val.tail :=
        getLast_map_emb17 pa.val
      have hhd : (partOfOpt F none).head (partOfOpt_ne_nil F none) = (6 : Fin 19) := rfl
      dsimp only; rw [htl, hhd]
      exact ⟨he5, by simp [cutB1], fun ⟨h1, _⟩ => hne0 h1, fun ⟨_, h2⟩ => absurd h2 (by decide)⟩
    | some pb =>
      have htl : (partOfOpt F (some pa)).getLast (partOfOpt_ne_nil F (some pa)) = emb17 pa.val.tail :=
        getLast_map_emb17 pa.val
      have hhd : (partOfOpt F (some pb)).head (partOfOpt_ne_nil F (some pb)) = emb17 pb.val.head :=
        head_map_emb17 pb.val
      have hk : IsKUV19 (emb17 pa.val.tail) (emb17 pb.val.head) :=
        (bip_of_isKUV19 pa.val.tail pb.val.head).mpr hbip
      dsimp only; rw [htl, hhd]
      exact ⟨edge5_of_isKUV19 _ _ hk, by simp [cutB1, hk],
        fun ⟨_, h⟩ => emb17_ne_6 _ h, fun ⟨h, _⟩ => emb17_ne_12 _ h⟩

noncomputable def h2OfSigma : (Σ F : ValidB1Forest, GluingList (headB1 F) (tailB1 F)) → H2List
  | ⟨F, g⟩ =>
    let parts := g.val.map (partOfOpt F)
    have hflat_nd : parts.flatten.Nodup := List.nodup_flatten.mpr
      ⟨fun q hq => by rcases List.mem_map.mp hq with ⟨o, _, rfl⟩; cases o with | none => simp only [partOfOpt]; decide | some p => exact p.val.nodup.map emb17_inj,
       List.pairwise_iff_getElem.mpr fun i j hi hj hlt => by
         have hneo : g.val[i]'(by simpa [parts] using hi) ≠ g.val[j]'(by simpa [parts] using hj) := fun h => by
           have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
         simp only [parts, List.getElem_map]
         cases ho1 : g.val[i]'(by simpa [parts] using hi) with
         | none => cases ho2 : g.val[j]'(by simpa [parts] using hj) with
           | none => exact absurd (ho1.trans ho2.symm) hneo
           | some pb => intro x hx1 hx2; rcases List.mem_map.mp hx2 with ⟨y, _, rfl⟩
                        simp only [partOfOpt, List.mem_cons, List.not_mem_nil, or_false] at hx1
                        rcases hx1 with h6 | h12 <;> [exact emb17_ne_6 y h6; exact emb17_ne_12 y h12]
         | some pa => cases ho2 : g.val[j]'(by simpa [parts] using hj) with
           | none => intro x hx1 hx2; rcases List.mem_map.mp hx1 with ⟨y, _, rfl⟩
                     simp only [partOfOpt, List.mem_cons, List.not_mem_nil, or_false] at hx2
                     rcases hx2 with h6 | h12 <;> [exact emb17_ne_6 y h6; exact emb17_ne_12 y h12]
           | some pb =>
             have hnep : pa.val ≠ pb.val := fun h => hneo (by rw [ho1, ho2]; congr 1; exact Subtype.ext h)
             intro x hx1 hx2; rcases List.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩; rcases List.mem_map.mp hx2 with ⟨y2, hy2, heq⟩
             exact F.val.pairwise_disjoint pa.val pa.property pb.val pb.property hnep hy1 (emb17_inj heq ▸ hy2)⟩
    have hflat_cov : ∀ v : Fin 19, v ∈ parts.flatten := fun v => by
      by_cases h6 : v = (6 : Fin 19)
      · subst h6; exact List.mem_flatten.mpr ⟨[(6 : Fin 19), (12 : Fin 19)], List.mem_map.mpr ⟨none, g.property.2.1 none, rfl⟩, by simp⟩
      · by_cases h12 : v = (12 : Fin 19)
        · subst h12; exact List.mem_flatten.mpr ⟨[(6 : Fin 19), (12 : Fin 19)], List.mem_map.mpr ⟨none, g.property.2.1 none, rfl⟩, by simp⟩
        · rcases F.val.cover (unemb17 v) (Finset.mem_univ _) with ⟨p, hp, hvp⟩
          exact List.mem_flatten.mpr ⟨p.verts.map emb17, List.mem_map.mpr ⟨some ⟨p, hp⟩, g.property.2.1 _, rfl⟩,
            List.mem_map.mpr ⟨unemb17 v, hvp, emb17_unemb17 h6 h12⟩⟩
    have hflat_ch : parts.flatten.IsChain Edge5 := flatten_isChain parts
      (fun q hq => by rcases List.mem_map.mp hq with ⟨o, _, rfl⟩; exact partOfOpt_ne_nil F o)
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨o, _, rfl⟩
        cases o with
        | none => simp [partOfOpt, edge5_iff]
        | some p =>
          refine List.isChain_iff_getElem.mpr fun i hi => ?_
          simp only [partOfOpt, List.length_map] at hi; simp only [partOfOpt, List.getElem_map]
          exact (List.isChain_iff_getElem.mp p.val.chain i hi).1)
      (List.isChain_iff_getElem.mpr fun i hi => by
        simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
        have hne : g.val[i]'(by omega) ≠ g.val[i + 1]'hi := fun h => by
          have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
        exact ⟨partOfOpt_ne_nil F _, partOfOpt_ne_nil F _,
          (h2_step_prop F _ _ hne (List.isChain_iff_getElem.mp g.property.2.2 i hi)).1⟩)
    have hno_bad : ∀ a b : Fin 19, ((a = 0 ∧ b = 6) ∨ (a = 12 ∧ b = 18)) → ¬ HasEdge19 a b parts.flatten := fun a b hbad => by
      have haux : ∀ (l : List (Option F.val.paths)), l.Nodup →
          l.IsChain (fun x y => BipartiteStep (tailB1 F x) (headB1 F y)) →
          ¬ HasEdge19 a b (l.map (partOfOpt F)).flatten := by
        intro l hnd hl; induction l with
        | nil => rintro ⟨j, hj, _⟩; simp at hj
        | cons x xs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
          cases xs with
          | nil =>
            rintro ⟨j, hj, hga, hgb⟩
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hj hga hgb
            cases x with
            | none => have hj0 : j = 0 := by simp [partOfOpt] at hj; omega
                      subst hj0; simp [partOfOpt] at hga hgb; rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hga
            | some p => simp only [partOfOpt, List.length_map] at hj; simp only [partOfOpt, List.getElem_map] at hga hgb
                        rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact emb17_ne_6 _ hgb; exact emb17_ne_12 _ hga]
          | cons y ys =>
            have hne_xy : x ≠ y := fun h => hx_not (h ▸ List.mem_cons_self)
            rcases List.isChain_cons_cons.mp hl with ⟨hxy, htail⟩
            rintro ⟨j, hj, hga, hgb⟩; simp only [List.map_cons, List.flatten_cons] at hj hga hgb
            let px := partOfOpt F x
            by_cases hj1 : j + 1 < px.length
            · have hga' : px[j]'(by omega) = a := by simpa [px, List.getElem_append_left (by omega : j < px.length)] using hga
              have hgb' : px[j + 1]'hj1 = b := by simpa [px, List.getElem_append_left hj1] using hgb
              cases x with
              | none => have hj0 : j = 0 := by simp [px, partOfOpt] at hj1; omega
                        subst hj0; simp [px, partOfOpt] at hga' hgb'; rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hga'
              | some p => simp only [px, partOfOpt, List.length_map] at hj1; simp only [px, partOfOpt, List.getElem_map] at hga' hgb'
                          rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact emb17_ne_6 _ hgb'; exact emb17_ne_12 _ hga']
            · by_cases hj2 : j < px.length
              · have hga1 : px[j]'hj2 = a := by simpa [px, List.getElem_append_left hj2] using hga
                have hj_eq : j = px.length - 1 := by omega
                have hga' : px.getLast (partOfOpt_ne_nil F x) = a := by
                  rw [List.getLast_eq_getElem]; simpa [hj_eq] using hga1
                have hgb' : (partOfOpt F y).head (partOfOpt_ne_nil F y) = b := by
                  rw [List.head_eq_getElem_zero]
                  simpa [px, List.getElem_append_right (show px.length ≤ j + 1 by omega), show j + 1 - px.length = 0 by omega,
                    List.getElem_append_left (List.length_pos_of_ne_nil (partOfOpt_ne_nil F y))] using hgb
                rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (h2_step_prop F x y hne_xy hxy).2.2.1 ⟨hga', hgb'⟩
                · exact (h2_step_prop F x y hne_xy hxy).2.2.2 ⟨hga', hgb'⟩
              · exact ih hxs_nd htail ⟨j - px.length, by simp only [px, List.map_cons, List.flatten_cons, List.length_append] at hj hj2 ⊢; omega,
                  by simpa [px, List.getElem_append_right (by omega : px.length ≤ j)] using hga,
                  by simpa [px, List.getElem_append_right (by omega : px.length ≤ j + 1), show j + 1 - px.length = j - px.length + 1 by omega] using hgb⟩
      exact haux g.val g.property.1 g.property.2.2
    ⟨parts.flatten, hflat_nd, hflat_cov, hflat_ch,
      hasEdge19_of_mem_flatten (List.mem_map.mpr ⟨none, g.property.2.1 none, rfl⟩) ⟨0, by simp [partOfOpt], rfl, rfl⟩,
      hno_bad 0 6 (Or.inl ⟨rfl, rfl⟩), hno_bad 12 18 (Or.inr ⟨rfl, rfl⟩)⟩

theorem h2_left_inv (L : H2List) : h2OfSigma (h2ToSigma L) = L := by
  apply Subtype.ext; unfold h2ToSigma
  change ((h2ToSigmaSpec L).val.2.val.map (partOfOpt (h2ToSigmaSpec L).val.1)).flatten = L.val
  rw [(h2ToSigmaSpec L).property.1, cutList_flatten]

theorem h2_right_inv (x : Σ F : ValidB1Forest, GluingList (headB1 F) (tailB1 F)) :
    h2ToSigma (h2OfSigma x) = x := by
  rcases x with ⟨F, g⟩
  let parts := g.val.map (partOfOpt F)
  have hval : (h2OfSigma ⟨F, g⟩).val = parts.flatten := rfl
  have hcut : cutList cutB1 (h2OfSigma ⟨F, g⟩).val = parts := by
    rw [hval]
    refine cutList_flatten_eq cutB1 parts
      (fun q hq => by rcases List.mem_map.mp hq with ⟨o, _, rfl⟩; exact partOfOpt_ne_nil F o)
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨o, _, rfl⟩
        cases o with
        | none => simp only [partOfOpt, List.isChain_cons_cons, List.isChain_singleton, and_true]; decide
        | some p =>
          refine List.isChain_iff_getElem.mpr fun i hi => ?_
          simp only [partOfOpt, List.length_map] at hi; simp only [partOfOpt, List.getElem_map]
          simp [cutB1, (List.isChain_iff_getElem.mp p.val.chain i hi).2, emb17_ne_6, emb17_ne_12])
      (List.isChain_iff_getElem.mpr fun i hi => by
        simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
        have hne : g.val[i]'(by omega) ≠ g.val[i + 1]'hi := fun h => by
          have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
        exact ⟨partOfOpt_ne_nil F _, partOfOpt_ne_nil F _,
          (h2_step_prop F _ _ hne (List.isChain_iff_getElem.mp g.property.2.2 i hi)).2.1⟩)
  have hF_eq : (h2ToSigma (h2OfSigma ⟨F, g⟩)).1 = F := by
    apply Subtype.ext; apply LinearForest.ext; ext p
    unfold h2ToSigma
    rw [(h2ToSigmaSpec (h2OfSigma ⟨F, g⟩)).property.2 p, hcut]
    constructor
    · rintro ⟨hm, hne612⟩
      rcases List.mem_map.mp hm with ⟨o, _, hoeq⟩
      cases o with
      | none => exact absurd hoeq.symm hne612
      | some pb =>
        have hpeq : p = pb.val := DirPath.ext (List.map_injective_iff.mpr emb17_inj hoeq.symm)
        exact hpeq ▸ pb.property
    · intro hp
      refine ⟨List.mem_map.mpr ⟨some ⟨p, hp⟩, g.property.2.1 _, rfl⟩, fun h => ?_⟩
      rcases List.mem_map.mp (by rw [h]; simp : (6 : Fin 19) ∈ p.verts.map emb17) with ⟨y, _, hy⟩
      exact emb17_ne_6 y hy
  have hcast : ∀ (F1 F2 : ValidB1Forest) (hF : F1 = F2) (g1 : GluingList (headB1 F1) (tailB1 F1))
      (g2 : GluingList (headB1 F2) (tailB1 F2)),
      g1.val.map (partOfOpt F1) = g2.val.map (partOfOpt F2) → HEq g1 g2 := fun F1 F2 hF => by
    subst hF; intro g1 g2 hm
    exact heq_of_eq (Subtype.ext (List.map_injective_iff.mpr (partOfOpt_inj F1) hm))
  exact Sigma.ext hF_eq (hcast _ F hF_eq (h2ToSigma (h2OfSigma ⟨F, g⟩)).2 g
    ((h2ToSigmaSpec (h2OfSigma ⟨F, g⟩)).property.1.trans hcut))

noncomputable def h2ListEquivSigma : H2List ≃ Σ F : ValidB1Forest, GluingList (headB1 F) (tailB1 F) :=
  ⟨h2ToSigma, h2OfSigma, h2_left_inv, h2_right_inv⟩

theorem sigOf_headB1_tailB1 (F : ValidB1Forest) :
    sigOf (headB1 F) (tailB1 F) = multisetToState8 1 (F.val.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail))) := by
  have hcp : ∀ h t : EndType,
      countPair (headB1 F) (tailB1 F) h t = (if h = .U ∧ t = .V then 1 else 0) +
        (F.val.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail))).count (fin3OfEndType h, fin3OfEndType t) := by
    intro h t; unfold countPair
    have hunion : (Finset.univ : Finset (Option F.val.paths)) =
        insert none (Finset.univ.map ⟨Option.some, Option.some_injective _⟩) := by ext o; cases o <;> simp
    have hopt : (Finset.univ.filter (fun o : Option F.val.paths => headB1 F o = h ∧ tailB1 F o = t)).card =
        (if h = .U ∧ t = .V then 1 else 0) +
        (Finset.univ.filter (fun p : F.val.paths => endType17 p.val.head = h ∧ endType17 p.val.tail = t)).card := by
      rw [hunion, Finset.filter_insert]
      have hnot : none ∉ (Finset.univ.map ⟨Option.some, Option.some_injective _⟩).filter (fun o => headB1 F o = h ∧ tailB1 F o = t) := by simp
      have hcm : ((Finset.univ.map ⟨Option.some, Option.some_injective _⟩).filter (fun o => headB1 F o = h ∧ tailB1 F o = t)).card =
          (Finset.univ.filter (fun p : F.val.paths => endType17 p.val.head = h ∧ endType17 p.val.tail = t)).card := by
        rw [Finset.filter_map, Finset.card_map]; rfl
      have hnone : (headB1 F none = h ∧ tailB1 F none = t) ↔ (h = .U ∧ t = .V) := by unfold headB1 tailB1; tauto
      by_cases h0 : h = .U ∧ t = .V
      · have _ := hnone.mpr h0
        split_ifs
        rw [Finset.card_insert_of_notMem hnot, hcm, Nat.add_comm]
      · have _ := mt hnone.mp h0
        split_ifs
        rw [Nat.zero_add, hcm]
    rw [hopt]; congr 1
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun p : F.val.paths => endType17 p.val.head = h ∧ endType17 p.val.tail = t)).card =
      (F.val.paths.filter (fun p => (fin3OfEndType h, fin3OfEndType t) = (sigB1 p.head, sigB1 p.tail))).card
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, endType17_eq] at hp ⊢
      exact ⟨p.property, Prod.ext ((endTypeOfFin3_eq_iff _ _).mp hp.1) ((endTypeOfFin3_eq_iff _ _).mp hp.2)⟩
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨⟨p, hp.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, endType17_eq]
      rcases Prod.mk.inj hp.2 with ⟨hh, ht⟩
      exact ⟨(endTypeOfFin3_eq_iff _ _).mpr hh, (endTypeOfFin3_eq_iff _ _).mpr ht⟩
  apply State8.ext <;>
    simp only [sigOf, multisetToState8, hcp, fin3OfEndType, reduceCtorEq, and_true, and_false, ↓reduceIte, Nat.zero_add]
  exact Nat.add_comm _ _

theorem multisetToState8_su_sv_le (extraUV : ℕ) (M : Multiset (Fin 3 × Fin 3)) :
    (multisetToState8 extraUV M).su + (multisetToState8 extraUV M).sv ≤ countHead (2 : Fin 3) M := by
  induction M using Multiset.induction_on with
  | empty => simp [multisetToState8, countHead, countPredHead]
  | cons a s ih =>
    rcases a with ⟨h, t⟩
    dsimp only [multisetToState8] at ih ⊢
    unfold countHead countPredHead at ih ⊢
    dsimp only at ih ⊢
    fin_cases h <;> fin_cases t <;> simp <;> omega

theorem multisetToState8_ut_vt_le (extraUV : ℕ) (M : Multiset (Fin 3 × Fin 3)) :
    (multisetToState8 extraUV M).ut + (multisetToState8 extraUV M).vt ≤ countTail (2 : Fin 3) M := by
  induction M using Multiset.induction_on with
  | empty => simp [multisetToState8, countTail, countPredTail]
  | cons a s ih =>
    rcases a with ⟨h, t⟩
    dsimp only [multisetToState8] at ih ⊢
    unfold countTail countPredTail at ih ⊢
    dsimp only at ih ⊢
    fin_cases h <;> fin_cases t <;> simp <;> omega

theorem h2_card_eq_prunedDP :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    ∑ M ∈ (prunedDP schedB1 keepB1 17).support,
      prunedDP schedB1 keepB1 17 M * closeKUV (multisetToState8 1 M) := by
  classical
  have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card = Fintype.card H2Perm :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr h2PermEquivList, Fintype.card_congr h2ListEquivSigma, Fintype.card_sigma]
  have hgl_card : ∀ F : ValidB1Forest,
      Fintype.card (GluingList (headB1 F) (tailB1 F)) =
        closeKUV (multisetToState8 1 (F.val.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail)))) := fun F => by
    rw [← sigOf_headB1_tailB1 F]
    refine card_gluingList_eq_closeKUV (headB1 F) (tailB1 F) (by simp) ?_ ?_ ?_
    · intro o ⟨hh, ht⟩; cases o with
      | none => cases hh
      | some p =>
        apply F.property.2.2; rw [Multiset.mem_map]
        refine ⟨p.val, p.property, Prod.ext ?_ ?_⟩
        · dsimp only [headB1] at hh; rw [endType17_eq] at hh; exact ((endTypeOfFin3_eq_iff _ .dead).mp hh).symm
        · dsimp only [tailB1] at ht; rw [endType17_eq] at ht; exact ((endTypeOfFin3_eq_iff _ .dead).mp ht).symm
    · rw [sigOf_headB1_tailB1 F]; exact le_trans (multisetToState8_su_sv_le 1 _) F.property.1
    · rw [sigOf_headB1_tailB1 F]; exact le_trans (multisetToState8_ut_vt_le 1 _) F.property.2.1
  simp_rw [hgl_card]
  let proj : ValidB1Forest → Multiset (Fin 3 × Fin 3) := fun F => F.val.paths.val.map (fun p => (sigB1 p.head, sigB1 p.tail))
  let S_all : Finset (Multiset (Fin 3 × Fin 3)) := (prunedDP schedB1 keepB1 17).support ∪ Finset.univ.image proj
  have hfib : (∑ F : ValidB1Forest, closeKUV (multisetToState8 1 (proj F))) =
      ∑ M ∈ S_all, (Finset.univ.filter (fun F : ValidB1Forest => proj F = M)).card * closeKUV (multisetToState8 1 M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun F _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ F)))]
    exact Finset.sum_congr rfl fun M _ => by
      rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hcnt : ∀ M ∈ S_all, (Finset.univ.filter (fun F : ValidB1Forest => proj F = M)).card = prunedDP schedB1 keepB1 17 M := fun M _ => by
    by_cases hval : termValidB1 M
    · rw [prunedDP_terminal_eq_forestCount schedB1 termValidB1 keepB1 keepB1_of_canReach M hval]
      unfold forestCount; rw [← Fintype.card_subtype]
      let eCast := LinearForest.cast (adj := adjB1) (prefixSet_full orderB1)
      exact Fintype.card_congr
        { toFun := fun ⟨F, hF⟩ => ⟨eCast.symm F.val, by simpa [forestProj, schedB1, proj, eCast, LinearForest.cast] using hF⟩
          invFun := fun ⟨F, hF⟩ => ⟨⟨eCast F, by
            have hF' : Multiset.map (fun p => (sigB1 p.head, sigB1 p.tail)) (eCast F).paths.val = M := by
              simpa [forestProj, schedB1, eCast, LinearForest.cast] using hF
            rw [hF']; exact hval⟩,
            by simpa [forestProj, schedB1, proj, eCast, LinearForest.cast] using hF⟩
          left_inv := fun ⟨F, _⟩ => Subtype.ext (Subtype.ext (eCast.apply_symm_apply F.val))
          right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }
    · have h0 : prunedDP schedB1 keepB1 17 M = 0 := by
        unfold prunedDP; rw [filterDist_apply]; have hk : keepB1 17 M = false := by simp [keepB1, termValidB1] at hval ⊢; exact hval
        simp [hk]
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro F _ hF; exact hval (hF ▸ F.property)
  rw [Finset.sum_congr rfl fun M hM => by rw [hcnt M hM]]
  exact (Finset.sum_subset Finset.subset_union_left fun M _ hnot => by rw [Finsupp.notMem_support_iff.mp hnot, Nat.zero_mul]).symm

theorem u0_T0 : T0.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u0 : T0.checkAll (fun k _ => SafeUC9 k) = true := u0_T0

theorem u2_T2 : T2.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u2 : T2.checkAll (fun k _ => SafeUC9 k) = true := u2_T2

theorem u4_T4 : T4.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u4 : T4.checkAll (fun k _ => SafeUC9 k) = true := u4_T4

theorem u6_T6 : T6.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u6 : T6.checkAll (fun k _ => SafeUC9 k) = true := u6_T6

theorem u8_T8L : T8L.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u8_T8R : T8R.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u8_T8 : T8.checkAll (fun k _ => SafeUC9 k) = true :=
  BST.checkAll_node (by decide +kernel) u8_T8L u8_T8R
theorem u8 : T8.checkAll (fun k _ => SafeUC9 k) = true := u8_T8

theorem h2_eval_T11 : T11.sumMap (fun k w => w * closeKUV (key9ToState8 1 k)) = 90873209856 := by decide +kernel
theorem h2_eval : T11.sumMap (fun k w => w * closeKUV (key9ToState8 1 k)) = 90873209856 := h2_eval_T11


theorem h2_inv_0 : Inv9 (prunedDP schedB1 keepB1 1) T0.keys T0.get := by
  have h0 : Inv9 (prunedDP schedB1 keepB1 0) ({0} : Finset ℕ) (fun k => if k = 0 then 1 else 0) := by
    refine ⟨fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; decide,
      fun k hk => by simp only [Finset.mem_singleton] at hk; simp [hk], ?_, fun M ⟨_, hp⟩ => by
        unfold prunedDP; rw [filterDist_apply, Finsupp.single_apply]
        have hM0 : (0 : Multiset (Fin 3 × Fin 3)) ≠ M := fun h => by subst h; simp at hp
        simp [hM0]⟩
    intro k hk; unfold prunedDP; rw [filterDist_apply, Finsupp.single_apply]
    have hk0 : keepB1 0 0 = true := by decide
    by_cases hkeq : k = 0
    · subst hkeq; simp [ofKey9, hk0]
    · have hne : (0 : Multiset (Fin 3 × Fin 3)) ≠ ofKey9 k := fun h => hkeq (ofKey9_inj hk (by omega) (by simpa [ofKey9] using h.symm))
      simp [hkeq, hne]
  have h1 := inv9_stepU h0 (fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; decide) (keepB1 1)
    (fun M hM => by
      have hM0 : M = 0 := by
        by_contra hne; apply hM; unfold prunedDP; rw [filterDist_apply, Finsupp.single_apply]; simp [Ne.symm hne]
      subst hM0; decide)
  have hstep : prunedDP schedB1 keepB1 1 = filterDist (keepB1 1) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 0)) := rfl
  rw [hstep]
  have hkeys : T0.keys = ({0} : Finset ℕ).image (· + 1) := by decide
  have hget : T0.get = (fun q => if q % 8 != 0 then (if q - 1 = 0 then 1 else 0) else 0) := by
    funext q; rw [BST.get_eq]; unfold T0; rw [BST.getAux_f]
    cases q with | zero => rfl | succ m => cases m with | zero => rfl | succ n => simp
  rw [hkeys, hget]; exact h1

theorem h2_keepU_pres {s : ℕ} (hs : s < 17) (hnotV : canConsumeB1 s = false)
    (d : Multiset (Fin 3 × Fin 3) →₀ ℕ) (hsupp : ∀ M, d M ≠ 0 → keepB1 s M = true) :
    ∀ M, d M ≠ 0 → keepB1 (s + 1) ((0, 0) ::ₘ M) = true := fun M hM => by
  have h1 := hsupp M hM
  have hs1 : s + 1 < 17 := by
    by_contra hge
    have hs16 : s = 16 := by omega
    subst hs16; simp [canConsumeB1] at hnotV
  have hrem : remFlagCount canConsumeB1 17 s = remFlagCount canConsumeB1 17 (s + 1) := by rw [remFlagCount_step canConsumeB1 hs, hnotV]; simp
  have hch : countHead (2 : Fin 3) ((0, 0) ::ₘ M) = countHead (2 : Fin 3) M := by unfold countHead countPredHead; rw [Multiset.filter_cons]; simp
  have hct : countTail (2 : Fin 3) ((0, 0) ::ₘ M) = countTail (2 : Fin 3) M := by unfold countTail countPredTail; rw [Multiset.filter_cons]; simp
  unfold keepB1 at h1 ⊢; simp only [hs, hs1, ↓reduceIte, decide_eq_true_eq, hch, hct, ← hrem] at h1 ⊢; exact h1


theorem h2_inv_1 : Inv9 (prunedDP schedB1 keepB1 3) T1.keys T1.get := by
  have hrem : remFlagCount canConsumeB1 17 3 = 6 := by decide
  have hkeq : keepB1 3 = fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7) := by
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 3 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7))
        (stepDist infoC infoC 2 2 (filterDist (keepB1 2) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 1)))) := by
    change filterDist (keepB1 3) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h2_inv_0 u0 7 (keepB1 2)
    (h2_keepU_pres (s := 1) (by decide) (by decide) _ (fun M hM => by
      cases hb : keepB1 1 M with
      | true => rfl
      | false => exfalso; apply hM; unfold prunedDP; rw [filterDist_apply, hb]; rfl))
    T1 (by rw [s0]) s1 p0 m0


theorem h2_inv_2 : Inv9 (prunedDP schedB1 keepB1 4) T2.keys T2.get := by
  have hkeq : keepB1 4 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    have hrem : remFlagCount canConsumeB1 17 4 = 5 := by decide
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 4 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 3)) := by
    change filterDist (keepB1 4) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_1 false 6 T2 (by rw [s1]) s2 p1 m1


theorem h2_inv_3 : Inv9 (prunedDP schedB1 keepB1 6) T3.keys T3.get := by
  have hrem : remFlagCount canConsumeB1 17 6 = 5 := by decide
  have hkeq : keepB1 6 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 6 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoC infoC 2 2 (filterDist (keepB1 5) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 4)))) := by
    change filterDist (keepB1 6) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h2_inv_2 u2 6 (keepB1 5)
    (h2_keepU_pres (s := 4) (by decide) (by decide) _ (fun M hM => by
      cases hb : keepB1 4 M with
      | true => rfl
      | false => exfalso; apply hM; unfold prunedDP; rw [filterDist_apply, hb]; rfl))
    T3 (by rw [s2]) s3 p2 m2


theorem h2_inv_4 : Inv9 (prunedDP schedB1 keepB1 7) T4.keys T4.get := by
  have hkeq : keepB1 7 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    have hrem : remFlagCount canConsumeB1 17 7 = 4 := by decide
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 7 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 6)) := by
    change filterDist (keepB1 7) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_3 false 5 T4 (by rw [s3]) s4 p3 m3


theorem h2_inv_5 : Inv9 (prunedDP schedB1 keepB1 9) T5.keys T5.get := by
  have hrem : remFlagCount canConsumeB1 17 9 = 4 := by decide
  have hkeq : keepB1 9 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 9 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoC infoC 2 2 (filterDist (keepB1 8) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 7)))) := by
    change filterDist (keepB1 9) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h2_inv_4 u4 5 (keepB1 8)
    (h2_keepU_pres (s := 7) (by decide) (by decide) _ (fun M hM => by
      cases hb : keepB1 7 M with
      | true => rfl
      | false => exfalso; apply hM; unfold prunedDP; rw [filterDist_apply, hb]; rfl))
    T5 (by rw [s4]) s5 p4 m4


theorem h2_inv_6 : Inv9 (prunedDP schedB1 keepB1 10) T6.keys T6.get := by
  have hkeq : keepB1 10 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    have hrem : remFlagCount canConsumeB1 17 10 = 3 := by decide
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 10 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 9)) := by
    change filterDist (keepB1 10) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_5 false 4 T6 (by rw [s5]) s6 p5 m5


theorem h2_inv_7 : Inv9 (prunedDP schedB1 keepB1 12) T7.keys T7.get := by
  have hrem : remFlagCount canConsumeB1 17 12 = 3 := by decide
  have hkeq : keepB1 12 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 12 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoC infoC 2 2 (filterDist (keepB1 11) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 10)))) := by
    change filterDist (keepB1 12) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h2_inv_6 u6 4 (keepB1 11)
    (h2_keepU_pres (s := 10) (by decide) (by decide) _ (fun M hM => by
      cases hb : keepB1 10 M with
      | true => rfl
      | false => exfalso; apply hM; unfold prunedDP; rw [filterDist_apply, hb]; rfl))
    T7 (by rw [s6]) s7 p6 m6


theorem h2_inv_8 : Inv9 (prunedDP schedB1 keepB1 13) T8.keys T8.get := by
  have hkeq : keepB1 13 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    have hrem : remFlagCount canConsumeB1 17 13 = 2 := by decide
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 13 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 12)) := by
    change filterDist (keepB1 13) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_7 false 3 T8 (by rw [s7]) s8 p7 m7


theorem h2_inv_9 : Inv9 (prunedDP schedB1 keepB1 15) T9.keys T9.get := by
  have hrem : remFlagCount canConsumeB1 17 15 = 2 := by decide
  have hkeq : keepB1 15 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 15 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoC infoC 2 2 (filterDist (keepB1 14) (stepDist infoU infoU 0 0 (prunedDP schedB1 keepB1 13)))) := by
    change filterDist (keepB1 15) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h2_inv_8 u8 3 (keepB1 14)
    (h2_keepU_pres (s := 13) (by decide) (by decide) _ (fun M hM => by
      cases hb : keepB1 13 M with
      | true => rfl
      | false => exfalso; apply hM; unfold prunedDP; rw [filterDist_apply, hb]; rfl))
    T9 (by rw [s8]) s9 p8 m8


theorem h2_inv_10 : Inv9 (prunedDP schedB1 keepB1 16) T10.keys T10.get := by
  have hkeq : keepB1 16 = fun M => decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2) := by
    have hrem : remFlagCount canConsumeB1 17 16 = 1 := by decide
    funext M; unfold keepB1; simp [hrem]
  have hstep : prunedDP schedB1 keepB1 16 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 15)) := by
    change filterDist (keepB1 16) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_9 false 2 T10 (by rw [s9]) s10 p9 m9


theorem h2_inv_11 : Inv9 (prunedDP schedB1 keepB1 17) T11.keys T11.get := by
  have hkeq : keepB1 17 = fun M => decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M) := by
    funext M; unfold keepB1; simp
  have hstep : prunedDP schedB1 keepB1 17 =
      filterDist (fun M => if true then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1))
        (stepDist infoV infoV 1 1 (prunedDP schedB1 keepB1 16)) := by
    change filterDist (keepB1 17) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h2_inv_10 true 1 T11 (by rw [s10]) s11 p10 m10


theorem h2_main : OMA.R_oeis_a179967_R1_H3_R1.H2 := by
  unfold OMA.R_oeis_a179967_R1_H3_R1.H2
  rw [h2_card_eq_prunedDP, inv9_weighted_sum_closeKUV h2_inv_11 (by rw [s11]) 1]
  exact h2_eval


end A179967N5H2

theorem A179967N5H2.h3_r1_h2 : OMA.R_oeis_a179967_R1_H3_R1.H2 :=
  A179967N5H2.h2_main
