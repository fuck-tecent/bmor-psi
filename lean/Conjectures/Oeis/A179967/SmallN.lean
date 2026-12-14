import Conjectures.Oeis.A179967.PrefixDP2
import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.SmallN0to3Chk
import Conjectures.Oeis.A179967.SmallN4Chk1
import Conjectures.Oeis.A179967.SmallN4Chk2
import Conjectures.Oeis.A179967.SmallN4Chk3

noncomputable section

namespace A179967TreeDP4

open A179967PrefixDP
open A179967SmallNKernel
open A179967SmallN0to3
open A179967SmallN4



/-! ## Fast Delay-Signature Schedule and Chunked Zero-Typeclass Balanced-Tree RLE Verifier -/

noncomputable def delaySig (n s : ℕ) (u : A179967Paths.Vertex n) : ℕ :=
  if s < 2 * n + 9 ∧ u.val + n + 1 < 2 * n + 9 then
    if u.val + n + 1 ≤ s then 1 else u.val + n + 1 - s + 1
  else 0

noncomputable def delayStepInfo (m s : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | 1 => (true, if Nat.beq (s + 1) m then 0 else 1)
  | k + 2 => (false, k + 1)

noncomputable def delayNoEarlierNbr (n s : ℕ) : Bool :=
  Nat.ble s n

noncomputable def delaySigSchedule (n : ℕ) :
    SigSchedule (A179967Paths.Edge n) (Equiv.refl (A179967Paths.Vertex n)) ℕ where
  sig := delaySig n
  stepInfo := delayStepInfo (2 * n + 9)
  newSig := delayNewSig n
  adj_spec s hs u hu := by
    have hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
    rw [edge_iff_nat]
    dsimp only [Equiv.refl_apply]
    unfold delaySig
    by_cases h1 : u.val + n + 1 < 2 * n + 9
    · by_cases h2 : u.val + n + 1 ≤ s
      · simp only [hs, h1, and_self, ↓reduceIte, h2, delayStepInfo]
        constructor
        · intro _; omega
        · intro _; trivial
      · have hge : u.val + n + 1 - s + 1 = (u.val + n - s) + 2 := by omega
        simp only [hs, h1, and_self, ↓reduceIte, h2, hge, delayStepInfo]
        constructor
        · intro h; exact False.elim (Bool.false_ne_true h)
        · omega
    · simp only [hs, h1, and_false, ↓reduceIte, delayStepInfo]
      constructor
      · intro h; exact False.elim (Bool.false_ne_true h)
      · omega
  next_spec s hs u hu := by
    have _hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
    unfold delaySig
    by_cases h1 : u.val + n + 1 < 2 * n + 9
    · by_cases h2 : u.val + n + 1 ≤ s
      · simp only [hs, h1, and_self, ↓reduceIte, h2, delayStepInfo]
        by_cases hlast : s + 1 = 2 * n + 9
        · have hbeq : Nat.beq (s + 1) (2 * n + 9) = true := Nat.beq_eq.mpr hlast
          have hnotlt : ¬ (s + 1 < 2 * n + 9) := by omega
          simp [hbeq, hnotlt]
        · have hbeq : Nat.beq (s + 1) (2 * n + 9) = false := by
            cases hb : Nat.beq (s + 1) (2 * n + 9)
            · rfl
            · exact False.elim (hlast (Nat.beq_eq.mp hb))
          have hlt' : s + 1 < 2 * n + 9 := by omega
          have h2' : u.val + n + 1 ≤ s + 1 := by omega
          simp [hbeq, hlt', h2']
      · have hge : u.val + n + 1 - s + 1 = (u.val + n - s) + 2 := by omega
        have hlt' : s + 1 < 2 * n + 9 := by omega
        simp only [hs, h1, and_self, ↓reduceIte, h2, hge, delayStepInfo, hlt']
        by_cases h3 : u.val + n + 1 ≤ s + 1
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]; omega
    · simp [h1, delayStepInfo]
  new_spec s hs := by
    unfold delaySig delayNewSig
    change (if s + 1 < 2 * n + 9 ∧ s + n + 1 < 2 * n + 9 then
      if s + n + 1 ≤ s + 1 then 1 else s + n + 1 - (s + 1) + 1 else 0) =
      if Nat.blt (s + n + 1) (2 * n + 9) then n + 1 else 0
    by_cases h1 : s + n + 1 < 2 * n + 9
    · have hblt : Nat.blt (s + n + 1) (2 * n + 9) = true := Nat.blt_eq.mpr h1
      have hs1 : s + 1 < 2 * n + 9 := by omega
      simp only [hs1, h1, and_self, ↓reduceIte, hblt]
      split_ifs <;> omega
    · have hblt : Nat.blt (s + n + 1) (2 * n + 9) = false := by
        cases hb : Nat.blt (s + n + 1) (2 * n + 9)
        · rfl
        · exact False.elim (h1 (Nat.blt_eq.mp hb))
      simp [h1, hblt]

theorem delayNoEarlierNbr_spec (n s : ℕ) (hs : s < 2 * n + 9)
    (hflag : delayNoEarlierNbr n s = true) :
    ∀ u ∈ prefixSet (Equiv.refl (A179967Paths.Vertex n)) s,
      ¬ A179967Paths.Edge n u ((Equiv.refl _) ⟨s, hs⟩) := by
  intro u hu
  have hle : s ≤ n := Nat.ble_eq.mp hflag
  have hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
  rw [edge_iff_nat]
  change ¬ (u.val + n < s ∨ s + n < u.val)
  omega

theorem remFlagCount_delayNoEarlierNbr (n s : ℕ) :
    remFlagCount (delayNoEarlierNbr n) (2 * n + 9) s = n + 1 - s := by
  unfold remFlagCount delayNoEarlierNbr
  have hfilt : (Finset.Ico s (2 * n + 9)).filter (fun t => Nat.ble t n = true) =
      Finset.Ico s (n + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ble_eq]
    omega
  rw [hfilt, Nat.card_Ico]

theorem scanKeepK_spec (l : List (ℕ × ℕ)) :
    ∀ (len ch0 ct0 : ℕ) (has00 isFinal : Bool) (maxLen : ℕ),
      scanKeepK l len ch0 ct0 has00 isFinal maxLen =
        (Nat.ble (ch0 + l.countP (fun p => decide (p.1 = 0))) 1 &&
         Nat.ble (ct0 + l.countP (fun p => decide (p.2 = 0))) 1 &&
         (if isFinal then
           (!(has00 || decide ((0, 0) ∈ l)) || Nat.beq (len + l.length) 1)
          else !(has00 || decide ((0, 0) ∈ l))) &&
         Nat.ble (len + l.length) maxLen) := by
  induction l with
  | nil =>
    intro len ch0 ct0 has00 isFinal maxLen
    unfold scanKeepK
    simp only [List.countP_nil, List.length_nil, Nat.add_zero, List.not_mem_nil,
      decide_false, Bool.or_false]
    cases Nat.ble ch0 1 <;> cases Nat.ble ct0 1 <;> cases Nat.ble len maxLen <;>
      cases has00 <;> cases isFinal <;> simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro len ch0 ct0 has00 isFinal maxLen
    unfold scanKeepK
    have hlen : Nat.add len 1 + rest.length = len + ((a, b) :: rest).length := by
      change len + 1 + rest.length = _; simp [List.length_cons]; omega
    cases ha0 : Nat.beq a 0 <;> cases hb0 : Nat.beq b 0 <;> dsimp only
    · rw [ih, hlen]
      have ha' : a ≠ 0 := fun heq => by rw [heq] at ha0; exact Bool.false_ne_true ha0.symm
      have hb' : b ≠ 0 := fun heq => by rw [heq] at hb0; exact Bool.false_ne_true hb0.symm
      simp [ha', hb', Ne.symm ha']
    · rw [ih, hlen]
      have ha' : a ≠ 0 := fun heq => by rw [heq] at ha0; exact Bool.false_ne_true ha0.symm
      have hb' : b = 0 := Nat.beq_eq.mp hb0
      have hct : Nat.add ct0 1 + rest.countP (fun p => decide (p.2 = 0)) =
          ct0 + ((a, b) :: rest).countP (fun p => decide (p.2 = 0)) := by
        change ct0 + 1 + _ = _; rw [List.countP_cons]; simp [hb']; omega
      rw [hct]; simp [ha', Ne.symm ha']
    · rw [ih, hlen]
      have ha' : a = 0 := Nat.beq_eq.mp ha0
      have hb' : b ≠ 0 := fun heq => by rw [heq] at hb0; exact Bool.false_ne_true hb0.symm
      have hch : Nat.add ch0 1 + rest.countP (fun p => decide (p.1 = 0)) =
          ch0 + ((a, b) :: rest).countP (fun p => decide (p.1 = 0)) := by
        change ch0 + 1 + _ = _; rw [List.countP_cons]; simp [ha']; omega
      rw [hch]; simp [hb', Ne.symm hb']
    · rw [ih, hlen]
      have ha' : a = 0 := Nat.beq_eq.mp ha0
      have hb' : b = 0 := Nat.beq_eq.mp hb0
      have hch : Nat.add ch0 1 + rest.countP (fun p => decide (p.1 = 0)) =
          ch0 + ((a, b) :: rest).countP (fun p => decide (p.1 = 0)) := by
        change ch0 + 1 + _ = _; rw [List.countP_cons]; simp [ha']; omega
      have hct : Nat.add ct0 1 + rest.countP (fun p => decide (p.2 = 0)) =
          ct0 + ((a, b) :: rest).countP (fun p => decide (p.2 = 0)) := by
        change ct0 + 1 + _ = _; rw [List.countP_cons]; simp [hb']; omega
      rw [hch, hct]; subst ha'; subst hb'; simp

theorem scanKeepK_eq_fullPathKeep (n s : ℕ) (l : List (ℕ × ℕ)) :
    scanKeepK l 0 0 0 false (Nat.beq s (2 * n + 9)) (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) =
      fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) s (Multiset.ofList l) := by
  rw [← fullPathKeepList_eq]
  unfold fullPathKeepList
  rw [scanKeepK_spec, remFlagCountNat_eq, remFlagCount_delayNoEarlierNbr]
  simp only [Nat.zero_add, Bool.false_or]
  have hle1 : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1 =
      decide (l.countP (fun p => decide (p.1 = 0)) ≤ 1) := by
    by_cases h : l.countP (fun p => decide (p.1 = 0)) ≤ 1
    · simp [h, Nat.ble_eq.mpr h]
    · have hf : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1 = false := by
        cases hb : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1
        · rfl
        · exact False.elim (h (Nat.ble_eq.mp hb))
      simp [h, hf]
  have hle2 : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1 =
      decide (l.countP (fun p => decide (p.2 = 0)) ≤ 1) := by
    by_cases h : l.countP (fun p => decide (p.2 = 0)) ≤ 1
    · simp [h, Nat.ble_eq.mpr h]
    · have hf : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1 = false := by
        cases hb : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1
        · rfl
        · exact False.elim (h (Nat.ble_eq.mp hb))
      simp [h, hf]
  have hiff3 : l.length ≤ 1 + (2 * n + 9 - s) - 2 * (n + 1 - s) ↔
      l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s) := by omega
  have hle3 : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) =
      decide (l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s)) := by
    by_cases h : l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s)
    · simp [h, Nat.ble_eq.mpr (hiff3.mpr h)]
    · have hf : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) = false := by
        cases hb : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s))
        · rfl
        · exact False.elim (h (hiff3.mp (Nat.ble_eq.mp hb)))
      simp [h, hf]
  have hmid :
      (if Nat.beq s (2 * n + 9) = true then
        (!decide ((0, 0) ∈ l) || Nat.beq l.length 1)
       else !decide ((0, 0) ∈ l)) =
      (if s = 2 * n + 9 then decide ((0, 0) ∈ l → l.length = 1) else decide ((0, 0) ∉ l)) := by
    by_cases hsm : s = 2 * n + 9
    · simp only [hsm, ↓reduceIte]
      by_cases hm : (0, 0) ∈ l <;> by_cases hl : l.length = 1
      · simp [hm, hl]
      · have hbf : Nat.beq l.length 1 = false := by
          cases hq : Nat.beq l.length 1
          · rfl
          · exact False.elim (hl (Nat.beq_eq.mp hq))
        simp [hm, hl, hbf]
      · simp [hm]
      · simp [hm]
    · have hb : Nat.beq s (2 * n + 9) = false := by
        cases hq : Nat.beq s (2 * n + 9)
        · rfl
        · exact False.elim (hsm (Nat.beq_eq.mp hq))
      simp only [hsm, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : (0, 0) ∈ l <;> simp [hm]
  rw [hle1, hle2, hle3, hmid]

theorem insertPairK_perm (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (insertPairK p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    unfold insertPairK
    cases pairLeK p q
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)
    · exact List.Perm.refl _

theorem sortPairsK_perm (l : List (ℕ × ℕ)) : (sortPairsK l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p ps ih => exact (insertPairK_perm p _).trans (List.Perm.cons p ih)

theorem unpackAuxK_of_packCheckedK : ∀ (fuel : ℕ) (st : List (ℕ × ℕ)) {k : ℕ},
    packCheckedK fuel st = some k → unpackAuxK fuel k = st
  | 0, [], _, h => by
    simp only [packCheckedK, Option.some.injEq] at h; subst h; rfl
  | 0, _ :: _, _, h => by simp [packCheckedK] at h
  | fuel + 1, [], _, h => by
    simp only [packCheckedK, Option.some.injEq] at h; subst h; rfl
  | fuel + 1, (a, b) :: rest, k, h => by
    unfold packCheckedK at h
    cases ha : Nat.blt a 7
    · simp [ha] at h
    · cases hb : Nat.blt b 7
      · simp [ha, hb] at h
      · simp only [ha, hb] at h
        cases hrest : packCheckedK fuel rest with
        | none => simp [hrest] at h
        | some k' =>
          simp only [hrest, forceNat_eq, Option.some.injEq] at h
          subst h
          have ha' : a < 7 := Nat.blt_eq.mp ha
          have hb' : b < 7 := Nat.blt_eq.mp hb
          unfold unpackAuxK
          have hval : Nat.add (Nat.add (Nat.shiftLeft a 3) (Nat.add b 1)) (Nat.shiftLeft k' 6) =
              (8 * a + b + 1) + 64 * k' := by
            change (a <<< 3) + (b + 1) + (k' <<< 6) = _
            simp only [Nat.shiftLeft_eq]
            omega
          rw [hval]
          have hbeq : Nat.beq ((8 * a + b + 1) + 64 * k') 0 = false := by
            cases hb0 : Nat.beq ((8 * a + b + 1) + 64 * k') 0
            · rfl
            · have := Nat.beq_eq.mp hb0; omega
          rw [hbeq]
          simp only [forceNat_eq]
          have hland63 : ∀ x : Nat, Nat.land x 63 = x % 64 := fun x => Nat.and_two_pow_sub_one_eq_mod x 6
          have hland7 : ∀ x : Nat, Nat.land x 7 = x % 8 := fun x => Nat.and_two_pow_sub_one_eq_mod x 3
          have hsr3 : ∀ x : Nat, Nat.shiftRight x 3 = x / 8 := fun x => Nat.shiftRight_eq_div_pow x 3
          have hsr6 : ∀ x : Nat, Nat.shiftRight x 6 = x / 64 := fun x => Nat.shiftRight_eq_div_pow x 6
          rw [hland63, hland7, hsr3, hsr6]
          have h1 : (((8 * a + b + 1) + 64 * k') % 64 - 1) / 8 = a := by omega
          have h2 : (((8 * a + b + 1) + 64 * k') % 64 - 1) % 8 = b := by omega
          have hdiv : ((8 * a + b + 1) + 64 * k') / 64 = k' := by omega
          change ((((8 * a + b + 1) + 64 * k') % 64 - 1) / 8,
            (((8 * a + b + 1) + 64 * k') % 64 - 1) % 8) ::
            unpackAuxK fuel (((8 * a + b + 1) + 64 * k') / 64) = (a, b) :: rest
          rw [h1, h2, hdiv, unpackAuxK_of_packCheckedK fuel rest hrest]

noncomputable def evalTree (t : DistTree) (M : Multiset (ℕ × ℕ)) : ℕ :=
  evalDist t.toList M

@[simp]
theorem evalTree_empty (M : Multiset (ℕ × ℕ)) : evalTree .empty M = 0 := rfl

@[simp]
theorem evalTree_node (k w : ℕ) (l r : DistTree) (M : Multiset (ℕ × ℕ)) :
    evalTree (.node k w l r) M =
      (if (unpackState k : Multiset (ℕ × ℕ)) = M then w else 0) + evalTree l M + evalTree r M := by
  change evalDist ((unpackState k, w) :: (l.toList ++ r.toList)) M = _
  rw [evalDist_cons, evalDist_append, ← Nat.add_assoc]
  rfl

theorem evalTree_zeroTree (t : DistTree) (M : Multiset (ℕ × ℕ)) :
    evalTree (zeroTree t) M = 0 := by
  induction t with
  | empty => rfl
  | node k w l r ihl ihr => simp [zeroTree, ihl, ihr]

theorem treeEqK_eq_true : ∀ {t1 t2 : DistTree}, treeEqK t1 t2 = true → t1 = t2
  | .empty, .empty, _ => rfl
  | .empty, .node _ _ _ _, h => by simp [treeEqK] at h
  | .node _ _ _ _, .empty, h => by simp [treeEqK] at h
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2, h => by
    unfold treeEqK at h
    cases hk : Nat.beq k1 k2
    · simp [hk] at h
    · cases hw : Nat.beq w1 w2
      · simp [hk, hw] at h
      · cases hl : treeEqK l1 l2
        · simp [hk, hw, hl] at h
        · simp only [hk, hw, hl] at h
          have hk' := Nat.beq_eq.mp hk
          have hw' := Nat.beq_eq.mp hw
          subst hk'; subst hw'
          rw [treeEqK_eq_true hl, treeEqK_eq_true h]

theorem evalTree_addToTreeK (k w : ℕ) : ∀ {t t' : DistTree},
    addToTreeK k w t = some t' →
    ∀ M, evalTree t' M = (if (unpackState k : Multiset (ℕ × ℕ)) = M then w else 0) + evalTree t M
  | .empty, _, h, _ => by simp [addToTreeK] at h
  | .node k0 w0 l r, t', h, M => by
    unfold addToTreeK at h
    cases hEq : Nat.beq k k0
    · simp only [hEq] at h
      cases hLe : Nat.ble k k0
      · simp only [hLe] at h
        cases hr : addToTreeK k w r with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, forceNat_eq, Option.some.injEq] at h
          subst h
          have ihr := evalTree_addToTreeK k w hr M
          simp only [evalTree_node, ihr]
          omega
      · simp only [hLe] at h
        cases hl : addToTreeK k w l with
        | none => simp [hl] at h
        | some l' =>
          simp only [hl, Option.some.injEq] at h
          subst h
          have ihl := evalTree_addToTreeK k w hl M
          simp only [evalTree_node, ihl]
          omega
    · simp only [hEq, forceNat_eq, Option.some.injEq] at h
      subst h
      have hkk0 : k = k0 := Nat.beq_eq.mp hEq
      subst hkk0
      simp only [evalTree_node]
      have hadd : Nat.add w0 w = w0 + w := rfl
      rw [hadd]
      split_ifs <;> omega

theorem evalTree_mergeTreesK : ∀ {t1 t2 t' : DistTree},
    mergeTreesK t1 t2 = some t' →
    ∀ M, evalTree t' M = evalTree t1 M + evalTree t2 M
  | .empty, .empty, t', h, M => by
    simp only [mergeTreesK, Option.some.injEq] at h
    subst h; simp
  | .empty, .node _ _ _ _, _, h, _ => by simp [mergeTreesK] at h
  | .node _ _ _ _, .empty, _, h, _ => by simp [mergeTreesK] at h
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2, t', h, M => by
    unfold mergeTreesK at h
    cases hEq : Nat.beq k1 k2
    · simp [hEq] at h
    · simp only [hEq] at h
      have hk : k1 = k2 := Nat.beq_eq.mp hEq
      subst hk
      cases hl : mergeTreesK l1 l2 with
      | none => simp [hl] at h
      | some l' =>
        simp only [hl] at h
        cases hr : mergeTreesK r1 r2 with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, forceNat_eq, Option.some.injEq] at h
          subst h
          have ihl := evalTree_mergeTreesK hl M
          have ihr := evalTree_mergeTreesK hr M
          simp only [evalTree_node, ihl, ihr]
          have hadd : Nat.add w1 w2 = w1 + w2 := rfl
          rw [hadd]
          split_ifs <;> omega

noncomputable def rleToMultiset : List ((ℕ × ℕ) × ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | (p, c) :: rest => Multiset.replicate c p + rleToMultiset rest

theorem rleToMultiset_rleAuxK (p : ℕ × ℕ) (c : ℕ) (l : List (ℕ × ℕ)) :
    rleToMultiset (rleAuxK p c l) = Multiset.replicate c p + (l : Multiset (ℕ × ℕ)) := by
  induction l generalizing p c with
  | nil => simp [rleAuxK, rleToMultiset]
  | cons q qs ih =>
    unfold rleAuxK
    cases h1 : Nat.beq p.1 q.1
    · simp only [rleToMultiset, ih, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]
    · cases h2 : Nat.beq p.2 q.2
      · simp only [rleToMultiset, ih, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]
      · rw [ih]
        have hpq : p = q := Prod.ext (Nat.beq_eq.mp h1) (Nat.beq_eq.mp h2)
        subst hpq
        change Multiset.replicate (c + 1) p + Multiset.ofList qs =
          Multiset.replicate c p + (p ::ₘ Multiset.ofList qs)
        rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.add_cons]

theorem rleToMultiset_rlePairsK (l : List (ℕ × ℕ)) :
    rleToMultiset (rlePairsK l) = (l : Multiset (ℕ × ℕ)) := by
  cases l with
  | nil => rfl
  | cons p ps =>
    unfold rlePairsK
    rw [rleToMultiset_rleAuxK, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]

theorem delayNextK_eq (m s x : ℕ) :
    delayNextK (Nat.beq (s + 1) m) x = (delayStepInfo m s x).2 := by
  cases x with
  | zero => rfl
  | succ x' =>
    cases x' with
    | zero =>
      unfold delayNextK delayStepInfo
      cases Nat.beq (s + 1) m <;> rfl
    | succ k => rfl

theorem repConsK_coe (x : ℕ × ℕ) (c : ℕ) (acc : List (ℕ × ℕ)) :
    (repConsK x c acc : Multiset (ℕ × ℕ)) = Multiset.replicate c x + (acc : Multiset (ℕ × ℕ)) := by
  induction c with
  | zero => simp [repConsK]
  | succ c ih =>
    unfold repConsK
    rw [← Multiset.cons_coe, ih, Multiset.replicate_succ, Multiset.cons_add]

theorem expandRemapK_coe (m s : ℕ) (rle : List ((ℕ × ℕ) × ℕ)) :
    (expandRemapK (Nat.beq (s + 1) m) rle : Multiset (ℕ × ℕ)) =
      (rleToMultiset rle).map (fun p => ((delayStepInfo m s p.1).2, (delayStepInfo m s p.2).2)) := by
  induction rle with
  | nil => rfl
  | cons pc rest ih =>
    rcases pc with ⟨⟨a, b⟩, c⟩
    unfold expandRemapK rleToMultiset
    rw [repConsK_coe, ih, delayNextK_eq m s a, delayNextK_eq m s b,
      Multiset.map_add, Multiset.map_replicate]

theorem multisetSelectOne_cons {β : Type*} (a : β) (S : Multiset β) :
    multisetSelectOne (a ::ₘ S) =
      (a, S) ::ₘ (multisetSelectOne S).map (fun p => (p.1, a ::ₘ p.2)) := by
  refine Quotient.inductionOn S fun l => ?_
  change multisetSelectOne ((a :: l : List β) : Multiset β) =
    (a, (l : Multiset β)) ::ₘ (multisetSelectOne (l : Multiset β)).map (fun p => (p.1, a ::ₘ p.2))
  rw [multisetSelectOne_coe, selectOne, List.map_cons, ← Multiset.cons_coe,
    multisetSelectOne_coe, Multiset.map_coe, List.map_map, List.map_map]
  rfl

theorem multisetSelectOne_replicate_add {β : Type*} (p : β) (S : Multiset β) :
    ∀ c : ℕ, multisetSelectOne (Multiset.replicate c p + S) =
      (match c with
       | 0 => 0
       | c' + 1 => Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + S)) +
      (multisetSelectOne S).map (fun x => (x.1, Multiset.replicate c p + x.2))
  | 0 => by simp
  | c + 1 => by
    rw [Multiset.replicate_succ, Multiset.cons_add, multisetSelectOne_cons,
      multisetSelectOne_replicate_add p S c, Multiset.map_add, Multiset.map_map]
    have htail : (multisetSelectOne S).map ((fun x : β × Multiset β => (x.1, p ::ₘ x.2)) ∘
        fun x => (x.1, Multiset.replicate c p + x.2)) =
        (multisetSelectOne S).map (fun x => (x.1, Multiset.replicate (c + 1) p + x.2)) := by
      apply Multiset.map_congr rfl
      intro x _
      simp [Multiset.replicate_succ, Multiset.cons_add]
    rw [htail]
    cases c with
    | zero => simp
    | succ c' =>
      simp only [Multiset.replicate_succ, Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add]

theorem rleSelectOneK_weighted_sum (pred : (ℕ × ℕ) → Bool)
    (rle : List ((ℕ × ℕ) × ℕ)) :
    ∀ h : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ,
      ((rleSelectOneK pred rle).map (fun x => x.2.1 * h (x.1, rleToMultiset x.2.2))).sum =
      (((multisetSelectOne (rleToMultiset rle)).filter (fun p => pred p.1 = true)).map h).sum := by
  induction rle with
  | nil =>
    intro h
    change 0 = (((multisetSelectOne (([] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ))).filter
      (fun p => pred p.1 = true)).map h).sum
    rw [multisetSelectOne_coe]
    simp [selectOne]
  | cons pc rest ih =>
    rcases pc with ⟨p, c⟩
    intro h
    unfold rleSelectOneK
    dsimp only
    rw [show rleToMultiset ((p, c) :: rest) = Multiset.replicate c p + rleToMultiset rest from rfl]
    rw [multisetSelectOne_replicate_add p (rleToMultiset rest) c,
      Multiset.filter_add, Multiset.map_add, Multiset.sum_add]
    have htail_lhs :
        (((rleSelectOneK pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))).map
          (fun x => x.2.1 * h (x.1, rleToMultiset x.2.2))).sum =
        (((multisetSelectOne (rleToMultiset rest)).filter (fun x => pred x.1 = true)).map
          (fun x => h (x.1, Multiset.replicate c p + x.2))).sum := by
      rw [List.map_map]
      exact ih (fun x => h (x.1, Multiset.replicate c p + x.2))
    have htail_rhs :
        ((((multisetSelectOne (rleToMultiset rest)).map
            (fun x => (x.1, Multiset.replicate c p + x.2))).filter
          (fun x => pred x.1 = true)).map h).sum =
        (((multisetSelectOne (rleToMultiset rest)).filter (fun x => pred x.1 = true)).map
          (fun x => h (x.1, Multiset.replicate c p + x.2))).sum := by
      rw [Multiset.filter_map, Multiset.map_map]
      rfl
    rw [htail_rhs]
    cases hp : pred p
    · rw [htail_lhs]
      cases c with
      | zero => simp
      | succ c' =>
        have hfilt : (Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest)).filter
            (fun x => pred x.1 = true) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx
          rw [Multiset.mem_replicate] at hx
          rw [hx.2, hp]
          exact Bool.false_ne_true
        rw [hfilt]; simp
    · cases c with
      | zero => rw [htail_lhs]; simp
      | succ c' =>
        have hfilt : (Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest)).filter
            (fun x => pred x.1 = true) =
            Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest) := by
          rw [Multiset.filter_eq_self]
          intro x hx
          rw [Multiset.mem_replicate] at hx
          rw [hx.2, hp]
        rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
        cases c' with
        | zero =>
          simp only [List.map_cons, List.sum_cons, Multiset.replicate_zero, zero_add]
          rw [htail_lhs]
        | succ c'' =>
          simp only [List.map_cons, List.sum_cons]
          rw [htail_lhs]; rfl

theorem list_sum_flatMap {β : Type*} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem multiset_count_eq_sum_ite {β : Type*} [DecidableEq β]
    (S : Multiset β) (y : β) :
    S.count y = (S.map (fun x => if x = y then 1 else 0)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : a = y
    · subst h; simp [Nat.add_comm]
    · simp only [h, Ne.symm h, ↓reduceIte, zero_add, add_zero]

theorem sum_map_mul_left {β : Type*} (w : ℕ) (f : β → ℕ) (l : List β) :
    (l.map (fun x => w * f x)).sum = w * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem evalTree_addCandK (n s maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
    (st : List (ℕ × ℕ)) (w : ℕ) {t t' : DistTree}
    (h : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen st w (some t) = some t')
    (M : Multiset (ℕ × ℕ)) :
    evalTree t' M =
      (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M = true then
        (if (st : Multiset (ℕ × ℕ)) = M then w else 0)
       else 0) + evalTree t M := by
  subst hmax
  unfold addCandK at h
  have hk_eq := scanKeepK_eq_fullPathKeep n (s + 1) st
  cases hk : scanKeepK st 0 0 0 false (Nat.beq (s + 1) (2 * n + 9))
      (1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
  · rw [hk] at h
    simp only [Option.some.injEq] at h
    subst h
    have hkM : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) (st : Multiset (ℕ × ℕ)) = false := by
      rw [← hk_eq, hk]
    by_cases hM : (st : Multiset (ℕ × ℕ)) = M
    · subst hM; simp [hkM]
    · simp [hM]
  · rw [hk] at h
    cases hp : packCheckedK 12 (sortPairsK st) with
    | none => simp [hp] at h
    | some k =>
      simp only [hp, forceNat_eq] at h
      rw [evalTree_addToTreeK k w h M, unpackState, unpackAuxK_of_packCheckedK 12 _ hp]
      have hperm : (sortPairsK st : Multiset (ℕ × ℕ)) = (st : Multiset (ℕ × ℕ)) :=
        Multiset.coe_eq_coe.mpr (sortPairsK_perm st)
      rw [hperm]
      have hkM : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) (st : Multiset (ℕ × ℕ)) = true := by
        rw [← hk_eq, hk]
      by_cases hM : (st : Multiset (ℕ × ℕ)) = M
      · subst hM; simp [hkM]
      · simp [hM]

theorem foldAppendK_none (isLast : Bool) (wft maxLen w : ℕ) :
    ∀ l, foldAppendK isLast wft maxLen w l none = none
  | [] => rfl
  | _ :: rest => foldAppendK_none isLast wft maxLen w rest

theorem foldPrependK_none (isLast : Bool) (wft maxLen w : ℕ) :
    ∀ l, foldPrependK isLast wft maxLen w l none = none
  | [] => rfl
  | _ :: rest => foldPrependK_none isLast wft maxLen w rest

theorem foldMergeInnerK_none (isLast : Bool) (maxLen w a1 c1 : ℕ) :
    ∀ l, foldMergeInnerK isLast maxLen w a1 c1 l none = none
  | [] => rfl
  | _ :: rest => foldMergeInnerK_none isLast maxLen w a1 c1 rest

theorem foldMergeK_none (isLast : Bool) (maxLen w : ℕ) :
    ∀ l, foldMergeK isLast maxLen w l none = none
  | [] => rfl
  | _ :: rest => by unfold foldMergeK; rw [foldMergeInnerK_none, foldMergeK_none]

theorem evalTree_foldAppendK (n s wft maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldAppendK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 * (if ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldAppendK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldAppendK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1, wft) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2)
        (Nat.mul w x.2.1) (some t) with
    | none => rw [h1, foldAppendK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldAppendK n s wft maxLen w hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1, wft) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w x.2.1 = w * x.2.1 := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add]
      split_ifs <;> simp; omega

theorem evalTree_foldPrependK (n s wft maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldPrependK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 * (if (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldPrependK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldPrependK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((wft, delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2)
        (Nat.mul w x.2.1) (some t) with
    | none => rw [h1, foldPrependK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldPrependK n s wft maxLen w hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((wft, delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w x.2.1 = w * x.2.1 := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add]
      split_ifs <;> simp; omega

theorem evalTree_foldMergeInnerK (n s maxLen w a1 c1 : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldMergeInnerK (Nat.beq (s + 1) (2 * n + 9)) maxLen w a1 c1 l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (c1 * (l.map (fun y => y.2.1 * (if (a1, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
            (rleToMultiset y.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum)
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldMergeInnerK, Option.some.injEq] at h; subst h; simp
  | y :: rest, t, t', h, M' => by
    unfold foldMergeInnerK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((a1, delayNextK (Nat.beq (s + 1) (2 * n + 9)) y.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) y.2.2)
        (Nat.mul w (Nat.mul c1 y.2.1)) (some t) with
    | none => rw [h1, foldMergeInnerK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldMergeInnerK n s maxLen w a1 c1 hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((a1, delayNextK (Nat.beq (s + 1) (2 * n + 9)) y.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) y.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          (a1, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
            (rleToMultiset y.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w (Nat.mul c1 y.2.1) = w * (c1 * y.2.1) := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_add]
      split_ifs <;> simp; omega

theorem multiset_filter_congr {β : Type*} [DecidableEq β] {p q : β → Prop}
    [DecidablePred p] [DecidablePred q] (s : Multiset β)
    (h : ∀ x ∈ s, p x ↔ q x) : s.filter p = s.filter q := by
  apply Multiset.ext.mpr
  intro x
  simp only [Multiset.count_filter]
  by_cases hx : x ∈ s
  · by_cases hp : p x
    · have hq : q x := (h x hx).mp hp
      simp [hp, hq]
    · have hq : ¬ q x := fun hq => hp ((h x hx).mpr hq)
      simp [hp, hq]
  · have hc : s.count x = 0 := Multiset.count_eq_zero.mpr hx
    simp [hc]

theorem evalTree_foldMergeK (n s maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldMergeK (Nat.beq (s + 1) (2 * n + 9)) maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 *
            (((multisetSelectOne (rleToMultiset x.2.2)).filter
              (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
              (fun y => if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
                y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
                  (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0)).sum)).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldMergeK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldMergeK at h
    cases h1 : foldMergeInnerK (Nat.beq (s + 1) (2 * n + 9)) maxLen w
        (delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1) x.2.1
        (rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2) (some t) with
    | none => rw [h1, foldMergeK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldMergeK n s maxLen w hmax rest h M',
        evalTree_foldMergeInnerK n s maxLen w _ _ hmax _ h1 M', delayNextK_eq]
      let fIn : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun y =>
        if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
          y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
            (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
      have hp1 : ∀ p : ℕ × ℕ, Nat.beq p.1 1 = (delayStepInfo (2 * n + 9) s p.1).1 := by
        intro p; cases p.1 with | zero => rfl | succ k' => cases k' <;> rfl
      change _ + ((if _ then w * (x.2.1 * ((rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2).map
        (fun y : (ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ) => y.2.1 * fIn (y.1, rleToMultiset y.2.2))).sum) else 0) + _) = _
      rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.1 1) x.2.2 fIn]
      have hfilt : (multisetSelectOne (rleToMultiset x.2.2)).filter
          (fun p => Nat.beq p.1.1 1 = true) =
          (multisetSelectOne (rleToMultiset x.2.2)).filter
          (fun p => (delayStepInfo (2 * n + 9) s p.1.1).1 = true) :=
        multiset_filter_congr _ (fun p _ => by simp [hp1 p.1])
      rw [hfilt, List.map_cons, List.sum_cons, Nat.mul_add]
      dsimp only [fIn]
      by_cases hk : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true
      · simp only [hk, ↓reduceIte]
        ac_rfl
      · simp [hk]

theorem stepNodeK_none (isLast : Bool) (wft maxLen k w : ℕ) :
    stepNodeK isLast wft maxLen k w none = none := by
  unfold stepNodeK stepRLEK
  dsimp only
  change foldMergeK isLast maxLen w _ (foldPrependK isLast wft maxLen w _ (foldAppendK isLast wft maxLen w _ none)) = none
  rw [foldAppendK_none, foldPrependK_none, foldMergeK_none]

theorem eval_iso_term (n s wft k w : ℕ) (M' : Multiset (ℕ × ℕ)) :
    (if (((wft, wft) :: expandRemapK (Nat.beq (s + 1) (2 * n + 9)) (rlePairsK (unpackState k)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = M' then w else 0) =
    w * (Singleton.singleton ((wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2))) :
      Multiset (Multiset (ℕ × ℕ))).count M' := by
  rw [← Multiset.cons_coe, expandRemapK_coe, rleToMultiset_rlePairsK]
  by_cases he : (wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2)) = M'
  · subst he; simp
  · have hnot : M' ∉ (Singleton.singleton ((wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
        (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2))) :
        Multiset (Multiset (ℕ × ℕ))) := by
      rw [Multiset.mem_singleton]
      exact Ne.symm he
    rw [Multiset.count_eq_zero.mpr hnot, Nat.mul_zero]
    simp only [he, ↓reduceIte]

theorem eval_app_term (n s wft k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (if ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
        (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum =
    (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1.1).2, wft) ::ₘ
        p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp2 : ∀ p : ℕ × ℕ, Nat.beq p.2 1 = (delayStepInfo (2 * n + 9) s p.2).1 := by
    intro p; cases p.2 with | zero => rfl | succ k' => cases k' <;> rfl
  let f2 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if ((delayStepInfo (2 * n + 9) s p.1.1).2, wft) ::ₘ
      p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  change ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * f2 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k)) f2,
    rleToMultiset_rlePairsK, multiset_count_eq_sum_ite, Multiset.map_map]
  congr 1
  exact Multiset.map_congr (multiset_filter_congr _ (fun p _ => by simp [hp2 p.1])) (fun _ _ => rfl)

theorem eval_pre_term (n s wft k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (if (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
        (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum =
    (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.1).1 = true)).map
      (fun p => (wft, (delayStepInfo (2 * n + 9) s p.1.2).2) ::ₘ
        p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp1 : ∀ p : ℕ × ℕ, Nat.beq p.1 1 = (delayStepInfo (2 * n + 9) s p.1).1 := by
    intro p; cases p.1 with | zero => rfl | succ k' => cases k' <;> rfl
  let f3 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if (wft, (delayStepInfo (2 * n + 9) s p.1.2).2) ::ₘ
      p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  change ((rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * f3 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k)) f3,
    rleToMultiset_rlePairsK, multiset_count_eq_sum_ite, Multiset.map_map]
  congr 1
  exact Multiset.map_congr (multiset_filter_congr _ (fun p _ => by simp [hp1 p.1])) (fun _ _ => rfl)

theorem eval_mrg_term (n s k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (((multisetSelectOne (rleToMultiset x.2.2)).filter
        (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
        (fun y => if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
          y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
            (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0)).sum)).sum =
    (((multisetSelectTwo (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true ∧
        (delayStepInfo (2 * n + 9) s p.2.1.1).1 = true)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1.1).2, (delayStepInfo (2 * n + 9) s p.2.1.2).2) ::ₘ
        p.2.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp2 : ∀ p : ℕ × ℕ, Nat.beq p.2 1 = (delayStepInfo (2 * n + 9) s p.2).1 := by
    intro p; cases p.2 with | zero => rfl | succ k' => cases k' <;> rfl
  let f4 : (ℕ × ℕ) × (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if ((delayStepInfo (2 * n + 9) s p.1.1).2, (delayStepInfo (2 * n + 9) s p.2.1.2).2) ::ₘ
      p.2.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  let g4 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun x =>
    (((multisetSelectOne x.2).filter (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
      (fun y => f4 (x.1, y.1, y.2))).sum
  change ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * g4 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k)) g4,
    rleToMultiset_rlePairsK]
  have hfilt : (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => Nat.beq p.1.2 1 = true) =
      (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true) :=
    multiset_filter_congr _ (fun p _ => by simp [hp2 p.1])
  rw [hfilt, multiset_count_eq_sum_ite, Multiset.map_map]
  unfold multisetSelectTwo
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  change (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
    (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true)).map g4).sum =
    ((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).map (fun x =>
      ((((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
        (fun q => (delayStepInfo (2 * n + 9) s q.1.2).1 = true ∧
          (delayStepInfo (2 * n + 9) s q.2.1.1).1 = true)).map f4).sum)).sum
  induction (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))) using Multiset.induction_on with
  | empty => simp
  | cons x S ihS =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ihS, Multiset.filter_cons]
    by_cases hx : (delayStepInfo (2 * n + 9) s x.1.2).1 = true
    · simp only [hx, ↓reduceIte]
      rw [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons]
      congr 1
      dsimp only [g4]
      rw [Multiset.filter_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr (multiset_filter_congr _ (fun y _ => by simp [hx])) (fun _ _ => rfl)
    · have hzero : (((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
          (fun q => (delayStepInfo (2 * n + 9) s q.1.2).1 = true ∧
            (delayStepInfo (2 * n + 9) s q.2.1.1).1 = true)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro q hq; rw [Multiset.mem_map] at hq
        rcases hq with ⟨y, _, rfl⟩; intro hand; exact hx hand.1
      simp [hx, hzero]

theorem evalTree_stepNodeK (n s wft maxLen k w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) {t t' : DistTree}
    (h : stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k w (some t) = some t')
    (M' : Multiset (ℕ × ℕ)) :
    evalTree t' M' =
      (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
        w * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (unpackState k : Multiset (ℕ × ℕ))).count M'
       else 0) + evalTree t M' := by
  unfold stepNodeK stepRLEK at h
  dsimp only at h
  cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
      ((wft, wft) :: expandRemapK (Nat.beq (s + 1) (2 * n + 9)) (rlePairsK (unpackState k))) w (some t) with
  | none => rw [h1, foldAppendK_none, foldPrependK_none, foldMergeK_none] at h; simp at h
  | some t1 =>
    rw [h1] at h
    cases h2 : foldAppendK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w
        (rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))) (some t1) with
    | none => rw [h2, foldPrependK_none, foldMergeK_none] at h; simp at h
    | some t2 =>
      rw [h2] at h
      cases h3 : foldPrependK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w
          (rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))) (some t2) with
      | none => rw [h3, foldMergeK_none] at h; simp at h
      | some t3 =>
        rw [h3] at h
        rw [evalTree_foldMergeK n s maxLen w hmax _ h M',
          evalTree_foldPrependK n s wft maxLen w hmax _ h3 M',
          evalTree_foldAppendK n s wft maxLen w hmax _ h2 M',
          evalTree_addCandK n s maxLen hmax _ _ h1 M']
        cases hkeep : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M'
        · simp
        · simp only [↓reduceIte]
          unfold rawTransitions
          rw [Multiset.count_add, Multiset.count_add, Multiset.count_add,
            Nat.mul_add, Nat.mul_add, Nat.mul_add,
            eval_iso_term n s wft k w M', eval_app_term n s wft k M',
            eval_pre_term n s wft k M', eval_mrg_term n s k M']
          omega

theorem foldTree_none (f : ℕ → ℕ → Option DistTree → Option DistTree)
    (hf : ∀ k w, f k w none = none) :
    ∀ t, foldTree f t none = none
  | .empty => rfl
  | .node k w l r => by
    unfold foldTree
    rw [foldTree_none f hf l, hf k w, foldTree_none f hf r]

theorem evalTree_foldTreeK (n s wft maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) (src : DistTree) :
    ∀ {acc res : DistTree},
      foldTree (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) src (some acc) = some res →
      ∀ M', evalTree res M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          (src.toList.map (fun sw =>
            sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
         else 0) + evalTree acc M' := by
  induction src with
  | empty =>
    intro acc res h M'
    simp only [foldTree, Option.some.injEq] at h; subst h; simp [DistTree.toList]
  | node k w l r ihl ihr =>
    intro acc res h M'
    unfold foldTree at h
    have hnone := fun k0 w0 => stepNodeK_none (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k0 w0
    cases hl : foldTree (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) l (some acc) with
    | none => rw [hl, hnone, foldTree_none _ hnone] at h; simp at h
    | some t1 =>
      rw [hl] at h
      cases hmid : stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k w (some t1) with
      | none => rw [hmid, foldTree_none _ hnone] at h; simp at h
      | some t2 =>
        rw [hmid] at h
        rw [ihr h M', evalTree_stepNodeK n s wft maxLen k w hmax hmid M', ihl hl M']
        simp only [DistTree.toList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        split_ifs <;> omega

theorem evalTree_foldTreeDCK (n s wft maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
    (z : DistTree) (hz : ∀ M', evalTree z M' = 0) :
    ∀ (d : ℕ) (src : DistTree) {res : DistTree},
      foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d src = some res →
      ∀ M', evalTree res M' =
        if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          (src.toList.map (fun sw =>
            sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
        else 0
  | 0, src, res, h, M' => by
    unfold foldTreeDCK at h
    rw [evalTree_foldTreeK n s wft maxLen hmax src h M', hz M', Nat.add_zero]
  | d + 1, .empty, res, h, M' => by
    simp only [foldTreeDCK, Option.some.injEq] at h
    subst h; simp [hz M', DistTree.toList]
  | d + 1, .node k w l r, res, h, M' => by
    unfold foldTreeDCK at h
    cases hl : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d l with
    | none => simp [hl] at h
    | some tl =>
      simp only [hl] at h
      cases hr : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d r with
      | none => simp [hr] at h
      | some tr =>
        simp only [hr] at h
        cases hm : mergeTreesK tl tr with
        | none => simp [hm] at h
        | some tm =>
          simp only [hm] at h
          rw [evalTree_stepNodeK n s wft maxLen k w hmax h M', evalTree_mergeTreesK hm M',
            evalTree_foldTreeDCK n s wft maxLen hmax z hz d l hl M',
            evalTree_foldTreeDCK n s wft maxLen hmax z hz d r hr M']
          simp only [DistTree.toList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
          split_ifs <;> omega

theorem evalTree_chunk_of_checkK (n s d : ℕ) (src target : DistTree)
    (hchk : treeStepCheckK n s d src target = true) :
    ∀ M', evalTree target M' =
      if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
        (src.toList.map (fun sw =>
          sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s)
            (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
      else 0 := by
  set maxLen := 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))
  change (match foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) (delayNewSig n s) maxLen)
      (zeroTree target) d src with
    | some res => treeEqK res target
    | none => false) = true at hchk
  cases hres : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) (delayNewSig n s) maxLen)
      (zeroTree target) d src with
  | none => rw [hres] at hchk; exact False.elim (Bool.false_ne_true hchk)
  | some res =>
    rw [hres] at hchk
    have heq : res = target := treeEqK_eq_true hchk
    subst heq
    exact evalTree_foldTreeDCK n s (delayNewSig n s) maxLen rfl
      (zeroTree res) (evalTree_zeroTree res) d src hres

theorem evalTree_of_treeStepCheckK (n s d : ℕ) (prev target : DistTree)
    (hprev : ∀ M, evalTree prev M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (hchk : treeStepCheckK n s d prev target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_chunk_of_checkK n s d prev target hchk M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  rw [evalDist_weighted_sum prev.toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  rfl

theorem evalTree_foldTree_addNodeIntoK (src : DistTree) :
    ∀ {acc res : DistTree},
      foldTree addNodeIntoK src (some acc) = some res →
      ∀ M, evalTree res M = evalTree src M + evalTree acc M := by
  induction src with
  | empty =>
    intro acc res h M
    simp only [foldTree, Option.some.injEq] at h; subst h; simp
  | node k w l r ihl ihr =>
    intro acc res h M
    unfold foldTree at h
    have hnone : ∀ k0 w0, addNodeIntoK k0 w0 none = none := fun _ _ => rfl
    cases hl : foldTree addNodeIntoK l (some acc) with
    | none => rw [hl, hnone, foldTree_none _ hnone] at h; simp at h
    | some t1 =>
      rw [hl] at h
      cases hmid : addNodeIntoK k w (some t1) with
      | none => rw [hmid, foldTree_none _ hnone] at h; simp at h
      | some t2 =>
        rw [hmid] at h
        unfold addNodeIntoK at hmid
        rw [ihr h M, evalTree_addToTreeK k w hmid M, ihl hl M, evalTree_node]
        omega

theorem evalTree_foldTreeDCK_addNodeIntoK (z : DistTree) (hz : ∀ M, evalTree z M = 0) :
    ∀ (d : ℕ) (src : DistTree) {res : DistTree},
      foldTreeDCK addNodeIntoK z d src = some res →
      ∀ M, evalTree res M = evalTree src M
  | 0, src, res, h, M => by
    unfold foldTreeDCK at h
    rw [evalTree_foldTree_addNodeIntoK src h M, hz M, Nat.add_zero]
  | d + 1, .empty, res, h, M => by
    simp only [foldTreeDCK, Option.some.injEq] at h; subst h; simp [hz M]
  | d + 1, .node k w l r, res, h, M => by
    unfold foldTreeDCK at h
    cases hl : foldTreeDCK addNodeIntoK z d l with
    | none => simp [hl] at h
    | some tl =>
      simp only [hl] at h
      cases hr : foldTreeDCK addNodeIntoK z d r with
      | none => simp [hr] at h
      | some tr =>
        simp only [hr] at h
        cases hm : mergeTreesK tl tr with
        | none => simp [hm] at h
        | some tm =>
          simp only [hm] at h
          unfold addNodeIntoK at h
          rw [evalTree_addToTreeK k w h M, evalTree_mergeTreesK hm M,
            evalTree_foldTreeDCK_addNodeIntoK z hz d l hl M,
            evalTree_foldTreeDCK_addNodeIntoK z hz d r hr M, evalTree_node]
          omega

theorem evalTree_addIntoZero (d : ℕ) (src tgt res : DistTree)
    (h : addIntoZero d src tgt = some res) (M : Multiset (ℕ × ℕ)) :
    evalTree res M = evalTree src M :=
  evalTree_foldTreeDCK_addNodeIntoK (zeroTree tgt) (evalTree_zeroTree tgt) d src h M

theorem evalTree_of_sumTrees2Check (d : ℕ) (p0 p1 tgt : DistTree)
    (h : sumTrees2Check d p0 p1 tgt = true) (M : Multiset (ℕ × ℕ)) :
    evalTree tgt M = evalTree p0 M + evalTree p1 M := by
  unfold sumTrees2Check at h
  cases h0 : addIntoZero d p0 tgt with
  | none => simp [h0] at h
  | some t0 =>
    simp only [h0] at h
    cases h1 : addIntoZero d p1 tgt with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1] at h
      cases hm : mergeTreesK t0 t1 with
      | none => simp [hm] at h
      | some res =>
        simp only [hm] at h
        have heq := treeEqK_eq_true h
        subst heq
        rw [evalTree_mergeTreesK hm M, evalTree_addIntoZero d p0 res t0 h0 M,
          evalTree_addIntoZero d p1 res t1 h1 M]

theorem evalTree_of_sumTrees4Check (d : ℕ) (p0 p1 p2 p3 tgt : DistTree)
    (h : sumTrees4Check d p0 p1 p2 p3 tgt = true) (M : Multiset (ℕ × ℕ)) :
    evalTree tgt M = evalTree p0 M + evalTree p1 M + evalTree p2 M + evalTree p3 M := by
  unfold sumTrees4Check at h
  cases h0 : addIntoZero d p0 tgt with
  | none => simp [h0] at h
  | some t0 =>
    simp only [h0] at h
    cases h1 : addIntoZero d p1 tgt with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1] at h
      cases hm01 : mergeTreesK t0 t1 with
      | none => simp [hm01] at h
      | some t01 =>
        simp only [hm01] at h
        cases h2 : addIntoZero d p2 tgt with
        | none => simp [h2] at h
        | some t2 =>
          simp only [h2] at h
          cases h3 : addIntoZero d p3 tgt with
          | none => simp [h3] at h
          | some t3 =>
            simp only [h3] at h
            cases hm23 : mergeTreesK t2 t3 with
            | none => simp [hm23] at h
            | some t23 =>
              simp only [hm23] at h
              cases hm : mergeTreesK t01 t23 with
              | none => simp [hm] at h
              | some res =>
                simp only [hm] at h
                have heq := treeEqK_eq_true h
                subst heq
                rw [evalTree_mergeTreesK hm M, evalTree_mergeTreesK hm01 M,
                  evalTree_mergeTreesK hm23 M,
                  evalTree_addIntoZero d p0 res t0 h0 M,
                  evalTree_addIntoZero d p1 res t1 h1 M,
                  evalTree_addIntoZero d p2 res t2 h2 M,
                  evalTree_addIntoZero d p3 res t3 h3 M]
                omega

theorem evalTree_of_split2 (n s d dm : ℕ) (k0 w0 : ℕ) (q0 q1 p0 p1 target : DistTree)
    (hprev : ∀ M, evalTree (N k0 w0 q0 q1) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (h0 : treeStepCheckK n s d (N k0 w0 q0 E) p0 = true)
    (h1 : treeStepCheckK n s d q1 p1 = true)
    (hm : sumTrees2Check dm p0 p1 target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_of_sumTrees2Check dm p0 p1 target hm M',
    evalTree_chunk_of_checkK n s d (N k0 w0 q0 E) p0 h0 M',
    evalTree_chunk_of_checkK n s d q1 p1 h1 M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  have hstep : (delaySigSchedule n).stepInfo s = delayStepInfo (2 * n + 9) s := rfl
  have hnew : (delaySigSchedule n).newSig s = delayNewSig n s := rfl
  rw [hstep, hnew]
  rw [← evalDist_weighted_sum (N k0 w0 q0 q1).toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  simp only [DistTree.toList, List.append_nil,
    List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  split_ifs <;> omega

theorem evalTree_of_split4 (n s d dm : ℕ) (k0 w0 kL wL kR wR : ℕ)
    (q0 q1 q2 q3 p0 p1 p2 p3 target : DistTree)
    (hprev : ∀ M, evalTree (N k0 w0 (N kL wL q0 q1) (N kR wR q2 q3)) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (h0 : treeStepCheckK n s d (N k0 w0 (N kL wL q0 E) (L kR wR)) p0 = true)
    (h1 : treeStepCheckK n s d q1 p1 = true)
    (h2 : treeStepCheckK n s d q2 p2 = true)
    (h3 : treeStepCheckK n s d q3 p3 = true)
    (hm : sumTrees4Check dm p0 p1 p2 p3 target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_of_sumTrees4Check dm p0 p1 p2 p3 target hm M',
    evalTree_chunk_of_checkK n s d (N k0 w0 (N kL wL q0 E) (L kR wR)) p0 h0 M',
    evalTree_chunk_of_checkK n s d q1 p1 h1 M',
    evalTree_chunk_of_checkK n s d q2 p2 h2 M',
    evalTree_chunk_of_checkK n s d q3 p3 h3 M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  have hstep : (delaySigSchedule n).stepInfo s = delayStepInfo (2 * n + 9) s := rfl
  have hnew : (delaySigSchedule n).newSig s = delayNewSig n s := rfl
  rw [hstep, hnew]
  rw [← evalDist_weighted_sum (N k0 w0 (N kL wL q0 q1) (N kR wR q2 q3)).toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  simp only [DistTree.toList, List.append_nil, List.map_nil, List.sum_nil,
    List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  split_ifs <;> omega

theorem evalTree_init (n : ℕ) :
    ∀ M, evalTree (L 0 1) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) 0 M := by
  intro M
  unfold prunedDP
  rw [filterDist_apply]
  have hkeep0 : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 0 = true := by
    change fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 (Multiset.ofList []) = true
    rw [← scanKeepK_eq_fullPathKeep n 0 []]
    unfold scanKeepK
    have hle : Nat.ble 0 (1 + (2 * n + 9) - 2 * (n + 1)) = true :=
      Nat.ble_eq.mpr (by omega)
    change (match Nat.ble 0 (1 + (2 * n + 9) - 2 * (n + 1)) with | false => false | true => true) = true
    rw [hle]
  have hunp : unpackState 0 = [] := rfl
  by_cases hM : M = 0
  · subst hM; simp [L, hunp, hkeep0]
  · have hne : (0 : Multiset (ℕ × ℕ)) ≠ M := Ne.symm hM
    simp [L, hunp, hne, Finsupp.single_eq_of_ne hM]

theorem a_eq_of_final_tree (n ans : ℕ)
    (hfin : ∀ M, evalTree (L 1 ans) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (2 * n + 9) M) :
    OMA.S_oeis_a179967.a n = ans := by
  rw [A179967Paths.count_eq_hamiltonOrderings]
  have hfinal : ∀ v, (delaySigSchedule n).sig (2 * n + 9) v = 0 := by
    intro v; simp [delaySigSchedule, delaySig]
  have hdead : ∀ s < 2 * n + 9, (delaySigSchedule n).stepInfo s 0 = (false, 0) :=
    fun _ _ => rfl
  rw [← fullPathPrunedDP_eq_hamiltonCard n (Equiv.refl _) (delaySigSchedule n)
    (delayNoEarlierNbr n) hdead hfinal (delayNoEarlierNbr_spec n)]
  rw [← hfin {(0, 0)}]
  have hunp : unpackState 1 = [(0, 0)] := rfl
  simp [L, hunp]

theorem a_0 : OMA.S_oeis_a179967.a 0 = 362880 := by
  have h0 := evalTree_init 0
  have h1 := evalTree_of_treeStepCheckK 0 0 0 (L 0 1) t0_1 h0 A179967SmallN0to3.chk_0_0
  have h2 := evalTree_of_treeStepCheckK 0 1 0 t0_1 t0_2 h1 A179967SmallN0to3.chk_0_1
  have h3 := evalTree_of_treeStepCheckK 0 2 0 t0_2 t0_3 h2 A179967SmallN0to3.chk_0_2
  have h4 := evalTree_of_treeStepCheckK 0 3 0 t0_3 t0_4 h3 A179967SmallN0to3.chk_0_3
  have h5 := evalTree_of_treeStepCheckK 0 4 0 t0_4 t0_5 h4 A179967SmallN0to3.chk_0_4
  have h6 := evalTree_of_treeStepCheckK 0 5 0 t0_5 t0_6 h5 A179967SmallN0to3.chk_0_5
  have h7 := evalTree_of_treeStepCheckK 0 6 0 t0_6 t0_7 h6 A179967SmallN0to3.chk_0_6
  have h8 := evalTree_of_treeStepCheckK 0 7 0 t0_7 t0_8 h7 A179967SmallN0to3.chk_0_7
  have h9 := evalTree_of_treeStepCheckK 0 8 0 t0_8 (L 1 362880) h8 A179967SmallN0to3.chk_0_8
  exact a_eq_of_final_tree 0 362880 h9

theorem a_1 : OMA.S_oeis_a179967.a 1 = 5296790 := by
  have h0 := evalTree_init 1
  have h1 := evalTree_of_treeStepCheckK 1 0 0 (L 0 1) t1_1 h0 A179967SmallN0to3.chk_1_0
  have h2 := evalTree_of_treeStepCheckK 1 1 0 t1_1 t1_2 h1 A179967SmallN0to3.chk_1_1
  have h3 := evalTree_of_treeStepCheckK 1 2 0 t1_2 t1_3 h2 A179967SmallN0to3.chk_1_2
  have h4 := evalTree_of_treeStepCheckK 1 3 0 t1_3 t1_4 h3 A179967SmallN0to3.chk_1_3
  have h5 := evalTree_of_treeStepCheckK 1 4 0 t1_4 t1_5 h4 A179967SmallN0to3.chk_1_4
  have h6 := evalTree_of_treeStepCheckK 1 5 0 t1_5 t1_6 h5 A179967SmallN0to3.chk_1_5
  have h7 := evalTree_of_treeStepCheckK 1 6 0 t1_6 t1_7 h6 A179967SmallN0to3.chk_1_6
  have h8 := evalTree_of_treeStepCheckK 1 7 0 t1_7 t1_8 h7 A179967SmallN0to3.chk_1_7
  have h9 := evalTree_of_treeStepCheckK 1 8 0 t1_8 t1_9 h8 A179967SmallN0to3.chk_1_8
  have h10 := evalTree_of_treeStepCheckK 1 9 0 t1_9 t1_10 h9 A179967SmallN0to3.chk_1_9
  have h11 := evalTree_of_treeStepCheckK 1 10 0 t1_10 (L 1 5296790) h10 A179967SmallN0to3.chk_1_10
  exact a_eq_of_final_tree 1 5296790 h11

theorem a_2 : OMA.S_oeis_a179967.a 2 = 88422296 := by
  have h0 := evalTree_init 2
  have h1 := evalTree_of_treeStepCheckK 2 0 0 (L 0 1) t2_1 h0 A179967SmallN0to3.chk_2_0
  have h2 := evalTree_of_treeStepCheckK 2 1 0 t2_1 t2_2 h1 A179967SmallN0to3.chk_2_1
  have h3 := evalTree_of_treeStepCheckK 2 2 0 t2_2 t2_3 h2 A179967SmallN0to3.chk_2_2
  have h4 := evalTree_of_treeStepCheckK 2 3 0 t2_3 t2_4 h3 A179967SmallN0to3.chk_2_3
  have h5 := evalTree_of_treeStepCheckK 2 4 0 t2_4 t2_5 h4 A179967SmallN0to3.chk_2_4
  have h6 := evalTree_of_treeStepCheckK 2 5 0 t2_5 t2_6 h5 A179967SmallN0to3.chk_2_5
  have h7 := evalTree_of_treeStepCheckK 2 6 0 t2_6 t2_7 h6 A179967SmallN0to3.chk_2_6
  have h8 := evalTree_of_treeStepCheckK 2 7 0 t2_7 t2_8 h7 A179967SmallN0to3.chk_2_7
  have h9 := evalTree_of_treeStepCheckK 2 8 0 t2_8 t2_9 h8 A179967SmallN0to3.chk_2_8
  have h10 := evalTree_of_treeStepCheckK 2 9 0 t2_9 t2_10 h9 A179967SmallN0to3.chk_2_9
  have h11 := evalTree_of_treeStepCheckK 2 10 0 t2_10 t2_11 h10 A179967SmallN0to3.chk_2_10
  have h12 := evalTree_of_treeStepCheckK 2 11 0 t2_11 t2_12 h11 A179967SmallN0to3.chk_2_11
  have h13 := evalTree_of_treeStepCheckK 2 12 0 t2_12 (L 1 88422296) h12 A179967SmallN0to3.chk_2_12
  exact a_eq_of_final_tree 2 88422296 h13

theorem a_3 : OMA.S_oeis_a179967.a 3 = 1634227958 := by
  have h0 := evalTree_init 3
  have h1 := evalTree_of_treeStepCheckK 3 0 0 (L 0 1) t3_1 h0 A179967SmallN0to3.chk_3_0
  have h2 := evalTree_of_treeStepCheckK 3 1 0 t3_1 t3_2 h1 A179967SmallN0to3.chk_3_1
  have h3 := evalTree_of_treeStepCheckK 3 2 0 t3_2 t3_3 h2 A179967SmallN0to3.chk_3_2
  have h4 := evalTree_of_treeStepCheckK 3 3 0 t3_3 t3_4 h3 A179967SmallN0to3.chk_3_3
  have h5 := evalTree_of_treeStepCheckK 3 4 0 t3_4 t3_5 h4 A179967SmallN0to3.chk_3_4
  have h6 := evalTree_of_treeStepCheckK 3 5 0 t3_5 t3_6 h5 A179967SmallN0to3.chk_3_5
  have h7 := evalTree_of_treeStepCheckK 3 6 0 t3_6 t3_7 h6 A179967SmallN0to3.chk_3_6
  have h8 := evalTree_of_treeStepCheckK 3 7 0 t3_7 t3_8 h7 A179967SmallN0to3.chk_3_7
  have h9 := evalTree_of_treeStepCheckK 3 8 0 t3_8 t3_9 h8 A179967SmallN0to3.chk_3_8
  have h10 := evalTree_of_treeStepCheckK 3 9 0 t3_9 t3_10 h9 A179967SmallN0to3.chk_3_9
  have h11 := evalTree_of_treeStepCheckK 3 10 0 t3_10 t3_11 h10 A179967SmallN0to3.chk_3_10
  have h12 := evalTree_of_treeStepCheckK 3 11 0 t3_11 t3_12 h11 A179967SmallN0to3.chk_3_11
  have h13 := evalTree_of_treeStepCheckK 3 12 0 t3_12 t3_13 h12 A179967SmallN0to3.chk_3_12
  have h14 := evalTree_of_treeStepCheckK 3 13 0 t3_13 t3_14 h13 A179967SmallN0to3.chk_3_13
  have h15 := evalTree_of_treeStepCheckK 3 14 0 t3_14 (L 1 1634227958) h14 A179967SmallN0to3.chk_3_14
  exact a_eq_of_final_tree 3 1634227958 h15



theorem a_4 : OMA.S_oeis_a179967.a 4 = 32096768008 := by
  have h0 := evalTree_init 4
  have h1 := evalTree_of_treeStepCheckK 4 0 0 (L 0 1) t4_1 h0 chk4_0
  have h2 := evalTree_of_treeStepCheckK 4 1 0 t4_1 t4_2 h1 chk4_1
  have h3 := evalTree_of_treeStepCheckK 4 2 0 t4_2 t4_3 h2 chk4_2
  have h4 := evalTree_of_treeStepCheckK 4 3 0 t4_3 t4_4 h3 chk4_3
  have h5 := evalTree_of_treeStepCheckK 4 4 0 t4_4 t4_5 h4 chk4_4
  have h6 := evalTree_of_treeStepCheckK 4 5 0 t4_5 t4_6 h5 chk4_5
  have h7 := evalTree_of_treeStepCheckK 4 6 0 t4_6 t4_7 h6 chk4_6
  have h8 := evalTree_of_treeStepCheckK 4 7 0 t4_7 t4_8 h7 chk4_7
  have h9 := evalTree_of_treeStepCheckK 4 8 0 t4_8 t4_9 h8 chk4_8
  have h10 := evalTree_of_treeStepCheckK 4 9 0 t4_9 t4_10 h9 chk4_9
  have h11 := evalTree_of_split2 4 10 1 2 780739210 12 q4_10_0 q4_10_1 p4_10_0 p4_10_1 t4_11 h10 chk4_10_0 chk4_10_1 chk4_10_m
  have h12 := evalTree_of_split4 4 11 1 2 728289930 63 11092810 10 47868060298 52 q4_11_0 q4_11_1 q4_11_2 q4_11_3 p4_11_0 p4_11_1 p4_11_2 p4_11_3 t4_12 h11 chk4_11_0 chk4_11_1 chk4_11_2 chk4_11_3 chk4_11_m
  have h13 := evalTree_of_split4 4 12 1 2 322486922 5880 3191434 40662 19564896906 4096 q4_12_0 q4_12_1 q4_12_2 q4_12_3 p4_12_0 p4_12_1 p4_12_2 p4_12_3 t4_13 h12 chk4_12_0 chk4_12_1 chk4_12_2 chk4_12_3 chk4_12_m
  have h14 := evalTree_of_split2 4 13 1 2 7119498 234035 q4_13_0 q4_13_1 p4_13_0 p4_13_1 t4_14 h13 chk4_13_0 chk4_13_1 chk4_13_m
  have h15 := evalTree_of_treeStepCheckK 4 14 0 t4_14 t4_15 h14 chk4_14
  have h16 := evalTree_of_treeStepCheckK 4 15 0 t4_15 t4_16 h15 chk4_15
  have h17 := evalTree_of_treeStepCheckK 4 16 0 t4_16 (L 1 32096768008) h16 chk4_16
  exact a_eq_of_final_tree 4 32096768008 h17

end A179967TreeDP4

theorem A179967TreeDP4.r1_h1 : OMA.R_oeis_a179967_R1.H1 :=
  ⟨A179967TreeDP4.a_0, A179967TreeDP4.a_1, A179967TreeDP4.a_2, A179967TreeDP4.a_3⟩

theorem A179967TreeDP4.r1_h2 : OMA.R_oeis_a179967_R1.H2 :=
  A179967TreeDP4.a_4
