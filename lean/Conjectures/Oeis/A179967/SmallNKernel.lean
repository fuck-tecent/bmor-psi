noncomputable section

namespace A179967SmallNKernel

noncomputable def forceNat {α : Type} (f : Nat → α) : Nat → α
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp]
theorem forceNat_eq {α : Type} (f : Nat → α) (n : Nat) : forceNat f n = f n := by
  cases n <;> rfl

noncomputable def delayNewSig (n s : Nat) : Nat :=
  if Nat.blt (s + n + 1) (2 * n + 9) then n + 1 else 0


/-- Single-pass zero-ite pruning check. -/
noncomputable def scanKeepK : List (Nat × Nat) → Nat → Nat → Nat → Bool → Bool → Nat → Bool
  | [], len, ch0, ct0, has00, isFinal, maxLen =>
      match Nat.ble ch0 1 with
      | false => false
      | true =>
          match Nat.ble ct0 1 with
          | false => false
          | true =>
              match Nat.ble len maxLen with
              | false => false
              | true =>
                  match has00 with
                  | false => true
                  | true =>
                      match isFinal with
                      | true => Nat.beq len 1
                      | false => false
  | (a, b) :: rest, len, ch0, ct0, has00, isFinal, maxLen =>
      match Nat.beq a 0 with
      | true =>
          match Nat.beq b 0 with
          | true => scanKeepK rest (Nat.add len 1) (Nat.add ch0 1) (Nat.add ct0 1) true isFinal maxLen
          | false => scanKeepK rest (Nat.add len 1) (Nat.add ch0 1) ct0 has00 isFinal maxLen
      | false =>
          match Nat.beq b 0 with
          | true => scanKeepK rest (Nat.add len 1) ch0 (Nat.add ct0 1) has00 isFinal maxLen
          | false => scanKeepK rest (Nat.add len 1) ch0 ct0 has00 isFinal maxLen


/-- Zero-ite pair insertion sort. -/
noncomputable def pairLeK (p q : Nat × Nat) : Bool :=
  match Nat.blt p.1 q.1 with
  | true => true
  | false =>
      match Nat.beq p.1 q.1 with
      | true => Nat.ble p.2 q.2
      | false => false


noncomputable def insertPairK (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: qs =>
      match pairLeK p q with
      | true => p :: q :: qs
      | false => q :: insertPairK p qs


noncomputable def sortPairsK : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => insertPairK p (sortPairsK ps)


/-- Reversible zero-typeclass base-64 state packing for signatures `< 7` and length `≤ 12`. -/
noncomputable def unpackAuxK : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, k =>
      match Nat.beq k 0 with
      | true => []
      | false =>
          forceNat (fun c =>
            forceNat (fun a =>
              forceNat (fun b =>
                (a, b) :: forceNat (unpackAuxK fuel) (Nat.shiftRight k 6))
              (Nat.land c 7))
            (Nat.shiftRight c 3))
          (Nat.sub (Nat.land k 63) 1)


noncomputable def unpackState (k : Nat) : List (Nat × Nat) := unpackAuxK 12 k


noncomputable def packCheckedK : Nat → List (Nat × Nat) → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | fuel + 1, (a, b) :: rest =>
      match Nat.blt a 7 with
      | false => none
      | true =>
          match Nat.blt b 7 with
          | false => none
          | true =>
              match packCheckedK fuel rest with
              | some k => forceNat some (Nat.add (Nat.add (Nat.shiftLeft a 3) (Nat.add b 1)) (Nat.shiftLeft k 6))
              | none => none


/-- Balanced binary search tree of `(packedKey, weight)` pairs. -/
inductive DistTree where
  | empty : DistTree
  | node : Nat → Nat → DistTree → DistTree → DistTree


abbrev E : DistTree := .empty

abbrev L (k w : Nat) : DistTree := .node k w .empty .empty

abbrev N (k w : Nat) (l r : DistTree) : DistTree := .node k w l r


noncomputable def DistTree.toList : DistTree → List (List (Nat × Nat) × Nat)
  | .empty => []
  | .node k w l r => (unpackState k, w) :: (l.toList ++ r.toList)


noncomputable def zeroTree : DistTree → DistTree
  | .empty => .empty
  | .node k _ l r => .node k 0 (zeroTree l) (zeroTree r)


noncomputable def treeEqK : DistTree → DistTree → Bool
  | .empty, .empty => true
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2 =>
      match Nat.beq k1 k2 with
      | false => false
      | true =>
          match Nat.beq w1 w2 with
          | false => false
          | true =>
              match treeEqK l1 l2 with
              | false => false
              | true => treeEqK r1 r2
  | _, _ => false


noncomputable def addToTreeK (k w : Nat) : DistTree → Option DistTree
  | .empty => none
  | .node k0 w0 l r =>
      match Nat.beq k k0 with
      | true => forceNat (fun sw => some (.node k0 sw l r)) (Nat.add w0 w)
      | false =>
          match Nat.ble k k0 with
          | true =>
              match addToTreeK k w l with
              | some l' => some (.node k0 w0 l' r)
              | none => none
          | false =>
              match addToTreeK k w r with
              | some r' => some (.node k0 w0 l r')
              | none => none


noncomputable def mergeTreesK : DistTree → DistTree → Option DistTree
  | .empty, .empty => some .empty
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2 =>
      match Nat.beq k1 k2 with
      | false => none
      | true =>
          match mergeTreesK l1 l2 with
          | none => none
          | some l' =>
              match mergeTreesK r1 r2 with
              | none => none
              | some r' => forceNat (fun sw => some (.node k1 sw l' r')) (Nat.add w1 w2)
  | _, _ => none


/-- Run-length encoding of pairs for multiplicity-grouped transitions. -/
noncomputable def rleAuxK (p : Nat × Nat) (c : Nat) : List (Nat × Nat) → List ((Nat × Nat) × Nat)
  | [] => [(p, c)]
  | q :: qs =>
      match Nat.beq p.1 q.1 with
      | true =>
          match Nat.beq p.2 q.2 with
          | true => rleAuxK p (Nat.add c 1) qs
          | false => (p, c) :: rleAuxK q 1 qs
      | false => (p, c) :: rleAuxK q 1 qs


noncomputable def rlePairsK : List (Nat × Nat) → List ((Nat × Nat) × Nat)
  | [] => []
  | p :: ps => rleAuxK p 1 ps


noncomputable def delayNextK (isLast : Bool) : Nat → Nat
  | 0 => 0
  | 1 => match isLast with | true => 0 | false => 1
  | k + 2 => k + 1


noncomputable def repConsK (x : Nat × Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | c + 1, acc => x :: repConsK x c acc


noncomputable def expandRemapK (isLast : Bool) : List ((Nat × Nat) × Nat) → List (Nat × Nat)
  | [] => []
  | ((a, b), c) :: rest =>
      repConsK (delayNextK isLast a, delayNextK isLast b) c (expandRemapK isLast rest)


noncomputable def rleSelectOneK (pred : (Nat × Nat) → Bool) :
    List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat × List ((Nat × Nat) × Nat))
  | [] => []
  | (p, c) :: rest =>
      let tailRes := (rleSelectOneK pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))
      match pred p with
      | false => tailRes
      | true =>
          match c with
          | 0 => tailRes
          | 1 => (p, 1, rest) :: tailRes
          | c' + 2 => (p, c' + 2, (p, c' + 1) :: rest) :: tailRes


noncomputable def addCandK (isLast : Bool) (maxLen : Nat) (st : List (Nat × Nat)) (w : Nat)
    (acc : Option DistTree) : Option DistTree :=
  match acc with
  | none => none
  | some t =>
      match scanKeepK st 0 0 0 false isLast maxLen with
      | false => some t
      | true =>
          match packCheckedK 12 (sortPairsK st) with
          | some k => forceNat (fun w' => addToTreeK k w' t) w
          | none => none


/-- Direct streaming transition folder (ZERO intermediate list append, ZERO `ite`). -/
noncomputable def foldAppendK (isLast : Bool) (wft maxLen w : Nat) :
    List ((Nat × Nat) × Nat × List ((Nat × Nat) × Nat)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldAppendK isLast wft maxLen w rest
        (addCandK isLast maxLen ((delayNextK isLast x.1.1, wft) :: expandRemapK isLast x.2.2)
          (Nat.mul w x.2.1) acc)


noncomputable def foldPrependK (isLast : Bool) (wft maxLen w : Nat) :
    List ((Nat × Nat) × Nat × List ((Nat × Nat) × Nat)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldPrependK isLast wft maxLen w rest
        (addCandK isLast maxLen ((wft, delayNextK isLast x.1.2) :: expandRemapK isLast x.2.2)
          (Nat.mul w x.2.1) acc)


noncomputable def foldMergeInnerK (isLast : Bool) (maxLen w a1 c1 : Nat) :
    List ((Nat × Nat) × Nat × List ((Nat × Nat) × Nat)) → Option DistTree → Option DistTree
  | [], acc => acc
  | y :: rest, acc =>
      foldMergeInnerK isLast maxLen w a1 c1 rest
        (addCandK isLast maxLen ((a1, delayNextK isLast y.1.2) :: expandRemapK isLast y.2.2)
          (Nat.mul w (Nat.mul c1 y.2.1)) acc)


noncomputable def foldMergeK (isLast : Bool) (maxLen w : Nat) :
    List ((Nat × Nat) × Nat × List ((Nat × Nat) × Nat)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldMergeK isLast maxLen w rest
        (foldMergeInnerK isLast maxLen w (delayNextK isLast x.1.1) x.2.1
          (rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2) acc)


noncomputable def stepRLEK (isLast : Bool) (wft maxLen w : Nat) (rle : List ((Nat × Nat) × Nat))
    (acc : Option DistTree) : Option DistTree :=
  let acc1 := addCandK isLast maxLen ((wft, wft) :: expandRemapK isLast rle) w acc
  let selT := rleSelectOneK (fun p => Nat.beq p.2 1) rle
  let selH := rleSelectOneK (fun p => Nat.beq p.1 1) rle
  let acc2 := foldAppendK isLast wft maxLen w selT acc1
  let acc3 := foldPrependK isLast wft maxLen w selH acc2
  foldMergeK isLast maxLen w selT acc3


noncomputable def stepNodeK (isLast : Bool) (wft maxLen k w : Nat) (acc : Option DistTree) : Option DistTree :=
  stepRLEK isLast wft maxLen w (rlePairsK (unpackState k)) acc


/-- Balanced-tree fold and divide-and-conquer fold. -/
noncomputable def foldTree (f : Nat → Nat → Option DistTree → Option DistTree) :
    DistTree → Option DistTree → Option DistTree
  | .empty, acc => acc
  | .node k w l r, acc => foldTree f r (f k w (foldTree f l acc))


noncomputable def foldTreeDCK (f : Nat → Nat → Option DistTree → Option DistTree) (z : DistTree) :
    Nat → DistTree → Option DistTree
  | 0, src => foldTree f src (some z)
  | _ + 1, .empty => some z
  | d + 1, .node k w l r =>
      match foldTreeDCK f z d l with
      | none => none
      | some tl =>
          match foldTreeDCK f z d r with
          | none => none
          | some tr =>
              match mergeTreesK tl tr with
              | none => none
              | some tm => f k w (some tm)


noncomputable def treeStepCheckK (n s d : Nat) (prev target : DistTree) : Bool :=
  let m := 2 * n + 9
  let isFinal := Nat.beq (s + 1) m
  let maxLen := 1 + (m - (s + 1)) - 2 * (n + 1 - (s + 1))
  match foldTreeDCK (stepNodeK isFinal (delayNewSig n s) maxLen) (zeroTree target) d prev with
  | some res => treeEqK res target
  | none => false


/-- Sparse chunk-tree adder into a target skeleton (for low-RAM chunked verification). -/
noncomputable def addNodeIntoK (k w : Nat) (acc : Option DistTree) : Option DistTree :=
  match acc with
  | none => none
  | some t => addToTreeK k w t


noncomputable def addIntoZero (d : Nat) (src tgt : DistTree) : Option DistTree :=
  foldTreeDCK addNodeIntoK (zeroTree tgt) d src


noncomputable def sumTrees2Check (d : Nat) (p0 p1 tgt : DistTree) : Bool :=
  match addIntoZero d p0 tgt with
  | none => false
  | some t0 =>
      match addIntoZero d p1 tgt with
      | none => false
      | some t1 =>
          match mergeTreesK t0 t1 with
          | none => false
          | some res => treeEqK res tgt


noncomputable def sumTrees4Check (d : Nat) (p0 p1 p2 p3 tgt : DistTree) : Bool :=
  match addIntoZero d p0 tgt with
  | none => false
  | some t0 =>
      match addIntoZero d p1 tgt with
      | none => false
      | some t1 =>
          match mergeTreesK t0 t1 with
          | none => false
          | some t01 =>
              match addIntoZero d p2 tgt with
              | none => false
              | some t2 =>
                  match addIntoZero d p3 tgt with
                  | none => false
                  | some t3 =>
                      match mergeTreesK t2 t3 with
                      | none => false
                      | some t23 =>
                          match mergeTreesK t01 t23 with
                          | none => false
                          | some res => treeEqK res tgt

end A179967SmallNKernel
