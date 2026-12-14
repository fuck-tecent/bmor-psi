import Conjectures.PlanarJacobian.WindowBranch1Certificate.EvalSystem
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Elimination
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ChartTransfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto

namespace B1Mod2053
open Polynomial B1Poly5 B1Poly4 B1EvalSystem B1Elimination W2BranchTerminal

abbrev Zp := ZMod 2053
instance instPrime2053 : Fact (Nat.Prime 2053) := ⟨by norm_num⟩

-- ============================================================================
-- 1. Computable List Zp operations (small deg ≤ 6 degenerate check)
-- ============================================================================

def addL : List Zp → List Zp → List Zp
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def negL : List Zp → List Zp := List.map (- ·)

def subL (a b : List Zp) : List Zp := addL a (negL b)

def scL (c : Zp) : List Zp → List Zp := List.map (c * ·)

def mulL : List Zp → List Zp → List Zp
  | [], _ => []
  | a :: as, b => addL (scL a b) (0 :: mulL as b)

def isZeroList (l : List Zp) : Bool := l.all (· == 0)

def eqPolyList (a b : List Zp) : Bool := isZeroList (subL a b)

def isOneList : List Zp → Bool
  | [] => false
  | c :: rest => (c == 1) && isZeroList rest

def checkBezout (m n : ℕ) (v w a b : List Zp) : Bool :=
  (v.length == m + 1) && (w.length == n + 1) &&
  (v.getD m 0 != 0) && (w.getD n 0 != 0) &&
  isOneList (addL (mulL a v) (mulL b w))

-- Computable degenerate polynomials Pdeg, Qdeg as List Zp
def homCoeff (c0 c1 : Zp) (er _eh : ℕ) (coeff : Zp) : Zp :=
  coeff * (-c0) ^ er * c1 ^ (7 - er)

def hb1L (f : G5 Zp) : List Zp :=
  let c0 := f.c11; let c1 := f.c17
  [homCoeff c0 c1 0 0 f.c6 + homCoeff c0 c1 1 0 f.c10 + homCoeff c0 c1 2 0 f.c15,
   homCoeff c0 c1 0 1 f.c16]

def hb0L (f : G5 Zp) : List Zp :=
  let c0 := f.c11; let c1 := f.c17
  [homCoeff c0 c1 0 0 f.c0 + homCoeff c0 c1 1 0 f.c1 + homCoeff c0 c1 2 0 f.c2 +
   homCoeff c0 c1 3 0 f.c4 + homCoeff c0 c1 4 0 f.c7 + homCoeff c0 c1 5 0 f.c12,
   homCoeff c0 c1 0 1 f.c3 + homCoeff c0 c1 1 1 f.c5 + homCoeff c0 c1 2 1 f.c8 + homCoeff c0 c1 3 1 f.c13,
   homCoeff c0 c1 0 2 f.c9 + homCoeff c0 c1 1 2 f.c14]

def h6a1L (c0 c1 : Zp) (f : G6 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c11 + homCoeff c0 c1 1 0 f.c17 + homCoeff c0 c1 2 0 f.c25,
   homCoeff c0 c1 0 1 f.c26]

def h6q2L (c0 c1 : Zp) (f : G6 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c24]

def h6q1L (c0 c1 : Zp) (f : G6 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c6 + homCoeff c0 c1 1 0 f.c10 + homCoeff c0 c1 2 0 f.c15 + homCoeff c0 c1 3 0 f.c22,
   homCoeff c0 c1 0 1 f.c16 + homCoeff c0 c1 1 1 f.c23]

def h6q0L (c0 c1 : Zp) (f : G6 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c0 + homCoeff c0 c1 1 0 f.c1 + homCoeff c0 c1 2 0 f.c2 +
   homCoeff c0 c1 3 0 f.c4 + homCoeff c0 c1 4 0 f.c7 + homCoeff c0 c1 5 0 f.c12 + homCoeff c0 c1 6 0 f.c18,
   homCoeff c0 c1 0 1 f.c3 + homCoeff c0 c1 1 1 f.c5 + homCoeff c0 c1 2 1 f.c8 +
   homCoeff c0 c1 3 1 f.c13 + homCoeff c0 c1 4 1 f.c19,
   homCoeff c0 c1 0 2 f.c9 + homCoeff c0 c1 1 2 f.c14 + homCoeff c0 c1 2 2 f.c20,
   homCoeff c0 c1 0 3 f.c21]

def h7a1L (c0 c1 : Zp) (f : G7 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c11 + homCoeff c0 c1 1 0 f.c17 + homCoeff c0 c1 2 0 f.c25 + homCoeff c0 c1 3 0 f.c35,
   homCoeff c0 c1 0 1 f.c26 + homCoeff c0 c1 1 1 f.c36]

def h7d1L (c0 c1 : Zp) (f : G7 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c6 + homCoeff c0 c1 1 0 f.c10 + homCoeff c0 c1 2 0 f.c15 +
   homCoeff c0 c1 3 0 f.c22 + homCoeff c0 c1 4 0 f.c31,
   homCoeff c0 c1 0 1 f.c16 + homCoeff c0 c1 1 1 f.c23 + homCoeff c0 c1 2 1 f.c32,
   homCoeff c0 c1 0 2 f.c33]

def h7d0L (c0 c1 : Zp) (f : G7 Zp) : List Zp :=
  [homCoeff c0 c1 0 0 f.c0 + homCoeff c0 c1 1 0 f.c1 + homCoeff c0 c1 2 0 f.c2 +
   homCoeff c0 c1 3 0 f.c4 + homCoeff c0 c1 4 0 f.c7 + homCoeff c0 c1 5 0 f.c12 +
   homCoeff c0 c1 6 0 f.c18 + homCoeff c0 c1 7 0 f.c27,
   homCoeff c0 c1 0 1 f.c3 + homCoeff c0 c1 1 1 f.c5 + homCoeff c0 c1 2 1 f.c8 +
   homCoeff c0 c1 3 1 f.c13 + homCoeff c0 c1 4 1 f.c19 + homCoeff c0 c1 5 1 f.c28,
   homCoeff c0 c1 0 2 f.c9 + homCoeff c0 c1 1 2 f.c14 + homCoeff c0 c1 2 2 f.c20 + homCoeff c0 c1 3 2 f.c29,
   homCoeff c0 c1 0 3 f.c21 + homCoeff c0 c1 1 3 f.c30]

def pdegL (o : SysOut Zp) : List Zp :=
  let c0 := o.f1.c11; let c1 := o.f1.c17
  let h1 := mkH1 o.f2 o.f3
  let b1 := hb1L o.f1; let b0 := hb0L o.f1
  let A1 := h6a1L c0 c1 o.f2; let q2 := h6q2L c0 c1 o.f2; let q1 := h6q1L c0 c1 o.f2; let q0 := h6q0L c0 c1 o.f2
  let B1 := h6a1L c0 c1 h1; let d1 := h6q1L c0 c1 h1; let d0 := h6q0L c0 c1 h1
  addL (subL (mulL (negL (mulL B1 q2)) (mulL b0 b0))
             (mulL (mulL (subL (mulL A1 d1) (mulL B1 q1)) b0) b1))
       (mulL (subL (mulL A1 d0) (mulL B1 q0)) (mulL b1 b1))

def qdegL (o : SysOut Zp) : List Zp :=
  let c0 := o.f1.c11; let c1 := o.f1.c17
  let h2 := mkH2 o.f2 o.g1 o.g2
  let b1 := hb1L o.f1; let b0 := hb0L o.f1
  let A1 := h6a1L c0 c1 o.f2; let q2 := h6q2L c0 c1 o.f2; let q1 := h6q1L c0 c1 o.f2; let q0 := h6q0L c0 c1 o.f2
  let C1 := h7a1L c0 c1 h2; let d1 := h7d1L c0 c1 h2; let d0 := h7d0L c0 c1 h2
  addL (subL (mulL (negL (mulL C1 q2)) (mulL b0 b0))
             (mulL (mulL (subL (mulL A1 d1) (mulL C1 q1)) b0) b1))
       (mulL (subL (mulL A1 d0) (mulL C1 q0)) (mulL b1 b1))

-- ============================================================================
-- 2. Pure-Nat mod-2053 polynomial ops, Euclidean resultant & 4-way Horner
-- ============================================================================

def addN : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => ((x + y) % 2053) :: addN xs ys

def negN : List ℕ → List ℕ := List.map (fun x => (2053 - x % 2053) % 2053)

def subN (a b : List ℕ) : List ℕ := addN a (negN b)

def scN (c : ℕ) : List ℕ → List ℕ := List.map (fun x => (c * x) % 2053)

def mulN : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => addN (scN a b) (0 :: mulN as b)

def eqPolyN (a b : List ℕ) : Bool := (subN a b).all (fun x => x % 2053 == 0)

def powModN (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (a * powModN a n) % 2053

-- 15-element blocked Horner evaluation mod 2053 (uses direct Nat ops, depth ≤ 21!)
def val15 (x : ℕ) : List ℕ → ℕ :=
  List.foldr (fun a acc => Nat.mod (Nat.add a (Nat.mul x acc)) 2053) 0

def pow15 (x : ℕ) : ℕ :=
  let x2 := Nat.mod (Nat.mul x x) 2053
  let x4 := Nat.mod (Nat.mul x2 x2) 2053
  let x8 := Nat.mod (Nat.mul x4 x4) 2053
  Nat.mod (Nat.mul (Nat.mul (Nat.mul x8 x4) x2) x) 2053

def valBlocks (x : ℕ) (bs : List (List ℕ)) : ℕ :=
  let p15 := pow15 x
  bs.foldr (fun blk acc => Nat.mod (Nat.add (val15 x blk) (Nat.mul p15 acc)) 2053) 0

def checkRangeN (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f lo && checkRangeN f (lo + 1) n

def checkBlocksLen (d : ℕ) : List (List ℕ) → Bool
  | [] => false
  | [b] => Nat.ble d 14 && (b.length == d + 1)
  | b :: c :: rest => (b.length == 15) && Nat.ble 15 d && checkBlocksLen (d - 15) (c :: rest)

def blocksLastCoeff : List (List ℕ) → ℕ
  | [] => 0
  | [b] => b.getD (b.length - 1) 0
  | _ :: c :: rest => blocksLastCoeff (c :: rest)

-- Pure-Nat evaluation of U0..U3 at r0 (using precomputed h1, h2, h3!)
def p_a11AtN (f : G5 Zp) (r0 : ℕ) : List ℕ :=
  [(f.c11.val + f.c17.val * r0) % 2053]

def p_b1AtN (f : G5 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053
  [(f.c6.val + f.c10.val * r0 + f.c15.val * r2) % 2053, f.c16.val]

def p_b0AtN (f : G5 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053
  let r4 := (r3 * r0) % 2053; let r5 := (r4 * r0) % 2053
  [(f.c0.val + f.c1.val * r0 + f.c2.val * r2 + f.c4.val * r3 + f.c7.val * r4 + f.c12.val * r5) % 2053,
   (f.c3.val + f.c5.val * r0 + f.c8.val * r2 + f.c13.val * r3) % 2053,
   (f.c9.val + f.c14.val * r0) % 2053]

def p6_a1AtN (f : G6 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053
  [(f.c11.val + f.c17.val * r0 + f.c25.val * r2) % 2053, f.c26.val]

def p6_q2AtN (f : G6 Zp) : List ℕ := [f.c24.val]

def p6_q1AtN (f : G6 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053
  [(f.c6.val + f.c10.val * r0 + f.c15.val * r2 + f.c22.val * r3) % 2053,
   (f.c16.val + f.c23.val * r0) % 2053]

def p6_q0AtN (f : G6 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053
  let r4 := (r3 * r0) % 2053; let r5 := (r4 * r0) % 2053; let r6 := (r5 * r0) % 2053
  [(f.c0.val + f.c1.val * r0 + f.c2.val * r2 + f.c4.val * r3 + f.c7.val * r4 + f.c12.val * r5 + f.c18.val * r6) % 2053,
   (f.c3.val + f.c5.val * r0 + f.c8.val * r2 + f.c13.val * r3 + f.c19.val * r4) % 2053,
   (f.c9.val + f.c14.val * r0 + f.c20.val * r2) % 2053,
   f.c21.val]

def p7_a1AtN (f : G7 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053
  [(f.c11.val + f.c17.val * r0 + f.c25.val * r2 + f.c35.val * r3) % 2053,
   (f.c26.val + f.c36.val * r0) % 2053]

def p7_d1AtN (f : G7 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053; let r4 := (r3 * r0) % 2053
  [(f.c6.val + f.c10.val * r0 + f.c15.val * r2 + f.c22.val * r3 + f.c31.val * r4) % 2053,
   (f.c16.val + f.c23.val * r0 + f.c32.val * r2) % 2053,
   f.c33.val]

def p7_d0AtN (f : G7 Zp) (r0 : ℕ) : List ℕ :=
  let r2 := (r0 * r0) % 2053; let r3 := (r2 * r0) % 2053
  let r4 := (r3 * r0) % 2053; let r5 := (r4 * r0) % 2053
  let r6 := (r5 * r0) % 2053; let r7 := (r6 * r0) % 2053
  [(f.c0.val + f.c1.val * r0 + f.c2.val * r2 + f.c4.val * r3 + f.c7.val * r4 + f.c12.val * r5 + f.c18.val * r6 + f.c27.val * r7) % 2053,
   (f.c3.val + f.c5.val * r0 + f.c8.val * r2 + f.c13.val * r3 + f.c19.val * r4 + f.c28.val * r5) % 2053,
   (f.c9.val + f.c14.val * r0 + f.c20.val * r2 + f.c29.val * r3) % 2053,
   (f.c21.val + f.c30.val * r0) % 2053]

def ulinN (a11 b1 b0 a1i di1 di0 a1j dj1 dj0 : List ℕ) : List ℕ :=
  addN (addN (mulN a11 (subN (mulN di1 dj0) (mulN di0 dj1)))
             (mulN b1 (subN (mulN a1j di0) (mulN a1i dj0))))
       (mulN b0 (subN (mulN a1i dj1) (mulN a1j di1)))

def u0AtN (f1 : G5 Zp) (f2 h1 : G6 Zp) (r0 : ℕ) : List ℕ :=
  let a11 := p_a11AtN f1 r0; let b1 := p_b1AtN f1 r0; let b0 := p_b0AtN f1 r0
  let a1q := p6_a1AtN f2 r0; let q2 := p6_q2AtN f2; let q1 := p6_q1AtN f2 r0; let q0 := p6_q0AtN f2 r0
  let a1h := p6_a1AtN h1 r0; let d1 := p6_q1AtN h1 r0; let d0 := p6_q0AtN h1 r0
  let C1 := subN (mulN a11 d1) (mulN a1h b1)
  let C0 := subN (mulN a11 d0) (mulN a1h b0)
  addN (addN (subN (mulN q2 (mulN C0 C0)) (mulN (mulN q1 C0) C1))
             (mulN q0 (mulN C1 C1)))
       (mulN (mulN a1q C1) (subN (mulN b1 d0) (mulN b0 d1)))

def u1AtN (f1 : G5 Zp) (h1 : G6 Zp) (h2 : G7 Zp) (r0 : ℕ) : List ℕ :=
  ulinN (p_a11AtN f1 r0) (p_b1AtN f1 r0) (p_b0AtN f1 r0)
    (p6_a1AtN h1 r0) (p6_q1AtN h1 r0) (p6_q0AtN h1 r0)
    (p7_a1AtN h2 r0) (p7_d1AtN h2 r0) (p7_d0AtN h2 r0)

def u2AtN (f1 : G5 Zp) (h1 : G6 Zp) (h3 : G7 Zp) (r0 : ℕ) : List ℕ :=
  ulinN (p_a11AtN f1 r0) (p_b1AtN f1 r0) (p_b0AtN f1 r0)
    (p6_a1AtN h1 r0) (p6_q1AtN h1 r0) (p6_q0AtN h1 r0)
    (p7_a1AtN h3 r0) (p7_d1AtN h3 r0) (p7_d0AtN h3 r0)

def u3AtN (f1 : G5 Zp) (h2 h3 : G7 Zp) (r0 : ℕ) : List ℕ :=
  ulinN (p_a11AtN f1 r0) (p_b1AtN f1 r0) (p_b0AtN f1 r0)
    (p7_a1AtN h2 r0) (p7_d1AtN h2 r0) (p7_d0AtN h2 r0)
    (p7_a1AtN h3 r0) (p7_d1AtN h3 r0) (p7_d0AtN h3 r0)

abbrev EuclidTrace := List (ℕ × List ℕ × List ℕ)

def evalEuclidN : EuclidTrace → ℕ → ℕ → List ℕ → List ℕ → Option ℕ
  | [], m, n, _, g => if n == 0 then some (powModN (g.getD 0 0) m) else none
  | step :: rest, m, n, f, g =>
    let k := step.1
    let q := step.2.1
    let r := step.2.2
    if Nat.ble k m && Nat.ble n m && Nat.ble q.length (m - n + 1) &&
       Nat.ble r.length (k + 1) && eqPolyN f (addN r (mulN g q)) then
      let dk := m - k
      let gn := powModN (g.getD n 0) dk
      let fac := if (n * m) % 2 == 0 then gn else (2053 - gn % 2053) % 2053
      match evalEuclidN rest n k g r with
      | none => none
      | some sub => some ((fac * sub) % 2053)
    else none

def checkEuclidChunk (m n : ℕ) (mkFG : ℕ → List ℕ × List ℕ) (v : List (List ℕ))
    (lo : ℕ) : List EuclidTrace → Bool
  | [] => true
  | tr :: trs =>
    let p := mkFG lo
    (evalEuclidN tr m n p.1 p.2 == some (valBlocks lo v)) &&
    checkEuclidChunk m n mkFG v (lo + 1) trs

def checkEuclidChunkLen (m n : ℕ) (mkFG : ℕ → List ℕ × List ℕ) (v : List (List ℕ))
    (lo len : ℕ) (trs : List EuclidTrace) : Bool :=
  (trs.length == len) && checkEuclidChunk m n mkFG v lo trs

def checkBezoutMetaN (m n : ℕ) (v w a b : List (List ℕ)) : Bool :=
  checkBlocksLen m v && checkBlocksLen n w &&
  checkBlocksLen (n - 1) a && checkBlocksLen (m - 1) b &&
  (blocksLastCoeff v % 2053 != 0) && (blocksLastCoeff w % 2053 != 0)

def checkBezoutEvalRange (v w a b : List (List ℕ)) (lo len : ℕ) : Bool :=
  checkRangeN (fun k =>
    Nat.mod (Nat.add (Nat.mul (valBlocks k a) (valBlocks k v))
                     (Nat.mul (valBlocks k b) (valBlocks k w))) 2053 == 1) lo len

-- ============================================================================
-- 3. Noncomputable polynomial bridges (List Zp and List ℕ)
-- ============================================================================

noncomputable section

def ofList : List Zp → Zp[X]
  | [] => 0
  | a :: as => C a + X * ofList as

theorem coeff_ofList : ∀ (l : List Zp) (k : ℕ), (ofList l).coeff k = l.getD k 0
  | [], _ => by simp [ofList]
  | _ :: _, 0 => by simp [ofList]
  | _ :: as, k + 1 => by simp [ofList, coeff_ofList as k]

theorem ofList_addL : ∀ (a b : List Zp), ofList (addL a b) = ofList a + ofList b
  | [], b => by simp [addL, ofList]
  | _ :: _, [] => by simp [addL, ofList]
  | _ :: xs, _ :: ys => by simp only [addL, ofList, ofList_addL xs ys, map_add]; ring

theorem ofList_negL : ∀ (a : List Zp), ofList (negL a) = -ofList a
  | [] => by simp [negL, ofList]
  | _ :: xs => by
    simp only [negL, List.map_cons, ofList, map_neg]
    rw [show List.map (- ·) xs = negL xs from rfl, ofList_negL xs]; ring

theorem ofList_subL (a b : List Zp) : ofList (subL a b) = ofList a - ofList b := by
  rw [subL, ofList_addL, ofList_negL, sub_eq_add_neg]

theorem ofList_scL (c : Zp) : ∀ (a : List Zp), ofList (scL c a) = C c * ofList a
  | [] => by simp [scL, ofList]
  | _ :: xs => by
    simp only [scL, List.map_cons, ofList, map_mul]
    rw [show List.map (c * ·) xs = scL c xs from rfl, ofList_scL c xs]; ring

theorem ofList_mulL : ∀ (a b : List Zp), ofList (mulL a b) = ofList a * ofList b
  | [], _ => by simp [mulL, ofList]
  | _ :: as, b => by
    simp only [mulL, ofList_addL, ofList_scL, ofList, ofList_mulL as b, map_zero, zero_add]
    ring

theorem ofList_eq_zero_of_isZeroList : ∀ (l : List Zp), isZeroList l = true → ofList l = 0
  | [], _ => rfl
  | _ :: xs, h => by
    simp only [isZeroList, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [ofList, h.1, ofList_eq_zero_of_isZeroList xs h.2]

theorem ofList_eq_of_eqPolyList (a b : List Zp) (h : eqPolyList a b = true) :
    ofList a = ofList b := by
  have h0 := ofList_eq_zero_of_isZeroList (subL a b) h
  rw [ofList_subL] at h0
  exact sub_eq_zero.mp h0

theorem ofList_eq_one_of_isOneList : ∀ (l : List Zp), isOneList l = true → ofList l = 1
  | [], h => by simp [isOneList] at h
  | _ :: rest, h => by
    simp only [isOneList, Bool.and_eq_true, beq_iff_eq] at h
    simp [ofList, h.1, ofList_eq_zero_of_isZeroList rest h.2]

theorem natDegree_ofList_le (l : List Zp) (m : ℕ) (hlen : l.length = m + 1) :
    (ofList l).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem resultant_ne_zero_of_checkBezout (m n : ℕ) (v w a b : List Zp)
    (h : checkBezout m n v w a b = true) :
    (ofList v).resultant (ofList w) m n ≠ 0 := by
  simp only [checkBezout, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨hvlen, hwlen⟩, hvlc⟩, hwlc⟩, hbez⟩
  have dv : (ofList v).natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_ofList_le v m hvlen)
      (by rw [coeff_ofList]; exact hvlc)
  have dw : (ofList w).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_ofList_le w n hwlen)
      (by rw [coeff_ofList]; exact hwlc)
  have hcop : IsCoprime (ofList v) (ofList w) := by
    refine ⟨ofList a, ofList b, ?_⟩
    rw [← ofList_mulL, ← ofList_mulL, ← ofList_addL]
    exact ofList_eq_one_of_isOneList _ hbez
  simpa only [dv, dw] using Polynomial.resultant_ne_zero (ofList v) (ofList w) hcop

-- List ℕ bridge to Zp[X]
private theorem cast_negN (x : ℕ) : (((2053 - x % 2053) % 2053 : ℕ) : Zp) = -(x : Zp) := by
  rw [ZMod.natCast_mod]
  have hle : x % 2053 ≤ 2053 := Nat.le_of_lt (Nat.mod_lt x (by decide))
  rw [Nat.cast_sub hle, show ((2053 : ℕ) : Zp) = 0 by decide, zero_sub, ZMod.natCast_mod]

def ofListN : List ℕ → Zp[X]
  | [] => 0
  | a :: as => C (a : Zp) + X * ofListN as

theorem coeff_ofListN : ∀ (l : List ℕ) (k : ℕ), (ofListN l).coeff k = (l.getD k 0 : Zp)
  | [], _ => by simp [ofListN]
  | _ :: _, 0 => by simp [ofListN]
  | _ :: as, k + 1 => by simp [ofListN, coeff_ofListN as k]

theorem natDegree_ofListN_le (l : List ℕ) (m : ℕ) (hlen : l.length ≤ m + 1) :
    (ofListN l).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_ofListN, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  simp

theorem ofListN_addN : ∀ (a b : List ℕ), ofListN (addN a b) = ofListN a + ofListN b
  | [], b => by simp [addN, ofListN]
  | _ :: _, [] => by simp [addN, ofListN]
  | _ :: xs, _ :: ys => by
    simp only [addN, ofListN, ofListN_addN xs ys, ZMod.natCast_mod, Nat.cast_add, map_add]; ring

theorem ofListN_negN : ∀ (a : List ℕ), ofListN (negN a) = -ofListN a
  | [] => by simp [negN, ofListN]
  | _ :: xs => by
    simp only [negN, List.map_cons, ofListN, cast_negN, map_neg]
    rw [show List.map (fun x => (2053 - x % 2053) % 2053) xs = negN xs from rfl, ofListN_negN xs]
    ring

theorem ofListN_subN (a b : List ℕ) : ofListN (subN a b) = ofListN a - ofListN b := by
  rw [subN, ofListN_addN, ofListN_negN, sub_eq_add_neg]

theorem ofListN_scN (c : ℕ) : ∀ (a : List ℕ), ofListN (scN c a) = C (c : Zp) * ofListN a
  | [] => by simp [scN, ofListN]
  | _ :: xs => by
    simp only [scN, List.map_cons, ofListN, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [show List.map (fun x => (c * x) % 2053) xs = scN c xs from rfl, ofListN_scN c xs]; ring

theorem ofListN_mulN : ∀ (a b : List ℕ), ofListN (mulN a b) = ofListN a * ofListN b
  | [], _ => by simp [mulN, ofListN]
  | _ :: as, b => by
    simp only [mulN, ofListN_addN, ofListN_scN, ofListN, ofListN_mulN as b, Nat.cast_zero,
      map_zero, zero_add]
    ring

private theorem ofListN_eq_zero_of_all_mod : ∀ (l : List ℕ),
    l.all (fun x => x % 2053 == 0) = true → ofListN l = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : Zp) = 0 := by rw [← ZMod.natCast_mod, h.1]; rfl
    simp [ofListN, hx, ofListN_eq_zero_of_all_mod xs h.2]

theorem ofListN_eq_of_eqPolyN (a b : List ℕ) (h : eqPolyN a b = true) :
    ofListN a = ofListN b := by
  have h0 := ofListN_eq_zero_of_all_mod (subN a b) h
  rw [ofListN_subN] at h0
  exact sub_eq_zero.mp h0

theorem powModN_cast (a : ℕ) : ∀ (n : ℕ), ((powModN a n : ℕ) : Zp) = (a : Zp) ^ n
  | 0 => by simp [powModN]
  | n + 1 => by
    simp only [powModN, ZMod.natCast_mod, Nat.cast_mul, powModN_cast a n, pow_succ']

private theorem cast_nat_add (a b : ℕ) : ((Nat.add a b : ℕ) : Zp) = (a : Zp) + (b : Zp) :=
  Nat.cast_add a b
private theorem cast_nat_mul (a b : ℕ) : ((Nat.mul a b : ℕ) : Zp) = (a : Zp) * (b : Zp) :=
  Nat.cast_mul a b
private theorem cast_nat_mod (a : ℕ) : ((Nat.mod a 2053 : ℕ) : Zp) = (a : Zp) :=
  ZMod.natCast_mod a 2053

def ofBlocksN : List (List ℕ) → Zp[X]
  | [] => 0
  | b :: bs => ofListN b + X ^ 15 * ofBlocksN bs

theorem val15_eq_eval (x : ℕ) : ∀ (l : List ℕ), ((val15 x l : ℕ) : Zp) = (ofListN l).eval (x : Zp)
  | [] => by simp [val15, ofListN]
  | a :: as => by
    simp only [val15, List.foldr_cons, ofListN, cast_nat_mod, cast_nat_add, cast_nat_mul,
      eval_add, eval_C, eval_mul, eval_X]
    rw [show as.foldr (fun a acc => Nat.mod (Nat.add a (Nat.mul x acc)) 2053) 0 = val15 x as from rfl,
        val15_eq_eval x as]

theorem pow15_cast (x : ℕ) : ((pow15 x : ℕ) : Zp) = (x : Zp) ^ 15 := by
  unfold pow15
  dsimp only
  simp only [cast_nat_mod, cast_nat_mul]
  ring

theorem valBlocks_eq_eval (x : ℕ) :
    ∀ (bs : List (List ℕ)), ((valBlocks x bs : ℕ) : Zp) = (ofBlocksN bs).eval (x : Zp)
  | [] => by simp [valBlocks, ofBlocksN]
  | b :: bs => by
    simp only [valBlocks, List.foldr_cons, ofBlocksN, cast_nat_mod, cast_nat_add, cast_nat_mul,
      val15_eq_eval, pow15_cast, eval_add, eval_mul, eval_pow, eval_X]
    rw [show bs.foldr (fun blk acc => Nat.mod (Nat.add (val15 x blk) (Nat.mul (pow15 x) acc)) 2053) 0 =
        valBlocks x bs from rfl, valBlocks_eq_eval x bs]

theorem ofBlocksN_natDegree_and_coeff : ∀ (bs : List (List ℕ)) (d : ℕ),
    checkBlocksLen d bs = true →
    (ofBlocksN bs).natDegree ≤ d ∧ (ofBlocksN bs).coeff d = (blocksLastCoeff bs : Zp)
  | [], _, h => by simp [checkBlocksLen] at h
  | [b], d, h => by
    simp only [checkBlocksLen, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨_, hlen⟩
    simp only [ofBlocksN, mul_zero, add_zero, blocksLastCoeff, hlen, Nat.add_sub_cancel]
    exact ⟨natDegree_ofListN_le b d (by omega), coeff_ofListN b d⟩
  | b :: c :: rest, d, h => by
    simp only [checkBlocksLen, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hblen, hd15⟩, hrest⟩
    obtain ⟨hdeg, hcoeff⟩ := ofBlocksN_natDegree_and_coeff (c :: rest) (d - 15) hrest
    have hbdeg : (ofListN b).natDegree ≤ 14 := natDegree_ofListN_le b 14 (by omega)
    constructor
    · change (ofListN b + X ^ 15 * ofBlocksN (c :: rest)).natDegree ≤ d
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_pow]; omega)
    · change (ofListN b + X ^ 15 * ofBlocksN (c :: rest)).coeff d = (blocksLastCoeff (c :: rest) : Zp)
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (ofListN b).natDegree < d),
          zero_add, hcoeff]

-- Soundness of Euclidean resultant checker!
theorem evalEuclidN_sound :
    ∀ (steps : EuclidTrace) (m n : ℕ) (f g : List ℕ) (res : ℕ),
      (ofListN f).natDegree ≤ m → (ofListN g).natDegree ≤ n →
      evalEuclidN steps m n f g = some res →
      (ofListN f).resultant (ofListN g) m n = (res : Zp)
  | [], m, n, f, g, res, _, hg, hev => by
    unfold evalEuclidN at hev
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hev
      subst hev
      have hg0 : (ofListN g).natDegree = 0 := Nat.eq_zero_of_le_zero hg
      have hgC : ofListN g = C (g.getD 0 0 : Zp) := by
        rw [← coeff_ofListN g 0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hg0
      rw [hgC, Polynomial.resultant_C_zero_right, powModN_cast]
    · simp only [beq_iff_eq, hn0, ↓reduceIte] at hev; cases hev
  | step :: rest, m, n, f, g, res, _, hg, hev => by
    rcases step with ⟨k, q, r⟩
    unfold evalEuclidN at hev
    dsimp only at hev
    by_cases hcond :
        (Nat.ble k m && Nat.ble n m && Nat.ble q.length (m - n + 1) &&
         Nat.ble r.length (k + 1) && eqPolyN f (addN r (mulN g q))) = true
    · simp only [hcond, ↓reduceIte] at hev
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hkm, hnm⟩, hqlen⟩, hrlen⟩, hfeq⟩
      have hfr : ofListN f = ofListN r + ofListN g * ofListN q := by
        rw [← ofListN_mulN, ← ofListN_addN]
        exact ofListN_eq_of_eqPolyN _ _ hfeq
      have hqdeg : (ofListN q).natDegree + n ≤ m := by
        have := natDegree_ofListN_le q (m - n) hqlen; omega
      have hrdeg : (ofListN r).natDegree ≤ k := natDegree_ofListN_le r k hrlen
      cases hsub : evalEuclidN rest n k g r with
      | none => simp [hsub] at hev
      | some sub =>
        simp only [hsub, Option.some.injEq] at hev
        subst hev
        have hih := evalEuclidN_sound rest n k g r sub hg hrdeg hsub
        have h1 : (ofListN f).resultant (ofListN g) m n =
            (ofListN r).resultant (ofListN g) m n := by
          rw [hfr]; exact Polynomial.resultant_add_mul_left _ _ _ _ _ hqdeg hg
        have h2 : (ofListN r).resultant (ofListN g) m n =
            (-1) ^ (n * (m - k)) * (ofListN g).coeff n ^ (m - k) *
            (ofListN r).resultant (ofListN g) k n := by
          conv_lhs => rw [show m = k + (m - k) by omega]
          exact Polynomial.resultant_add_left_deg _ _ _ _ _ hrdeg
        have h3 : (ofListN r).resultant (ofListN g) k n =
            (-1) ^ (k * n) * (ofListN g).resultant (ofListN r) n k :=
          Polynomial.resultant_comm _ _ _ _
        have hsgn : (-1 : Zp) ^ (n * (m - k)) * (-1 : Zp) ^ (k * n) = (-1 : Zp) ^ (n * m) := by
          rw [← pow_add, show n * (m - k) + k * n = n * m by
            rw [mul_comm k n, ← mul_add, Nat.sub_add_cancel hkm]]
        have hfac : ((if (n * m) % 2 == 0 then powModN (g.getD n 0) (m - k)
            else (2053 - powModN (g.getD n 0) (m - k) % 2053) % 2053 : ℕ) : Zp) =
            (-1 : Zp) ^ (n * m) * ((g.getD n 0 : Zp) ^ (m - k)) := by
          by_cases hev2 : (n * m) % 2 = 0
          · have he : Even (n * m) := Nat.even_iff.mpr hev2
            simp only [beq_iff_eq, hev2, ↓reduceIte, he.neg_one_pow, one_mul, powModN_cast]
          · have ho : Odd (n * m) := Nat.odd_iff.mpr (by omega)
            simp only [beq_iff_eq, hev2, ↓reduceIte, ho.neg_one_pow, neg_one_mul, cast_negN,
              powModN_cast]
        rw [h1, h2, h3, hih, coeff_ofListN]
        simp only [ZMod.natCast_mod, Nat.cast_mul, hfac]
        rw [← hsgn]
        ring
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hev; cases hev

theorem checkEuclidChunkLen_sound (m n : ℕ) (mkFG : ℕ → List ℕ × List ℕ) (v : List (List ℕ))
    (lo len : ℕ) (trs : List EuclidTrace)
    (h : checkEuclidChunkLen m n mkFG v lo len trs = true) :
    ∀ k, lo ≤ k → k < lo + len →
      ∃ tr, evalEuclidN tr m n (mkFG k).1 (mkFG k).2 = some (valBlocks k v) := by
  simp only [checkEuclidChunkLen, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hlen, hchk⟩
  have aux : ∀ (ts : List EuclidTrace) (a : ℕ),
      checkEuclidChunk m n mkFG v a ts = true →
      ∀ k, a ≤ k → k < a + ts.length →
        ∃ tr, evalEuclidN tr m n (mkFG k).1 (mkFG k).2 = some (valBlocks k v) := by
    intro ts
    induction ts with
    | nil => intro a _ k hlo hhi; simp at hhi; omega
    | cons tr rest ih =>
      intro a hc k hlo hhi
      simp only [checkEuclidChunk, Bool.and_eq_true, beq_iff_eq] at hc
      by_cases hka : k = a
      · subst hka; exact ⟨tr, hc.1⟩
      · exact ih (a + 1) hc.2 k (by omega) (by simp at hhi; omega)
  intro k hlo hhi
  exact aux trs lo hchk k hlo (by omega)

theorem eq_ofBlocksN_of_eval_lt (D : ℕ) (hD : D + 1 ≤ 2053) (P : Zp[X]) (v : List (List ℕ))
    (hdeg : P.natDegree ≤ D) (hv : checkBlocksLen D v = true)
    (heval : ∀ k < D + 1, P.eval (k : Zp) = (valBlocks k v : Zp)) :
    P = ofBlocksN v := by
  let pt : Fin (D + 1) → Zp := fun i => (i.val : Zp)
  have hpt_inj : Function.Injective pt := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    simp only [pt, ZMod.val_natCast] at hval
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt (by omega : a.val < 2053),
      Nat.mod_eq_of_lt (by omega : b.val < 2053)] using hval
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P (ofBlocksN v) hpt_inj
  · intro i
    rw [← valBlocks_eq_eval]
    exact heval i.val i.isLt
  · rw [Fintype.card_fin]
    have hvdeg := (ofBlocksN_natDegree_and_coeff v D hv).1
    omega

theorem checkRangeN_sound (f : ℕ → Bool) : ∀ (len lo : ℕ),
    checkRangeN f lo len = true → ∀ k, lo ≤ k → k < lo + len → f k = true
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, lo, h, k, hlo, hhi => by
    simp only [checkRangeN, Bool.and_eq_true] at h
    by_cases hkl : k = lo
    · subst hkl; exact h.1
    · exact checkRangeN_sound f len (lo + 1) h.2 k (by omega) (by omega)

theorem bezoutEval_of_range (v w a b : List (List ℕ)) (lo len : ℕ)
    (h : checkBezoutEvalRange v w a b lo len = true) :
    ∀ k, lo ≤ k → k < lo + len →
      ((valBlocks k a : Zp) * (valBlocks k v : Zp) +
       (valBlocks k b : Zp) * (valBlocks k w : Zp)) = 1 := by
  intro k hlo hhi
  have h1 := checkRangeN_sound _ len lo h k hlo hhi
  have h2 := congrArg (fun z : ℕ => (z : Zp)) (beq_iff_eq.mp h1)
  simpa only [cast_nat_mod, cast_nat_add, cast_nat_mul, Nat.cast_one] using h2

theorem resultant_ne_zero_of_bezoutEval (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m + n ≤ 2053)
    (v w a b : List (List ℕ))
    (hmeta : checkBezoutMetaN m n v w a b = true)
    (heval : ∀ k < m + n,
      (valBlocks k a : Zp) * (valBlocks k v : Zp) +
      (valBlocks k b : Zp) * (valBlocks k w : Zp) = 1) :
    (ofBlocksN v).resultant (ofBlocksN w) m n ≠ 0 := by
  simp only [checkBezoutMetaN, Bool.and_eq_true, bne_iff_ne] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hv, hw⟩, ha⟩, hb⟩, hvlc⟩, hwlc⟩
  obtain ⟨hvdeg, hvcoeff⟩ := ofBlocksN_natDegree_and_coeff v m hv
  obtain ⟨hwdeg, hwcoeff⟩ := ofBlocksN_natDegree_and_coeff w n hw
  have da : (ofBlocksN a).natDegree ≤ n - 1 := (ofBlocksN_natDegree_and_coeff a (n - 1) ha).1
  have db : (ofBlocksN b).natDegree ≤ m - 1 := (ofBlocksN_natDegree_and_coeff b (m - 1) hb).1
  have hvlc' : (blocksLastCoeff v : Zp) ≠ 0 := by
    intro h0; apply hvlc
    have := congrArg ZMod.val h0
    simpa [ZMod.val_natCast] using this
  have hwlc' : (blocksLastCoeff w : Zp) ≠ 0 := by
    intro h0; apply hwlc
    have := congrArg ZMod.val h0
    simpa [ZMod.val_natCast] using this
  have dv : (ofBlocksN v).natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hvdeg (hvcoeff ▸ hvlc')
  have dw : (ofBlocksN w).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hwdeg (hwcoeff ▸ hwlc')
  have hcop : IsCoprime (ofBlocksN v) (ofBlocksN w) := by
    refine ⟨ofBlocksN a, ofBlocksN b, ?_⟩
    let pt : Fin (m + n) → Zp := fun i => (i.val : Zp)
    have hpt_inj : Function.Injective pt := by
      intro x y hxy
      have hval := congrArg ZMod.val hxy
      simp only [pt, ZMod.val_natCast] at hval
      apply Fin.ext
      simpa only [Nat.mod_eq_of_lt (by omega : x.val < 2053),
        Nat.mod_eq_of_lt (by omega : y.val < 2053)] using hval
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ 1 hpt_inj
    · intro i
      simp only [eval_add, eval_mul, eval_one, pt, ← valBlocks_eq_eval]
      exact heval i.val i.isLt
    · rw [Fintype.card_fin, natDegree_one]
      have h1 := Polynomial.natDegree_add_le (ofBlocksN a * ofBlocksN v) (ofBlocksN b * ofBlocksN w)
      have h2 := Polynomial.natDegree_mul_le (p := ofBlocksN a) (q := ofBlocksN v)
      have h3 := Polynomial.natDegree_mul_le (p := ofBlocksN b) (q := ofBlocksN w)
      omega
  simpa only [dv, dw] using Polynomial.resultant_ne_zero (ofBlocksN v) (ofBlocksN w) hcop

-- ============================================================================
-- 4. Bridges for u0AtN..u3AtN and pdegL/qdegL
-- ============================================================================

private theorem map_evalRingHom_mon2 (er eh : ℕ) (c r0 : Zp) :
    (mon2 er eh c).map (Polynomial.evalRingHom r0) = C (c * r0 ^ er) * X ^ eh := by
  simp [mon2, Polynomial.coe_evalRingHom]

private theorem ofListN_p_a11AtN (f : G5 Zp) (r0 : ℕ) :
    ofListN (p_a11AtN f r0) = (p_a11 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p_a11AtN, p_a11, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p_b1AtN (f : G5 Zp) (r0 : ℕ) :
    ofListN (p_b1AtN f r0) = (p_b1 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p_b1AtN, p_b1, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p_b0AtN (f : G5 Zp) (r0 : ℕ) :
    ofListN (p_b0AtN f r0) = (p_b0 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p_b0AtN, p_b0, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p6_a1AtN (f : G6 Zp) (r0 : ℕ) :
    ofListN (p6_a1AtN f r0) = (p6_a1 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p6_a1AtN, p6_a1, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p6_q2AtN (f : G6 Zp) (r0 : ℕ) :
    ofListN (p6_q2AtN f) = (p6_q2 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p6_q2AtN, p6_q2, ofListN, map_evalRingHom_mon2, ZMod.natCast_zmod_val, map_mul, map_pow]
  ring

private theorem ofListN_p6_q1AtN (f : G6 Zp) (r0 : ℕ) :
    ofListN (p6_q1AtN f r0) = (p6_q1 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p6_q1AtN, p6_q1, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p6_q0AtN (f : G6 Zp) (r0 : ℕ) :
    ofListN (p6_q0AtN f r0) = (p6_q0 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p6_q0AtN, p6_q0, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p7_a1AtN (f : G7 Zp) (r0 : ℕ) :
    ofListN (p7_a1AtN f r0) = (p7_a1 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p7_a1AtN, p7_a1, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p7_d1AtN (f : G7 Zp) (r0 : ℕ) :
    ofListN (p7_d1AtN f r0) = (p7_d1 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p7_d1AtN, p7_d1, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_p7_d0AtN (f : G7 Zp) (r0 : ℕ) :
    ofListN (p7_d0AtN f r0) = (p7_d0 f).map (Polynomial.evalRingHom (r0 : Zp)) := by
  simp only [p7_d0AtN, p7_d0, ofListN, Polynomial.map_add, map_evalRingHom_mon2,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, map_add, map_mul, map_pow]
  ring

private theorem ofListN_ulinN (a11 b1 b0 a1i di1 di0 a1j dj1 dj0 : List ℕ) :
    ofListN (ulinN a11 b1 b0 a1i di1 di0 a1j dj1 dj0) =
      ofListN a11 * (ofListN di1 * ofListN dj0 - ofListN di0 * ofListN dj1) +
      ofListN b1 * (ofListN a1j * ofListN di0 - ofListN a1i * ofListN dj0) +
      ofListN b0 * (ofListN a1i * ofListN dj1 - ofListN a1j * ofListN di1) := by
  simp only [ulinN, ofListN_addN, ofListN_subN, ofListN_mulN]

private theorem ofListN_u0AtN (f1 : G5 Zp) (f2 f3 h1 : G6 Zp) (hh1 : mkH1 f2 f3 = h1) (r0 : ℕ) :
    ofListN (u0AtN f1 f2 h1 r0) = (mkU0 f1 f2 f3).map (Polynomial.evalRingHom (r0 : Zp)) := by
  subst hh1
  simp only [u0AtN, mkU0, ofListN_addN, ofListN_subN, ofListN_mulN,
    ofListN_p_a11AtN, ofListN_p_b1AtN, ofListN_p_b0AtN, ofListN_p6_a1AtN, ofListN_p6_q2AtN f2 r0,
    ofListN_p6_q1AtN, ofListN_p6_q0AtN, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow]
  ring

private theorem ofListN_u1AtN (f1 : G5 Zp) (f2 f3 h1 : G6 Zp) (g1 g2 h2 : G7 Zp)
    (hh1 : mkH1 f2 f3 = h1) (hh2 : mkH2 f2 g1 g2 = h2) (r0 : ℕ) :
    ofListN (u1AtN f1 h1 h2 r0) = (mkU1 f1 f2 f3 g1 g2).map (Polynomial.evalRingHom (r0 : Zp)) := by
  subst hh1; subst hh2
  simp only [u1AtN, mkU1, mkUlin, ofListN_ulinN, ofListN_p_a11AtN, ofListN_p_b1AtN, ofListN_p_b0AtN,
    ofListN_p6_a1AtN, ofListN_p6_q1AtN, ofListN_p6_q0AtN, ofListN_p7_a1AtN, ofListN_p7_d1AtN,
    ofListN_p7_d0AtN, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul]

private theorem ofListN_u2AtN (f1 : G5 Zp) (f2 f3 h1 : G6 Zp) (g1 g3 h3 : G7 Zp)
    (hh1 : mkH1 f2 f3 = h1) (hh3 : mkH3 f2 g1 g3 = h3) (r0 : ℕ) :
    ofListN (u2AtN f1 h1 h3 r0) = (mkU2 f1 f2 f3 g1 g3).map (Polynomial.evalRingHom (r0 : Zp)) := by
  subst hh1; subst hh3
  simp only [u2AtN, mkU2, mkUlin, ofListN_ulinN, ofListN_p_a11AtN, ofListN_p_b1AtN, ofListN_p_b0AtN,
    ofListN_p6_a1AtN, ofListN_p6_q1AtN, ofListN_p6_q0AtN, ofListN_p7_a1AtN, ofListN_p7_d1AtN,
    ofListN_p7_d0AtN, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul]

private theorem ofListN_u3AtN (f1 : G5 Zp) (f2 : G6 Zp) (g1 g2 g3 h2 h3 : G7 Zp)
    (hh2 : mkH2 f2 g1 g2 = h2) (hh3 : mkH3 f2 g1 g3 = h3) (r0 : ℕ) :
    ofListN (u3AtN f1 h2 h3 r0) = (mkU3 f1 f2 g1 g2 g3).map (Polynomial.evalRingHom (r0 : Zp)) := by
  subst hh2; subst hh3
  simp only [u3AtN, mkU3, mkUlin, ofListN_ulinN, ofListN_p_a11AtN, ofListN_p_b1AtN, ofListN_p_b0AtN,
    ofListN_p7_a1AtN, ofListN_p7_d1AtN, ofListN_p7_d0AtN,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul]

-- Bridge for pdegL and qdegL
private theorem ofList_hb1L (f : G5 Zp) : ofList (hb1L f) = h_b1 f := by
  simp only [hb1L, h_b1, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_hb0L (f : G5 Zp) : ofList (hb0L f) = h_b0 f := by
  simp only [hb0L, h_b0, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h6a1L (c0 c1 : Zp) (f : G6 Zp) : ofList (h6a1L c0 c1 f) = h6_a1 c0 c1 f := by
  simp only [h6a1L, h6_a1, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h6q2L (c0 c1 : Zp) (f : G6 Zp) : ofList (h6q2L c0 c1 f) = h6_q2 c0 c1 f := by
  simp only [h6q2L, h6_q2, ofList, homTerm, homCoeff]; ring
private theorem ofList_h6q1L (c0 c1 : Zp) (f : G6 Zp) : ofList (h6q1L c0 c1 f) = h6_q1 c0 c1 f := by
  simp only [h6q1L, h6_q1, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h6q0L (c0 c1 : Zp) (f : G6 Zp) : ofList (h6q0L c0 c1 f) = h6_q0 c0 c1 f := by
  simp only [h6q0L, h6_q0, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h7a1L (c0 c1 : Zp) (f : G7 Zp) : ofList (h7a1L c0 c1 f) = h7_a1 c0 c1 f := by
  simp only [h7a1L, h7_a1, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h7d1L (c0 c1 : Zp) (f : G7 Zp) : ofList (h7d1L c0 c1 f) = h7_d1 c0 c1 f := by
  simp only [h7d1L, h7_d1, ofList, homTerm, homCoeff, map_add]; ring
private theorem ofList_h7d0L (c0 c1 : Zp) (f : G7 Zp) : ofList (h7d0L c0 c1 f) = h7_d0 c0 c1 f := by
  simp only [h7d0L, h7_d0, ofList, homTerm, homCoeff, map_add]; ring

theorem ofList_pdegL (o : SysOut Zp) : ofList (pdegL o) = mkPdeg o.f1 o.f2 o.f3 := by
  simp only [pdegL, mkPdeg, ofList_addL, ofList_subL, ofList_negL, ofList_mulL,
    ofList_hb1L, ofList_hb0L, ofList_h6a1L, ofList_h6q2L, ofList_h6q1L, ofList_h6q0L]; ring

theorem ofList_qdegL (o : SysOut Zp) : ofList (qdegL o) = mkQdeg o.f1 o.f2 o.g1 o.g2 := by
  simp only [qdegL, mkQdeg, ofList_addL, ofList_subL, ofList_negL, ofList_mulL,
    ofList_hb1L, ofList_hb0L, ofList_h6a1L, ofList_h6q2L, ofList_h6q1L, ofList_h6q0L,
    ofList_h7a1L, ofList_h7d1L, ofList_h7d0L]; ring

-- ============================================================================
-- 5. Per-root certification lemma
-- ============================================================================

private theorem natDegree_u3AtN (f1 : G5 Zp) (h2 h3 : G7 Zp) (r0 : ℕ) :
    (ofListN (u3AtN f1 h2 h3 r0)).natDegree ≤ 5 := by
  have da11 : (ofListN (p_a11AtN f1 r0)).natDegree ≤ 0 := natDegree_ofListN_le _ 0 (by simp [p_a11AtN])
  have db1 : (ofListN (p_b1AtN f1 r0)).natDegree ≤ 1 := natDegree_ofListN_le _ 1 (by simp [p_b1AtN])
  have db0 : (ofListN (p_b0AtN f1 r0)).natDegree ≤ 2 := natDegree_ofListN_le _ 2 (by simp [p_b0AtN])
  have d7a : ∀ g, (ofListN (p7_a1AtN g r0)).natDegree ≤ 1 := fun g => natDegree_ofListN_le _ 1 (by simp [p7_a1AtN])
  have d7d1 : ∀ g, (ofListN (p7_d1AtN g r0)).natDegree ≤ 2 := fun g => natDegree_ofListN_le _ 2 (by simp [p7_d1AtN])
  have d7d0 : ∀ g, (ofListN (p7_d0AtN g r0)).natDegree ≤ 3 := fun g => natDegree_ofListN_le _ 3 (by simp [p7_d0AtN])
  rw [u3AtN, ofListN_ulinN]
  have hm := fun {p q : Zp[X]} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) =>
    (Polynomial.natDegree_mul_le (p := p) (q := q)).trans (Nat.add_le_add hp hq)
  have hs := fun {p q : Zp[X]} {a : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ a) =>
    (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  have ha := fun {p q : Zp[X]} {a : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ a) =>
    (Polynomial.natDegree_add_le p q).trans (max_le hp hq)
  have ht1 : (ofListN (p_a11AtN f1 r0) * (ofListN (p7_d1AtN h2 r0) * ofListN (p7_d0AtN h3 r0) -
      ofListN (p7_d0AtN h2 r0) * ofListN (p7_d1AtN h3 r0))).natDegree ≤ 5 :=
    (hm da11 (hs (a := 5) ((hm (d7d1 h2) (d7d0 h3)).trans (by decide)) ((hm (d7d0 h2) (d7d1 h3)).trans (by decide)))).trans (by decide)
  have ht2 : (ofListN (p_b1AtN f1 r0) * (ofListN (p7_a1AtN h3 r0) * ofListN (p7_d0AtN h2 r0) -
      ofListN (p7_a1AtN h2 r0) * ofListN (p7_d0AtN h3 r0))).natDegree ≤ 5 :=
    (hm db1 (hs (a := 4) ((hm (d7a h3) (d7d0 h2)).trans (by decide)) ((hm (d7a h2) (d7d0 h3)).trans (by decide)))).trans (by decide)
  have ht3 : (ofListN (p_b0AtN f1 r0) * (ofListN (p7_a1AtN h2 r0) * ofListN (p7_d1AtN h3 r0) -
      ofListN (p7_a1AtN h3 r0) * ofListN (p7_d1AtN h2 r0))).natDegree ≤ 5 :=
    (hm db0 (hs (a := 3) ((hm (d7a h2) (d7d1 h3)).trans (by decide)) ((hm (d7a h3) (d7d1 h2)).trans (by decide)))).trans (by decide)
  exact ha (ha ht1 ht2) ht3

private theorem eval_mkV03_of_euclid (f1 : G5 Zp) (f2 f3 h1 : G6 Zp) (g1 g2 g3 h2 h3 : G7 Zp)
    (hh1 : mkH1 f2 f3 = h1) (hh2 : mkH2 f2 g1 g2 = h2) (hh3 : mkH3 f2 g1 g3 = h3)
    (k res : ℕ) (tr : EuclidTrace)
    (htr : evalEuclidN tr 7 5 (u0AtN f1 f2 h1 k) (u3AtN f1 h2 h3 k) = some res) :
    (mkV03 f1 f2 f3 g1 g2 g3).eval (k : Zp) = (res : Zp) := by
  unfold mkV03
  change Polynomial.evalRingHom (k : Zp) _ = _
  rw [← Polynomial.resultant_map_map,
      ← ofListN_u0AtN f1 f2 f3 h1 hh1 k,
      ← ofListN_u3AtN f1 f2 g1 g2 g3 h2 h3 hh2 hh3 k]
  exact evalEuclidN_sound tr 7 5 _ _ res
    (by rw [ofListN_u0AtN f1 f2 f3 h1 hh1 k]
        exact natDegree_map_le.trans (natDegree_le_of_hasWDeg (wdeg_U0 _ _ _) (by decide)))
    (natDegree_u3AtN f1 h2 h3 k) htr

private theorem eval_mkV12_of_euclid (f1 : G5 Zp) (f2 f3 h1 : G6 Zp) (g1 g2 g3 h2 h3 : G7 Zp)
    (hh1 : mkH1 f2 f3 = h1) (hh2 : mkH2 f2 g1 g2 = h2) (hh3 : mkH3 f2 g1 g3 = h3)
    (k res : ℕ) (tr : EuclidTrace)
    (htr : evalEuclidN tr 5 5 (u1AtN f1 h1 h2 k) (u2AtN f1 h1 h3 k) = some res) :
    (mkV12 f1 f2 f3 g1 g2 g3).eval (k : Zp) = (res : Zp) := by
  unfold mkV12
  change Polynomial.evalRingHom (k : Zp) _ = _
  rw [← Polynomial.resultant_map_map,
      ← ofListN_u1AtN f1 f2 f3 h1 g1 g2 h2 hh1 hh2 k,
      ← ofListN_u2AtN f1 f2 f3 h1 g1 g3 h3 hh1 hh3 k]
  exact evalEuclidN_sound tr 5 5 _ _ res
    (by rw [ofListN_u1AtN f1 f2 f3 h1 g1 g2 h2 hh1 hh2 k]
        exact natDegree_map_le.trans (natDegree_le_of_hasWDeg (wdeg_U1 _ _ _ _ _) (by decide)))
    (by rw [ofListN_u2AtN f1 f2 f3 h1 g1 g3 h3 hh1 hh3 k]
        exact natDegree_map_le.trans (natDegree_le_of_hasWDeg (wdeg_U2 _ _ _ _ _) (by decide)))
    htr

def RootOk (t : Zp) : Prop :=
  let o := sysOf t
  (mkPdeg o.f1 o.f2 o.f3).resultant (mkQdeg o.f1 o.f2 o.g1 o.g2) 6 6 ≠ 0 ∧
  (mkV03 o.f1 o.f2 o.f3 o.g1 o.g2 o.g3).resultant (mkV12 o.f1 o.f2 o.f3 o.g1 o.g2 o.g3) 84 60 ≠ 0

theorem certifyRoot (t : Zp) (o : SysOut Zp) (ho : sysOf t = o)
    (h1 : G6 Zp) (h2 h3 : G7 Zp)
    (hh1 : mkH1 o.f2 o.f3 = h1) (hh2 : mkH2 o.f2 o.g1 o.g2 = h2) (hh3 : mkH3 o.f2 o.g1 o.g3 = h3)
    (vp vq ad bd : List Zp)
    (hp : eqPolyList (pdegL o) vp = true)
    (hq : eqPolyList (qdegL o) vq = true)
    (hbezD : checkBezout 6 6 vp vq ad bd = true)
    (v03 v12 ag bg : List (List ℕ))
    (trs03_0 trs03_1 trs03_2 trs03_3 trs03_4 : List EuclidTrace)
    (h03_0 : checkEuclidChunkLen 7 5 (fun k => (u0AtN o.f1 o.f2 h1 k, u3AtN o.f1 h2 h3 k)) v03 0 17 trs03_0 = true)
    (h03_1 : checkEuclidChunkLen 7 5 (fun k => (u0AtN o.f1 o.f2 h1 k, u3AtN o.f1 h2 h3 k)) v03 17 17 trs03_1 = true)
    (h03_2 : checkEuclidChunkLen 7 5 (fun k => (u0AtN o.f1 o.f2 h1 k, u3AtN o.f1 h2 h3 k)) v03 34 17 trs03_2 = true)
    (h03_3 : checkEuclidChunkLen 7 5 (fun k => (u0AtN o.f1 o.f2 h1 k, u3AtN o.f1 h2 h3 k)) v03 51 17 trs03_3 = true)
    (h03_4 : checkEuclidChunkLen 7 5 (fun k => (u0AtN o.f1 o.f2 h1 k, u3AtN o.f1 h2 h3 k)) v03 68 17 trs03_4 = true)
    (trs12_0 trs12_1 trs12_2 trs12_3 : List EuclidTrace)
    (h12_0 : checkEuclidChunkLen 5 5 (fun k => (u1AtN o.f1 h1 h2 k, u2AtN o.f1 h1 h3 k)) v12 0 16 trs12_0 = true)
    (h12_1 : checkEuclidChunkLen 5 5 (fun k => (u1AtN o.f1 h1 h2 k, u2AtN o.f1 h1 h3 k)) v12 16 15 trs12_1 = true)
    (h12_2 : checkEuclidChunkLen 5 5 (fun k => (u1AtN o.f1 h1 h2 k, u2AtN o.f1 h1 h3 k)) v12 31 15 trs12_2 = true)
    (h12_3 : checkEuclidChunkLen 5 5 (fun k => (u1AtN o.f1 h1 h2 k, u2AtN o.f1 h1 h3 k)) v12 46 15 trs12_3 = true)
    (hmetaG : checkBezoutMetaN 84 60 v03 v12 ag bg = true)
    (hbezG_0 : checkBezoutEvalRange v03 v12 ag bg 0 36 = true)
    (hbezG_1 : checkBezoutEvalRange v03 v12 ag bg 36 36 = true)
    (hbezG_2 : checkBezoutEvalRange v03 v12 ag bg 72 36 = true)
    (hbezG_3 : checkBezoutEvalRange v03 v12 ag bg 108 36 = true) :
    RootOk t := by
  unfold RootOk
  rw [ho]
  constructor
  · rw [← ofList_pdegL o, ← ofList_qdegL o,
        ofList_eq_of_eqPolyList _ _ hp, ofList_eq_of_eqPolyList _ _ hq]
    exact resultant_ne_zero_of_checkBezout 6 6 vp vq ad bd hbezD
  · have hlenG : checkBlocksLen 84 v03 = true ∧ checkBlocksLen 60 v12 = true := by
      simp only [checkBezoutMetaN, Bool.and_eq_true] at hmetaG
      exact ⟨hmetaG.1.1.1.1.1, hmetaG.1.1.1.1.2⟩
    have hV03 : mkV03 o.f1 o.f2 o.f3 o.g1 o.g2 o.g3 = ofBlocksN v03 := by
      apply eq_ofBlocksN_of_eval_lt 84 (by decide) _ v03 (natDegree_mkV03 _ _ _ _ _ _) hlenG.1
      intro k hk
      have htr : ∃ tr, evalEuclidN tr 7 5 (u0AtN o.f1 o.f2 h1 k) (u3AtN o.f1 h2 h3 k) =
          some (valBlocks k v03) := by
        by_cases h1c : k < 17
        · exact checkEuclidChunkLen_sound _ _ _ _ 0 17 _ h03_0 k (by omega) (by omega)
        · by_cases h2c : k < 34
          · exact checkEuclidChunkLen_sound _ _ _ _ 17 17 _ h03_1 k (by omega) (by omega)
          · by_cases h3c : k < 51
            · exact checkEuclidChunkLen_sound _ _ _ _ 34 17 _ h03_2 k (by omega) (by omega)
            · by_cases h4c : k < 68
              · exact checkEuclidChunkLen_sound _ _ _ _ 51 17 _ h03_3 k (by omega) (by omega)
              · exact checkEuclidChunkLen_sound _ _ _ _ 68 17 _ h03_4 k (by omega) (by omega)
      obtain ⟨tr, htr⟩ := htr
      exact eval_mkV03_of_euclid o.f1 o.f2 o.f3 h1 o.g1 o.g2 o.g3 h2 h3 hh1 hh2 hh3 k (valBlocks k v03) tr htr
    have hV12 : mkV12 o.f1 o.f2 o.f3 o.g1 o.g2 o.g3 = ofBlocksN v12 := by
      apply eq_ofBlocksN_of_eval_lt 60 (by decide) _ v12 (natDegree_mkV12 _ _ _ _ _ _) hlenG.2
      intro k hk
      have htr : ∃ tr, evalEuclidN tr 5 5 (u1AtN o.f1 h1 h2 k) (u2AtN o.f1 h1 h3 k) =
          some (valBlocks k v12) := by
        by_cases h1c : k < 16
        · exact checkEuclidChunkLen_sound _ _ _ _ 0 16 _ h12_0 k (by omega) (by omega)
        · by_cases h2c : k < 31
          · exact checkEuclidChunkLen_sound _ _ _ _ 16 15 _ h12_1 k (by omega) (by omega)
          · by_cases h3c : k < 46
            · exact checkEuclidChunkLen_sound _ _ _ _ 31 15 _ h12_2 k (by omega) (by omega)
            · exact checkEuclidChunkLen_sound _ _ _ _ 46 15 _ h12_3 k (by omega) (by omega)
      obtain ⟨tr, htr⟩ := htr
      exact eval_mkV12_of_euclid o.f1 o.f2 o.f3 h1 o.g1 o.g2 o.g3 h2 h3 hh1 hh2 hh3 k (valBlocks k v12) tr htr
    rw [hV03, hV12]
    refine resultant_ne_zero_of_bezoutEval 84 60 (by decide) (by decide) (by decide)
      v03 v12 ag bg hmetaG ?_
    intro k hk
    by_cases h1c : k < 36
    · exact bezoutEval_of_range _ _ _ _ 0 36 hbezG_0 k (by omega) (by omega)
    · by_cases h2c : k < 72
      · exact bezoutEval_of_range _ _ _ _ 36 36 hbezG_1 k (by omega) (by omega)
      · by_cases h3c : k < 108
        · exact bezoutEval_of_range _ _ _ _ 72 36 hbezG_2 k (by omega) (by omega)
        · exact bezoutEval_of_range _ _ _ _ 108 36 hbezG_3 k (by omega) (by omega)

-- ============================================================================
-- 6. Splitting of Hw mod 2053 and master transfer theorem b1_no_solution
-- ============================================================================

def HwPoly : ℤ[X] :=
  C 165888 * X ^ 5 + C 27648 * X ^ 4 + C 11520 * X ^ 3 + C 1680 * X ^ 2 + C 264 * X + C 17

theorem HwPoly_eval {K : Type*} [Field K] (w : K) (h : Hw w = 0) :
    (HwPoly.map (Int.castRingHom K)).eval w = 0 := by
  simp only [HwPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    Int.coe_castRingHom, Int.cast_ofNat]
  exact h

private theorem HwFactor :
    HwPoly.map (Int.castRingHom Zp) =
      C (1648 : Zp) * (X - C 27) * (X - C 368) * (X - C 944) * (X - C 1291) * (X - C 1818) := by
  have h : HwPoly =
      C (165888 : ℤ) * (X - C 27) * (X - C 368) * (X - C 944) * (X - C 1291) * (X - C 1818) +
      C (2053 : ℤ) * (C 359424 * X ^ 4 + C (-556957440) * X ^ 3 +
        C 350864707920 * X ^ 2 + C (-74956232264856) * X + C 1778810646417821) := by
    unfold HwPoly
    simp only [map_neg, map_ofNat]
    ring
  have hh := congrArg (Polynomial.map (Int.castRingHom Zp)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow] at hh
  rw [show (Int.castRingHom Zp) (165888 : ℤ) = 1648 by decide,
      show (Int.castRingHom Zp) (2053 : ℤ) = 0 by decide,
      map_zero, zero_mul, add_zero] at hh
  exact hh

private theorem HwCert :
    let g := HwPoly.map (Int.castRingHom Zp)
    g ≠ 0 ∧ g.natDegree = HwPoly.natDegree ∧ g.Splits ∧
      ∀ z ∈ g.roots, z = 27 ∨ z = 368 ∨ z = 944 ∨ z = 1291 ∨ z = 1818 := by
  let g := HwPoly.map (Int.castRingHom Zp)
  have h1648 : (1648 : Zp) ≠ 0 := by decide
  have nz : g ≠ 0 := by
    rw [show g = _ from HwFactor]
    simp [X_sub_C_ne_zero, h1648]
  have d5 : g.natDegree = 5 := by
    rw [show g = _ from HwFactor]
    simp [natDegree_mul, X_sub_C_ne_zero, h1648]
  have dz : HwPoly.natDegree ≤ 5 := by
    unfold HwPoly
    compute_degree
  refine ⟨nz, le_antisymm natDegree_map_le (d5 ▸ dz), ?_, ?_⟩
  · rw [HwFactor]
    repeat' apply Splits.mul
    all_goals first | exact Splits.C _ | exact Splits.X_sub_C _
  · intro z hz
    have hv := (mem_roots nz).mp hz
    rw [IsRoot.def, show g = _ from HwFactor] at hv
    simp only [eval_mul, eval_sub, eval_C, eval_X, mul_eq_zero, sub_eq_zero, h1648, false_or] at hv
    tauto

def F_Z : SysOut ℤ[X] := sysOf Polynomial.X
def V03_Z : Polynomial ℤ[X] := mkV03 F_Z.f1 F_Z.f2 F_Z.f3 F_Z.g1 F_Z.g2 F_Z.g3
def V12_Z : Polynomial ℤ[X] := mkV12 F_Z.f1 F_Z.f2 F_Z.f3 F_Z.g1 F_Z.g2 F_Z.g3
def Pdeg_Z : Polynomial ℤ[X] := mkPdeg F_Z.f1 F_Z.f2 F_Z.f3
def Qdeg_Z : Polynomial ℤ[X] := mkQdeg F_Z.f1 F_Z.f2 F_Z.g1 F_Z.g2

private theorem specialize_X {F : Type*} [Field F] (t : F) :
    specialize t (Polynomial.X : ℤ[X]) = t := by
  simp [specialize]

private theorem map_F_Z {F : Type*} [Field F] (t : F) :
    F_Z.map (specialize t) = sysOf t := by
  unfold F_Z
  rw [map_sysOf (specialize t) Polynomial.X, specialize_X]

private theorem map_V03_Z {F : Type*} [Field F] (t : F) :
    V03_Z.map (specialize t) =
      mkV03 (sysOf t).f1 (sysOf t).f2 (sysOf t).f3 (sysOf t).g1 (sysOf t).g2 (sysOf t).g3 := by
  unfold V03_Z
  rw [map_mkV03 (specialize t)]
  have h := map_F_Z t
  simp only [SysOut.map] at h
  rw [show F_Z.f1.map (specialize t) = (sysOf t).f1 from congrArg SysOut.f1 h,
      show F_Z.f2.map (specialize t) = (sysOf t).f2 from congrArg SysOut.f2 h,
      show F_Z.f3.map (specialize t) = (sysOf t).f3 from congrArg SysOut.f3 h,
      show F_Z.g1.map (specialize t) = (sysOf t).g1 from congrArg SysOut.g1 h,
      show F_Z.g2.map (specialize t) = (sysOf t).g2 from congrArg SysOut.g2 h,
      show F_Z.g3.map (specialize t) = (sysOf t).g3 from congrArg SysOut.g3 h]

private theorem map_V12_Z {F : Type*} [Field F] (t : F) :
    V12_Z.map (specialize t) =
      mkV12 (sysOf t).f1 (sysOf t).f2 (sysOf t).f3 (sysOf t).g1 (sysOf t).g2 (sysOf t).g3 := by
  unfold V12_Z
  rw [map_mkV12 (specialize t)]
  have h := map_F_Z t
  simp only [SysOut.map] at h
  rw [show F_Z.f1.map (specialize t) = (sysOf t).f1 from congrArg SysOut.f1 h,
      show F_Z.f2.map (specialize t) = (sysOf t).f2 from congrArg SysOut.f2 h,
      show F_Z.f3.map (specialize t) = (sysOf t).f3 from congrArg SysOut.f3 h,
      show F_Z.g1.map (specialize t) = (sysOf t).g1 from congrArg SysOut.g1 h,
      show F_Z.g2.map (specialize t) = (sysOf t).g2 from congrArg SysOut.g2 h,
      show F_Z.g3.map (specialize t) = (sysOf t).g3 from congrArg SysOut.g3 h]

private theorem map_Pdeg_Z {F : Type*} [Field F] (t : F) :
    Pdeg_Z.map (specialize t) = mkPdeg (sysOf t).f1 (sysOf t).f2 (sysOf t).f3 := by
  unfold Pdeg_Z
  rw [map_mkPdeg (specialize t)]
  have h := map_F_Z t
  simp only [SysOut.map] at h
  rw [show F_Z.f1.map (specialize t) = (sysOf t).f1 from congrArg SysOut.f1 h,
      show F_Z.f2.map (specialize t) = (sysOf t).f2 from congrArg SysOut.f2 h,
      show F_Z.f3.map (specialize t) = (sysOf t).f3 from congrArg SysOut.f3 h]

private theorem map_Qdeg_Z {F : Type*} [Field F] (t : F) :
    Qdeg_Z.map (specialize t) = mkQdeg (sysOf t).f1 (sysOf t).f2 (sysOf t).g1 (sysOf t).g2 := by
  unfold Qdeg_Z
  rw [map_mkQdeg (specialize t)]
  have h := map_F_Z t
  simp only [SysOut.map] at h
  rw [show F_Z.f1.map (specialize t) = (sysOf t).f1 from congrArg SysOut.f1 h,
      show F_Z.f2.map (specialize t) = (sysOf t).f2 from congrArg SysOut.f2 h,
      show F_Z.g1.map (specialize t) = (sysOf t).g1 from congrArg SysOut.g1 h,
      show F_Z.g2.map (specialize t) = (sysOf t).g2 from congrArg SysOut.g2 h]

theorem b1_no_solution {K : Type*} [Field K] [CharZero K]
    (h27 : RootOk 27) (h368 : RootOk 368) (h944 : RootOk 944) (h1291 : RootOk 1291) (h1818 : RootOk 1818)
    (w r h a1 a0 : K) (hHw : Hw w = 0)
    (hf1 : (sysOf w).f1.eval r h a1 a0 = 0)
    (hf2 : (sysOf w).f2.eval r h a1 a0 = 0)
    (hf3 : (sysOf w).f3.eval r h a1 a0 = 0)
    (hg1 : (sysOf w).g1.eval r h a1 a0 = 0)
    (hg2 : (sysOf w).g2.eval r h a1 a0 = 0)
    (hg3 : (sysOf w).g3.eval r h a1 a0 = 0) : False := by
  obtain ⟨hnz, hdeg, hsp, hrt⟩ := HwCert
  have hall : ∀ z ∈ (HwPoly.map (Int.castRingHom Zp)).roots, RootOk z := by
    intro z hz
    rcases hrt z hz with rfl | rfl | rfl | rfl | rfl
    · exact h27
    · exact h368
    · exact h944
    · exact h1291
    · exact h1818
  by_cases ha11 : (sysOf w).f1.c11 + (sysOf w).f1.c17 * r = 0
  · obtain ⟨ep, eq⟩ := degen_elim _ _ _ _ _ r h a1 a0 hf1 hf2 hf3 hg1 hg2 ha11
    refine W2BranchTerminal.noCommon (F := Zp) HwPoly Pdeg_Z Qdeg_Z 6 6 w h hnz hdeg hsp ?_
      (HwPoly_eval w hHw) ?_ ?_ (Or.inl (by decide)) ?_ ?_
    · intro t ht; rw [map_Pdeg_Z, map_Qdeg_Z]; exact (hall t ht).1
    · rw [map_Pdeg_Z]; exact natDegree_mkPdeg _ _ _
    · rw [map_Qdeg_Z]; exact natDegree_mkQdeg _ _ _ _
    · rw [map_Pdeg_Z]; exact ep
    · rw [map_Qdeg_Z]; exact eq
  · obtain ⟨ev1, ev2⟩ := generic_elim _ _ _ _ _ _ r h a1 a0 hf1 hf2 hf3 hg1 hg2 hg3 ha11
    refine W2BranchTerminal.noCommon (F := Zp) HwPoly V03_Z V12_Z 84 60 w r hnz hdeg hsp ?_
      (HwPoly_eval w hHw) ?_ ?_ (Or.inl (by decide)) ?_ ?_
    · intro t ht; rw [map_V03_Z, map_V12_Z]; exact (hall t ht).2
    · rw [map_V03_Z]; exact natDegree_mkV03 _ _ _ _ _ _
    · rw [map_V12_Z]; exact natDegree_mkV12 _ _ _ _ _ _
    · rw [map_V03_Z]; exact ev1
    · rw [map_V12_Z]; exact ev2

end
end B1Mod2053
