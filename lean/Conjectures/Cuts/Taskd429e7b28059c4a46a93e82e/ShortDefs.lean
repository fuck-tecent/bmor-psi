import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes

section
/-! Unit classes are indexed by discrete logarithm. Two classes per slot give
    a constant row and a signed row in wanyank's Pilot.NodesL.Tab format
    (Task6e0f1bf5168b5b9e6f14218d, MEngine, Apache-2.0). -/
noncomputable section
namespace PrimeAP.Cyclic
def size (q : Nat) := q-1

def generator : Nat → Nat
  | 7 | 17 | 31 | 43 | 79 | 89 => 3
  | 23 | 47 | 73 | 97 | 103 => 5
  | 41 => 6
  | 71 => 7
  | _ => 2

def res (q c : Nat) := Nat.mod (generator q ^ c) q
def half (q : Nat) := size q / 2
def sgn (h i : Nat) : Int := if i < h then 1 else -1
def tab (q : Nat) : Pilot.NodesL.Tab :=
  let is := List.range (size q)
  let rows := is.map (fun i => [1,sgn (half q) i])
  ⟨2,2,is.map (res q),is.map (fun i => Nat.mod i (half q)),[0,1], rows, rows⟩
def kd : List Nat := [0,5]
def tr : List Int := [1,-1]
def ti : List Int := [0,0]

end PrimeAP.Cyclic
end
end

section
/-! Truncated multiplication for the packed cyclic words of wanyank,
Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

noncomputable section

namespace PrimeAP.ShortMul

open Pilot

theorem strict_eq {α : Type} (x : Nat) (k : Nat → α) : natStrict x k = k x := by
  unfold natStrict
  split
  · subst x
    rfl
  · rfl

/-- If the output mask reads at most 2h low bits, no high times high term is needed. -/
def mulLow (h a b : Nat) : Nat :=
  let mk := lowMask h
  natStrict (a &&& mk) fun x =>
  natStrict (b &&& mk) fun y =>
  natStrict ((a >>> h) * y + (b >>> h) * x) fun m =>
  x * y + ((m &&& mk) <<< h)

theorem mod_mulLow (h a b : Nat) :
    mulLow h a b % 2 ^ (h + h) = a * b % 2 ^ (h + h) := by
  simp only [mulLow, strict_eq, lowMask, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_add]
  generalize 2 ^ h = d
  have he : a * b = a % d * (b % d) + (a / d * (b % d) + b / d * (a % d)) * d +
      (a / d * (b / d)) * (d * d) := by
    calc
      a * b = (a % d + a / d * d) * (b % d + b / d * d) := by
        rw [Nat.mod_add_div', Nat.mod_add_div']
      _ = _ := by
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
  rw [he, Nat.add_mul_mod_self_right]
  rw [Nat.mul_comm (_ % d) d, ← Nat.mul_mod_mul_left d _ d, Nat.add_mod_mod, Nat.mul_comm d]

theorem and_eq {a b z n : Nat} (h : a % 2 ^ n = b % 2 ^ n) (hz : z < 2 ^ n) :
    a &&& z = b &&& z := by
  calc
    a &&& z = (a &&& z) % 2 ^ n := (Nat.mod_eq_of_lt (Nat.and_lt_two_pow a hz)).symm
    _ = (b &&& z) % 2 ^ n := by rw [Nat.and_mod_two_pow, Nat.and_mod_two_pow, h]
    _ = b &&& z := Nat.mod_eq_of_lt (Nat.and_lt_two_pow b hz)

theorem add_eq {a b c d n : Nat} (h : a % n = b % n) (g : c % n = d % n) :
    (a + c) % n = (b + d) % n := by
  rw [Nat.add_mod, Nat.add_mod b d, h, g]

theorem test_ok {z n : Nat} (hz : z >>> n = 0) : z < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow] at hz
  have hv := Nat.mod_add_div z (2 ^ n)
  rw [hz, Nat.mul_zero, Nat.add_zero] at hv
  exact hv ▸ Nat.mod_lt z (Nat.pow_pos (by decide : 0 < 2))

/-- Padded single product with an optional carry bias. -/
def one (h a b d z : Nat) : Nat :=
  if z >>> (h + h) = 0 then (mulLow h a b + d) &&& z else (a * b + d) &&& z

theorem one_eq (h a b d z : Nat) : one h a b d z = (a * b + d) &&& z := by
  unfold one
  split
  · rename_i hz
    exact and_eq (add_eq (mod_mulLow h a b) rfl) (test_ok hz)
  · rfl

/-- The two products of the unsigned second level. -/
def two (h a b x y z : Nat) : Nat :=
  if z >>> (h + h) = 0 then (mulLow h a b + mulLow h x y) &&& z
  else (a * b + x * y) &&& z

theorem two_eq (h a b x y z : Nat) : two h a b x y z = (a * b + x * y) &&& z := by
  unfold two
  split
  · rename_i hz
    exact and_eq (add_eq (mod_mulLow h a b) (mod_mulLow h x y)) (test_ok hz)
  · rfl

/-- The signed second level uses a nonnegative offset before subtraction. -/
def signStep (neg : Bool) (u v p l d z : Nat) : Nat :=
  ((bif neg then (v + p) - (u &&& l) else u + v) + d) &&& z

def signed (h : Nat) (neg : Bool) (a b x y p l d z : Nat) : Nat :=
  if z >>> (h + h) = 0 ∧ l >>> (h + h) = 0 ∧ l ≤ p then
    natStrict (mulLow h a b) fun u =>
    natStrict (mulLow h x y) fun v =>
      signStep neg u v p l d z
  else signStep neg (a * b) (x * y) p l d z

theorem signed_eq (h : Nat) (neg : Bool) (a b x y p l d z : Nat) :
    signed h neg a b x y p l d z = signStep neg (a * b) (x * y) p l d z := by
  unfold signed
  split
  · rename_i hgood
    obtain ⟨hz, hl, hp⟩ := hgood
    simp only [strict_eq, signStep]
    apply and_eq _ (test_ok hz)
    apply add_eq _ rfl
    cases neg
    · exact add_eq (mod_mulLow h a b) (mod_mulLow h x y)
    · have hle : a * b &&& l ≤ p := Nat.le_trans Nat.and_le_right hp
      simp only [Bool.cond_true, and_eq (mod_mulLow h a b) (test_ok hl), Nat.add_sub_assoc hle]
      exact add_eq (mod_mulLow h x y) rfl
  · rfl

end PrimeAP.ShortMul
end
end

section
/-! Low products for the real cyclic chains.
Adapted from wanyank's MChainS and MEngine in Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

noncomputable section

namespace PrimeAP.ShortMul

open Pilot Pilot.ChainH Pilot.ChainS Pilot.CheckP Pilot.Check95

variable {α : Type}

def fastG2 (l h w b : Nat) (cu : CU) (G : WR) (k : Bool → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (two l G.P0 (G.W * c) G.R1 (G.R1 * ct) cu.mh2) fun f2 =>
  k (okG cu h w b [f2] && [G.P0, G.W, G.R1].all (fun v => Nat.ble 1 v)) f2

def fastG3 (l h w b : Nat) (cu : CU) (G : WR) (f2 : Nat) (k : Bool → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (one l f2 (G.Am * c) 0 cu.mh3) fun f3 =>
  k (okG cu h w b [f3] && Nat.ble 1 G.Am) f3

def fastG4 (l h w b : Nat) (cu : CU) (f2 : Nat) (k : Bool → Nat → α) : α :=
  natStrict (f2 &&& cu.mh4) fun f24 =>
  natStrict (one l f24 (f24 * cm h w) 0 cu.mh4) fun f4 =>
  k (okG cu h w b [f4]) f4

def fastG5 (l h w b : Nat) (cu : CU) (G : WR) (f4 : Nat) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (one l f4 (G.A * ct) 0 cu.mh5) fun f5 =>
  k (okG cu h w b [f5] && Nat.ble 1 G.A) f5 (f4 &&& cu.mh6) (f5 &&& cu.mh7)

def fastR2 (l tau h w : Nat) (cs : CS) (negPW : Bool) (x : WR) (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (signed l negPW x.P0 (x.W * c) x.R1 (x.R1 * ct) cs.p22 cs.lm2 cs.ms2 cs.mh2) fun f2 =>
  k ([x.P0, x.W, x.R1].all (fun v => Nat.ble 1 v)) f2

def fastR3 (l tau h w m3t : Nat) (cs : CS) (sAm : Bool) (x : WR) (f2 : Nat)
    (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict (bif m3t == 0 then v2 else v2 &&& lowMask (m3t * (2 * h * w))) fun v =>
  natStrict (one l v (x.Am * c) cs.ms2 cs.mh3) fun f3 =>
  k (Nat.ble 1 x.Am) (flipR sAm cs.cd3 f3)

def fastR4 (l tau h w : Nat) (cs : CS) (f2 : Nat) (k : Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  chainV24 cs f2 fun v24 =>
  natStrict (one l v24 (v24 * c) cs.ms2 cs.mh4) k

def fastR5 (l tau h w : Nat) (cs : CS) (sA : Bool) (x : WR) (f4 : Nat)
    (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict (one l v4 (x.A * ct) cs.ms2 cs.mh5) fun f5 =>
  k (Nat.ble 1 x.A) (flipR sA cs.cd5 f5) (v4 &&& cs.lm6) (f5 &&& cs.mh7)

variable (h w m2 m3 m4 m5 m6 m7 : Nat)

theorem useG2 (b : Nat) (G : WR) (k : Bool → Nat → α) :
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => bodyG2 h w b cu G k) =
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => fastG2 (m2*h*w) h w b cu G k) := by
  apply congrArg (cstU h w m2 m3 m4 m5 m6 m7)
  funext cu
  simp only [bodyG2, chainG2, fastG2, strict_eq, two_eq]

theorem useG3 (b : Nat) (G : WR) (f2 : Nat) (k : Bool → Nat → α) :
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => bodyG3 h w b 0 cu G f2 k) =
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => fastG3 (m3*h*w) h w b cu G f2 k) := by
  apply congrArg (cstU h w m2 m3 m4 m5 m6 m7)
  funext cu
  simp only [bodyG3, chainG3x, chainG3, fastG3, strict_eq, one_eq, Nat.add_zero,
    BEq.rfl, Bool.cond_true]

theorem useG4 (b f2 : Nat) (k : Bool → Nat → α) :
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => bodyG4 h w b cu f2 k) =
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => fastG4 (m4*h*w) h w b cu f2 k) := by
  apply congrArg (cstU h w m2 m3 m4 m5 m6 m7)
  funext cu
  simp only [bodyG4, chainG4, fastG4, strict_eq, one_eq, Nat.add_zero]

theorem useG5 (b : Nat) (G : WR) (f4 : Nat) (k : Bool → Nat → Nat → Nat → α) :
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => bodyG5 h w b cu G f4 k) =
    (cstU h w m2 m3 m4 m5 m6 m7 fun cu => fastG5 (m5*h*w) h w b cu G f4 k) := by
  apply congrArg (cstU h w m2 m3 m4 m5 m6 m7)
  funext cu
  simp only [bodyG5, chainG5, fastG5, strict_eq, one_eq, Nat.add_zero]

theorem useR2 (tau : Nat) (negPW : Bool) (x : WR) (k : Bool → Nat → α) :
    (cstL2 h w m2 m3 m4 m5 m6 m7 fun cs => bodyR2 tau h w cs negPW x k) =
    (cstL2 h w m2 m3 m4 m5 m6 m7 fun cs => fastR2 (m2*h*w) tau h w cs negPW x k) := by
  apply congrArg (cstL2 h w m2 m3 m4 m5 m6 m7)
  funext cs
  simp only [bodyR2, chainR2, fastR2, strict_eq, signed_eq, signStep]

theorem useR3 (tau m3t : Nat) (sAm : Bool) (x : WR) (f2 : Nat) (k : Bool → Nat → α) :
    (cstL3r h w m2 m3 m4 m5 m6 m7 fun cs => bodyR3 tau h w m3t cs sAm x f2 k) =
    (cstL3r h w m2 m3 m4 m5 m6 m7 fun cs => fastR3 (m3*h*w) tau h w m3t cs sAm x f2 k) := by
  apply congrArg (cstL3r h w m2 m3 m4 m5 m6 m7)
  funext cs
  simp only [bodyR3, chainR3x, chainR3, chainR3t, fastR3, strict_eq, one_eq]
  cases m3t == 0 <;> rfl

theorem useR4 (tau f2 : Nat) (k : Nat → α) :
    (cstL45 h w m2 m3 m4 m5 m6 m7 fun cs => bodyR4 tau h w cs f2 k) =
    (cstL45 h w m2 m3 m4 m5 m6 m7 fun cs => fastR4 (m4*h*w) tau h w cs f2 k) := by
  apply congrArg (cstL45 h w m2 m3 m4 m5 m6 m7)
  funext cs
  simp only [bodyR4, chainR4, fastR4, strict_eq, one_eq]

theorem useR5 (tau : Nat) (sA : Bool) (x : WR) (f4 : Nat) (k : Bool → Nat → Nat → Nat → α) :
    (cstL45 h w m2 m3 m4 m5 m6 m7 fun cs => bodyR5 tau h w cs sA x f4 k) =
    (cstL45 h w m2 m3 m4 m5 m6 m7 fun cs => fastR5 (m5*h*w) tau h w cs sA x f4 k) := by
  apply congrArg (cstL45 h w m2 m3 m4 m5 m6 m7)
  funext cs
  simp only [bodyR5, fastR5, strict_eq, one_eq]

end PrimeAP.ShortMul
end
end

section
/-! Truncated T products. Adapted from wanyank's MEngine and MChainS,
Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

noncomputable section
namespace PrimeAP.ShortMul
open Pilot Pilot.ChainH Pilot.ChainS Pilot.Check95

def shortT (TW B m2 m3 m4 m5 m6 m7 : Nat) (T : WR) : Bool :=
  natStrict (1 <<< (m2 * TW)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  natStrict ((1 <<< (m3 * TW)) - 1) fun l3 =>
  natStrict ((1 <<< (m4 * TW)) - 1) fun l4 =>
  natStrict ((1 <<< (m5 * TW)) - 1) fun l5 =>
  natStrict ((1 <<< (m6 * TW)) - 1) fun l6 =>
  natStrict ((1 <<< (m7 * TW)) - 1) fun l7 =>
  natStrict (two ((m2 * TW + 1) / 2) T.P0 T.W T.R1 (T.R1 <<< TW) l2) fun t2 =>
  natStrict (one ((m3 * TW + 1) / 2) (t2 &&& l3) T.Am 0 l3) fun t3 =>
  natStrict (t2 &&& l4) fun t24 =>
  natStrict (one ((m4 * TW + 1) / 2) t24 t24 0 l4) fun t4 =>
  natStrict (one ((m5 * TW + 1) / 2) t4 (T.A <<< TW) 0 l5) fun t5 =>
  natStrict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  natStrict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  natStrict ((p2 / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))) fun thi =>
  [tchk TW thi T.P0, tchk TW thi T.W, tchk TW thi T.R1, tchk TW thi T.A, tchk TW thi T.Am,
   tchk TW thi t2, tchk TW thi t3, tchk TW thi t4, tchk TW thi t5, tchk TW thi t6,
   tchk TW thi t7].all (fun d => d == 0)

theorem useT (TW B m2 m3 m4 m5 m6 m7 : Nat) (T : WR) :
    okT TW B m2 m3 m4 m5 m6 m7 T = shortT TW B m2 m3 m4 m5 m6 m7 T := by
  simp only [okT, chainT, shortT, strict_eq, two_eq, one_eq, Nat.add_zero]

end PrimeAP.ShortMul
end
end

section
noncomputable section

/-! Balanced batches of word concatenations for wanyank's Pilot.WordsP
in Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

namespace PrimeAP.Parts
open Pilot Pilot.WordsP

abbrev Rows := List (Nat × Nat)

def bundle (u : Nat) (rs : Rows) : Nat → Rows
  | 0 => rs
  | n + 1 => pairS u (bundle u rs n)

theorem step (u k : Nat) (rs : Rows) : catS u (k + 1) rs = catS u k (pairS u rs) := by
  match rs with
  | [] => cases k <;> rfl
  | [(_, _)] => cases k <;> rfl
  | (_, _) :: (_, _) :: _ => rfl

theorem merge (u k n : Nat) (rs : Rows) :
    catS u (k + n) rs = catS u k (bundle u rs n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n from by omega, ih, step]
    rfl

def valid (rs : Rows) : Nat → List Nat → Prop
  | n, [] => n = rs.length
  | n, y :: ys => y = (rs.getD n (0, 0)).2 ∧ valid rs (n + 1) ys

def refill (rs : Rows) : Nat → List Nat → Rows
  | _, [] => []
  | n, y :: ys => ((rs.getD n (0, 0)).1, y) :: refill rs (n + 1) ys

theorem len {rs : Rows} {n : Nat} {ys : List Nat} (h : valid rs n ys) :
    n + ys.length = rs.length := by
  induction ys generalizing n with
  | nil => exact h
  | cons y ys ih =>
    have ht := ih h.2
    rw [List.length_cons]
    omega

theorem advance (rs : Rows) (i : Nat) (hi : i < rs.length) :
    rs.drop i = rs.getD i (0, 0) :: rs.drop (i + 1) := by
  induction rs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem fill {rs : Rows} {n : Nat} {ys : List Nat} (h : valid rs n ys) :
    refill rs n ys = rs.drop n := by
  induction ys generalizing n with
  | nil =>
    have he : n = rs.length := h
    rw [he, List.drop_length]
    rfl
  | cons y ys ih =>
    have hl := len h
    rw [List.length_cons] at hl
    rw [refill, ih h.2, advance rs n (by omega), h.1]

theorem recover (k : Nat) {u n : Nat} {rs : Rows} {ys : List Nat}
    (h : valid (bundle u rs n) 0 ys) :
    catS u (k + n) rs = catS u k (refill (bundle u rs n) 0 ys) := by
  rw [merge, fill h, List.drop_zero]

end PrimeAP.Parts

/-! Fast repeated masks for wanyank's Pilot.NodesPK.reGs
in Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

namespace PrimeAP.Compact
open Pilot Pilot.NodesP Pilot.NodesPK Pilot.Swar PrimeAP.ShortMul

theorem pat_mul (w x d : Nat) : pattern w x d = pattern w 1 d * x := by
  induction d with
  | zero => exact (Nat.one_mul x).symm
  | succ d ih =>
    rw [pattern, pattern, strict_eq, strict_eq, ih, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_right_comm _ _ x]

theorem pat_rep (w d : Nat) (_hw : w ≠ 0) :
    pattern w 1 d * (2 ^ w - 1) + 1 = 2 ^ (w * (1 <<< d)) := by
  induction d with
  | zero =>
    simp only [pattern, Nat.one_mul, Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  | succ d ih =>
    have e : (1 : Nat) <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [pattern, strict_eq, Nat.shiftLeft_eq, Nat.add_mul,
      Nat.mul_right_comm _ _ (2 ^ w - 1), e, Nat.mul_add, Nat.pow_add]
    rw [Nat.add_right_comm _ _ 1, ih, Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, ih]

theorem pattern_eq (w x d : Nat) :
    (if w = 0 then 0 else pattern w x d) = ones w (1 <<< d) * x := by
  by_cases hw : w = 0
  · subst w
    simp [ones]
  · have hp : 0 < 2 ^ w - 1 := by
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w by omega)
      omega
    have hu : ones w (1 <<< d) = pattern w 1 d := by
      unfold ones
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq 1 w, Nat.one_mul, Nat.one_mul]
      apply Nat.div_eq_of_eq_mul_left hp
      exact Nat.sub_eq_of_eq_add (pat_rep w d hw).symm
    rw [ite_eq_right hw, hu, pat_mul]

def quick (w1 w2 d k V : Nat) : Nat :=
  let w := w1 * (1 <<< (k + 1))
  natStrict (if w = 0 then 0 else pattern w (lowMask (w1 * (1 <<< k))) (d - (k + 1))) fun M =>
  natStrict (V &&& M) fun lo =>
  lo + ((V - lo) >>> ((w1 - w2) * (1 <<< k)))

def compact (w1 w2 d : Nat) : Nat → Nat → Nat
  | 0, V => V
  | j + 1, V => quick w1 w2 d j (compact w1 w2 d j V)

theorem compact_eq (w1 w2 d j V : Nat) : compact w1 w2 d j V = cmpLev w1 w2 d j V := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [compact, cmpLev, ih]
    simp only [quick, pattern_eq, cmpStep]

theorem cmp_self (w d j V : Nat) : cmpLev w w d j V = V := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [cmpLev, ih, cmpStep, strict_eq, Nat.sub_self, Nat.zero_mul, Nat.shiftRight_zero]
    exact Nat.add_sub_of_le Nat.and_le_left

def compress (w1 w2 d V : Nat) : Nat :=
  if w1 = w2 then V else compact w1 w2 d d V

theorem compress_eq (w1 w2 d V : Nat) : compress w1 w2 d V = compW w1 w2 d V := by
  unfold compress compW
  split
  · subst w1
    exact (cmp_self _ _ _ _).symm
  · exact compact_eq _ _ _ _ _

def fastG (L1 L2 hs w nW d r : Nat) : Nat :=
  compress L1 L2 d (((r &&& lowMask (L1 * nW)) >>> (hs * w)) &&& (ones L1 nW * lowMask (hs * w))) +
    ((r >>> (L1 * nW)) <<< (L2 * nW))

def fastGs (L1 L2 hs w nW d nf X : Nat) : Nat :=
  NodesU.catW (L2 * nW + 256 * hs)
    ((List.range nf).map fun i => fastG L1 L2 hs w nW d (NodesU.fld (L1 * nW + 256 * hs) i X))

theorem useGs (L1 L2 hs w nW d nf X : Nat) :
    reGs L1 L2 hs w nW d nf X = fastGs L1 L2 hs w nW d nf X := by
  simp only [reGs, fastGs, reG, fastG, compress_eq]

end PrimeAP.Compact

/-! Construct a mask only when a level reads it. Adapted from wanyank's MChainS
and MEngine (Task6e0f1bf5168b5b9e6f14218d, Apache-2.0). -/

namespace PrimeAP.LazyMask
open Pilot Pilot.ChainH Pilot.ChainS PrimeAP.ShortMul

def cstUFast {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CU → α) : α :=
  let p2 := (1 <<< (m2 * (2*h*w)))
  let onw := (p2 / ((1 <<< (2*h*w)) - 1))
  let mh2 := (onw * patHi h w)
  let mh3 := (mh2 >>> ((m2 - m3) * (2*h*w)))
  let mh4 := (mh2 >>> ((m2 - m4) * (2*h*w)))
  let mh5 := (mh2 >>> ((m2 - m5) * (2*h*w)))
  let mh6 := (mh2 >>> ((m2 - m6) * (2*h*w)))
  let mh7 := (mh2 >>> ((m2 - m7) * (2*h*w)))
  k ⟨onw, mh2, mh3, mh4, mh5, mh6, mh7⟩

theorem useU {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CU → α) :
    cstU h w m2 m3 m4 m5 m6 m7 k = cstUFast h w m2 m3 m4 m5 m6 m7 k := by
  simp only [cstU, cstUFast, strict_eq]

def cstL2Fast {α : Type} (h w m2 _m3 _m4 _m5 _m6 _m7 : Nat) (k : CS → α) : α :=
  let p22 := (1 <<< (m2 * (2*h*w)))
  let onw := (p22 / ((1 <<< (2*h*w)) - 1))
  let mh2 := (onw * patHi h w)
  let ms2 := (onw * patBias h w)
  let cd2 := (onw * patCd h w)
  let lm2 := (p22 - 1)
  k ⟨mh2, 0, 0, 0, 0, 0, ms2, 0, cd2, 0, 0, 0, 0, 0, p22, 0, 0, 0, lm2, 0, 0, 0, 0, 0, 0⟩

theorem useL2 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) :
    cstL2 h w m2 m3 m4 m5 m6 m7 k = cstL2Fast h w m2 m3 m4 m5 m6 m7 k := by
  simp only [cstL2, cstL2Fast, strict_eq]

def cstL3rFast {α : Type} (h w m2 m3 _m4 _m5 _m6 _m7 : Nat) (k : CS → α) : α :=
  let p22 := (1 <<< (m2 * (2*h*w)))
  let onw := (p22 / ((1 <<< (2*h*w)) - 1))
  let mh2 := (onw * patHi h w)
  let mh3 := (mh2 >>> ((m2 - m3) * (2*h*w)))
  let ms2 := (onw * patBias h w)
  let cd2 := (onw * patCd h w)
  let cd3 := (cd2 >>> ((m2 - m3) * (2*h*w)))
  let k22 := (p22 - cd2)
  k ⟨mh2, mh3, 0, 0, 0, 0, ms2, 0, cd2, cd3, 0, 0, 0, 0, p22, 0, 0, 0, 0, 0, 0, 0, k22, 0, 0⟩

theorem useL3r {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) :
    cstL3r h w m2 m3 m4 m5 m6 m7 k = cstL3rFast h w m2 m3 m4 m5 m6 m7 k := by
  simp only [cstL3r, cstL3rFast, strict_eq]

def cstL45Fast {α : Type} (h w m2 _m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  let p22 := (1 <<< (m2 * (2*h*w)))
  let onw := (p22 / ((1 <<< (2*h*w)) - 1))
  let mh2 := (onw * patHi h w)
  let mh4 := (mh2 >>> ((m2 - m4) * (2*h*w)))
  let mh5 := (mh2 >>> ((m2 - m5) * (2*h*w)))
  let mh7 := (mh2 >>> ((m2 - m7) * (2*h*w)))
  let ms2 := (onw * patBias h w)
  let cd2 := (onw * patCd h w)
  let cd4 := (cd2 >>> ((m2 - m4) * (2*h*w)))
  let cd5 := (cd2 >>> ((m2 - m5) * (2*h*w)))
  let k22 := (p22 - cd2)
  let p24 := (1 <<< (m4 * (2*h*w)))
  let lm4 := (p24 - 1)
  let k24 := (p24 - cd4)
  let p26 := (1 <<< (m6 * (2*h*w)))
  let lm6 := (p26 - 1)
  k ⟨mh2, 0, mh4, mh5, 0, mh7, ms2, 0, cd2, 0, cd4, cd5, 0, 0, p22, p24, p26, 0, 0, lm4, lm6, 0, k22, k24, 0⟩

theorem useL45 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) :
    cstL45 h w m2 m3 m4 m5 m6 m7 k = cstL45Fast h w m2 m3 m4 m5 m6 m7 k := by
  simp only [cstL45, cstL45Fast, strict_eq]

def cstL67Fast {α : Type} (h w m2 _m3 m4 _m5 m6 m7 : Nat) (k : CS → α) : α :=
  let p22 := (1 <<< (m2 * (2*h*w)))
  let onw := (p22 / ((1 <<< (2*h*w)) - 1))
  let mh2 := (onw * patHi h w)
  let mh6 := (mh2 >>> ((m2 - m6) * (2*h*w)))
  let mh7 := (mh2 >>> ((m2 - m7) * (2*h*w)))
  let ms2 := (onw * patBias h w)
  let ms6 := (ms2 >>> ((m2 - m6) * (2*h*w)))
  let cd2 := (onw * patCd h w)
  let cd6 := (cd2 >>> ((m2 - m6) * (2*h*w)))
  let cd7 := (cd2 >>> ((m2 - m7) * (2*h*w)))
  let k22 := (p22 - cd2)
  let p24 := (1 <<< (m4 * (2*h*w)))
  let lm4 := (p24 - 1)
  let p26 := (1 <<< (m6 * (2*h*w)))
  let lm6 := (p26 - 1)
  let p27 := (1 <<< (m7 * (2*h*w)))
  let lm7 := (p27 - 1)
  let k27 := (p27 - cd7)
  k ⟨mh2, 0, 0, 0, mh6, mh7, ms2, ms6, cd2, 0, 0, 0, cd6, cd7, p22, p24, p26, p27, 0, lm4, lm6, lm7, k22, 0, k27⟩

theorem useL67 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) :
    cstL67 h w m2 m3 m4 m5 m6 m7 k = cstL67Fast h w m2 m3 m4 m5 m6 m7 k := by
  simp only [cstL67, cstL67Fast, strict_eq]

end PrimeAP.LazyMask
end
end

section
/-!
# Paired lanes for the small moduli

The original slot width can be too small to store a first moment. Separate
even and odd indices and fold at twice the original width. This changes
neither the width of a stored record nor the layout of the chain. Widen
only the window used for the final checks.

The record layout and the field interfaces are adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d, MEngine, MEngineB, MNodes and K15
(Apache-2.0).
-/

noncomputable section
namespace PrimeAP.Wide

def pairLane (lb w m off Y : Nat) : Nat × Nat :=
  Pilot.NodesL.foldT (Pilot.NodesU.foldPair (2 * lb) (Pilot.NodesPK.planeL (2 * lb) m off w Y))

def foldLane (lb w c off Y : Nat) : Nat :=
  let e := pairLane lb w ((c+1)/2) off Y
  let o := pairLane lb w ((c+1)/2) (lb+off) Y
  Pilot.NodesU.fld 256 0 ((e.1 + o.1) + ((2 * (e.2 + o.2) + o.1) <<< 128))

def folds (lb hs w c Y : Nat) : Nat :=
  Pilot.NodesU.catW 256 ((List.range hs).map fun b => foldLane lb w c ((hs+b)*w) Y)

def recC (lb hs w nW _C c X : Nat) : Nat :=
  (X >>> (lb*c)) + (folds lb hs w c (X &&& Pilot.lowMask (lb*c)) <<< (lb*nW))

def extW (lb hs w nW : Nat) (cs Xs : List Nat) : Nat :=
  Pilot.NodesU.catW (lb*nW + 256*hs) ((List.range (min cs.length Xs.length)).map
    fun i => recC lb hs w nW (cs.getD i 0) (cs.getD i 0) (Xs.getD i 0))

def rec1 (lb hs w n1 bias : Nat) (pos : Bool) (A : Nat) : Nat :=
  Pilot.natStrict ((Pilot.ones lb n1 * Pilot.NodesPK.subC w hs (bias * (1 <<< (w - 1)))) <<< (hs * w))
    fun B => folds lb hs w n1 (bif pos then B + A else B - A)

def expandOne (lb L hs nW d V : Nat) : Nat :=
  Pilot.NodesU.fld (L*nW + 256*hs) 0
    (Pilot.NodesU.spreadW lb L d (V &&& Pilot.lowMask (lb*nW)) + ((V >>> (lb*nW)) <<< (L*nW)))

def expand (lb L hs nW d nf X : Nat) : Nat :=
  Pilot.NodesU.catW (L*nW + 256*hs) ((List.range nf).map
    fun j => expandOne lb L hs nW d (Pilot.NodesU.fld (lb*nW + 256*hs) j X))

end PrimeAP.Wide
end
end

section
/-! Faster window widening. The source definitions are adapted from wanyank's
MEngine in Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/
noncomputable section
namespace PrimeAP.Compact
open Pilot Pilot.Swar Pilot.NodesU PrimeAP.ShortMul PrimeAP.Wide

theorem spread_eq (w1 w2 d k V : Nat) (h : 0 < w2) :
    sprLev w1 w2 d k V = spreadRows w1 w2 d k V := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih =>
    have hp : w2 * (1 <<< (k + 1)) ≠ 0 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.ne_of_gt (Nat.mul_pos h (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
    have pe := pattern_eq (w2 * (1 <<< (k + 1))) (lowMask (w1 * (1 <<< k))) (d - (k+1))
    rw [ite_eq_right hp] at pe
    rw [sprLev, ih, spreadRows]
    simp only [sprStep, strict_eq, ← pe, Nat.sub_sub]
    rw [Nat.mul_comm (1 <<< (k+1)) w2, Nat.mul_comm (1 <<< k) w1,
        Nat.mul_comm (1 <<< k) (w2-w1)]

def widen (L lb hs nW d V : Nat) : Nat :=
  fld (L*nW + 256*hs) 0
    (spreadRows lb L d d (V &&& lowMask (lb*nW)) + ((V >>> (lb*nW)) <<< (L*nW)))

def widenAll (lb L hs nW d nf X : Nat) : Nat :=
  catW (L*nW + 256*hs) ((List.range nf).map
    fun j => widen L lb hs nW d (fld (lb*nW + 256*hs) j X))

theorem useWide (lb hs nW d nf X : Nat) :
    expand lb 216 hs nW d nf X = widenAll lb 216 hs nW d nf X := by
  simp only [expand, widenAll, expandOne, widen, spreadW, spread_eq _ _ _ _ _ (by decide : 0 < 216)]

theorem useWideTwo {lb hs nW d X U V : Nat}
    (hu : U = widen 216 lb hs nW d (fld (lb*nW + 256*hs) 0 X))
    (hv : V = widen 216 lb hs nW d (fld (lb*nW + 256*hs) 1 X)) :
    expand lb 216 hs nW d 2 X = catW (216*nW + 256*hs) [U, V] := by
  rw [useWide, hu, hv]
  rfl

end PrimeAP.Compact
end
end
