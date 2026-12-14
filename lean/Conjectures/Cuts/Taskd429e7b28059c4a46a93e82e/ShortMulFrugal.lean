import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs

/-! Separate the two products in the cyclic second moment.
The original folded operations are from wanyank's MEngine and MChainS in
Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). -/

noncomputable section
namespace PrimeAP.Frugal
open Pilot Pilot.ChainH Pilot.ChainS Pilot.CheckP Pilot.Check95 PrimeAP.ShortMul

def tag (n : Nat) (b : Bool) : Nat := n * 2 + b.toNat

def taggedOk (n : Nat) : Bool := n % 2 == 1

theorem half_tag (n : Nat) (b : Bool) : tag n b / 2 = n := by
  cases b <;> simp only [tag, Bool.toNat, Bool.cond_false, Bool.cond_true] <;> omega

theorem get_tag (n : Nat) (b : Bool) : taggedOk (tag n b) = b := by
  cases b
  · change ((n * 2 + 0) % 2 == 1) = false
    rw [show (n * 2 + 0) % 2 = 0 by omega]
    rfl
  · change ((n * 2 + 1) % 2 == 1) = true
    rw [show (n * 2 + 1) % 2 = 1 by omega]
    rfl

def fstProd (l c : Nat) (g : WR) : Nat :=
  tag (mulLow l g.P0 (g.W * c)) (Nat.ble 1 g.P0 && Nat.ble 1 g.W)

def sndProd (l h w c : Nat) (g : WR) : Nat :=
  tag (mulLow l g.R1 (g.R1 * (c <<< (2*h*w)))) (Nat.ble 1 g.R1)

variable {α : Type}

theorem g2 {l h w u v : Nat} {G : WR}
    (hu : u = fstProd l (cm h w) G) (hv : v = sndProd l h w (cm h w) G)
    (b : Nat) (cu : CU) (k : Bool → Nat → α) :
    fastG2 l h w b cu G k =
      (let f2 := if cu.mh2 >>> (l + l) = 0 then (u / 2 + v / 2) &&& cu.mh2
                 else (G.P0 * (G.W * cm h w) + G.R1 * (G.R1 * (cm h w <<< (2*h*w)))) &&& cu.mh2
       k (okG cu h w b [f2] && (taggedOk u && taggedOk v)) f2) := by
  simp only [hu, hv, fastG2, fstProd, sndProd, strict_eq, two, half_tag, get_tag,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

theorem r2 {l h w u v tau : Nat} {G : WR}
    (hu : u = fstProd l (foldC tau h w) G) (hv : v = sndProd l h w (foldC tau h w) G)
    (neg : Bool) (cs : CS) (k : Bool → Nat → α) :
    fastR2 l tau h w cs neg G k =
      (let f2 := if cs.mh2 >>> (l+l) = 0 ∧ cs.lm2 >>> (l+l) = 0 ∧ cs.lm2 ≤ cs.p22
                 then signStep neg (u / 2) (v / 2) cs.p22 cs.lm2 cs.ms2 cs.mh2
                 else signStep neg (G.P0 * (G.W * foldC tau h w))
                   (G.R1 * (G.R1 * (foldC tau h w <<< (2*h*w)))) cs.p22 cs.lm2 cs.ms2 cs.mh2
       k (taggedOk u && taggedOk v) f2) := by
  simp only [hu, hv, fastR2, fstProd, sndProd, strict_eq, signed, half_tag, get_tag,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

open Pilot.NodesU Pilot.NodesPK PrimeAP.Compact

theorem gs {lb lr hs w nW d X U V : Nat}
    (hu : U = fastG lb lr hs w nW d (fld (lb*nW + 256*hs) 0 X))
    (hv : V = fastG lb lr hs w nW d (fld (lb*nW + 256*hs) 1 X)) :
    reGs lb lr hs w nW d 2 X = catW (lr*nW + 256*hs) [U, V] := by
  rw [useGs, hu, hv]
  rfl

end PrimeAP.Frugal
end
