import Conjectures.MolsTen.UuTargetKleinFour.WheelModel

namespace KTen.Front
namespace WCheck

abbrev Four := Nat × Nat × Nat × Nat

def live (k : Nat) := (List.range 82).filter fun i => !(Nat.beq (pm k i) 0)
def later (k i : Nat) (xs : List Nat) := xs.filter fun j =>
  decide (i < j) && Nat.beq (Nat.land (pm k i) (pm k j)) 0

def quads (k : Nat) : List Four :=
  let xs := live k
  xs.flatMap fun i =>
    let ys := later k i xs
    ys.flatMap fun j =>
      let zs := later k j ys
      zs.flatMap fun l =>
        (later k l zs).map fun n => (i,j,l,n)

def rowCheck (k t u : Nat) : Bool :=
  (List.range 36).all fun e => !(pm k u).testBit e || Nat.beq (codeAt (links k e) t) u

def verify (k : Nat) : Bool :=
  (quads k).zipIdx.all fun z =>
    let q := z.1
    let t := z.2
    decide (t < 224) && (quart q.1 q.2.1 q.2.2.1 q.2.2.2).all (rowCheck k t)

def hitsCheck (k : Nat) :=
  (List.range 36).all fun e =>
    (List.range 82).all fun u => !(pm k u).testBit e || (hits k e).testBit u

def boundCheck (k : Nat) :=
  (List.range 36).all fun e =>
    (List.range 224).all fun i => decide (codeAt (links k e) i < 82)


theorem live_in {k i : Nat} (hi : i < 82) (hp : pm k i ≠ 0) : i ∈ live k := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hi,?_⟩
  change (!(pm k i == 0)) = true
  simp [hp]

theorem later_in {k i j : Nat} {xs : List Nat} (hj : j ∈ xs)
    (hij : i < j) (hp : pm k i &&& pm k j = 0) : j ∈ later k i xs := by
  apply List.mem_filter.mpr
  refine ⟨hj,?_⟩
  change (decide (i < j) && ((pm k i &&& pm k j) == 0)) = true
  simp [hij,hp]

theorem quad_in {k i j l n : Nat} (h : Quad k i j l n) : (i,j,l,n) ∈ quads k := by
  obtain ⟨a,b,c,d,hi,hj,hl,hn,hij,hil,hin,hjl,hjn,hln⟩ := h
  have ih := live_in (by omega) hi
  have jh := later_in (live_in (by omega) hj) a hij
  have lh := later_in (later_in (live_in (by omega) hl) (by omega) hil) b hjl
  have nh := later_in (later_in (later_in (live_in d hn) (by omega) hin) (by omega) hjn) c hln
  exact List.mem_flatMap.mpr ⟨i,ih,List.mem_flatMap.mpr ⟨j,jh,List.mem_flatMap.mpr
    ⟨l,lh,List.mem_map.mpr ⟨n,nh,rfl⟩⟩⟩⟩

theorem row_read {k t u e : Nat} (hr : rowCheck k t u = true) (he : e < 36)
    (h : (pm k u).testBit e = true) : codeAt (links k e) t = u := by
  have hx := List.all_eq_true.mp hr e (List.mem_range.mpr he)
  change (!(pm k u).testBit e || (codeAt (links k e) t == u)) = true at hx
  simpa [h] using hx

theorem verify_read {k i j l n : Nat} (hv : verify k = true) (hq : Quad k i j l n) :
    ∃ t : Nat, t < 224 ∧ ∀ u ∈ quart i j l n, ∀ e : Nat, e < 36 →
      (pm k u).testBit e = true → codeAt (links k e) t = u := by
  obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp (quad_in hq)
  have hz : ((i,j,l,n), t) ∈ (quads k).zipIdx := List.mem_zipIdx_iff_getElem?.mpr ht
  have hx := List.all_eq_true.mp hv _ hz
  change (decide (t < 224) && (quart i j l n).all (rowCheck k t)) = true at hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
  exact ⟨t,hx.1,fun u hu _ he hp => row_read (List.all_eq_true.mp hx.2 u hu) he hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem hitsCheck0 : hitsCheck 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem boundCheck0 : boundCheck 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem verify0 : verify 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem hitsCheck1 : hitsCheck 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem boundCheck1 : boundCheck 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem verify1 : verify 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem hitsCheck2 : hitsCheck 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem boundCheck2 : boundCheck 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem verify2 : verify 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem hitsCheck3 : hitsCheck 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem boundCheck3 : boundCheck 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem verify3 : verify 3 = true := by decide +kernel

theorem split4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) {k : Nat}
    (hk : k < 4) : P k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> assumption

theorem allHits (k : Nat) (hk : k < 4) : hitsCheck k = true :=
  split4 (P:=fun j => hitsCheck j = true) hitsCheck0 hitsCheck1 hitsCheck2 hitsCheck3 hk

theorem allBounds (k : Nat) (hk : k < 4) : boundCheck k = true :=
  split4 (P:=fun j => boundCheck j = true) boundCheck0 boundCheck1 boundCheck2 boundCheck3 hk

theorem allVerify (k : Nat) (hk : k < 4) : verify k = true :=
  split4 (P:=fun j => verify j = true) verify0 verify1 verify2 verify3 hk

end WCheck

theorem wheel_sound (k i j l n : Nat) (hk : k < 4) (hq : Quad k i j l n) :
    ∃ t : Nat, t < 224 ∧ ∀ u ∈ quart i j l n, ∀ e : Nat, e < 36 →
      (pm k u).testBit e = true → codeAt (links k e) t = u :=
  WCheck.verify_read (WCheck.allVerify k hk) hq

theorem hits_sound (k e u : Nat) (hk : k < 4) (he : e < 36) (hu : u < 82) :
    (pm k u).testBit e = true → (hits k e).testBit u = true := by
  intro hp
  have h := List.all_eq_true.mp (WCheck.allHits k hk) e (List.mem_range.mpr he)
  have hx := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  simpa [hp] using hx

theorem links_small (k e i : Nat) (hk : k < 4) (he : e < 36) (hi : i < 224) :
    codeAt (links k e) i < 82 := by
  have h := List.all_eq_true.mp (WCheck.allBounds k hk) e (List.mem_range.mpr he)
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end KTen.Front

