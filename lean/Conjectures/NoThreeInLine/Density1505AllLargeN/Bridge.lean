import Conjectures.NoThreeInLine.Density1505AllLargeN.Quick

namespace Radial1505.Wavefront.Quick
open IntegerRay CornerScore
namespace Delta

theorem nat_val (n : ℕ) : (nat n).val = n := by simp [nat,val]

theorem plus_val (x y : Delta) : (plus x y).val = x.val + y.val := by
  simp only [val,plus,Nat.add_eq,Nat.cast_add]
  ring

theorem minus_val (x y : Delta) : (minus x y).val = x.val - y.val := by
  simp only [val,minus,Nat.add_eq,Nat.cast_add]
  ring

theorem flip_val (x : Delta) : (flip x).val = -x.val := by
  simp [flip,val]

theorem byNat_val (n : ℕ) (x : Delta) : (byNat n x).val = n * x.val := by
  simp [byNat,val,Nat.mul_eq,mul_sub]

theorem divide_val (x : Delta) {d : ℕ} (hd : 0 < d) : (divide x d).val = x.val / d := by
  change ((↑((x.pos+x.neg*(d-1))/d):ℤ) - x.neg) = _
  rw [Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, Int.natCast_sub hd, Nat.cast_one]
  rw [show (x.pos:ℤ)+x.neg*((d:ℤ)-1) = x.val + x.neg * (d:ℤ) by unfold val; ring,
    Int.add_mul_ediv_right _ _ (by positivity)]
  exact add_sub_cancel_right _ _

theorem upper_val (x : Delta) {d : ℕ} (hd : 0 < d) :
    (upperDiv x d).val = ceilDiv x.val d := by
  rw [upperDiv,flip_val,divide_val _ hd,flip_val,ceilDiv]

theorem le_val (x y : Delta) : le x y = true ↔ x.val ≤ y.val := by
  rw [le,Nat.ble_eq,Nat.add_eq,Nat.add_eq]
  unfold val
  omega

theorem lower_val (x y : Delta) : (lower x y).val = min x.val y.val := by
  simp only [lower,Bool.cond_eq_ite,le_val,apply_ite val,min_def]

theorem higher_val (x y : Delta) : (higher x y).val = max x.val y.val := by
  simp only [higher,Bool.cond_eq_ite,le_val,apply_ite val,max_def]

theorem trim_val (x : Delta) : (trim x:ℤ) = max 0 x.val := by
  rw [trim,Nat.sub_eq,← Int.toNat_sub,Int.ofNat_toNat,max_comm]
  rfl

theorem mag_val (x : Delta) : mag x = x.val.natAbs := by
  simp only [mag,Nat.add_eq,Nat.sub_eq,val]
  omega

end Delta

open Delta

def view (q : Four Delta) : Four ℤ := q.map val
def cast4 (q : Four ℕ) : Four ℤ := q.map (fun x : ℕ => (x:ℤ))
def data (p : Data) : Setup := ⟨view p.X, view p.Y, view p.L, view p.U, p.J⟩

theorem get_view (u : Four Delta) (v : Fin 4) : (view u).get v = (u.get v).val :=
  Four.get_map ..

theorem get_cast4 (u : Four ℕ) (v : Fin 4) : (cast4 u).get v = (u.get v:ℤ) :=
  Four.get_map ..

theorem view_sum (u : Four Delta) : (sum4 u).val = (view u).sum := by
  simp only [sum4,plus_val,view,Four.map,Four.sum]

theorem view_low (u : Four Delta) : (low u).val = minimum (view u) := by
  simp only [low,lower_val,view,Four.map,minimum]

theorem view_high (u : Four Delta) : (high u).val = maximum (view u) := by
  simp only [high,higher_val,view,Four.map,maximum]

theorem view_plus (p q : Four Delta) : view (plus4 p q) = (view p).add (view q) := by
  apply Four.eq_of_get
  intro v
  simp only [plus4,Four.add,get_view,Four.get_zip,plus_val]

theorem view_zero : view (Four.fill (nat 0)) = Four.fill 0 := by
  simp [view,Four.map,Four.fill,nat_val]

theorem view_min (p q : Four Delta) :
    view (Four.zip lower p q) = Four.zip min (view p) (view q) := by
  apply Four.eq_of_get
  intro v
  simp only [get_view,Four.get_zip,lower_val]

theorem view_fill (n : ℕ) : view (Four.fill (nat n)) = Four.fill (n:ℤ) := by
  simp [view,Four.map,Four.fill,nat_val]

theorem cast_fill (n : ℕ) : cast4 (Four.fill n) = Four.fill (n:ℤ) := by rfl

theorem view_rem (R : ℕ) (q : Four Delta) :
    view (rem4 R q) = remaining (R:ℤ) (view q) := by
  apply Four.eq_of_get
  intro v
  simp only [remaining,rem4,get_view,Four.get_map,minus_val,nat_val]

theorem view_clip (R : ℕ) (q : Four Delta) :
    cast4 (clip R q) = (remaining (R:ℤ) (view q)).map (max 0) := by
  rw [← view_rem]
  apply Four.eq_of_get
  intro v
  simp only [clip,get_cast4,Four.get_map,trim_val,get_view]

theorem cast_sum (u : Four ℕ) : (cast4 u).sum = (u.sum:ℤ) := by
  simp [cast4,Four.map,Four.sum]

theorem view_best (p : Four ℕ) (R : ℕ) (q : Four Delta) :
    cast4 (best p (clip R q)) = betterUpper (cast4 p) (remaining R (view q)) := by
  simp only [betterUpper,best,Bool.cond_eq_ite,Nat.ble_eq,← view_clip,cast_sum,Nat.cast_lt]
  split_ifs <;> first | rfl | omega

theorem view_useLow (p : Four Delta) : view (useLow p) = takeLower (view p) := by
  simp only [useLow,Bool.cond_eq_ite,Nat.ble_eq,takeLower,← view_sum]
  have h : (sum4 p).pos ≤ (sum4 p).neg ↔ ¬ 0 < (sum4 p).val := by unfold val; omega
  simp only [h,ite_not]
  split_ifs <;> rfl

theorem setup_ext {u v : Setup} (hx : u.xs = v.xs) (hy : u.ys = v.ys)
    (hl : u.down = v.down) (hu : u.up = v.up) (hj : u.firstRow = v.firstRow) : u = v := by
  cases u
  cases v
  simp_all

theorem view_make (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    data (make B N a axis r s) = setup B N a axis r s := by
  let X := (make B N a axis r s).X
  let Y := (make B N a axis r s).Y
  have hx : view X = (coordinates B axis r s).1 := by
    dsimp only [X,make,coordinates,vertexOffset]
    cases r <;> by_cases h : axis.val = 0 <;>
      simp [h,view,Four.map,val,nat,Nat.add_eq,sub_add_eq_sub_sub]
  have hy : view Y = (coordinates B axis r s).2 := by
    dsimp only [Y,make,coordinates]
    cases s <;> by_cases h : axis.val = 0 <;>
      simp [h,view,Four.map,val,nat,Nat.add_eq,sub_add_eq_sub_sub]
  let D := N*N+(a+1)*(a+1)
  have hd : 0 < D := by unfold D; positivity
  let f := Four.zip (fun x y => byNat (2*N)
    (plus (byNat N (minus (nat (corner r)) x))
      (byNat (cond s (a+1) a) (minus (nat (corner s)) y)))) X Y
  let g := Four.zip (fun (x y : ℤ) => 2 * (N : ℤ) *
    (N * ((corner r : ℤ) - x) + ((if s then a + 1 else a : ℕ) : ℤ) * ((corner s : ℤ) - y)))
      (coordinates B axis r s).1 (coordinates B axis r s).2
  have hf : view f = g := by
    unfold g f
    rw [← hx,← hy]
    apply Four.eq_of_get
    intro v
    simp only [get_view,Four.get_zip,byNat_val,plus_val,minus_val,nat_val,
      Nat.cast_mul,Nat.cast_ofNat,Bool.cond_eq_ite]
  have he : (D:ℤ) = N * (N:ℤ) + (a+1:ℤ)^2 := by simp [D,pow_two]
  refine setup_ext hx hy ?_ ?_ rfl
  · change view (Four.zip (fun x v => plus x (divide v D)) X f) =
      Four.zip (fun x v => x + v / ((N:ℤ)*N + (a+1:ℤ)^2)) (coordinates B axis r s).1 g
    rw [← hx,← hf,← he]
    apply Four.eq_of_get
    intro v
    simp only [get_view,Four.get_zip,plus_val,divide_val _ hd]
  · change view (Four.zip (fun x v => plus x (upperDiv v D)) X f) =
      Four.zip (fun x v => x + ceilDiv v ((N:ℤ)*N + (a+1:ℤ)^2)) (coordinates B axis r s).1 g
    rw [← hx,← hf,← he]
    apply Four.eq_of_get
    intro v
    simp only [get_view,Four.get_zip,plus_val,upper_val _ hd]

theorem view_cross (p : Data) (N a j : ℕ) (up : Bool) :
    view (cross p N a j up) = crossingVec (data p) N a j up := by
  apply Four.eq_of_get
  intro v
  cases up
  · by_cases ha : a = 0
    · simp [cross,crossingVec,Bool.cond_eq_ite,ha,view_fill]
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha
      simp only [cross,crossingVec,Bool.cond_eq_ite,Nat.beq_eq,ha,ite_false,
        Bool.false_eq_true,data,get_view,Four.get_zip,Four.get_map,plus_val,upper_val _ ha',
        byNat_val,minus_val,nat_val,Nat.mul_eq,Nat.cast_mul]
  · simp only [cross,crossingVec,Bool.cond_eq_ite,ite_true,data,get_view,Four.get_zip,
      Four.get_map,plus_val,Nat.add_eq,divide_val _ (Nat.succ_pos a),byNat_val,
      minus_val,nat_val,Nat.mul_eq,Nat.cast_mul,Nat.cast_succ]

theorem view_positive (a b : ℕ) (h : b ≤ a) (t : Four ℕ) :
    view (t.map (fun z => nat ((a - b)*z))) =
      (cast4 t).map (fun z => ((a:ℤ)-b)*z) := by
  apply Four.eq_of_get
  intro v
  simp only [get_view,Four.get_map,nat_val,Nat.cast_mul,
    Int.natCast_sub h,get_cast4]

theorem view_negative (a b : ℕ) (h : a ≤ b) (t : Four Delta) :
    view (t.map (fun z => flip (byNat (b-a) z))) =
      (view t).map (fun z => ((a:ℤ)-b)*z) := by
  apply Four.eq_of_get
  intro v
  simp only [get_view,Four.get_map,flip_val,byNat_val,Int.natCast_sub h]
  ring

theorem view_jump (p : Data) (N a i j : ℕ) (r s : Bool) :
    view (jump p N a i j r s) = jumpVec (data p) N a i j r s := by
  let h := cellHeight r s i j
  let b := if j = p.J then 0 else cellHeight r s i (j-1)
  let R := (i+1)*Q
  have hr : ((i:ℤ)+1)*Q = (R:ℤ) := by simp [R]
  have hj : (data p).firstRow = p.J := rfl
  have hx : (data p).xs = view p.X := rfl
  have hd : (data p).down = view p.L := rfl
  have hu : (data p).up = view p.U := rfl
  simp only [jump,jumpVec,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq,Nat.sub_eq,
    Nat.mul_eq,Nat.add_eq,hj,hx,hd,hu,hr]
  by_cases hz : h = b
  · simp only [show cellHeight r s i j = h from rfl,show (if j = p.J then 0 else cellHeight r s i (j-1)) = b from rfl,hz,sub_self,
      ite_true,view_zero]
  · have he : (h:ℤ)-b ≠ 0 := by omega
    have hb : (if j = p.J then 0 else cellHeight r s i (j-1)) = b := rfl
    have hh : cellHeight r s i j = h := rfl
    simp only [hh,hb,hz,he,ite_false]
    by_cases hl : h ≤ b
    · have hc : ¬ 0 < (h:ℤ)-b := by omega
      simp only [hl,hc,ite_true,ite_false,view_negative _ _ hl,view_useLow]
      by_cases hj' : j = p.J <;>
        simp only [hj',ite_true,ite_false,view_min,view_rem,view_cross,view_fill,R]
    · have hc : 0 < (h:ℤ)-b := by omega
      simp only [hl,hc,ite_true,ite_false,view_positive _ _ (le_of_not_ge hl)]
      by_cases hj' : j = p.J <;>
        simp only [hj',ite_true,ite_false,view_best,cast_fill,view_cross,R]

theorem skip_correct (p : Data) (N a i j : ℕ) :
    skip p N a i j = beyondCross (data p) N a i j := by
  let R := (i+1)*Q
  let D := minus (nat R) (low p.X)
  have hd : D.neg ≤ D.pos ↔ 0 ≤ D.val := by unfold val; omega
  have hr : R ≤ M ↔ (R:ℤ) ≤ M := by exact_mod_cast Iff.rfl
  apply Bool.eq_iff_iff.mpr
  simp only [skip,beyondCross,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,
    le_val,byNat_val,minus_val,nat_val,view_low,view_high,data,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [R,D,minus_val,nat_val,view_low,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hd hr
  rw [hd,hr,and_assoc,mul_comm ((a:ℤ)+1)]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

theorem view_total (f : ℕ → Four Delta) (lo len : ℕ) :
    view (sumD f lo len) = fourSum (fun j => view (f j)) lo len := by
  induction len with
  | zero => exact view_zero
  | succ n ih => rw [sumD,fourSum,view_plus,ih]; rfl

theorem view_substep (p : Data) (N a i j : ℕ) (r s : Bool) :
    view (cond (!(Nat.beq j p.J) && skip p N a i j)
      (Four.fill (nat 0)) (jump p N a i j r s)) =
      shortJump (data p) N a i j r s := by
  have hbe : Nat.beq j p.J = false ↔ ¬ j = p.J := by
    have h := Nat.beq_eq (x:=j) (y:=p.J)
    cases he : Nat.beq j p.J <;> rw [he] at h <;> simp [← h]
  simp only [shortJump,Bool.cond_eq_ite,Bool.and_eq_true,Bool.not_eq_true',
    hbe,skip_correct,ne_eq,show (data p).firstRow = p.J from rfl]
  split_ifs <;> first | exact view_zero | exact view_jump ..

theorem view_ray (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    view (ray B N a axis r s) = shortRay B N a axis r s := by
  let p := make B N a axis r s
  have hs : (higher (low p.X) (lower (low p.L) (low p.U))).val = columnThreshold (data p) := by
    simp only [higher_val,lower_val,view_low,columnThreshold,data]
  unfold shortRay
  rw [← view_make]
  unfold ray
  dsimp only
  rw [view_total]
  apply congrArg (fun f => fourSum f 0 6)
  funext i
  simp only [Bool.cond_eq_ite,le_val,nat_val,Nat.mul_eq,Nat.add_eq,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,show make B N a axis r s = p from rfl,hs]
  split_ifs
  · exact view_zero
  · rw [view_total]
    apply congrArg (fun f => fourSum f p.J (7-p.J))
    funext j
    simpa only [Bool.cond_eq_ite] using view_substep p N a i j r s

theorem select_cap (z : Four ℕ) (c : ℕ) :
    cond (Nat.ble z.sum (4*c)) z (Four.fill c) =
    (if 4*c < z.sum then Four.fill c else z) := by
  simp only [Bool.cond_eq_ite,Nat.ble_eq,← not_le,ite_not]

theorem sq_correct (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) :
    sq B N a axis neg = shortSquare B N a axis neg := by
  let p := plus4 (ray B N a axis false neg) (ray B N a axis true (!neg))
  have h : (p.map (fun x => Nat.mul (mag x) (mag x))) =
      (view p).map (fun x => x.natAbs ^ 2) := by
    apply Four.eq_of_get
    intro v
    simp only [Four.get_map, mag_val, get_view, Nat.mul_eq,pow_two]
  have hv : p.map (fun x => Nat.mul (mag x) (mag x)) =
      ((shortRay B N a axis false neg).add (shortRay B N a axis true (!neg))).map
        (fun x => x.natAbs ^ 2) := by
    rw [h]
    unfold p
    rw [view_plus,view_ray,view_ray]
  unfold p at hv
  simp only [sq,shortSquare,hv,select_cap]

theorem fast_correct (B : IntegerRay.Box) (N lo len : ℕ) :
    fast B N lo len = block B N lo len := by
  rw [← shortBlock_eq]
  simp only [fast,shortBlock,sq_correct]


end Radial1505.Wavefront.Quick
