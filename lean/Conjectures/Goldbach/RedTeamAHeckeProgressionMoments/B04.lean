import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.B03

-- Reblock
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
structure Local where
  x : Bool
  t : Bool
  a : ℤ
  b : ℤ
  ha : Floor x a
  hb : Floor t b
  band : ∃ n : ℤ, 2*a+b=3+6*n
theorem XU : X i ≠ U i := by simp [X,U,B0]
def mask (r : Frame) (x t : Bool) := setAt (X i) x (setAt (U i) t r.f)
def position (w : Local) (b : Bool) := if b then w.b else w.a
theorem mask_x (r : Frame) (x t : Bool) : mask i r x t (X i)=x := set_self _ _ _
theorem mask_u (r : Frame) (x t : Bool) : mask i r x t (U i)=t := by
  rw [mask,set_else (XU i).symm,set_self]
theorem mask_out (r : Frame) (x t : Bool) {a : Axis} (h : a≠X i) (g : a≠U i) :
    mask i r x t a=r.f a := by rw [mask,set_else h,set_else g]
theorem off_x {j : Label} (h : j≠i) (b : Bool) : B0 j b≠X i := by simp [X,B0,h]
theorem off_u {j : Label} (h : j≠i) (b : Bool) : B0 j b≠U i := by simp [U,B0,h]
def replace (r : Frame) (z : Local) : Frame where
  f := mask i r z.x z.t
  u := Function.update r.u i (position z)
  safe j := by
    by_cases e : j=i
    · subst j
      rw [Function.update_self]
      refine ⟨?_,z.band⟩
      rintro (_|_)
      · change Floor (mask i r z.x z.t (X i)) z.a
        rw [mask_x]
        exact z.ha
      change Floor (mask i r z.x z.t (U i)) z.b
      rw [mask_u]
      exact z.hb
    have a : mask i r z.x z.t ∘ B0 j = r.f ∘ B0 j :=
      funext fun b => mask_out i r _ _ (off_x i e b) (off_u i e b)
    rw [Function.update_of_ne e,a]
    exact r.safe j
theorem replace_at (r : Frame) (z : Local) (b : Bool) :
    (replace i r z).u i b=position z b := by simp [replace]
theorem replace_off (r : Frame) (z : Local) {j : Label} (e : j≠i) :
    (replace i r z).u j=r.u j := Function.update_of_ne e _ _
end R58
end
end

-- ReplaceAt
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
variable (r : Frame) (z w : Local)
theorem same_block : replace i (replace i r z) w=replace i r w := by
  apply Frame.ext
  · change mask i (replace i r z) w.x w.t=mask i r w.x w.t
    funext a
    by_cases b : a=X i
    · rw [b,mask_x,mask_x]
    by_cases g : a=U i
    · rw [g,mask_u,mask_u]
    rw [mask_out _ _ _ _ b g,mask_out _ r w.x w.t b g]
    exact mask_out i r z.x z.t b g
  exact Function.update_idem _ _ _
theorem same_origin : origin (replace i r z)=origin r := by
  unfold origin
  have a : (replace i r z).f S0=r.f S0 :=
    mask_out i r z.x z.t (a:=S0) (by simp [S0,X,B0]) (by simp [S0,U,B0])
  rw [a]
theorem here_x : (replace i r z).f (X i)=z.x := mask_x _ _ _ _
theorem here_u : (replace i r z).f (U i)=z.t := mask_u _ _ _ _
theorem here_a : (replace i r z).u i false=z.a := replace_at i r z false
theorem here_b : (replace i r z).u i true=z.b := replace_at i r z true
theorem restore (a : r.f (X i)=z.x) (b : r.f (U i)=z.t)
    (x : r.u i false=z.a) (y : r.u i true=z.b) : replace i r z=r := by
  apply Frame.ext
  · change mask i r z.x z.t=_
    rw [mask,set_no b,set_no a]
  funext j
  by_cases h : j=i
  · subst j
    funext t
    cases t
    · exact (here_a i r z).trans x.symm
    exact (here_b i r z).trans y.symm
  exact replace_off i r z h
theorem agree {S : Set Axis} (e : ∀ j∈S, Far i j) :
    allOn S (replace i r z).f ↔ allOn S r.f := by
  have a (j) (b : j∈S) : (replace i r z).f j=r.f j :=
    mask_out i r z.x z.t (e j b).2.1 (e j b).2.2
  exact forall_congr' fun j => forall_congr' fun b => by rw [a _ b]
end R58
end
end

-- GridMatch
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
variable (r : Frame) (z w : Local) (j k l : ℕ)
theorem same_loc (x : w.a=z.a) (y : w.b=z.b) :
    loc (replace i r z) j k l=loc (replace i r w) j k l := by
  funext v
  revert v
  refine split_axis ?_ ?_ ?_
  · rw [at_s,at_s,same_origin,same_origin]
  · intro b
    rw [at_g,at_g]
  intro a b
  rw [at_b,at_b]
  by_cases e : a=i
  · subst a
    cases b
    · rw [here_a,here_a,x]
    rw [here_b,here_b,y]
  rw [replace_off _ _ _ e,replace_off _ _ _ e]
theorem adjust_loc (a : Fin 3) (x : w.a=z.a+(Scale.xa a:ℤ))
    (y : w.b=z.b+(Scale.ua a:ℤ)) :
    shove (loc (replace i r z) j k l) (curve i a) =
    loc (replace i r w) j k (l+powS a) := by
  funext v
  revert v
  refine split_axis ?_ ?_ ?_
  · rw [shove,at_s,at_s,same_origin,same_origin]
    simp [curve,atom,S0,B0,add_assoc]
  · intro b
    rw [shove,at_g,at_g]
    simp [curve,atom,S0,B0,G0]
  intro t b
  rw [shove,at_b,at_b]
  by_cases e : t=i
  · subst t
    cases b
    · rw [here_a,here_a,x]
      rw [show curve i a (B0 i false)=_ from homeX i a]
    rw [here_b,here_b,y]
    rw [show curve i a (B0 i true)=_ from homeU i a]
  rw [replace_off _ _ _ e,replace_off _ _ _ e]
  simp [curve,atom,S0,B0,e]
end R58
end
end

-- LocalRows
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
def shiftBy (t : Bool) : ℕ := if t then 0 else 3
def highCell (t : Bool) (n j : ℕ) (g : j+shiftBy t≤3*n) : Local where
  x := true
  t := t
  a := (j:ℤ)+1
  b := 6*(n:ℤ)+1-2*(j+(shiftBy t:ℤ))
  ha := by simp [Floor]
  hb := by unfold Floor;split <;> omega
  band := by
    cases t
    · exact ⟨(n:ℤ)-1,by unfold shiftBy;simp;omega⟩
    exact ⟨n,by unfold shiftBy;simp;omega⟩
def lowCell (t : Bool) (n j : ℕ) (g : j+shiftBy t+2≤3*n) : Local where
  x := false
  t := t
  a := j
  b := 6*(n:ℤ)-3-2*(j+(shiftBy t:ℤ))
  ha := by simp [Floor]
  hb := by unfold Floor;split <;> omega
  band := by
    cases t
    · exact ⟨(n:ℤ)-2,by unfold shiftBy;simp;omega⟩
    exact ⟨(n:ℤ)-1,by unfold shiftBy;simp;omega⟩
def highRow (r : Frame) (t : Bool) (n j : ℕ) (g : j+shiftBy t≤3*n) :=
  replace i r (highCell t n j g)
def lowRow (r : Frame) (t : Bool) (n j : ℕ) (g : j+shiftBy t+2≤3*n) :=
  replace i r (lowCell t n j g)
def stem (r : Frame) := highRow i r true 0 0 (by decide)
theorem shift_ge (t : Bool) : shiftBy t≤3 := by cases t <;> decide
theorem floor_nat (b : Bool) (x : ℤ) (e : Floor b x) : 0≤x := by
  unfold Floor at e
  split at e <;> omega
theorem index_nonneg (r : Frame) (b : Bool) : 0≤r.u i b :=
  floor_nat _ _ ((r.safe i).1 b)
theorem index_positive (r : Frame) : 1≤r.u i true := by
  have := index_nonneg i r true
  obtain ⟨n,h⟩ := (r.safe i).2
  omega
end R58
end
end

-- Rebase
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
variable (r : Frame)
theorem stem_replace (w : Local) : stem i (replace i r w)=stem i r :=
  same_block i r w _
theorem high_stem (t : Bool) (n j : ℕ) (g : j+shiftBy t≤3*n) :
    highRow i (stem i r) t n j g=highRow i r t n j g := same_block i _ _ _
theorem low_stem (t : Bool) (n j : ℕ) (g : j+shiftBy t+2≤3*n) :
    lowRow i (stem i r) t n j g=lowRow i r t n j g := same_block i _ _ _
theorem shift_eq (t : Bool) : ∃ z : ℤ, (shiftBy t:ℤ)=3*z := by
  cases t
  · exact ⟨1,rfl⟩
  exact ⟨0,rfl⟩
theorem is_high (t : Bool) (x : r.f (X i)=true) (u : r.f (U i)=t) :
    ∃ (n j : ℕ) (g : j+shiftBy t≤3*n), highRow i r t n j g=r := by
  have a : 1≤r.u i false := by
    have e : Floor (r.f (X i)) (r.u i false) := (r.safe i).1 false
    simpa [Floor,x] using e
  have b := index_positive i r
  obtain ⟨z,h⟩ := (r.safe i).2
  obtain ⟨w,f⟩ := shift_eq t
  refine ⟨(z+w).toNat,(r.u i false-1).toNat,by omega,?_⟩
  unfold highRow
  refine restore i r _ x u ?_ ?_
  · simp only [highCell]
    omega
  simp only [highCell]
  omega
theorem is_low (t : Bool) (x : r.f (X i)=false) (u : r.f (U i)=t) :
    ∃ (n j : ℕ) (g : j+shiftBy t+2≤3*n), lowRow i r t n j g=r := by
  have a := index_nonneg i r false
  have b := index_positive i r
  obtain ⟨z,h⟩ := (r.safe i).2
  obtain ⟨w,f⟩ := shift_eq t
  refine ⟨(z+w+1).toNat,(r.u i false).toNat,by omega,?_⟩
  unfold lowRow
  refine restore i r _ x u ?_ ?_
  · simp only [lowCell]
    omega
  simp only [lowCell]
  omega
end R58
end
end

-- AtGrid
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
variable (r : Frame) (z w : Local) (j k l : ℕ)
theorem raise_x (a : w.x=true) (b : w.t=z.t) :
    raised (X i) (point (replace i r z) j k l)=(replace i r w).f := by
  change setAt (X i) true (mask i r z.x z.t)=mask i r w.x w.t
  rw [mask,set_twice,mask,a,b]
theorem raise_u (a : w.x=z.x) (b : w.t=true) :
    raised (U i) (point (replace i r z) j k l)=(replace i r w).f := by
  change setAt (U i) true (mask i r z.x z.t)=mask i r w.x w.t
  rw [mask,set_swap (XU i).symm,set_twice,mask,a,b]
variable {K : Type} [NontriviallyNormedField K] (x : Tile → K)
theorem read_previous (v : Axis)
    (f : raised v (point (replace i r z) j k l)=(replace i r w).f)
    (a : w.a=z.a) (b : w.b=z.b) :
    read x (raised v (point (replace i r z) j k l)) (loc (replace i r z) j k l) =
    x (point (replace i r w) j k l) := by
  rw [same_loc i r z w _ _ _ a b,f]
  exact read_valid x (legal _ _ _ _)
theorem read_curve (v : Axis)
    (f : raised v (point (replace i r z) j k l)=(replace i r w).f)
    (t : Fin 3) (a : w.a=z.a+(Scale.xa t:ℤ)) (b : w.b=z.b+(Scale.ua t:ℤ)) :
    read x (raised v (point (replace i r z) j k l)) (shove (loc (replace i r z) j k l) (curve i t)) =
    x (point (replace i r w) j k (l+powS t)) := by
  rw [adjust_loc i r z w _ _ _ t a b,f]
  exact read_valid x (legal _ _ _ _)
end R58
end
end

-- IndexTable
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
def rowsOf (x : Frame → V ℂ_[p]) (r : Frame) (t : Bool) : VTab p :=
  fun n j => if e : j+shiftBy t≤3*n then x (highRow i r t n j e) else 0
theorem at_rows (x : Frame → V ℂ_[p]) (r : Frame) (t : Bool) (n j : ℕ)
    (g : j+shiftBy t≤3*n) :
    rowsOf i x r t n j = x (highRow i r t n j g) := by rw [rowsOf,dite_eq_left g]
theorem at_stem (x : Frame → V ℂ_[p]) (r : Frame) (t : Bool) :
    rowsOf i x (stem i r) t=rowsOf i x r t := by
  funext n j
  unfold rowsOf
  split
  · rw [high_stem]
  rfl
theorem hrow_inj {r s : Frame} {t : Bool} {m n j k : ℕ}
    {a : j+shiftBy t≤3*m} {b : k+shiftBy t≤3*n}
    (e : highRow i r t m j a=highRow i s t n k b) : m=n ∧ j=k := by
  have v := congrArg (fun x => x.u i false) e
  have w := congrArg (fun x => x.u i true) e
  simp only [highRow,here_a,here_b] at v w
  simp only [highCell] at v w
  omega
def top (r : Frame) := r.f (X i)=true ∧ r.f (U i)=true
def lay (x : Frame → VTab p) (r : Frame) : V ℂ_[p] := by
  classical
  exact if e : top i r then
    let h := is_high i r true e.1 e.2
    x (stem i r) h.choose h.choose_spec.choose else 0
end R58
end
end

-- Assembly
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
theorem lay_nil (x : Frame → VTab p) (r : Frame) (e : ¬top i r) : lay i x r=0 := by
  rw [lay,dite_eq_right e]
theorem top_row (r : Frame) (n j : ℕ) (g : j+shiftBy true≤3*n) :
    top i (highRow i r true n j g) := ⟨here_x i r _,here_u i r _⟩
theorem lay_read (x : Frame → VTab p) (r : Frame) (n j : ℕ) (g : j+shiftBy true≤3*n) :
    lay i x (highRow i r true n j g)=x (stem i r) n j := by
  let z := highRow i r true n j g
  have t := top_row i r n j g
  let e := is_high i z true t.1 t.2
  obtain ⟨w,l⟩ := e.choose_spec.choose_spec
  have a : e.choose=n ∧ e.choose_spec.choose=j :=
    hrow_inj i (a:=w) (b:=g) (r:=z) (s:=r) l
  have b : stem i z=stem i r := stem_replace i r _
  rw [lay,dite_eq_left t]
  change x (stem i z) e.choose e.choose_spec.choose=_
  rw [a.2,a.1,b]
theorem read_lay (x : Frame → VTab p) (r : Frame) (n j : ℕ) (g : j≤3*n) :
    rowsOf i (lay i x) r true n j=x (stem i r) n j := by
  rw [at_rows i _ _ _ _ _ (show j+shiftBy true≤3*n from g),lay_read]
end R58
end
end

-- RowWeight
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
variable (i : Label)
def outside (r : Frame) := origin r+2+∑ a∈univ.erase i, ∑ b, (r.u a b).natAbs
theorem ext_weight (r : Frame) (z : Local) :
    weight (replace i r z) = outside i r + z.a.natAbs + z.b.natAbs := by
  unfold weight baggage outside
  rw [same_origin,← add_sum_erase _ _ (mem_univ i)]
  have w : (∑ a∈univ.erase i, ∑ b, ((replace i r z).u a b).natAbs) =
      ∑ a∈univ.erase i, ∑ b, (r.u a b).natAbs :=
    sum_congr rfl fun a e => by rw [replace_off _ _ _ (mem_erase.mp e).1]
  rw [w,Fintype.sum_bool,here_a,here_b]
  omega
theorem out_same (r : Frame) (z : Local) : outside i (replace i r z)=outside i r := by
  rw [outside,outside,same_origin]
  congr 1
  exact sum_congr rfl fun a e => by rw [replace_off _ _ _ (mem_erase.mp e).1]
theorem row_upper (r : Frame) (t : Bool) (n j : ℕ) (g : j+shiftBy t≤3*n) :
    weight (highRow i r t n j g) ≤ outside i r + 6*n+2 := by
  rw [highRow,ext_weight]
  simp only [highCell]
  omega
theorem row_lower (r : Frame) (n j : ℕ) (g : j+shiftBy true≤3*n) :
    outside i r+3*n+2 ≤ weight (highRow i r true n j g) := by
  rw [highRow,ext_weight]
  simp only [highCell,shiftBy,ite_true] at g ⊢
  omega
end R58
end
end

-- DivideS
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut
variable {K : Type} [Field K] [CharZero K] (c : K)
def divide (v : V K) : V K := scalars K (2⁻¹*c) • (invS K • v)
theorem divide_eq (v : V K) (j k : ℕ) :
    2*(divide c v).val j (k+1)=c*v.val j k := by
  have e : S K • (invS K • v) = v := by rw [← mul_smul,identityS,one_smul]
  have a : (invS K • v : V K).val j (k+1)=v.val j k := by rw [← S_apply,e]
  rw [divide,scalar_eval,a]
  ring
omit [CharZero K] in
theorem shift_eq_zero (v : V K)
    (e : ∀ j k, v.val j (k+1)=0) : v=0 := by
  have u : S K • v=0 := Subtype.ext (funext fun j => funext fun k => e j k)
  have a := congrArg (fun b : V K => invS K • b) u
  change invS K • (S K • v)=invS K • (0 : V K) at a
  rwa [← mul_smul,mul_comm,identityS,one_smul,smul_zero] at a
omit [CharZero K] in
theorem divide_zero : divide c 0=0 := by rw [divide,smul_zero,smul_zero]
variable {P : R40.Fibre K} (G : R40.Fibre.Gauge P)
omit [CharZero K] in
theorem divide_bound (h : Coeff G c) {N : ℕ} {v : V K} (e : space G N v) :
    space G (N+197) (divide c v) := by
  have a := moves_inverse G N v e
  exact moves_scalar G (G.mul h.h h.slope) _ _ a
end R57
end
end

-- UTable
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
theorem vu_eqn (x : VTab p) (n j a b : ℕ) :
    2*(vu D.c x n j).val a (b+1) =
    D.c*((6*(n:ℂ_[p])-5-2*(j:ℂ_[p]))*(x (n-1) j).val a b +
    (D.pi*4*(x n (j+1)).val a (b+1)+D.pi*6*(x n j).val a (b+1))) := by
  rw [vu_raw]
  linear_combination -(4*(x n (j+1)).val a (b+1)+6*(x n j).val a (b+1))*c_pi D
theorem u_equiv (x y : VTab p) :
    UE D x y ↔ ∀ (n j : ℕ), j+3≤3*n → vu D.c x n j = divide D.c (y n j) := by
  constructor
  · intro e n j h
    apply sub_eq_zero.mp
    apply shift_eq_zero
    intro a b
    change (vu D.c x n j).val a (b+1)-(divide D.c (y n j)).val a (b+1)=0
    apply mul_left_cancel₀ (show (2:ℂ_[p])≠0 by norm_num)
    rw [mul_sub,vu_eqn,e n j h,divide_eq,sub_self,mul_zero]
  intro e n j h a b
  apply mul_left_cancel₀ (show D.c ≠ 0 from inv_ne_zero D.pi_ne)
  rw [← vu_eqn,e n j h,divide_eq]
theorem horizontal_iff (x : VTab p) :
    horizontal D.c x ↔ XE D 0 x ∧ UE D x vzero := by
  rw [horizontal,satisfies,x_equiv,u_equiv]
  simp only [add_zero,vzero,divide_zero]
end R57
end
end

-- Lowered
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def lowered (y : VTab p) : VTab p := fun n j => divide D.c (y n j)
theorem peel_line (y : VTab p) (e : XE D 3 y) :
    oneClosed D.c vzero (lowered D y) := by
  intro n j h
  apply shift_eq_zero
  intro a b
  apply mul_left_cancel₀ (show (2:ℂ_[p])≠0 by norm_num)
  rw [vo_raw,mul_zero]
  simp only [lowered]
  have q := (x_equiv D 3 y).mp e n j (by omega)
  have u : 3*(y n (j+2)).val a b+(y n j).val a (b+1)+
      D.c*((j:ℂ_[p])*(y (n-1) (j-1)).val a b)=0 := by
    rw [← vx_raw,q]
    rfl
  have z (k l r t) : (vzero (K:=ℂ_[p]) k l).val r t=0 := rfl
  simp only [z]
  linear_combination
    -3 * divide_eq D.c (y n (j+2)) a b -
    divide_eq D.c (y n j) a (b+1) -
    D.c*(j:ℂ_[p])*divide_eq D.c (y (n-1) (j-1)) a b - D.c*u
end R57
end
end

-- PrimitiveU
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def primitive (y : VTab p) := solution D.c vzero (lowered D y) 0 0
theorem free (y : VTab p) :
    primitive D y 0 0 = 0 ∧ primitive D y 1 0 = 0 :=
  solution_free _ _ _ _ _
theorem primitive_works {y : VTab p} (l : XE D 3 y) :
    XE D 0 (primitive D y) ∧ UE D (primitive D y) y := by
  rw [x_equiv,u_equiv]
  exact solution_sat D.c (peel_line D y l) _ _
theorem primitive_growth (h : 1344≤p) {y : VTab p} {N : ℕ}
    (e : familyBound (G D h) N 27 3 y) :
    familyBound (G D h) (N+27) 27 0 (primitive D y) := by
  have m : Coeff (G D h) D.c := D.coeff (by omega)
  have b : familyBound (G D h) (N+25) 27 3 (lowered D y) := by
    intro n j g
    exact space_le _ (by omega) (divide_bound D.c _ m (e n j g))
  have z : familyBound (G D h) (N+25) 27 2 vzero :=
    fun _ _ _ => space_zero _ _
  exact solution_bound D.c _ m (by decide) z b (space_zero _ _) (space_zero _ _)
theorem zero_horizontal : horizontal D.c (vzero : VTab p) := by
  rw [horizontal_iff]
  have z (n j a b : ℕ) : (vzero (K:=ℂ_[p]) n j).val a b = 0 := rfl
  simp [XE,UE,z]
theorem zero_free {x : VTab p} (l : XE D 0 x) (v : UE D x vzero)
    (u : x 0 0=0) (w : x 1 0=0) (n j : ℕ) (g : j≤3*n) : x n j=0 :=
  one_iff D.c ((horizontal_iff D x).mpr ⟨l,v⟩) (zero_horizontal D) u w n j g
end R57
end
end

-- CollectRows
section
noncomputable section
namespace R58
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (h : 1344 ≤ p)
def assemble (y : Frame → V ℂ_[p]) :=
  lay i (fun r => primitive D (rowsOf i y r false))
theorem input_bound {y : Frame → V ℂ_[p]} {N : ℕ}
    (a : ∀ r, space (G D h) (N+weight r) (y r)) (r : Frame) :
    familyBound (G D h) (N+outside i r+2) 27 3 (rowsOf i y r false) := by
  intro n j g
  have b : j+shiftBy false≤3*n := g
  have := row_upper i r false n j b
  rw [at_rows i _ _ _ _ _ b]
  exact space_le _ (by omega) (a _)
theorem output_bound {y : Frame → V ℂ_[p]} {N : ℕ}
    (a : ∀ r, space (G D h) (N+weight r) (y r)) :
    Controlled D h (assemble i D y) := by
  refine ⟨8*(N+29),fun r => ?_⟩
  unfold assemble
  by_cases e : top i r
  · obtain ⟨n,j,g,b⟩ := is_high i r true e.1 e.2
    rw [← b,lay_read,at_stem]
    have l : j≤3*n := g
    have := row_lower i r n j g
    exact space_le _ (by omega) (primitive_growth D h (input_bound i D h a r) n j l)
  rw [lay_nil i _ _ e]
  exact space_zero _ _
theorem assembled (y : Frame → V ℂ_[p]) (r : Frame) {n j : ℕ} (e : j≤3*n) :
    rowsOf i (assemble i D y) r true n j=primitive D (rowsOf i y r false) n j := by
  rw [assemble,read_lay i _ _ _ _ e,at_stem]
end R58
end
end

-- CurveEntries
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
def pin (y : Board p) (r : Frame) (z : Local) (v : Axis) (a b l : ℕ) :=
  read ((C.space D).get y) (raised v (point (replace i r z) a b l))
theorem on_row (e : Paired D C x) (r : Frame) (t : Bool) (n j : ℕ)
    (g : j+shiftBy t≤3*n) (a b l : ℕ) :
    (C.space D).get x (point (highRow i r t n j g) a b l) =
      scalar D a b * (rowsOf i (removeG D C x) r t n j).val (a+b) l := by
  rw [at_rows i _ _ _ _ _ g,e.at_point]
def xTerm (y : VTab p) (n j a l : ℕ) :=
  (j:ℂ_[p])*(y (n-1) (j-1)).val a l +
    (D.pi*3*(y n (j+2)).val a l+D.pi*(y n j).val a (l+1))
def uTerm (y : VTab p) (n j a l : ℕ) :=
  (6*(n:ℂ_[p])-5-2*(j:ℂ_[p]))*(y (n-1) j).val a l +
    (D.pi*4*(y n (j+1)).val a (l+1)+D.pi*6*(y n j).val a (l+1))
theorem at_low (r : Frame) (z : Local) (v : Axis) (a b l : ℕ)
    (g : (replace i r z).f v=false) :
    sheet D C (R47.diff C D v x) (replace i r z) a b l =
    direct home v D.pi (pin i D C x r z v a b l) (loc (replace i r z) a b l) := by
  unfold R55.sheet
  rw [diff_get,ite_eq_right (show ¬(point (replace i r z) a b l).face v=true from
    fun e => Bool.false_ne_true (g.symm.trans e))]
  rfl
end R59
end
end

-- UGridPins
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
variable (e : Paired D C x) (r : Frame) (n j : ℕ) (g : j+3≤3*n) (a b l : ℕ)
include e
theorem upin0 :
    pin i D C x r (highCell false n j g) (U i) a b l
      (loc (replace i r (highCell false n j g)) a b l) =
    scalar D a b * (rowsOf i (removeG D C x) r true (n-1) j).val (a+b) l := by
  have h : j+shiftBy true≤3*(n-1) := by change j+0≤3*(n-1);omega
  let w := highCell true (n-1) j h
  let z := highCell false n j g
  have f := raise_u i r z w a b l rfl rfl
  refine (read_previous i r z w a b l ((C.space D).get x) (U i) f ?_ ?_).trans
    (on_row i D C e r true _ _ h a b l)
  all_goals simp only [w,z,highCell,shiftBy]
  norm_num
  omega
theorem upin1 :
    pin i D C x r (highCell false n j g) (U i) a b l
      (shove (loc (replace i r (highCell false n j g)) a b l) (curve i 1)) =
    scalar D a b * (rowsOf i (removeG D C x) r true n (j+1)).val (a+b) (l+1) := by
  have h : (j+1)+shiftBy true≤3*n := by change (j+1)+0≤3*n;omega
  let w := highCell true n (j+1) h
  let z := highCell false n j g
  have f := raise_u i r z w a b l rfl rfl
  refine (read_curve i r z w a b l ((C.space D).get x) (U i) f 1 ?_ ?_).trans
    (on_row i D C e r true _ _ h a b (l+1))
  all_goals simp only [w,z,highCell,shiftBy,Scale.xa,Scale.ua]
  all_goals norm_num
  omega
theorem upin2 :
    pin i D C x r (highCell false n j g) (U i) a b l
      (shove (loc (replace i r (highCell false n j g)) a b l) (curve i 2)) =
    scalar D a b * (rowsOf i (removeG D C x) r true n j).val (a+b) (l+1) := by
  have h : j+shiftBy true≤3*n := by change j+0≤3*n;omega
  let w := highCell true n j h
  let z := highCell false n j g
  have f := raise_u i r z w a b l rfl rfl
  refine (read_curve i r z w a b l ((C.space D).get x) (U i) f 2 ?_ ?_).trans
    (on_row i D C e r true _ _ h a b (l+1))
  all_goals simp only [w,z,highCell,shiftBy,Scale.xa,Scale.ua]
  all_goals norm_num
  omega
end R59
end
end

-- CheckU
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
theorem actual_u (e : Paired D C x) (r : Frame) (n j : ℕ)
    (g : j+3≤3*n) (a b l : ℕ) :
    R55.sheet D C (R47.diff C D (U i) x) (highRow i r false n j g) a b l =
    scalar D a b * uTerm D (rowsOf i (removeG D C x) r true) n j (a+b) l := by
  unfold highRow
  rw [at_low i D C _ _ _ _ _ _ (here_u i r _),direct_u,
    upin1 i D C e r n j g a b l,upin2 i D C e r n j g a b l,upin0 i D C e r n j g a b l]
  have u : loc (replace i r (highCell false n j g)) a b l (U i)=6*(n:ℤ)-5-2*j := by
    rw [U,at_b,here_b]
    simp only [highCell,shiftBy]
    norm_num
    omega
  rw [u,uTerm]
  push_cast
  ring
theorem extract_u (e : Paired D C x) (v : R47.diff C D (U i) x=0) (r : Frame) :
    UE D (rowsOf i (removeG D C x) r true) vzero := by
  intro n j g a l
  have h := actual_u i D C e r n j g a 0 l
  rw [v,sheet_zero,Nat.add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (scalar_ne D _ _)
end R59
end
end

-- AtTarget
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
def source (f : Axis → Bool) := f (X i)=true ∧ f (U i)=true
def target (f : Axis → Bool) := f (X i)=true ∧ f (U i)=false
theorem u_mark (u : Marked (source i) x) :
    Marked (target i) (R47.diff C D (U i) x) := by
  intro v e
  obtain ⟨q,w,a,b,_⟩ := diff_witness C D (U i) x v e
  have l := (u w a).1
  rw [b,raised,set_else (XU i)] at l
  exact ⟨l,q⟩
variable (h : 1344≤p)
theorem recover_u {y : Board p} (e : Paired D (loose h) x) (f : Paired D (curveChart h) y)
    (u : Marked (source i) x) (v : Marked (target i) y)
    (k : ∀ r, UE D (rowsOf i (removeG D (loose h) x) r true)
      (rowsOf i (removeG D (curveChart h) y) r false)) :
    R47.diff (loose h) D (U i) x=relax D h y := by
  apply sheet_ext D (loose h)
  intro r
  rw [by_sheet]
  by_cases g : target i r.f
  · obtain ⟨n,j,l,w⟩ := is_high i r false g.1 g.2
    funext a b c
    rw [← w]
    refine (actual_u i D _ e r n j l a b c).trans ?_
    rw [uTerm,k r n j l]
    exact (on_row i D _ f r false n j l a b c).symm
  rw [R55.blank _ _ v g,R55.blank _ _ (u_mark i D _ u) g]
end R59
end
end

-- XGridPins
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
variable (e : Paired D C x) (r : Frame) (t : Bool) (n j : ℕ) (g : j+shiftBy t+2≤3*n) (a b l : ℕ)
include e
theorem xpin0 (hj : 0 < j) :
    pin i D C x r (lowCell t n j g) (X i) a b l
      (loc (replace i r (lowCell t n j g)) a b l) =
    scalar D a b * (rowsOf i (removeG D C x) r t (n-1) (j-1)).val (a+b) l := by
  have h : (j-1)+shiftBy t≤3*(n-1) := by omega
  let w := highCell t (n-1) (j-1) h
  let z := lowCell t n j g
  have f := raise_x i r z w a b l rfl rfl
  refine (read_previous i r z w a b l ((C.space D).get x) (X i) f ?_ ?_).trans
    (on_row i D C e r t _ _ h a b l)
  all_goals simp only [w,z,highCell,lowCell,shiftBy]
  all_goals norm_num
  all_goals omega
theorem xpin1 :
    pin i D C x r (lowCell t n j g) (X i) a b l
      (shove (loc (replace i r (lowCell t n j g)) a b l) (curve i 0)) =
    scalar D a b * (rowsOf i (removeG D C x) r t n (j+2)).val (a+b) l := by
  have h : (j+2)+shiftBy t≤3*n := by omega
  let w := highCell t n (j+2) h
  let z := lowCell t n j g
  have f := raise_x i r z w a b l rfl rfl
  refine (read_curve i r z w a b l ((C.space D).get x) (X i) f 0 ?_ ?_).trans
    (on_row i D C e r t _ _ h a b l)
  all_goals simp only [w,z,highCell,lowCell,shiftBy,Scale.xa,Scale.ua]
  all_goals norm_num
  all_goals omega
theorem xpin2 :
    pin i D C x r (lowCell t n j g) (X i) a b l
      (shove (loc (replace i r (lowCell t n j g)) a b l) (curve i 1)) =
    scalar D a b * (rowsOf i (removeG D C x) r t n j).val (a+b) (l+1) := by
  have h : j+shiftBy t≤3*n := by omega
  let w := highCell t n j h
  let z := lowCell t n j g
  have f := raise_x i r z w a b l rfl rfl
  refine (read_curve i r z w a b l ((C.space D).get x) (X i) f 1 ?_ ?_).trans
    (on_row i D C e r t _ _ h a b (l+1))
  all_goals simp only [w,z,highCell,lowCell,shiftBy,Scale.xa,Scale.ua]
  all_goals norm_num
  omega
end R59
end
end

-- CheckX
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
theorem actual_x (e : Paired D C x) (r : Frame) (t : Bool) (n j : ℕ)
    (g : j+shiftBy t+2≤3*n) (a b l : ℕ) :
    R55.sheet D C (R47.diff C D (X i) x) (lowRow i r t n j g) a b l =
    scalar D a b * xTerm D (rowsOf i (removeG D C x) r t) n j (a+b) l := by
  rw [lowRow,at_low i D C _ _ _ _ _ _ (here_x i r _),direct_x,
    xpin1 i D C e r t n j g a b l,xpin2 i D C e r t n j g a b l]
  have u : loc (replace i r (lowCell t n j g)) a b l (X i)=(j:ℤ) := by
    rw [X,at_b,here_a]
    rfl
  rw [u,Int.cast_natCast,xTerm]
  by_cases z : j=0
  · subst j
    rw [Nat.cast_zero,zero_mul,zero_mul]
    ring
  rw [xpin0 i D C e r t n j g a b l (Nat.pos_of_ne_zero z)]
  ring
theorem extract_x (e : Paired D C x) (v : R47.diff C D (X i) x=0) (r : Frame) (t : Bool) :
    XE D (shiftBy t) (rowsOf i (removeG D C x) r t) := by
  intro n j g a l
  have h := actual_x i D C e r t n j g a 0 l
  rw [v,sheet_zero,Nat.add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (scalar_ne D _ _)
theorem recover_x (e : Paired D C x)
    (v : ∀ r t, XE D (shiftBy t) (rowsOf i (removeG D C x) r t)) :
    R47.diff C D (X i) x=0 := by
  apply sheet_ext D C
  intro r
  rw [sheet_zero]
  funext a b l
  cases g : r.f (X i)
  · obtain ⟨n,j,f,w⟩ := is_low i r _ g rfl
    rw [← w,actual_x i D C e,xTerm,v _ _ _ _ f,mul_zero]
    rfl
  rw [R55.sheet,diff_get,ite_eq_left (show (point r a b l).face (X i)=true from g)]
  rfl
end R59
end
end

-- Recombine
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p)
variable (y : Frame → V ℂ_[p]) (r : Frame)
theorem low_empty : rowsOf i (assemble i D y) r false=vzero := by
  funext n j
  unfold rowsOf
  split
  · rename_i h
    have f : ¬top i (highRow i r false n j h) := by
      intro e
      have u : (highRow i r false n j h).f (U i)=false := here_u i r _
      exact Bool.false_ne_true (u.symm.trans e.2)
    exact lay_nil i _ _ f
  rfl
theorem rebuilt_x (a : XE D 3 (rowsOf i y r false)) (t : Bool) :
    XE D (shiftBy t) (rowsOf i (assemble i D y) r t) := by
  cases t
  · rw [low_empty]
    intro n j g
    exact ((horizontal_iff D vzero).mp (zero_horizontal D)).1 n j (by omega)
  change XE D 0 _
  intro n j g b l
  have u := (primitive_works D a).1 n j g b l
  rw [assembled i D y r (show j+2≤3*n by omega),assembled i D y r (show j≤3*n by omega)]
  by_cases z : j=0
  · subst j
    simpa only [Nat.cast_zero,zero_mul] using u
  rw [assembled i D y r (show j-1≤3*(n-1) by omega)]
  exact u
theorem rebuilt_u (a : XE D 3 (rowsOf i y r false)) :
    UE D (rowsOf i (assemble i D y) r true) (rowsOf i y r false) := by
  intro n j g b l
  rw [assembled i D y r (show j≤3*(n-1) by omega),
    assembled i D y r (show j+1≤3*n by omega),assembled i D y r (show j≤3*n by omega)]
  exact (primitive_works D a).2 n j g b l
theorem zero_cell (n j : ℕ) (l : j≤3*n) :
    primitive D vzero n j=0 := by
  have a : XE D 3 vzero := by
    intro k s g
    exact ((horizontal_iff D vzero).mp (zero_horizontal D)).1 k s (by omega)
  have b := primitive_works D a
  exact zero_free D b.1 b.2 (free D _).1 (free D _).2 _ _ l
theorem empty_assembly (a : rowsOf i y r false=vzero) : assemble i D y r=0 := by
  by_cases g : top i r
  · obtain ⟨n,j,l,w⟩ := is_high i r true g.1 g.2
    rw [← w,assemble,lay_read,at_stem,a]
    exact zero_cell D _ _ l
  exact lay_nil i _ _ g
end R59
end
end

-- AtAnchors
section
noncomputable section
namespace R59
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p)
def anchor (r : Frame) := r.u i false=1 ∧ (r.u i true=1 ∨ r.u i true=7)
theorem anchor_row (r : Frame) (n j : ℕ) (g : j+shiftBy true≤3*n) :
    anchor i (highRow i r true n j g) ↔ j=0 ∧ (n=0 ∨ n=1) := by
  rw [anchor,highRow,here_a,here_b]
  simp only [highCell,shiftBy,ite_true]
  omega
theorem clear_start (y : Frame → V ℂ_[p]) (r : Frame) (a : anchor i r) :
    assemble i D y r=0 := by
  by_cases e : top i r
  · obtain ⟨n,j,g,b⟩ := is_high i r true e.1 e.2
    rw [← b] at a ⊢
    rw [anchor_row] at a
    rw [assemble,lay_read,at_stem]
    rcases a with ⟨rfl,rfl|rfl⟩
    · exact (free D _).1
    exact (free D _).2
  exact lay_nil _ _ _ e
theorem erase_strays {S : Set Axis} (g : ∀ t∈S, Far i t)
    {y : Frame → V ℂ_[p]} (m : ∀ r : Frame, ¬ allOn S r.f → y r=0)
    (r : Frame) (b : ¬ allOn S r.f) : assemble i D y r=0 := by
  apply empty_assembly
  funext n j
  unfold rowsOf
  split
  · exact m _ (mt (agree i r _ g).mp b)
  rfl
end R59
end
end

-- ReachStart
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
theorem row_start (e : Paired D C x)
    (a : R47.diff C D (X i) x=0) (b : R47.diff C D (U i) x=0)
    (r : Frame) (m : top i r) (v : removeG D C x r≠0) :
    ∃ n : ℕ, (n=0 ∨ n=1) ∧ removeG D C x (highRow i r true n 0 (by simp [shiftBy]))≠0 := by
  by_contra! z
  have h (n : ℕ) (k : n=0 ∨ n=1) : rowsOf i (removeG D C x) r true n 0=0 := by
    rw [at_rows i _ _ _ _ _ (show 0+shiftBy true≤3*n by simp [shiftBy])]
    exact z n k
  obtain ⟨n,j,g,w⟩ := is_high i r true m.1 m.2
  have t := zero_free D (extract_x i D C e a r true) (extract_u i D C e b r)
    (h 0 (Or.inl rfl)) (h 1 (Or.inr rfl)) n j g
  rw [at_rows i _ _ _ _ _ g,w] at t
  exact v t
theorem removed_live (e : Paired D C x) {v : Tile} (b : x v≠0) :
    removeG D C x (frame v)≠0 := by
  intro h
  have a := Paired.at_point D C e (frame v) (gi v false) (gi v true) (idx v)
  rw [at_tile,h] at a
  apply b
  apply (row_zero (C.space D) x v).mp
  exact a.trans (mul_zero (scalar D (gi v false) (gi v true)))
theorem live_point (r : Frame) (v : removeG D C x r≠0) :
    ∃ w, x w≠0 ∧ frame w=r := by
  by_contra! z
  apply v
  apply removed_blank
  funext a b c
  exact (row_zero _ _ _).mpr (by
    by_contra l
    exact z (R55.point r a b c) l rfl)
end R60
end
end

-- FirstTwo
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
def prepared (x : Board p) := ∀ v, x v≠0 → ¬anchor i (frame v)
theorem forms (S : Set Axis) (f : Axis → Bool) :
    highOn (insert (X i) S) (U i) f ↔ allOn S f ∧ source i f := by
  simp only [highOn,allOn,Set.forall_mem_insert,source]
  tauto
theorem low_forms (S : Set Axis) (f : Axis → Bool) :
    lowOn (insert (X i) S) (U i) f ↔ allOn S f ∧ target i f := by
  simp only [lowOn,allOn,Set.forall_mem_insert,R59.target]
  tauto
theorem retained {S : Set Axis} (l : ∀ t∈S, Far i t) (y : Frame → V ℂ_[p])
    (m : ∀ r : Frame, ¬allOn S r.f → y r=0)
    (a : Paired D C x) (b : removeG D C x=assemble i D y) :
    Marked (highOn (insert (X i) S) (U i)) x ∧ prepared i x := by
  have w (v : Tile) (e : x v≠0) : assemble i D y (frame v)≠0 := by
    rw [← b]
    exact removed_live D C a e
  refine ⟨fun v e => (forms i S _).mpr ⟨?_,?_⟩,fun v e c => w v e (clear_start i D y _ c)⟩
  · by_contra g
    exact w v e (erase_strays i D l m _ g)
  by_contra g
  exact w v e (lay_nil i _ _ g)
theorem see_anchor (e : Paired D C x) (a : R47.diff C D (X i) x=0)
    (b : R47.diff C D (U i) x=0) (u : Marked (source i) x)
    {v : Tile} (l : x v≠0) :
    ∃ w : Tile, x w≠0 ∧ anchor i (frame w) ∧ ∀ j, j≠i → (frame w).u j=(frame v).u j := by
  obtain ⟨n,g,d⟩ := row_start i D C e a b (frame v) (u v l) (removed_live D C e l)
  obtain ⟨w,f,y⟩ := live_point D C _ d
  refine ⟨w,f,?_,?_⟩
  · rw [y,anchor_row]
    exact ⟨rfl,g⟩
  intro j hj
  rw [y]
  exact replace_off i _ _ hj
theorem unique_u (e : Paired D C x) (a : R47.diff C D (X i) x=0)
    (b : R47.diff C D (U i) x=0) (u : Marked (source i) x) (q : prepared i x) :
    x=0 := by
  apply (C.space D).ext
  intro v
  rw [Weight.get_zero,row_zero]
  by_contra g
  obtain ⟨w,f,d,_⟩ := see_anchor i D C e a b u g
  exact q w f d
end R60
end
end

-- FindU
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (h : 1344 ≤ p)
variable {S : Set Axis}
theorem find_section (l : ∀ t∈S, Far i t) {y : Board p}
    (e : Paired D (curveChart h) y) (a : R47.diff (curveChart h) D (X i) y=0)
    (m : Marked (lowOn (insert (X i) S) (U i)) y) :
    ∃ x : Board p, Marked (highOn (insert (X i) S) (U i)) x ∧ prepared i x ∧
      Paired D (loose h) x ∧ R47.diff (loose h) D (X i) x=0 ∧
      R47.diff (loose h) D (U i) x=relax D h y := by
  obtain ⟨n,g⟩ := removed_growth D h _ e
  obtain ⟨x,f,b⟩ := install D h (output_bound i D h g)
  have u (v : Tile) (d : y v≠0) := (low_forms i S _).mp (m v d)
  have w : Marked (allOn S) y := fun v d => (u v d).1
  obtain ⟨k,z⟩ := retained i D (loose h) l _ (fun r d =>
    removed_blank _ _ r (R55.blank _ _ w d)) f b
  have t (r : Frame) := extract_x i D _ e a r false
  refine ⟨x,k,z,f,recover_x i D _ f ?_,recover_u i D h f e
    (fun v d => ((forms i S _).mp (k v d)).2) (fun v d => (u v d).2) ?_⟩
  · intro r
    rw [b]
    exact rebuilt_x i D _ r (t r)
  intro r
  rw [b]
  exact rebuilt_u i D _ r (t r)
end R60
end
end

-- OtherClosed
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (C : Chart p core home) {x : Board p}
variable {t : Axis}
theorem other_keeps (l : Far i t) (v : Marked (source i) x) (q : prepared i x) :
    Marked (source i) (R47.diff C D t x) ∧ prepared i (R47.diff C D t x) := by
  constructor
  · intro a g
    obtain ⟨w,e,f⟩ := keep_other i C D l g
    change a.face (B0 i false)=true ∧ a.face (B0 i true)=true
    rw [← (f false).1,← (f true).1]
    exact v w e
  intro a g y
  obtain ⟨w,e,f⟩ := keep_other i C D l g
  apply q w e
  change w.pos (B0 i false)=1 ∧ (w.pos (B0 i true)=1 ∨ w.pos (B0 i true)=7)
  rw [(f false).2,(f true).2]
  exact y
def GaussTop (f : Axis → Bool) := ∀ b, f (G0 b)=true
theorem keep_g (l : ∀ b, t≠G0 b) (v : Marked GaussTop x) :
    Marked GaussTop (R47.diff C D t x) := by
  intro a g b
  obtain ⟨_,w,e,f,_⟩ := diff_witness C D t x _ g
  have u := v w e b
  rw [f,raised,set_else (l b).symm] at u
  exact u
theorem preserve_closure (v : Axis) (e : R47.diff C D v x=0) :
    R47.diff C D v (R47.diff C D t x)=0 := by
  rw [← mul_apply_eq_comp,(diff_swap C D v core_ready _).eq,mul_apply_eq_comp,e,map_zero]
theorem vanish_else (l : Far i t) (v : Marked (source i) x) (q : prepared i x)
    (a : Paired D C x) (u : Marked GaussTop x) (b : R47.diff C D (X i) x=0)
    (d : R47.diff C D (U i) (R47.diff C D t x)=0) : R47.diff C D t x=0 := by
  by_cases f : ∃ s, t=G0 s
  · obtain ⟨s,rfl⟩ := f
    exact Paired.closed D C a s
  have e := other_keeps i D C l v q
  exact unique_u i D C (paired_of D C
    (fun s => preserve_closure D C _ (Paired.closed D C a s))
    (keep_g D C (not_exists.mp f) u)) (preserve_closure D C _ b) d e.1 e.2
end R60
end
end

-- UPre
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (h : 1344 ≤ p)
variable {S : Set Axis}
theorem u_pre (l : ∀ t∈S, Far i t) (g : ∀ b, G0 b∈S) :
    Pre D h (insert (X i) S) (U i) := by
  intro y u
  rw [fixed,stay_iff] at u
  have e : Paired D (curveChart h) y := paired_of _ _
    (fun b => u.2 _ (Set.mem_insert_of_mem _ (g b)))
    (fun v w b => ((low_forms i S _).mp (u.1 v w)).1 _ (g b))
  obtain ⟨x,k,q,a,b,d⟩ := find_section i D h l e (u.2 _ (Set.mem_insert _ _)) u.1
  refine ⟨x,?_,d⟩
  rw [fixed,stay_iff]
  refine ⟨k,?_⟩
  intro t j
  rcases Set.mem_insert_iff.mp j with rfl|f
  · exact b
  have m (v : Tile) (w : x v≠0) := (forms i S _).mp (k v w)
  refine vanish_else i D (loose h) (l t f) (fun v w => (m v w).2) q a
    (fun v w c => (m v w).1 _ (g c)) b ?_
  rw [← mul_apply_eq_comp,(diff_swap (loose h) D (U i) core_ready t).eq,
    mul_apply_eq_comp,d,relax_diff,u.2 t (Set.mem_insert_of_mem _ f),relax_zero]
theorem u_onto {z : ℂ_[p]} (hz : z≠0) (l : ∀ t∈S, Far i t) (g : ∀ b, G0 b∈S) :
    Onto (curveChart h) D z (insert (X i) S) (U i) :=
  Pre.onto D h hz (u_pre i D h l g)
end R60
end
end

-- RelativeTops
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (i : Label)
variable (D : Scale p) (h : 1344≤p) (z : ℂ_[p]) {x : Board p}
def axes : Set Axis := {v | v≠S0}
theorem axes_g (b : Bool) : G0 b ∈ axes := by simp [axes,G0,S0]
theorem axes_b (j : Label) (b : Bool) : B0 j b ∈ axes := by simp [axes,B0,S0]
abbrev relative := carrier (curveChart h) D z axes (allOn axes)
theorem rel_row (m : x∈relative D h z) {v : Tile} (g : x v≠0) (j : Label) (b : Bool) :
    v.face (B0 j b)=true :=
  ((carried _ _ _ _ _).mp m).2.1 v g _ (axes_b j b)
theorem rel_start (m : x∈relative D h z) {v : Tile} (g : x v≠0) :
    ∃ w : Tile, x w≠0 ∧ anchor i (frame w) ∧ ∀ j, j≠i → (frame w).u j=(frame v).u j := by
  obtain ⟨_,s,t⟩ := (carried _ _ _ _ _).mp m
  exact see_anchor i D (curveChart h)
    (paired_of D _ (fun b => t _ (axes_g b)) (fun a b r => s a b _ (axes_g r)))
    (t _ (axes_b i false)) (t _ (axes_b i true))
    (fun a b => ⟨s a b _ (axes_b i false),s a b _ (axes_b i true)⟩) g
theorem keep_anchor {j : Label} {r s : Frame} (v : r.u j=s.u j)
    (e : anchor j s) : anchor j r := by rw [anchor,v];exact e
end R60
end
end

-- TripleBlock
section
noncomputable section
namespace R60
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : Scale p) (h : 1344≤p) (z : ℂ_[p]) {x : Board p}
variable {i j k : Label}
theorem two_slots {r : Frame} (a : anchor i r) (b : anchor j r)
    (c : anchor k r) : r.u i=r.u j ∨ r.u i=r.u k ∨ r.u j=r.u k := by
  have w (v w : Label) (l : anchor v r) (m : anchor w r)
      (h : r.u v true=r.u w true) : r.u v=r.u w := by
    funext t
    cases t
    · exact l.1.trans m.1.symm
    exact h
  have e : r.u i true=r.u j true ∨ r.u i true=r.u k true ∨ r.u j true=r.u k true := by
    have la := a.2
    have lb := b.2
    have lc := c.2
    omega
  exact e.imp (w _ _ a b) (Or.imp (w _ _ a c) (w _ _ b c))
theorem whirl_same {v : Tile} (a : ∀ i b, v.face (B0 i b)=true)
    (e : (frame v).u i=(frame v).u j) : whirl (Equiv.swap i j) v=v := by
  apply Key.ext
  · funext t
    revert t
    refine split_axis rfl (fun _ => rfl) ?_
    intro m b
    change v.face (B0 (Equiv.swap i j m) b)=v.face (B0 m b)
    rw [a,a]
  funext t
  revert t
  refine split_axis rfl (fun _ => rfl) ?_
  intro m b
  change (frame v).u (Equiv.swap i j m) b=(frame v).u m b
  by_cases l : m=i
  · rw [l,Equiv.swap_apply_left,e]
  by_cases u : m=j
  · rw [u,Equiv.swap_apply_right,e]
  rw [Equiv.swap_apply_of_ne_of_ne l u]
def Against (x : Board p) (i j : Label) :=
  ∀ v, x (whirl (Equiv.swap i j) v)= -x v
theorem no_equal (m : x∈relative D h z) (f : Against x i j) {v : Tile} (g : x v≠0) :
    (frame v).u i≠(frame v).u j := by
  intro e
  have a := f v
  rw [whirl_same (rel_row D h z m g) e] at a
  have h2 : (2:ℂ_[p])*x v=0 := by linear_combination a
  exact g ((mul_eq_zero.mp h2).resolve_left (by norm_num))
theorem triple_zero (l : i≠j) (r : i≠k) (w : j≠k) (m : x∈relative D h z)
    (a : Against x i j) (b : Against x i k) (c : Against x j k) : x=0 := by
  apply box_ext
  intro t
  change x t=0
  by_contra g
  obtain ⟨u,p1,s,_⟩ := rel_start i D h z m g
  obtain ⟨v,p2,y,e⟩ := rel_start j D h z m p1
  obtain ⟨o,p3,q,f⟩ := rel_start k D h z m p2
  have ai := keep_anchor ((f i r).trans (e i l)) s
  have aj := keep_anchor (f j w) y
  rcases two_slots ai aj q with d|d|d
  · exact no_equal D h z m a p3 d
  · exact no_equal D h z m b p3 d
  exact no_equal D h z m c p3 d
end R60
end
end

-- CurveSlot
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p)
variable {v w : V}
abbrev low (p : ℕ) [Fact p.Prime] (E : Region V) (v : V) := splitLow ℂ_[p] E v
def dr (v : V) := R47.diff C D v
abbrev mass := C.space D
theorem landed (x : Box ℂ_[p] (Key E)) : low p E v (dr C D v x)=dr C D v x :=
  (marked_iff (fun f => f v=false) (R47.diff C D v x)).mp
    (fun u e => (diff_witness C D v x u e).1)
theorem stops (x : Box ℂ_[p] (Key E)) : dr C D v (low p E v x)=0 := by
  apply box_ext
  intro a
  change dr C D v (low p E v x) a=0
  by_contra b
  unfold dr at b
  obtain ⟨_,u,m,e,_⟩ := diff_witness C D v (low p E v x) a b
  change splitLow ℂ_[p] E v x u≠0 at m
  rw [low_proj,e,raised,set_self,ite_eq_left rfl] at m
  exact m rfl
def axisSlot (v : V) : R61.Slot ℂ_[p] (Box ℂ_[p] (Key E)) where
  lo := (low p E v).toLinearMap
  d := (dr C D v).toLinearMap
  proj x := by
    apply box_ext
    intro u
    change splitLow ℂ_[p] E v (splitLow ℂ_[p] E v x) u=splitLow ℂ_[p] E v x u
    rw [low_proj,low_proj]
    cases u.face v <;> rfl
  dest x := landed C D (v:=v) x
  kills x := stops C D (v:=v) x
omit [Fintype J] [Fintype V] [DecidableEq V] in
theorem low_swap (x : Box ℂ_[p] (Key E)) : low p E v (low p E w x)=low p E w (low p E v x) := by
  apply box_ext
  intro u
  unfold low
  simp only [low_proj]
  cases u.face v <;> cases u.face w <;> rfl
end R62
end
end

-- WhirlHit
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
def shuffle (σ : Perm) : Equiv.Perm (Seed → ℕ) where
  toFun a := a ∘ (columns σ).symm
  invFun a := a ∘ columns σ
  left_inv a := funext fun j => congrArg a ((columns σ).symm_apply_apply j)
  right_inv a := funext fun j => congrArg a ((columns σ).apply_symm_apply j)
theorem perm_move (σ : Perm) (a : Seed → ℕ) (v : Axis) :
    move home (shuffle σ a) (direction σ v) = move home a v := by
  rw [move,← Equiv.sum_comp (columns σ)]
  apply sum_congr rfl
  intro i _
  rw [home_perm]
  exact congrArg (_ * ·) (congrArg a ((columns σ).symm_apply_apply i))
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem whirl_hit (σ : Perm) (a : Seed → ℕ) (x y : Tile) :
    (((curveChart h).packet D).flow.rule 1 a).hit (whirl σ x) (whirl σ y) ↔
      (((curveChart h).packet D).flow.rule 1 (shuffle σ a)).hit x y := by
  rw [Chart.first,Chart.first]
  apply and_congr
  · exact ⟨fun g => funext ((direction σ).surjective.forall.mpr (congrFun g)),
      fun g => funext fun i => congrFun g (direction σ i)⟩
  unfold Step
  conv_rhs => rw [(direction σ).surjective.forall]
  simp only [perm_move]
  rfl
theorem whirl_val (σ : Perm) (x : Tile) :
    ((curveChart h).space D).val (whirl σ x) = ((curveChart h).space D).val x := by
  rw [Chart.space_val,Chart.space_val]
  exact congrArg (eighth D ^ ·) (Equiv.sum_comp (direction σ) (fun i => 1*(x.pos i).natAbs))
theorem perm_piece (σ : Perm) (a : Seed → ℕ) :
    piece D (shuffle σ a) = piece D a :=
  ((columns σ).symm).prod_comp (fun i => digit D (a i))
theorem whirl_toll (σ : Perm) (x : Tile) :
    toll ℂ_[p] p (whirl σ x).face = toll ℂ_[p] p x.face :=
  Equiv.prod_comp (direction σ) fun i => if x.face i then (1:ℂ_[p]) else p
end R52
end
end

-- WhirlComm
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {σ : Perm} {A : Op ℂ_[p] Tile} {b : (Axis → Bool) → ℂ_[p]}
theorem whirl_part (g : Pull A (whirl σ) (fun x => b x.face)) (a : Seed → ℕ) :
    A*((curveChart h).packet D).part a =
      ((curveChart h).packet D).part (shuffle σ a)*A := by
  let F := (curveChart h).packet D
  apply op_ext
  intro x i
  apply mul_left_cancel₀ (F.S.U.nz i)
  change F.S.U.get _ _ = F.S.U.get _ _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,g.read F.S.U (whirl_val D h σ)]
  by_cases e : ∃ j, (F.flow.rule 1 (shuffle σ a)).hit i j
  · obtain ⟨j,w⟩ := e
    have u := ((curveChart h).first D _ _ _).mp w
    rw [(F.spec _).1.hit w,g.read F.S.U (whirl_val D h σ),
      (F.spec _).1.hit ((whirl_hit D h σ a i j).mpr w)]
    simp only [u.1]
    exact (mul_left_comm _ _ _).trans (by
      change piece D a * _ = piece D (shuffle σ a)*_
      rw [perm_piece])
  rw [(F.spec _).1.off e,(F.spec _).1.off,mul_zero]
  rintro ⟨j,t⟩
  obtain ⟨y,rfl⟩ := (whirl σ).surjective j
  exact e ⟨y,(whirl_hit D h σ a i y).mp t⟩
theorem whirl_commute (g : Pull A (whirl σ) (fun x => b x.face)) :
    Commute A ((curveChart h).frob D) := by
  have e : Commute A (adjust p core) := by
    apply op_ext
    intro x i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,g,adjusted,adjusted,g]
    simp only [Equiv.refl_apply,whirl_toll]
    exact mul_left_comm _ _ _
  apply e.mul_right
  let F := (curveChart h).packet D
  change A * ∑' a, F.part a = (∑' a, F.part a)*A
  rw [← F.summable.tsum_mul_left,← F.summable.tsum_mul_right,
    ← Equiv.tsum_eq (shuffle σ) (fun a => F.part a*A)]
  exact tsum_congr (whirl_part D h g)
end R52
end
end

-- SpinRead
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable {v w : Axis}
theorem after_spin (σ : Perm) {f : Axis → Bool} {u : Axis → ℤ}
    (a : core (f ∘ direction σ) (u ∘ direction σ)) : core f u := by
  have e := (spin σ.symm (⟨_,_,a⟩ : Tile)).valid
  have g (i) : direction σ (direction σ.symm i)=i :=
    (direction σ).apply_symm_apply i
  change core ((f ∘ direction σ) ∘ direction σ.symm) ((u ∘ direction σ) ∘ direction σ.symm) at e
  simpa only [Function.comp_def,g] using e
theorem raise_spin (σ : Perm) (a : Tile) (w : Axis) :
    raised (direction σ w) a ∘ direction σ = raised w (whirl σ a) := by
  funext i
  by_cases b : i=w
  · rw [b,Function.comp_apply,raised,raised,set_self,set_self]
  rw [Function.comp_apply,raised,raised,set_else ((direction σ).injective.ne b),set_else b]
  rfl
theorem leg_spin (σ : Perm) (u : Axis → ℤ) (j : Seed) :
    shove u (home (columns σ j)) ∘ direction σ=shove (u ∘ direction σ) (home j) := by
  funext i
  rw [Function.comp_apply,shove,shove,home_perm]
  rfl
variable {σ : Perm} {A : Op ℂ_[p] Tile} {c : (Axis → Bool) → ℂ_[p]}
theorem whirl_read (a : Pull A (whirl σ) (fun v => c v.face))
    (x : Board p) (f : Axis → Bool) (u : Axis → ℤ) :
    read (((curveChart h).space D).get (A x)) f u =
      c f * read (((curveChart h).space D).get x) (f ∘ direction σ) (u ∘ direction σ) := by
  by_cases b : core f u
  · let t : Tile := ⟨f,u,b⟩
    rw [read_valid _ b,read_valid _ (show core (f ∘ direction σ) (u ∘ direction σ) from (spin σ t).valid)]
    exact a.read _ (whirl_val D h σ) x t
  rw [read_invalid _ b, read_invalid _ (mt (after_spin σ) b),mul_zero]
theorem diff_spin (a : Pull A (whirl σ) (fun v => c v.face))
    (x : Board p) (v : Tile) (w : Axis) :
    ((curveChart h).space D).get (R47.diff (curveChart h) D (direction σ w) (A x)) v =
      c (raised (direction σ w) v) *
      ((curveChart h).space D).get (R47.diff (curveChart h) D w x) (whirl σ v) := by
  rw [diff_get,diff_get,show (whirl σ v).face w=v.face (direction σ w) from rfl]
  split
  · rw [mul_zero]
  rw [direct,direct,mul_add,Finset.mul_sum]
  congr 1
  · rw [whirl_read D h a,raise_spin,mul_left_comm]
    rfl
  rw [← Equiv.sum_comp (columns σ)]
  apply sum_congr rfl
  intro j _
  rw [leg,leg,home_perm,whirl_read D h a,raise_spin,leg_spin,mul_left_comm]
  rfl
end R62
end
end

-- AxisPair
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p)
variable {v w : V}
def lowColor (p : ℕ) [Fact p.Prime] (v : V) (f : V → Bool) : ℂ_[p] :=
  if f v then 0 else 1
omit [Fintype V] [DecidableEq V] in
theorem low_pull (p : ℕ) [Fact p.Prime] (E : Region V) (v : V) :
    Pull (low p E v) (Equiv.refl _) (fun x => lowColor p v x.face) := by
  intro y u
  change low p E v y u=(if u.face v then 0 else 1)*y u
  rw [low,low_proj]
  split
  · rw [zero_mul]
  rw [one_mul]
theorem dr_low (e : v≠w) (x : Box ℂ_[p] (Key E)) :
    dr C D v (low p E w x)=low p E w (dr C D v x) := by
  apply (mass C D).ext
  intro u
  rw [dr,mass,diff_pull _ _ _ (r:=lowColor p w) (low_pull p E w),
    (low_pull p E w).read _ (fun _ => rfl),Equiv.refl_apply]
  rw [lowColor,raised,set_else e.symm]
  rfl
theorem axis_cross (s : Ready E ν) (e : v≠w) : Cross (axisSlot C D v) (axisSlot C D w) := by
  refine ⟨fun x => low_swap (v:=v) (w:=w) x,fun x => (dr_low C D e.symm x).symm,
    fun x => dr_low C D e x,?_⟩
  intro x
  change dr C D v (dr C D w x)=dr C D w (dr C D v x)
  unfold dr
  rw [← mul_apply_eq_comp,(diff_swap C D v s w).eq,mul_apply_eq_comp]
end R62
end
end

-- AxisSpace
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p)
variable {v w : V}
variable (z : ℂ_[p]) (S : Set V)
abbrev sectionSpace := carrier C D z S (allOn S)
theorem step_eq (i : V) :
    R61.step (axisSlot C D i) (sectionSpace C D z S)=sectionSpace C D z (insert i S) := by
  apply Submodule.ext
  intro x
  rw [at_step,higher_iff C D i z S,(p_short C D i z S).kernel]
  change (x∈sectionSpace C D z S ∧ low p E i x=0 ∧ dr C D i x=0) ↔
    (x∈sectionSpace C D z S ∧ low p E i x=0) ∧ dr C D i x=0
  exact and_assoc.symm
theorem enough_slot (a : Onto C D z S v) :
    R61.sufficient (axisSlot C D v) (sectionSpace C D z S) := by
  intro y g w
  have u := (p_short C D v z S).into y g
  change (splitLow ℂ_[p] E v).toLinearMap y=y at w
  rw [w] at u
  obtain ⟨x,m,d⟩ := a y u
  obtain ⟨k,f⟩ := ((p_short C D v z S).kernel x).mp m
  exact ⟨x,k,f,d⟩
theorem stable_slot (s : Ready E ν) (e : v∉S) :
    R61.stable (axisSlot C D v) (sectionSpace C D z S) := by
  constructor
  · intro x g
    have m := (p_short C D v z S).into x g
    rw [carried] at m
    exact (carried _ _ _ _ _).mpr ⟨m.1,fun u t => (m.2.1 u t).1,m.2.2⟩
  intro x g
  obtain ⟨l,m,d⟩ := (carried _ _ _ _ _).mp g
  refine (carried _ _ _ _ _).mpr ⟨carried_by C D z (diff_link C D v s) l,?_,?_⟩
  · intro u a
    obtain ⟨_,w,b,f,_⟩ := diff_witness C D v x u a
    intro i r
    have h := m w b i r
    rw [f,raised,set_else (show i≠v from fun k => e (k ▸ r))] at h
    exact h
  intro j t
  change R47.diff C D j (R47.diff C D v x)=0
  rw [← mul_apply_eq_comp,(diff_swap C D j s v).eq,mul_apply_eq_comp,d j t,map_zero]
end R62
end
end

-- StepAt
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p)
variable {v w : V}
variable (z : ℂ_[p])
variable {A : Op ℂ_[p] (Key E)} {S : Set V}
theorem two_at (hz : z≠0) (s : Ready E ν) (g : v≠w)
    (l : v∉S) (r : w∉S) (u : Onto C D z S v) (t : Onto C D z (insert v S) w)
    (k : Keeps (sectionSpace C D z S) A.toLinearMap)
    (a : Moves (axisSlot C D v) (axisSlot C D w) A.toLinearMap)
    (b : Moves (axisSlot C D w) (axisSlot C D v) A.toLinearMap) :
    trOn (sectionSpace C D z S) A.toLinearMap=
      trOn (sectionSpace C D z (insert w (insert v S))) A.toLinearMap := by
  have := finite_carrier C D z S hz (allOn S)
  have f := enough_slot C D z _ t
  rw [← step_eq] at f
  rw [← step_eq C D z (insert v S) w,← step_eq C D z S v]
  exact pair_trace (axis_cross C D s g) (stable_slot C D z _ s l)
    (stable_slot C D z _ s r) (enough_slot C D z _ u) f k a b
theorem one_at (hz : z≠0) (s : Ready E ν)
    (l : v∉S) (u : Onto C D z S v)
    (k : Keeps (sectionSpace C D z S) A.toLinearMap)
    (a : ∀ x, low p E v (A x)=A (low p E v x))
    (b : ∀ x, R47.diff C D v (A x)= -A (R47.diff C D v x)) :
    trOn (sectionSpace C D z S) A.toLinearMap=
      trOn (sectionSpace C D z (insert v S)) A.toLinearMap := by
  have := finite_carrier C D z S hz (allOn S)
  exact cancel_trace (p_short C D v z S) (d_short C D v z S s l u)
    k (fun x _ => a x) (fun x _ => b x)
end R62
end
end

-- SpinRows
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable {v w : Axis}
variable {σ : Perm} {A : Op ℂ_[p] Tile} {c : (Axis → Bool) → ℂ_[p]}
theorem spin_low (a : Pull A (whirl σ) (fun v => c v.face)) (e : direction σ w=v)
    (x : Board p) : low p core v (A x)=A (low p core w x) := by
  subst v
  apply box_ext
  intro u
  rw [low,low_proj,a,a,low_proj,show (whirl σ u).face w=u.face (direction σ w) from rfl,
    mul_ite,mul_zero]
theorem spin_der (a : Pull A (whirl σ) (fun v => c v.face)) (e : direction σ w=v)
    (x : Board p) (u : Tile) :
    R47.diff (curveChart h) D v (A x) u =
    c (raised v u)*R47.diff (curveChart h) D w x (whirl σ u) := by
  subst v
  apply mul_left_cancel₀ (((curveChart h).space D).nz u)
  have g := diff_spin D h a x u w
  rw [Weight.get,Weight.get,whirl_val,mul_left_comm (c _)] at g
  exact g
theorem spin_hit (a : Pull A (whirl σ) (fun v => c v.face)) (e : direction σ w=v)
    (x : Board p) (u : Tile) (b : u.face v=true) :
    R47.diff (curveChart h) D v (A x) u=0 ∧
    R47.diff (curveChart h) D w x (whirl σ u)=0 := by
  have q : R47.diff (curveChart h) D w x (whirl σ u)=0 := by
    apply (row_zero ((curveChart h).space D) _ _).mp
    rw [diff_get,ite_eq_left (show (whirl σ u).face w=true by
      change u.face (direction σ w)=true
      rw [e,b])]
  rw [spin_der D h a e,q,mul_zero]
  exact ⟨rfl,rfl⟩
end R62
end
end

-- SignedSpin
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable {v w : Axis}
variable {σ : Perm} {A : Op ℂ_[p] Tile} {c : (Axis → Bool) → ℂ_[p]}
def tone (K : Type) [Field K] (b : Bool) : K := if b then -1 else 1
theorem eps_entry (x : Board p) (u : Tile) :
    (axisSlot (curveChart h) D v).eps x u=tone ℂ_[p] (u.face v)*x u := by
  change splitLow ℂ_[p] core v x u-(x u-splitLow ℂ_[p] core v x u)=_
  rw [low_proj,tone]
  cases u.face v <;> simp
theorem as_diff (x : Board p) :
    (axisSlot (curveChart h) D v).d x = R47.diff (curveChart h) D v x := rfl
theorem spin_moves (a : Pull A (whirl σ) (fun v => c v.face)) (e : direction σ w=v)
    (s : ∀ u : Tile, u.face v=false → c (raised v u)= -(tone ℂ_[p] (u.face w)*c u.face)) :
    Moves (axisSlot (curveChart h) D v) (axisSlot (curveChart h) D w) A.toLinearMap := by
  refine ⟨spin_low a e,?_⟩
  intro x
  rw [as_diff,as_diff,show ∀ y, A.toLinearMap y=A y from fun _ => rfl,
    show ∀ y, A.toLinearMap y=A y from fun _ => rfl]
  apply box_ext
  intro u
  change R47.diff (curveChart h) D v (A x) u=
    -((axisSlot (curveChart h) D w).eps (A (R47.diff (curveChart h) D w x)) u)
  rw [eps_entry,a,spin_der D h a e]
  cases g : u.face v
  · rw [s u g,neg_mul,mul_assoc]
  rw [(spin_hit D h a e x u g).2,mul_zero,mul_zero,mul_zero,neg_zero]
theorem spin_odd (a : Pull A (whirl σ) (fun v => c v.face)) (e : direction σ v=v)
    (s : ∀ u : Tile, u.face v=false → c (raised v u)= -c u.face)
    (x : Board p) :
    R47.diff (curveChart h) D v (A x)= -A (R47.diff (curveChart h) D v x) := by
  apply box_ext
  intro u
  change R47.diff (curveChart h) D v (A x) u= -A (R47.diff (curveChart h) D v x) u
  rw [spin_der D h a e,a]
  cases g : u.face v
  · rw [s u g,neg_mul]
  rw [(spin_hit D h a e x u g).2,mul_zero,mul_zero,neg_zero]
end R62
end
end

-- FillSlots
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
variable {I J : Type} {P : Pack I J} {a : Seed → ℕ} {u : Stamp I J}
theorem stable_mask (P : Pack I J) (u : Stamp I J) (i : Label) (b : Bool) :
    unstamp P u (B0 (flipAll P i) b)=unstamp P u (B0 i b) := by
  revert b
  revert i
  refine split_labels P ?_ ?_
  · intro i b
    rw [flip_single]
  intro j t b
  rw [flip_pair,stamp_pair,stamp_pair]
theorem fill_slots (h : 1<q) (e : unitSix q) (v : Qual P q a u) :
    ∃ x : Label → Bool → ℤ, (∀ i, Safe (unstamp P u ∘ B0 i) (x i)) ∧
      ∀ i b, x (flipAll P i) b+(partMove a i b:ℤ) = (q:ℤ)*x i b := by
  choose X sx using fun i => (curve_slot h (partMove a (solo P i)) (u.2.2.1 i)).mpr (v.2.2.1 i)
  choose Y Z sy using fun j =>
    (pair_slot e h (partMove a (pair P j false)) (partMove a (pair P j true)) (u.2.2.2 j) (move_b a (pair P j true))).mpr (v.2.2.2 j)
  refine ⟨combineLabel P X (fun j k => if k then Z j else Y j),?_,?_⟩
  · refine split_labels P ?_ ?_
    · intro i
      rw [at_solo,show unstamp P u ∘ B0 (solo P i)=u.2.2.1 i from funext (stamp_solo P u i)]
      exact (sx i).1
    intro j k
    rw [at_pair,show unstamp P u ∘ B0 (pair P j k)=u.2.2.2 j from funext (stamp_pair P u j k)]
    cases k
    · exact (sy j).1
    exact (sy j).2.1
  refine split_labels P ?_ ?_
  · intro i b
    rw [flip_single,at_solo]
    exact (sx i).2 b
  intro j k b
  rw [flip_pair,at_pair,at_pair]
  cases k
  · exact ((sy j).2.2 b).1
  exact ((sy j).2.2 b).2
theorem fill_total (h : 1<q) (e : unitSix q) (v : Qual P q a u) :
    ∃ x : Tile, stamp P x=u ∧ Valid P q a x := by
  obtain ⟨s,g,l⟩ := fits_witness h v.1
  choose z w y t using fun b => (odd_slot h (u.2.1 b)).mpr (v.2.1 b)
  obtain ⟨X,b,c⟩ := fill_slots h e v
  have f : core (unstamp P u) (setAxis s z X) := by
    refine ⟨?_,y,fun i => (b i).2⟩
    refine split_axis ?_ ?_ ?_
    · exact l
    · exact fun i => Or.inr (w i)
    exact fun i j => Or.inr ((b i).1 j)
  refine ⟨⟨_,_,f⟩,stamp_eq P rfl,?_,?_⟩
  · funext i
    refine split_axis (M:=fun j => unstamp P u (direction (flipAll P) j)=unstamp P u j)
      rfl (fun _ => rfl) (stable_mask P u) i
  unfold Step
  refine split_axis ?_ ?_ ?_
  · exact eqn_iff.mpr g
  · exact t
  exact c
end R52
end
end

-- FaceGrade
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
variable {I J : Type} (P : Pack I J)
variable (K : Type) [Field K]
def swapSign (x y : Bool) : K := if x && y then -1 else 1
def orientation (f : Axis → Bool) (i j : Label) : K :=
  ∏ b : Bool, swapSign K (f (B0 i b)) (f (B0 j b))
def orient [Fintype J] (f : Axis → Bool) : K :=
  ∏ j, orientation K f (pair P j false) (pair P j true)
theorem swap_grade (q : ℕ) (x : Bool) :
    faceVal K q x * faceVal K q x * swapSign K x x = faceVal K (q^2) x := by
  cases x <;> simp [faceVal,swapSign,sq]
theorem b_grade [Fintype I] [Fintype J] (q : ℕ) (u : Stamp I J) :
    (∏ i : Label, ∏ b, faceVal K q (unstamp P u (B0 i b))) * orient P K (unstamp P u) =
      (∏ i, ∏ b, faceVal K q (u.2.2.1 i b)) * (∏ j, ∏ b, faceVal K (q^2) (u.2.2.2 j b)) := by
  rw [← Equiv.prod_comp P,Fintype.prod_sum_type,Fintype.prod_prod_type,mul_assoc,orient,
    ← prod_mul_distrib]
  change (∏ i, ∏ b, faceVal K q (unstamp P u (B0 (solo P i) b))) *
    (∏ j, (∏ t : Bool, ∏ b, faceVal K q (unstamp P u (B0 (pair P j t) b))) *
    orientation K (unstamp P u) (pair P j false) (pair P j true)) = _
  simp only [stamp_solo,stamp_pair,orientation]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [Fintype.prod_bool,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => swap_grade K q _
def value [Fintype I] [Fintype J] (q : ℕ) (u : Stamp I J) : K :=
  faceVal K q u.1 * ((∏ b, faceVal K q (u.2.1 b)) *
    ((∏ i, ∏ b, faceVal K q (u.2.2.1 i b)) * (∏ j, ∏ b, faceVal K (q^2) (u.2.2.2 j b))))
theorem on_grade [Fintype I] [Fintype J] (q : ℕ) (u : Stamp I J) :
    grade K q (unstamp P u) * orient P K (unstamp P u) = value K q u := by
  rw [value,← b_grade P,grade,Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_sum_type,
    Fintype.prod_prod_type,mul_assoc,mul_assoc]
  rfl
end R52
end
end

-- SumStamp
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
open Classical
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable (K : Type) [Field K]
def gy (q n : ℕ) (b : Bool) := if OddSlot q n then faceVal K q b else 0
def bx (q : ℕ) (n : Bool → ℕ) (f : Bool → Bool) :=
  if CurveSlot q n f then ∏ b, faceVal K q (f b) else 0
def charVal (q : ℕ) (a : Seed → ℕ) (u : Stamp I J) :=
  if Qual P q a u then value K q u else 0
theorem prod_gate {X : Type} [Fintype X] (t : X → Prop) (f : X → K) :
    (∏ i, if t i then f i else 0) = if ∀ i, t i then ∏ i, f i else 0 := by
  by_cases h : ∀ i, t i
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i,v⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right v)
def sqMove (q : ℕ) (a : Seed → ℕ) (j : J) :=
  together q (partMove a (pair P j false)) (partMove a (pair P j true))
theorem mul_gate (a b : Prop) [Decidable a] [Decidable b] (x y : K) :
    (if a then x else 0)*(if b then y else 0) = if a∧b then x*y else 0 := by
  by_cases h : a <;> by_cases e : b <;> simp [h,e]
theorem char_prod (q : ℕ) (a : Seed → ℕ) (u : Stamp I J) :
    charVal P K q a u =
      term K false u.1 q (move home a S0) *
      ((∏ b, gy K q (move home a (G0 b)) (u.2.1 b)) *
      ((∏ i, bx K q (partMove a (solo P i)) (u.2.2.1 i)) *
      (∏ j, bx K (q^2) (sqMove P q a j) (u.2.2.2 j)))) := by
  unfold charVal term gy bx Qual value
  rw [prod_gate K (X:=Bool),prod_gate K (X:=I),
    prod_gate K (fun j => CurveSlot (q^2) (sqMove P q a j) (u.2.2.2 j)),
    mul_gate,mul_gate,mul_gate]
  congr 1
theorem factor_sum {A B : Type} [Fintype A] [Fintype B] (f : A → K) (g : B → K) :
    ∑ x : A × B, f x.1 * g x.2 = (∑ i, f i) * ∑ j, g j := by
  simp only [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum]
theorem stamp_sum (q : ℕ) (a : Seed → ℕ) :
    (∑ u, charVal P K q a u) =
    (∑ b, term K false b q (move home a S0)) *
      ((∏ b, ∑ f, gy K q (move home a (G0 b)) f) *
      ((∏ i, ∑ f, bx K q (partMove a (solo P i)) f) *
      (∏ j, ∑ f, bx K (q^2) (sqMove P q a j) f))) := by
  simp only [Stamp,char_prod,Fintype.prod_sum,Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum]
end R52
end
end

-- Prescribe
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
open Classical
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable (K : Type) [NontriviallyNormedField K]
theorem prescribed (l : unitSix q) (h : 1 < q) (a : Seed → ℕ) :
    Selected (jump core home (by show 0<q;omega) a) (whirl (flipAll P))
      (fun x => grade K q x.face * orient P K x.face) (∑ u, charVal P K q a u) := by
  have r : Selected (jump core home (by show 0<q;omega) a) (whirl (flipAll P))
      (fun x => value K q (stamp P x)) (∑ u, charVal P K q a u) := by
    apply select_of_inj _ _ (stamp P) (value K q)
    · intro x y v w
      exact Valid.unique v w h
    · intro x v
      exact ite_eq_left (Valid.good v h)
    intro u w
    exact ite_eq_right (fun e => w (fill_total h l e))
  obtain ⟨s,b,v⟩ := r
  refine ⟨s,b,Eq.trans (sum_congr rfl ?_) v⟩
  intro x hx
  have w : Valid P q a x := (b _).mp hx
  simpa only [w.restore] using on_grade P K q (stamp P x)
end R52
end
end

-- TwistCell
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
variable {I J : Type} [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
theorem orient_small (f : Axis → Bool) : ‖orient P ℂ_[p] f‖ ≤ 1 := by
  unfold orient orientation
  simp only [norm_prod]
  apply prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
  intro i _
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  unfold swapSign
  split <;> simp
def twist (p : ℕ) [Fact p.Prime] : Op ℂ_[p] Tile :=
  (exists_pull (whirl (flipAll P)) (c:=fun x => orient P ℂ_[p] x.face)
    (fun _ => orient_small P _)).choose
theorem twisted : Pull (twist P p) (whirl (flipAll P)) (fun x => orient P ℂ_[p] x.face) :=
  (exists_pull (whirl (flipAll P)) (c:=fun x => orient P ℂ_[p] x.face)
    (fun _ => orient_small P _)).choose_spec
theorem twist_comm : Commute (twist P p) ((curveChart h).frob D) :=
  whirl_commute D h (twisted P)
variable [Fintype I]
open Classical in
def cell (p : ℕ) [Fact p.Prime] (q : ℕ) (a : Seed → ℕ) := ∑ u, charVal P ℂ_[p] q a u
theorem cell_traced (hm : 0 < m) {v : ℂ_[p]}
    (l : Tendsto (((curveChart h).packet D).pool (cell P p (p^m)) m) atTop (𝓝 v)) :
    R42.Traced (parity p core * twist P p * (curveChart h).frob D ^ m) v := by
  classical
  have b : Pull (parity p core * twist P p) (whirl (flipAll P))
      (fun x => sign ℂ_[p] x.face * orient P ℂ_[p] x.face) := by
    intro x i
    rw [mul_apply_eq_comp,signed,Equiv.refl_apply,twisted,mul_assoc]
  refine ((curveChart h).packet D).traced hm b ?_ (whirl_val D h (flipAll P))
    adjusted (fun _ => toll_le _) ?_ ?_ l
  · intro i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sign_le _ _)).trans (orient_small _ _)
  · intro k i j y
    rw [(((curveChart h).first D k i j).mp y).1]
  intro k
  have e := prescribed P ℂ_[p] (primeSix (p:=p) (by omega) m)
    (one_lt_pow₀ hp.out.one_lt hm.ne') k
  simp only [whirl_toll]
  have u (i : Tile) : sign ℂ_[p] i.face*orient P ℂ_[p] i.face*toll ℂ_[p] p i.face^m =
      grade ℂ_[p] (p^m) i.face*orient P ℂ_[p] i.face := by
    rw [mul_right_comm,combine]
  simp only [u]
  exact e
end R52
end
end

-- PackLeg
section
noncomputable section
namespace R63
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62
variable {I J : Type} (P : Pack I J)
theorem pair_inj {j k : J} {b t : Bool} :
    pair P j b=pair P k t ↔ j=k ∧ b=t := by simp [pair]
theorem solo_pair (i : I) (j : J) (b : Bool) : solo P i≠pair P j b := by simp [solo,pair]
def legAt (z : J × Bool) (t : Bool) := B0 (pair P z.1 t) z.2
theorem leg_eq {a b : J × Bool} {s t : Bool} :
    legAt P a s=legAt P b t ↔ a=b ∧ s=t := by
  simp only [legAt,B0,Sum.inr.injEq,pair_inj,Prod.ext_iff]
  tauto
theorem dir_leg (a : J × Bool) (s : Bool) :
    direction (flipAll P) (legAt P a s)=legAt P a (!s) := by
  rw [legAt,dir_b,flip_pair]
  rfl
theorem leg_g (a : J × Bool) (s b : Bool) : legAt P a s≠G0 b := by
  simp [legAt,B0,G0]
theorem leg_solo (i : I) (a : J × Bool) (s b : Bool) :
    legAt P a s≠B0 (solo P i) b := by simp [legAt,B0,Ne.symm (solo_pair P i a.1 s)]
theorem leg_free (a : J × Bool) (s : Bool) : legAt P a s≠legAt P a (!s) := by
  simp [leg_eq]
theorem leg_far {a b : J × Bool} (g : a≠b) (s t : Bool) :
    legAt P a s≠legAt P b t := fun e => g ((leg_eq P).mp e).1
variable [Fintype J] (K : Type) [Field K]
def factorAt (f : Axis → Bool) (a : J × Bool) :=
  swapSign K (f (legAt P a false)) (f (legAt P a true))
theorem factor_prod (f : Axis → Bool) :
    R52.orient P K f=∏ a, factorAt P K f a := by
  rw [Fintype.prod_prod_type]
  rfl
omit [Fintype J] in
theorem stay_factor {v : Axis} (a : J × Bool) (f : Axis → Bool)
    (e : ∀ t, legAt P a t≠v) :
    factorAt P K (setAt v true f) a=factorAt P K f a := by
  rw [factorAt,set_else (e false),set_else (e true)]
  rfl
omit [Fintype J] in
theorem flip_factor (a : J × Bool) (s : Bool) (f : Axis → Bool) (e : f (legAt P a s)=false) :
    factorAt P K (setAt (legAt P a s) true f) a =
    tone K (f (legAt P a (!s))) * factorAt P K f a := by
  cases s
  · rw [factorAt,set_self,set_else (show legAt P a true≠legAt P a false from leg_free P a true),factorAt,e]
    simp [swapSign,tone]
  rw [factorAt,set_self,set_else (show legAt P a false≠legAt P a true from leg_free P a false),factorAt,e]
  simp [swapSign,tone]
theorem orient_fix {v : Axis} (f : Axis → Bool) (e : ∀ a t, legAt P a t≠v) :
    R52.orient P K (setAt v true f)=R52.orient P K f := by
  rw [factor_prod,factor_prod]
  exact prod_congr rfl fun a _ => stay_factor P K a f (e a)
theorem orient_move (a : J × Bool) (s : Bool) (f : Axis → Bool)
    (e : f (legAt P a s)=false) :
    R52.orient P K (setAt (legAt P a s) true f)=
    tone K (f (legAt P a (!s))) * R52.orient P K f := by
  classical
  rw [factor_prod,factor_prod,← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase _ (factorAt P K f) (mem_univ a),flip_factor _ _ _ _ _ e,mul_assoc]
  congr 2
  exact prod_congr rfl fun b g => stay_factor P K b f
    (fun t => leg_far P (mem_erase.mp g).1 t s)
end R63
end
end

-- BackSets
section
noncomputable section
namespace R62
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable {v w : Axis}
variable {σ : Perm} {A : Op ℂ_[p] Tile} {c : (Axis → Bool) → ℂ_[p]}
def Back (σ : Perm) (S : Set Axis) :=
  ∀ i∈S, ∃ j∈S, direction σ j=i
variable {S : Set Axis}
theorem Back.one (b : Back σ S) (l : direction σ v=v) : Back σ (insert v S) := by
  intro i g
  rcases Set.mem_insert_iff.mp g with rfl|k
  · exact ⟨_,Set.mem_insert _ _,l⟩
  obtain ⟨j,m,u⟩ := b i k
  exact ⟨j,Set.mem_insert_of_mem _ m,u⟩
theorem Back.two (b : Back σ S) (l : direction σ v=w) (r : direction σ w=v) :
    Back σ (insert w (insert v S)) := by
  intro i g
  simp only [Set.mem_insert_iff] at g
  rcases g with rfl|rfl|k
  · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),l⟩
  · exact ⟨_,Set.mem_insert _ _,r⟩
  obtain ⟨j,m,u⟩ := b i k
  exact ⟨j,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ m),u⟩
theorem spin_keeps (z : ℂ_[p]) (a : Pull A (whirl σ) (fun v => c v.face))
    (b : Back σ S) :
    Keeps (sectionSpace (curveChart h) D z S) A.toLinearMap := by
  intro x g
  obtain ⟨l,m,d⟩ := (carried _ _ _ _ _).mp g
  refine (carried _ _ _ _ _).mpr ⟨carried_by _ _ _ (whirl_commute D h a) l,?_,?_⟩
  · intro u t i y
    obtain ⟨j,k,rfl⟩ := b i y
    change A x u≠0 at t
    rw [a] at t
    exact m _ (right_ne_zero_of_mul t) j k
  intro i y
  obtain ⟨j,k,rfl⟩ := b i y
  apply ((curveChart h).space D).ext
  intro u
  rw [show A.toLinearMap x=A x from rfl]
  rw [diff_spin D h a,d j k,Weight.get_zero,Weight.get_zero,mul_zero]
end R62
end
end
