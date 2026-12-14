import Mathlib

namespace RatOverlap
open Finset

def f (n : ℕ) : ℤ := (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
def J (x y : ℕ) : ℚ :=
  let a := min x y / x.gcd y
  let b := max x y / x.gcd y
  ((4:ℚ)*a*b+f (a+b)-f (b-a))/(400*(a:ℚ)*b)
def normSet (T : Finset ℕ) : Finset ℕ := T.image (fun x => x/T.gcd id)
def gc (x y : ℕ) : ℚ :=
  let d := x.gcd y
  J x y*(↑((d+9)/10) : ℚ)/d
def U (a b c : ℕ) : ℚ := min (gc a b) (min (gc a c) (gc b c))
def D : Finset (ℕ×ℕ) := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy =>
  xy.1*xy.2≤156 ∧ xy.1≠xy.2 ∧ xy.1.Coprime xy.2 ∧ J xy.1 xy.2<21/2500)
def baseOf (z : (ℕ×ℕ)×(ℕ×ℕ)) : Finset ℕ :=
  normSet {z.1.2*z.2.2,z.1.1*z.2.2,z.2.1*z.1.2}
def bases : Finset (Finset ℕ) :=
  (((D ×ˢ D).filter (fun z => z.1≠z.2)).image baseOf)

def bodySafe (a b c : ℕ) : Prop := (3:ℚ)/190 ≤ J a b+J a c+J b c-U a b c

end RatOverlap


namespace RatOverlap
open Finset

private def num (a b : ℕ) : ℤ := 4*(a:ℤ)*b+f (a+b)-f (b-a)

private theorem f_bounds (n : ℕ) : 0≤ f n ∧ f n≤100 := by
  let m := n % 20
  have hm : m≤20 := (Nat.mod_lt n (by decide : 0<20)).le
  have h : ((20-m) % 20 : ℕ) ≤ 20-m := Nat.mod_le _ _
  have hz : (↑((20-m) % 20:ℕ):ℤ) ≤ 20-(m:ℤ) := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=20),← Nat.cast_sub hm]
    exact_mod_cast h
  change 0≤ (m:ℤ)*↑((20-m) % 20:ℕ) ∧ (m:ℤ)*↑((20-m) % 20:ℕ)≤100
  refine ⟨by positivity,?_⟩
  have hm' := mul_le_mul_of_nonneg_left hz (show (0:ℤ)≤ m by positivity)
  nlinarith only [hm',sq_nonneg ((m:ℤ)-10)]

private theorem small_num (a b : Fin 25) (ha : 0<a.val) (hb : 0<b.val) : 0≤ num a.val b.val := by
  revert a b
  decide +kernel

private theorem num_nonneg {a b : ℕ} (ha : 0<a) (hb : 0<b) : 0≤ num a b := by
  by_cases h : 25≤ a*b
  · have hh : (100:ℤ)≤4*(a:ℤ)*b := by exact_mod_cast (show 100≤4*a*b by
      have H := Nat.mul_le_mul_left 4 h
      nlinarith only [H])
    unfold num
    linarith only [hh,(f_bounds (a+b)).1,(f_bounds (b-a)).2]
  · have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_le_mul_right b ha
    exact small_num ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb

private theorem J_symm (x y : ℕ) : J x y=J y x := by
  unfold J
  rw [min_comm,max_comm,Nat.gcd_comm]

private theorem ratio_pos {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    let g := x.gcd y
    let u := x/g
    let v := y/g
    0<g ∧ g*u=x ∧ g*v=y ∧ 0<u ∧ 0<v ∧ u.Coprime v := by
  let g := x.gcd y
  let u := x/g
  let v := y/g
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hu : g*u=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hv : g*v=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  exact ⟨hg,hu,hv,Nat.pos_of_mul_pos_left (hu.symm ▸ hx),Nat.pos_of_mul_pos_left (hv.symm ▸ hy),
    Nat.coprime_div_gcd_div_gcd hg⟩

private theorem min_ratio (x y : ℕ) : min x y / x.gcd y=min (x/x.gcd y) (y/x.gcd y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h,min_eq_right (Nat.div_le_div_right h)]

private theorem max_ratio (x y : ℕ) : max x y / x.gcd y=max (x/x.gcd y) (y/x.gcd y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h,max_eq_left (Nat.div_le_div_right h)]

private theorem J_reduce {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    J x y=J (x/x.gcd y) (y/x.gcd y) := by
  obtain ⟨_,_,_,_,_,h⟩ := ratio_pos hx hy
  unfold J
  dsimp only
  rw [min_ratio,max_ratio, h.gcd_eq_one,Nat.div_one,Nat.div_one]

private theorem J_nonneg {x y : ℕ} (hx : 0<x) (hy : 0<y) : 0≤ J x y := by
  obtain ⟨_,_,_,hu,hv,_⟩ := ratio_pos hx hy
  let a := min x y / x.gcd y
  let b := max x y / x.gcd y
  have ha : 0<a := by dsimp only [a]; rw [min_ratio]; exact lt_min hu hv
  have hb : 0<b := by dsimp only [b]; rw [max_ratio]; exact hu.trans_le (le_max_left _ _)
  unfold J
  apply div_nonneg _ (by positivity)
  have H : (0:ℚ)≤ (num a b:ℚ) := by exact_mod_cast num_nonneg ha hb
  unfold num at H
  push_cast only [Int.cast_ofNat,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast] at H
  exact H

private theorem J_lower {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    have a := x/x.gcd y
    have b := y/x.gcd y
    (1:ℚ)/100-1/(4*(a:ℚ)*b) ≤ J x y := by
  obtain ⟨_,_,_,hu,hv,_⟩ := ratio_pos hx hy
  let u := x/x.gcd y
  let v := y/x.gcd y
  let a := min u v
  let b := max u v
  have hs : a*b=u*v := by
    rcases le_total u v with h|h <;> simp [a,b,min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,Nat.mul_comm]
  have hsR : (a:ℚ)*b=(u:ℚ)*v := by exact_mod_cast hs
  have ha : 0<a := lt_min hu hv
  have hb : 0<b := hu.trans_le (le_max_left _ _)
  unfold J
  dsimp only
  rw [min_ratio,max_ratio]
  change (1:ℚ)/100-1/(4*(u:ℚ)*v) ≤
    ((4:ℚ)*a*b+f (a+b)-f (b-a))/(400*(a:ℚ)*b)
  rw [mul_assoc (4:ℚ),← hsR,← mul_assoc (4:ℚ)]
  have hform : (1:ℚ)/100-1/(4*(a:ℚ)*b)=((4:ℚ)*a*b-100)/(400*(a:ℚ)*b) := by
    field_simp
    <;> ring
  rw [hform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hF : (0:ℚ)≤ (f (a+b):ℚ) := by exact_mod_cast (f_bounds (a+b)).1
  have hG : (f (b-a):ℚ)≤100 := by exact_mod_cast (f_bounds (b-a)).2
  linarith only [hF,hG]

private theorem gc_le {x y : ℕ} (hx : 0<x) (hy : 0<y) : gc x y≤ J x y := by
  let d := x.gcd y
  have hd : 0<d := Nat.gcd_pos_of_pos_left y hx
  unfold gc
  rw [div_le_iff₀ (show (0:ℚ)<d by positivity)]
  have hd' : (↑((d+9)/10:ℕ):ℚ) ≤ d := by exact_mod_cast (show (d+9)/10≤ d by omega)
  exact mul_le_mul_of_nonneg_left hd' (J_nonneg hx hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem D_mem_reduced {x y : ℕ} (hx : 0<x) (hy : 0<y) (hxy : x≠y) (hJ : J x y<21/2500) :
    (x/x.gcd y,y/x.gcd y)∈D := by
  let d := x.gcd y
  let u := x/d
  let v := y/d
  obtain ⟨_,hu,hv,hu0,hv0,hco⟩ := ratio_pos hx hy
  have H := J_lower hx hy
  have hp : u*v≤156 := by
    by_contra! Hh
    have Hr : (157:ℚ)≤ (u:ℚ)*v := by exact_mod_cast (show 157≤ u*v by omega)
    have hR : (1:ℚ)/(4*(u:ℚ)*v)≤1/625 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith only [Hr]
    exact (by change (1:ℚ)/100-1/(4*(u:ℚ)*v)≤ J x y at H; linarith only [hJ,H,hR])
  have hU : u≤156 := (by simpa using Nat.mul_le_mul_left u hv0 : u≤ u*v).trans hp
  have hV : v≤156 := (by simpa using Nat.mul_le_mul_right v hu0 : v≤ u*v).trans hp
  have hNE : u≠v := fun eq => hxy (hu.symm.trans ((congrArg (fun t : ℕ => d*t) eq).trans hv))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨hu0,hU⟩,mem_Icc.mpr ⟨hv0,hV⟩⟩,
    hp,hNE,hco,(J_reduce hx hy) ▸ hJ⟩

private theorem gcd_three (a b c : ℕ) : ({a,b,c} : Finset ℕ).gcd id=(a.gcd b).gcd c := by
  simp only [Finset.gcd_insert,Finset.gcd_singleton,id,normalize_eq]
  exact (Nat.gcd_assoc _ _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem base_from_common {p q r : ℕ} (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hprim : (p.gcd q).gcd r=1)
    (h1 : J p q<21/2500) (h2 : J p r<21/2500) :
    ({p,q,r} : Finset ℕ)∈bases := by
  let d := p.gcd q
  let e := p.gcd r
  let x := p/d
  let y := p/e
  have hd := Nat.gcd_pos_of_pos_left q hp
  have he := Nat.gcd_pos_of_pos_left r hp
  have hdP : d*x=p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have heP : e*y=p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p r)
  have hdQ : d*(q/d)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have heR : e*(r/e)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
  have hco : d.Coprime e := by
    unfold Nat.Coprime d e
    rw [Nat.gcd_gcd_gcd_left,← Nat.gcd_assoc,hprim]
  have hdv : e∣x := hco.symm.dvd_of_dvd_mul_left (hdP ▸ Nat.gcd_dvd_left p r)
  obtain ⟨g,hg⟩ := hdv
  have hg0 : 0<g := by
    by_contra! hh
    have h0 : g=0 := by omega
    rw [hg,h0,mul_zero,mul_zero] at hdP
    omega
  have hy : y=d*g := by
    apply Nat.eq_of_mul_eq_mul_left he
    calc
      e*y = p := heP
      _ = d*x := hdP.symm
      _ = e*(d*g) := by rw [hg]; ring
  let U := (q/d,x)
  let V := (r/e,y)
  have hU : U∈D := by
    have H := D_mem_reduced hq hp hpq.symm (by rwa [J_symm q p])
    simpa only [U,x,d,Nat.gcd_comm q p] using H
  have hV : V∈D := by
    have H := D_mem_reduced hr hp hpr.symm (by rwa [J_symm r p])
    simpa only [V,y,e,Nat.gcd_comm r p] using H
  have hE₁ : x*y=g*p := by
    calc
      x*y = g*(d*x) := by rw [hy]; ring
      _ = g*p := by rw [hdP]
  have hE₂ : q/d*y=g*q := by
    calc
      q/d*y = g*(d*(q/d)) := by rw [hy]; ring
      _ = g*q := by rw [hdQ]
  have hE₃ : r/e*x=g*r := by
    calc
      r/e*x = g*(e*(r/e)) := by rw [hg]; ring
      _ = g*r := by rw [heR]
  have hUV : U≠V := by
    intro h
    have heq₁ : q/d=r/e := congrArg Prod.fst h
    have heq₂ : x=y := congrArg Prod.snd h
    have hRel : q/d*y = r/e*x := by rw [heq₁,heq₂]
    exact hqr (Nat.eq_of_mul_eq_mul_left hg0 (by rwa [hE₂,hE₃] at hRel))
  refine Finset.mem_image.mpr ⟨(U,V),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU,hV⟩,hUV⟩,?_⟩
  change normSet {x*y,q/d*y,r/e*x} = _
  rw [hE₁,hE₂,hE₃]
  have heq : ({g*p,g*q,g*r} : Finset ℕ) = ({p,q,r} : Finset ℕ).image (fun n=>g*n) := by
    simp only [Finset.image_insert,Finset.image_singleton]
  have hG : ({g*p,g*q,g*r} : Finset ℕ).gcd id=g := by
    rw [heq,Finset.gcd_image]
    change (({p,q,r}:Finset ℕ).gcd (fun n => g*n))=g
    have H := (Finset.gcd_mul_left (s:=({p,q,r}:Finset ℕ)) (f:=id) (a:=g))
    simpa only [Function.comp_apply,id,normalize_eq,gcd_three,hprim,mul_one] using H
  unfold normSet
  rw [hG,Finset.image_insert,Finset.image_insert,Finset.image_singleton,
    Nat.mul_div_cancel_left _ hg0,Nat.mul_div_cancel_left _ hg0,Nat.mul_div_cancel_left _ hg0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cover_low {a b c : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hp : (a.gcd b).gcd c=1)
    (hl : min (max (J a b) (J a c)) (min (max (J a b) (J b c)) (max (J a c) (J b c))) < 21/2500) :
    ({a,b,c} : Finset ℕ)∈bases := by
  rw [min_lt_iff,min_lt_iff] at hl
  rcases hl with h|h|h
  · obtain ⟨h1,h2⟩ := max_lt_iff.mp h
    exact base_from_common ha (by omega : 0<b) (by omega : 0<c)
      (by omega) (by omega) (by omega) hp h1 h2
  · obtain ⟨h1,h2⟩ := max_lt_iff.mp h
    have hP : (b.gcd a).gcd c=1 := by rwa [Nat.gcd_comm b a]
    have hh := base_from_common (by omega : 0<b) ha (by omega : 0<c)
      (by omega) (by omega) (by omega) hP (by rwa [J_symm b a]) h2
    rwa [Finset.insert_comm b a] at hh
  · obtain ⟨h1,h2⟩ := max_lt_iff.mp h
    have hP : (c.gcd a).gcd b=1 := by rw [Nat.gcd_assoc,Nat.gcd_comm c]; exact hp
    have hh := base_from_common (by omega : 0<c) ha (by omega : 0<b)
      (by omega) (by omega) (by omega) hP (by rwa [J_symm c a]) (by rwa [J_symm c b])
    have hS : ({c,a,b} : Finset ℕ) = {a,b,c} := by ext n; simp; tauto
    rwa [hS] at hh

private theorem saving_of_checks {B : Finset (Finset ℕ)}
    (checks : ∀ T∈B, ∀ a∈T, ∀ b∈T, ∀ c∈T, a<b → b<c → bodySafe a b c)
    {a b c : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (cover : min (max (J a b) (J a c)) (min (max (J a b) (J b c)) (max (J a c) (J b c))) < 21/2500 →
      ({a,b,c}:Finset ℕ)∈B) : bodySafe a b c := by
  by_cases h : min (max (J a b) (J a c)) (min (max (J a b) (J b c)) (max (J a c) (J b c))) < 21/2500
  · have hS := cover h
    have hA : a∈({a,b,c}:Finset ℕ) := Finset.mem_insert_self _ _
    have hB : b∈({a,b,c}:Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hC : c∈({a,b,c}:Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact checks {a,b,c} hS a hA b hB c hC hab hbc
  · push Not at h
    rw [le_min_iff,le_min_iff,le_max_iff,le_max_iff,le_max_iff] at h
    have h1 : U a b c≤ J a b := (min_le_left _ _).trans (gc_le ha (by omega))
    have h2 : U a b c≤ J a c := ((min_le_right _ _).trans (min_le_left _ _)).trans (gc_le ha (by omega))
    have h3 : U a b c≤ J b c := ((min_le_right _ _).trans (min_le_right _ _)).trans (gc_le (by omega) (by omega))
    unfold bodySafe
    rcases h with ⟨hA|hA,hB|hB,hC|hC⟩ <;> linarith only [h1,h2,h3,hA,hB,hC]

end RatOverlap

namespace RatOverlap
open Finset

private def DList : List (ℕ×ℕ) :=
  (List.range' 1 156).flatMap fun x =>
    ((List.range' 1 (156/x)).filter (fun y => decide (x≠y ∧ x.Coprime y ∧ J x y<21/2500))).map
      (fun y => (x,y))

private theorem DList_mem (x y : ℕ) : (x,y)∈DList ↔ (x,y)∈D := by
  unfold DList D
  rw [List.mem_flatMap,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  constructor
  · rintro ⟨u,hu,hy⟩
    obtain ⟨v,hv,h⟩ := List.mem_map.mp hy
    obtain ⟨hu',hv'⟩ := Prod.mk.inj h
    subst u v
    obtain ⟨hY,hJ⟩ := List.mem_filter.mp hv
    have hU := List.mem_range'_1.mp hu
    have hV := List.mem_range'_1.mp hY
    have hp : x*y≤156 := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0<x)).mp (by omega)
    have hUp := Nat.mul_le_mul_right y (show 1≤x by omega)
    have hYP : y≤156 := by rw [one_mul] at hUp; omega
    exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,hYP⟩⟩,hp,of_decide_eq_true hJ⟩
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,hu,hne,hco,hj⟩
    have hp : y≤156/x := (Nat.le_div_iff_mul_le (by omega : 0<x)).mpr (by rwa [Nat.mul_comm])
    exact ⟨x,List.mem_range'_1.mpr ⟨ha,by omega⟩, List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hc,by omega⟩,decide_eq_true ⟨hne,hco,hj⟩⟩,rfl⟩⟩

private theorem D_eq_list : D = DList.toFinset := by
  ext z
  obtain ⟨x,y⟩ := z
  rw [List.mem_toFinset,DList_mem]

private def edges0 : List (ℕ×ℕ) := [(1,12), (1,13), (1,14), (1,15), (1,16), (1,17)]
private def edges1 : List (ℕ×ℕ) := [(1,18), (1,19), (1,36), (1,37), (1,38), (1,39)]
private def edges2 : List (ℕ×ℕ) := [(2,13), (2,15), (2,17), (2,19), (2,37), (3,13)]
private def edges3 : List (ℕ×ℕ) := [(3,14), (3,16), (3,17), (3,37), (4,13), (4,15)]
private def edges4 : List (ℕ×ℕ) := [(4,17), (5,12), (5,13), (5,14), (5,16), (5,17)]
private def edges5 : List (ℕ×ℕ) := [(6,13), (7,12), (7,13), (12,1), (12,5), (12,7)]
private def edges6 : List (ℕ×ℕ) := [(13,1), (13,2), (13,3), (13,4), (13,5), (13,6)]
private def edges7 : List (ℕ×ℕ) := [(13,7), (14,1), (14,3), (14,5), (15,1), (15,2)]
private def edges8 : List (ℕ×ℕ) := [(15,4), (16,1), (16,3), (16,5), (17,1), (17,2)]
private def edges9 : List (ℕ×ℕ) := [(17,3), (17,4), (17,5), (18,1), (19,1), (19,2)]
private def edges10 : List (ℕ×ℕ) := [(36,1), (37,1), (37,2), (37,3), (38,1), (39,1)]
private def edgeData : List (ℕ×ℕ) := edges0 ++ edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem edgeData_eq : DList=edgeData := by decide +kernel

private def rowPairs (u : ℕ×ℕ) : List ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (edgeData.filter (fun v => decide (u≠v))).map (fun v => (u,v))

private def rawPairs : List ((ℕ×ℕ)×(ℕ×ℕ)) := edgeData.flatMap rowPairs

set_option maxRecDepth 8192 in
private theorem rawPairs_spec (z : (ℕ×ℕ)×(ℕ×ℕ)) :
    z∈rawPairs ↔ z∈(D×ˢD).filter (fun v => v.1≠v.2) := by
  obtain ⟨⟨x,y⟩,⟨s,t⟩⟩ := z
  unfold rawPairs rowPairs
  rw [← edgeData_eq,List.mem_flatMap,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨v,hv,h⟩ := List.mem_map.mp hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨hv',he⟩ := List.mem_filter.mp hv
    exact ⟨⟨(DList_mem _ _).mp hu,(DList_mem _ _).mp hv'⟩,of_decide_eq_true he⟩
  · rintro ⟨⟨hu,hv⟩,hn⟩
    exact ⟨_,(DList_mem _ _).mpr hu,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨(DList_mem _ _).mpr hv,decide_eq_true hn⟩,rfl⟩⟩

local instance : Std.Commutative Nat.lor := ⟨Nat.or_comm⟩
local instance : Std.Associative Nat.lor := ⟨Nat.or_assoc⟩

private def rawCodes : List ℕ :=
  rawPairs.map (fun z => (baseOf z).fold Nat.lor (0:ℕ) (fun a => (2:ℕ)^a))

private theorem bit_code (S : Finset ℕ) (n : ℕ) :
    (S.fold Nat.lor (0:ℕ) (fun a => (2:ℕ)^a)).testBit n = decide (n∈S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.fold_insert ha]
    change (((2:ℕ)^a) ||| (S.fold Nat.lor (0:ℕ) (fun a => (2:ℕ)^a))).testBit n = _
    rw [Nat.testBit_or,ih,Nat.testBit_two_pow]
    by_cases h : n=a
    · subst n
      simp
    · by_cases hm : n∈S <;> simp [Finset.mem_insert,h,hm,eq_comm]

private theorem code_inj : Function.Injective (fun S : Finset ℕ => S.fold Nat.lor (0:ℕ) (fun a => (2:ℕ)^a)) := by
  intro S T h
  ext n
  have h' := congrArg (fun z : ℕ => z.testBit n) h
  rw [bit_code,bit_code] at h'
  exact decide_eq_decide.mp h'

private def codeSet : Std.TreeSet ℕ := Std.TreeSet.ofList rawCodes

private def codeList : List ℕ := codeSet.toList

private theorem codeList_nodup : codeList.Nodup := by
  unfold codeList
  exact (Std.TreeSet.distinct_toList (t:=codeSet)).imp (fun {a b} hh eq => hh (by simp [eq]))

set_option maxRecDepth 8192 in
private theorem codes_cover : codeList.toFinset = bases.image (fun S => S.fold Nat.lor (0:ℕ) (fun a => (2:ℕ)^a)) := by
  ext a
  simp only [List.mem_toFinset,codeList,Std.TreeSet.mem_toList,codeSet,Std.TreeSet.mem_ofList,List.contains_iff_mem,rawCodes,List.mem_map,
    Finset.mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    have hS : baseOf z∈bases := by
      unfold bases
      exact Finset.mem_image.mpr ⟨z,(rawPairs_spec z).mp hz,rfl⟩
    exact ⟨baseOf z,hS,he⟩
  · rintro ⟨S,hS,he⟩
    unfold bases at hS
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨z,(rawPairs_spec z).mpr hz,he⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem fast_D_count : D.card=66 := by
  rw [D_eq_list,edgeData_eq]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem code_length : codeList.length=2121 := by
  rw [codeList,Std.TreeSet.length_toList]
  decide +kernel

private theorem fast_bases_count : bases.card=2121 := by
  rw [← Finset.card_image_of_injective bases code_inj,← codes_cover,List.toFinset_card_of_nodup codeList_nodup]
  exact code_length

local instance (a b c : ℕ) : Decidable (bodySafe a b c) := by
  unfold bodySafe
  infer_instance

private def checkPair (z : (ℕ×ℕ)×(ℕ×ℕ)) : Bool :=
  let T := baseOf z
  let a := T.min.untopD 0
  let c := T.max.unbotD 0
  let b := (T.erase a).min.untopD 0
  decide (bodySafe a b c)

private theorem checkPair_sound {z : (ℕ×ℕ)×(ℕ×ℕ)} {a b c : ℕ}
    (ha : a∈baseOf z) (hb : b∈baseOf z) (hc : c∈baseOf z)
    (hab : a<b) (hbc : b<c) (hok : checkPair z=true) : bodySafe a b c := by
  have he : baseOf z = {a,b,c} := by
    have hs : ({a,b,c} : Finset ℕ) ⊆ baseOf z := by
      intro v hv
      rcases (by simpa using hv : v=a ∨ v=b ∨ v=c) with rfl|rfl|rfl <;> assumption
    have h3 : ({a,b,c} : Finset ℕ).card=3 := by
      simp [card_insert_of_notMem,hab.ne,(hab.trans hbc).ne,hbc.ne]
    have hupper : (baseOf z).card≤3 := by
      apply Finset.card_image_le.trans
      calc
        _ ≤ ({z.1.1*z.2.2,z.2.1*z.1.2}:Finset ℕ).card+1 := Finset.card_insert_le _ _
        _ ≤ ({z.2.1*z.1.2}:Finset ℕ).card+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ = 3 := by simp
    exact (Finset.eq_of_subset_of_card_le hs (h3 ▸ hupper)).symm
  have hab' : (a:WithTop ℕ)≤ b := WithTop.coe_le_coe.mpr hab.le
  have hac' : (a:WithTop ℕ)≤ c := WithTop.coe_le_coe.mpr (hab.trans hbc).le
  have hbc' : (b:WithTop ℕ)≤c := WithTop.coe_le_coe.mpr hbc.le
  have hca : (a:WithBot ℕ)≤c := WithBot.coe_le_coe.mpr (hab.trans hbc).le
  have hcb : (b:WithBot ℕ)≤c := WithBot.coe_le_coe.mpr hbc.le
  have hmin : (baseOf z).min=(a:WithTop ℕ) := by
    rw [he,min_insert,min_insert,Finset.min_singleton]
    change min (a:WithTop ℕ) (min (b:WithTop ℕ) (c:WithTop ℕ))=a
    rw [min_eq_left hbc',min_eq_left hab']
  have hmax : (baseOf z).max=(c:WithBot ℕ) := by
    rw [he,max_insert,max_insert,Finset.max_singleton]
    change max (a:WithBot ℕ) (max (b:WithBot ℕ) (c:WithBot ℕ))=c
    rw [max_eq_right hcb,max_eq_right hca]
  have hb' : ((baseOf z).erase a).min=(b:WithTop ℕ) := by
    have hS : ((baseOf z).erase a)={b,c} := by
      rw [he,erase_insert (by simp [hab.ne,(hab.trans hbc).ne])]
    rw [hS,min_insert,Finset.min_singleton]
    change min (b:WithTop ℕ) (c:WithTop ℕ)=b
    exact min_eq_left hbc'
  have H : bodySafe ((baseOf z).min.untopD 0)
      (((baseOf z).erase ((baseOf z).min.untopD 0)).min.untopD 0)
      ((baseOf z).max.unbotD 0) := of_decide_eq_true hok
  have hA : (baseOf z).min.untopD 0=a := by rw [hmin]; rfl
  have hC : (baseOf z).max.unbotD 0=c := by rw [hmax]; rfl
  have hB : ((baseOf z).erase a).min.untopD 0=b := by rw [hb']; rfl
  rwa [hA,hB,hC] at H

private def allCheck : Bool := rawPairs.all checkPair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks0 : (edges0.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks1 : (edges1.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks2 : (edges2.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks3 : (edges3.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks4 : (edges4.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks5 : (edges5.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks6 : (edges6.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks7 : (edges7.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks8 : (edges8.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks9 : (edges9.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem edgeChecks10 : (edges10.all fun u => (rowPairs u).all checkPair)=true := by
  decide +kernel

private theorem allCheck_ok : allCheck=true := by
  unfold allCheck rawPairs
  rw [List.all_flatMap]
  simp only [edgeData,List.all_append,edgeChecks0,edgeChecks1,edgeChecks2,edgeChecks3,edgeChecks4,edgeChecks5,edgeChecks6,edgeChecks7,edgeChecks8,edgeChecks9,edgeChecks10,Bool.and_self]

set_option maxRecDepth 8192 in
private theorem fast_base_check : ∀ T∈bases, ∀ a∈T, ∀ b∈T, ∀ c∈T, a<b → b<c → bodySafe a b c := by
  intro T hT a ha b hb c hc hab hbc
  unfold bases at hT
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
  exact checkPair_sound ha hb hc hab hbc (List.all_eq_true.mp allCheck_ok z ((rawPairs_spec z).mpr hz))

end RatOverlap

open RatOverlap in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.LonelyRunner.LowOverlapRatiosAndTripleSaving : (by
  classical
  exact
    let f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
    let J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    let normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
    let gc : ℕ → ℕ → ℚ := fun x y =>
      let d := Nat.gcd x y
      J x y * (↑((d+9)/10) : ℚ) / d
    let U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
    let top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
    let D := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy : ℕ × ℕ =>
      xy.1 * xy.2 ≤ 156 ∧ xy.1 ≠ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ J xy.1 xy.2 < 21/2500)
    let bases := (((D ×ˢ D).filter (fun z => z.1 ≠ z.2)).image (fun z =>
      normSet {z.1.2*z.2.2, z.1.1*z.2.2, z.2.1*z.1.2}))
    D.card = 66 ∧ bases.card = 2121 ∧
    ∀ a b c : ℕ, prim a b c →
      let second := min (max (J a b) (J a c))
        (min (max (J a b) (J b c)) (max (J a c) (J b c)))
      (second < 21/2500 → ({a,b,c} : Finset ℕ) ∈ bases) ∧
      (3 : ℚ)/190 ≤ J a b + J a c + J b c - U₀ a b c) := by

  classical
  intro _f _J _prim _norm _gc _U0 _top _D _bases
  have hD : _D = D := by
    dsimp only [_D,D,_J,J,_f,f]
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hBases : _bases = bases := by
    dsimp only [_bases,bases,baseOf,_norm,normSet]
    rw [hD]
    apply congrArg (fun X : Finset ((ℕ×ℕ)×(ℕ×ℕ)) =>
      X.image (fun z => ({z.1.2*z.2.2,z.1.1*z.2.2,z.2.1*z.1.2} : Finset ℕ).image
        (fun x => x/({z.1.2*z.2.2,z.1.1*z.2.2,z.2.1*z.1.2} : Finset ℕ).gcd id)))
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  refine ⟨hD.symm ▸ fast_D_count,hBases.symm ▸ fast_bases_count,?_⟩
  intro a b c hp
  have H : 0<a ∧ a<b ∧ b<c ∧ (a.gcd b).gcd c=1 := hp
  refine ⟨?_,saving_of_checks fast_base_check H.1 H.2.1 H.2.2.1 (cover_low H.1 H.2.1 H.2.2.1 H.2.2.2)⟩
  intro hs
  rw [hBases]
  exact cover_low H.1 H.2.1 H.2.2.1 H.2.2.2 hs
