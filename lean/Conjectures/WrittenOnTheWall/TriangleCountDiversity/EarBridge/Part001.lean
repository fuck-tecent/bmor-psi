import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBridge.Part000
namespace WrittenOnTheWallII.GraphConjecture384b.EarBridge
open SimpleGraph Finset UniformCert JointCert OtherBridge
section Helpers
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000 in
 

theorem ear_dual_sound (hE:EarCore G) {s:EarSpec} {cert:EarCert}
  (hcard:(counts G).card=s.h) (_hodd:Odd s.h) (_hr_le:s.r≤(core G \ pivots G).card)
  (hpiv_list:s.pivots.Nodup∧(∀ x∈s.pivots,x∈(pivots G).image G.numTrianglesAtVertex)∧
   (∀ x∈(pivots G).image G.numTrianglesAtVertex,x∈s.pivots))
  (hmany:s.many=true↔2≤(lowTri G).card)
  {e₁ x y:α} (he₁:e₁∈lowTri G) (hx:x∈core G) (hy:y∈core G)
  (he₁x:G.Adj e₁ x) (he₁y:G.Adj e₁ y) (hxy:G.Adj x y) (hNe₁:G.neighborFinset e₁={x,y})
  (hq:s.q=min 3 (coreNeighbors G x∩coreNeighbors G y).card)
  (hlow:s.low=decide ((G.numTrianglesAtVertex x=2∧((lowTri G).filter (G.Adj x)).card=1)∨
   (G.numTrianglesAtVertex y=2∧((lowTri G).filter (G.Adj y)).card=1)))
  (hcheck:checkEarDual s cert=true):
  ∃ S,Feasible G S∧(s.h+1)/2≤ S.card:=by
 by_contra hno_feas
 push Not at hno_feas
 
 have z98:(core G).card=s.h - 2:=by have:=hE.card_eq;omega
 have z128:pivots G⊆core G:=fun p hp=> ((mem_pivots G).mp hp).1
 obtain ⟨hpiv_le2,hpiv_ind⟩:=pivots_independent_of_ge_two G hE.inj_counts hE.ge_two
 have z121:(pivots G).card=s.pivots.length:=by
  have h1:((pivots G).image G.numTrianglesAtVertex).card=(pivots G).card:=
   card_image_of_injOn (hE.inj_counts.mono fun v hv=> z128 hv)
  have h2:(pivots G).image G.numTrianglesAtVertex=s.pivots.toFinset:=by
   ext t;simp only [List.mem_toFinset];exact ⟨hpiv_list.2.2 t,hpiv_list.2.1 t⟩
  rw [← h1,h2,List.toFinset_card_of_nodup hpiv_list.1]
 have z122:∀ p∈pivots G,G.numTrianglesAtVertex p=2∨G.numTrianglesAtVertex p=3:=by
  intro p hp
  have h2:=hE.ge_two p (z128 hp)
  have h3:=pivot_triangles_le_three G hp
  omega
 let U:=core G \ pivots G
 let m:=s.h - 2
 let p:=s.pivots.length
 let n:=m - p
 have z30:U.card=n:=by
  rw [card_sdiff_of_subset z128,z98,z121]
 have z104:¬ ∃ A B,Feasible G A∧Feasible G B∧A.card+B.card=(core G).card+2:=by
  rintro ⟨A,B,hA,hB,hAB⟩
  have:=hno_feas A hA;have:=hno_feas B hB;omega
 have z105:∀ {v:α},v∈core G→¬ ∃ S,Feasible G S∧(core G).card+2≤2*S.card:=by
  rintro _ _ ⟨S,hS,hSc⟩
  have:=hno_feas S hS;omega
 
 have z120:∀ q'∈pivots G,G.neighborFinset q'⊆U∧(G.neighborFinset q').card=3:=by
  intro q' hq'
  obtain ⟨_,hd3,hcn⟩:=(mem_pivots G).mp hq'
  refine ⟨fun w hw=> mem_sdiff.mpr ⟨(mem_filter.mp (hcn ▸ hw)).1,fun hwp=>
   hpiv_ind q' hq' w hwp ((G.mem_neighborFinset ..).mp hw)⟩,by rw [card_neighborFinset_eq_degree,hd3]⟩
 have z77:∀ {e a b:α},e∈lowTri G→ a∈core G→ b∈core G→
   G.Adj e a→ G.Adj e b→ a∈U∧b∈U:=by
  intro e a b heL ha hb hea heb
  have hec:e∉core G:=((mem_lowTri G).mp heL).1
  refine ⟨mem_sdiff.mpr ⟨ha,fun hap=> hec (mem_filter.mp (((mem_pivots G).mp hap).2.2 ▸
   (G.mem_neighborFinset ..).mpr hea.symm)).1⟩,
   mem_sdiff.mpr ⟨hb,fun hbp=> hec (mem_filter.mp (((mem_pivots G).mp hbp).2.2 ▸
   (G.mem_neighborFinset ..).mpr heb.symm)).1⟩⟩
 have ⟨hxU,hyU⟩:=z77 he₁ hx hy he₁x he₁y
 have he₁c:e₁∉core G:=((mem_lowTri G).mp he₁).1
 
 have z82:s.many=true→∃ e₂ x₂ y₂,e₂∈lowTri G∧e₂ ≠ e₁∧
   x₂∈U∧y₂∈U∧G.Adj e₂ x₂∧G.Adj e₂ y₂∧G.Adj x₂ y₂∧
   G.neighborFinset e₂={x₂,y₂}∧(x₂∉({x,y}:Finset α)∨y₂∉({x,y}:Finset α)):=by
  intro hm
  have h2:1 < (lowTri G).card:=by have:=hmany.mp hm;omega
  obtain ⟨a,haL,b,hbL,hab⟩:=one_lt_card.mp h2
  have ⟨e₂,he₂L,he₂ne⟩:∃ e₂∈lowTri G,e₂ ≠ e₁:=
   if h:a=e₁ then ⟨b,hbL,fun h'=> hab (h.trans h'.symm)⟩ else ⟨a,haL,h⟩
  obtain ⟨x₂,y₂,hx₂,hy₂,he₂x,he₂y,hx₂y₂,hNe₂⟩:=hE.ear_shape e₂ he₂L
  have ⟨hx₂U,hy₂U⟩:=z77 he₂L hx₂ hy₂ he₂x he₂y
  have z110:x₂∉({x,y}:Finset α)∨y₂∉({x,y}:Finset α):=by
   by_contra h
   push Not at h
   have hsub:({x₂,y₂}:Finset α)⊆{x,y}:=by simp [insert_subset_iff,h.1,h.2]
   have heq:({x₂,y₂}:Finset α)={x,y}:=
    eq_of_subset_of_card_le hsub (by rw [card_pair hx₂y₂.ne,card_pair hxy.ne])
   exact he₂ne (hE.ear_distinct e₂ he₂L e₁ he₁ (by rw [hNe₂,hNe₁,heq]))
  exact ⟨e₂,x₂,y₂,he₂L,he₂ne,hx₂U,hy₂U,he₂x,he₂y,hx₂y₂,hNe₂,z110⟩
 
 have:Nonempty α:=⟨x⟩
 let e₂:α:=if hm:s.many=true then Classical.choose (z82 hm) else e₁
 let x₂:α:=if hm:s.many=true then Classical.choose (Classical.choose_spec (z82 hm)) else x
 let y₂:α:=if hm:s.many=true then
  Classical.choose (Classical.choose_spec (Classical.choose_spec (z82 hm))) else y
 have z83:s.many=true→ e₂∈lowTri G∧e₂ ≠ e₁∧x₂∈U∧y₂∈U∧
   G.Adj e₂ x₂∧G.Adj e₂ y₂∧G.Adj x₂ y₂∧G.neighborFinset e₂={x₂,y₂}∧
   (x₂∉({x,y}:Finset α)∨y₂∉({x,y}:Finset α)):=by
  intro hm
  have he2:e₂=Classical.choose (z82 hm):=dite_eq_left hm
  have hx2:x₂=Classical.choose (Classical.choose_spec (z82 hm)):=dite_eq_left hm
  have hy2:y₂=Classical.choose (Classical.choose_spec (Classical.choose_spec (z82 hm))):=dite_eq_left hm
  rw [he2,hx2,hy2]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (z82 hm)))
 
 unfold checkEarDual at hcheck
 dsimp only at hcheck
 have band:∀ {a b:Bool},(a && b)=true→ a=true∧b=true:=fun {a b} h=> by
  cases a <;> cases b <;> simp_all
 obtain ⟨hc1,hpos⟩:=band hcheck
 obtain ⟨hc2,hsup_ok⟩:=band hc1
 obtain ⟨hc3,hunsup_ok⟩:=band hc2
 obtain ⟨hc4,hranks_eq⟩:=band hc3
 obtain ⟨hc5,hp6_sign⟩:=band hc4
 obtain ⟨hc6,hp5_sign⟩:=band hc5
 obtain ⟨hp2_nn,hp4_np⟩:=band hc6
 replace hpos:=of_decide_eq_true hpos
 replace hranks_eq:=beq_iff_eq.mp hranks_eq
 replace hp2_nn:=of_decide_eq_true hp2_nn
 replace hp4_np:=of_decide_eq_true hp4_np
 clear band hc1 hc2 hc3 hc4 hc5 hc6 hcheck
 set has2:=s.pivots.contains 2
 set useExc:=(s.q==0 && !s.low)
 
 rw [show s.h - 2 - s.pivots.length=n from rfl,show s.h - 2=m from rfl,
  show s.pivots.length=p from rfl] at hsup_ok hunsup_ok
 
 let z5 (D:Finset α):Finset α:=
  let baseU:=
   if x∈D∧y∉D then (U \ D).erase y
   else if y∈D∧x∉D then (U \ D).erase x
   else U \ D
  let pivS:=(pivots G).filter fun q'=> 2≤(G.neighborFinset q'∩D).card
  let e1S:Finset α:=if x∈D∨y∈D then {e₁} else ∅
  let e2S:Finset α:=if s.many=true∧x₂∈D∧y₂∈D then {e₂} else ∅
  baseU ∪ pivS ∪ e1S ∪ e2S
 
 have z102 (D:Finset α) (hDU:D⊆U) (v:α) (hvU:v∈U):
   v∈z5 D↔ v∉D∧¬ (v=y∧x∈D∧y∉D)∧¬ (v=x∧y∈D∧x∉D):=by
  have hvc:v∈core G:=(mem_sdiff.mp hvU).1
  have hvP:v∉pivots G:=(mem_sdiff.mp hvU).2
  have hve1:v ≠ e₁:=fun h=> he₁c (h ▸ hvc)
  have hve2:s.many=true→ v ≠ e₂:=fun hm h=>
   ((mem_lowTri G).mp (z83 hm).1).1 (h ▸ hvc)
  simp only [z5,mem_union,mem_filter]
  have hnotP:¬ (v∈pivots G∧2≤(G.neighborFinset v∩D).card):=fun h=> hvP h.1
  have z108:v∉(if x∈D∨y∈D then ({e₁}:Finset α) else ∅):=by
   by_cases h:x∈D∨y∈D
   ·rw [ite_eq_left h,mem_singleton];exact hve1
   ·rw [ite_eq_right h];exact notMem_empty _
  have z109:v∉(if s.many=true∧x₂∈D∧y₂∈D then ({e₂}:Finset α) else ∅):=by
   by_cases h:s.many=true∧x₂∈D∧y₂∈D
   ·rw [ite_eq_left h,mem_singleton];exact hve2 h.1
   ·rw [ite_eq_right h];exact notMem_empty _
  simp only [hnotP,z108,z109,or_false]
  by_cases h1:x∈D∧y∉D
  ·rw [ite_eq_left h1,mem_erase,mem_sdiff]
   constructor
   ·rintro ⟨hvy,_,hvD⟩;exact ⟨hvD,fun h=> hvy h.1,fun h=> h1.2 h.2.1⟩
   ·rintro ⟨hvD,hny,_⟩;exact ⟨fun h=> hny ⟨h,h1⟩,hvU,hvD⟩
  ·rw [ite_eq_right h1]
   by_cases h2:y∈D∧x∉D
   ·rw [ite_eq_left h2,mem_erase,mem_sdiff]
    constructor
    ·rintro ⟨hvx,_,hvD⟩;exact ⟨hvD,fun h=> h1 h.2,fun h=> hvx h.1⟩
    ·rintro ⟨hvD,_,hnx⟩;exact ⟨fun h=> hnx ⟨h,h2⟩,hvU,hvD⟩
   ·rw [ite_eq_right h2,mem_sdiff]
    constructor
    ·rintro ⟨_,hvD⟩;exact ⟨hvD,fun h=> h1 h.2,fun h=> h2 h.2⟩
    ·rintro ⟨hvD,_,_⟩;exact ⟨hvU,hvD⟩
 
 have z10 (D:Finset α) (hDU:D⊆U) {w:α} (hwD:w∈D):w∉z5 D:=fun h=>
  ((z102 D hDU w (hDU hwD)).mp h).1 hwD
 
 have z124 (D:Finset α) (hDU:D⊆U) (q':α) (hq':q'∈pivots G):
   q'∈z5 D↔2≤(G.neighborFinset q'∩D).card:=by
  have hqU:q'∉U:=fun h=> (mem_sdiff.mp h).2 hq'
  have hqc:q'∈core G:=z128 hq'
  have hqne1:q' ≠ e₁:=fun h=> he₁c (h ▸ hqc)
  have hqne2:s.many=true→ q' ≠ e₂:=fun hm h=> ((mem_lowTri G).mp (z83 hm).1).1 (h ▸ hqc)
  simp only [z5,mem_union,mem_filter]
  have z107:q'∉(if x∈D∧y∉D then (U \ D).erase y
    else if y∈D∧x∉D then (U \ D).erase x else U \ D):=by
   by_cases h1:x∈D∧y∉D
   ·rw [ite_eq_left h1];exact fun h=> hqU (mem_sdiff.mp (mem_of_mem_erase h)).1
   ·rw [ite_eq_right h1];by_cases h2:y∈D∧x∉D
    ·rw [ite_eq_left h2];exact fun h=> hqU (mem_sdiff.mp (mem_of_mem_erase h)).1
    ·rw [ite_eq_right h2];exact fun h=> hqU (mem_sdiff.mp h).1
  have z108:q'∉(if x∈D∨y∈D then ({e₁}:Finset α) else ∅):=by
   by_cases h:x∈D∨y∈D
   ·rw [ite_eq_left h,mem_singleton];exact hqne1
   ·rw [ite_eq_right h];exact notMem_empty _
  have z109:q'∉(if s.many=true∧x₂∈D∧y₂∈D then ({e₂}:Finset α) else ∅):=by
   by_cases h:s.many=true∧x₂∈D∧y₂∈D
   ·rw [ite_eq_left h,mem_singleton];exact hqne2 h.1
   ·rw [ite_eq_right h];exact notMem_empty _
  simp only [z107,z108,z109,false_or,or_false,hq',true_and]
 have z181 {S:Finset α} {v a b:α} (hv:v∈S) (hva:G.Adj v a) (hvb:G.Adj v b)
   (hab:a ≠ b) (ha:a∉S) (hb:b∉S):v∈kept G S:=
  mem_filter.mpr ⟨hv,one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hva,ha⟩,
   b,mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvb,hb⟩,hab⟩⟩
 have z123 (D:Finset α) (hDU:D⊆U) (q':α) (hq':q'∈pivots G)
   (h2:2≤(G.neighborFinset q'∩D).card):q'∈kept G (z5 D):=by
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (show 1 < (G.neighborFinset q'∩D).card by omega)
  exact z181 ((z124 D hDU q' hq').mpr h2)
   ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1)
   ((G.mem_neighborFinset ..).mp (mem_inter.mp hb).1) hab
   (z10 D hDU (mem_inter.mp ha).2) (z10 D hDU (mem_inter.mp hb).2)
 
 have z70 (D:Finset α) (hDU:D⊆U) (hxyD:x∈D∨y∈D):
   e₁∈kept G (z5 D):=by
  have hmem:e₁∈z5 D:=by
   simp only [z5,mem_union,ite_eq_left hxyD];exact Or.inl (Or.inr (mem_singleton_self e₁))
  have z176:x∉z5 D:=fun h=> by
   have hm:=(z102 D hDU x hxU).mp h
   rcases hxyD with hxD | hyD
   ·exact hm.1 hxD
   ·exact hm.2.2 ⟨rfl,hyD,hm.1⟩
  have z179:y∉z5 D:=fun h=> by
   have hm:=(z102 D hDU y hyU).mp h
   rcases hxyD with hxD | hyD
   ·exact hm.2.1 ⟨rfl,hxD,hm.1⟩
   ·exact hm.1 hyD
  exact z181 hmem he₁x he₁y hxy.ne z176 z179
 
 have z73 (D:Finset α) (hDU:D⊆U) (hm:s.many=true) (hx₂D:x₂∈D) (hy₂D:y₂∈D):
   e₂∈kept G (z5 D):=by
  have hspec:=z83 hm
  have hmem:e₂∈z5 D:=by
   have hcond:s.many=true∧x₂∈D∧y₂∈D:=⟨hm,hx₂D,hy₂D⟩
   simp only [z5,mem_union,ite_eq_left hcond];exact Or.inr (mem_singleton_self e₂)
  exact z181 hmem hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1.ne
   (z10 D hDU hx₂D) (z10 D hDU hy₂D)
 
 have z79 (D:Finset α) (hDU:D⊆U) {v e:α} (hvU:v∈U) (hvD:v∉D)
   (heL:e∈lowTri G) (hve:G.Adj v e)
   (hnot_e1_act:e=e₁→¬ (x∈D∨y∈D)):e∉z5 D:=by
  have hec:e∉core G:=((mem_lowTri G).mp heL).1
  simp only [z5,mem_union,mem_filter]
  rintro (((hB | hP) | hE1) | hE2)
  ·have:e∈U:=by
    by_cases h1:x∈D∧y∉D
    ·rw [ite_eq_left h1] at hB;exact (mem_sdiff.mp (mem_of_mem_erase hB)).1
    ·rw [ite_eq_right h1] at hB;by_cases h2:y∈D∧x∉D
     ·rw [ite_eq_left h2] at hB;exact (mem_sdiff.mp (mem_of_mem_erase hB)).1
     ·rw [ite_eq_right h2] at hB;exact (mem_sdiff.mp hB).1
   exact hec (mem_sdiff.mp this).1
  ·exact hec (z128 hP.1)
  ·by_cases h:x∈D∨y∈D
   ·rw [ite_eq_left h,mem_singleton] at hE1;exact hnot_e1_act hE1 h
   ·rw [ite_eq_right h] at hE1;exact notMem_empty _ hE1
  ·by_cases h:s.many=true∧x₂∈D∧y₂∈D
   ·rw [ite_eq_left h,mem_singleton] at hE2;subst e
    have hN:=(z83 h.1).2.2.2.2.2.2.2.1
    have hv12:v∈({x₂,y₂}:Finset α):=hN ▸ (G.mem_neighborFinset ..).mpr hve.symm
    simp only [mem_insert,mem_singleton] at hv12
    exact hv12.elim (fun e=> hvD (e ▸ h.2.1)) (fun e=> hvD (e ▸ h.2.2))
   ·rw [ite_eq_right h] at hE2;exact notMem_empty _ hE2
 
 let z3 (v:α) (D:Finset α):Prop:=
  if v=x then x∈kept G (z5 D)∨(x∉D∧y∈D∧e₁∈kept G (z5 D))
  else if v=y then y∈kept G (z5 D)∨(y∉D∧x∈D∧e₁∈kept G (z5 D))
  else v∈kept G (z5 D)
 let _:∀ v D,Decidable (z3 v D):=fun v D=> by unfold z3;infer_instance
 
 have z93 (D:Finset α) (hDU:D⊆U):
   ((pivots G).filter fun q'=> 2≤(G.neighborFinset q'∩D).card).card+
   (if x∈D∧y∈D then 1 else 0)+
   (if s.many=true∧x₂∈D∧y₂∈D then 1 else 0)+
   (U.filter fun v=> z3 v D).card≤(kept G (z5 D)).card:=by
  let P_hit:=(pivots G).filter fun q'=> 2≤(G.neighborFinset q'∩D).card
  let z0:Finset α:=if x∈D∨y∈D then {e₁} else ∅
  let z1:Finset α:=if s.many=true∧x₂∈D∧y₂∈D then {e₂} else ∅
  let U_hit:=U.filter fun v=> v∈kept G (z5 D)
  have hsub:P_hit ∪ z0 ∪ z1 ∪ U_hit⊆kept G (z5 D):=by
   intro w hw
   simp only [mem_union] at hw
   rcases hw with ((hwP | hw1) | hw2) | hwU
   ·exact z123 D hDU w (mem_filter.mp hwP).1 (mem_filter.mp hwP).2
   ·by_cases h:x∈D∨y∈D
    ·simp only [z0,ite_eq_left h,mem_singleton] at hw1;subst w;exact z70 D hDU h
    ·simp only [z0,ite_eq_right h] at hw1;exact (notMem_empty _ hw1).elim
   ·by_cases h:s.many=true∧x₂∈D∧y₂∈D
    ·simp only [z1,ite_eq_left h,mem_singleton] at hw2;subst w;exact z73 D hDU h.1 h.2.1 h.2.2
    ·simp only [z1,ite_eq_right h] at hw2;exact (notMem_empty _ hw2).elim
   ·exact (mem_filter.mp hwU).2
  have z66:Disjoint P_hit z0:=Finset.disjoint_left.mpr fun w hwP hw1=> by
   by_cases h:x∈D∨y∈D
   ·simp only [z0,ite_eq_left h,mem_singleton] at hw1;subst w
    exact he₁c (z128 (mem_filter.mp hwP).1)
   ·simp only [z0,ite_eq_right h] at hw1;exact notMem_empty _ hw1
  have z67:Disjoint (P_hit ∪ z0) z1:=Finset.disjoint_left.mpr fun w hw hw2=> by
   by_cases h:s.many=true∧x₂∈D∧y₂∈D
   ·simp only [z1,ite_eq_left h,mem_singleton] at hw2;subst w
    rcases mem_union.mp hw with hwP | hw1
    ·exact ((mem_lowTri G).mp (z83 h.1).1).1 (z128 (mem_filter.mp hwP).1)
    ·by_cases h1:x∈D∨y∈D
     ·simp only [z0,ite_eq_left h1,mem_singleton] at hw1;exact (z83 h.1).2.1 hw1
     ·simp only [z0,ite_eq_right h1] at hw1;exact notMem_empty _ hw1
   ·simp only [z1,ite_eq_right h] at hw2;exact notMem_empty _ hw2
  have z68:Disjoint (P_hit ∪ z0 ∪ z1) U_hit:=Finset.disjoint_left.mpr fun w hw hwU=> by
   have hw_u:=(mem_filter.mp hwU).1
   rcases mem_union.mp hw with hw' | hw2
   ·rcases mem_union.mp hw' with hwP | hw1
    ·exact (mem_sdiff.mp hw_u).2 (mem_filter.mp hwP).1
    ·by_cases h1:x∈D∨y∈D
     ·simp only [z0,ite_eq_left h1,mem_singleton] at hw1;subst w
      exact he₁c (mem_sdiff.mp hw_u).1
     ·simp only [z0,ite_eq_right h1] at hw1;exact notMem_empty _ hw1
   ·by_cases h2:s.many=true∧x₂∈D∧y₂∈D
    ·simp only [z1,ite_eq_left h2,mem_singleton] at hw2;subst w
     exact ((mem_lowTri G).mp (z83 h2.1).1).1 (mem_sdiff.mp hw_u).1
    ·simp only [z1,ite_eq_right h2] at hw2;exact notMem_empty _ hw2
  have z50:P_hit.card+z0.card+z1.card+U_hit.card≤(kept G (z5 D)).card:=by
   have:=card_le_card hsub
   rwa [card_union_of_disjoint z68,card_union_of_disjoint z67,card_union_of_disjoint z66] at this
  
  have z154:(if x∈D∧y∈D then 1 else 0)+(U.filter fun v=> z3 v D).card≤
    z0.card+U_hit.card:=by
   have z177:x∉D∧y∈D→(U.filter fun v=> z3 v D)=insert x U_hit∧x∉U_hit:=by
    rintro ⟨hxD,hyD⟩
    have z175:x∉U_hit:=fun hm=>
     ((z102 D hDU x hxU).mp (mem_filter.mp (mem_filter.mp hm).2).1).2.2 ⟨rfl,hyD,hxD⟩
    refine ⟨?_,z175⟩
    ext v;simp only [mem_filter,mem_insert,U_hit]
    constructor
    ·rintro ⟨hvU,hcr⟩
     by_cases hvx:v=x
     ·exact Or.inl hvx
     ·right;refine ⟨hvU,?_⟩
      by_cases hvy:v=y
      ·subst hvy;simp only [z3,ite_eq_right hvx,↓reduceIte] at hcr
       exact hcr.resolve_right (fun h=> h.1 hyD)
      ·simpa [z3,hvx,hvy] using hcr
    ·rintro (rfl | ⟨hvU,hvk⟩)
     ·exact ⟨hxU,by simp [z3,hxD,hyD,z70 D hDU (Or.inr hyD)]⟩
     ·refine ⟨hvU,?_⟩
      by_cases hvx:v=x
      ·exact (z175 (mem_filter.mpr ⟨hvU,hvk⟩ |> fun h=> hvx ▸ h)).elim
      ·by_cases hvy:v=y
       ·subst hvy;simp only [z3,ite_eq_right hxy.ne.symm,↓reduceIte];exact Or.inl hvk
       ·simp [z3,hvx,hvy,hvk]
   have z180:y∉D∧x∈D→(U.filter fun v=> z3 v D)=insert y U_hit∧y∉U_hit:=by
    rintro ⟨hyD,hxD⟩
    have z178:y∉U_hit:=fun hm=>
     ((z102 D hDU y hyU).mp (mem_filter.mp (mem_filter.mp hm).2).1).2.1 ⟨rfl,hxD,hyD⟩
    refine ⟨?_,z178⟩
    ext v;simp only [mem_filter,mem_insert,U_hit]
    constructor
    ·rintro ⟨hvU,hcr⟩
     by_cases hvy:v=y
     ·exact Or.inl hvy
     ·right;refine ⟨hvU,?_⟩
      by_cases hvx:v=x
      ·subst hvx;simp only [z3,↓reduceIte] at hcr
       exact hcr.resolve_right (fun h=> h.1 hxD)
      ·simpa [z3,hvx,hvy] using hcr
    ·rintro (rfl | ⟨hvU,hvk⟩)
     ·exact ⟨hyU,by simp [z3,hxy.ne.symm,hyD,hxD,z70 D hDU (Or.inl hxD)]⟩
     ·refine ⟨hvU,?_⟩
      by_cases hvx:v=x
      ·subst hvx;simp only [z3,↓reduceIte];exact Or.inl hvk
      ·by_cases hvy:v=y
       ·exact (z178 (mem_filter.mpr ⟨hvU,hvk⟩ |> fun h=> hvy ▸ h)).elim
       ·simp [z3,hvx,hvy,hvk]
   by_cases hxD:x∈D
   ·by_cases hyD:y∈D
    ·have heq:(U.filter fun v=> z3 v D)=U_hit:=by
      ext v;simp only [mem_filter,U_hit]
      refine and_congr_right fun _=> ?_
      by_cases hvx:v=x
      ·subst hvx;simp [z3,hxD]
      ·by_cases hvy:v=y
       ·subst hvy;simp [z3,hxy.ne.symm,hyD]
       ·simp [z3,hvx,hvy]
     rw [heq,ite_eq_left ⟨hxD,hyD⟩];simp [z0,hxD]
    ·obtain ⟨heq,hnot⟩:=z180 ⟨hyD,hxD⟩
     rw [heq,card_insert_of_notMem hnot,ite_eq_right (fun h=> hyD h.2)]
     simp [z0,hxD]
   ·by_cases hyD:y∈D
    ·obtain ⟨heq,hnot⟩:=z177 ⟨hxD,hyD⟩
     rw [heq,card_insert_of_notMem hnot,ite_eq_right (fun h=> hxD h.1)]
     simp [z0,hyD]
    ·have heq:(U.filter fun v=> z3 v D)=U_hit:=by
      ext v;simp only [mem_filter,U_hit]
      refine and_congr_right fun _=> ?_
      by_cases hvx:v=x
      ·subst hvx;simp [z3,hyD]
      ·by_cases hvy:v=y
       ·subst hvy;simp [z3,hxy.ne.symm,hxD]
       ·simp [z3,hvx,hvy]
     rw [heq,ite_eq_right (fun h=> hxD h.1)];simp [z0,hxD,hyD]
  have z11:z1.card=if s.many=true∧x₂∈D∧y₂∈D then 1 else 0:=by
   by_cases h:s.many=true∧x₂∈D∧y₂∈D
   ·simp [z1,h]
   ·simp [z1,h]
  dsimp only [P_hit] at z50
  omega
 
 let draws:=U.powersetCard s.r
 have z69:draws.card=chooseF n s.r:=by
  rw [card_powersetCard,z30,chooseF_eq]
 have z163:∑ D∈draws,(kept G (z5 D)).card≤ draws.card*(s.h/2):=by
  calc ∑ D∈draws,(kept G (z5 D)).card
      ≤∑ _D∈draws,(s.h/2):=Finset.sum_le_sum fun D _=> by
        have:=hno_feas (kept G (z5 D)) (kept_feasible G (z5 D))
        omega
    _=draws.card*(s.h/2):=by simp

 have z129:∑ D∈draws,((pivots G).filter fun q'=> 2≤(G.neighborFinset q'∩D).card).card=
   p*pickF n s.r:=by
  have hswap:∀ D∈draws,((pivots G).filter fun q'=> 2≤(G.neighborFinset q'∩D).card).card=
    ∑ q'∈pivots G,if 2≤(G.neighborFinset q'∩D).card then 1 else 0:=fun _ _=> card_filter ..
  rw [Finset.sum_congr rfl hswap,Finset.sum_comm]
  calc ∑ q'∈pivots G,∑ D∈draws,(if 2≤(G.neighborFinset q'∩D).card then 1 else 0)
      =∑ _q'∈pivots G,pickF n s.r:=Finset.sum_congr rfl fun q' hq'=> by
        rw [← card_filter]
        obtain ⟨hNqU,hNq3⟩:=z120 q' hq'
        have h0:=split_EarBridge_card_powersetCard_disj (r:=s.r) hNqU
        have h1:=split_EarBridge_card_powersetCard_one (r:=s.r) hNqU
        have hpart:(draws.filter fun D=> 2≤(G.neighborFinset q'∩D).card).card+
            (draws.filter fun D=> (G.neighborFinset q'∩D).card=0).card+
            (draws.filter fun D=> (G.neighborFinset q'∩D).card=1).card=draws.card:=by
          have hc1:(draws.filter fun D=> 2≤(G.neighborFinset q'∩D).card).card+
              (draws.filter fun D=> ¬ 2≤(G.neighborFinset q'∩D).card).card=draws.card:=
            card_filter_add_card_filter_not ..
          have hlt2:(draws.filter fun D=> ¬ 2≤(G.neighborFinset q'∩D).card)=
              (draws.filter fun D=> (G.neighborFinset q'∩D).card=0) ∪
              (draws.filter fun D=> (G.neighborFinset q'∩D).card=1):=by
            ext D;simp only [mem_filter,mem_union];constructor
            · rintro ⟨hD,hlt⟩;have:(G.neighborFinset q'∩D).card=0∨(G.neighborFinset q'∩D).card=1:=by omega
              exact this.elim (fun h=> Or.inl ⟨hD,h⟩) (fun h=> Or.inr ⟨hD,h⟩)
            · rintro (⟨hD,h0⟩ | ⟨hD,h1⟩) <;> exact ⟨hD,by omega⟩
          have hd01:Disjoint (draws.filter fun D=> (G.neighborFinset q'∩D).card=0)
              (draws.filter fun D=> (G.neighborFinset q'∩D).card=1):=
            Finset.disjoint_left.mpr fun D h0 h1=> by
              have:=(mem_filter.mp h0).2;have:=(mem_filter.mp h1).2;omega
          rw [hlt2,card_union_of_disjoint hd01] at hc1;omega
        have h0':(draws.filter fun D=> (G.neighborFinset q'∩D).card=0).card=(n - 3).choose s.r:=by
          have hEq:(draws.filter fun D=> (G.neighborFinset q'∩D).card=0)=
              (draws.filter fun D=> G.neighborFinset q'∩D=∅):=by
            ext D;simp [card_eq_zero]
          rw [hEq,h0,card_sdiff_of_subset hNqU,z30,hNq3]
        rw [h0',h1,card_sdiff_of_subset hNqU,z30,hNq3,z69,chooseF_eq] at hpart
        unfold pickF;rw [chooseF_eq,chooseF_eq]
        by_cases hr0:s.r=0
        · rw [hr0] at hpart ⊢;simp at hpart ⊢;omega
        · rw [ite_eq_right hr0] at hpart ⊢;rw [chooseF_eq];omega
    _=p*pickF n s.r:=by rw [Finset.sum_const,smul_eq_mul,z121]
 have z72:∑ D∈draws,(if x∈D∧y∈D then (1:ℕ) else 0)=
   if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2):=by
  rw [← card_filter,card_powersetCard_pair_mem hxU hyU hxy.ne,z30]
  by_cases hr2:s.r < 2 <;> simp [hr2,chooseF_eq]
 have z74:∑ D∈draws,(if s.many=true∧x₂∈D∧y₂∈D then (1:ℕ) else 0)=
   if s.many=true then (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)) else 0:=by
  by_cases hm:s.many=true
  ·simp only [hm,true_and,↓reduceIte,← card_filter]
   have hspec:=z83 hm
   rw [card_powersetCard_pair_mem hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2.2.1.ne,z30]
   by_cases hr2:s.r < 2 <;> simp [hr2,chooseF_eq]
  ·simp [hm]
 
 let z4 (v:α):ℕ:=(draws.filter fun D=> z3 v D).card
 have z149:p*pickF n s.r+(if s.many then 2 else 1)*
   (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2))+
   ∑ v∈U,z4 v≤ chooseF n s.r*(s.h/2):=by
  have h1:=Finset.sum_le_sum (s:=draws) fun D hD=> z93 D (mem_powersetCard.mp hD).1
  simp only [Finset.sum_add_distrib] at h1
  rw [z129,z72,z74] at h1
  have z153:∑ D∈draws,(U.filter fun v=> z3 v D).card=∑ v∈U,z4 v:=by
   calc ∑ D∈draws,(U.filter fun v=> z3 v D).card
       =∑ D∈draws,∑ v∈U,(if z3 v D then 1 else 0):=
         Finset.sum_congr rfl fun _ _=> card_filter ..
     _=∑ v∈U,∑ D∈draws,(if z3 v D then 1 else 0):=Finset.sum_comm
     _=∑ v∈U,z4 v:=Finset.sum_congr rfl fun _ _=> (card_filter ..).symm
  rw [z153] at h1
  have h2:∑ D∈draws,(kept G (z5 D)).card≤ chooseF n s.r*(s.h/2):=
   z69 ▸ z163
  have hcomb:=h1.trans h2
  by_cases hm:s.many=true
  ·simp only [hm,↓reduceIte] at hcomb ⊢;omega
  ·simp only [hm,Bool.false_eq_true,↓reduceIte] at hcomb ⊢;omega
 
 let N_U (v:α):Finset α:=G.neighborFinset v∩U
 let P_v (v:α):Finset α:=(pivots G).filter (G.Adj v)
 let vb (v:α):ℕ:=((lowTri G).filter (G.Adj v)).card
 let vu (v:α):ℕ:=((N_U v).filter fun w=> w=x∨w=y).card
 let vep (v:α):ℤ:=if v=x∨v=y then 1 else 0
 let z183 (v:α):ℤ:=if ¬ (v=x∨v=y)∧1≤ vb v then 1 else 0
 let vj (v:α):ℕ:=(P_v v).card
 let vweak (v:α):ℤ:=
  if ¬ (v=x∨v=y)∧vb v=0∧vj v=1∧
   ∃ q'∈P_v v,(N_U v∩G.neighborFinset q').card=1 then 1 else 0
 let vaF (v:α):ℤ:=
  if v=x∨v=y then Int.ofNat ((N_U v).card - 1) else -Int.ofNat (vu v)
 let z182 (v:α):ℕ:=
  if (v=x∨v=y)∧vb v=1∧G.numTrianglesAtVertex v+1≤(coreNeighbors G v).card then 1 else 0
 let _:∀ a v,Decidable (isExcFor G a v):=fun _ _=> Classical.propDecidable _
 
 have z126 (q':α) (hq':q'∈pivots G) (v:α) (hvq':G.Adj v q'):
   1≤(N_U v∩G.neighborFinset q').card:=by
  have hqt2:=hE.ge_two q' (z128 hq')
  have hov:=ind_pivot_overlap_slots G hq' (z120 q' hq').1 (by omega)
  have h0:=congrArg (fun t=> t.1) hov;dsimp only at h0
  rw [ite_eq_right (by omega:G.numTrianglesAtVertex q' ≠ 1)] at h0
  by_contra! hlt
  have hv_in:v∈(G.neighborFinset q').filter fun w=> ((G.neighborFinset w∩U)∩G.neighborFinset q').card=0:=
   mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm,by change (N_U v∩G.neighborFinset q').card=0;omega⟩
  have hpos:0 < ((G.neighborFinset q').filter fun w=> ((G.neighborFinset w∩U)∩G.neighborFinset q').card=0).card:=
   card_pos.mpr ⟨v,hv_in⟩
  rw [h0] at hpos;split_ifs at hpos <;> exact Nat.lt_irrefl 0 hpos
 have z127 (q':α) (hq':q'∈pivots G) (v:α) (hvq':G.Adj v q') (ht3:G.numTrianglesAtVertex q'=3):
   (N_U v∩G.neighborFinset q').card=2:=by
  have hov:=ind_pivot_overlap_slots G hq' (z120 q' hq').1 (by omega)
  have h0:=congrArg (fun t=> t.1) hov;dsimp only at h0
  have h1:=congrArg (fun t=> t.2.1) hov;dsimp only at h1
  rw [ht3] at h0 h1;simp only [show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,↓reduceIte] at h0 h1
  have hle2:(N_U v∩G.neighborFinset q').card≤2:=by
   have hsub:N_U v∩G.neighborFinset q'⊆(G.neighborFinset q').erase v:=fun w hw=>
    mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,(mem_inter.mp hw).2⟩
   have:=card_le_card hsub
   rwa [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq').2] at this
  by_contra hne2
  have h01:(N_U v∩G.neighborFinset q').card=0∨(N_U v∩G.neighborFinset q').card=1:=by omega
  rcases h01 with hc0 | hc1
  ·have hpos:0 < ((G.neighborFinset q').filter fun w=> ((G.neighborFinset w∩U)∩G.neighborFinset q').card=0).card:=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm,hc0⟩⟩
   rw [h0] at hpos;exact Nat.not_lt_zero _ hpos
  ·have hpos:0 < ((G.neighborFinset q').filter fun w=> ((G.neighborFinset w∩U)∩G.neighborFinset q').card=1).card:=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm,hc1⟩⟩
   rw [h1] at hpos;exact Nat.not_lt_zero _ hpos
 have z125 (q':α) (hq':q'∈pivots G) (ht2:G.numTrianglesAtVertex q'=2):
   ((G.neighborFinset q').filter fun w=> (N_U w∩G.neighborFinset q').card=1).card=2:=by
  have hov:=ind_pivot_overlap_slots G hq' (z120 q' hq').1 (by omega)
  have h1:=congrArg (fun t=> t.2.1) hov;dsimp only at h1
  rw [ht2] at h1;simpa [N_U] using h1
 let vexc (v:α):ℤ:=
  if useExc=true then
   if v=x∨v=y then -Int.ofNat (z182 v)
   else if vb v=0∧vj v=0∧vu v=1∧(isExcFor G x v∨isExcFor G y v) then 1 else 0
  else 0
 let vc (v:α):ℤ:=if ¬ (v=x∨v=y)∧vu v=2 then 1 else 0
 
 have z140:∑ v∈U,vaF v=0:=by
  have z134 (w:α) (hw:w∈({x,y}:Finset α)):
    (N_U w).card - 1=((U \ {x,y}).filter (G.Adj w)).card:=by
   have hsub:(U \ {x,y}).filter (G.Adj w)=(N_U w).erase (if w=x then y else x):=by
    ext z;simp only [mem_filter,mem_sdiff,mem_insert,mem_singleton,not_or,mem_erase,N_U,
     mem_inter,G.mem_neighborFinset]
    rcases mem_insert.mp hw with rfl | hwy
    ·simp only [↓reduceIte]
     exact ⟨fun ⟨⟨hzU,_,hzy⟩,hxz⟩=> ⟨hzy,hxz,hzU⟩,
      fun ⟨hzy,hxz,hzU⟩=> ⟨⟨hzU,hxz.ne.symm,hzy⟩,hxz⟩⟩
    ·rw [mem_singleton.mp hwy];simp only [hxy.ne.symm,↓reduceIte]
     exact ⟨fun ⟨⟨hzU,hzx,_⟩,hyz⟩=> ⟨hzx,hyz,hzU⟩,
      fun ⟨hzx,hyz,hzU⟩=> ⟨⟨hzU,hzx,hyz.ne.symm⟩,hyz⟩⟩
   have z116:(if w=x then y else x)∈N_U w:=by
    rcases mem_insert.mp hw with rfl | hwy
    ·simp [N_U,hyU,hxy]
    ·rw [mem_singleton.mp hwy];simp [N_U,hxy.ne.symm,hxU,hxy.symm]
   rw [hsub,card_erase_of_mem z116]
  have z150:((N_U x).card - 1)+((N_U y).card - 1)=∑ v∈U \ {x,y},vu v:=by
   rw [z134 x (by simp),z134 y (by simp),card_filter,card_filter,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro v hv
   have z171:vu v=(if G.Adj x v then 1 else 0)+(if G.Adj y v then 1 else 0):=by
    have hf:(N_U v).filter (fun w=> w=x∨w=y)=
      (if G.Adj x v then {x} else ∅) ∪ (if G.Adj y v then {y} else ∅):=by
     ext w;simp only [mem_filter,N_U,mem_inter,G.mem_neighborFinset,mem_union]
     by_cases h1:G.Adj x v <;> by_cases h2:G.Adj y v
     ·simp only [h1,h2,↓reduceIte,mem_singleton]
      constructor
      ·exact fun ⟨_,h⟩=> h
      ·rintro (rfl | rfl)
       ·exact ⟨⟨h1.symm,hxU⟩,Or.inl rfl⟩
       ·exact ⟨⟨h2.symm,hyU⟩,Or.inr rfl⟩
     ·simp only [h1,h2,↓reduceIte,mem_singleton,notMem_empty,or_false]
      constructor
      ·exact fun ⟨⟨hvw,_⟩,h⟩=> h.resolve_right (fun e=> h2 (e ▸ hvw).symm)
      ·rintro rfl;exact ⟨⟨h1.symm,hxU⟩,Or.inl rfl⟩
     ·simp only [h1,h2,↓reduceIte,mem_singleton,notMem_empty,false_or]
      constructor
      ·exact fun ⟨⟨hvw,_⟩,h⟩=> h.resolve_left (fun e=> h1 (e ▸ hvw).symm)
      ·rintro rfl;exact ⟨⟨h2.symm,hyU⟩,Or.inr rfl⟩
     ·simp only [h1,h2,↓reduceIte,notMem_empty,or_false,iff_false,not_and]
      rintro ⟨hvw,_⟩ (rfl | rfl);exact h1 hvw.symm;exact h2 hvw.symm
    change ((N_U v).filter (fun w=> w=x∨w=y)).card=_
    rw [hf,card_union_of_disjoint]
    ·by_cases h1:G.Adj x v <;> by_cases h2:G.Adj y v <;> simp [h1,h2]
    ·by_cases h1:G.Adj x v <;> by_cases h2:G.Adj y v <;> simp [h1,h2,hxy.ne]
   exact z171.symm
  have z139:({x,y}:Finset α)⊆U:=by simp [insert_subset_iff,hxU,hyU]
  rw [← Finset.sum_sdiff z139]
  have h1:∑ v∈({x,y}:Finset α),vaF v=Int.ofNat (((N_U x).card - 1)+((N_U y).card - 1)):=by
   rw [Finset.sum_pair hxy.ne];simp [vaF]
  have h2:∑ v∈U \ {x,y},vaF v=-Int.ofNat (∑ v∈U \ {x,y},vu v):=by
   have:∀ v∈U \ {x,y},vaF v=-Int.ofNat (vu v):=fun v hv=> by
    have hnot:=(mem_sdiff.mp hv).2;simp only [mem_insert,mem_singleton,not_or] at hnot
    simp [vaF,hnot.1,hnot.2]
   rw [Finset.sum_congr rfl this,Finset.sum_neg_distrib]
   simp [Int.ofNat_eq_natCast]
  rw [h1,h2,z150];omega
 have z146:∑ v∈U,Int.ofNat (vj v)=Int.ofNat (3*p):=by
  have hnat:∑ v∈U,vj v=3*p:=by
   calc ∑ v∈U,((pivots G).filter (G.Adj v)).card
       =∑ v∈U,∑ q'∈pivots G,(if G.Adj v q' then 1 else 0):=
         Finset.sum_congr rfl fun _ _=> card_filter ..
     _=∑ q'∈pivots G,∑ v∈U,(if G.Adj v q' then 1 else 0):=Finset.sum_comm
     _=∑ q'∈pivots G,(G.neighborFinset q').card:=Finset.sum_congr rfl fun q' hq'=> by
         rw [← card_filter]
         congr 1;ext v;simp only [mem_filter,G.mem_neighborFinset]
         exact ⟨fun ⟨_,h⟩=> h.symm,fun h=> ⟨(z120 q' hq').1 ((G.mem_neighborFinset ..).mpr h),h.symm⟩⟩
     _=∑ _q'∈pivots G,3:=Finset.sum_congr rfl fun q' hq'=> (z120 q' hq').2
     _=3*p:=by rw [Finset.sum_const,smul_eq_mul,z121,mul_comm]
  rw [← hnat];simp [Int.ofNat_eq_natCast]
 have z151:∑ v∈U,vweak v≤ if has2 then 2 else 0:=by
  have hnat:(U.filter fun v=> vweak v=1).card≤ if has2 then 2 else 0:=by
   by_cases h2:∃ q₂∈pivots G,G.numTrianglesAtVertex q₂=2
   ·obtain ⟨q₂,hq₂,htq₂⟩:=h2
    have hhas2:has2=true:=by
     simp only [has2,List.contains_eq_mem,decide_eq_true_eq]
     exact hpiv_list.2.2 2 (mem_image.mpr ⟨q₂,hq₂,htq₂⟩)
    rw [ite_eq_left hhas2]
    have hsub:(U.filter fun v=> vweak v=1)⊆
      (G.neighborFinset q₂).filter fun v=> (N_U v∩G.neighborFinset q₂).card=1:=by
     intro v hv
     obtain ⟨hvU,hvw⟩:=mem_filter.mp hv
     have hcond:¬ (v=x∨v=y)∧vb v=0∧vj v=1∧
       ∃ q'∈P_v v,(N_U v∩G.neighborFinset q').card=1:=by
      by_contra hc;simp only [vweak,ite_eq_right hc] at hvw;omega
     obtain ⟨_,_,_,q',hq'Pv,hov1⟩:=hcond
     have hq'P:=(mem_filter.mp hq'Pv).1;have hvq':=(mem_filter.mp hq'Pv).2
     have hqq2:q'=q₂:=by
      rcases z122 q' hq'P with ht2 | ht3
      ·exact hE.inj_counts (z128 hq'P) (z128 hq₂) (ht2.trans htq₂.symm)
      ·have:=z127 q' hq'P v hvq' ht3;omega
     subst q'
     exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm,hov1⟩
    exact (card_le_card hsub).trans (z125 q₂ hq₂ htq₂).le
   ·push Not at h2
    have hno2:has2=false:=by
     by_contra h
     have hmem:2∈s.pivots:=by simpa [has2] using h
     obtain ⟨q₂,hq₂,htq₂⟩:=mem_image.mp (hpiv_list.2.1 2 hmem)
     exact h2 q₂ hq₂ htq₂
    rw [ite_eq_right (by simp [hno2])]
    apply Nat.le_of_eq;apply card_eq_zero.mpr;rw [filter_eq_empty_iff];intro v _ hvw
    have hcond:¬ (v=x∨v=y)∧vb v=0∧vj v=1∧
      ∃ q'∈P_v v,(N_U v∩G.neighborFinset q').card=1:=by
     by_contra hc;simp only [vweak,ite_eq_right hc] at hvw;omega
    obtain ⟨_,_,_,q',hq'Pv,hov1⟩:=hcond
    have hq'P:=(mem_filter.mp hq'Pv).1;have hvq':=(mem_filter.mp hq'Pv).2
    have ht3:G.numTrianglesAtVertex q'=3:=(z122 q' hq'P).resolve_left (h2 q' hq'P)
    have:=z127 q' hq'P v hvq' ht3;omega
  have z143:∑ v∈U,vweak v=Int.ofNat (U.filter fun v=> vweak v=1).card:=by
   rw [card_filter];simp only [Int.ofNat_eq_natCast,Nat.cast_sum]
   apply Finset.sum_congr rfl;intro v _
   have hv:vweak v=0∨vweak v=1:=by
    simp only [vweak];split_ifs <;> simp
   rcases hv with hv | hv <;> simp [hv]
  rw [z143]
  by_cases h:has2=true <;> simp [h] at hnat ⊢ <;> omega
 have z142:∑ v∈U,vep v=2:=by
  have hsub:({x,y}:Finset α)⊆U:=by simp [insert_subset_iff,hxU,hyU]
  rw [← Finset.sum_sdiff hsub,Finset.sum_pair hxy.ne]
  have h0:∑ v∈U \ {x,y},vep v=0:=Finset.sum_eq_zero fun v hv=> by
   have:=(mem_sdiff.mp hv).2;simp only [mem_insert,mem_singleton,not_or] at this
   simp [vep,this.1,this.2]
  rw [h0];simp [vep]
 have z145:(if s.many then (1:ℤ) else 0)≤∑ v∈U,z183 v:=by
  by_cases hm:s.many=true
  ·rw [ite_eq_left hm]
   obtain ⟨he₂L,_,hx₂U,hy₂U,he₂x,he₂y,_,_,hnot⟩:=z83 hm
   have hex_z:∃ z∈U,z183 z=1:=by
    rcases hnot with hnx | hny
    ·simp only [mem_insert,mem_singleton,not_or] at hnx
     refine ⟨x₂,hx₂U,ite_eq_left ⟨not_or.mpr hnx,card_pos.mpr ⟨e₂,mem_filter.mpr ⟨he₂L,he₂x.symm⟩⟩⟩⟩
    ·simp only [mem_insert,mem_singleton,not_or] at hny
     refine ⟨y₂,hy₂U,ite_eq_left ⟨not_or.mpr hny,card_pos.mpr ⟨e₂,mem_filter.mpr ⟨he₂L,he₂y.symm⟩⟩⟩⟩
   obtain ⟨z,hzU,hzv⟩:=hex_z
   have hnn:∀ v∈U,(0:ℤ)≤ z183 v:=fun v _=> by dsimp [z183];split_ifs <;> omega
   calc (1:ℤ)=z183 z:=hzv.symm
     _≤∑ v∈U,z183 v:=Finset.single_le_sum hnn hzU
  ·rw [ite_eq_right hm]
   exact Finset.sum_nonneg fun v _=> by dsimp [z183];split_ifs <;> omega
 have z144:∑ v∈U,vexc v≤0:=by
  by_cases hu:useExc=true
  ·have z131:coreNeighbors G x∩coreNeighbors G y=∅:=by
    have hq0:s.q=0:=by simp [useExc] at hu;exact hu.1
    rw [hq0] at hq
    exact card_eq_zero.mp (by omega)
   have z96:s.low=false:=by simp [useExc] at hu;exact hu.2
   have z111:¬ (G.numTrianglesAtVertex x=2∧((lowTri G).filter (G.Adj x)).card=1):=fun h=> by
    rw [hlow] at z96;exact Bool.noConfusion ((decide_eq_true (Or.inl h)).symm.trans z96)
   have z112:¬ (G.numTrianglesAtVertex y=2∧((lowTri G).filter (G.Adj y)).card=1):=fun h=> by
    rw [hlow] at z96;exact Bool.noConfusion ((decide_eq_true (Or.inr h)).symm.trans z96)
   let Ex:=(U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧isExcFor G x v
   let Ey:=(U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧isExcFor G y v
   have z12:Ex.card≤ z182 x:=by
    have h:=ear_q0_exc_endpoint G hE hx hy hxy z131 z111 (S:=Ex) (fun v hv=> by
     obtain ⟨hvs,_,_,_,hev⟩:=mem_filter.mp hv
     have hvU:=(mem_sdiff.mp hvs).1
     have hne:=(mem_sdiff.mp hvs).2;simp only [mem_insert,mem_singleton,not_or] at hne
     exact ⟨(mem_sdiff.mp hvU).1,hne.1,hne.2,hev⟩)
    simpa [z182,vb] using h
   have z13:Ey.card≤ z182 y:=by
    have h:=ear_q0_exc_endpoint G hE hy hx hxy.symm (by rw [Finset.inter_comm];exact z131) z112 (S:=Ey) (fun v hv=> by
     obtain ⟨hvs,_,_,_,hev⟩:=mem_filter.mp hv
     have hvU:=(mem_sdiff.mp hvs).1
     have hne:=(mem_sdiff.mp hvs).2;simp only [mem_insert,mem_singleton,not_or] at hne
     exact ⟨(mem_sdiff.mp hvU).1,hne.2,hne.1,hev⟩)
    simpa [z182,vb] using h
   have z139:({x,y}:Finset α)⊆U:=by simp [insert_subset_iff,hxU,hyU]
   rw [← Finset.sum_sdiff z139,Finset.sum_pair hxy.ne]
   have z130:∑ v∈U \ {x,y},vexc v=
     Int.ofNat ((U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧
      (isExcFor G x v∨isExcFor G y v)).card:=by
    rw [card_filter];simp only [Int.ofNat_eq_natCast,Nat.cast_sum]
    apply Finset.sum_congr rfl;intro v hv
    have hne:=(mem_sdiff.mp hv).2;simp only [mem_insert,mem_singleton,not_or] at hne
    simp [vexc,hu,hne.1,hne.2]
   have z138:((U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧
     (isExcFor G x v∨isExcFor G y v))⊆Ex ∪ Ey:=by
    intro v hv
    obtain ⟨hvs,h1,h2,h3,h4 | h4⟩:=mem_filter.mp hv
    ·exact mem_union_left _ (mem_filter.mpr ⟨hvs,h1,h2,h3,h4⟩)
    ·exact mem_union_right _ (mem_filter.mpr ⟨hvs,h1,h2,h3,h4⟩)
   have z48:((U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧
     (isExcFor G x v∨isExcFor G y v)).card≤ z182 x+z182 y:=
    (card_le_card z138).trans ((card_union_le Ex Ey).trans (Nat.add_le_add z12 z13))
   rw [z130]
   simp only [vexc,hu,↓reduceIte,true_or,or_true]
   have z47:Int.ofNat ((U \ {x,y}).filter fun v=> vb v=0∧vj v=0∧vu v=1∧
     (isExcFor G x v∨isExcFor G y v)).card≤ Int.ofNat (z182 x+z182 y):=Int.ofNat_le.mpr z48
   simp only [Int.ofNat_eq_natCast,Nat.cast_add] at z47 ⊢;omega
  ·have h0:∑ v∈U,vexc v=0:=Finset.sum_eq_zero fun v _=> by simp [vexc,hu]
   rw [h0]
 have z141:s.q≤2→∑ v∈U,vc v≤ Int.ofNat s.q:=by
  intro hq2
  have z133:(coreNeighbors G x∩coreNeighbors G y).card=s.q:=by omega
  have hsub:(U.filter fun v=> ¬ (v=x∨v=y)∧vu v=2)⊆
    coreNeighbors G x∩coreNeighbors G y:=by
   intro v hv
   obtain ⟨hvU,_,hvu2⟩:=mem_filter.mp hv
   have hsub2:((N_U v).filter fun w=> w=x∨w=y)⊆{x,y}:=fun w hw=> by
    rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
   have heq2:((N_U v).filter fun w=> w=x∨w=y)={x,y}:=
    eq_of_subset_of_card_le hsub2 (by rw [card_pair hxy.ne];exact hvu2.ge)
   have hvx:G.Adj v x:=by
    have hxm:x∈(N_U v).filter fun w=> w=x∨w=y:=heq2.symm ▸ (by simp)
    exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hxm).1).1
   have hvy:G.Adj v y:=by
    have hym:y∈(N_U v).filter fun w=> w=x∨w=y:=heq2.symm ▸ (by simp)
    exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hym).1).1
   exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hvU).1,hvx.symm⟩,
    mem_filter.mpr ⟨(mem_sdiff.mp hvU).1,hvy.symm⟩⟩
  have z45:(U.filter fun v=> ¬ (v=x∨v=y)∧vu v=2).card≤ s.q:=
   (card_le_card hsub).trans z133.le
  have z143:∑ v∈U,vc v=Int.ofNat (U.filter fun v=> ¬ (v=x∨v=y)∧vu v=2).card:=by
   rw [card_filter];simp only [Int.ofNat_eq_natCast,Nat.cast_sum]
   apply Finset.sum_congr rfl;intro v _;dsimp only [vc];split_ifs <;> simp
  rw [z143];exact Int.ofNat_le.mpr z45
 
 have z86:∑ v∈U,earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
   (vep v) (z183 v) (vexc v) (vc v)≤ earChargeSum cert.prices s.goal:=by
  have hdot:earChargeSum cert.prices s.goal=
    cert.prices.getD 0 0*0+cert.prices.getD 1 0*Int.ofNat (3*p)+
    cert.prices.getD 2 0*(if has2 then 2 else 0)+cert.prices.getD 3 0*2+
    cert.prices.getD 4 0*(if s.many then 1 else 0)+cert.prices.getD 5 0*0+
    cert.prices.getD 6 0*(if s.q≤2 then Int.ofNat s.q else 0):=by
   unfold earChargeSum EarSpec.goal
   simp only [List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,p,has2]
   ring
  rw [hdot]
  simp only [earFlowVal,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [z140,z146,z142]
  have ht2:cert.prices.getD 2 0*∑ v∈U,vweak v≤ cert.prices.getD 2 0*(if has2 then 2 else 0):=
   mul_le_mul_of_nonneg_left z151 hp2_nn
  have ht4:cert.prices.getD 4 0*∑ v∈U,z183 v≤ cert.prices.getD 4 0*(if s.many then 1 else 0):=
   mul_le_mul_of_nonpos_left z145 hp4_np
  have ht5:cert.prices.getD 5 0*∑ v∈U,vexc v≤ cert.prices.getD 5 0*0:=by
   have hp5_u:(if useExc=true then decide (0≤ cert.prices.getD 5 0) else cert.prices.getD 5 0==0)=true:=hp5_sign
   by_cases hu:useExc=true
   ·rw [ite_eq_left hu,decide_eq_true_eq] at hp5_u
    exact mul_le_mul_of_nonneg_left z144 hp5_u
   ·rw [ite_eq_right hu,beq_iff_eq] at hp5_u
    rw [hp5_u];simp
  have ht6:cert.prices.getD 6 0*∑ v∈U,vc v≤
    cert.prices.getD 6 0*(if s.q≤2 then Int.ofNat s.q else 0):=by
   have hp6_u:(if s.q≤2 then decide (0≤ cert.prices.getD 6 0) else cert.prices.getD 6 0==0)=true:=hp6_sign
   by_cases hq2:s.q≤2
   ·rw [ite_eq_left hq2] at hp6_u;rw [decide_eq_true_eq] at hp6_u
    rw [ite_eq_left hq2];exact mul_le_mul_of_nonneg_left (z141 hq2) hp6_u
   ·rw [ite_eq_right hq2] at hp6_u;rw [beq_iff_eq] at hp6_u
    rw [ite_eq_right hq2,hp6_u];simp
  linarith
 
 obtain ⟨vs,hvs_nd,hvs_set,hvs_f2⟩:=expectedRanks_matching
  (hE.inj_counts.mono fun v hv=> (mem_sdiff.mp hv).1) z30
  (fun v hv=> hE.ge_two v (mem_sdiff.mp hv).1)
  (fun v hv hmem=> by
   obtain ⟨q',hq'P,hq't⟩:=mem_image.mp (hpiv_list.2.1 _ hmem)
   exact (mem_sdiff.mp hv).2 ((hE.inj_counts (mem_sdiff.mp hv).1 (z128 hq'P) hq't.symm) ▸ hq'P))
 rw [← hranks_eq,List.forall₂_map_left_iff] at hvs_f2
 
 
 have z62 (v:α) (hvU:v∈U) (hb1:1≤ vb v)
   (hcond:1≤ vj v∨2≤ vb v):
   chooseF (n - 1) s.r≤ z4 v:=by
  have hsub:(U.erase v).powersetCard s.r⊆draws.filter (fun D=> z3 v D):=by
   intro D hD
   obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hD
   have hDU:D⊆U:=hDsub.trans (erase_subset ..)
   have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
   refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
   
   by_cases hvx_sw:v=x∧y∈D
   ·rcases hvx_sw with ⟨hvx,hyD⟩;rw [hvx] at hvD ⊢;simp [z3,hvD,hyD,z70 D hDU (Or.inr hyD)]
   by_cases hvy_sw:v=y∧x∈D
   ·rcases hvy_sw with ⟨hvy,hxD⟩;rw [hvy] at hvD ⊢;simp [z3,hxy.ne.symm,hvD,hxD,z70 D hDU (Or.inl hxD)]
   
   have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
    ⟨hvD,fun h=> hvy_sw ⟨h.1,h.2.1⟩,fun h=> hvx_sw ⟨h.1,h.2.1⟩⟩
   have z78:∀ e∈(lowTri G).filter (G.Adj v),e∉z5 D:=fun e he=> by
    obtain ⟨heL,hve⟩:=mem_filter.mp he
    exact z79 D hDU hvU hvD heL hve fun heq hxyD=> by
     subst e
     have hvxy:v∈({x,y}:Finset α):=hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
     simp only [mem_insert,mem_singleton] at hvxy
     rcases hvxy with rfl | rfl
     ·exact hxyD.elim hvD (fun hyD=> hvx_sw ⟨rfl,hyD⟩)
     ·exact hxyD.elim (fun hxD=> hvy_sw ⟨rfl,hxD⟩) hvD
   have hkept:v∈kept G (z5 D):=by
    rcases hcond with hj1 | hb2
    ·obtain ⟨e,he⟩:=card_pos.mp (show 0 < vb v by omega)
     obtain ⟨q',hq'Pv⟩:=card_pos.mp (show 0 < vj v by omega)
     have heL:=(mem_filter.mp he).1;have hve:=(mem_filter.mp he).2
     have hq'P:=(mem_filter.mp hq'Pv).1;have hvq':=(mem_filter.mp hq'Pv).2
     have heq':e ≠ q':=fun h=> ((mem_lowTri G).mp heL).1 (h ▸ z128 hq'P)
     by_cases hq_in:q'∈z5 D
     ·have h2D:=(z124 D hDU q' hq'P).mp hq_in
      have hv_nb:v∈G.neighborFinset q':=(G.mem_neighborFinset ..).mpr hvq'.symm
      have z119:0 < (N_U v∩G.neighborFinset q').card:=z126 q' hq'P v hvq'
      obtain ⟨w,hw⟩:=card_pos.mp z119
      have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1
      have hq'w:=(G.mem_neighborFinset ..).mp (mem_inter.mp hw).2
      have hwD:w∈D:=by
       by_contra hwD
       have hsub1:G.neighborFinset q'∩D⊆(G.neighborFinset q').erase v \ {w}:=fun z hz=> by
        obtain ⟨hzq,hzD⟩:=mem_inter.mp hz
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzq⟩,
         by simp [show z ≠ w from fun h=> hwD (h ▸ hzD)]⟩
       have hle1:=card_le_card hsub1
       rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw.ne.symm,(G.mem_neighborFinset ..).mpr hq'w⟩)),
        card_erase_of_mem hv_nb,(z120 q' hq'P).2,card_singleton] at hle1
       omega
      have hew:e ≠ w:=fun h=> ((mem_lowTri G).mp heL).1
       (h ▸ (mem_sdiff.mp ((z120 q' hq'P).1 (mem_inter.mp hw).2)).1)
      exact z181 hv_in hve hvw hew (z78 e he) (z10 D hDU hwD)
     ·exact z181 hv_in hve hvq' heq' (z78 e he) hq_in
    ·obtain ⟨e',he',e'',he'',hne⟩:=one_lt_card.mp (show 1 < vb v by omega)
     exact z181 hv_in (mem_filter.mp he').2 (mem_filter.mp he'').2 hne
      (z78 e' he') (z78 e'' he'')
   by_cases hvx:v=x
   ·rw [hvx] at hkept ⊢;simp only [z3,↓reduceIte];exact Or.inl hkept
   ·by_cases hvy:v=y
    ·rw [hvy] at hkept ⊢;simp only [z3,ite_eq_right hxy.ne.symm,↓reduceIte];exact Or.inl hkept
    ·simp [z3,hvx,hvy,hkept]
  have hle:=card_le_card hsub
  rwa [card_powersetCard,card_erase_of_mem hvU,z30,← chooseF_eq] at hle
 
 have z167 (rk:Rank) (v:α) (hrk_mem:rk∈cert.ranks) (hvU:v∈U)
   (hrk_le:rk.number≤ G.numTrianglesAtVertex v)
   (hrk_pin:rk.number=2→(2:ℕ)∈U.image G.numTrianglesAtVertex→ G.numTrianglesAtVertex v=2):
   rk.bound≤ Int.ofNat (z4 v)+
    earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
     (vep v) (z183 v) (vexc v) (vc v):=by
  have hvC:v∈core G:=(mem_sdiff.mp hvU).1
  have hvNP:v∉pivots G:=(mem_sdiff.mp hvU).2
  set k:=(N_U v).card
  set j:=vj v
  set d:=(coreNeighbors G v).card
  set u:=vu v
  have hkv:(N_U v).card=k:=rfl
  have hjv:vj v=j:=rfl
  have huv:vu v=u:=rfl
  have z54:core G=U ∪ pivots G:=(sdiff_union_of_subset z128).symm
  have hd_eq:d=k+j:=by
   have hpart:coreNeighbors G v=N_U v ∪ P_v v:=by
    ext w;simp only [coreNeighbors,N_U,P_v,mem_union,mem_filter,mem_inter,G.mem_neighborFinset]
    rw [z54];simp only [mem_union]
    constructor
    ·rintro ⟨h1 | h1,h2⟩
     ·exact Or.inl ⟨h2,h1⟩
     ·exact Or.inr ⟨h1,h2⟩
    ·rintro (⟨h2,h1⟩ | ⟨h1,h2⟩)
     ·exact ⟨Or.inl h1,h2⟩
     ·exact ⟨Or.inr h1,h2⟩
   have hdisj:Disjoint (N_U v) (P_v v):=Finset.disjoint_left.mpr fun w h1 h2=>
    (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_filter.mp h2).1
   rw [show d=(coreNeighbors G v).card from rfl,hpart,card_union_of_disjoint hdisj]
  have z89:j≤ p:=(card_le_card (filter_subset ..)).trans z121.le
  have hk_le:k≤ n - 1:=by
   have hsub:N_U v⊆U.erase v:=fun w hw=>
    mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm,(mem_inter.mp hw).2⟩
   have:=card_le_card hsub;rwa [card_erase_of_mem hvU,z30] at this
  have z65:d≤ m - 1:=by
   have hsub:coreNeighbors G v⊆(core G).erase v:=fun w hw=>
    mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
   have:=card_le_card hsub;rwa [card_erase_of_mem hvC,z98] at this
  
  have z155:=earCore_counts_and_ears G hE hvC
  have z52:(coreTri G v).card≤ chooseF k 2+2*j:=by
   have hpart:(coreTri G v).card=((coreTri G v).filter fun t=> t⊆U).card+
     ((coreTri G v).filter fun t=> ¬ (t⊆U)).card:=
    (card_filter_add_card_filter_not ..).symm
   have z31:((coreTri G v).filter fun t=> t⊆U).card≤ chooseF k 2:=by
    rw [chooseF_eq]
    refine triangle_family_le_choose G (fun t ht=> (mem_filter.mp (mem_filter.mp ht).1).1) ?_
    intro t ht w hw
    obtain ⟨hct,hsubU⟩:=mem_filter.mp ht
    obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp (mem_filter.mp hct).1
    exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hcl.isClique hvt (mem_of_mem_erase hw)
     (ne_of_mem_erase hw).symm),hsubU (mem_of_mem_erase hw)⟩
   have z29:((coreTri G v).filter fun t=> ¬ (t⊆U)).card≤2*j:=by
    have hcov:((coreTri G v).filter fun t=> ¬ (t⊆U))⊆
      (P_v v).biUnion fun q'=> (coreTri G v).filter fun t=> q'∈t:=by
     intro t ht
     obtain ⟨hct,hnotU⟩:=mem_filter.mp ht
     obtain ⟨ht_th,hsubC⟩:=mem_filter.mp hct
     rw [subset_iff] at hnotU;push Not at hnotU
     obtain ⟨q',hq't,hq'nU⟩:=hnotU
     have hq'P:q'∈pivots G:=by
      by_contra hnp;exact hq'nU (mem_sdiff.mpr ⟨hsubC hq't,hnp⟩)
     obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp ht_th
     have hvq':G.Adj v q':=hcl.isClique hvt hq't (fun h=> hvNP (h ▸ hq'P))
     exact mem_biUnion.mpr ⟨q',mem_filter.mpr ⟨hq'P,hvq'⟩,mem_filter.mpr ⟨hct,hq't⟩⟩
    have hper (q':α) (hq':q'∈P_v v):
      ((coreTri G v).filter fun t=> q'∈t).card≤(N_U v∩G.neighborFinset q').card:=by
     have hvq':=(mem_filter.mp hq').2
     have hq'P:=(mem_filter.mp hq').1
     have hex:∀ t∈(coreTri G v).filter (fun t=> q'∈t),
       ∃ w∈N_U v∩G.neighborFinset q',t={v,q',w}:=by
      intro t ht
      obtain ⟨hct,hq't⟩:=mem_filter.mp ht
      obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp (mem_filter.mp hct).1
      have hq'er:q'∈t.erase v:=mem_erase.mpr ⟨hvq'.ne.symm,hq't⟩
      have h1:((t.erase v).erase q').card=1:=by
       rw [card_erase_of_mem hq'er,card_erase_of_mem hvt,hcl.card_eq]
      obtain ⟨w,hw_eq⟩:=card_eq_one.mp h1
      have hwm:w∈(t.erase v).erase q':=hw_eq.symm ▸ mem_singleton_self _
      have hwq':w ≠ q':=ne_of_mem_erase hwm
      have hwv:w ≠ v:=ne_of_mem_erase (mem_of_mem_erase hwm)
      have hwt:w∈t:=mem_of_mem_erase (mem_of_mem_erase hwm)
      have hvw:G.Adj v w:=hcl.isClique hvt hwt hwv.symm
      have hq'w:G.Adj q' w:=hcl.isClique hq't hwt hwq'.symm
      exact ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw,
       (z120 q' hq'P).1 ((G.mem_neighborFinset ..).mpr hq'w)⟩,
       (G.mem_neighborFinset ..).mpr hq'w⟩,by rw [← insert_erase hvt,← insert_erase hq'er,hw_eq]⟩
     choose! f hf hfeq using hex
     apply card_le_card_of_injOn f (fun t ht=> hf t ht)
     intro t₁ ht₁ t₂ ht₂ heq;rw [hfeq t₁ ht₁,hfeq t₂ ht₂,heq]
    calc ((coreTri G v).filter fun t=> ¬ (t⊆U)).card
        ≤((P_v v).biUnion fun q'=> (coreTri G v).filter fun t=> q'∈t).card:=card_le_card hcov
      _≤∑ q'∈P_v v,((coreTri G v).filter fun t=> q'∈t).card:=card_biUnion_le
      _≤∑ q'∈P_v v,(N_U v∩G.neighborFinset q').card:=Finset.sum_le_sum hper
      _≤∑ _q'∈P_v v,2:=Finset.sum_le_sum fun q' hq'=> by
          have hq'P:=(mem_filter.mp hq').1;have hvq':=(mem_filter.mp hq').2
          have hsub:N_U v∩G.neighborFinset q'⊆(G.neighborFinset q').erase v:=fun w hw=>
            mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
              (mem_inter.mp hw).2⟩
          have:=card_le_card hsub
          rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2] at this
          exact this
      _=2*j:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
   omega
  
  have z53:j=1→∀ q'∈P_v v,(N_U v∩G.neighborFinset q').card=1→
    (coreTri G v).card≤ chooseF k 2+1:=by
   intro hj1 q' hq'Pv hov1
   have hPq':P_v v={q'}:=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq'Pv) (by rw [card_singleton];exact hj1.le)).symm
   have hpart:(coreTri G v).card=((coreTri G v).filter fun t=> t⊆U).card+
     ((coreTri G v).filter fun t=> ¬ (t⊆U)).card:=
    (card_filter_add_card_filter_not ..).symm
   have z31:((coreTri G v).filter fun t=> t⊆U).card≤ chooseF k 2:=by
    rw [chooseF_eq]
    refine triangle_family_le_choose G (fun t ht=> (mem_filter.mp (mem_filter.mp ht).1).1) ?_
    intro t ht w hw
    obtain ⟨hct,hsubU⟩:=mem_filter.mp ht
    obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp (mem_filter.mp hct).1
    exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hcl.isClique hvt (mem_of_mem_erase hw)
     (ne_of_mem_erase hw).symm),hsubU (mem_of_mem_erase hw)⟩
   have z29:((coreTri G v).filter fun t=> ¬ (t⊆U)).card≤1:=by
    have hsub:((coreTri G v).filter fun t=> ¬ (t⊆U))⊆(coreTri G v).filter fun t=> q'∈t:=by
     intro t ht
     obtain ⟨hct,hnotU⟩:=mem_filter.mp ht
     obtain ⟨ht_th,hsubC⟩:=mem_filter.mp hct
     rw [subset_iff] at hnotU;push Not at hnotU
     obtain ⟨q'',hq''t,hq''nU⟩:=hnotU
     have hq''P:q''∈pivots G:=by by_contra hnp;exact hq''nU (mem_sdiff.mpr ⟨hsubC hq''t,hnp⟩)
     obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp ht_th
     have hq''_mem:q''∈P_v v:=mem_filter.mpr ⟨hq''P,hcl.isClique hvt hq''t (fun h=> hvNP (h ▸ hq''P))⟩
     rw [hPq',mem_singleton] at hq''_mem;subst q''
     exact mem_filter.mpr ⟨hct,hq''t⟩
    have hvq':=(mem_filter.mp hq'Pv).2;have hq'P:=(mem_filter.mp hq'Pv).1
    have hex:∀ t∈(coreTri G v).filter (fun t=> q'∈t),
      ∃ w∈N_U v∩G.neighborFinset q',t={v,q',w}:=by
     intro t ht
     obtain ⟨hct,hq't⟩:=mem_filter.mp ht
     obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp (mem_filter.mp hct).1
     have hq'er:q'∈t.erase v:=mem_erase.mpr ⟨hvq'.ne.symm,hq't⟩
     have h1:((t.erase v).erase q').card=1:=by
      rw [card_erase_of_mem hq'er,card_erase_of_mem hvt,hcl.card_eq]
     obtain ⟨w,hw_eq⟩:=card_eq_one.mp h1
     have hwm:w∈(t.erase v).erase q':=hw_eq.symm ▸ mem_singleton_self _
     have hwq':w ≠ q':=ne_of_mem_erase hwm
     have hwv:w ≠ v:=ne_of_mem_erase (mem_of_mem_erase hwm)
     have hwt:w∈t:=mem_of_mem_erase (mem_of_mem_erase hwm)
     have hvw:G.Adj v w:=hcl.isClique hvt hwt hwv.symm
     have hq'w:G.Adj q' w:=hcl.isClique hq't hwt hwq'.symm
     exact ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw,
      (z120 q' hq'P).1 ((G.mem_neighborFinset ..).mpr hq'w)⟩,
      (G.mem_neighborFinset ..).mpr hq'w⟩,by rw [← insert_erase hvt,← insert_erase hq'er,hw_eq]⟩
    choose! f hf hfeq using hex
    have hle:=card_le_card_of_injOn f (fun t ht=> hf t ht) (fun t₁ ht₁ t₂ ht₂ heq=> by
     rw [hfeq t₁ ht₁,hfeq t₂ ht₂,heq])
    exact (card_le_card hsub).trans (hle.trans hov1.le)
   omega
  
  have apply_opt' (cap:ℕ) (isEp:Bool) (val:ℤ)
    (hopt:checkEarOpt cert.ranks s.low cap isEp val=true)
    (hcap:rk.number≤ cap)
    (hlow_ok:s.low=true→ rk.number=2→ isEp=true):
    rk.bound≤ val:=by
   unfold checkEarOpt at hopt
   have h2:=List.all_eq_true.mp hopt rk hrk_mem
   have hd1:decide (rk.number≤ cap)=true:=decide_eq_true hcap
   have hd2:(!s.low || rk.number !=2 || isEp)=true:=by
    by_cases hlt:s.low=true
    ·by_cases hr2:rk.number=2
     ·simp [hlt,hr2,hlow_ok hlt hr2]
     ·simp [hlt,hr2]
    ·simp [Bool.eq_false_iff.mpr hlt]
   rw [hd1,hd2] at h2
   simpa using h2
  
  have z97:s.low=true→ rk.number=2→ v=x∨v=y:=by
   intro hlt hr2
   have z8:(2:ℕ)∈U.image G.numTrianglesAtVertex:=by
    rw [hlow] at hlt
    rcases of_decide_eq_true hlt with ⟨htx,_⟩ | ⟨hty,_⟩
    ·exact mem_image.mpr ⟨x,hxU,htx⟩
    ·exact mem_image.mpr ⟨y,hyU,hty⟩
   have htv2:G.numTrianglesAtVertex v=2:=hrk_pin hr2 z8
   rw [hlow] at hlt
   rcases of_decide_eq_true hlt with ⟨htx,_⟩ | ⟨hty,_⟩
   ·exact Or.inl (hE.inj_counts hvC hx (htv2.trans htx.symm))
   ·exact Or.inr (hE.inj_counts hvC hy (htv2.trans hty.symm))
  
  by_cases hvep:v=x∨v=y
  ·
   have z166:vep v=1:=ite_eq_left hvep
   have z170:z183 v=0:=ite_eq_right fun h=> h.1 hvep
   have z172:vweak v=0:=ite_eq_right fun h=> h.1 hvep
   have z165:vc v=0:=ite_eq_right fun h=> h.1 hvep
   have z164:vaF v=Int.ofNat (k - 1):=ite_eq_left hvep
   have z36:1≤ vb v:=by
    rcases hvep with rfl | rfl
    ·exact card_pos.mpr ⟨e₁,mem_filter.mpr ⟨he₁,he₁x.symm⟩⟩
    ·exact card_pos.mpr ⟨e₁,mem_filter.mpr ⟨he₁,he₁y.symm⟩⟩
   have z91:1≤ k:=by
    rcases hvep with rfl | rfl
    ·exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy,hyU⟩⟩
    ·exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy.symm,hxU⟩⟩
   have z63:2≤ d:=by
    have hdeg:G.degree v=d+vb v:=by
     rw [← card_neighborFinset_eq_degree,← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
      hE.ext_eq_ears v hvC]
     have z88:G.neighborFinset v∩core G=coreNeighbors G v:=by
      ext w;simp [coreNeighbors,and_comm]
     rw [z88];change vb v+d=d+vb v;omega
    have hdeg3:=(mem_core G).mp hvC
    have hba:vb v≤ d:=z155.2
    omega
   
   have z80:s.q ≠ 3→ G.numTrianglesAtVertex v≤ chooseF (d - 1) 2+s.q+vb v:=by
    intro hq3
    have hq_eq:(coreNeighbors G x∩coreNeighbors G y).card=s.q:=by omega
    have ht_v:G.numTrianglesAtVertex v=(coreTri G v).card+vb v:=z155.1
    rcases hvep with hvx | hvy
    ·have h1:=ear_endpoint_cap G (mem_filter.mpr ⟨hy,hxy⟩)
     rw [hq_eq,← chooseF_eq] at h1
     have h1':(coreTri G v).card≤ chooseF ((coreNeighbors G v).card - 1) 2+s.q:=hvx.symm ▸ h1
     change (coreTri G v).card≤ chooseF (d - 1) 2+s.q at h1'
     omega
    ·have h1:=ear_endpoint_cap G (mem_filter.mpr ⟨hx,hxy.symm⟩)
     rw [inter_comm,hq_eq,← chooseF_eq] at h1
     have h1':(coreTri G v).card≤ chooseF ((coreNeighbors G v).card - 1) 2+s.q:=hvy.symm ▸ h1
     change (coreTri G v).card≤ chooseF (d - 1) 2+s.q at h1'
     omega
   
   have z35:vb v=1∨(s.many=true∧2≤ vb v∧vb v≤ d):=by
    by_cases hb1:vb v=1
    ·exact Or.inl hb1
    ·have hb2:2≤ vb v:=by omega
     have hm:s.many=true:=hmany.mpr (hb2.trans (card_le_card (filter_subset ..)))
     exact Or.inr ⟨hm,hb2,z155.2⟩
   
   have z59 (bRep:ℕ) (hb_match:(bRep=1∧vb v=1)∨(bRep=d∧2≤ vb v)):
     (if 0 < j∨2≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1)≤ z4 v:=by
    by_cases hfull:0 < j∨2≤ bRep
    ·rw [ite_eq_left hfull]
     refine z62 v hvU z36 ?_
     rcases hfull with hj | hb2
     ·exact Or.inl hj
     ·rcases hb_match with ⟨rfl,_⟩ | ⟨_,h2⟩
      ·omega
      ·exact Or.inr h2
    ·rw [ite_eq_right hfull]
     have hj0:j=0:=by omega
     have hdk:d=k:=by omega
     rw [hdk]
     unfold covF
     simp only [show ¬ (2≤(1:ℕ)) by decide,↓reduceIte]
     
     have z85:((U.erase v).powersetCard s.r).filter (fun D=> ¬ z3 v D)⊆
       ((U.erase v).powersetCard s.r).filter (fun D=> N_U v∩D=∅):=by
      intro D hD
      obtain ⟨hDp,hnc⟩:=mem_filter.mp hD
      obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
      have hDU:D⊆U:=hDsub.trans (erase_subset ..)
      have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
      refine mem_filter.mpr ⟨hDp,?_⟩
      by_contra hne
      obtain ⟨w,hw⟩:=nonempty_iff_ne_empty.mpr hne
      have hwNU:=(mem_inter.mp hw).1;have hwD:=(mem_inter.mp hw).2
      have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp hwNU).1
      apply hnc
      rcases hvep with hvx | hvy
      ·rw [hvx] at hvD hvw ⊢
       by_cases hyD:y∈D
       ·simp [z3,hvD,hyD,z70 D hDU (Or.inr hyD)]
       ·have hx_in:x∈z5 D:=(z102 D hDU x hxU).mpr
         ⟨hvD,fun h=> hxy.ne h.1,fun h=> hyD h.2.1⟩
        have z71:e₁∉z5 D:=
         z79 D hDU hxU hvD he₁ he₁x.symm fun _ h=> h.elim hvD hyD
        have he1w:e₁ ≠ w:=fun h=> he₁c (h ▸ (mem_sdiff.mp (hDU hwD)).1)
        simp only [z3,↓reduceIte]
        exact Or.inl (z181 hx_in he₁x.symm hvw he1w z71
         (z10 D hDU hwD))
      ·rw [hvy] at hvD hvw ⊢
       by_cases hxD:x∈D
       ·simp [z3,hxy.ne.symm,hvD,hxD,z70 D hDU (Or.inl hxD)]
       ·have hy_in:y∈z5 D:=(z102 D hDU y hyU).mpr
         ⟨hvD,fun h=> hxD h.2.1,fun h=> hxy.ne.symm h.1⟩
        have z71:e₁∉z5 D:=
         z79 D hDU hyU hvD he₁ he₁y.symm fun _ h=> h.elim hxD hvD
        have he1w:e₁ ≠ w:=fun h=> he₁c (h ▸ (mem_sdiff.mp (hDU hwD)).1)
        simp only [z3,ite_eq_right hxy.ne.symm,↓reduceIte]
        exact Or.inl (z181 hy_in he₁y.symm hvw he1w z71
         (z10 D hDU hwD))
     have z28:N_U v⊆U.erase v:=fun w hw=>
      mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm,(mem_inter.mp hw).2⟩
     have z84:(((U.erase v).powersetCard s.r).filter fun D=> ¬ z3 v D).card≤
       chooseF (n - 1 - k) s.r:=by
      refine (card_le_card z85).trans ?_
      rw [split_EarBridge_card_powersetCard_disj z28,card_sdiff_of_subset z28,
       card_erase_of_mem hvU,z30,chooseF_eq]
     have hpart:(((U.erase v).powersetCard s.r).filter fun D=> z3 v D).card+
       (((U.erase v).powersetCard s.r).filter fun D=> ¬ z3 v D).card=chooseF (n - 1) s.r:=by
      rw [card_filter_add_card_filter_not,card_powersetCard,card_erase_of_mem hvU,z30,chooseF_eq]
     have z95:(((U.erase v).powersetCard s.r).filter fun D=> z3 v D).card≤ z4 v:=
      card_le_card fun D hD=> mem_filter.mpr ⟨mem_powersetCard.mpr
       ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
        (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩,(mem_filter.mp hD).2⟩
     omega
   
   have z152:=(natAll_iff (m - 1) _).mp ((natAll_iff p _).mp hsup_ok j z89) d z65
   have z115:¬ (d < 2∨d < j∨d - j≥ n):=by omega
   rw [ite_eq_right z115] at z152
   have z92:d - j=k:=by omega
   
   have z6 (bRep:ℕ) (hb_mem:bRep∈(if s.many then [1,d] else [1]))
     (hb_le:vb v≤ bRep) (hb_match:(bRep=1∧vb v=1)∨(bRep=d∧2≤ vb v)):
     rk.bound≤ Int.ofNat (z4 v)+
      earFlowVal cert.prices (vaF v) (Int.ofNat j) (vweak v) (vep v) (z183 v) (vexc v) (vc v):=by
    have hstep:=List.all_eq_true.mp z152 bRep hb_mem
    replace hstep:=Bool.and_eq_true_iff.mp hstep
    have hokEp:=hstep.1
    rw [z92,ite_eq_right (by omega:k ≠ 0)] at hokEp
    have z61:Int.ofNat (if 0 < j∨2≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1)≤
      Int.ofNat (z4 v):=Int.ofNat_le.mpr (z59 bRep hb_match)
    have z42:rk.number≤(if s.q=3 then chooseF k 2+2*j+bRep
      else min (chooseF k 2+2*j+bRep) (chooseF (d - 1) 2+s.q+bRep)):=by
     have ht_v:G.numTrianglesAtVertex v=(coreTri G v).card+vb v:=z155.1
     have h1:G.numTrianglesAtVertex v≤ chooseF k 2+2*j+bRep:=by omega
     by_cases hq3:s.q=3
     ·rw [ite_eq_left hq3];exact hrk_le.trans h1
     ·rw [ite_eq_right hq3];exact hrk_le.trans (le_min h1 (by have:=z80 hq3;omega))
    rw [z166,z170,z172,z165,z164]
    
    have z33:(useExc && bRep==1 && decide (3≤ d))=true↔(useExc=true∧bRep=1∧3≤ d):=by
     simp [Bool.and_eq_true,and_assoc]
    by_cases hact:useExc=true∧bRep=1∧3≤ d
    ·have hokEp':=hokEp
     have hb_t:(useExc && (bRep==1) && decide (3≤ d))=true:=z33.mpr hact
     change (if (useExc && (bRep==1) && decide (3≤ d))=true then _ else _)=true at hokEp'
     rw [ite_eq_left hb_t,Bool.and_eq_true] at hokEp'
     by_cases hvall:z182 v=1
     ·have z169:vexc v=-1:=by simp [vexc,hact.1,hvep,hvall]
      have htd:G.numTrianglesAtVertex v+1≤ d:=by
       by_contra h
       have hv0:z182 v=0:=ite_eq_right fun c=> h c.2.2
       omega
      rw [z169]
      have hbd:=apply_opt' _ true _ hokEp'.2 (le_min z42 (by omega)) (fun _ _=> rfl)
      omega
     ·have hvall0:z182 v=0:=by dsimp [z182] at hvall ⊢;split_ifs at hvall ⊢ <;> omega
      have z169:vexc v=0:=by simp [vexc,hact.1,hvep,hvall0]
      rw [z169]
      have hbd:=apply_opt' _ true _ hokEp'.1 z42 (fun _ _=> rfl)
      omega
    ·have hokEp':=hokEp
     have hb_f:¬ ((useExc && (bRep==1) && decide (3≤ d))=true):=fun h=> hact (z33.mp h)
     change (if (useExc && (bRep==1) && decide (3≤ d))=true then _ else _)=true at hokEp'
     rw [ite_eq_right hb_f] at hokEp'
     have z168:vexc v=0:=by
      by_cases hu:useExc=true
      ·simp only [vexc,hu,↓reduceIte,hvep]
       have:z182 v=0:=by
        dsimp [z182]
        by_cases hc:(v=x∨v=y)∧vb v=1∧G.numTrianglesAtVertex v+1≤ d
        ·exfalso;apply hact
         have htv2:=hE.ge_two v hvC
         refine ⟨hu,?_,by omega⟩
         rcases hb_match with ⟨rfl,_⟩ | ⟨_,h2⟩
         ·rfl
         ·omega
        ·rw [ite_eq_right hc]
       simp [this]
      ·simp [vexc,hu]
     rw [z168]
     have hbd:=apply_opt' _ true _ hokEp' z42 (fun _ _=> rfl)
     omega
   rcases z35 with hb1 | ⟨hm,hb2,hbd⟩
   ·exact z6 1 (by cases s.many <;> simp) hb1.le (Or.inl ⟨rfl,hb1⟩)
   ·exact z6 d (by simp [hm]) hbd (Or.inr ⟨rfl,hb2⟩)
  ·
   have hvx:v ≠ x:=fun h=> hvep (Or.inl h)
   have hvy:v ≠ y:=fun h=> hvep (Or.inr h)
   have z166:vep v=0:=ite_eq_right hvep
   have z164:vaF v=-Int.ofNat u:=ite_eq_right hvep
   have z161:u≤ if 0 < s.q then 2 else 1:=by
    have z159:u≤2:=by
     have hsub:(N_U v).filter (fun w=> w=x∨w=y)⊆{x,y}:=fun w hw=> by
      rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
     exact (card_le_card hsub).trans (card_le_two)
    by_cases hqp:0 < s.q
    ·rw [ite_eq_left hqp];exact z159
    ·rw [ite_eq_right hqp]
     by_contra! hgt
     have hu2:u=2:=by omega
     have hsub:(N_U v).filter (fun w=> w=x∨w=y)⊆{x,y}:=fun w hw=> by
      rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
     have heq:(N_U v).filter (fun w=> w=x∨w=y)={x,y}:=
      eq_of_subset_of_card_le hsub (by rw [card_pair hxy.ne];change 2≤ u;omega)
     have hvx_a:G.Adj v x:=by
      have hxm:x∈(N_U v).filter fun w=> w=x∨w=y:=heq.symm ▸ (by simp)
      exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hxm).1).1
     have hvy_a:G.Adj v y:=by
      have hym:y∈(N_U v).filter fun w=> w=x∨w=y:=heq.symm ▸ (by simp)
      exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hym).1).1
     have hpos:0 < (coreNeighbors G x∩coreNeighbors G y).card:=
      card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨hvC,hvx_a.symm⟩,mem_filter.mpr ⟨hvC,hvy_a.symm⟩⟩⟩
     omega
   have z160:u≤ k:=card_le_card (filter_subset ..)
   have z94:k - u≤ n - 3:=by
    have hsub:(N_U v).filter (fun w=> ¬ (w=x∨w=y))⊆((U.erase v).erase x).erase y:=by
     intro w hw
     obtain ⟨hwNU,hnot⟩:=mem_filter.mp hw
     push Not at hnot
     exact mem_erase.mpr ⟨hnot.2,mem_erase.mpr ⟨hnot.1,mem_erase.mpr
      ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hwNU).1).ne.symm,(mem_inter.mp hwNU).2⟩⟩⟩
    have z46:((N_U v).filter fun w=> ¬ (w=x∨w=y)).card=k - u:=by
     have hadd:=card_filter_add_card_filter_not (s:=N_U v) (p:=fun w=> w=x∨w=y)
     change u+((N_U v).filter fun w=> ¬ (w=x∨w=y)).card=k at hadd;omega
    have z49:(((U.erase v).erase x).erase y).card=n - 3:=by
     rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm,mem_erase.mpr ⟨hvy.symm,hyU⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hvx.symm,hxU⟩),card_erase_of_mem hvU,z30];omega
    rw [← z46,← z49];exact card_le_card hsub
   have z28:N_U v⊆U.erase v:=fun w hw=>
    mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm,(mem_inter.mp hw).2⟩
   
   have z157:u=1→∃ a b,({a,b}:Finset α)={x,y}∧a∈N_U v∧b∈U.erase v∧b∉N_U v∧
     G.Adj v a∧¬ G.Adj v b∧(∀ D⊆U,a∉D→ b∈D→ a∉z5 D):=by
    intro hu1
    by_cases hvx_a:G.Adj v x
    ·have hxN:x∈N_U v:=mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvx_a,hxU⟩
     have z173:¬ G.Adj v y:=fun hvy_a=> by
      have hyN:y∈N_U v:=mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvy_a,hyU⟩
      have h2:2≤ u:=one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hxN,Or.inl rfl⟩,
       y,mem_filter.mpr ⟨hyN,Or.inr rfl⟩,hxy.ne⟩
      omega
     exact ⟨x,y,rfl,hxN,mem_erase.mpr ⟨hvy.symm,hyU⟩,
      fun h=> z173 ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1),hvx_a,z173,
      fun D hDU hxD hyD hm=> ((z102 D hDU x hxU).mp hm).2.2 ⟨rfl,hyD,hxD⟩⟩
    ·have hvy_a:G.Adj v y:=by
      obtain ⟨w,hw⟩:=card_pos.mp (show 0 < u by omega)
      obtain ⟨hwN,rfl | rfl⟩:=mem_filter.mp hw
      ·exact (hvx_a ((G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1)).elim
      ·exact (G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
     have hyN:y∈N_U v:=mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvy_a,hyU⟩
     exact ⟨y,x,pair_comm y x,hyN,mem_erase.mpr ⟨hvx.symm,hxU⟩,
      fun h=> hvx_a ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1),hvy_a,hvx_a,
      fun D hDU hyD hxD hm=> ((z102 D hDU y hyU).mp hm).2.1 ⟨rfl,hxD,hyD⟩⟩
   
   by_cases hb0:vb v=0
   ·
    have z170:z183 v=0:=ite_eq_right fun h=> by omega
    have z64:4≤ d:=by
     have hdeg:G.degree v=d:=by
      rw [← card_neighborFinset_eq_degree,← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
       hE.ext_eq_ears v hvC]
      have z88:G.neighborFinset v∩core G=coreNeighbors G v:=by
       ext w;simp [coreNeighbors,and_comm]
      rw [z88];change vb v+d=d;omega
     have hdeg3:=(mem_core G).mp hvC
     by_contra! hlt
     have hd3:G.degree v=3:=by omega
     have hcn:coreNeighbors G v=G.neighborFinset v:=
      eq_of_subset_of_card_le (fun w hw=> (G.mem_neighborFinset ..).mpr (mem_filter.mp hw).2)
       (by rw [card_neighborFinset_eq_degree,hdeg])
     exact hvNP ((mem_pivots G).mpr ⟨hvC,hd3,hcn⟩)
    have z91:1≤ k:=by omega
    
    have z156:G.numTrianglesAtVertex v=(coreTri G v).card:=by
     have:=z155.1;change G.numTrianglesAtVertex v=(coreTri G v).card+vb v at this;omega
    have z37:G.numTrianglesAtVertex v≤ min (chooseF d 2) (chooseF k 2+2*j):=by
     rw [z156]
     refine le_min ?_ z52
     rw [chooseF_eq]
     refine triangle_family_le_choose G (fun t ht=> (mem_filter.mp ht).1) ?_
     intro t ht w hw
     obtain ⟨ht_th,hsubC⟩:=mem_filter.mp ht
     obtain ⟨hcl,hvt⟩:=(mem_trianglesThrough G).mp ht_th
     exact mem_filter.mpr ⟨hsubC (mem_of_mem_erase hw),
      hcl.isClique hvt (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm⟩
    
    have z113:¬ (k=0∨k+j < 4∨k+j > m - 1):=by omega
    have z114:¬ (k < u∨n - 3 < k - u):=by omega
    have huns_jku':
      (if j=0 then
       let val:ℕ:=delayedF n s.r k 0 false+earSwapGain0 n s.r k u
       if u=1 && useExc then
        let capNE:=min (min (chooseF (k+j) 2) (chooseF k 2+2*j))
         (3*(k+j - 1)/2)
        let capEX:=min (min (chooseF (k+j) 2) (chooseF k 2+2*j))
         (chooseF (k+j - 1) 2+1)
        let vNE:=Int.ofNat val+earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 (if u=2 then 1 else 0)
        let vEX:=Int.ofNat val+earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 1 (if u=2 then 1 else 0)
        checkEarOpt cert.ranks s.low capNE false vNE &&
        checkEarOpt cert.ranks s.low capEX false vEX
       else
        let cap:=min (min (chooseF (k+j) 2) (chooseF k 2+2*j))
         (pinCap (k+j) u s.q s.low)
        let v:=Int.ofNat val+earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 (if u=2 then 1 else 0)
        checkEarOpt cert.ranks s.low cap false v
      else if j=1 then
       let g1:=if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
       let valS:=delayedF n s.r k 1 false+g1
       let vS:=Int.ofNat valS+earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 (if u=2 then 1 else 0)
       let okS:=checkEarOpt cert.ranks s.low
        (min (chooseF (k+j) 2) (chooseF k 2+2*j)) false vS
       if has2 && k+1≤ n - 1 then
        let capW:=min (min (chooseF (k+j) 2) (chooseF k 2+2*j))
         (chooseF k 2+1)
        let valW:=delayedF n s.r k 1 true+g1
        let vW:=Int.ofNat valW+earFlowVal cert.prices (-Int.ofNat u) 1 1 0 0 0 (if u=2 then 1 else 0)
        okS && checkEarOpt cert.ranks s.low capW false vW
       else okS
      else
       let val:=delayedF n s.r k j false
       let v:=Int.ofNat val+earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 (if u=2 then 1 else 0)
       checkEarOpt cert.ranks s.low
        (min (chooseF (k+j) 2) (chooseF k 2+2*j)) false v)=true:=by
     have h1:=(natAll_iff (n - 1) _).mp ((natAll_iff p _).mp hunsup_ok j z89) k hk_le
     rw [ite_eq_right z113] at h1
     have h2:=(natAll_iff (if 0 < s.q then 2 else 1) _).mp h1 u z161
     rw [ite_eq_right z114] at h2
     exact h2
    
    by_cases hj0:j=0
    ·
     have z172:vweak v=0:=ite_eq_right fun h=> by omega
     have z106:∀ w∈coreNeighbors G v,w∉pivots G:=fun w hw hwp=> by
      have:w∈P_v v:=mem_filter.mpr ⟨hwp,(mem_filter.mp hw).2⟩
      have:=card_pos.mpr ⟨w,this⟩
      change (P_v v).card=0 at hj0;omega
     have z158:u=((coreNeighbors G v).filter fun w=> w=x∨w=y).card:=by
      dsimp only [u,vu];congr 1;ext w;simp only [mem_filter,N_U,coreNeighbors,mem_inter,G.mem_neighborFinset]
      constructor
      ·rintro ⟨⟨hvw,hwU⟩,hxyw⟩;exact ⟨⟨(mem_sdiff.mp hwU).1,hvw⟩,hxyw⟩
      ·rintro ⟨⟨_,hvw⟩,rfl | rfl⟩
       ·exact ⟨⟨hvw,hxU⟩,Or.inl rfl⟩
       ·exact ⟨⟨hvw,hyU⟩,Or.inr rfl⟩
     
     have z56:delayedF n s.r k 0 false+earSwapGain0 n s.r k u≤ z4 v:=by
      unfold delayedF;rw [ite_eq_left rfl]
      let A:=(U.erase v).powersetCard s.r
      let G2:=A.filter fun D=> 2≤(N_U v∩D).card
      have z22:G2.card=covF n s.r k 0:=by
       have h0:=split_EarBridge_card_powersetCard_disj (r:=s.r) z28
       have h1:=split_EarBridge_card_powersetCard_one (r:=s.r) z28
       have hpart:G2.card+(A.filter fun D=> (N_U v∩D).card=0).card+
         (A.filter fun D=> (N_U v∩D).card=1).card=A.card:=by
        have hc1:=card_filter_add_card_filter_not (s:=A) (p:=fun D=> 2≤(N_U v∩D).card)
        have hlt2:(A.filter fun D=> ¬ 2≤(N_U v∩D).card)=
          (A.filter fun D=> (N_U v∩D).card=0) ∪ (A.filter fun D=> (N_U v∩D).card=1):=by
         ext D;simp only [mem_filter,mem_union];constructor
         ·rintro ⟨hD,hlt⟩;have:(N_U v∩D).card=0∨(N_U v∩D).card=1:=by omega
          exact this.elim (fun h=> Or.inl ⟨hD,h⟩) (fun h=> Or.inr ⟨hD,h⟩)
         ·rintro (⟨hD,h0⟩ | ⟨hD,h1⟩) <;> exact ⟨hD,by omega⟩
        have hd:Disjoint (A.filter fun D=> (N_U v∩D).card=0)
          (A.filter fun D=> (N_U v∩D).card=1):=
         Finset.disjoint_left.mpr fun D h0 h1=> by
          have:=(mem_filter.mp h0).2;have:=(mem_filter.mp h1).2;omega
        rw [hlt2,card_union_of_disjoint hd] at hc1;dsimp only [G2];omega
       have h0':(A.filter fun D=> (N_U v∩D).card=0).card=(n - 1 - k).choose s.r:=by
        have hEq:(A.filter fun D=> (N_U v∩D).card=0)=(A.filter fun D=> N_U v∩D=∅):=by
         ext D;simp [card_eq_zero]
        rw [hEq,h0,card_sdiff_of_subset z28,card_erase_of_mem hvU,z30]
       rw [h0',h1,card_sdiff_of_subset z28,card_erase_of_mem hvU,z30,
        card_powersetCard,card_erase_of_mem hvU,z30] at hpart
       change G2.card+(n - 1 - k).choose s.r+(if s.r=0 then 0 else k*(n - 1 - k).choose (s.r - 1))=
        (n - 1).choose s.r at hpart
       unfold covF;simp only [show ¬ (2≤(0:ℕ)) by decide,↓reduceIte,zero_ne_one]
       rw [chooseF_eq,chooseF_eq]
       by_cases hr0:s.r=0
       ·rw [hr0] at hpart ⊢;simp at hpart ⊢;omega
       ·rw [ite_eq_right hr0] at hpart ⊢;rw [chooseF_eq];omega
      have z23:G2⊆draws.filter fun D=> z3 v D:=by
       intro D hD
       obtain ⟨hDp,h2⟩:=mem_filter.mp hD
       obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
       have hDU:D⊆U:=hDsub.trans (erase_subset ..)
       have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
       have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
        ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
       obtain ⟨w₁,hw₁,w₂,hw₂,hne⟩:=one_lt_card.mp (show 1 < (N_U v∩D).card by omega)
       refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
       simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
       exact z181 hv_in
        ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
        ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
        (z10 D hDU (mem_inter.mp hw₁).2) (z10 D hDU (mem_inter.mp hw₂).2)
      unfold earSwapGain0
      by_cases hu0:u=0
      ·rw [ite_eq_left hu0,add_zero,← z22];exact card_le_card z23
      ·rw [ite_eq_right hu0]
       by_cases hu1:u=1
       ·rw [ite_eq_left hu1]
        obtain ⟨a,b,_,haN,hbU,hbN,hva,_,hswap_out⟩:=z157 hu1
        let G1:=A.filter fun D=> ((N_U v).erase a∩D).card=1∧b∈D∧a∉D
        have z21:G1⊆draws.filter fun D=> z3 v D:=by
         intro D hD
         obtain ⟨hDp,h1,hbD,haD⟩:=mem_filter.mp hD
         obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
          ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
         obtain ⟨w,hw⟩:=card_eq_one.mp h1
         have hwm:w∈(N_U v).erase a∩D:=hw ▸ mem_singleton_self w
         have hwa:w ≠ a:=ne_of_mem_erase (mem_inter.mp hwm).1
         have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_of_mem_erase (mem_inter.mp hwm).1)).1
         refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
         simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
         exact z181 hv_in hvw hva hwa
          (z10 D hDU (mem_inter.mp hwm).2) (hswap_out D hDU haD hbD)
        have hdisj:Disjoint G2 G1:=Finset.disjoint_left.mpr fun D h2 h1=> by
         have h2c:=(mem_filter.mp h2).2
         obtain ⟨h1c,_,haD⟩:=(mem_filter.mp h1).2
         have heq:N_U v∩D=(N_U v).erase a∩D:=by
          ext w;simp only [mem_inter,mem_erase]
          exact ⟨fun ⟨hwN,hwD⟩=> ⟨⟨fun h=> haD (h ▸ hwD),hwN⟩,hwD⟩,fun ⟨⟨_,hwN⟩,hwD⟩=> ⟨hwN,hwD⟩⟩
         rw [heq] at h2c;omega
        have z20:G1=(((U.erase v).erase a).powersetCard s.r).filter
          (fun D=> ((N_U v).erase a∩D).card=1∧b∈D):=by
         ext D;simp only [G1,A,mem_filter,mem_powersetCard]
         constructor
         ·rintro ⟨⟨hDsub,hDr⟩,h1,hbD,haD⟩
          exact ⟨⟨fun w hw=> mem_erase.mpr ⟨fun h=> haD (h ▸ hw),hDsub hw⟩,hDr⟩,h1,hbD⟩
         ·rintro ⟨⟨hDsub,hDr⟩,h1,hbD⟩
          exact ⟨⟨hDsub.trans (erase_subset ..),hDr⟩,h1,hbD,fun h=> (mem_erase.mp (hDsub h)).1 rfl⟩
        have z19:G1.card=if s.r < 2 then 0 else (k - 1)*chooseF (n - 2 - k) (s.r - 2):=by
         rw [z20]
         have hsub':(N_U v).erase a⊆(U.erase v).erase a:=erase_subset_erase a z28
         have hba:b ≠ a:=fun h=> hbN (h ▸ haN)
         have hbU':b∈(U.erase v).erase a:=mem_erase.mpr ⟨hba,hbU⟩
         have hbN':b∉(N_U v).erase a:=fun h=> hbN (mem_of_mem_erase h)
         rw [card_powersetCard_one_hit_with_mem hsub' hbU' hbN']
         by_cases hr2:s.r < 2
         ·rw [ite_eq_left hr2,ite_eq_left hr2]
         ·rw [ite_eq_right hr2,ite_eq_right hr2,card_erase_of_mem haN,
           card_erase_of_mem (mem_sdiff.mpr ⟨hbU',hbN'⟩),card_sdiff_of_subset hsub',
           card_erase_of_mem (z28 haN),card_erase_of_mem hvU,card_erase_of_mem haN,
           z30,chooseF_eq]
          have:n - 1 - 1 - (k - 1) - 1=n - 2 - k:=by omega
          rw [this]
        have:=card_le_card (union_subset z23 z21)
        rw [card_union_of_disjoint hdisj,z22,z19] at this
        exact this
       ·rw [ite_eq_right hu1]
        
        have hu2:u=2:=by
         have:u≤2:=by
          have hsub:(N_U v).filter (fun w=> w=x∨w=y)⊆{x,y}:=fun w hw=> by
           rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
          exact (card_le_card hsub).trans card_le_two
         omega
        have hsub2:(N_U v).filter (fun w=> w=x∨w=y)⊆{x,y}:=fun w hw=> by
         rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
        have heq2:(N_U v).filter (fun w=> w=x∨w=y)={x,y}:=
         eq_of_subset_of_card_le hsub2 (by rw [card_pair hxy.ne];change 2≤ u;omega)
        have hxN:x∈N_U v:=by
         have hxm:x∈(N_U v).filter fun w=> w=x∨w=y:=heq2.symm ▸ (by simp)
         exact (mem_filter.mp hxm).1
        have hyN:y∈N_U v:=by
         have hym:y∈(N_U v).filter fun w=> w=x∨w=y:=heq2.symm ▸ (by simp)
         exact (mem_filter.mp hym).1
        have hvx_a:G.Adj v x:=(G.mem_neighborFinset ..).mp (mem_inter.mp hxN).1
        have hvy_a:G.Adj v y:=(G.mem_neighborFinset ..).mp (mem_inter.mp hyN).1
        let Gx:=A.filter fun D=> N_U v∩D={x}
        let Gy:=A.filter fun D=> N_U v∩D={y}
        have z25:Gx⊆draws.filter fun D=> z3 v D:=by
         intro D hD
         obtain ⟨hDp,hix⟩:=mem_filter.mp hD
         obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
          ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
         have hxD:x∈D:=(mem_inter.mp (hix ▸ mem_singleton_self x)).2
         have hyD:y∉D:=fun h=> hxy.ne.symm (mem_singleton.mp (hix ▸ mem_inter.mpr ⟨hyN,h⟩))
         have z179:y∉z5 D:=fun h=> ((z102 D hDU y hyU).mp h).2.1 ⟨rfl,hxD,hyD⟩
         refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
         simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
         exact z181 hv_in hvx_a hvy_a hxy.ne (z10 D hDU hxD) z179
        have z27:Gy⊆draws.filter fun D=> z3 v D:=by
         intro D hD
         obtain ⟨hDp,hiy⟩:=mem_filter.mp hD
         obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
          ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
         have hyD:y∈D:=(mem_inter.mp (hiy ▸ mem_singleton_self y)).2
         have hxD:x∉D:=fun h=> hxy.ne (mem_singleton.mp (hiy ▸ mem_inter.mpr ⟨hxN,h⟩))
         have z176:x∉z5 D:=fun h=> ((z102 D hDU x hxU).mp h).2.2 ⟨rfl,hyD,hxD⟩
         refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
         simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
         exact z181 hv_in hvx_a hvy_a hxy.ne z176 (z10 D hDU hyD)
        have hd1:Disjoint G2 Gx:=Finset.disjoint_left.mpr fun D h2 hx'=> by
         have:=(mem_filter.mp h2).2;rw [(mem_filter.mp hx').2,card_singleton] at this;omega
        have hd2:Disjoint (G2 ∪ Gx) Gy:=Finset.disjoint_left.mpr fun D h hy'=> by
         have hiy:=(mem_filter.mp hy').2
         rcases mem_union.mp h with h2 | hx'
         ·have:=(mem_filter.mp h2).2;rw [hiy,card_singleton] at this;omega
         ·have:=(mem_filter.mp hx').2.symm.trans hiy
          have:x∈({y}:Finset α):=this ▸ mem_singleton_self x
          exact hxy.ne (mem_singleton.mp this)
        have z24:Gx.card=if s.r=0 then 0 else chooseF (n - 1 - k) (s.r - 1):=by
         rw [card_powersetCard_inter_eq_singleton z28 hxN,card_sdiff_of_subset z28,
          card_erase_of_mem hvU,z30]
         by_cases hr0:s.r=0 <;> simp [hr0,chooseF_eq,hkv]
        have z26:Gy.card=if s.r=0 then 0 else chooseF (n - 1 - k) (s.r - 1):=by
         rw [card_powersetCard_inter_eq_singleton z28 hyN,card_sdiff_of_subset z28,
          card_erase_of_mem hvU,z30]
         by_cases hr0:s.r=0 <;> simp [hr0,chooseF_eq,hkv]
        have:=card_le_card (union_subset (union_subset z23 z25) z27)
        rw [card_union_of_disjoint hd2,card_union_of_disjoint hd1,z22,z24,z26] at this
        have hcc:z4 v=(draws.filter fun D=> z3 v D).card:=rfl
        by_cases hr0:s.r=0 <;> simp only [hr0,↓reduceIte] at this ⊢ <;> omega
     
     rw [ite_eq_left hj0] at huns_jku'
     rw [z166,z170,z172,z164,hj0]
     have z165:vc v=if u=2 then 1 else 0:=by
      simp only [vc,hvep,not_false_eq_true,true_and,huv]
     rw [z165]
     have hdk:k+0=d:=by omega
     by_cases hu1e:u=1∧useExc=true
     ·have hact_b:(decide (u=1) && useExc)=true:=by simp [hu1e.1,hu1e.2]
      rw [ite_eq_left hact_b,Bool.and_eq_true] at huns_jku'
      obtain ⟨hokNE,hokEX⟩:=huns_jku'
      have z131:coreNeighbors G x∩coreNeighbors G y=∅:=by
       have hq0:s.q=0:=by simp [useExc] at hu1e;exact hu1e.2.1
       rw [hq0] at hq;exact card_eq_zero.mp (by omega)
      have z96:s.low=false:=by simp [useExc] at hu1e;exact hu1e.2.2
      by_cases hex:isExcFor G x v∨isExcFor G y v
      ·have hvexc1:vexc v=1:=by simp [vexc,hu1e.2,hvep,hb0,hjv,hj0,huv,hu1e.1,hex]
       have z39:(coreTri G v).card≤ chooseF (d - 1) 2+1:=by
        rw [chooseF_eq]
        rcases hex with ⟨hvx_a,_,hall⟩ | ⟨hvy_a,_,hall⟩
        ·exact ear_exceptional_q0_cap G (mem_filter.mpr ⟨hx,hvx_a⟩) hall
        ·exact ear_exceptional_q0_cap G (mem_filter.mpr ⟨hy,hvy_a⟩) hall
       have z43:rk.number≤ min (min (chooseF d 2) (chooseF k 2+0)) (chooseF (d - 1) 2+1):=by
        refine hrk_le.trans (le_min ?_ (by omega))
        simpa [hj0] using z37
       rw [hvexc1]
       have hbd:=apply_opt' _ false _ (by simpa [hj0,hdk,hu1e.1] using hokEX)
        (by simpa [hdk] using z43) (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
       have:Int.ofNat (delayedF n s.r k 0 false+earSwapGain0 n s.r k 1)≤ Int.ofNat (z4 v):=by
        have:=z56;rw [hu1e.1] at this;exact Int.ofNat_le.mpr this
       simp only [Int.ofNat_eq_natCast,Nat.cast_add] at this
       simpa [hu1e.1] using hbd.trans (by linarith)
      ·have z168:vexc v=0:=by simp [vexc,hu1e.2,hvep,hb0,hjv,hj0,huv,hu1e.1,hex]
       have z111:¬ (G.numTrianglesAtVertex x=2∧((lowTri G).filter (G.Adj x)).card=1):=fun h=> by
        rw [hlow] at z96;exact Bool.noConfusion ((decide_eq_true (Or.inl h)).symm.trans z96)
       have z112:¬ (G.numTrianglesAtVertex y=2∧((lowTri G).filter (G.Adj y)).card=1):=fun h=> by
        rw [hlow] at z96;exact Bool.noConfusion ((decide_eq_true (Or.inr h)).symm.trans z96)
       have z40:(coreTri G v).card≤3*(d - 1)/2:=by
        obtain ⟨a,b,hab_eq,_,_,_,hva,hvb,_⟩:=z157 hu1e.1
        have z32:a∈({x,y}:Finset α):=hab_eq ▸ by simp
        simp only [mem_insert,mem_singleton] at z32
        rcases z32 with ha | ha <;> subst a
        ·have hby:b=y:=by
          have:b∈({x,y}:Finset α):=hab_eq ▸ by simp
          simp only [mem_insert,mem_singleton] at this
          exact this.resolve_left (fun h=> hvb (h ▸ hva))
         subst b
         exact ear_q0_not_exc_cap G hE he₁ hx hy hvC hvx hvy he₁x he₁y hxy hNe₁ hva hvb
          z131 z112 (fun h=> hex (Or.inl h)) z106 z104
        ·have hbx:b=x:=by
          have:b∈({x,y}:Finset α):=hab_eq ▸ by simp
          simp only [mem_insert,mem_singleton] at this
          exact this.resolve_right (fun h=> hvb (h ▸ hva))
         subst b
         exact ear_q0_not_exc_cap G hE he₁ hy hx hvC hvy hvx he₁y he₁x hxy.symm
          (hNe₁.trans (pair_comm _ _)) hva hvb (by rw [Finset.inter_comm];exact z131)
          z111 (fun h=> hex (Or.inr h)) z106 z104
       have z43:rk.number≤ min (min (chooseF d 2) (chooseF k 2+0)) (3*(d - 1)/2):=by
        refine hrk_le.trans (le_min ?_ (by omega))
        simpa [hj0] using z37
       rw [z168]
       have hbd:=apply_opt' _ false _ (by simpa [hj0,hdk,hu1e.1] using hokNE)
        (by simpa [hdk] using z43) (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
       have:Int.ofNat (delayedF n s.r k 0 false+earSwapGain0 n s.r k 1)≤ Int.ofNat (z4 v):=by
        have:=z56;rw [hu1e.1] at this;exact Int.ofNat_le.mpr this
       simp only [Int.ofNat_eq_natCast,Nat.cast_add] at this
       simpa [hu1e.1] using hbd.trans (by linarith)
     ·have z168:vexc v=0:=by
       by_cases hu:useExc=true
       ·have hu_ne1:u ≠ 1:=fun h=> hu1e ⟨h,hu⟩
        simp only [vexc,hu,↓reduceIte,ite_eq_right hvep]
        split_ifs with c
        ·exact absurd c.2.2.1 hu_ne1
        ·rfl
       ·simp [vexc,hu]
      have z51:(u=1 && useExc)=false:=by
       by_cases h1:u=1
       ·by_cases h2:useExc=true
        ·exact (hu1e ⟨h1,h2⟩).elim
        ·simp [h1,Bool.eq_false_iff.mpr h2]
       ·simp [h1]
      simp only [z51,Bool.false_eq_true,↓reduceIte] at huns_jku'
      have hpin:=ear_pin_cap G hE he₁ hx hy hvC hvx hvy he₁x he₁y hxy hNe₁ z106 z104
      dsimp only at hpin
      rw [← z158,← hq,← hlow] at hpin
      change (coreTri G v).card≤ pinCap d u s.q s.low at hpin
      have z43:rk.number≤ min (min (chooseF d 2) (chooseF k 2+0)) (pinCap d u s.q s.low):=by
       refine hrk_le.trans (le_min ?_ (by omega))
       simpa [hj0] using z37
      rw [z168]
      have hbd:=apply_opt' _ false _ (by simpa [hj0,hdk] using huns_jku')
       (by simpa [hdk] using z43) (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
      have:Int.ofNat (delayedF n s.r k 0 false+earSwapGain0 n s.r k u)≤ Int.ofNat (z4 v):=
       Int.ofNat_le.mpr z56
      simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_zero] at this hbd ⊢;linarith
    ·
     have z168:vexc v=0:=by
      by_cases hu:useExc=true
      ·simp only [vexc,hu,↓reduceIte,ite_eq_right hvep]
       split_ifs with c
       ·exact absurd c.2.1 hj0
       ·rfl
      ·simp [vexc,hu]
     have z165:vc v=if u=2 then 1 else 0:=by
      simp only [vc,hvep,not_false_eq_true,true_and,huv]
     by_cases hj1:j=1
     ·
      obtain ⟨q',hq'eq⟩:=card_eq_one.mp hj1
      have hq'Pv:q'∈P_v v:=hq'eq ▸ mem_singleton_self q'
      have hq'P:=(mem_filter.mp hq'Pv).1;have hvq':=(mem_filter.mp hq'Pv).2
      have hq_t2:=hE.ge_two q' (z128 hq'P)
      have hNq'U:=(z120 q' hq'P).1
      have z117:1≤(N_U v∩G.neighborFinset q').card:=z126 q' hq'P v hvq'
      have z118:(N_U v∩G.neighborFinset q').card≤2:=by
       have hsub:N_U v∩G.neighborFinset q'⊆(G.neighborFinset q').erase v:=fun w hw=>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
         (mem_inter.mp hw).2⟩
       have:=card_le_card hsub
       rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2] at this
       exact this
      
      have z57 (wk:Bool) (hwk:wk=false→(N_U v∩G.neighborFinset q').card=2):
        delayedF n s.r k 1 wk+(if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)≤
         z4 v:=by
       let A:=(U.erase v).powersetCard s.r
       let F0:=A.filter fun D=> ¬ z3 v D∧(N_U v∩D).card=0
       let F1:=A.filter fun D=> ¬ z3 v D∧(N_U v∩D).card=1
       
       have z101:A.card≤ z4 v+F0.card+F1.card:=by
        have hpart:(A.filter fun D=> z3 v D).card+(A.filter fun D=> ¬ z3 v D).card=A.card:=
         card_filter_add_card_filter_not ..
        have z55:(A.filter fun D=> z3 v D).card≤ z4 v:=
         card_le_card fun D hD=> mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
           (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩,(mem_filter.mp hD).2⟩
        have hsub:(A.filter fun D=> ¬ z3 v D)⊆F0 ∪ F1:=by
         intro D hD
         obtain ⟨hDp,hnc⟩:=mem_filter.mp hD
         obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         by_cases h0:(N_U v∩D).card=0
         ·exact mem_union_left _ (mem_filter.mpr ⟨hDp,hnc,h0⟩)
         ·by_cases h1:(N_U v∩D).card=1
          ·exact mem_union_right _ (mem_filter.mpr ⟨hDp,hnc,h1⟩)
          ·exfalso;apply hnc
           have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
            ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
           obtain ⟨w₁,hw₁,w₂,hw₂,hne⟩:=one_lt_card.mp (show 1 < (N_U v∩D).card by omega)
           simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
           exact z181 hv_in
            ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
            ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
            (z10 D hDU (mem_inter.mp hw₁).2) (z10 D hDU (mem_inter.mp hw₂).2)
        have hle:=(card_le_card hsub).trans (card_union_le F0 F1)
        omega
       
       have z14:F0.card+(if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)≤
         chooseF (n - 1 - k) s.r:=by
        by_cases hu1r:u=1∧0 < s.r
        ·simp only [hu1r.1,hu1r.2,Bool.and_self]
         obtain ⟨a,b,_,haN,hbU,hbN,hva,_,hswap_out⟩:=z157 hu1r.1
         
         have z16:F0⊆(((U.erase v) \ N_U v).erase b).powersetCard s.r:=by
          intro D hD
          obtain ⟨hDp,hnc,h0⟩:=mem_filter.mp hD
          obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
          have hDU:D⊆U:=hDsub.trans (erase_subset ..)
          have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
          have hdisj:N_U v∩D=∅:=card_eq_zero.mp h0
          have hbD:b∉D:=fun hbD=> by
           apply hnc
           have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
            ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
           have haD:a∉D:=fun haD=> notMem_empty a (hdisj ▸ mem_inter.mpr ⟨haN,haD⟩)
           have z132:q'∉z5 D:=fun hq_in=> by
            have h2D:=(z124 D hDU q' hq'P).mp hq_in
            obtain ⟨w,hw⟩:=card_pos.mp z117
            have hwD:w∉D:=fun hwD=> notMem_empty w (hdisj ▸ mem_inter.mpr ⟨(mem_inter.mp hw).1,hwD⟩)
            have hvw:w ≠ v:=((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm
            have hsub1:G.neighborFinset q'∩D⊆(G.neighborFinset q').erase v \ {w}:=fun z hz=> by
             obtain ⟨hzq,hzD⟩:=mem_inter.mp hz
             exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzq⟩,
              by simp [show z ≠ w from fun h=> hwD (h ▸ hzD)]⟩
            have hle1:=card_le_card hsub1
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw,(mem_inter.mp hw).2⟩)),
             card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),
             (z120 q' hq'P).2,card_singleton] at hle1
            omega
           have hqa:q' ≠ a:=fun h=> (mem_sdiff.mp (mem_inter.mp haN).2).2 (h ▸ hq'P)
           simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
           exact z181 hv_in hvq' hva hqa z132 (hswap_out D hDU haD hbD)
          refine mem_powersetCard.mpr ⟨fun w hwD=> mem_erase.mpr
           ⟨fun h=> hbD (h ▸ hwD),mem_sdiff.mpr ⟨hDsub hwD,fun hwN=>
            notMem_empty w (hdisj ▸ mem_inter.mpr ⟨hwN,hwD⟩)⟩⟩,hDr⟩
         have hle:=card_le_card z16
         rw [card_powersetCard,card_erase_of_mem (mem_sdiff.mpr ⟨hbU,hbN⟩),
          card_sdiff_of_subset z28,card_erase_of_mem hvU,z30] at hle
         have z136:n - 1 - (N_U v).card - 1=n - 2 - k:=by change n - 1 - k - 1=n - 2 - k;omega
         rw [z136] at hle
         have hpas:(n - 1 - k).choose s.r=(n - 2 - k).choose s.r+(n - 2 - k).choose (s.r - 1):=by
          have hpos1:1≤ n - 1 - k:=by
           have:=card_pos.mpr ⟨b,mem_sdiff.mpr ⟨hbU,hbN⟩⟩
           rw [card_sdiff_of_subset z28,card_erase_of_mem hvU,z30] at this
           change 0 < n - 1 - k at this;omega
          obtain ⟨r',hr'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:s.r ≠ 0)
          have heq:n - 1 - k=(n - 2 - k)+1:=by omega
          rw [hr',heq,Nat.choose_succ_succ];simp only [Nat.succ_sub_one,Nat.succ_eq_add_one];omega
         rw [chooseF_eq,chooseF_eq,hpas];(try simp only [decide_true,↓reduceIte]);omega
        ·have hcf:(u=1 && 0 < s.r)=false:=by
          by_cases h1:u=1
          ·have h2:¬ (0 < s.r):=fun h=> hu1r ⟨h1,h⟩
           simp [h1,h2]
          ·simp [h1]
         simp only [hcf,Bool.false_eq_true,↓reduceIte,add_zero]
         have hsub:F0⊆A.filter (fun D=> N_U v∩D=∅):=fun D hD=>
          mem_filter.mpr ⟨(mem_filter.mp hD).1,card_eq_zero.mp (mem_filter.mp hD).2.2⟩
         refine (card_le_card hsub).trans ?_
         rw [split_EarBridge_card_powersetCard_disj z28,card_sdiff_of_subset z28,
          card_erase_of_mem hvU,z30,chooseF_eq]
       
       have z17:F1.card≤ if wk && 2≤ s.r then chooseF (n - 2 - k) (s.r - 2) else 0:=by
        by_cases hwk_f:wk=false
        ·simp only [hwk_f,Bool.false_and,Bool.false_eq_true,↓reduceIte]
         have hov2:=hwk hwk_f
         apply Nat.le_of_eq;apply card_eq_zero.mpr;rw [filter_eq_empty_iff]
         intro D hDp ⟨hnc,h1⟩
         obtain ⟨hDsub,_⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
          ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
         obtain ⟨w,hw⟩:=card_eq_one.mp h1
         have hwm:w∈N_U v∩D:=hw ▸ mem_singleton_self w
         have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
         have z132:q'∉z5 D:=fun hq_in=> by
          have h2D:=(z124 D hDU q' hq'P).mp hq_in
          have z137:N_U v∩G.neighborFinset q'⊆(G.neighborFinset q').erase v:=fun z hz=>
           mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hz).1).1).ne.symm,
            (mem_inter.mp hz).2⟩
          have z81:N_U v∩G.neighborFinset q'=(G.neighborFinset q').erase v:=
           eq_of_subset_of_card_le z137 (by
            rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2];omega)
          have hsubD:G.neighborFinset q'∩D⊆N_U v∩D:=fun z hz=> by
           obtain ⟨hzq,hzD⟩:=mem_inter.mp hz
           have hz_er:z∈(G.neighborFinset q').erase v:=mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzq⟩
           exact mem_inter.mpr ⟨(mem_inter.mp (z81.symm ▸ hz_er)).1,hzD⟩
          have:=card_le_card hsubD;omega
         have hqw:q' ≠ w:=fun h=> (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
         apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
         exact z181 hv_in hvq' hvw hqw z132 (z10 D hDU (mem_inter.mp hwm).2)
        ·have hwk_t:wk=true:=Bool.eq_true_of_not_eq_false hwk_f
         by_cases hov2:(N_U v∩G.neighborFinset q').card=2
         ·
          have h0:F1.card=0:=by
           apply card_eq_zero.mpr;rw [filter_eq_empty_iff]
           intro D hDp ⟨hnc,h1⟩
           obtain ⟨hDsub,_⟩:=mem_powersetCard.mp hDp
           have hDU:D⊆U:=hDsub.trans (erase_subset ..)
           have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
           have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
            ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
           obtain ⟨w,hw⟩:=card_eq_one.mp h1
           have hwm:w∈N_U v∩D:=hw ▸ mem_singleton_self w
           have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
           have z132:q'∉z5 D:=fun hq_in=> by
            have h2D:=(z124 D hDU q' hq'P).mp hq_in
            have z137:N_U v∩G.neighborFinset q'⊆(G.neighborFinset q').erase v:=fun z hz=>
             mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hz).1).1).ne.symm,
              (mem_inter.mp hz).2⟩
            have z81:N_U v∩G.neighborFinset q'=(G.neighborFinset q').erase v:=
             eq_of_subset_of_card_le z137 (by
              rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2];omega)
            have hsubD:G.neighborFinset q'∩D⊆N_U v∩D:=fun z hz=> by
             obtain ⟨hzq,hzD⟩:=mem_inter.mp hz
             have hz_er:z∈(G.neighborFinset q').erase v:=mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzq⟩
             exact mem_inter.mpr ⟨(mem_inter.mp (z81.symm ▸ hz_er)).1,hzD⟩
            have:=card_le_card hsubD;omega
           have hqw:q' ≠ w:=fun h=> (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
           apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
           exact z181 hv_in hvq' hvw hqw z132 (z10 D hDU (mem_inter.mp hwm).2)
          rw [h0];exact Nat.zero_le _
         ·have hov1:(N_U v∩G.neighborFinset q').card=1:=by omega
          obtain ⟨w₁,hw₁_eq⟩:=card_eq_one.mp hov1
          have hw₁m:w₁∈N_U v∩G.neighborFinset q':=hw₁_eq ▸ mem_singleton_self w₁
          have hw₁N:w₁∈N_U v:=(mem_inter.mp hw₁m).1
          have hw₁q:w₁∈G.neighborFinset q':=(mem_inter.mp hw₁m).2
          have hvw₁:w₁ ≠ v:=((G.mem_neighborFinset ..).mp (mem_inter.mp hw₁N).1).ne.symm
          have hrem1:(((G.neighborFinset q').erase v).erase w₁).card=1:=by
           rw [card_erase_of_mem (mem_erase.mpr ⟨hvw₁,hw₁q⟩),
            card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2]
          obtain ⟨w₂,hw₂_eq⟩:=card_eq_one.mp hrem1
          have hw₂m:w₂∈((G.neighborFinset q').erase v).erase w₁:=hw₂_eq ▸ mem_singleton_self w₂
          have hw21:w₂ ≠ w₁:=ne_of_mem_erase hw₂m
          have hw2v:w₂ ≠ v:=ne_of_mem_erase (mem_of_mem_erase hw₂m)
          have hw₂q:w₂∈G.neighborFinset q':=mem_of_mem_erase (mem_of_mem_erase hw₂m)
          have hw₂U:w₂∈U.erase v:=mem_erase.mpr ⟨hw2v,hNq'U hw₂q⟩
          have hw₂nN:w₂∉N_U v:=fun h=> hw21 (mem_singleton.mp (hw₁_eq ▸ mem_inter.mpr ⟨h,hw₂q⟩))
          have hNq'_eq:(G.neighborFinset q').erase v={w₁,w₂}:=by
           rw [← insert_erase (mem_erase.mpr ⟨hvw₁,hw₁q⟩),hw₂_eq]
          
          have z18:F1⊆((((U.erase v) \ N_U v).erase w₂).powersetCard (s.r - 2)).image
            (fun E=> insert w₁ (insert w₂ E)):=by
           intro D hD
           obtain ⟨hDp,hnc,h1⟩:=mem_filter.mp hD
           obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
           have hDU:D⊆U:=hDsub.trans (erase_subset ..)
           have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
           have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
            ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
           obtain ⟨w,hw⟩:=card_eq_one.mp h1
           have hwm:w∈N_U v∩D:=hw ▸ mem_singleton_self w
           have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
           have hq_in:q'∈z5 D:=by
            by_contra z132
            have hqw:q' ≠ w:=fun h=> (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
            apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
            exact z181 hv_in hvq' hvw hqw z132 (z10 D hDU (mem_inter.mp hwm).2)
           have h2D:=(z124 D hDU q' hq'P).mp hq_in
           have z135:G.neighborFinset q'∩D⊆{w₁,w₂}:=fun z hz=> by
            obtain ⟨hzq,hzD⟩:=mem_inter.mp hz
            exact hNq'_eq ▸ mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzq⟩
           have heq12:G.neighborFinset q'∩D={w₁,w₂}:=
            eq_of_subset_of_card_le z135 (by rw [card_pair hw21.symm];omega)
           have hw₁D:w₁∈D:=by
            have hm1:w₁∈G.neighborFinset q'∩D:=heq12.symm ▸ (by simp)
            exact (mem_inter.mp hm1).2
           have hw₂D:w₂∈D:=by
            have hm2:w₂∈G.neighborFinset q'∩D:=heq12.symm ▸ (by simp)
            exact (mem_inter.mp hm2).2
           have hww1:w=w₁:=(mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hw₁N,hw₁D⟩)).symm
           subst w
           have z174:w₂∈D.erase w₁:=mem_erase.mpr ⟨hw21,hw₂D⟩
           refine mem_image.mpr ⟨(D.erase w₁).erase w₂,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
           ·intro z hz
            have hzw2:=ne_of_mem_erase hz
            have hzw1:=ne_of_mem_erase (mem_of_mem_erase hz)
            have hzD:=mem_of_mem_erase (mem_of_mem_erase hz)
            have hznN:z∉N_U v:=fun hzN=> hzw1 (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hzN,hzD⟩))
            exact mem_erase.mpr ⟨hzw2,mem_sdiff.mpr ⟨hDsub hzD,hznN⟩⟩
           ·rw [card_erase_of_mem z174,card_erase_of_mem hw₁D,hDr];omega
           ·rw [insert_erase z174,insert_erase hw₁D]
          by_cases hr2:2≤ s.r
          ·simp only [hwk_t,Bool.true_and,decide_eq_true hr2,↓reduceIte]
           refine (card_le_card z18).trans (card_image_le.trans ?_)
           rw [card_powersetCard,card_erase_of_mem (mem_sdiff.mpr ⟨hw₂U,hw₂nN⟩),
            card_sdiff_of_subset z28,card_erase_of_mem hvU,z30,chooseF_eq]
           have z136:n - 1 - (N_U v).card - 1=n - 2 - k:=by change n - 1 - k - 1=n - 2 - k;omega
           rw [z136]
          ·simp only [hwk_t,hr2,decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
           apply Nat.le_of_eq;apply card_eq_zero.mpr;rw [filter_eq_empty_iff]
           intro D hDp ⟨hnc,h1⟩
           obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
           have hDU:D⊆U:=hDsub.trans (erase_subset ..)
           have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
           have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
            ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
           obtain ⟨w,hw⟩:=card_eq_one.mp h1
           have hwm:w∈N_U v∩D:=hw ▸ mem_singleton_self w
           have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
           have z132:q'∉z5 D:=fun hq_in=> by
            have h2D:=(z124 D hDU q' hq'P).mp hq_in
            have hleD:(G.neighborFinset q'∩D).card≤ D.card:=card_le_card inter_subset_right
            omega
           have hqw:q' ≠ w:=fun h=> (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
           apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
           exact z181 hv_in hvq' hvw hqw z132 (z10 D hDU (mem_inter.mp hwm).2)
       have z9:A.card=chooseF (n - 1) s.r:=by
        rw [card_powersetCard,card_erase_of_mem hvU,z30,chooseF_eq]
       unfold delayedF;simp only [one_ne_zero,↓reduceIte]
       have hW:chooseF (n - 1 - k) s.r+(if (wk && decide (2≤ s.r))=true then
         chooseF (n - 2 - k) (s.r - 2) else 0)≤ chooseF (n - 1) s.r:=by
        have hk3:3≤ k:=by omega
        simp only [chooseF_eq]
        split_ifs with hw
        ·have hr2:2≤ s.r:=by simp only [Bool.and_eq_true,decide_eq_true_eq] at hw;exact hw.2
         have e:n - 2 - k=n - 1 - k - 1:=by omega
         rw [e];exact split_EarBridge_choose_two_step_le (by omega) hr2
        ·simp only [add_zero];exact Nat.choose_le_choose _ (by omega)
       rw [z9] at z101;omega
      
      rw [ite_eq_right hj0,ite_eq_left hj1] at huns_jku'
      rw [z166,z170,z164,z168,z165,hj1]
      have hdk:k+1=d:=by omega
      by_cases hov1:(N_U v∩G.neighborFinset q').card=1
      ·
       have hvw1:vweak v=1:=ite_eq_left ⟨hvep,hb0,hj1,q',hq'Pv,hov1⟩
       have hhas2:has2=true:=by
        simp only [has2,List.contains_eq_mem,decide_eq_true_eq]
        have ht2:G.numTrianglesAtVertex q'=2:=by
         rcases z122 q' hq'P with ht2 | ht3
         ·exact ht2
         ·have:=z127 q' hq'P v hvq' ht3;omega
        exact hpiv_list.2.2 2 (mem_image.mpr ⟨q',hq'P,ht2⟩)
       have z90:k+1≤ n - 1:=by
        have hdiff:((G.neighborFinset q').erase v \ N_U v).Nonempty:=by
         apply card_pos.mp
         have hsub:N_U v∩G.neighborFinset q'=N_U v∩(G.neighborFinset q').erase v:=by
          ext w;simp only [mem_inter,mem_erase]
          exact ⟨fun ⟨h1,h2⟩=> ⟨h1,((G.mem_neighborFinset ..).mp (mem_inter.mp h1).1).ne.symm,h2⟩,
           fun ⟨h1,_,h2⟩=> ⟨h1,h2⟩⟩
         have z44:((G.neighborFinset q').erase v).card=2:=by
          rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),(z120 q' hq'P).2]
         have:=card_sdiff_add_card_inter ((G.neighborFinset q').erase v) (N_U v)
         rw [inter_comm,← hsub,hov1,z44] at this;omega
        obtain ⟨w₂,hw₂⟩:=hdiff
        have hw₂U:w₂∈(U.erase v) \ N_U v:=mem_sdiff.mpr
         ⟨mem_erase.mpr ⟨ne_of_mem_erase (mem_sdiff.mp hw₂).1,
          hNq'U (mem_of_mem_erase (mem_sdiff.mp hw₂).1)⟩,(mem_sdiff.mp hw₂).2⟩
        have:=card_pos.mpr ⟨w₂,hw₂U⟩
        rw [card_sdiff_of_subset z28,card_erase_of_mem hvU,z30] at this;omega
       simp only [hhas2,z90,decide_true,Bool.and_self,↓reduceIte,Bool.and_eq_true] at huns_jku'
       have hokW:=huns_jku'.2
       have hcapW:rk.number≤ min (min (chooseF d 2) (chooseF k 2+2)) (chooseF k 2+1):=by
        refine hrk_le.trans (le_min ?_ (by have:=z53 hj1 q' hq'Pv hov1;omega))
        simpa [hj1] using z37
       have hcred:=z57 true (fun h=> Bool.noConfusion h)
       rw [hvw1]
       have hbd:=apply_opt' _ false _ (by simpa [hj1,hdk] using hokW)
        (by simpa [hdk] using hcapW) (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
       have:Int.ofNat (delayedF n s.r k 1 true+(if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0))≤
         Int.ofNat (z4 v):=Int.ofNat_le.mpr hcred
       simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Bool.and_eq_true,decide_eq_true_eq,Nat.cast_ite] at this hbd ⊢;linarith
      ·
       have hov2:(N_U v∩G.neighborFinset q').card=2:=by omega
       have hvw0:vweak v=0:=ite_eq_right fun ⟨_,_,_,q'',hq''Pv,h1⟩=> by
        have hqq:q''=q':=mem_singleton.mp (hq'eq ▸ hq''Pv)
        subst q'';omega
       have hokS:checkEarOpt cert.ranks s.low
         (min (chooseF (k+1) 2) (chooseF k 2+2)) false
         (Int.ofNat (delayedF n s.r k 1 false+(if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0))+
          earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 (if u=2 then 1 else 0))=true:=by
        by_cases hc:has2=true∧k+1≤ n - 1
        ·simp only [hc.1,hc.2,decide_true,Bool.and_self,↓reduceIte,Bool.and_eq_true] at huns_jku'
         simpa [hj1] using huns_jku'.1
        ·have hcf:(has2 && decide (k+1≤ n - 1))=false:=by
          by_cases h1:has2=true
          ·have h2:¬ (k+1≤ n - 1):=fun h=> hc ⟨h1,h⟩
           simp [h1,h2]
          ·simp [Bool.eq_false_iff.mpr h1]
         simp only [hcf,Bool.false_eq_true,↓reduceIte] at huns_jku'
         simpa [hj1] using huns_jku'
       have hcapS:rk.number≤ min (chooseF d 2) (chooseF k 2+2):=by
        refine hrk_le.trans ?_;simpa [hj1] using z37
       have hcred:=z57 false (fun _=> hov2)
       rw [hvw0]
       have hbd:=apply_opt' _ false _ hokS (by simpa [hdk] using hcapS)
        (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
       have:Int.ofNat (delayedF n s.r k 1 false+(if u=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0))≤
         Int.ofNat (z4 v):=Int.ofNat_le.mpr hcred
       simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Bool.and_eq_true,decide_eq_true_eq,Nat.cast_ite] at this hbd ⊢;linarith
     ·
      have hj2:j=2:=by have:j≤(pivots G).card:=card_le_card (filter_subset ..);omega
      have hvw0:vweak v=0:=ite_eq_right fun h=> by omega
      
      have z58:chooseF (n - 1) s.r≤ z4 v:=by
       obtain ⟨q₁,q₂,hq12,hPeq⟩:=card_eq_two.mp hj2
       have hq1P:q₁∈pivots G:=(mem_filter.mp (hPeq ▸ by simp:q₁∈P_v v)).1
       have hq2P:q₂∈pivots G:=(mem_filter.mp (hPeq ▸ by simp:q₂∈P_v v)).1
       have hvq1:G.Adj v q₁:=(mem_filter.mp (hPeq ▸ by simp:q₁∈P_v v)).2
       have hvq2:G.Adj v q₂:=(mem_filter.mp (hPeq ▸ by simp:q₂∈P_v v)).2
       
       have hex3:∃ p₃ p₂,p₃∈pivots G∧p₂∈pivots G∧p₃ ≠ p₂∧
         G.Adj v p₃∧G.Adj v p₂∧
         (N_U v∩G.neighborFinset p₃).card=2∧1≤(N_U v∩G.neighborFinset p₂).card:=by
        have hne_t:G.numTrianglesAtVertex q₁ ≠ G.numTrianglesAtVertex q₂:=
         fun h=> hq12 (hE.inj_counts (z128 hq1P) (z128 hq2P) h)
        rcases z122 q₁ hq1P with ht1 | ht1
        ·have ht2:G.numTrianglesAtVertex q₂=3:=(z122 q₂ hq2P).resolve_left (by omega)
         exact ⟨q₂,q₁,hq2P,hq1P,hq12.symm,hvq2,hvq1,z127 q₂ hq2P v hvq2 ht2,z126 q₁ hq1P v hvq1⟩
        ·exact ⟨q₁,q₂,hq1P,hq2P,hq12,hvq1,hvq2,z127 q₁ hq1P v hvq1 ht1,z126 q₂ hq2P v hvq2⟩
       obtain ⟨p₃,p₂,hp3,hp2,hp32,hvp3,hvp2,hov3,hov2⟩:=hex3
       have hsub:(U.erase v).powersetCard s.r⊆draws.filter (fun D=> z3 v D):=by
        intro D hD
        obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hD
        have hDU:D⊆U:=hDsub.trans (erase_subset ..)
        have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
        have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
         ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU,hDr⟩,?_⟩
        simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
        by_cases hp3_in:p₃∈z5 D
        ·have h2D:=(z124 D hDU p₃ hp3).mp hp3_in
         have z137:N_U v∩G.neighborFinset p₃⊆(G.neighborFinset p₃).erase v:=fun w hw=>
          mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
           (mem_inter.mp hw).2⟩
         have z81:N_U v∩G.neighborFinset p₃=(G.neighborFinset p₃).erase v:=
          eq_of_subset_of_card_le z137 (by
           rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvp3.symm),(z120 p₃ hp3).2];omega)
         have hsubD:G.neighborFinset p₃∩D⊆N_U v∩D:=fun w hw=> by
          obtain ⟨hwp,hwD⟩:=mem_inter.mp hw
          have hwer:w∈(G.neighborFinset p₃).erase v:=mem_erase.mpr ⟨fun h=> hvD (h ▸ hwD),hwp⟩
          rw [← z81] at hwer
          exact mem_inter.mpr ⟨(mem_inter.mp hwer).1,hwD⟩
         obtain ⟨w₁,hw₁,w₂,hw₂,hne⟩:=one_lt_card.mp (show 1 < (N_U v∩D).card by
          have:=card_le_card hsubD;omega)
         exact z181 hv_in ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
          ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
          (z10 D hDU (mem_inter.mp hw₁).2) (z10 D hDU (mem_inter.mp hw₂).2)
        ·by_cases hp2_in:p₂∈z5 D
         ·have h2D:=(z124 D hDU p₂ hp2).mp hp2_in
          obtain ⟨w,hw⟩:=card_pos.mp hov2
          have hwN:=(mem_inter.mp hw).1;have hwp2:=(mem_inter.mp hw).2
          have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
          have hwD:w∈D:=by
           by_contra hwD
           have hsub1:G.neighborFinset p₂∩D⊆(G.neighborFinset p₂).erase v \ {w}:=fun z hz=> by
            obtain ⟨hzp,hzD⟩:=mem_inter.mp hz
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h=> hvD (h ▸ hzD),hzp⟩,
             by simp [show z ≠ w from fun h=> hwD (h ▸ hzD)]⟩
           have hle1:=card_le_card hsub1
           rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw.ne.symm,hwp2⟩)),
            card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvp2.symm),(z120 p₂ hp2).2,
            card_singleton] at hle1
           omega
          have hp3w:p₃ ≠ w:=fun h=> (mem_sdiff.mp (mem_inter.mp hwN).2).2 (h ▸ hp3)
          exact z181 hv_in hvp3 hvw hp3w hp3_in (z10 D hDU hwD)
         ·exact z181 hv_in hvp3 hvp2 hp32 hp3_in hp2_in
       have hle:=card_le_card hsub
       rwa [card_powersetCard,card_erase_of_mem hvU,z30,← chooseF_eq] at hle
      rw [ite_eq_right hj0,ite_eq_right hj1] at huns_jku'
      rw [z166,z170,hvw0,z164,z168,z165]
      have hdk:k+j=d:=by omega
      have hdel2:delayedF n s.r k j false=chooseF (n - 1) s.r:=by
       unfold delayedF;rw [ite_eq_right hj0,ite_eq_right hj1]
      rw [hdel2] at huns_jku'
      have hcap2:rk.number≤ min (chooseF d 2) (chooseF k 2+2*j):=hrk_le.trans z37
      have hbd:=apply_opt' _ false _ (by simpa [hdk] using huns_jku')
       (by simpa [hdk] using hcap2) (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
      have:Int.ofNat (chooseF (n - 1) s.r)≤ Int.ofNat (z4 v):=Int.ofNat_le.mpr z58
      change rk.bound≤ Int.ofNat (z4 v)+earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 (if u=2 then 1 else 0)
      simp only [Int.ofNat_eq_natCast] at this hbd ⊢;linarith
   ·
    have z36:1≤ vb v:=by omega
    
    have z99:s.many=true:=by
     obtain ⟨e,he⟩:=card_pos.mp z36
     have heL:=(mem_filter.mp he).1;have hve:=(mem_filter.mp he).2
     have hne:e ≠ e₁:=fun h=> by
      subst e
      have:v∈({x,y}:Finset α):=hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
      simp only [mem_insert,mem_singleton] at this;exact hvep this
     exact hmany.mpr (by have:=one_lt_card.mpr ⟨e,heL,e₁,he₁,hne⟩;omega)
    have z170:z183 v=1:=ite_eq_left ⟨hvep,z36⟩
    have z172:vweak v=0:=ite_eq_right fun h=> hb0 h.2.1
    have z169:vexc v=0:=by
     by_cases hu:useExc=true
     ·simp only [vexc,hu,↓reduceIte,ite_eq_right hvep]
      split_ifs with c
      ·exact absurd c.1 hb0
      ·rfl
     ·simp [vexc,hu]
    have z165:vc v=if u=2 then 1 else 0:=by
     simp only [vc,hvep,not_false_eq_true,true_and,huv]
    have z63:2≤ d:=by
     have hdeg:G.degree v=d+vb v:=by
      rw [← card_neighborFinset_eq_degree,← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
       hE.ext_eq_ears v hvC]
      have z88:G.neighborFinset v∩core G=coreNeighbors G v:=by
       ext w;simp [coreNeighbors,and_comm]
      rw [z88];change vb v+d=d+vb v;omega
     have hdeg3:=(mem_core G).mp hvC
     have hba:vb v≤ d:=z155.2
     omega
    
    have z152:=(natAll_iff (m - 1) _).mp ((natAll_iff p _).mp hsup_ok j z89) d z65
    have z115:¬ (d < 2∨d < j∨d - j≥ n):=by omega
    rw [ite_eq_right z115] at z152
    have z92:d - j=k:=by omega
    
    have z7 (bRep:ℕ) (hb_mem:bRep∈[1,d])
      (hb_le:vb v≤ bRep) (hb_match:(bRep=1∧vb v=1)∨(bRep=d∧2≤ vb v)):
      rk.bound≤ Int.ofNat (z4 v)+
       earFlowVal cert.prices (vaF v) (Int.ofNat j) (vweak v) (vep v) (z183 v) (vexc v) (vc v):=by
     have hstep:=List.all_eq_true.mp z152 bRep (by simpa [z99] using hb_mem)
     replace hstep:=Bool.and_eq_true_iff.mp hstep
     have hokEx:=hstep.2
     simp only [z99,Bool.not_true,Bool.false_eq_true,↓reduceIte,z92] at hokEx
     have hokU:=(natAll_iff (if 0 < s.q then 2 else 1) _).mp hokEx u z161
     rw [ite_eq_right (by omega:¬ (k < u∨n - 3 < k - u))] at hokU
     
     have z60:
       (if 0 < j∨2≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1)+
       (if u=1 && j=0 && bRep=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)≤
       z4 v:=by
      by_cases hfull:0 < j∨2≤ bRep
      ·have hgf:(u=1 && j=0 && bRep=1 && 0 < s.r)=false:=by
        rcases hfull with hj | hb2
        ·have:decide (j=0)=false:=by simp [show j ≠ 0 by omega]
         simp [this]
        ·have:decide (bRep=1)=false:=by simp [show bRep ≠ 1 by omega]
         simp [this]
       rw [ite_eq_left hfull,ite_eq_right (by simp [hgf]),add_zero]
       refine z62 v hvU z36 ?_
       rcases hfull with hj | hb2
       ·exact Or.inl hj
       ·rcases hb_match with ⟨rfl,_⟩ | ⟨_,h2⟩
        ·omega
        ·exact Or.inr h2
      ·rw [ite_eq_right hfull]
       have hj0:j=0:=by omega
       have z34:bRep=1:=by rcases hb_match with ⟨rfl,_⟩ | ⟨_,_⟩ <;> omega
       have hdk:d=k:=by omega
       rw [hdk]
       unfold covF;simp only [show ¬ (2≤(1:ℕ)) by decide,↓reduceIte]
       obtain ⟨e,he⟩:=card_pos.mp z36
       have heL:=(mem_filter.mp he).1;have hve:=(mem_filter.mp he).2
       have z75:e ≠ e₁:=fun h=> by
        subst e
        have:v∈({x,y}:Finset α):=hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
        simp only [mem_insert,mem_singleton] at this;exact hvep this
       let A:=(U.erase v).powersetCard s.r
       let F0:=A.filter fun D=> ¬ z3 v D
       
       have z15:∀ D∈F0,N_U v∩D=∅:=fun D hD=> by
        obtain ⟨hDp,hnc⟩:=mem_filter.mp hD
        obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
        have hDU:D⊆U:=hDsub.trans (erase_subset ..)
        have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
        by_contra hne
        obtain ⟨w,hw⟩:=nonempty_iff_ne_empty.mpr hne
        have hwN:=(mem_inter.mp hw).1;have hwD:=(mem_inter.mp hw).2
        have hvw:=(G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
        have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
         ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
        have z76:e∉z5 D:=z79 D hDU hvU hvD heL hve (fun h=> (z75 h).elim)
        have hew:e ≠ w:=fun h=> ((mem_lowTri G).mp heL).1 (h ▸ (mem_sdiff.mp (hDU hwD)).1)
        apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
        exact z181 hv_in hve hvw hew z76 (z10 D hDU hwD)
       have hpart:(A.filter fun D=> z3 v D).card+F0.card=chooseF (n - 1) s.r:=by
        rw [card_filter_add_card_filter_not,card_powersetCard,card_erase_of_mem hvU,z30,chooseF_eq]
       have z55:(A.filter fun D=> z3 v D).card≤ z4 v:=
        card_le_card fun D hD=> mem_filter.mpr ⟨mem_powersetCard.mpr
         ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
          (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩,(mem_filter.mp hD).2⟩
       by_cases hu1r:u=1∧0 < s.r
       ·simp only [hu1r.1,hj0,z34,hu1r.2,decide_true,Bool.and_self,↓reduceIte]
        obtain ⟨a,b,_,haN,hbU,hbN,hva,_,hswap_out⟩:=z157 hu1r.1
        have z16:F0⊆(((U.erase v) \ N_U v).erase b).powersetCard s.r:=by
         intro D hD
         have hdisj:=z15 D hD
         obtain ⟨hDp,hnc⟩:=mem_filter.mp hD
         obtain ⟨hDsub,hDr⟩:=mem_powersetCard.mp hDp
         have hDU:D⊆U:=hDsub.trans (erase_subset ..)
         have hvD:v∉D:=fun h=> (mem_erase.mp (hDsub h)).1 rfl
         have hbD:b∉D:=fun hbD=> by
          have haD:a∉D:=fun haD=> notMem_empty a (hdisj ▸ mem_inter.mpr ⟨haN,haD⟩)
          have hv_in:v∈z5 D:=(z102 D hDU v hvU).mpr
           ⟨hvD,fun h=> hvy h.1,fun h=> hvx h.1⟩
          have z76:e∉z5 D:=z79 D hDU hvU hvD heL hve (fun h=> (z75 h).elim)
          have hea:e ≠ a:=fun h=> ((mem_lowTri G).mp heL).1 (h ▸ (mem_sdiff.mp (mem_inter.mp haN).2).1)
          apply hnc;simp only [z3,ite_eq_right hvx,ite_eq_right hvy]
          exact z181 hv_in hve hva hea z76 (hswap_out D hDU haD hbD)
         exact mem_powersetCard.mpr ⟨fun w hwD=> mem_erase.mpr ⟨fun h=> hbD (h ▸ hwD),
          mem_sdiff.mpr ⟨hDsub hwD,fun hwN=> notMem_empty w (hdisj ▸ mem_inter.mpr ⟨hwN,hwD⟩)⟩⟩,hDr⟩
        have hle:=card_le_card z16
        rw [card_powersetCard,card_erase_of_mem (mem_sdiff.mpr ⟨hbU,hbN⟩),
         card_sdiff_of_subset z28,card_erase_of_mem hvU,z30] at hle
        have z136:n - 1 - (N_U v).card - 1=n - 2 - k:=by change n - 1 - k - 1=n - 2 - k;omega
        rw [z136] at hle
        have hpas:(n - 1 - k).choose s.r=(n - 2 - k).choose s.r+(n - 2 - k).choose (s.r - 1):=by
         have hpos1:1≤ n - 1 - k:=by
          have:=card_pos.mpr ⟨b,mem_sdiff.mpr ⟨hbU,hbN⟩⟩
          rw [card_sdiff_of_subset z28,card_erase_of_mem hvU,z30] at this
          change 0 < n - 1 - k at this;omega
         obtain ⟨r',hr'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:s.r ≠ 0)
         have heq:n - 1 - k=(n - 2 - k)+1:=by omega
         rw [hr',heq,Nat.choose_succ_succ];simp only [Nat.succ_sub_one,Nat.succ_eq_add_one];omega
        have hmono:=Nat.choose_le_choose s.r (show n - 1 - k≤ n - 1 by omega)
        simp only [chooseF_eq] at hpart ⊢;omega
       ·have hcf:(u=1 && j=0 && bRep=1 && 0 < s.r)=false:=by
         by_cases h1:u=1
         ·have h2:¬ (0 < s.r):=fun h=> hu1r ⟨h1,h⟩
          simp [h1,h2]
         ·simp [h1]
        simp only [hcf,Bool.false_eq_true,↓reduceIte,add_zero]
        have hsub:F0⊆A.filter (fun D=> N_U v∩D=∅):=fun D hD=>
         mem_filter.mpr ⟨(mem_filter.mp hD).1,z15 D hD⟩
        have hle:F0.card≤ chooseF (n - 1 - k) s.r:=by
         refine (card_le_card hsub).trans ?_
         rw [split_EarBridge_card_powersetCard_disj z28,card_sdiff_of_subset z28,
          card_erase_of_mem hvU,z30,chooseF_eq]
        omega
     have z41:rk.number≤ chooseF k 2+2*j+bRep:=by
      have:=z155.1;change G.numTrianglesAtVertex v=(coreTri G v).card+vb v at this;omega
     rw [z166,z170,z172,z164,z169,z165]
     have hbd:=apply_opt' _ false _ hokU z41 (fun hlt hr2=> (hvep (z97 hlt hr2)).elim)
     have:Int.ofNat ((if 0 < j∨2≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1)+
       (if u=1 && j=0 && bRep=1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0))≤
       Int.ofNat (z4 v):=Int.ofNat_le.mpr z60
     change rk.bound≤ Int.ofNat (z4 v)+
      earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 1 0 (if u=2 then 1 else 0)
     simp only [Int.ofNat_eq_natCast,Nat.cast_add] at this hbd ⊢;linarith
    by_cases hb1:vb v=1
    ·exact z7 1 (by simp) hb1.le (Or.inl ⟨rfl,hb1⟩)
    ·exact z7 d (by simp) z155.2 (Or.inr ⟨rfl,by omega⟩)
 
 have z38:List.Forall₂ (fun rk v=> rk.bound≤ Int.ofNat (z4 v)+
   earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
    (vep v) (z183 v) (vexc v) (vc v)) cert.ranks vs:=by
  have z103:∀ {l₁:List Rank} {l₂:List α},
    List.Forall₂ (fun rk v=> rk.number≤ G.numTrianglesAtVertex v∧
     (rk.number=2→(2:ℕ)∈U.image G.numTrianglesAtVertex→ G.numTrianglesAtVertex v=2)) l₁ l₂→
    (∀ rk∈l₁,rk∈cert.ranks)→(∀ v∈l₂,v∈U)→
    List.Forall₂ (fun rk v=> rk.bound≤ Int.ofNat (z4 v)+
     earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
      (vep v) (z183 v) (vexc v) (vc v)) l₁ l₂:=by
   intro l₁ l₂ h
   induction h with
   | nil=> intros;exact .nil
   | @cons rk v t₁ t₂ hrv _ ih=>
    intro h1 h2
    exact .cons (z167 rk v (h1 rk List.mem_cons_self) (h2 v List.mem_cons_self) hrv.1 hrv.2)
     (ih (fun r hr=> h1 r (List.mem_cons_of_mem _ hr)) (fun w hw=> h2 w (List.mem_cons_of_mem _ hw)))
  exact z103 hvs_f2 (fun _ h=> h) (fun v hv=> by have h:=List.mem_toFinset.mpr hv;rw [hvs_set] at h;exact h)
 have z147:cert.ranks.foldl (fun acc rk=> acc+rk.bound) (0:ℤ)≤
   Int.ofNat (∑ v∈U,z4 v)+earChargeSum cert.prices s.goal:=by
  have z87:∀ (L:List Rank) (init:ℤ),
    L.foldl (fun acc rk=> acc+rk.bound) init=init+(L.map Rank.bound).sum:=by
   intro L;induction L with
   | nil=> intro init;simp
   | cons hd tl ih=> intro init;simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];omega
  rw [z87,zero_add]
  have z148:∀ {l₁:List Rank} {l₂:List α} (f:α→ℤ),
    List.Forall₂ (fun rk v=> rk.bound≤ f v) l₁ l₂→
    (l₁.map Rank.bound).sum≤(l₂.map f).sum:=by
   intro l₁ l₂ f h;induction h with
   | nil=> simp
   | cons hab _ ih=> simp only [List.map_cons,List.sum_cons];omega
  let f:α→ℤ:=fun v=> Int.ofNat (z4 v)+
   earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
    (vep v) (z183 v) (vexc v) (vc v)
  have hle1:(cert.ranks.map Rank.bound).sum≤(vs.map f).sum:=z148 f z38
  have hle2:(vs.map f).sum=∑ v∈U,f v:=by
   have hU_eq:U=vs.toFinset:=hvs_set.symm
   rw [hU_eq,List.sum_toFinset _ hvs_nd]
  rw [hle2] at hle1
  simp only [f,Finset.sum_add_distrib] at hle1
  have hcast:∑ v∈U,Int.ofNat (z4 v)=Int.ofNat (∑ v∈U,z4 v):=by
   simp [Int.ofNat_eq_natCast]
  rw [hcast] at hle1
  linarith
 have z100:s.bonus+Int.ofNat (∑ v∈U,z4 v)≤0:=by
  unfold EarSpec.bonus
  have h1:Int.ofNat (p*pickF n s.r+(if s.many then 2 else 1)*
    (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2))+∑ v∈U,z4 v)≤
    Int.ofNat (chooseF n s.r*(s.h/2)):=Int.ofNat_le.mpr z149
  simp only [Int.ofNat_eq_natCast] at h1 ⊢
  dsimp only [m,p,n] at h1 ⊢
  push_cast at h1 ⊢
  linarith
 linarith






end Helpers
end WrittenOnTheWallII.GraphConjecture384b.EarBridge
