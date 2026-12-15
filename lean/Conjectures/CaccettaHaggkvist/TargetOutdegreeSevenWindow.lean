import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow.Layers

namespace Shen
namespace Five
open Finset
open scoped Classical
open Shen.High (revWalk source shave)
open Shen.Six (volumes back revNear wave wNear wUp wStep feeZero shellInside)
open Shen.Mid (fee feeAdd)
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}


lemma expFour (h : Nice S R 5) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 5)
    (small : (ball S R x (i+2)).card ≤ 4*((5+1)/2)) :
    4 ≤ (shell S R x (i+1)).card ∨ 2*4 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*4 := by
    have hn : ¬ 2*4 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩

  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  have ll := Shen.High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
    (shen (by decide) (by decide))
  rw [Nat.sub_zero,Nat.sub_zero] at ll
  have hy : Y.card ≤ 3 := Nat.le_of_not_gt (fun e => no (.inl e))
  by_cases e : Y.card ≤ 1
  · rw [show Y.card-1=0 by omega,Nat.mul_zero] at ll;omega
  have hh : Y.card = 2 ∨ Y.card = 3 := by omega
  rcases hh with t|t <;> rw [t] at ll <;>
    simp only [show 2-1=(1:ℕ) by decide,show 3-1=(2:ℕ) by decide,show 4-1=(3:ℕ) by decide] at ll <;> omega

lemma layerFour (h : Nice S R 5) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 5)
    (small : (ball S R x (i+1)).card ≤ 4*((5+1)/2)) :
    1 + 4*(i+1) + ((shell S R x i).card-4) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 4 (i+1)]
    rcases expFour h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFour (h : Nice S R 5) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (5+1)/2) :
    1 + 4*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 4*((5+1)/2)
  · have := layerFour h sp hx (by omega) small; omega
  omega

lemma pairsFour (h : Nice S R 5) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (du : i+1+(j+1) = 5) (qi : i+1 ≤ (5+1)/2) (qj : j+1 ≤ (5+1)/2) :
    4 * 5 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFour h sp hx qi) (coverFour h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma four (h : Nice S R 5) (od : ∀ v ∈ S, 4 ≤ (R v).card) :
    4 * 5 < S.card := by
  exact pairsFour (i:=5/2-1) (j:=5-(5/2)-1) h od (by omega) (by omega) (by omega)


lemma trimFee (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 6-Y.card) (hy : Y.card ≤ 6) (jc : j ≤ 4) :
    15 < X.card - j + ((D.card-j)*(Y.card-4) + fee R D U - 1) := by
  let A := X \ U
  let B := D \ U
  let T := fun v => R v ∩ A
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : B.card = D.card - j := by rw [show B = D \ U from rfl,card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have ba : B ⊆ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have outer : ∀ v ∈ A, v ∉ B → 3 ≤ (T v).card := by
    intro v hv nv
    have vz : v ∉ D := fun vd => nv (mem_sdiff.mpr ⟨vd,(mem_sdiff.mp hv).2⟩)
    have le : R v ⊆ T v ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 vz hw,wu⟩⟩))
    have bd := (card_le_card le).trans (card_union_le _ _)
    have := sp _ (ins hv)
    omega
  have inner : ∀ v ∈ B, 7 ≤ (T v).card + (R v ∩ U).card + Y.card := by
    intro v hv
    have sub : R v ⊆ (T v ∪ (R v ∩ U)) ∪ Y := by
      intro w hw
      rcases mem_union.mp (thin v (mem_sdiff.mp (ba hv)).1 hw) with t|t
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        by_cases wu : w ∈ U
        · exact .inr (mem_inter.mpr ⟨hw,wu⟩)
        exact .inl (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨t,wu⟩⟩)
      · exact mem_union.mpr (.inr t)
    exact (sp _ (ins (ba hv))).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
  have atmost : ∀ v ∈ B, (R v ∩ U).card ≤ fee R D U := by
    intro v hv
    exact single_le_sum (s:=B) (f:= fun w => (R w ∩ U).card) (by intros;omega) hv
  have apos : ∀ v ∈ A, (T v).Nonempty := by
    intro v hv
    apply card_pos.mp
    by_cases vd : v ∈ B
    · have := inner v vd
      have := atmost v vd
      omega
    have := outer v hv vd;omega
  have subN := h.subset ins an apos
  have dc : debt A T 3 ≤ (D.card-j)*(Y.card-4) + fee R D U := by
    have eq : ∑ v ∈ B, (3-(T v).card) = debt A T 3 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 3-(T v).card ≤ (Y.card-4) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=3) (L:=5) (by decide) (by decide) A T subN
  unfold rank at bound
  omega


lemma revNice (h : Nice S R L) (ds : D ⊆ S) (dn : D.Nonempty)
    (pos : ∀ v ∈ D, (back D R v).Nonempty) :
    Nice D (back D R) L := by
  refine ⟨dn,pos,fun _ _ => filter_subset _ _,?_⟩
  intro v hv d a b w
  exact h.2.2.2 _ (ds hv) d a b (revWalk _ w (fun _ _ t => (mem_filter.mp t).2))

lemma revNear (n : Near (back D R) i x y) : Near R i y x := by
  obtain ⟨d,hd,w⟩ := n
  exact ⟨d,hd,revWalk _ w (fun _ _ t => (mem_filter.mp t).2)⟩

lemma isolate (h : Nice S R 5) (ds : D ⊆ S)
    (xD : x ∈ D)
    (xy : y ∈ R x) (r : ℕ) (ry : Near R r y z)
    (ip : i+r+2 ≤ 5) : Disjoint (R z) (ball D (back D R) x i) := by
  apply disjoint_left.mpr
  intro u hu ub
  obtain ⟨s,hs,v⟩ := revNear (mem_filter.mp ub).2
  obtain ⟨a,ha,w⟩ := ry
  exact h.2.2.2 x (ds xD) (1+a+1+s) (by omega) (by omega)
    ((((edge xy).join w).join (edge hu)).join v)

lemma cyclicLow (h : Nice S R 5) (ds : D ⊆ S) (dc : D.card = 6)
    (hd : Nice D (back D R) 5) (xD : x ∈ D) : (R x ∩ D).card ≤ 1 := by
  let P := ball D (back D R) x 4
  have le : 5 ≤ P.card := volumes hd xD (by decide : 4 ≤ 5)
  have dis : Disjoint (R x ∩ D) P := by
    apply disjoint_left.mpr
    intro y hy yb
    obtain ⟨s,hs,v⟩ := revNear (mem_filter.mp yb).2
    exact h.2.2.2 x (ds xD) (1+s) (by omega) (by omega)
      ((edge (mem_inter.mp hy).1).join v)
  have b := card_le_card (show (R x ∩ D) ∪ P ⊆ D from
    union_subset inter_subset_right (filter_subset _ _))
  rw [card_union_of_disjoint dis] at b
  omega

lemma cyclicBackLow (h : Nice S R 5) (ds : D ⊆ S) (dc : D.card = 6)
    (hd : Nice D (back D R) 5) (xD : x ∈ D) : (back D R x).card ≤ 1 := by
  have od : ∀ v ∈ D, (R v ∩ D).Nonempty := by
    intro v hv
    by_contra no
    have b : (D.erase v).card = 5 := by rw [card_erase_of_mem hv,dc]
    have t : Nice (D.erase v) (back D R) 5 := by
      refine ⟨card_pos.mp (by omega),fun u hu => hd.2.1 _ (mem_erase.mp hu).2,?_,
        fun u hu => hd.2.2.2 _ (mem_erase.mp hu).2⟩
      intro u hu w hw
      obtain ⟨wd,uw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨by intro e;subst w;exact no ⟨u,mem_inter.mpr
        ⟨uw,(mem_erase.mp hu).2⟩⟩,wd⟩
    have := t.growth;omega
  let T := fun v => R v ∩ D
  let P := ball D T x 4
  have n := h.subset ds hd.1 od
  have le : 5 ≤ P.card := volumes n xD (by decide : 4 ≤ 5)
  have dis : Disjoint (back D R x) P := by
    apply disjoint_left.mpr
    intro y hy yb
    obtain ⟨s,hs,v⟩ := (mem_filter.mp yb).2
    exact n.2.2.2 x xD (s+1) (by omega) (by omega)
      (v.join (edge (mem_inter.mpr ⟨(mem_filter.mp hy).2,xD⟩)))
  have b := card_le_card (show (back D R x) ∪ P ⊆ D from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at b
  omega
lemma secondSource (h : Nice S R 5) (ds : D ⊆ S) (dc : D.card ≤ 10) (dn : D.Nonempty) :
    ∃ u ∈ D, (D.filter (fun v => u ∈ R v)).card ≤ 1 := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have od : ∀ x ∈ D, 2 ≤ (A x).card :=
    fun x hx => Nat.lt_of_not_ge (fun t => no ⟨x,hx,t⟩)
  have good : Nice D A 5 := by
    refine ⟨dn,fun x hx => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (od x hx)),
      fun _ _ => filter_subset _ _,?_⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have eq : debt D A 2 = 0 :=
    sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (od _ hx))
  have := shen (k:=2) (L:=5) (by decide) (by decide) D A good
  rw [rank,eq] at this;omega

lemma feePair (R : V → Finset V) (D : Finset V) (u v : V)
    (a : ∀ x ∈ D, u ∈ R x → x = v)
    (b : (back (D.erase u) R v).card ≤ 1) :
    fee R D {v,u} ≤ 1 := by
  have sub : D \ {v,u} ⊆ D.erase u := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2
      (mem_insert_of_mem (mem_singleton.mpr e)),(mem_sdiff.mp hx).1⟩
  apply le_trans _ b
  unfold back
  rw [card_filter]
  unfold fee
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros;omega))
  apply sum_le_sum
  intro x hx
  have xu : u ∉ R x := fun hu => (mem_sdiff.mp hx).2
    (mem_insert.mpr (.inl (a x (mem_sdiff.mp hx).1 hu)))
  by_cases z : v ∈ R x
  · rw [ite_eq_left z]
    have sb : R x ∩ {v,u} ⊆ {v} := by
      intro y hy
      obtain ⟨t,w⟩ := mem_inter.mp hy
      exact mem_singleton.mpr ((mem_insert.mp w).resolve_right
        (fun e => xu (mem_singleton.mp e ▸ t)))
    exact (card_le_card sb).trans (by simp)
  have e : R x ∩ {v,u} = ∅ := by
    ext y
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨t,rfl|rfl⟩
    · exact z t
    · exact xu t
  rw [e,card_empty];omega

lemma freeOne (h : Nice S R 5) (ds : D ⊆ S) (us : U ⊆ D)
    (bd : (D \ U).card ≤ 5) (lt : U.card < D.card) :
    ∃ W ⊆ D, W.card = U.card+1 ∧ fee R D W ≤ fee R D U := by
  have hc := card_sdiff_of_subset us
  obtain ⟨u,hu,f⟩ := source h (sdiff_subset.trans ds) bd (card_pos.mp (by omega))
  obtain ⟨ud,uu⟩ := mem_sdiff.mp hu
  have e : (D \ U).filter (fun v => u ∈ R v) = ∅ := by
    ext v
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun t => f v t.1 t.2
  have fee' := feeAdd R D U u
  rw [e,card_empty,Nat.add_zero] at fee'
  exact ⟨insert u U,insert_subset ud us,card_insert_of_notMem uu,fee'⟩

lemma pairEight (h : Nice S R 5) (ds : D ⊆ S) (dc : D.card = 7) :
    ∃ W ⊆ D, W.card = 2 ∧ fee R D W ≤ 1 := by
  obtain ⟨u,ud,le⟩ := secondSource h ds (by omega) (card_pos.mp (by omega))
  have ec : (D.erase u).card = 6 := by rw [card_erase_of_mem ud,dc]
  have e : D \ {u} = D.erase u := by ext; simp [and_comm]
  have su : ({u} : Finset V) ⊆ D := singleton_subset_iff.mpr ud
  have os : fee R D {u} ≤ 1 := by
    have hd := feeAdd R D ∅ u
    have nz : fee R D ∅ = 0 := by simp [fee]
    rw [nz,Nat.zero_add,sdiff_empty] at hd
    exact hd.trans le
  by_cases alive : ∀ v ∈ D.erase u, (back (D.erase u) R v).Nonempty
  · have ny := revNice h ((erase_subset _ _).trans ds) (card_pos.mp (by omega)) alive
    obtain ⟨v,vd,hv⟩ : ∃ v ∈ D.erase u, ∀ x ∈ D, u ∈ R x → x = v := by
      by_cases yes : ∃ v ∈ D, u ∈ R v
      · obtain ⟨v,vd,uv⟩ := yes
        have ne : v ≠ u := by rintro rfl;exact h.2.2.2 _ (ds vd) 1 (by decide) (by decide) (edge uv)
        exact ⟨v,mem_erase.mpr ⟨ne,vd⟩,fun x xd ux =>
          card_le_one.mp le x (mem_filter.mpr ⟨xd,ux⟩) v (mem_filter.mpr ⟨vd,uv⟩)⟩
      obtain ⟨v,vd⟩ := ny.1
      exact ⟨v,vd,fun x xd ux => False.elim (yes ⟨x,xd,ux⟩)⟩
    obtain ⟨neq,vd'⟩ := mem_erase.mp vd
    exact ⟨{v,u},insert_subset vd' su,by simp [neq],
      feePair _ _ _ _ hv (cyclicBackLow h ((erase_subset _ _).trans ds) ec ny vd)⟩
  obtain ⟨v,neg⟩ := not_forall.mp alive
  have vd : v ∈ D.erase u := by by_contra n;exact neg (fun a => False.elim (n a))
  have z : back (D.erase u) R v = ∅ := not_nonempty_iff_eq_empty.mp (fun a => neg (fun _ => a))
  obtain ⟨neq,vd'⟩ := mem_erase.mp vd
  have add := feeAdd R D {u} v
  unfold back at z
  rw [e,z,card_empty,Nat.add_zero] at add
  exact ⟨{v,u},insert_subset vd' su,by simp [neq],add.trans os⟩

structure Patch (S : Finset V) (R : V → Finset V) (X D Y : Finset V) : Prop where
  h : Nice S R 5
  sp : ∀ v ∈ S, 7 ≤ (R v).card
  sb : X ⊆ S
  dx : D ⊆ X
  ne : X.Nonempty
  thin : ∀ v ∈ X, R v ⊆ X ∪ Y
  old : ∀ v ∈ X, v ∉ D → R v ⊆ X
  hy : Y.card ≤ 6

lemma Patch.inside (p : Patch S R X D Y) (vx : x ∈ X) :
    7 ≤ (R x ∩ X).card + Y.card := by
  have su : R x ⊆ (R x ∩ X) ∪ Y := by
    intro w hw
    rcases mem_union.mp (p.thin x vx hw) with a|b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,a⟩))
    exact mem_union.mpr (.inr b)
  exact (p.sp _ (p.sb vx)).trans ((card_le_card su).trans (card_union_le _ _))

lemma Patch.pos (p : Patch S R X D Y) (v : V) (vx : v ∈ X) :
    (R v ∩ X).Nonempty := by
  have := p.inside vx
  have := p.hy
  exact card_pos.mp (by omega)

lemma ballPatch (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 5) (hy : (shell S R x (i+1)).card ≤ 6) :
    Patch S R ((ball S R x (i+1)).erase x) (shell S R x i) (shell S R x (i+1)) := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  exact ⟨h,sp,sx,dx,ne,thin,old,hy⟩

lemma wInside (h : Nice S R 5) (ys : Y ⊆ S) (i : ℕ) : wave R Y i ⊆ S := by
  induction i with
  | zero => exact ys
  | succ i ih =>
    intro x hx
    rw [wave] at hx
    rcases mem_union.mp hx with a|b
    · exact ih a
    obtain ⟨v,hv,w⟩ := mem_biUnion.mp b
    exact h.2.2.1 _ (ih hv) w

lemma wPatch (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ)
    (sm : (wave R Y (i+1+1)).card ≤ (wave R Y (i+1)).card+6) :
    Patch S R (wave R Y (i+1)) (wave R Y (i+1) \ wave R Y i)
      (wave R Y (i+1+1) \ wave R Y (i+1)) := by
  have ne : ∀ j, (wave R Y j).Nonempty := by
    intro j
    induction j with
    | zero => exact yn
    | succ j ih => exact ih.mono (wUp _ _ _)
  refine ⟨h,sp,wInside h ys _,sdiff_subset,ne _,?_,?_,?_⟩
  · intro v hv w hw
    by_cases t : w ∈ wave R Y (i+1)
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  · intro v hv nv
    have t : v ∈ wave R Y i := by
      by_contra no
      exact nv (mem_sdiff.mpr ⟨hv,no⟩)
    exact wStep v t
  rw [card_sdiff_of_subset (wUp _ _ _)]
  omega



lemma transCard (s : X ⊆ S) (h : Nice S R 5) (t : X.Nonempty)
    (a : ∀ v ∈ S, k ≤ (R v).card) (r : ∀ v ∈ X, R v ⊆ X ∪ Y) :
    (k ≤ Y.card+1 ∨ 10 < X.card) ∧ (k ≤ Y.card+2 ∨ 15 < X.card) ∧
    (k ≤ Y.card+3 ∨ 20 < X.card) := by
  have le : ∀ v ∈ X, k ≤ (R v ∩ X).card + Y.card := by
    intro v hv
    have d : R v ⊆ (R v ∩ X) ∪ Y := by
      intro w hw
      rcases mem_union.mp (r _ hv hw) with e|e
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,e⟩))
      exact mem_union.mpr (.inr e)
    exact (a _ (s hv)).trans ((card_le_card d).trans (card_union_le _ _))
  by_cases q : k ≤ Y.card+1
  · omega
  have good := h.subset s t (fun v hv => card_pos.mp (by have := le v hv;omega))
  have e2 : debt X (fun v => R v ∩ X) 2 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := le v hv;omega))
  have b2 := shen (k:=2) (L:=5) (by decide) (by decide) X _ good
  rw [rank,e2] at b2
  by_cases q : k ≤ Y.card+2
  · omega
  have e3 : debt X (fun v => R v ∩ X) 3 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := le v hv;omega))
  have b3 := shen (k:=3) (L:=5) (by decide) (by decide) X _ good
  rw [rank,e3] at b3
  by_cases q : k ≤ Y.card+3
  · omega
  have := four good (fun v hv => by have := le v hv;omega)
  omega

lemma base (h : Nice S R 5) (a : ∀ v ∈ S, k ≤ (R v).card) (hx : x ∈ S)
    (hi : i+2 ≤ 5) :
    (k ≤ (shell S R x (i+1)).card + 1 ∨ 12 ≤ (ball S R x (i+1)).card) ∧
    (k ≤ (shell S R x (i+1)).card + 2 ∨ 17 ≤ (ball S R x (i+1)).card) ∧
    (k ≤ (shell S R x (i+1)).card + 3 ∨ 22 ≤ (ball S R x (i+1)).card) := by
  let X := (ball S R x (i+1)).erase x
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have back : w ≠ x := by
      intro e
      subst w
      have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
      exact (mem_erase.mp hv).1 eq.symm
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have c : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx _)
  have t := transCard sx h ne a thin
  unfold Y at t
  omega


lemma base2 (h : Nice S R 5) (a : ∀ v ∈ S, k ≤ (R v).card) (hx : x ∈ S) (km : k ≤ 7) :
    2*k ≤ (ball S R x 2).card := by
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have deg := a _ hx
  have t := base (i:=0) h a hx (by decide)
  simp only [Nat.reduceAdd] at t
  omega

lemma five (h : Nice S R 5) (a : ∀ v ∈ S, 5 ≤ (R v).card) : 23 ≤ S.card := by
  have low := sum_le_sum (s:=S) (fun x hx => Nat.add_le_add (base2 h a hx (by decide))
    (show 14 ≤ (ball S R x 3).card from by
      have q := base2 h a hx (by decide)
      have t := base (i:=1) h a hx (by decide)
      have r := numShell S R x 2
      simp only [Nat.reduceAdd] at t r
      omega))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R 3] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx (by decide : 2+3 ≤ 5))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma weak (h : Nice S R 5) (a : ∀ v ∈ S, 7 ≤ (R v).card) : 27 ≤ S.card := by
  have low := sum_le_sum (s:=S) (fun x hx => Nat.add_le_add (base2 h a hx (by decide))
    (base2 h a hx (by decide)))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx (by decide : 2+2 ≤ 5))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma Patch.fourCut (p : Patch S R X D Y) (dc : 4 ≤ D.card) (dl : D.card ≤ 7)
    (yc : Y.card ≤ 5) :
    15 < X.card-4 + ((D.card-4)*(Y.card-4)+1-1) := by
  obtain ⟨U,us,nu,fee1⟩ : ∃ U ⊆ D, U.card = 2 ∧ fee R D U ≤ 1 := by
    by_cases e : D.card = 7
    · exact pairEight p.h (p.dx.trans p.sb) e
    obtain ⟨u,ud,le⟩ := secondSource p.h (p.dx.trans p.sb) (by omega) (card_pos.mp (by omega))
    have sub := singleton_subset_iff.mpr ud
    have f : fee R D {u} ≤ 1 := by
      have hd := feeAdd R D ∅ u
      have nz : fee R D ∅ = 0 := by simp [fee]
      rw [nz,Nat.zero_add,sdiff_empty] at hd
      exact hd.trans le
    obtain ⟨U,us,nu,le⟩ := freeOne p.h (p.dx.trans p.sb) sub
      (by rw [card_sdiff_of_subset sub,card_singleton];omega) (by rw [card_singleton];omega)
    exact ⟨U,us,by rw [card_singleton] at nu;omega,le.trans f⟩
  obtain ⟨W,ws,nw,wf⟩ := freeOne p.h (p.dx.trans p.sb) us
    (by rw [card_sdiff_of_subset us];omega) (by omega)
  obtain ⟨Q,qs,nq,qf⟩ := freeOne p.h (p.dx.trans p.sb) ws
    (by rw [card_sdiff_of_subset ws];omega) (by omega)
  have low := trimFee p.h p.sp p.sb p.dx p.ne p.pos p.thin p.old qs
    (show Q.card = 4 by omega) (by omega) p.hy (by decide)
  omega


lemma wD (h : Nice S R 5) (_ys : Y ⊆ S) (xs : X ⊆ S) (t : i + 2 ≤ 5)
    (q : ∀ v ∈ X, ∀ y ∈ Y, ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d v y) :
    Disjoint X (wave R Y i) := by
  apply disjoint_left.mpr
  intro v vx vw
  obtain ⟨y,hy,r,lr,ry⟩ := wNear vw
  obtain ⟨d,dp,dl,dw⟩ := q v vx y hy
  exact h.2.2.2 _ (xs vx) (d+r) (by omega) (by omega) (dw.join ry)

lemma wInc (R : V → Finset V) (f : D ⊆ wave R Y 1) (i : ℕ) :
    wave R D i ⊆ wave R Y (i+1) := by
  induction i with
  | zero => exact f
  | succ i ih =>
    intro v hv
    rw [wave] at hv
    rcases mem_union.mp hv with l|r
    · exact wUp _ _ _ (ih l)
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp r
    exact wStep u (ih hu) e

lemma wTrans (h : Nice S R 5) (a : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ) :
    ((wave R Y i).card + 6 ≤ (wave R Y (i+1)).card ∨ 11 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 5 ≤ (wave R Y (i+1)).card ∨ 16 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 4 ≤ (wave R Y (i+1)).card ∨ 21 ≤ (wave R Y i).card) := by
  have ne : (wave R Y i).Nonempty := by
    induction i with
    | zero => exact yn
    | succ i ih => exact ih.mono (wUp _ _ _)
  have d : ∀ v ∈ wave R Y i, R v ⊆ wave R Y i ∪ (wave R Y (i+1) \ wave R Y i) := by
    intro v hv w hw
    by_cases t : w ∈ wave R Y i
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  have b := transCard (wInside h ys i) h ne a d
  rw [card_sdiff_of_subset (wUp _ _ _)] at b
  omega

lemma wStart (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6)
    (m : (wave R Y 1).card ≤ 12) :
    ∃ Z ⊆ wave R Y 1, Z.card = 6 ∧ ∀ v ∈ Y, Z ⊆ R v := by
  let Z := wave R Y 1 \ Y
  have yn := card_pos.mp (by omega : 0 < Y.card)
  have sub : Y ⊆ wave R Y 1 := wUp R Y 0
  have s : Z.card = (wave R Y 1).card - Y.card := card_sdiff_of_subset sub
  have b := wTrans h sp ys yn 0
  have low : 12 ≤ (wave R Y 1).card := by
    have bb : Y.card + 6 ≤ (wave R Y 1).card ∨ 11 ≤ Y.card := b.1
    omega
  have near : ∀ v ∈ Y, 7 ≤ (R v ∩ Y).card + (R v ∩ Z).card := by
    intro v hv
    have sub : R v ⊆ (R v ∩ Y) ∪ (R v ∩ Z) := by
      intro u hu
      by_cases d : u ∈ Y
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hu,d⟩))
      exact mem_union.mpr (.inr (mem_inter.mpr ⟨hu,mem_sdiff.mpr
        ⟨wStep (i:=0) (Y:=Y) v hv hu,d⟩⟩))
    exact (sp _ (ys hv)).trans ((card_le_card sub).trans (card_union_le _ _))
  have pos : ∀ v ∈ Y, (R v ∩ Y).Nonempty := by
    intro v hv
    have t := near v hv
    have le : (R v ∩ Z).card ≤ Z.card := card_le_card inter_subset_right
    exact card_pos.mp (by omega)
  have rev : Nice Y (back Y R) 5 := by
    apply revNice h ys yn
    intro v hv
    by_contra no
    have c : (Y.erase v).card = 5 := by rw [card_erase_of_mem hv,yc]
    have pp : ∀ u ∈ Y.erase v, (R u ∩ Y.erase v).Nonempty := by
      intro u hu
      obtain ⟨w,hw⟩ := pos u (mem_erase.mp hu).2
      obtain ⟨e,wy⟩ := mem_inter.mp hw
      exact ⟨w,mem_inter.mpr ⟨e,mem_erase.mpr ⟨by rintro rfl;exact no ⟨u,mem_filter.mpr ⟨(mem_erase.mp hu).2,e⟩⟩,wy⟩⟩⟩
    have := (h.subset ((erase_subset _ _).trans ys) (card_pos.mp (by omega)) pp).growth
    omega
  refine ⟨Z,sdiff_subset,by omega,?_⟩
  intro v hv
  have le := cyclicLow h ys yc rev hv
  have := near v hv
  have eq : R v ∩ Z = Z := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp eq


lemma wAfter (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) (l : 13 ≤ (wave R Y 1).card) :
    19 ≤ (wave R Y 2).card := by
  have yn := card_pos.mp (by omega : 0 < Y.card)
  by_contra no
  have t := wTrans h sp ys yn 1
  simp only [Nat.reduceAdd] at t
  have u := card_le_card (wUp R Y 1)
  simp only [Nat.reduceAdd] at u
  have p := wPatch h sp ys yn 0 (by simp only [Nat.reduceAdd] at *;omega)
  have cut := p.fourCut
    (by rw [card_sdiff_of_subset (wUp _ _ _)];change 4 ≤ (wave R Y 1).card - Y.card;omega)
    (by rw [card_sdiff_of_subset (wUp _ _ _)];change (wave R Y 1).card - Y.card ≤ 7;omega)
    (by rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd];omega)
  rw [card_sdiff_of_subset (wUp _ _ _),card_sdiff_of_subset (wUp _ _ _)] at cut
  have z : wave R Y 0 = Y := rfl
  rw [z] at cut
  simp only [Nat.reduceAdd] at cut
  rw [show (wave R Y 2).card - (wave R Y 1).card - 4=1 by omega,Nat.mul_one] at cut
  omega

lemma wTwo (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) : 18 ≤ (wave R Y 2).card := by
  by_cases high : 13 ≤ (wave R Y 1).card
  · exact le_trans (by decide) (wAfter h sp ys yc high)
  obtain ⟨Z,zs,zc,exit⟩ := wStart h sp ys yc (by omega)
  have ze := zs.trans (wInside h ys _)
  have zt : Z.card+6 ≤ (wave R Z 1).card ∨ 11 ≤ Z.card :=
    (wTrans h sp ze (card_pos.mp (by omega)) 0).1
  have ds : Disjoint Y (wave R Z 1) :=
    wD h ze ys (by decide) (fun v hv y hy => ⟨1,by decide,by decide,edge (exit v hv hy)⟩)
  have su : Y ∪ wave R Z 1 ⊆ wave R Y 2 :=
    union_subset ((wUp _ _ 0).trans (wUp _ _ 1)) (wInc R zs 1)
  have b := card_le_card su
  rw [card_union_of_disjoint ds] at b
  omega

lemma wThree (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) : 24 ≤ (wave R Y 3).card := by
  by_cases high : 13 ≤ (wave R Y 1).card
  · have yn := card_pos.mp (by omega : 0 < Y.card)
    have l := wAfter h sp ys yc high
    by_contra no
    have t := wTrans h sp ys yn 1
    have v := wTrans h sp ys yn 2
    have u := card_le_card (wUp R Y 1)
    have s := card_le_card (wUp R Y 2)
    simp only [Nat.reduceAdd] at t v u s
    have p := wPatch h sp ys yn 1 (by simp only [Nat.reduceAdd];omega)
    have m : 3 ≤ (wave R Y 3 \ wave R Y 2).card := by
      by_contra no3
      have good := h.subset p.sb p.ne p.pos
      have od : ∀ v ∈ wave R Y 2, 5 ≤ (R v ∩ wave R Y 2).card := by
        intro v hv
        have t := p.inside hv
        simp only [Nat.reduceAdd] at t
        omega
      have good5 : 23 ≤ (wave R Y 2).card := five good od
      have z : (wave R Y 3 \ wave R Y 2).card = 0 := by
        rw [card_sdiff_of_subset (wUp _ _ 2)];simp only [Nat.reduceAdd];omega
      have od' : ∀ v ∈ wave R Y 2, 7 ≤ (R v ∩ wave R Y 2).card := by
        intro v hv
        have t := p.inside hv
        simp only [Nat.reduceAdd] at t
        omega
      have good7 : 27 ≤ (wave R Y 2).card := weak good od'
      omega
    rw [card_sdiff_of_subset (wUp _ _ 2)] at m
    simp only [Nat.reduceAdd] at m
    have cut := p.fourCut
      (by rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd];omega)
      (by rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd];omega)
      (by rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd];omega)
    rw [card_sdiff_of_subset (wUp _ _ _),card_sdiff_of_subset (wUp _ _ _)] at cut
    simp only [Nat.reduceAdd] at cut
    rw [show (wave R Y 3).card - (wave R Y 2).card - 4=0 by omega,Nat.mul_zero] at cut
    omega
  obtain ⟨Z,zs,zc,exit⟩ := wStart h sp ys yc (by omega)
  have ze := zs.trans (wInside h ys _)
  have zt := wTwo h sp ze zc
  have ds : Disjoint Y (wave R Z 2) :=
    wD h ze ys (by decide) (fun v hv y hy => ⟨1,by decide,by decide,edge (exit v hv hy)⟩)
  have su : Y ∪ wave R Z 2 ⊆ wave R Y 3 :=
    union_subset (((wUp _ _ 0).trans (wUp _ _ 1)).trans (wUp _ _ 2)) (wInc R zs 2)
  have b := card_le_card su
  rw [card_union_of_disjoint ds] at b
  omega

lemma ringBarrier (p : Patch S R X D Y) (dc : D.card = 7) (cs : H ⊆ D) (hd : Nice H (back H R) 5)
    (mx : X.card ≤ 14) (xd : x ∈ H) (xy : y ∈ R x) : y ∉ X \ D := by
  intro yH
  let K := X \ D
  have ds := p.dx.trans p.sb
  have hs : K ⊆ S := sdiff_subset.trans p.sb
  have hc : K.card ≤ 7 := by
    rw [show K = X \ D from rfl,card_sdiff_of_subset p.dx];omega
  have reach : ∀ z ∈ K, ∀ r a : ℕ, Near R r y z → a+r+2 ≤ 5 →
      a+1 ≤ (R z ∩ K).card := by
    intro z zh r a ry ip
    let F := ball H (back H R) x a
    have fs : F ⊆ D := (filter_subset _ _).trans cs
    have more : a+1 ≤ F.card := volumes hd xd (by omega)
    have dis : Disjoint (R z ∩ D) F := (isolate p.h (cs.trans ds) xd xy r ry ip).mono_left inter_subset_left
    have count := card_le_card (show (R z ∩ D) ∪ F ⊆ D from union_subset inter_subset_right fs)
    rw [card_union_of_disjoint dis] at count
    obtain ⟨zx,zn⟩ := mem_sdiff.mp zh
    have cash : R z ⊆ (R z ∩ K) ∪ (R z ∩ D) := by
      intro v hv
      by_cases vd : v ∈ D
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,vd⟩))
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨p.old z zx zn hv,vd⟩⟩))
    have le := (card_le_card cash).trans (card_union_le _ _)
    have := p.sp _ (hs zh)
    omega
  let J := R y ∩ K
  have jh : J ⊆ K := inter_subset_right
  have nj : 4 ≤ J.card := reach y yH 0 3 (Near.self _ _ _) (by decide)
  have ny : y ∉ J := fun t => p.h.2.2.2 y (hs yH) 1 (by decide) (by decide)
    (edge (mem_inter.mp t).1)
  let B := K \ insert y J
  have hdj : B.card = K.card - (J.card+1) := by
    rw [show B = K \ insert y J from rfl,
      card_sdiff_of_subset (insert_subset yH jh),card_insert_of_notMem ny]
  have od : ∀ v ∈ J, 3 ≤ (R v ∩ J).card + B.card := by
    intro v hv
    have d := reach v (jh hv) 1 2 ⟨1,le_rfl,edge (mem_inter.mp hv).1⟩ (by decide)
    have sb : R v ∩ K ⊆ (R v ∩ J) ∪ B := by
      intro u hu
      obtain ⟨ur,uh⟩ := mem_inter.mp hu
      by_cases uj : u ∈ J
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ur,uj⟩))
      have ne : u ≠ y := by
        rintro rfl
        exact p.h.2.2.2 _ (hs uh) 2 (by decide) (by decide)
          ((edge (mem_inter.mp hv).1).join (edge ur))
      exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨uh,by simp [ne,uj]⟩))
    exact d.trans ((card_le_card sb).trans (card_union_le _ _))
  have good := p.h.subset (jh.trans hs) (card_pos.mp (by omega))
     (fun v hv => card_pos.mp (by have := od v hv;omega))
  have lg := good.growth
  have low := shen (k:=2) (L:=5) (by decide) (by decide) J _ good
  have z : debt J (fun v => R v ∩ J) 2 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := od v hv;omega))
  rw [rank,z] at low
  have := card_le_card jh
  omega


structure Core (S : Finset V) (R : V → Finset V) (H Y : Finset V) : Prop where
  h : Nice S R 5
  sp : ∀ v ∈ S, 7 ≤ (R v).card
  hs : H ⊆ S
  ys : Y ⊆ S
  hc : H.card ≤ 7
  yc : Y.card = 6
  rev : Nice H (back H R) 5
  fw : Nice H (fun v => R v ∩ H) 5
  thin : ∀ v ∈ H, R v ⊆ H ∪ Y

lemma Patch.core (p : Patch S R X D Y) (dc : D.card = 7) (mx : X.card ≤ 14)
    (ys : Y ⊆ S) : ∃ H ⊆ D, Core S R H Y := by
  have ds := p.dx.trans p.sb
  obtain ⟨H,hs,rev,closed⟩ :
      ∃ H ⊆ D, Nice H (back H R) 5 ∧ ∀ v ∈ H, R v ∩ D ⊆ H := by
    by_cases good : ∀ v ∈ D, (back D R v).Nonempty
    · exact ⟨D,Subset.rfl,revNice p.h ds (card_pos.mp (by omega)) good, fun _ _ => inter_subset_right⟩
    obtain ⟨u,neg⟩ := not_forall.mp good
    have ud : u ∈ D := by by_contra n;exact neg (fun a => False.elim (n a))
    have free : ∀ v ∈ D, u ∉ R v := fun v vd t => neg (fun _ => ⟨v,mem_filter.mpr ⟨vd,t⟩⟩)
    have ec : (D.erase u).card = 6 := by rw [card_erase_of_mem ud,dc]
    refine ⟨D.erase u,erase_subset _ _,revNice p.h ((erase_subset _ _).trans ds)
      (card_pos.mp (by omega)) ?_,?_⟩
    · intro v ve
      by_contra no
      have vu := (mem_erase.mp ve).1
      have vd := (mem_erase.mp ve).2
      have su : ({v,u} : Finset V) ⊆ D :=
        insert_subset vd (singleton_subset_iff.mpr ud)
      have nz : fee R D {v,u} = 0 := by
        apply feeZero su
        intro w wd wnot
        have we : w ∈ D.erase u := mem_erase.mpr
          ⟨fun e => wnot (mem_insert_of_mem (mem_singleton.mpr e)),wd⟩
        apply disjoint_left.mpr
        intro a ha t
        rcases mem_insert.mp t with rfl|r
        · exact no ⟨w,mem_filter.mpr ⟨we,ha⟩⟩
        exact free w wd ((mem_singleton.mp r) ▸ ha)
      have sc : ({v,u} : Finset V).card = 2 := by simp [vu]
      obtain ⟨W,ws,nw,wf⟩ := freeOne p.h ds su
        (by rw [card_sdiff_of_subset su];omega) (by omega)
      obtain ⟨Q,qs,nq,qf⟩ := freeOne p.h ds ws
        (by rw [card_sdiff_of_subset ws];omega) (by omega)
      have low := trimFee p.h p.sp p.sb p.dx p.ne p.pos p.thin p.old qs
        (show Q.card = 4 by omega) (by omega) p.hy (by decide)
      rw [dc,show 7-4=(3:ℕ) by decide] at low
      have := p.hy
      omega
    · intro v ve w hw
      exact mem_erase.mpr ⟨by rintro rfl; exact free v (mem_erase.mp ve).2 (mem_inter.mp hw).1,(mem_inter.mp hw).2⟩
  have thin : ∀ v ∈ H, R v ⊆ H ∪ Y := by
    intro v vh w wv
    rcases mem_union.mp (p.thin v (p.dx (hs vh)) wv) with a|b
    · have wd : w ∈ D := by
        by_contra no
        exact ringBarrier p dc hs rev mx vh wv (mem_sdiff.mpr ⟨a,no⟩)
      exact mem_union.mpr (.inl (closed v vh (mem_inter.mpr ⟨wv,wd⟩)))
    exact mem_union.mpr (.inr b)
  have c := card_le_card hs
  have := p.hy
  have t := transCard (hs.trans ds) p.h rev.1 p.sp thin
  have pos : ∀ v ∈ H, (R v ∩ H).Nonempty := by
    intro v hv
    by_contra no
    have sub : R v ⊆ Y := by
      intro w hw
      exact (mem_union.mp (thin v hv hw)).resolve_left
        (fun wh => no ⟨w,mem_inter.mpr ⟨hw,wh⟩⟩)
    have := p.sp _ (ds (hs hv))
    have := card_le_card sub
    omega
  exact ⟨H,hs,p.h,p.sp,hs.trans ds,ys,by omega,by omega,rev,
    p.h.subset (hs.trans ds) rev.1 pos,thin⟩


lemma Core.backPlus (c : Core S R H Y) (xH : x ∈ H) :
    (back H R x).card + min 6 ((R x ∩ H).card + 4) ≤ H.card := by
  let T := fun v => R v ∩ H
  have step : ∀ i, 1 ≤ i → i ≤ 4 → min 6 ((T x).card+i) ≤ (ball H T x i).card := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro iz hi
      by_cases e : i = 0
      · subst i
        obtain ⟨c0,d0⟩ := headBall c.fw xH (by decide)
        have s0 : (ball H T x 1).card = (shell H T x 0).card + (ball H T x 0).card :=
          numShell H T x 0
        change (ball H T x 0).card = _ at c0
        change (shell H T x 0).card = (T x).card at d0
        simp only [Nat.reduceAdd]
        omega
      have prev := ih (by omega) (by omega)
      have sub : ball H T x i ⊆ ball H T x (i+1) :=
        fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.inc (by omega)⟩
      by_cases le : (ball H T x (i+1)).card ≤ (ball H T x i).card
      · have eq := eq_of_subset_of_card_le sub le
        have nice : Nice (ball H T x i) T 5 := by
          refine ⟨⟨x,ballX T xH _⟩,fun v hv => c.fw.2.1 _ (mem_filter.mp hv).1,?_,
              fun v hv => c.fw.2.2.2 _ (mem_filter.mp hv).1⟩
          intro v hv w hw
          rw [eq]
          exact mem_filter.mpr ⟨(mem_inter.mp hw).2,(mem_filter.mp hv).2.step hw⟩
        have := nice.growth
        rw [eq] at this;omega
      omega
  have dis : Disjoint (back H R x) (ball H T x 4) := by
    apply disjoint_left.mpr
    intro u hu hm
    obtain ⟨r,lr,wr⟩ := (mem_filter.mp hm).2
    exact c.fw.2.2.2 x xH (r+1) (by omega) (by omega)
      (wr.join (edge (mem_inter.mpr ⟨(mem_filter.mp hu).2,xH⟩)))
  have su : back H R x ∪ ball H T x 4 ⊆ H :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b := card_le_card su
  rw [card_union_of_disjoint dis] at b
  exact le_trans (Nat.add_le_add_left (step 4 (by omega) (by omega)) _) b

lemma Core.sixCycle (c : Core S R H Y) (xH : x ∈ H) (big : 2 ≤ (R x ∩ H).card) :
    ∃ D ⊆ H, D.card = 6 ∧ Nice D (back D R) 5 := by
  let P := ball H (back H R) x 4
  have ph : P ⊆ H := filter_subset _ _
  have xp : x ∈ P := ballX _ xH _
  have ps : 5 ≤ P.card := volumes c.rev xH (by decide : 4 ≤ 5)
  have dis : Disjoint P (R x ∩ H) := by
    apply disjoint_left.mpr
    intro y yp yr
    obtain ⟨r,lr,w⟩ := revNear (mem_filter.mp yp).2
    exact c.h.2.2.2 _ (c.hs xH) (1+r) (by omega) (by omega)
      ((edge (mem_inter.mp yr).1).join w)
  have sub : P ∪ (R x ∩ H) ⊆ H := union_subset ph inter_subset_right
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  have := c.hc
  have eq := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis];omega)
  obtain ⟨u,up,v,vu,np⟩ : ∃ u ∈ P, ∃ v ∈ back H R u, v ∉ P := by
    by_contra no
    have good : Nice P (back H R) 5 := by
      refine ⟨⟨x,xp⟩,fun u hu => c.rev.2.1 _ (ph hu),?_,
        fun u hu => c.rev.2.2.2 u (ph hu)⟩
      intro u hu v hv
      by_contra np
      exact no ⟨u,hu,v,hv,np⟩
    have := good.growth
    omega
  have vh := (mem_filter.mp vu).1
  have vx : v ∈ R x := (mem_inter.mp ((mem_union.mp
      (show v ∈ P ∪ (R x ∩ H) by rw [eq];exact vh)).resolve_left np)).1
  let D := insert v P
  have dh : D ⊆ H := insert_subset vh ph
  have dc : D.card = 6 := by rw [show D = insert v P from rfl,card_insert_of_notMem np];omega
  have fw : ∀ z ∈ D, (R z ∩ D).Nonempty := by
    intro z zd
    rcases mem_insert.mp zd with rfl|p
    · exact ⟨u,mem_inter.mpr ⟨(mem_filter.mp vu).2,mem_insert_of_mem up⟩⟩
    obtain ⟨r,lr,w⟩ := (mem_filter.mp p).2
    cases r with
    | zero => rw [← zeroEq w];exact ⟨v,mem_inter.mpr ⟨vx,mem_insert_self _ _⟩⟩
    | succ r =>
      obtain ⟨t,ht,zt⟩ := w.last
      exact ⟨t,mem_inter.mpr ⟨(mem_filter.mp zt).2,mem_insert_of_mem
        (mem_filter.mpr ⟨c.rev.loc xH ht,r,by omega,ht⟩)⟩⟩
  refine ⟨D,dh,dc,revNice c.h (dh.trans c.hs) (card_pos.mp (by omega)) ?_⟩
  intro z zd
  by_contra no
  have t : (D.erase z).card = 5 := by rw [card_erase_of_mem zd,dc]
  have pp : ∀ u ∈ D.erase z, (R u ∩ D.erase z).Nonempty := by
    intro u hu
    obtain ⟨w,hw⟩ := fw u (mem_erase.mp hu).2
    obtain ⟨e,wy⟩ := mem_inter.mp hw
    have ne : w ≠ z := by
      rintro rfl
      exact no ⟨u,mem_filter.mpr ⟨(mem_erase.mp hu).2,e⟩⟩
    exact ⟨w,mem_inter.mpr ⟨e,mem_erase.mpr ⟨ne,wy⟩⟩⟩
  have := (c.h.subset ((erase_subset _ _).trans (dh.trans c.hs)) (card_pos.mp (by omega)) pp).growth
  omega


noncomputable def lanes (R : V → Finset V) (H : Finset V) :=
  H.filter (fun v => (R v ∩ H).card ≤ 1)

lemma Core.lanesCount (c : Core S R H Y) : 5 ≤ (lanes R H).card := by
  by_cases good : ∀ x ∈ H, (R x ∩ H).card ≤ 1
  · have e : lanes R H = H := filter_true_of_mem good
    rw [e]
    have := c.rev.growth
    omega
  obtain ⟨x,no⟩ := not_forall.mp good
  have xh : x ∈ H := by by_contra n;exact no (fun a => False.elim (n a))
  have xd : 2 ≤ (R x ∩ H).card := Nat.lt_of_not_ge (fun h => no (fun _ => h))
  obtain ⟨D,dh,dc,hd⟩ := c.sixCycle xh xd
  have nc : H.card = 7 := by
    have ch := c.hc
    by_contra n
    have e := eq_of_subset_of_card_le dh (by omega)
    subst D
    have := cyclicLow c.h c.hs dc hd xh
    omega
  obtain ⟨v,ve⟩ := card_pos.mp (show 0 < (H \ D).card by rw [card_sdiff_of_subset dh];omega)
  obtain ⟨vh,vd⟩ := mem_sdiff.mp ve
  have eq : insert v D = H := eq_of_subset_of_card_le (insert_subset vh dh)
    (by rw [card_insert_of_notMem vd];omega)
  have bad : H ⊆ (lanes R H ∪ back H R v) ∪ {v} := by
    intro u uh
    by_cases t : u = v
    · exact mem_union.mpr (.inr (mem_singleton.mpr t))
    refine mem_union.mpr (.inl (mem_union.mpr ?_))
    by_cases a : v ∈ R u
    · exact .inr (mem_filter.mpr ⟨uh,a⟩)
    have ud : u ∈ D := (mem_insert.mp (show u ∈ insert v D by rw [eq];exact uh)).resolve_left t
    have eq' : R u ∩ H ⊆ R u ∩ D := by
      intro w hw
      obtain ⟨wr,wh⟩ := mem_inter.mp hw
      rw [← eq] at wh
      exact mem_inter.mpr ⟨wr,(mem_insert.mp wh).resolve_left (by rintro rfl;exact a wr)⟩
    exact .inl (mem_filter.mpr ⟨uh,(card_le_card eq').trans
      (cyclicLow c.h (dh.trans c.hs) dc hd ud)⟩)
  have b := c.backPlus vh
  have l := card_union_le (lanes R H) (back H R v)
  by_cases g : (R v ∩ H).card ≤ 1
  · have inc : ({v}:Finset V) ⊆ lanes R H ∪ back H R v :=
      singleton_subset_iff.mpr (mem_union.mpr (.inl (mem_filter.mpr ⟨vh,g⟩)))
    rw [union_eq_left.mpr inc] at bad
    have := card_le_card bad
    have pos : 0 < (R v ∩ H).card := card_pos.mpr (c.fw.2.1 _ vh)
    omega
  have lim := (card_le_card bad).trans (card_union_le _ _)
  rw [card_singleton] at lim
  omega

lemma Core.laneExit (c : Core S R H Y) (xl : x ∈ lanes R H) : Y ⊆ R x := by
  obtain ⟨xh,a⟩ := mem_filter.mp xl
  have sub : R x ⊆ (R x ∩ H) ∪ (R x ∩ Y) := by
    intro v hv
    rcases mem_union.mp (c.thin x xh hv) with l|r
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,l⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,r⟩))
  have b := (card_le_card sub).trans (card_union_le _ _)
  have := c.sp x (c.hs xh)
  have := c.yc
  have e : R x ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp e

lemma Core.near (c : Core S R H Y) (xh : x ∈ H) (yt : y ∈ Y) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d x y := by
  by_cases good : x ∈ lanes R H
  · exact ⟨1,by decide,by decide,edge (c.laneExit good yt)⟩
  have big : 2 ≤ (R x ∩ H).card :=
    Nat.lt_of_not_ge (fun e => good (mem_filter.mpr ⟨xh,e⟩))
  by_contra no
  have sub : insert x (R x ∩ H) ⊆ H \ lanes R H := by
    intro v hv
    rcases mem_insert.mp hv with rfl|r
    · exact mem_sdiff.mpr ⟨xh,good⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp r).2,fun vl => no
      ⟨2,by decide,by decide,(edge (mem_inter.mp r).1).join (edge (c.laneExit vl yt))⟩⟩
  have nx : x ∉ R x ∩ H := fun t => c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide)
    (edge (mem_inter.mp t).1)
  have t := card_le_card sub
  have lu : lanes R H ⊆ H := filter_subset _ _
  rw [card_sdiff_of_subset lu,card_insert_of_notMem nx] at t
  have := c.lanesCount
  have := c.hc
  omega


lemma Core.dis (c : Core S R H Y) (le : i ≤ 3) :
    Disjoint H (wave R Y i) :=
  wD c.h c.ys c.hs (by omega) (fun _ a _ b => c.near a b)

lemma Core.wide (c : Core S R H Y) (sm : S.card ≤ 35) : 13 ≤ (wave R Y 1).card := by
  by_contra no
  obtain ⟨Z,zs,zc,exit⟩ := wStart c.h c.sp c.ys c.yc (by omega)
  have ze := zs.trans (wInside c.h c.ys _)
  have d : Disjoint (H ∪ Y) (wave R Z 3) := by
    apply wD c.h ze (union_subset c.hs c.ys) (by decide)
    intro v hv z hz
    rcases mem_union.mp hv with vh|vy
    · obtain ⟨y,hy,yv⟩ : ∃ y ∈ Y, y ∈ R v := by
        by_contra nn
        have su : insert v (R v) ⊆ H := by
          intro u hu
          rcases mem_insert.mp hu with rfl|r
          · exact vh
          exact (mem_union.mp (c.thin v vh r)).resolve_right (fun a => nn ⟨u,a,r⟩)
        have nx : v ∉ R v := fun t => c.h.2.2.2 _ (c.hs vh) 1 (by decide) (by decide) (edge t)
        have := card_le_card su
        rw [card_insert_of_notMem nx] at this
        have := c.sp v (c.hs vh)
        have := c.hc
        omega
      exact ⟨2,by decide,by decide,(edge yv).join (edge (exit y hy hz))⟩
    exact ⟨1,by decide,by decide,edge (exit v vy hz)⟩
  have b := card_le_card (union_subset (union_subset c.hs c.ys) (wInside c.h ze 3))
  have de : Disjoint H Y := c.dis (by decide : 0 ≤ 3)
  rw [card_union_of_disjoint d,card_union_of_disjoint de] at b
  have := wThree c.h c.sp ze zc
  have := c.yc
  have := c.fw.growth
  omega

lemma Core.expand (c : Core S R H Y) (xl : x ∈ lanes R H)
    (le : i ≤ 2) :
    (wave R Y i).card + (i+2) ≤ (ball S R x (i+1)).card := by
  have xh := (mem_filter.mp xl).1
  let B := ball H (fun v => R v ∩ H) x (i+1)
  have lb : (i+1)+1 ≤ B.card := volumes c.fw xh (by omega)
  have bs : B ⊆ ball S R x (i+1) := by
    intro v hv
    obtain ⟨vd,r,lr,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨c.hs vd,r,lr,w.map id (fun _ _ t => (mem_inter.mp t).1)⟩
  have wt : wave R Y i ⊆ ball S R x (i+1) := by
    intro v hv
    obtain ⟨w,wy,r,lr,wv⟩ := wNear hv
    exact mem_filter.mpr ⟨wInside c.h c.ys _ hv,1+r,by omega,(edge (c.laneExit xl wy)).join wv⟩
  have u := card_le_card (union_subset bs wt)
  have d : Disjoint B (wave R Y i) := (c.dis (by omega)).mono_left (filter_subset _ _)
  rw [card_union_of_disjoint d] at u
  omega

noncomputable def measure (S : Finset V) (R : V → Finset V) (x : V) :=
  (ball S R x 2).card + (ball S R x 3).card

def Rich (S : Finset V) (R : V → Finset V) (x : V) : Prop :=
  39 ≤ measure S R x ∧ (back S R x).card ≤ 11

lemma Core.rich (c : Core S R H Y) (sm : S.card ≤ 35) (xl : x ∈ lanes R H) :
    Rich S R x := by
  have q := c.wide sm
  have u := wAfter c.h c.sp c.ys c.yc q
  have a := c.expand xl (by decide : 1 ≤ 2)
  have b := c.expand xl (by decide : 2 ≤ 2)
  simp only [Nat.reduceAdd] at a b
  refine ⟨by unfold measure;omega,?_⟩
  have bs : back S R x ⊆ S := filter_subset _ _
  have d : Disjoint (back S R x) (wave R Y 3) := by
    apply wD c.h c.ys bs (by decide)
    intro v hv y hy
    exact ⟨2,by decide,by decide,(edge (mem_filter.mp hv).2).join (edge (c.laneExit xl hy))⟩
  have t := card_le_card (union_subset bs (wInside c.h c.ys 3))
  rw [card_union_of_disjoint d] at t
  have := wThree c.h c.sp c.ys c.yc
  omega


lemma Patch.charge (p : Patch S R X D Y) (dc : D.card = 7) (mx : X.card ≤ 14)
    (ys : Y ⊆ S) (sm : S.card ≤ 35) : Y.card = 6 ∧
    ∃ W ⊆ D, 5 ≤ W.card ∧ ∀ v ∈ W, Rich S R v := by
  obtain ⟨H,hs,c⟩ := p.core dc mx ys
  exact ⟨c.yc,lanes R H,(filter_subset _ _).trans hs,c.lanesCount,fun _ a => c.rich sm a⟩

lemma firstBad (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (dc : (shell S R x 0).card = 7) (yc : (shell S R x 1).card ≤ 6)
    (sm : S.card ≤ 35) : 35 ≤ measure S R x ∧
    ∃ W ⊆ shell S R x 0, 5 ≤ W.card ∧ ∀ v ∈ W, Rich S R v := by
  let X := (ball S R x 1).erase x
  let D := shell S R x 0
  let Y := shell S R x 1
  have p : Patch S R X D Y := ballPatch (i:=0) h sp hx (by decide) yc
  have f := (headBall h hx (by decide)).1
  have t : (ball S R x 1).card = D.card + (ball S R x 0).card := numShell S R x 0
  have c1 : X.card = (ball S R x 1).card-1 := card_erase_of_mem (ballX R hx _)
  have cd : D.card = 7 := dc
  have e : D = X := eq_of_subset_of_card_le p.dx (by omega)
  obtain ⟨H,hs,c⟩ := p.core dc (by omega) (shellInside _ _ _ _)
  refine ⟨?_,lanes R H,(filter_subset _ _).trans hs,c.lanesCount,fun _ a => c.rich sm a⟩
  have b : Disjoint (ball S R x 1) (wave R Y 1) := by
    apply disjoint_left.mpr
    intro v vb vw
    obtain ⟨w,wy,r,lr,wv⟩ := wNear vw
    by_cases vx : v = x
    · subst v
      obtain ⟨i,hi,t⟩ := (mem_filter.mp (mem_sdiff.mp wy).1).2
      have ip : 0 < i := by
        by_contra no
        have eq : i = 0 := by omega
        subst i
        have z := zeroEq t
        subst w
        exact (mem_sdiff.mp wy).2 (ballX R hx _)
      exact h.2.2.2 _ hx (i+r) (by omega) (by omega) (t.join wv)
    have vd : v ∈ D := by rw [e];exact mem_erase.mpr ⟨vx,vb⟩
    by_cases vh : v ∈ H
    · exact disjoint_left.mp (c.dis (by decide : 1 ≤ 3)) vh vw
    have sz : (D \ H).card ≤ 1 := by
      rw [card_sdiff_of_subset hs]
      have := c.fw.growth
      omega
    obtain ⟨u,uh,uv⟩ : ∃ u ∈ H, u ∈ R v := by
      by_contra no
      have su : R v ⊆ Y := by
        intro a ha
        have sub := p.thin v (p.dx vd) ha
        apply (mem_union.mp sub).resolve_left
        intro ax
        have ad : a ∈ D := by rw [e];exact ax
        have av := card_le_one.mp sz a (mem_sdiff.mpr ⟨ad,fun d => no ⟨a,d,ha⟩⟩)
          v (mem_sdiff.mpr ⟨vd,vh⟩)
        subst a
        exact h.2.2.2 _ (p.sb (p.dx vd)) 1 (by decide) (by decide) (edge ha)
      have := card_le_card su
      have := sp _ (p.sb (p.dx vd))
      have := c.yc
      omega
    obtain ⟨d,dp,dl,dw⟩ := c.near uh wy
    exact h.2.2.2 _ (p.sb (p.dx vd)) (1+d+r) (by omega) (by omega)
      (((edge uv).join dw).join wv)
  have sub : ball S R x 1 ∪ wave R Y 1 ⊆ ball S R x 3 := by
    intro v hv
    rcases mem_union.mp hv with a|u
    · exact mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.inc (by decide)⟩
    obtain ⟨w,wy,r,lr,wv⟩ := wNear u
    obtain ⟨i,hi,z⟩ := (mem_filter.mp (mem_sdiff.mp wy).1).2
    exact mem_filter.mpr ⟨wInside h c.ys _ u,i+r,by omega,z.join wv⟩
  have q := card_le_card sub
  rw [card_union_of_disjoint b] at q
  have w : 13 ≤ (wave R Y 1).card := c.wide sm
  have := base2 h sp hx (by decide)
  unfold measure
  omega


lemma analysis (h : Nice S R 5) (sp : ∀ v ∈ S, (R v).card = 7)
    (sm : S.card ≤ 35) (hx : x ∈ S) :
    35 ≤ measure S R x ∧
    (measure S R x ≤ 35 → 5 ≤ ((R x).filter (Rich S R)).card) ∧
    (measure S R x ≤ 36 → ∃ y ∈ S, Rich S R y) := by
  have od : ∀ v ∈ S, 7 ≤ (R v).card := fun v hv => (sp v hv).ge
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have s2 : (ball S R x 3).card = (shell S R x 2).card + (ball S R x 2).card := numShell S R x 2
  have deg := sp _ hx
  by_cases q : (shell S R x 1).card ≤ 6
  · obtain ⟨low,W,ws,wc,wr⟩ := firstBad h od hx (by omega) q sm
    obtain ⟨v,vw⟩ := card_pos.mp (by omega : 0 < W.card)
    refine ⟨low,fun _ => ?_,fun _ => ⟨v,shellInside _ _ _ _ (ws vw),wr v vw⟩⟩
    have inc : W ⊆ (R x).filter (Rich S R) := by
      intro u hu
      refine mem_filter.mpr ⟨?_,wr u hu⟩
      obtain ⟨t,n⟩ := mem_sdiff.mp (ws hu)
      obtain ⟨d,dl,w⟩ := (mem_filter.mp t).2
      cases d with
      | zero => rw [← zeroEq w] at n;exact False.elim (n (ballX R hx _))
      | succ d =>
        have eq : d = 0 := by omega
        subst d
        obtain ⟨b,tb,ub⟩ := w.last
        rwa [zeroEq tb]
    exact wc.trans (card_le_card inc)
  by_cases cheap : measure S R x ≤ 36
  · have val := base (i:=1) h od hx (by decide)
    simp only [Nat.reduceAdd] at val
    unfold measure at cheap
    have dc : (shell S R x 1).card = 7 := by omega
    have p : Patch S R ((ball S R x 2).erase x) (shell S R x 1) (shell S R x 2) :=
      ballPatch (i:=1) h od hx (by decide) (by simp only [Nat.reduceAdd];omega)
    have z : ((ball S R x 2).erase x).card = (ball S R x 2).card-1 :=
      card_erase_of_mem (ballX R hx _)
    obtain ⟨yc,W,ws,wc,wr⟩ := p.charge dc (by omega) (shellInside _ _ _ _) sm
    obtain ⟨v,vw⟩ := card_pos.mp (by omega : 0 < W.card)
    unfold measure
    exact ⟨by omega,by intro;omega,fun _ => ⟨v,shellInside _ _ _ _ (ws vw),wr v vw⟩⟩
  exact ⟨by omega,by intro;omega,fun e => False.elim (cheap e)⟩

lemma regular (h : Nice S R 5) (sp : ∀ v ∈ S, (R v).card = 7) :
    7*5 < S.card := by
  by_contra no
  have sm : S.card ≤ 35 := by omega
  let E := S.filter (fun x => measure S R x ≤ 35)
  let F := S.filter (Rich S R)
  have es : E ⊆ S := filter_subset _ _
  have eq : (∑ x ∈ E, ((R x).filter (Rich S R)).card) = ∑ y ∈ F, (back E R y).card := by
    have all : ∀ x ∈ E, ((R x).filter (Rich S R)).card = (F.filter fun y => y ∈ R x).card := by
      intro x hx
      have t : (F.filter fun y => y ∈ R x) = (R x).filter (Rich S R) := by
        ext y
        simp only [F,mem_filter]
        exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨h.2.2.1 _ (es hx) a.1,a.2⟩,a.1⟩⟩
      rw [t]
    rw [sum_congr (s₂:=E) (g:=fun x => (F.filter fun y => y ∈ R x).card) rfl all]
    simp only [back,card_filter];rw [sum_comm]
  have costs : ∀ y ∈ F, (back E R y).card ≤ 11 := by
    intro y hy
    have sub : back E R y ⊆ back S R y := by
      intro x hx
      exact mem_filter.mpr ⟨es (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (card_le_card sub).trans (mem_filter.mp hy).2.2
  have le := sum_le_sum (s:=E) (fun v hv =>
    (analysis h sp sm (es hv)).2.1 (mem_filter.mp hv).2)
  have ge := sum_le_sum costs
  rw [sum_const,Nat.nsmul_eq_mul,eq] at le
  rw [sum_const,Nat.nsmul_eq_mul] at ge
  have up := sum_le_sum (s:=S) (fun x hx => cross h hx (by decide : 2+3 ≤ 5))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums,← sum_add_distrib] at up
  change (∑ x ∈ S, measure S R x) ≤ S.card*(S.card + 1) at up
  have lim := Nat.mul_le_mul_left S.card (by omega : S.card+1 ≤ 36)
  have fp : 0 < F.card := by
    by_contra nf
    have u : ∀ x ∈ S, 37 ≤ measure S R x := by
      intro x hx
      by_contra l
      obtain ⟨v,vs,vr⟩ := (analysis h sp sm hx).2.2 (by omega)
      exact nf (card_pos.mpr ⟨v,mem_filter.mpr ⟨vs,vr⟩⟩)
    have lu := sum_le_sum u
    rw [sum_const,Nat.nsmul_eq_mul] at lu
    have := card_pos.mpr h.1;omega
  have cv : ∀ x ∈ S,
      36 + (if Rich S R x then 3 else 0) ≤
      measure S R x + (if measure S R x ≤ 35 then 1 else 0) := by
    intro x hx
    have low := (analysis h sp sm hx).1
    by_cases hi : Rich S R x
    · have := hi.1;split <;> omega
    rw [ite_eq_right hi]
    split <;> omega
  have lo := sum_le_sum cv
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at lo
  change S.card*36 + F.card*3 ≤ (∑ x ∈ S, measure S R x) + E.card*1 at lo
  omega

lemma seven (h : Nice S R 5) (sp : ∀ v ∈ S, 7 ≤ (R v).card) :
    7*5 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 7 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 7 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 5 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg

end Five

end Shen



namespace Shen
namespace Four
open Finset
open scoped Classical
open Shen.High (revWalk source shave)
open Shen.Six (volumes back revNear wave wNear wUp wStep feeZero shellInside)
open Shen.Five (wInc lanes)
open Shen.Mid (fee feeAdd)
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}


lemma expFour (h : Nice S R 4) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 4)
    (small : (ball S R x (i+2)).card ≤ 4*((4+1)/2)) :
    4 ≤ (shell S R x (i+1)).card ∨ 2*4 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*4 := by
    have hn : ¬ 2*4 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩

  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  have ll := Shen.High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
    (shen (by decide) (by decide))
  rw [Nat.sub_zero,Nat.sub_zero] at ll
  have hy : Y.card ≤ 3 := Nat.le_of_not_gt (fun e => no (.inl e))
  by_cases e : Y.card ≤ 1
  · rw [show Y.card-1=0 by omega,Nat.mul_zero] at ll;omega
  have hh : Y.card = 2 ∨ Y.card = 3 := by omega
  rcases hh with t|t <;> rw [t] at ll <;>
    simp only [show 2-1=(1:ℕ) by decide,show 3-1=(2:ℕ) by decide,show 4-1=(3:ℕ) by decide] at ll <;> omega

lemma layerFour (h : Nice S R 4) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 4)
    (small : (ball S R x (i+1)).card ≤ 4*((4+1)/2)) :
    1 + 4*(i+1) + ((shell S R x i).card-4) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 4 (i+1)]
    rcases expFour h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFour (h : Nice S R 4) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (4+1)/2) :
    1 + 4*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 4*((4+1)/2)
  · have := layerFour h sp hx (by omega) small; omega
  omega

lemma pairsFour (h : Nice S R 4) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (du : i+1+(j+1) = 4) (qi : i+1 ≤ (4+1)/2) (qj : j+1 ≤ (4+1)/2) :
    4 * 4 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFour h sp hx qi) (coverFour h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma four (h : Nice S R 4) (od : ∀ v ∈ S, 4 ≤ (R v).card) :
    4 * 4 < S.card := by
  exact pairsFour (i:=4/2-1) (j:=4-(4/2)-1) h od (by omega) (by omega) (by omega)


lemma trimFee (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 6-Y.card) (hy : Y.card ≤ 6) (jc : j ≤ 4) :
    12 < X.card - j + ((D.card-j)*(Y.card-4) + fee R D U - 1) := by
  let A := X \ U
  let B := D \ U
  let T := fun v => R v ∩ A
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : B.card = D.card - j := by rw [show B = D \ U from rfl,card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have ba : B ⊆ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have outer : ∀ v ∈ A, v ∉ B → 3 ≤ (T v).card := by
    intro v hv nv
    have vz : v ∉ D := fun vd => nv (mem_sdiff.mpr ⟨vd,(mem_sdiff.mp hv).2⟩)
    have le : R v ⊆ T v ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 vz hw,wu⟩⟩))
    have bd := (card_le_card le).trans (card_union_le _ _)
    have := sp _ (ins hv)
    omega
  have inner : ∀ v ∈ B, 7 ≤ (T v).card + (R v ∩ U).card + Y.card := by
    intro v hv
    have sub : R v ⊆ (T v ∪ (R v ∩ U)) ∪ Y := by
      intro w hw
      rcases mem_union.mp (thin v (mem_sdiff.mp (ba hv)).1 hw) with t|t
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        by_cases wu : w ∈ U
        · exact .inr (mem_inter.mpr ⟨hw,wu⟩)
        exact .inl (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨t,wu⟩⟩)
      · exact mem_union.mpr (.inr t)
    exact (sp _ (ins (ba hv))).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
  have atmost : ∀ v ∈ B, (R v ∩ U).card ≤ fee R D U := by
    intro v hv
    exact single_le_sum (s:=B) (f:= fun w => (R w ∩ U).card) (by intros;omega) hv
  have apos : ∀ v ∈ A, (T v).Nonempty := by
    intro v hv
    apply card_pos.mp
    by_cases vd : v ∈ B
    · have := inner v vd
      have := atmost v vd
      omega
    have := outer v hv vd;omega
  have subN := h.subset ins an apos
  have dc : debt A T 3 ≤ (D.card-j)*(Y.card-4) + fee R D U := by
    have eq : ∑ v ∈ B, (3-(T v).card) = debt A T 3 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 3-(T v).card ≤ (Y.card-4) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=3) (L:=4) (by decide) (by decide) A T subN
  unfold rank at bound
  omega


lemma secondSource (h : Nice S R 4) (ds : D ⊆ S) (dc : D.card ≤ 8) (dn : D.Nonempty) :
    ∃ u ∈ D, (D.filter (fun v => u ∈ R v)).card ≤ 1 := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have od : ∀ x ∈ D, 2 ≤ (A x).card :=
    fun x hx => Nat.lt_of_not_ge (fun t => no ⟨x,hx,t⟩)
  have good : Nice D A 4 := by
    refine ⟨dn,fun x hx => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (od x hx)),
      fun _ _ => filter_subset _ _,?_⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have eq : debt D A 2 = 0 :=
    sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (od _ hx))
  have := shen (k:=2) (L:=4) (by decide) (by decide) D A good
  rw [rank,eq] at this;omega


structure Patch (S : Finset V) (R : V → Finset V) (X D Y : Finset V) : Prop where
  h : Nice S R 4
  sp : ∀ v ∈ S, 7 ≤ (R v).card
  sb : X ⊆ S
  dx : D ⊆ X
  ne : X.Nonempty
  thin : ∀ v ∈ X, R v ⊆ X ∪ Y
  old : ∀ v ∈ X, v ∉ D → R v ⊆ X
  hy : Y.card ≤ 6

lemma Patch.inside (p : Patch S R X D Y) (vx : x ∈ X) :
    7 ≤ (R x ∩ X).card + Y.card := by
  have su : R x ⊆ (R x ∩ X) ∪ Y := by
    intro w hw
    rcases mem_union.mp (p.thin x vx hw) with a|b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,a⟩))
    exact mem_union.mpr (.inr b)
  exact (p.sp _ (p.sb vx)).trans ((card_le_card su).trans (card_union_le _ _))

lemma Patch.pos (p : Patch S R X D Y) (v : V) (vx : v ∈ X) :
    (R v ∩ X).Nonempty := by
  have := p.inside vx
  have := p.hy
  exact card_pos.mp (by omega)

lemma ballPatch (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 4) (hy : (shell S R x (i+1)).card ≤ 6) :
    Patch S R ((ball S R x (i+1)).erase x) (shell S R x i) (shell S R x (i+1)) := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  exact ⟨h,sp,sx,dx,ne,thin,old,hy⟩

lemma wInside (h : Nice S R 4) (ys : Y ⊆ S) (i : ℕ) : wave R Y i ⊆ S := by
  induction i with
  | zero => exact ys
  | succ i ih =>
    intro x hx
    rw [wave] at hx
    rcases mem_union.mp hx with a|b
    · exact ih a
    obtain ⟨v,hv,w⟩ := mem_biUnion.mp b
    exact h.2.2.1 _ (ih hv) w

lemma wPatch (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ)
    (sm : (wave R Y (i+1+1)).card ≤ (wave R Y (i+1)).card+6) :
    Patch S R (wave R Y (i+1)) (wave R Y (i+1) \ wave R Y i)
      (wave R Y (i+1+1) \ wave R Y (i+1)) := by
  have ne : ∀ j, (wave R Y j).Nonempty := by
    intro j
    induction j with
    | zero => exact yn
    | succ j ih => exact ih.mono (wUp _ _ _)
  refine ⟨h,sp,wInside h ys _,sdiff_subset,ne _,?_,?_,?_⟩
  · intro v hv w hw
    by_cases t : w ∈ wave R Y (i+1)
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  · intro v hv nv
    have t : v ∈ wave R Y i := by
      by_contra no
      exact nv (mem_sdiff.mpr ⟨hv,no⟩)
    exact wStep v t
  rw [card_sdiff_of_subset (wUp _ _ _)]
  omega



lemma transCard (s : X ⊆ S) (h : Nice S R 4) (t : X.Nonempty)
    (a : ∀ v ∈ S, k ≤ (R v).card) (r : ∀ v ∈ X, R v ⊆ X ∪ Y) :
    (k ≤ Y.card+1 ∨ 8 < X.card) ∧ (k ≤ Y.card+2 ∨ 12 < X.card) ∧
    (k ≤ Y.card+3 ∨ 16 < X.card) := by
  have le : ∀ v ∈ X, k ≤ (R v ∩ X).card + Y.card := by
    intro v hv
    have d : R v ⊆ (R v ∩ X) ∪ Y := by
      intro w hw
      rcases mem_union.mp (r _ hv hw) with e|e
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,e⟩))
      exact mem_union.mpr (.inr e)
    exact (a _ (s hv)).trans ((card_le_card d).trans (card_union_le _ _))
  by_cases q : k ≤ Y.card+1
  · omega
  have good := h.subset s t (fun v hv => card_pos.mp (by have := le v hv;omega))
  have e2 : debt X (fun v => R v ∩ X) 2 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := le v hv;omega))
  have b2 := shen (k:=2) (L:=4) (by decide) (by decide) X _ good
  rw [rank,e2] at b2
  by_cases q : k ≤ Y.card+2
  · omega
  have e3 : debt X (fun v => R v ∩ X) 3 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (by dsimp;have := le v hv;omega))
  have b3 := shen (k:=3) (L:=4) (by decide) (by decide) X _ good
  rw [rank,e3] at b3
  by_cases q : k ≤ Y.card+3
  · omega
  have := four good (fun v hv => by have := le v hv;omega)
  omega

lemma base (h : Nice S R 4) (a : ∀ v ∈ S, k ≤ (R v).card) (hx : x ∈ S)
    (hi : i+2 ≤ 4) :
    (k ≤ (shell S R x (i+1)).card + 1 ∨ 10 ≤ (ball S R x (i+1)).card) ∧
    (k ≤ (shell S R x (i+1)).card + 2 ∨ 14 ≤ (ball S R x (i+1)).card) ∧
    (k ≤ (shell S R x (i+1)).card + 3 ∨ 18 ≤ (ball S R x (i+1)).card) := by
  let X := (ball S R x (i+1)).erase x
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have back : w ≠ x := by
      intro e
      subst w
      have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
      exact (mem_erase.mp hv).1 eq.symm
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have c : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx _)
  have t := transCard sx h ne a thin
  unfold Y at t
  omega


lemma base2 (h : Nice S R 4) (a : ∀ v ∈ S, k ≤ (R v).card) (hx : x ∈ S) (km : k ≤ 7) :
    2*k ≤ (ball S R x 2).card := by
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have deg := a _ hx
  have t := base (i:=0) h a hx (by decide)
  simp only [Nat.reduceAdd] at t
  omega

lemma weak (h : Nice S R 4) (a : ∀ v ∈ S, 7 ≤ (R v).card) : 27 ≤ S.card := by
  have low := sum_le_sum (s:=S) (fun x hx => Nat.add_le_add (base2 h a hx (by decide))
    (base2 h a hx (by decide)))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx (by decide : 2+2 ≤ 4))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega


lemma wD (h : Nice S R 4) (_ys : Y ⊆ S) (xs : X ⊆ S) (t : i + 2 ≤ 4)
    (q : ∀ v ∈ X, ∀ y ∈ Y, ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d v y) :
    Disjoint X (wave R Y i) := by
  apply disjoint_left.mpr
  intro v vx vw
  obtain ⟨y,hy,r,lr,ry⟩ := wNear vw
  obtain ⟨d,dp,dl,dw⟩ := q v vx y hy
  exact h.2.2.2 _ (xs vx) (d+r) (by omega) (by omega) (dw.join ry)

lemma wTrans (h : Nice S R 4) (a : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ) :
    ((wave R Y i).card + 6 ≤ (wave R Y (i+1)).card ∨ 9 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 5 ≤ (wave R Y (i+1)).card ∨ 13 ≤ (wave R Y i).card) ∧
    ((wave R Y i).card + 4 ≤ (wave R Y (i+1)).card ∨ 17 ≤ (wave R Y i).card) := by
  have ne : (wave R Y i).Nonempty := by
    induction i with
    | zero => exact yn
    | succ i ih => exact ih.mono (wUp _ _ _)
  have d : ∀ v ∈ wave R Y i, R v ⊆ wave R Y i ∪ (wave R Y (i+1) \ wave R Y i) := by
    intro v hv w hw
    by_cases t : w ∈ wave R Y i
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  have b := transCard (wInside h ys i) h ne a d
  rw [card_sdiff_of_subset (wUp _ _ _)] at b
  omega



lemma pairCut (p : Patch S R X D Y) (dc : D.card = 7) (xc : X.card = 13)
    (yc : Y.card = 4) : False := by
  have ds := p.dx.trans p.sb
  obtain ⟨u,ud,le⟩ := secondSource p.h ds (by omega) (card_pos.mp (by omega))
  have ss := singleton_subset_iff.mpr ud
  have f : fee R D {u} ≤ 1 := by
    have hd := feeAdd R D ∅ u
    have nz : fee R D ∅ = 0 := by simp [fee]
    rw [nz,Nat.zero_add,sdiff_empty] at hd
    exact hd.trans le
  have t : (D \ {u}).card = 6 := by rw [card_sdiff_of_subset ss,dc,card_singleton]
  obtain ⟨v,vd,lv⟩ := secondSource p.h (sdiff_subset.trans ds : D \ {u} ⊆ S)
    (by omega) (card_pos.mp (by omega))
  have q := feeAdd R D {u} v
  obtain ⟨vd',vu⟩ := mem_sdiff.mp vd
  have b := trimFee p.h p.sp p.sb p.dx p.ne p.pos p.thin p.old (insert_subset vd' ss)
    (show ({v,u}: Finset V).card = 2 by rw [card_insert_of_notMem vu,card_singleton])
    (by omega) p.hy (by decide)
  rw [yc,Nat.sub_self,Nat.mul_zero] at b
  omega

lemma sink (h : Nice S R 4) (ss : X ⊆ S) (nx : X.Nonempty) (sm : X.card ≤ 4) :
    ∃ v ∈ X, Disjoint X (R v) := by
  by_contra no
  have d : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_contra neg
    exact no ⟨v,hv,disjoint_left.mpr (fun u a b => neg ⟨u,mem_inter.mpr ⟨b,a⟩⟩)⟩
  have := (h.subset ss nx d).growth
  omega


structure Band (S : Finset V) (R : V → Finset V) (H Y : Finset V) : Prop where
  h : Nice S R 4
  sp : ∀ v ∈ S, 7 ≤ (R v).card
  hs : H ⊆ S
  ys : Y ⊆ S
  hc : H.card ≤ 7
  yc : Y.card = 6
  fw : Nice H (fun v => R v ∩ H) 4
  thin : ∀ v ∈ H, R v ⊆ H ∪ Y
  dis : Disjoint H Y

lemma Band.make (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hs : H ⊆ S) (ne : H.Nonempty) (hc : H.card ≤ 7)
    (ys : Y ⊆ S) (yc : Y.card = 6)
    (thin : ∀ v ∈ H, R v ⊆ H ∪ Y) (dis : Disjoint H Y) : Band S R H Y := by
  refine ⟨h,sp,hs,ys,hc,yc,h.subset hs ne ?_,thin,dis⟩
  intro v vh
  by_contra no
  have su : R v ⊆ Y := fun u hu => (mem_union.mp (thin v vh hu)).resolve_left
    (fun a => no ⟨u,mem_inter.mpr ⟨hu,a⟩⟩)
  have := sp _ (hs vh)
  have := card_le_card su
  omega

lemma Band.lanesCount (c : Band S R H Y) : 10 ≤ (lanes R H).card + H.card := by
  have a := shen (k:=2) (L:=4) (by decide) (by decide) H _ c.fw
  have t : debt H (fun v => R v ∩ H) 2 = (lanes R H).card := by
    unfold lanes debt
    rw [card_filter]
    apply sum_congr rfl
    intro v vh
    have p : 0 < (R v ∩ H).card := card_pos.mpr (c.fw.2.1 _ vh)
    dsimp
    split <;> omega
  rw [rank,t] at a
  have := c.hc
  omega

lemma Band.cost (c : Band S R H Y) (xh : x ∈ H) :
    7 ≤ (R x ∩ H).card + (R x ∩ Y).card := by
  have sub : R x ⊆ (R x ∩ H) ∪ (R x ∩ Y) := by
    intro v hv
    rcases mem_union.mp (c.thin x xh hv) with l|r
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,l⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,r⟩))
  exact (c.sp _ (c.hs xh)).trans ((card_le_card sub).trans (card_union_le _ _))

lemma Band.laneExit (c : Band S R H Y) (xl : x ∈ lanes R H) : Y ⊆ R x := by
  obtain ⟨xh,a⟩ := mem_filter.mp xl
  have b := c.cost xh
  have := c.yc
  have e : R x ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp e

lemma Band.few (c : Band S R H Y) :
    (H \ lanes R H).card + 10 ≤ 2*H.card := by
  have lu : lanes R H ⊆ H := filter_subset _ _
  rw [card_sdiff_of_subset lu]
  have := c.lanesCount
  have := card_le_card lu
  omega

lemma Band.near (c : Band S R H Y) (xh : x ∈ H) (yt : y ∈ Y) :
    ∃ d, 0 < d ∧ d ≤ 3 ∧ Walk R d x y := by
  by_contra no
  let W := H \ lanes R H
  have fault : ∀ v ∈ H, Near R 2 x v → v ∈ W := by
    intro v vh nv
    refine mem_sdiff.mpr ⟨vh,?_⟩
    intro good
    obtain ⟨d,dl,dw⟩ := nv
    exact no ⟨d+1,by omega,by omega,dw.join (edge (c.laneExit good yt))⟩
  have count : W.card ≤ 4 := by
    have := c.few
    have := c.hc
    unfold W
    omega
  have xw := fault x xh (Near.self _ _ _)
  let A := R x ∩ H
  have as' : A ⊆ W := by
    intro v hv
    exact fault v (mem_inter.mp hv).2 ⟨1,by decide,edge (mem_inter.mp hv).1⟩
  have big : 2 ≤ A.card := Nat.lt_of_not_ge
    (fun e => (mem_sdiff.mp xw).2 (mem_filter.mpr ⟨xh,e⟩))
  obtain ⟨u,ua,dis⟩ := sink c.h (as'.trans (sdiff_subset.trans c.hs))
    (card_pos.mp (by omega)) ((card_le_card as').trans count)
  obtain ⟨xu,uh⟩ := mem_inter.mp ua
  have uw := as' ua
  have bu : 2 ≤ (R u ∩ H).card := Nat.lt_of_not_ge
    (fun e => (mem_sdiff.mp uw).2 (mem_filter.mpr ⟨uh,e⟩))
  have sub : insert x (A ∪ (R u ∩ H)) ⊆ W := by
    apply insert_subset xw (union_subset as' ?_)
    intro v hv
    exact fault v (mem_inter.mp hv).2 ⟨2,by decide,(edge xu).join (edge (mem_inter.mp hv).1)⟩
  have nx : x ∉ A ∪ (R u ∩ H) := by
    intro m
    rcases mem_union.mp m with r|r
    · exact c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide) (edge (mem_inter.mp r).1)
    exact c.h.2.2.2 _ (c.hs xh) 2 (by decide) (by decide)
      ((edge xu).join (edge (mem_inter.mp r).1))
  have b := card_le_card sub
  rw [card_insert_of_notMem nx,card_union_of_disjoint (dis.mono_right inter_subset_left)] at b
  omega

lemma Band.nearTwo (hc : H.card ≤ 6) (c : Band S R H Y) (xh : x ∈ H) (yt : y ∈ Y) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d x y := by
  by_cases good : x ∈ lanes R H
  · exact ⟨1,by decide,by decide,edge (c.laneExit good yt)⟩
  have big : 2 ≤ (R x ∩ H).card :=
    Nat.lt_of_not_ge (fun e => good (mem_filter.mpr ⟨xh,e⟩))
  by_contra no
  have sub : insert x (R x ∩ H) ⊆ H \ lanes R H := by
    intro v hv
    rcases mem_insert.mp hv with rfl|r
    · exact mem_sdiff.mpr ⟨xh,good⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp r).2,fun vl => no
      ⟨2,by decide,by decide,(edge (mem_inter.mp r).1).join (edge (c.laneExit vl yt))⟩⟩
  have nx : x ∉ R x ∩ H := fun t => c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide)
    (edge (mem_inter.mp t).1)
  have t := card_le_card sub
  have lu : lanes R H ⊆ H := filter_subset _ _
  rw [card_sdiff_of_subset lu,card_insert_of_notMem nx] at t
  have := c.lanesCount
  omega


lemma Band.firstDis (c : Band S R H Y) : Disjoint H (wave R Y 1) := by
  apply disjoint_left.mpr
  intro u uh uw
  obtain ⟨v,vy,r,lr,ru⟩ := wNear uw
  obtain ⟨d,dp,dl,dw⟩ := c.near uh vy
  exact c.h.2.2.2 _ (c.hs uh) (d+r) (by omega) (by omega) (dw.join ru)

lemma littleBand (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) (sm : (wave R Y 1).card ≤ 12) :
    Band S R Y (wave R Y 1 \ Y) := by
  have ty : Y.card + 6 ≤ (wave R Y 1).card ∨ 9 ≤ Y.card :=
    (wTrans h sp ys (card_pos.mp (by omega)) 0).1
  have sub : Y ⊆ wave R Y 1 := wUp _ _ 0
  apply Band.make h sp ys (card_pos.mp (by omega)) (by omega)
    (sdiff_subset.trans (wInside h ys 1))
    (by rw [card_sdiff_of_subset sub];omega) _ disjoint_sdiff_self_right
  intro v vh u hu
  by_cases a : u ∈ Y
  · exact mem_union.mpr (.inl a)
  exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep (i:=0) (Y:=Y) v vh hu,a⟩))

lemma wTwo (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) : 18 ≤ (wave R Y 2).card := by
  by_cases low : (wave R Y 1).card ≤ 12
  · let Z := wave R Y 1 \ Y
    have p := littleBand h sp ys yc low
    have zc : Z.card = 6 := p.yc
    have zf : Z.card + 6 ≤ (wave R Z 1).card ∨ 9 ≤ Z.card :=
      (wTrans h sp p.ys (card_pos.mp (by omega : 0 < Z.card)) 0).1
    have t : Y ∪ wave R Z 1 ⊆ wave R Y 2 :=
      union_subset ((wUp _ _ 0).trans (wUp _ _ 1)) (wInc R sdiff_subset 1)
    have b := card_le_card t
    rw [card_union_of_disjoint p.firstDis] at b
    unfold Z at zf zc
    omega
  have yn := card_pos.mp (by omega : 0 < Y.card)
  by_contra no
  have t := wTrans h sp ys yn 1
  have u := card_le_card (wUp R Y 1)
  simp only [Nat.reduceAdd] at t u
  have p := wPatch h sp ys yn 0 (by simp only [Nat.reduceAdd];omega)
  have mx : (wave R Y 1).card ≤ 16 := by
    by_contra bad
    have good := h.subset p.sb p.ne p.pos
    have z : (wave R Y (0+1+1) \ wave R Y (0+1)).card = 0 := by
      rw [card_sdiff_of_subset (wUp _ _ _)]
      simp only [Nat.reduceAdd];omega
    have od : ∀ v ∈ wave R Y 1, 7 ≤ (R v ∩ wave R Y 1).card := by
      intro v hv
      have t := p.inside hv
      rw [z,Nat.add_zero] at t
      exact t
    have q : 27 ≤ (wave R Y 1).card := weak good od
    omega
  apply pairCut p
  · rw [card_sdiff_of_subset (wUp _ _ _)]
    change (wave R Y 1).card - Y.card = 7
    omega
  · simp only [Nat.reduceAdd];omega
  · rw [card_sdiff_of_subset (wUp _ _ _)]
    simp only [Nat.reduceAdd];omega

lemma Band.reach (c : Band S R H Y) (xH : x ∈ H) (dx : (R x ∩ H).card ≤ 4)
    (f : Band S R Y D) (yd : y ∈ D) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d x y := by
  have t := f.few
  have := c.yc
  have b := c.cost xH
  by_contra no
  have sub : R x ∩ Y ⊆ Y \ lanes R Y := by
    intro u hu
    obtain ⟨xu,uy⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨uy,fun ul => no
      ⟨2,by decide,by decide,(edge xu).join (edge (f.laneExit ul yd))⟩⟩
  have := card_le_card sub
  omega

lemma Band.wide (c : Band S R H Y) (hc : H.card = 7) (sm : S.card ≤ 28) :
    13 ≤ (wave R Y 1).card := by
  by_contra no
  let D := wave R Y 1 \ Y
  have f := littleBand c.h c.sp c.ys c.yc (by omega)
  let W := H.filter fun v => (R v ∩ H).card ≤ 4
  have ws : W ⊆ H := filter_subset _ _
  have nw : 5 ≤ W.card := by
    by_contra lt
    obtain ⟨X,xs,xc⟩ := exists_subset_card_eq
      (show 3 ≤ (H \ W).card by rw [card_sdiff_of_subset ws];omega)
    have xh : X ⊆ H := xs.trans sdiff_subset
    obtain ⟨v,vx,vf⟩ := sink c.h (xh.trans c.hs) (card_pos.mp (by omega)) (by omega)
    have su : R v ∩ H ⊆ H \ X := by
      intro u hu
      exact mem_sdiff.mpr ⟨(mem_inter.mp hu).2,fun a => disjoint_left.mp vf a (mem_inter.mp hu).1⟩
    have b := card_le_card su
    rw [card_sdiff_of_subset xh] at b
    exact (mem_sdiff.mp (xs vx)).2 (mem_filter.mpr ⟨xh vx,by omega⟩)
  have ds : Disjoint (W ∪ Y) (wave R D 2) := by
    apply wD c.h f.ys (union_subset (ws.trans c.hs) c.ys) (by decide)
    intro v hv u ud
    rcases mem_union.mp hv with a|b
    · exact c.reach (ws a) (mem_filter.mp a).2 f ud
    exact f.nearTwo c.yc.le b ud
  have b := card_le_card
    (union_subset (union_subset (ws.trans c.hs) c.ys) (wInside c.h f.ys 2))
  rw [card_union_of_disjoint ds,card_union_of_disjoint (c.dis.mono_left ws)] at b
  unfold D at b
  have := wTwo c.h c.sp f.ys f.yc
  have := c.yc
  omega


lemma Band.growth (c : Band S R H Y) (_xh : x ∈ H) :
    (wave R (R x ∩ Y) 1).card + (ball H (fun v => R v ∩ H) x 2).card ≤
    (ball S R x 2).card := by
  let B := ball H (fun v => R v ∩ H) x 2
  have bs : B ⊆ ball S R x 2 := by
    intro v hv
    obtain ⟨vd,r,lr,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨c.hs vd,r,lr,w.map id (fun _ _ t => (mem_inter.mp t).1)⟩
  have wt : wave R (R x ∩ Y) 1 ⊆ ball S R x 2 := by
    intro v hv
    obtain ⟨w,wy,r,lr,wv⟩ := wNear hv
    exact mem_filter.mpr ⟨wInside c.h (inter_subset_right.trans c.ys) _ hv,1+r,by omega,
      (edge (mem_inter.mp wy).1).join wv⟩
  have sm : wave R (R x ∩ Y) 1 ⊆ wave R Y 1 := by
    intro u hu
    rw [wave] at hu
    rcases mem_union.mp hu with a|b
    · exact wUp _ _ 0 (mem_inter.mp a).2
    obtain ⟨w,wh,wu⟩ := mem_biUnion.mp b
    exact wStep (Y:=Y) (i:=0) w (mem_inter.mp wh).2 wu
  have d : Disjoint B (wave R (R x ∩ Y) 1) :=
    c.firstDis.mono (filter_subset _ _) sm
  have u := card_le_card (union_subset bs wt)
  rw [card_union_of_disjoint d] at u
  exact (Nat.add_comm _ _).le.trans u

lemma Band.big (c : Band S R H Y) (hc : H.card = 7) (sm : S.card ≤ 28)
    (xl : x ∈ lanes R H) : 16 ≤ (ball S R x 2).card := by
  have t := c.growth (mem_filter.mp xl).1
  rw [inter_eq_right.mpr (c.laneExit xl)] at t
  have := c.wide hc sm
  have := volumes c.fw (mem_filter.mp xl).1 (by decide : 2 ≤ 4)
  omega

lemma Band.medium (c : Band S R H Y) (hc : H.card = 7)
    (xh : x ∈ H) : 15 ≤ (ball S R x 2).card := by
  have t := c.growth xh
  let B := ball H (fun v => R v ∩ H) x 2
  have ext : insert x (R x ∩ H) ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with rfl|e
    · exact ballX _ xh _
    exact mem_filter.mpr ⟨(mem_inter.mp e).2,1,by decide,edge e⟩
  have nx : x ∉ R x ∩ H := fun e => c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide)
    (edge (mem_inter.mp e).1)
  have ex := card_le_card ext
  rw [card_insert_of_notMem nx] at ex
  unfold B at ex
  have lb := volumes c.fw xh (by decide : 2 ≤ 4)
  have b := c.cost xh
  have a : (R x ∩ H).card ≤ 6 := by
    have sub : R x ∩ H ⊆ H.erase x := by
      intro v hv
      have ne : v ≠ x := by
        rintro rfl
        exact c.h.2.2.2 _ (c.hs xh) 1 (by decide) (by decide) (edge (mem_inter.mp hv).1)
      exact mem_erase.mpr ⟨ne,(mem_inter.mp hv).2⟩
    have := card_le_card sub
    rw [card_erase_of_mem xh,hc] at this;omega
  have yy : R x ∩ Y ⊆ S := inter_subset_right.trans c.ys
  have ne : (R x ∩ Y).Nonempty := card_pos.mp (by omega)
  by_cases small : (R x ∩ Y).card ≤ 4
  · obtain ⟨v,hv,d⟩ := sink c.h yy ne small
    have sub : (R x ∩ Y) ∪ R v ⊆ wave R (R x ∩ Y) 1 :=
      union_subset (wUp _ _ 0) (wStep (i:=0) (Y:=R x ∩ Y) v hv)
    have u := card_le_card sub
    rw [card_union_of_disjoint d] at u
    have := c.sp v (yy hv)
    omega
  have u : (R x ∩ Y).card + 6 ≤ (wave R (R x ∩ Y) 1).card ∨ 9 ≤ (R x ∩ Y).card :=
    (wTrans c.h c.sp yy ne 0).1
  have cap : (R x ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  have := c.yc
  by_cases high : 6 ≤ (R x ∩ Y).card
  · omega
  have q : 2 ≤ (R x ∩ H).card := by omega
  have z : 4 ≤ (ball H (fun v => R v ∩ H) x 2).card := by
    let A := R x ∩ H
    let T := fun v => R v ∩ H
    have ss : A ⊆ H := inter_subset_right
    by_cases aa : A.card ≥ 3
    · have su : insert x A ⊆ ball H T x 2 := by
        intro v hv
        rcases mem_insert.mp hv with rfl|e
        · exact ballX _ xh _
        exact mem_filter.mpr ⟨ss e,1,by decide,edge e⟩
      have nx : x ∉ A := fun e => c.fw.2.2.2 _ xh 1 (by decide) (by decide) (edge e)
      have := card_le_card su
      rw [card_insert_of_notMem nx] at this
      unfold T at this
      omega
    obtain ⟨v,va,dis⟩ := sink c.h (ss.trans c.hs) (c.fw.2.1 _ xh) (by omega)
    obtain ⟨w,wv⟩ := c.fw.2.1 _ (ss va)
    have su : insert w (insert x A) ⊆ ball H T x 2 := by
      intro u uh
      rcases mem_insert.mp uh with rfl|b
      · exact mem_filter.mpr ⟨(mem_inter.mp wv).2,2,by decide,(edge va).join (edge wv)⟩
      rcases mem_insert.mp b with rfl|e
      · exact ballX _ xh _
      exact mem_filter.mpr ⟨ss e,1,by decide,edge e⟩
    have nx : x ∉ A := fun e => c.fw.2.2.2 _ xh 1 (by decide) (by decide) (edge e)
    have nw : w ∉ insert x A := by
      intro e
      rcases mem_insert.mp e with rfl|e
      · exact c.fw.2.2.2 _ xh 2 (by decide) (by decide) ((edge va).join (edge wv))
      exact disjoint_left.mp dis e (mem_inter.mp wv).1
    have := card_le_card su
    rw [card_insert_of_notMem nw,card_insert_of_notMem nx] at this
    unfold A T at this;omega
  omega


lemma inverse (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 7)
    (sm : S.card ≤ 28) (hx : x ∈ S) (m : 15 ≤ (ball S R x 2).card) :
    (back S R x).card ≤ 12 := by
  have val := base (i:=1) h (fun v hv => (sp v hv).ge) hx (by decide)
  have t := numShell S R x 2
  simp only [Nat.reduceAdd] at val t
  have ds : Disjoint (back S R x) (ball S R x 3) := by
    apply disjoint_left.mpr
    intro u hu ub
    obtain ⟨r,lr,w⟩ := (mem_filter.mp ub).2
    exact h.2.2.2 _ hx (r+1) (by omega) (by omega) (w.join (edge (mem_filter.mp hu).2))
  have sub : (back S R x) ∪ (ball S R x 3) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b := card_le_card sub
  rw [card_union_of_disjoint ds] at b
  omega

lemma account (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 7)
    (sm : S.card ≤ 28) (hx : x ∈ S) (cheap : (ball S R x 2).card ≤ 14) :
    (∀ v ∈ R x, 15 ≤ (ball S R v 2).card) ∧
    3 ≤ ((R x).filter fun v => 16 ≤ (ball S R v 2).card).card := by
  have od : ∀ v ∈ S, 7 ≤ (R v).card := fun v hv => (sp v hv).ge
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have deg := sp _ hx
  have low := base2 h od hx (by decide)
  let Y := shell S R x 1
  have yc : Y.card = 6 := by unfold Y;omega
  have p : Patch S R ((ball S R x 1).erase x) (shell S R x 0) Y :=
    ballPatch (i:=0) h od hx (by decide) yc.le
  have eq : R x = (ball S R x 1).erase x := by
    have s : R x ⊆ (ball S R x 1).erase x := by
      intro v hv
      have nx : v ≠ x := by
        rintro rfl
        exact h.2.2.2 _ hx 1 (by decide) (by decide) (edge hv)
      exact mem_erase.mpr ⟨nx,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by decide,edge hv⟩⟩
    exact eq_of_subset_of_card_le s (by rw [card_erase_of_mem (ballX _ hx _)];omega)
  rw [← eq] at p
  have ds : Disjoint (R x) Y := by
    rw [eq]
    exact disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_erase.mp a).2)
  have c := Band.make h od p.sb p.ne deg.le (shellInside _ _ _ _) yc p.thin ds
  have sub : lanes R (R x) ⊆ (R x).filter (fun v => 16 ≤ (ball S R v 2).card) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,c.big deg sm hv⟩
  have := c.lanesCount
  exact ⟨fun _ a => c.medium deg a,(show 3 ≤ (lanes R (R x)).card by omega).trans (card_le_card sub)⟩


lemma capacity (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 7) (sm : S.card ≤ 28)
    (es : D ⊆ S) (g : V → Prop) [DecidablePred g] (a : ∀ v, g v → 15 ≤ (ball S R v 2).card)
    (l : ∀ x ∈ D, k ≤ ((R x).filter g).card) :
    D.card*k ≤ (S.filter g).card*12 := by
  let F := S.filter g
  have eq : (∑ x ∈ D, ((R x).filter g).card) = ∑ y ∈ F, (back D R y).card := by
    have all : ∀ x ∈ D, ((R x).filter g).card = (F.filter fun y => y ∈ R x).card := by
      intro x hx
      have t : (F.filter fun y => y ∈ R x) = (R x).filter g := by
        ext y
        simp only [F,mem_filter]
        exact ⟨fun b => ⟨b.2,b.1.2⟩,fun b => ⟨⟨h.2.2.1 _ (es hx) b.1,b.2⟩,b.1⟩⟩
      rw [t]
    rw [sum_congr (s₂:=D) (g:=fun x => (F.filter fun y => y ∈ R x).card) rfl all]
    simp only [back,card_filter]
    rw [sum_comm]
  have costs : ∀ y ∈ F, (back D R y).card ≤ 12 := by
    intro y hy
    have sub : back D R y ⊆ back S R y := by
      intro x hx
      exact mem_filter.mpr ⟨es (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (card_le_card sub).trans (inverse h sp sm (mem_filter.mp hy).1 (a y (mem_filter.mp hy).2))
  have le := sum_le_sum l
  have ge := sum_le_sum costs
  rw [sum_const,Nat.nsmul_eq_mul,eq] at le
  rw [sum_const,Nat.nsmul_eq_mul] at ge
  exact le.trans ge

lemma regular (h : Nice S R 4) (sp : ∀ v ∈ S, (R v).card = 7) :
    7*4 < S.card := by
  by_contra no
  have sm : S.card ≤ 28 := by omega
  let E := S.filter (fun x => (ball S R x 2).card ≤ 14)
  let F := S.filter (fun x => 15 ≤ (ball S R x 2).card)
  let G := S.filter (fun x => 16 ≤ (ball S R x 2).card)
  have es : E ⊆ S := filter_subset _ _
  have cov : S ⊆ E ∪ F := by
    intro v hv
    by_cases l : (ball S R v 2).card ≤ 14
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv,l⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv,by omega⟩))
  have cl := (card_le_card cov).trans (card_union_le _ _)
  have cf : E.card * 7 ≤ F.card * 12 := by
    refine capacity (k:=7) h sp sm es (fun x => 15 ≤ (ball S R x 2).card) (fun _ h => h) ?_
    intro x hx
    have b := (account h sp sm (es hx) (mem_filter.mp hx).2).1
    rw [filter_true_of_mem b,sp x (es hx)]
  have cg : E.card * 3 ≤ G.card * 12 :=
    capacity (k:=3) h sp sm es (fun x => 16 ≤ (ball S R x 2).card) (fun _ h => by omega)
      (fun _ hx => (account h sp sm (es hx) (mem_filter.mp hx).2).2)
  have cv : ∀ x ∈ S,
      29 + (if 15 ≤ (ball S R x 2).card then 1 else 0) +
        (if 16 ≤ (ball S R x 2).card then 2 else 0) ≤
      (ball S R x 2).card + (ball S R x 2).card +
        (if (ball S R x 2).card ≤ 14 then 1 else 0) := by
    intro x hx
    have b := base2 h (fun v hv => (sp v hv).ge) hx (by decide)
    split <;> split <;> split <;> omega
  have lo := sum_le_sum cv
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← sum_filter,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at lo
  change S.card*29 + F.card*1 + G.card*2 ≤
    (∑ x ∈ S, (ball S R x 2).card) + (∑ x ∈ S, (ball S R x 2).card) + E.card*1 at lo
  have up := sum_le_sum (s:=S) (fun x hx => cross h hx (by decide : 2+2 ≤ 4))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums] at up
  have lim := Nat.mul_le_mul_left S.card (by omega : S.card+1 ≤ 29)
  have := card_pos.mpr h.1
  omega

lemma seven (h : Nice S R 4) (sp : ∀ v ∈ S, 7 ≤ (R v).card) :
    7*4 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 7 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 7 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 4 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg

end Four

end Shen



/- Integer refinement of the arc count of Jian Shen, Directed Triangles in Digraphs
   (JCTB 1998), cf. Hamburger, Haxell and Kostochka (2007), section 3.
   We explicitly count the head of each arc and exploit strictness for small intersections. -/
namespace Shen
namespace Three
open Finset
open scoped Classical
open Shen.High (revWalk source shave)
open Shen.Six (volumes back revNear wave wNear wUp wStep feeZero shellInside)
open Shen.Five (wInc lanes)
open Shen.Mid (fee feeAdd)
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}



lemma small (h : Nice S R 3) (ss : D ⊆ S)
    (ne : D.Nonempty) (dc : D.card ≤ 6) :
    ∃ w ∈ D, (R w ∩ D).card ≤ 1 ∧ (D.card ≤ 3 → (R w ∩ D).card = 0) := by
  by_cases z : ∃ w ∈ D, (R w ∩ D).card = 0
  · obtain ⟨w,wd,q⟩ := z;exact ⟨w,wd,by omega,fun _ => q⟩
  have t : ∀ w ∈ D, (R w ∩ D).Nonempty :=
    fun w wd => card_pos.mp (Nat.pos_of_ne_zero (fun a => z ⟨w,wd,a⟩))
  have b := h.subset ss ne t
  have l := b.growth
  by_contra no
  have e : debt D (fun v => R v ∩ D) 2 = 0 := by
    apply sum_eq_zero
    intro w wd
    have v : 2 ≤ (R w ∩ D).card := Nat.lt_of_not_ge (fun a => no ⟨w,wd,a,by intro;omega⟩)
    exact Nat.sub_eq_zero_of_le v
  have := shen (k:=2) (L:=3) (by decide) (by decide) D _ b
  rw [rank,e] at this;omega

lemma edgeBound (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 7)
    (sm : S.card ≤ 21) (hx : x ∈ S) (xy : y ∈ R x) :
    7 + (back S R x).card + (back S R y).card + (R y ∩ R x).card ≤
      21 + (back S R x ∩ back S R y).card ∧
    ((R y ∩ R x).card ≤ 3 →
      7 + (back S R x).card + (back S R y).card + (R y ∩ R x).card <
      21 + (back S R x ∩ back S R y).card) := by
  let B := back S R x ∪ back S R y
  let D := R y ∩ R x
  have hy := h.2.2.1 _ hx xy
  have xs := h.2.2.1 x hx
  have ys := h.2.2.1 y hy
  have ds : D ⊆ S := inter_subset_left.trans ys
  have bs : B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have dy : y ∉ R y := fun a => h.2.2.2 y hy 1 (by decide) (by decide) (edge a)
  have ny : y ∉ B := by
    intro a
    rcases mem_union.mp a with t|t
    · exact h.2.2.2 x hx 2 (by decide) (by decide) ((edge xy).join (edge (mem_filter.mp t).2))
    exact dy (mem_filter.mp t).2
  have db : Disjoint (R y) B := by
    apply disjoint_left.mpr
    intro v vy vb
    rcases mem_union.mp vb with t|t
    · exact h.2.2.2 x hx 3 (by decide) (by decide)
        (((edge xy).join (edge vy)).join (edge (mem_filter.mp t).2))
    exact h.2.2.2 y hy 2 (by decide) (by decide)
      ((edge vy).join (edge (mem_filter.mp t).2))
  have mix : B.card + (back S R x ∩ back S R y).card =
      (back S R x).card + (back S R y).card := card_union_add_card_inter _ _
  have count : ∀ W : Finset V, W ⊆ S → y ∉ W → Disjoint W B →
      (R y ∪ W).card + B.card + 1 ≤ S.card := by
    intro W ws yw wb
    have sub := insert_subset hy (union_subset (union_subset ys ws) bs)
    have t := card_le_card sub
    have no : y ∉ (R y ∪ W) ∪ B := by simp [dy,yw,ny]
    rw [card_insert_of_notMem no,card_union_of_disjoint (disjoint_union_left.mpr ⟨db,wb⟩)] at t
    exact t
  have deg := sp y hy
  by_cases ne : D.Nonempty
  · have dc : D.card ≤ 6 := by
      have su : D ⊆ (R x).erase y :=
        fun u hu => mem_erase.mpr ⟨by rintro rfl;exact dy (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
      have t := card_le_card su
      rw [card_erase_of_mem xy,sp x hx] at t;omega
    obtain ⟨w,wd,le,dz⟩ := small h ds ne dc
    obtain ⟨yw,xw⟩ := mem_inter.mp wd
    have ws := ds wd
    have wb : Disjoint (R w) B := by
      apply disjoint_left.mpr
      intro v vw vb
      rcases mem_union.mp vb with t|t
      · exact h.2.2.2 x hx 3 (by decide) (by decide)
          (((edge xw).join (edge vw)).join (edge (mem_filter.mp t).2))
      exact h.2.2.2 y hy 3 (by decide) (by decide)
        (((edge yw).join (edge vw)).join (edge (mem_filter.mp t).2))
    have yn : y ∉ R w := fun a => h.2.2.2 y hy 2 (by decide) (by decide) ((edge yw).join (edge a))
    have b := count _ (h.2.2.1 _ ws) yn wb
    have sub : D ∪ R w ⊆ R y ∪ R w := union_subset_union inter_subset_left Subset.rfl
    have l := card_le_card sub
    have g := card_union_add_card_inter D (R w)
    rw [sp w ws,inter_comm D (R w)] at g
    unfold D at *
    omega
  have b := count _ ys dy db
  rw [union_idempotent] at b
  have e : D.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  unfold D at e
  omega


lemma interchange (h : Nice S R 3) (f : V → V → ℕ) :
    (∑ u ∈ S, ∑ v ∈ R u, f u v) = ∑ v ∈ S, ∑ u ∈ back S R v, f u v := by
  have e : ∀ u ∈ S, (∑ v ∈ R u, f u v) =
      ∑ v ∈ S, if v ∈ R u then f u v else 0 := by
    intro u hu
    rw [← sum_filter]
    have eq : S.filter (fun v => v ∈ R u) = R u := by
      ext v;rw [mem_filter]
      exact ⟨And.right,fun a => ⟨h.2.2.1 _ hu a,a⟩⟩
    rw [eq]
  rw [sum_congr rfl e,sum_comm]
  simp only [back,sum_filter]

lemma triangleSum (h : Nice S R 3) :
    (∑ x ∈ S, ∑ y ∈ R x, (R y ∩ R x).card) =
    ∑ x ∈ S, ∑ y ∈ R x, (back S R x ∩ back S R y).card := by
  rw [interchange h (fun x y => (R y ∩ R x).card)]
  apply sum_congr rfl
  intro y hy
  have e : ∀ v ∈ R y, back S R y ∩ back S R v =
      (back S R y).filter (fun w => v ∈ R w) := by
    intro v hv
    ext u
    simp only [mem_filter,mem_inter,back]
    tauto
  have f : ∀ x ∈ back S R y, R y ∩ R x = (R y).filter (fun v => v ∈ R x) := by
    intro x hx
    ext u
    exact mem_inter.trans mem_filter.symm
  rw [sum_congr (g:=fun v => ((back S R y).filter (fun w => v ∈ R w)).card)
      rfl (fun v hv => congrArg card (e v hv)),
    sum_congr (g:=fun x => ((R y).filter (fun v => v ∈ R x)).card)
      rfl (fun x hx => congrArg card (f x hx))]
  simp only [card_filter]
  rw [sum_comm]

lemma quadratic (d : ℕ) : 14*d ≤ d*d + 49 := by
  by_cases h : 7 ≤ d
  · have l := Nat.mul_le_mul_right (d-7) h
    have a := Nat.mul_le_mul_left d h
    rw [Nat.mul_sub,Nat.mul_sub] at l;omega
  have l := Nat.mul_le_mul_right (7-d) (show d ≤ 7 by omega)
  have a := Nat.mul_le_mul_left d (show d ≤ 7 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at l;omega

lemma smallEdge (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 7)
    (hx : x ∈ S) : ∃ y ∈ R x, (R y ∩ R x).card ≤ 3 := by
  obtain ⟨v,hv⟩ := h.2.1 x hx
  have s : (R x).erase v ⊆ S := (erase_subset _ _).trans (h.2.2.1 _ hx)
  have q : ((R x).erase v).card = 6 := by rw [card_erase_of_mem hv,sp x hx]
  obtain ⟨y,hy,l,_⟩ := small h s (card_pos.mp (by omega)) q.le
  have sub : R y ∩ R x ⊆ insert v (R y ∩ (R x).erase v) := by
    intro u hu
    by_cases t : u = v
    · exact mem_insert.mpr (.inl t)
    exact mem_insert_of_mem (mem_inter.mpr
      ⟨(mem_inter.mp hu).1,mem_erase.mpr ⟨t,(mem_inter.mp hu).2⟩⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  exact ⟨y,(mem_erase.mp hy).2,by omega⟩

lemma regular (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 7) :
    7*3 < S.card := by
  by_contra no
  have sm : S.card ≤ 21 := by omega
  have b : ∀ x ∈ S,
      (∑ y ∈ R x, (7 + (back S R x).card + (back S R y).card + (R y ∩ R x).card))
      < ∑ y ∈ R x, (21 + (back S R x ∩ back S R y).card) := by
    intro x hx
    obtain ⟨y,hy,m⟩ := smallEdge h sp hx
    exact sum_lt_sum (fun _ a => (edgeBound h sp sm hx a).1)
      ⟨y,hy,(edgeBound h sp sm hx hy).2 m⟩
  obtain ⟨u,hu⟩ := h.1
  have global := sum_lt_sum (fun a t => (b a t).le) ⟨u,hu,b u hu⟩
  have tt : (∑ x ∈ S, (back S R x).card) = S.card * 7 := by
    have u := interchange h (fun _ _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at u
    rw [← u,sum_congr rfl sp,sum_const,Nat.nsmul_eq_mul]
  have fin : (∑ x ∈ S, ∑ y ∈ R x, (back S R y).card) =
      ∑ y ∈ S, (back S R y).card * (back S R y).card := by
    rw [interchange h (fun _ y => (back S R y).card)]
    simp only [sum_const,Nat.nsmul_eq_mul]
  have sq := sum_le_sum (s:=S) (fun x _ => quadratic (back S R x).card)
  rw [← mul_sum,tt,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at sq
  have const : ∀ f : V → ℕ, (∑ x ∈ S, ∑ _ ∈ R x, f x) = 7 * ∑ x ∈ S, f x := by
    intro f
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const,Nat.nsmul_eq_mul,sp x hx]
  simp only [sum_add_distrib] at global
  rw [triangleSum h,fin,const (fun _ => 7),const (fun _ => 21),const (fun x => (back S R x).card),
      tt,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at global
  omega

lemma seven (h : Nice S R 3) (sp : ∀ v ∈ S, 7 ≤ (R v).card) :
    7*3 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 7 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 7 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 3 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg

end Three

end Shen

namespace Shen
open Finset
open scoped Classical

lemma sevenHigh (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop)
    (nl : ∀ x, ¬ A x x) (od : ∀ x, 7 ≤ (univ.filter (A x)).card)
    (hn : 15 ≤ Fintype.card V) :
    ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V+7-1)/7 ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, A (f i) (f ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V+7-1)/7
  have hl : 3 ≤ L := by dsimp [L];omega
  have b : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_contra no
    have good : Nice univ R L := by
      refine ⟨univ_nonempty,fun x _ => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 7) (od x)),
        fun _ _ => subset_univ _,?_⟩
      intro x _ d hd dl w
      exact no ⟨d,hd,dl,x,w⟩
    have high : 7 * L < (univ : Finset V).card := by
      by_cases e : L = 3
      · rw [e] at good ⊢;exact Three.seven good (fun v _ => od v)
      by_cases e : L = 4
      · rw [e] at good ⊢;exact Four.seven good (fun v _ => od v)
      by_cases e : L = 5
      · rw [e] at good ⊢;exact Five.seven good (fun v _ => od v)
      by_cases e : L = 6
      · rw [e] at good ⊢;exact Six.seven good (fun v _ => od v)
      by_cases e : L = 7
      · rw [e] at good ⊢;exact Mid.seven good (fun v _ => od v)
      exact High.seven good (by omega) (fun v _ => od v)
    have := high
    rw [card_univ] at this
    dsimp [L] at this
    omega
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R b (fun x hx => nl x (mem_filter.mp hx).2)
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩


end Shen

theorem Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    ∀ A, Prem A 7 → 15 ≤ Fintype.card V → Fintype.card V ≤ 77 → Target A 7) := by
  classical
  intro V inst ne
  dsimp only
  intro A prem hn _
  exact Shen.sevenHigh V A prem.2.1 prem.2.2 hn
