import Conjectures.Erdos.P556.NineEmpty
import Conjectures.Erdos.P556.OddSmallCaps
import Conjectures.Erdos.P556.OddTeenSeed
import Conjectures.Erdos.P556.OddTenBound
import Conjectures.Erdos.P556.OddTwoColourRamsey
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OddGain
section
namespace Erdos556.OddGain
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddAggregate (floorWithLoss)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def credit (k p : ℕ) := (6*k+61-5*p)/2

def charge (k l m : ℕ) :=
  max ((l*m + k*m + k*(l-(k+1)) - (k*k + 9*k)) / (k+1)) (m+4+4*(l-1)-k)

def price (k l m g : ℕ) :=
  let d := min l (2*k-14)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g

def certLoss (k l : ℕ) :=
  let d := min l (2*k-14)
  price k l (8*k+1) (98-credit k l) ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + OddPanFinish.charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l + 19 ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-12-l) ≤ k*l ∧
  ∀ i : Fin 17, price k l (8*k+1-(17+i.val)) (credit k (17+i.val))

instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossTable : ∀ i : Fin 4, ∀ j : Fin 11, 17+2*j.val < 2*(16+i.val) →
    certLoss (16+i.val) (17+2*j.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossCheck (hk : 16 ≤ k) (up : k ≤ 19)
    (hl : 17 ≤ l) (odd : l % 2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
  exact h (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bill {m z s : ℕ} (hk : 16 ≤ k) (hm : 4*k ≤ m) (hs : z+s ≤ m)
    (case : z+s+9 ≤ m ∨ z+5 ≤ k) :
    s*min k z + k*k + 9*k ≤ k*m := by
  rcases case with many|few
  · have h := singleton (k:=k) (m:=m-9) (show 2*k ≤ m-9 by omega)
      (show z+s ≤ m-9 by omega)
    have l := Nat.mul_le_mul_left k (show 9 ≤ m by omega)
    rw [Nat.mul_sub] at h
    omega
  have h := singleton (k:=k-5) (m:=m) (by omega) hs
  rw [min_eq_right (by omega),Nat.sub_mul,Nat.mul_sub,Nat.sub_mul] at h
  rw [min_eq_right (by omega)]
  have l := Nat.mul_le_mul_right k (show 5 ≤ k by omega)
  have j := Nat.mul_le_mul_right m (show 5 ≤ k by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chooseCharge (hk : 16 ≤ k) (hl : 17 ≤ l) (odd : l % 2=1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    let U := S \ C
    counts G C U 1 * min k (counts G C U 0) + k*k + 9*k ≤ k*m ∨
      OddGeneral.contacts G C U + k ≤ m+4+4*(l-1) := by
  let U := S \ C
  let H := U.filter fun x => 2 ≤ d G C x
  let R := U \ H
  have hs : H ⊆ U := filter_subset ..
  have cr : #R+#H = #U := card_sdiff_add_card_eq_card hs
  have zr : counts G C U 0 + counts G C U 1 = #R := by
    have split : R = (U.filter fun x => d G C x = 0) ∪ (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    have sep : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) :=
      disjoint_left.mpr fun x hx hy =>
        by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
    rw [split,card_union_of_disjoint sep];rfl
  change #U ≤ m at um
  by_cases c : counts G C U 0 + counts G C U 1 + 9 ≤ m ∨ counts G C U 0 +5 ≤ k
  · exact Or.inl (bill (s:=counts G C U 1) (z:=counts G C U 0) hk hm (by omega) c)
  push Not at c
  have low : OddGeneral.contacts G C R = counts G C U 1 := by
    have step (x : V) (hx : x ∈ R) : d G C x = if d G C x = 1 then 1 else 0 := by
      obtain ⟨p,n⟩ := mem_sdiff.mp hx
      have a : ¬2 ≤ d G C x := fun h => n (mem_filter.mpr ⟨p,h⟩)
      split <;> omega
    have eq : (R.filter fun x => d G C x = 1) = (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    unfold OddGeneral.contacts
    rw [sum_congr rfl step,← sum_filter,eq,sum_const,smul_eq_mul,mul_one];rfl
  have high : OddGeneral.contacts G C H ≤ #H +4*(l-1) := by
    by_cases big : 2 ≤ #H
    · have a : OddGeneral.contacts G C H ≤ ((l+1)/2) * #H := by
        apply sumPair G big
        intro x hx y hy ne
        have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne
        omega
      have b := Nat.mul_le_mul_left ((l+1)/2-1) (show #H ≤ 8 by omega)
      rw [Nat.sub_mul,one_mul] at b
      omega
    have d : OddGeneral.contacts G C H ≤ #H*l := by
      unfold OddGeneral.contacts
      exact (sum_le_sum (s:=H) (fun x _ =>
        show d G C x ≤ l from (card_le_card (filter_subset ..)).trans hC.le)).trans
        (by rw [sum_const,smul_eq_mul])
    have m := Nat.mul_le_mul_right l (show #H ≤ 1 by omega)
    rw [one_mul] at m
    omega
  have split : OddGeneral.contacts G C R + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  right
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactCharge (hk : 16 ≤ k) (odd : l % 2=1) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  rcases chooseCharge hk hl odd hC sub cycle avoid hm um with pay|alt
  case inr =>
    unfold charge
    omega
  change #U ≤ m at um
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega

open OddBlock
variable {H : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem smallPan (hk : 16 ≤ k) (ku : k ≤ 19) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (att : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : NoCut G S) (occ : OddIn G S) (free : ¬Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l % 2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨l,hl,le,o,cy,no⟩ := OddSmall.seed16 G hk cap ht h weak occ nc free
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  have hC : #C=l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  exact ⟨l,C,sub,hl,o,by omega,hC,cycle,no,
    OddSmallEar.cutoff hk ku ht size cap att h weak nc free hl o (by omega) hC sub cycle no⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 16 ≤ k) (ku : k ≤ 19) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l % 2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  by_cases eq : S = H
  · subst S
    exact smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
      low nc occ free
  have cap := small_piece G global st pc least eq
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
    smallPan hk ku le_rfl lo (by omega) (fun _ => cap) bl low nc occ free
  have lim := (lossCheck hk ku hl o hu).2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := OddPanFinish.contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega

def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then credit k (8*k+1-m) else 98

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem monotone {m n : ℕ} (hk : 16 ≤ k) (ku : k ≤ 19) (le : m ≤ n) :
    budget k m ≤ budget k n := by
  unfold budget credit
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem step (hk : 16 ≤ k) (ku : k ≤ 19) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+17 ≤ #S ∧
      edges G S + k*#R + budget k #R ≤ edges G R + k*#S + budget k #S := by
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  refine ⟨R,rs,by omega,?_⟩
  obtain ⟨big,small,_,_,_,mid⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 4*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hk o hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  by_cases deep : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    unfold budget
    split_ifs <;> omega
  by_cases thin : #S+17 ≤ 8*k+1
  · let j := 8*k+1-#S
    have lim : 17 ≤ j ∧ j < 34 := by unfold j;omega
    have v := mid ⟨j-17,by omega⟩
    simp only [show 17+(j-17)=j by omega] at v
    have := pay (by unfold j;omega : #S ≤ 8*k+1-j) (by omega) v
    unfold budget credit j at *
    split_ifs <;> omega
  have top := pay size (by omega) big
  have rel : #R+l ≤ #S := by omega
  unfold budget credit at *
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem gain (hk : 16 ≤ k) (ku : k ≤ 19) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := monotone hk ku le
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem singletonPrice {B : Finset V} (hk : 16 ≤ k) (ku : k ≤ 19)
    (free : ¬OddIn G B) (st : strict G k B)
    (best : ∀ R, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R)
    (x : V) (out : x ∉ B) (size : #(insert x B) ≤ 8*k+1)
    (avoid : ¬Occurs G (insert x B) (2*k+1)) :
    d G B x ≤ k + (if #(insert x B)+12 ≤ 8*k+1 then 0 else 19) := by
  by_cases big : k < d G B x
  case neg => omega
  let H := insert x B
  have hx : x ∈ H := mem_insert_self x B
  have hb : H.erase x = B := erase_insert out
  have card : #H = #B + 1 := card_insert_of_notMem out
  have edge : edges G H = edges G B + d G B x := by
    have p := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
    rwa [sdiff_singleton_eq_erase,hb,one,add_zero,sum_singleton] at p
  have odd : OddIn G H := by
    by_contra no
    have := best H no
    rw [card,Nat.mul_add,Nat.mul_one] at this
    omega
  have strictH := OddSmallRound.strictInsert G st x out big
  obtain ⟨l,C,sub,hl,o,hu,hC,cy,missing,_⟩ :=
    unattached G hk ku (H:=H) size strictH odd avoid
  have miss : ¬OddIn G (H.erase x) := by rwa [hb]
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cy
    exact miss ⟨l,by omega,o,f,fi,fun i =>
      mem_erase.mpr ⟨by intro h; exact no (h ▸ fm i),sub (fm i)⟩,fe⟩
  have sm : ¬OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := mantel G sm
  rw [card_erase_of_mem cx,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr cx)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem cx,hC]
  let U := H \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rb : R ⊆ B := by
    intro y hy
    have m := mem_sdiff.mp (mem_sdiff.mp hy).1
    rw [← hb]
    exact mem_erase.mpr ⟨fun e => m.2 (e.symm ▸ cx),m.1⟩
  have rf : ¬OddIn G R := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact free ⟨j,hj,jo,f,fi,fun i => rb (fm i),fe⟩
  have a : #U + #C = #H := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G H = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #B + k = k * #R + k * #X + k*l := by
    rw [← Nat.mul_add,← Nat.mul_add,b,← hC,a,card,Nat.mul_add,
      Nat.mul_one]
  have v := best R rf
  obtain ⟨_,_,_,full,small,_⟩ := lossCheck hk ku hl o hu
  change #H ≤ 8*k+1 at size
  change d G B x ≤ k + (if #H+12 ≤ 8*k+1 then 0 else 19)
  split
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-12-l) (by omega)
      (show #U ≤ 8*k+1-12-l by omega)
    unfold U at *
    omega
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-l) (by omega)
      (show #U ≤ 8*k+1-l by omega)
    unfold U at *
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_odd16 (n : ℕ) (hn : 33 ≤ n) (odd : n % 2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 41 ≤ n
  · exact OddPanFinish.ramsey_odd20 n high odd
  intro c
  let k := n/2
  have hk : 16 ≤ k := by unfold k;omega
  have up : k ≤ 19 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddSmallRound.finish hk (by omega) eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · have first := floorWithLoss (σ:=19) (by omega) eq avoid g B s col (by
      intro x out
      have a := singletonPrice hk up free st best x out (limit _) (none g _)
      unfold G at a
      split at a <;> omega)
    have len : #(univ \ B) + #B = 8*k+1 :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp [eq])
    apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    have a := singletonPrice hk up free st best x out (limit _) (none g _)
    rw [card_insert_of_notMem out, if_pos (by omega)] at a
    exact a
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain hk up (limit H) hs (none g H)
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    have lim : budget k #H ≤ 15*k-142 := by unfold budget credit;split_ifs <;> omega
    unfold G at *
    omega

end Erdos556.OddGain
end

-- NineCircular
section
namespace Erdos556.Nine.Gap

open Finset Six Levels Detour

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C U : Finset V} {ℓ : Nat} {p : Nat → Nat}

structure Rim (S C : Finset V) (ℓ : Nat) : Prop where
  size : 2 ≤ ℓ
  card : #C = ℓ
  sub : C ⊆ S
  cycle : Occurs G C ℓ
  no : ¬ Occurs G S (ℓ+2)

variable {G}

namespace Rim

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pack (s : Rim G S C ℓ) (P : List V)
    (walk : Walk (S \ C) (wt G (d G C)) P) : (P.map (d G C)).sum ≤ ℓ := by
  have pos := s.size
  let _ : NeZero ℓ := ⟨by omega⟩
  by_cases hp : P = []
  · simp [hp]
  let v := fun i : Nat => P[i]?.getD (P.head hp)
  have vi (i : Nat) (h : i < P.length) : v i = P[i] := by
    simp [v,List.getElem?_eq_getElem h]
  have step (i : Nat) (hi : i+1 < P.length) : kept G (d G C) (v i) (v (i+1)) := by
    rw [vi _ (by omega),vi _ hi]
    exact (wt_pos G _ _ _).mp (walk.chain.getElem i hi)
  have window (t r : Nat) (len : r ≤ ℓ+1) (lim : t+r ≤ P.length) :
      (∑ i ∈ range r, d G C (v (t+i))) ≤ ℓ := by
    refine EvenCore.window G s.size s.card s.sub s.cycle s.no
      (x:=fun i => v (t+i)) len ?_ ?_ (fun i _ => (step (t+i) (by omega)).1)
    · intro i hi
      rw [vi _ (by omega)]
      exact walk.sub _ (List.getElem_mem _)
    · intro i j hi hj eq
      rw [vi _ (by omega),vi _ (by omega)] at eq
      exact Nat.add_left_cancel ((List.getElem_inj walk.nd).mp eq)
  have len : P.length ≤ ℓ+1 := by
    by_contra h
    have z (t : Nat) (ht : t ≤ 1) : d G C (v (t+0)) = 0 :=
      EvenCore.zero_first (fun i => d G C (v (t+i))) (window t (ℓ+1) le_rfl (by omega))
        (fun i _ => (step (t+i) (by omega)).2)
    have e := (step 0 (by omega)).2
    have x : d G C (v 0) = 0 := z 0 (by decide)
    have y : d G C (v (0+1)) = 0 := z 1 (by decide)
    omega
  rw [EvenCore.sum_list P _ v vi]
  simpa using window 0 _ len (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem budget (s : Rim G S C ℓ) : Budget G (S \ C) (d G C) ℓ := price G s.pack

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem privateHigh (s : Rim G S C ℓ) (z : V) (hz : z ∈ S \ C) :
    d G (level (S \ C) (d G C) (ℓ/2)) z ≤ 1 := by
  let _ : NeZero ℓ := ⟨by have := s.size; omega⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨mx,zx⟩ := mem_filter.mp hx
  obtain ⟨my,zy⟩ := mem_filter.mp hy
  obtain ⟨ux,ax⟩ := mem_filter.mp mx
  obtain ⟨uy,ay⟩ := mem_filter.mp my
  by_contra xy
  have walk : Walk (S \ C) (wt G (d G C)) [x,z,y] := by
    have := s.size
    refine ⟨by simpa only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] using And.intro ux (And.intro hz uy),by simp [zx.ne.symm,zy.ne,xy],?_⟩
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,wt_pos]
    exact ⟨⟨zx.symm,by omega⟩,⟨zy,by omega⟩⟩
  have e := s.pack _ walk
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e
  omega

end Rim

structure Layers (p H L : Nat → Nat) (ℓ m E A : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  ceil : ∀ i, ℓ ≤ i → H i = 0
  pair : ∀ i j, 2 ≤ H i → 1 ≤ H j → i+j < ℓ
  area : A = H 0 + prefixSum H 6
  cost : A + (L 0 + prefixSum L 6) ≤ ℓ*m
  exterior : E ≤ p m
  scarce : E ≤ m + p (m-H (ℓ/2))
  low : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(H 0-H 1))
  high : ∀ i, 1 ≤ i → E ≤ L i + p (m-H i)

namespace Rim

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem scarce (s : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    edges G (S \ C) ≤ #(S \ C) +
      p (#(S \ C) - #(level (S \ C) (d G C) (ℓ/2))) := by
  let U := S \ C
  let Q := level U (d G C) (ℓ/2)
  have sub : Q ⊆ U := filter_subset ..
  have e := ih (U \ Q) sdiff_subset
  change edges G (U \ Q) ≤ p #(U \ Q) at e
  rw [card_sdiff_of_subset sub] at e
  have cross : (∑ x ∈ Q, d G U x) = ∑ z ∈ U, d G Q z := by
    simpa [d] using sum_cross_weighted G Q U (fun _ => 1)
  have cost : (∑ z ∈ U, d G Q z) ≤ #U := by
    simpa using (sum_le_sum (s:=U) (f:=fun z => d G Q z) (g:=fun _ => 1) s.privateHigh)
  have eq : (∑ x ∈ Q, d G U x) = 2*edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
    simp only [split_d G sub,sum_add_distrib,hand]
  change edges G U ≤ #U + p (#U-#Q)
  rw [split_edges G sub]
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cap (s : Rim G S C ℓ) (x : V) : d G C x ≤ ℓ :=
  (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans s.card.le

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem layers (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    Layers p (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) := by
  let U := S \ C
  let a := d G C
  have bd : ∀ x ∈ U, a x ≤ 7 := fun x _ => (s.cap x).trans small
  refine ⟨card_le_card (filter_subset ..),fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,?_,level_area (by decide : 1 ≤ 7) bd,?_,ih _ (Subset.refl _),s.scarce ih,?_,
    high_charge G ih⟩
  · intro i hi
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    exact not_lt_of_ge ((s.cap x).trans hi) (mem_filter.mp hx).2
  · intro i j hi hj
    obtain ⟨x,hx⟩ := card_pos.mp hj
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < #(level U a i) from hi) x
    obtain ⟨ux,ax⟩ := mem_filter.mp hx
    obtain ⟨uy,ay⟩ := mem_filter.mp hy
    have b := pair_cap G s.size s.card s.sub s.cycle s.no _ ux _ uy ne.symm
    unfold a at ay
    omega
  · have e := s.budget
    unfold Budget at e
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at e
    rw [Nat.add_comm] at e
    rw [level_measure (fun x => d (retained G a) U x) (by decide : 1 ≤ 7) bd] at e
    exact e
  · have b := (low_charge G ih a).1
    have h := card_le_card (show level U a 0 ⊆ U from filter_subset ..)
    rw [show #U-(#U-#(level U a 0)) = #(level U a 0) by omega] at b
    exact b

end Rim

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Rim.reduce (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    {t : Nat} (arith : ∀ H L E A, Layers p H L ℓ #(S \ C) E A → E+A ≤ t) :
    edges G S ≤ edges G C + t := by
  have h := arith _ _ _ _ (s.layers small ih)
  have sub : S \ C ⊆ S := sdiff_subset
  rw [split_edges G sub,Finset.sdiff_sdiff_eq_self s.sub]
  omega

end Erdos556.Nine.Gap
end

-- OddEarlyRound
section
namespace Erdos556.OddEarlyRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock

variable {m k : ℕ} {c : Coloring m} {g : Color}

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (f (n+1)) (peak f n)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem peak_le (f : ℕ → ℕ) {n z : ℕ} (le : z ≤ n) : f z ≤ peak f n := by
  induction n with
  | zero => simp [show z=0 by omega,peak]
  | succ n ih =>
    rw [peak]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

def price (k t a : ℕ) : ℕ :=
  let u := 2*k+1+t-a
  pairs (2*k) + peelCost u + a*(t-a) - (peelCost (2*k) + (k-1)*u)

def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=8 then 158 else 201) else peak (price k (6*k-s)) (6*k-s)

private def score (k x : ℕ) :=
  x*x + 4*k*x + 4*budget k (if x=0 then 0 else 4*k+x)

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + peak (score k) (min y (4*k+10-(x+y))) <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked : check 8 = true ∧ check 9 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arithmetic (hk : 8 ≤ k) (up : k ≤ 9)
    (x y z : ℕ) (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=8 ∨ k=9 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ peak (score k) (min y (4*k+10-(x+y))) := peak_le _ (by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem adaptivePrice (hk : 2 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    (U : Finset (Vertex m)) :
    edges (c.colourGraph g) U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  unfold G at pay
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := peak_le (price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ peak (price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofEmpty (hk : 8 ≤ k) (up : k ≤ 9) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (paths : ∀ g : Color, ∀ B : Finset (Vertex m), ∀ s : Vertex m → Bool,
      strict (c.colourGraph g) k B → Low.Bip (c.colourGraph g) B s →
      ∃ t, Low.Supply c g B t k (2*k-5))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=8 then 158 else 201)) : False := by
  apply OddLowRound.finish (by omega) eq avoid (budget k) (arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨t,r⟩ := paths g B s st col
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,t,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> split <;> simp_all
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best

end Erdos556.OddEarlyRound
end

-- OddMidLowSeed
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k : Nat} {P : List V}

open Lift

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rectangles {U A B C D : Finset V} {t : Bool}
    (b : Bip G S s) (us : U ⊆ S)
    (a : A ⊆ side s U t) (e : B ⊆ side s U (!t)) (c : C ⊆ side s U t)
    (f : D ⊆ side s U (!t)) (dis : Disjoint A C)
    (first : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    (second : ∀ v ∈ C, ∀ w ∈ D, ¬G.Adj v w) :
    4*(edges G U + #A*#B + #C*#D) ≤ #U*#U := by
  let L := side s U t
  let R := side s U (!t)
  have short {z : V} {T : Finset V} (h : T ⊆ R)
      (miss : ∀ w ∈ T, ¬G.Adj z w) : d G R z + #T ≤ #R := by
    have sep : Disjoint (N G R z) T :=
      disjoint_left.mpr fun _ hz ht => miss _ ht (mem_filter.mp hz).2
    rw [d,←card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) h)
  have paid : (∑ z ∈ L, (d G R z + (if z ∈ A then #B else 0) +
      (if z ∈ C then #D else 0))) ≤ ∑ _ ∈ L, #R := by
    refine sum_le_sum fun z _ => ?_
    by_cases za : z ∈ A
    · rw [if_pos za,if_neg (disjoint_left.mp dis za),add_zero]
      exact short e (first z za)
    rw [if_neg za,add_zero]
    split
    · next h => exact short f (second z h)
    rw [add_zero];exact card_le_card (filter_subset ..)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr a,inter_eq_right.mpr c,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at paid
  have eq : edges G U = ∑ z ∈ L, d G R z := shore b us t
  have sum : #L + #R = #U := Lift.two U s t
  have nonneg : 4*(#L*#R) ≤ #U*#U := by
    rw [←sum]
    have aux (a b : ℕ) (le : a ≤ b) : 2*(a*b) ≤ a*a+b*b := by
      have p := Nat.mul_le_mul_right (b-a) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at p
      have q := Nat.mul_le_mul_left a le
      have r := Nat.mul_le_mul_left b le
      rw [Nat.mul_comm b a] at r
      rw [Nat.sub_le_iff_le_add] at p
      have t := Nat.sub_add_cancel r
      omega
    have v : 2*(#L*#R) ≤ #L*#L+#R*#R := by
      rcases le_total #L #R with h|h
      · exact aux _ _ h
      rw [Nat.mul_comm #L #R,Nat.add_comm]
      exact aux _ _ h
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm #R #L]
    omega
  omega

private def allowed (L i : ℕ) :=
  (range L).filter fun j => j+1=i ∨ j=i+1 ∨ L+2 ≤ j-i+4 ∨ L+2 ≤ i-j+4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem allowed_size {L i : ℕ} (lo : 8 ≤ L) (up : L ≤ 10)
    (slot : i=0 ∨ i=1 ∨ i=5 ∨ i=6) :
    #(allowed L i) ≤ (if i≤1 then 3 else if L=8 then 3 else 2) := by
  rcases show L=8 ∨ L=9 ∨ L=10 by omega with rfl|rfl|rfl <;>
    rcases slot with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem available (p : Seed G S x y 4 P) (st : strict G k S)
    (lo : 8 ≤ P.length) (up : P.length ≤ 10)
    (i : Fin P.length) (slot : i.val=0 ∨ i.val=1 ∨ i.val=5 ∨ i.val=6) :
    k+1 ≤ d G (S \ P.toFinset) (P.get i) + (if i.val≤1 then 3 else if P.length=8 then 3 else 2) := by
  let g := fun n : ℕ => P[n]?.getD x
  have sub : N G P.toFinset (P.get i) ⊆ (allowed P.length i.val).image g := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    refine mem_image.mpr ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩,by simp [g]⟩
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => e)
      simp only [List.length_nil] at c
      omega
    · exact False.elim (e.ne (congrArg P.get (Fin.ext h)))
    have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e.symm)
    simp only [List.length_nil] at c
    omega
  have d1 : d G P.toFinset (P.get i) ≤ _ :=
    (card_le_card sub).trans (card_image_le.trans (allowed_size lo up slot))
  have d2 := strict_degree G st _ (p.path.2.1 _ (P.get_mem i))
  have ps : P.toFinset ⊆ S := fun _ hm => p.path.2.1 _ (List.mem_toFinset.mp hm)
  rw [split_d G ps] at d2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sparse (p : Seed G S x y 4 P) (b : Bip G S s) (lo : 8 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) : d G P.toFinset z ≤ 2 := by
  let J := univ.filter fun i : Fin P.length => G.Adj z (P.get i)
  have sub : N G P.toFinset z ⊆ J.image P.get := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have close {i j : Fin P.length} (a : i ∈ J) (d : j ∈ J) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+1 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,ins,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := ins _ (P.get_mem i)
      have mj := ins _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  apply (card_le_card sub).trans
  apply card_image_le.trans
  by_cases h : J.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨i,hi,min⟩ := exists_min_image J Fin.val h
  have one : #(J.erase i) ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    obtain ⟨ji,jm⟩ := mem_erase.mp hj
    obtain ⟨li,lm⟩ := mem_erase.mp hl
    have ij := lt_of_le_of_ne (min j jm) (fun e => ji (Fin.ext e.symm))
    have il := lt_of_le_of_ne (min l lm) (fun e => li (Fin.ext e.symm))
    have a := close hi jm ij
    have v := close hi lm il
    rcases Nat.lt_trichotomy j.val l.val with lt|eq|gt
    · have := close jm lm lt; omega
    · exact Fin.ext eq
    · have := close lm jm gt; omega
  have := card_erase_add_one hi
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem blocked (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 6 S) (lo : 9 ≤ P.length) (up : P.length ≤ 10) :
    4*(edges G (S \ P.toFinset) + 32) ≤ #(S \ P.toFinset)*#(S \ P.toFinset) := by
  let U := S \ P.toFinset
  let F := fun i => N G U (P.get i)
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let q : Fin P.length := ⟨5,by omega⟩
  let r : Fin P.length := ⟨6,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have qv : q.val = 5 := rfl
  have rv : r.val = 6 := rfl
  have us : U ⊆ S := sdiff_subset
  have part (a : Fin P.length) (v : V) (h : v ∈ F a) :
      v ∈ S ∧ v ∉ P ∧ G.Adj (P.get a) v :=
    ⟨us (mem_filter.mp h).1,fun t => (mem_sdiff.mp (mem_filter.mp h).1).2
      (List.mem_toFinset.mpr t),(mem_filter.mp h).2⟩
  have block (a b' : Fin P.length) (diff : a.val+5=b'.val)
      (v) (hv : v ∈ F a) (w) (hw : w ∈ F b') (e : G.Adj v w) : False := by
    obtain ⟨vs,nv,vh⟩ := part a v hv
    obtain ⟨ws,nw,wh⟩ := part b' w hw
    have h := p.cut (i:=a) (j:=b') (by omega) (R:=[v,w])
      (by simp [e.ne]) (by simp [vs,ws]) (by simp [nv,nw]) (by simp [e])
      (by simpa using vh) (by simpa using wh.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have sep : Disjoint (F i) (F r) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨vs,nv,vh⟩ := part i v hv
    have e := (part r v hw).2.2
    have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v]) (by simp)
      (by simp [vs]) (by simp [nv]) (by simp)
      (by simpa using vh) (by simpa using e.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have lab (a : Fin P.length) : F a ⊆ side s U (if a.val % 2=0 then !s x else s x) := by
    intro v hv
    obtain ⟨vs,_,vh⟩ := part a v hv
    have ne := b _ (p.path.2.1 _ (P.get_mem a)) _ vs vh
    have z := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1 a
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
    revert ne z
    cases s x <;> cases s v <;> cases s (P.get a) <;> simp
  have h := rectangles (t:=!s x) (A:=F i) (B:=F q) (C:=F r) (D:=F j) b us
    (by simpa [iv] using lab i) (by simpa [qv] using lab q)
    (by simpa [rv] using lab r) (by simpa [jv] using lab j) sep
    (block i q (by omega))
    (fun v hv w hw e => block j r (by omega) w hw v hv e.symm)
  have many (a : Fin P.length) (slot : a.val=0 ∨ a.val=1 ∨ a.val=5 ∨ a.val=6) :
      4 ≤ #(F a) := by
    have v := available p st (by omega) up a slot
    change 4 ≤ d G (S \ P.toFinset) (P.get a)
    split_ifs at v <;> omega
  have d1 := Nat.mul_le_mul (many i (by omega)) (many q (by omega))
  have d2 := Nat.mul_le_mul (many r (by omega)) (many j (by omega))
  change 4*(edges G U + 32) ≤ #U*#U
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortSeed67 (b : Bip G S s) (st : strict G k S)
    (hk : 6 ≤ k) (up : k ≤ 7) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  by_cases big : 11 ≤ P.length
  · have pay := Erdos556.OddEarly.Seed.charge p b st (Or.inl rfl) big
    rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at pay
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> omega
  have kk : k=6 := by omega
  subst k
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun _ h => p.path.2.1 _ (List.mem_toFinset.mp h)
  have len : #C = P.length := List.toFinset_card_of_nodup p.path.1
  have order : #U + #C = #S := card_sdiff_add_card_eq_card cs
  have charge : (∑ z ∈ U, d G C z) ≤ #U * 2 := by
    have h := sum_le_sum (s:=U) (fun z hz => sparse p b (by omega) hz)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have internal := (Erdos556.OddEarly.Seed.internal p b (Or.inl rfl)).1
  rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at internal
  change edges G C ≤ _ at internal
  have block : 4*(edges G U + 32) ≤ #U*#U := blocked p b st (by omega) (by omega)
  have sq := Nat.mul_le_mul_right #U (show #U ≤ 27 by omega)
  have div : edges G S = edges G C + edges G U + ∑ z ∈ U, d G C z := by
    have eq : S \ U = C := by
      ext x
      simp only [U,mem_sdiff]
      exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩, fun hx => ⟨cs hx,fun d => d.2 hx⟩⟩
    have v := split_edges G (show U ⊆ S from sdiff_subset)
    rwa [eq] at v
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  omega

section Core
open OddSmall

variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem supply67 (hk : 6 ≤ k) (up : k ≤ 7) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (sz : #S ≤ 8*k-7) : Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (by omega) (by omega) ord avoid st b (Or.inr sz)
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := shortSeed67 b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by omega) (by omega) b st lim hi isOdd p l (by omega)
    (Or.inr (Or.inl size))

end Core

end Erdos556.OddEarly
end

-- OddSmallJoin
section
namespace Erdos556.OddSmall.Join
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {k m n l a : ℕ}

def budget (k m : ℕ) : ℕ :=
  if m ≤ 4*k then 0
  else (if k=10 then
    [25,27,29,31,33,35,38,40,43,45,48,52,56,60,64,68,72,77,81,97,101,106,111,115,120,126,130,136,141,146,162,168,175,182,188,195,203,209,219,226,233]
  else
    [27,29,31,33,35,37,40,42,45,48,50,53,56,59,63,67,71,76,80,85,90,107,111,116,121,125,130,136,140,146,152,156,173,179,186,193,199,206,214,220,228,236,243,261,269])[m-(4*k+1)]?.getD 0

def charge (k l m : ℕ) :=
  (l*m+k*(m-k)+k*(l-(k+1)))/(k+1)

def row (k m : ℕ) : Prop :=
  (budget k (m-1)+2 ≤ budget k m) ∧
  (4*m+12 ≤ (k+3)*(2*k+3) ∨ 2*m ≤ budget k m) ∧
  (∀ j : Fin 6, let l := 11+2*j.val
   l+1 ≤ 2*k →
    budget k (m-l) + pairs l + max (charge k l (m-l)-(l-4)) (2*(m-l)) ≤ k*l+budget k m)

instance (k m : ℕ) : Decidable (row k m) := by unfold row;infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table : ∀ i : Fin 2, ∀ j : Fin 45, let k := 10+i.val
    let m := 4*k+1+j.val
    m ≤ 8*k+1 → row k m := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem price (hk : 10 ≤ k) (up : k ≤ 11) (large : 4*k < m) (size : m ≤ 8*k+1) : row k m := by
  have h := table ⟨k-10,by omega⟩ ⟨m-(4*k+1),by omega⟩
  simp only [show 10+(k-10)=k by omega,show 4*k+1+(m-(4*k+1))=m by omega] at h
  exact h size

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem add (hk : 10 ≤ k) (up : k ≤ 11) (size : m ≤ 8*k+1) (le : n ≤ m) :
    budget k n ≤ budget k m ∧
    (2*m ≤ budget k m → budget k n + 2*m ≤ budget k m + 2*n) := by
  by_cases h : n ≤ 4*k
  · have b : budget k n = 0 := by simp [budget,h]
    omega
  have big (z : ℕ) (z1 : n ≤ z) (z2 : z ≤ m) :
      budget k n + 2*z ≤ budget k z + 2*n := by
    induction z, z1 using Nat.le_induction with
    | base => omega
    | succ x hx ih =>
      have t := (price hk up (show 4*k < x+1 by omega) (by omega)).1
      rw [Nat.add_sub_cancel] at t
      have := ih (by omega)
      omega
  have := big m le le_rfl
  omega

end Erdos556.OddSmall.Join

namespace Erdos556.OddSmall.Join
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C H : Finset V} {k n l m : ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem chargeSupport (hl : 11 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hm : 2*k ≤ #(S \ C)) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l #(S \ C) := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have dis : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction
  have tot : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have pay := singleton hm tot
  have base := Nat.mul_le_mul_left k (show k ≤ #U by unfold U;omega)
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l #U := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem denseSupport (hl : 11 ≤ l) (hC : #C = l)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2)) (hm : l ≤ #(S \ C))
    (dense : pairs l - (l-4) < edges G C) :
    OddGeneral.contacts G C (S \ C) ≤ 2 * #(S \ C) := by
  let U := S \ C
  change (∑ x ∈ U, d G C x) ≤ 2 * #U
  by_cases big : ∃ x ∈ U, 2 < d G C x
  · obtain ⟨x,hx,h⟩ := big
    have low (y) (hy : y ∈ U.erase x) : d G C y ≤ 1 := by
      by_contra! hy'
      have ⟨ne,u⟩ := mem_erase.mp hy
      have := heavy_limit G (by omega) hC dense sub avoid hx u ne.symm (by omega) hy'
      omega
    have small := sum_le_sum low
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx] at small
    have a : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
    rw [← add_sum_erase _ _ hx]
    change l ≤ #U at hm
    omega
  push Not at big
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using sum_le_sum big

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cost (hl : 11 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hm : 2*k ≤ #(S \ C)) :
    edges G C + OddGeneral.contacts G C (S \ C) ≤
      shortfall G k (S \ C) + pairs l + max (charge k l #(S \ C)-(l-4)) (2*#(S \ C)) := by
  have b := bound_edges G C
  rw [hC] at b
  by_cases dense : pairs l - (l-4) < edges G C
  · have := denseSupport hl hC sub avoid (by omega) dense
    omega
  have := chargeSupport hl hu hC sub cycle avoid hm
  have p : l-4 ≤ pairs l := by
    have v := Nat.mul_le_mul_left l (show 2 ≤ l-1 by omega)
    unfold pairs
    omega
  omega

open OddBlock

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bound (hk : 10 ≤ k) (up : k ≤ 11)
    (size : #H ≤ 8*k+1) (avoid : ¬ Occurs G H (2*k+1))
    (low : ∀ T ⊆ H, #T ≤ 4*k → edges G T ≤ k*#T)
    (blank : ∀ B ⊆ H, ¬ OddIn G B → edges G B ≤ k*#B) :
    edges G H ≤ k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ S ih =>
  have recu (R) (rs : R ⊂ S) : edges G R ≤ k*#R + budget k #R := by
    have le := card_lt_card rs
    exact ih R rs (by omega) (fun ⟨f,fi,fm,fe⟩ =>
      avoid ⟨f,fi,fun i => rs.1 (fm i),fe⟩) (fun _ h => low _ (h.trans rs.1))
        (fun _ h => blank _ (h.trans rs.1))
  by_contra! high
  have large : 4*k < #S := by
    by_contra! h
    have := low _ (Subset.refl _) h
    omega
  have odd : OddIn G S := by
    by_contra h
    have := blank _ (Subset.refl _) h
    omega
  have p := price hk up large size
  let a := if 2*#S ≤ budget k #S then k+2 else k
  have ak : k ≤ a := by unfold a;split <;> omega
  have room : 4*#S+12 ≤ (a+3)*(2*k+3) := by
    have := p.2.1
    unfold a
    split
    · rcases show k=10 ∨ k=11 by omega with rfl|rfl <;> omega
    omega
  have st : strict G a S := by
    intro R rs
    have h := recu R rs
    have ⟨sm,lg⟩ := add hk up size (card_lt_card rs).le
    unfold a
    split
    · rename_i test
      specialize lg test
      rw [Nat.add_mul,Nat.add_mul]
      omega
    omega
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing⟩ :=
    OddTeenSeed.gap9 G hk up size ak room st odd avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]

  have us : #U = #S-l := by omega
  have h := cost hl hu hC sub cycle missing (show 2*k ≤ #U by omega)
  change edges G C + OddGeneral.contacts G C U ≤
    shortfall G k U + pairs l + max (charge k l #U-(l-4)) (2*#U) at h
  have pay := p.2.2 ⟨(l-11)/2,by omega⟩
  simp only [show 11+2*((l-11)/2)=l by omega,←us] at pay
  specialize pay hu
  have red := recu R ⟨rs,fun e => by have := card_le_card e;omega⟩
  have mono := (add hk up (show #U ≤ 8*k+1 by omega) (show #R ≤ #U by omega)).1
  rw [hC] at sep
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem emptyBound (hk : 10 ≤ k) (up : k ≤ 11)
    (size : #H ≤ 8*k+1) (avoid : ¬ Occurs G H (2*k+1))
    (low : ∀ T ⊆ H, #T ≤ 4*k → edges G T ≤ k*#T)
    (blank : ∀ B ⊆ H, ¬ OddIn G B → edges G B ≤ k*#B) :
    edges G H ≤ k*#H + (if k=10 then 248 else 301) := by
  have h := bound hk up size avoid low blank
  have le := (add hk up le_rfl size).1
  have top : budget k (8*k+1) ≤ (if k=10 then 248 else 301) := by
    rcases show k=10 ∨ k=11 by omega with rfl|rfl <;> decide +kernel
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofLocal {m : ℕ} {c : Coloring m} (hk : 10 ≤ k) (up : k ≤ 11)
    (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (low : ∀ g : Color, ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    False := by
  apply OddLowRound.ofEmpty hk up eq avoid low
  intro g H blank
  have size : #H ≤ 8*k+1 := (card_le_univ _).trans (by simp [eq])
  have free : ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  exact emptyBound hk up size free (fun T _ => low g T) blank

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_odd10 (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 23) (odd : n % 2 = 1) :
    RamseyCycle n (4*n-3) := by
  intro c
  let k := n/2
  have hk : 10 ≤ k := by unfold k;omega
  have up : k ≤ 11 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  apply ofLocal hk up eq avoid
  intro g T size
  apply OddTenBound.low _ (by omega : 9 ≤ k) up size
  rintro ⟨f,fi,_,fe⟩
  exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩

end Erdos556.OddSmall.Join
end
