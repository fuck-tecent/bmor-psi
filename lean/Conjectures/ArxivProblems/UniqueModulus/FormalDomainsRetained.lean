import Conjectures.ArxivProblems.UniqueModulus.FormalDomainsSelf

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalDomains.Retained
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {s x y z : ZMod M} {l m n e : ℕ}

def tag (s x : ZMod M) (l : ℕ) : Grid M := (x-(l/2) • s,l)

def need (n l : ℕ) := (n/2 + 1 - l)/2

def Spend (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop :=
  ∀ q ≤ need A.card l, ∃ w, Supported A w ∧ w.sum = x + q • s ∧
    w.card = l + 2*q ∧ (0 < e + q → ¬ w.Nodup)

structure Retained (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop where
  small : e ≤ 1
  first : Spend A s x l e
  partner : ∃ y m, x + y = A.val.sum + e • s ∧ l + m = A.card + 2*e ∧ Spend A s y m e

theorem Spend.initial (a : Spend A s x l e) :
    ∃ w, Supported A w ∧ w.sum = x ∧ w.card = l ∧ (0 < e → ¬w.Nodup) := by
  simpa using a 0 (Nat.zero_le _)

theorem matched (a : Spend A s x l e) (b : Spend A s y m e)
    (sum : x+y = A.val.sum + e • s) (len : l+m = A.card + 2*e) (small : e ≤ 1) :
    Retained A s x l e ∧ Retained A s y m e :=
  ⟨⟨small,a,y,m,sum,len,b⟩,⟨small,b,x,l,(add_comm _ _).trans sum,(add_comm _ _).trans len,a⟩⟩

theorem tag_diff (h : tag s x l = tag s z n) (less : n < l) :
    ∃ q > 0, l = n + 2*q ∧ x = z + q • s := by
  have par := (ZMod.natCast_eq_natCast_iff' l n 2).mp (congrArg Prod.snd h)
  let q := l/2-n/2
  have eq : l/2 = n/2 + q := by unfold q; omega
  have e : x - (l/2) • s = z - (n/2) • s := congrArg Prod.fst h
  rw [eq,add_smul] at e
  exact ⟨q,by omega,by omega,by linear_combination e⟩

theorem enough {q N : ℕ} (tot : n+2*q+m = N+2*e) (qpos : 0 < q) (small : e ≤ 1) :
    ∃ i ≤ need N n, ∃ j ≤ need N m, i+j+e = q := by
  refine ⟨min (q-e) (need N n),min_le_right _ _,q-e-min (q-e) (need N n),?_,?_⟩ <;>
    unfold need <;> omega

theorem Retained.shorter (a : Retained A s x l e) (valid : Valid A)
    {f : ℕ} (b : Spend A s z n f) (eq : tag s x l = tag s z n) : l ≤ n := by
  by_contra! less
  obtain ⟨q,hq,len,sum⟩ := tag_diff eq less
  obtain ⟨y,m,sy,ly,by'⟩ := a.partner
  rw [len] at ly
  obtain ⟨i,hi,j,hj,cost⟩ := enough ly hq a.small
  obtain ⟨u,hu,su,cu,du⟩ := b i hi
  obtain ⟨w,hw,sw,cw,dw⟩ := by' j hj
  have count : (u+w).card = A.val.card := by
    rw [Multiset.card_add,cu,cw,card_val]; omega
  have ev : (u+w).sum = A.val.sum := by
    rw [Multiset.sum_add,su,sw]
    rw [sum,← cost,add_smul,add_smul] at sy
    linear_combination sy
  have word := subword_eq_of_valid valid le_rfl (hu.add hw) count ev
  have nd := A.nodup
  rw [← word,Multiset.nodup_add] at nd
  by_cases positive : 0 < i
  · exact du (by omega) nd.1
  · exact dw (by omega) nd.2.1

theorem Retained.unique {f : ℕ} (a : Retained A s x l e) (b : Retained A s z n f)
    (valid : Valid A) (eq : tag s x l = tag s z n) : l = n ∧ x = z := by
  have len := le_antisymm (a.shorter valid b.first eq) (b.shorter valid a.first eq.symm)
  subst n
  exact ⟨rfl,sub_left_inj.mp (congrArg Prod.fst eq : x - (l/2) • s = z - (l/2) • s)⟩

end
end FormalDomains.Joint
end

section
-- FormalDomains.Payment
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D X Y U V : Finset (ZMod M)} {c d y : ZMod M}
  {p q r s : ℕ}

theorem allocate {α : Type*} [DecidableEq α] {F G : Finset α}
    (fp : p ≤ F.card) (gq : q ≤ G.card) (tot : p+q ≤ (F ∪ G).card) :
    ∃ X ⊆ F, ∃ Y ⊆ G, X.card = p ∧ Y.card = q ∧ Disjoint X Y := by
  by_cases le : p ≤ (F \ G).card
  · obtain ⟨X,hx,cx⟩ := exists_subset_card_eq le
    obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq gq
    exact ⟨X,hx.trans sdiff_subset,Y,hy,cx,cy,sdiff_disjoint.mono hx hy⟩
  obtain ⟨X,hf,hx,cx⟩ := exists_subsuperset_card_eq sdiff_subset (le_of_not_ge le) fp
  have eq : X ∪ G = F ∪ G := by
    apply Subset.antisymm (union_subset_union hx (Subset.refl _))
    rw [← sdiff_union_self_eq_union (s:=F) (t:=G)]
    exact union_subset_union hf (Subset.refl _)
  have f := card_union_of_disjoint (disjoint_sdiff (s:=X) (t:=G))
  rw [union_sdiff_self_eq_union,eq,cx] at f
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show q ≤ (G\X).card by omega)
  exact ⟨X,hx,Y,hy.trans sdiff_subset,cx,cy,disjoint_sdiff.mono_right hy⟩

def Pay (A : Finset (ZMod M)) (c d : ZMod M) (D : Finset (ZMod M)) (p q : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = D.val.sum + p • c + q • d ∧
    w.card = D.card + p + q ∧ (0 < p+q → ¬w.Nodup)

namespace Pay

theorem none (sub : D ⊆ A) (c d : ZMod M) : Pay A c d D 0 0 :=
  ⟨D.val,Supported.of_sub sub,by simp,by simp,by simp⟩

theorem add (a : Pay A c d X p q) (b : Pay A c d Y r s) (disj : Disjoint X Y) :
    Pay A c d (X ∪ Y) (p+r) (q+s) := by
  obtain ⟨u,hu,su,cu,du⟩ := a
  obtain ⟨w,hw,sw,cw,dw⟩ := b
  refine ⟨u+w,hu.add hw,?_,?_,?_⟩
  · rw [Multiset.sum_add,su,sw,val_sum_id,val_sum_id,val_sum_id,sum_union disj,add_smul,add_smul]
    abel
  · rw [Multiset.card_add,cu,cw,card_union_of_disjoint disj]; omega
  · intro h nd
    obtain ⟨nu,nw,_⟩ := Multiset.nodup_add.mp nd
    by_cases left : 0 < p+q
    · exact du left nu
    · exact dw (by omega) nw

theorem more (h : Pay A c d X p q) (sub : X ⊆ D) (safe : D ⊆ A) :
    Pay A c d D p q := by
  have aug := (none (sdiff_subset.trans safe : D \ X ⊆ A) c d).add h sdiff_disjoint
  rwa [zero_add,zero_add,sdiff_union_of_subset sub] at aug

theorem first (d : ZMod M) (sub : X ⊆ outputs A c) : Pay A c d X X.card 0 := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub X.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem second (c : ZMod M) (sub : Y ⊆ outputs A d) : Pay A c d Y 0 Y.card := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub Y.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem single_pair (link : domain A d ⊆ outputs A c) (hy : y ∈ outputs A d) :
    Pay A c d {y} 1 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,eq⟩ := mem_image.mp (link hx)
  have ax := (mem_domain.mp ha).1
  have bx := (mem_domain.mp hx).1
  have mem : Supported A (a ::ₘ a ::ₘ x ::ₘ 0) := by
    apply Supported.cons ax
    apply Supported.cons ax
    exact Supported.cons bx (by intro u hu; simp at hu)
  refine ⟨_,mem,?_,by simp,by simp⟩
  simp only [Multiset.sum_cons,Multiset.sum_zero,one_smul,singleton_val,Multiset.sum_singleton]
  unfold step at eq ⊢
  linear_combination eq

theorem full_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d) :
    Pay A c d Y Y.card Y.card := by
  induction Y using Finset.induction_on with
  | empty => exact none (empty_subset _) c d
  | @insert y Y hy ih =>
    have p := single_pair link (sub (mem_insert_self ..))
    have q := ih ((subset_insert _ _).trans sub)
    have a := p.add q (disjoint_singleton_left.mpr hy)
    simpa [card_insert_of_notMem hy,add_comm] using a

theorem part_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d)
    (le : p ≤ Y.card) : Pay A c d Y p Y.card := by
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq le
  have a := second c (sdiff_subset.trans sub : Y \ F ⊆ outputs A d)
  have b := full_pair link (hf.trans sub)
  have f := a.add b sdiff_disjoint
  rwa [sdiff_union_of_subset hf,zero_add,card_sdiff_add_card_eq_card hf,cf] at f

theorem disjoint (sub : D ⊆ A)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) :
    Pay A c d D p q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (second c (hy.trans inter_subset_right)) disj
  rw [cx,cy,zero_add,add_zero] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

theorem linked (sub : D ⊆ A) (link : domain A d ⊆ outputs A c)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) (le : r ≤ q) :
    Pay A c d D (p+r) q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (part_pair link (hy.trans inter_subset_right) (show r ≤ Y.card by omega)) disj
  rw [cx,cy,zero_add] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

end Pay
end
end FormalDomains.Joint
end

section
-- FormalDomains.Qualify
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D U V : Finset (ZMod M)} {c d : ZMod M}
  {a b n l u v w i j k : ℕ} {link : Bool}

def accept (link : Bool) (n a b l i j k : ℕ) : Bool :=
  let t := need n (l+a+b)
  let p := if link then a else a+t
  let q := b+t
  decide (p ≤ i ∧ q ≤ j ∧ p+q ≤ k)

def qualify (link : Bool) (n u v w a b l i j k : ℕ) : Bool :=
  accept link n a b l i j k &&
  accept link n b a (n-l) (u-i) (v-j) (w-k)

def kept (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) :=
  A.powerset.filter fun D => qualify link A.card U.card V.card (U ∪ V).card
    a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card

def good (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) (D : Finset (ZMod M)) : Prop :=
  accept link A.card a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card = true

theorem card_complement (sub : U ⊆ A) (D : Finset (ZMod M)) :
    ((A\D) ∩ U).card = U.card - (D ∩ U).card := by
  have eq : (A\D) ∩ U = U \ (D ∩ U) := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff,mem_inter]
    have := @sub x
    tauto
  rw [eq,card_sdiff_of_subset inter_subset_right]

theorem mem_kept (hu : U ⊆ A) (hv : V ⊆ A) :
    D ∈ kept A U V link a b ↔
      D ⊆ A ∧ good A U V link a b D ∧ good A U V link b a (A\D) := by
  rw [kept,mem_filter,mem_powerset,qualify,Bool.and_eq_true]
  apply and_congr_right
  intro sub
  rw [good,good,card_sdiff_of_subset sub,card_complement hu,
    card_complement hv,card_complement (union_subset hu hv)]

theorem complement_kept (hu : U ⊆ A) (hv : V ⊆ A)
    (h : D ∈ kept A U V link a b) : A\D ∈ kept A U V link b a := by
  rw [mem_kept hu hv] at h ⊢
  exact ⟨sdiff_subset,h.2.2,by rw [Finset.sdiff_sdiff_eq_self h.1]; exact h.2.1⟩

theorem kept_swap (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = (kept A U V link b a).card := by
  apply card_bij' (fun D _ => A\D) (fun D _ => A\D)
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1

def Linked (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) : Prop :=
  link = true → domain A d ⊆ outputs A c

theorem good_pay (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D)
    {t : ℕ} (ht : t ≤ need A.card (D.card+a+b)) : Pay A c d D (a+t) (b+t) := by
  cases link with
  | false =>
    simp only [good,accept,Bool.false_eq_true,ite_false,decide_eq_true_eq] at h
    apply Pay.disjoint sub <;> omega
  | true =>
    simp only [good,accept,ite_true,decide_eq_true_eq] at h
    apply Pay.linked sub (extra rfl) <;> omega

theorem good_spend (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D) :
    Spend A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  intro t ht
  obtain ⟨w,hw,sw,cw,dw⟩ := good_pay sub extra h ht
  refine ⟨w,hw,?_,by omega,fun e => dw (by omega)⟩
  rw [sw,add_smul,add_smul,smul_add]
  abel

theorem retained (extra : Linked A c d link) (le : a+b ≤ 1)
    (h : D ∈ kept A (outputs A c) (outputs A d) link a b) :
    Retained A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  obtain ⟨sub,one,two⟩ := (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp h
  have t := good_spend sdiff_subset extra two
  rw [add_comm b a] at t
  refine ⟨le,good_spend sub extra one,_,_,?_,?_,t⟩
  · have eq : (A\D).val.sum + D.val.sum = A.val.sum := congrArg Prod.fst (val_complement sub)
    rw [← eq,smul_add,add_smul,add_smul]
    abel
  · have size := card_sdiff_add_card_eq_card sub
    omega

end
end FormalDomains.Joint
end

section
-- FormalDomains.Binomial
namespace FormalDomains.Joint
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {F G A U V X Y Z W : Finset α}

def bySize (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (n+1), n.choose i * f i

omit [DecidableEq α] in
theorem sum_size (F : Finset α) (f : ℕ → ℕ) :
    ∑ S ∈ F.powerset, f S.card = bySize F.card f := by
  have maps : ∀ S ∈ F.powerset, S.card ∈ range (F.card+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h)))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i _
  rw [← powersetCard_eq_filter,sum_powersetCard,nsmul_eq_mul,Nat.cast_id]

theorem sum_parts (disj : Disjoint F G) (f : Finset α → ℕ) :
    ∑ D ∈ (F ∪ G).powerset, f D = ∑ P ∈ F.powerset, ∑ Q ∈ G.powerset, f (P ∪ Q) := by
  rw [← sum_product F.powerset G.powerset (fun p => f (p.1 ∪ p.2))]
  refine sum_bij' (fun D _ => (D ∩ F,D ∩ G)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro D _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro D hD
    exact (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have left := mem_powerset.mp a
    have right := mem_powerset.mp b
    apply Prod.ext
    · change (p.1 ∪ p.2) ∩ F = p.1
      rw [union_inter_distrib_right,inter_eq_left.mpr left,
        disjoint_iff_inter_eq_empty.mp (disj.symm.mono_left right),union_empty]
    · change (p.1 ∪ p.2) ∩ G = p.2
      rw [union_inter_distrib_right,inter_eq_left.mpr right,
        disjoint_iff_inter_eq_empty.mp (disj.mono_left left),empty_union]
  · intro D hD
    have e := (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
    exact congrArg f e.symm

def cells (u v s l : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  bySize l fun w => bySize u fun x => bySize v fun y => bySize s fun z =>
    f (w+(x+(y+z))) (x+z) (y+z) (x+(y+z))

theorem cell_formula (hx : X ⊆ U\V) (hy : Y ⊆ V\U)
    (hz : Z ⊆ U ∩ V) (hw : W ⊆ A\(U ∪ V)) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    let D := W ∪ (X ∪ (Y ∪ Z))
    f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card =
    f (W.card+(X.card+(Y.card+Z.card))) (X.card+Z.card) (Y.card+Z.card)
      (X.card+(Y.card+Z.card)) := by
  have xu : X ⊆ U := hx.trans sdiff_subset
  have yv : Y ⊆ V := hy.trans sdiff_subset
  have zu : Z ⊆ U := hz.trans inter_subset_left
  have zv : Z ⊆ V := hz.trans inter_subset_right
  have yzv := union_subset yv zv
  have xyz := union_subset_union xu yzv
  have xnv : Disjoint X V := sdiff_disjoint.mono_left hx
  have ynu : Disjoint Y U := sdiff_disjoint.mono_left hy
  have wnu : Disjoint W (U ∪ V) := sdiff_disjoint.mono_left hw
  have ueq : (W ∪ (X ∪ (Y ∪ Z))) ∩ U = X ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_left),
      disjoint_iff_inter_eq_empty.mp ynu,inter_eq_left.mpr xu,inter_eq_left.mpr zu,
      empty_union,empty_union]
  have veq : (W ∪ (X ∪ (Y ∪ Z))) ∩ V = Y ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_right),
      disjoint_iff_inter_eq_empty.mp xnv,inter_eq_left.mpr yzv,empty_union,empty_union]
  have beq : (W ∪ (X ∪ (Y ∪ Z))) ∩ (U ∪ V) = X ∪ (Y ∪ Z) := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp wnu,inter_eq_left.mpr xyz,empty_union]
  dsimp only
  rw [ueq,veq,beq,card_union_of_disjoint (wnu.mono_right xyz),
    card_union_of_disjoint (xnv.mono_right yzv),card_union_of_disjoint (ynu.mono_right zu),
    card_union_of_disjoint (xnv.mono_right zv)]

theorem sum_cells (hu : U ⊆ A) (hv : V ⊆ A) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ D ∈ A.powerset, f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card) =
      cells (U\V).card (V\U).card (U ∩ V).card (A\(U ∪ V)).card f := by
  have split (B C : Finset α) (sub : C ⊆ B) (g : Finset α → ℕ) :
      ∑ D ∈ B.powerset, g D = ∑ X ∈ (B\C).powerset, ∑ Y ∈ C.powerset, g (X ∪ Y) := by
    simpa only [sdiff_union_of_subset sub] using
      sum_parts (sdiff_disjoint (s:=C) (t:=B)) g
  rw [split A (U ∪ V) (union_subset hu hv),cells,← sum_size]
  apply sum_congr rfl
  intro W hw
  have uv : Disjoint (U\V) V := sdiff_disjoint
  have parts (g : Finset α → ℕ) :
      ∑ D ∈ (U ∪ V).powerset, g D = ∑ X ∈ (U\V).powerset, ∑ Z ∈ V.powerset, g (X ∪ Z) := by
    simpa only [sdiff_union_self_eq_union] using sum_parts uv g
  rw [parts,← sum_size]
  apply sum_congr rfl
  intro X hx
  have vv : V \ (U ∩ V) = V \ U := by
    rw [inter_comm,sdiff_inter_self_left]
  rw [split V (U ∩ V) inter_subset_right,vv,← sum_size]
  apply sum_congr rfl
  intro Y hy
  rw [← sum_size]
  apply sum_congr rfl
  intro Z hz
  exact cell_formula (mem_powerset.mp hx) (mem_powerset.mp hy)
    (mem_powerset.mp hz) (mem_powerset.mp hw) f

end
end FormalDomains.Joint
end
