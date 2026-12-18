import Conjectures.ArxivProblems.UniqueModulus.FormalCentersAnchors
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionGaps
import Conjectures.ArxivProblems.UniqueModulus.FormalRowsNested
import Conjectures.ArxivProblems.UniqueModulus.FormalRowsSmall
import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeRowMass

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalCenters.Rules
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}

lemma Anchor.pay (h : Anchor A g) (hv : Valid A)
    {U V : Multiset (ZMod M)}
    (old : Supported (exterior A g) U) (new : Supported (exterior A g) V)
    (sq : U.Nodup) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (len : (U.card : ℤ) - V.card = a + b - 2)
    (sum : U.sum - V.sum = (2*a + b - 3) • g) :
    a = 1 ∧ b = 1 ∧ V = U := by
  let C : Multiset (ZMod M) := ↑[g,2*g]
  let D := Multiset.replicate a.toNat (2*g) + Multiset.replicate b.toNat g
  have inside (x : ZMod M) (hx : x ∈ C) : x ∈ A := by
    simp [C] at hx
    rcases hx with rfl | rfl
    · exact h.one
    · exact h.two
  have outside (x : ZMod M) (hx : x ∈ C) : x ∉ exterior A g := by
    simp [C] at hx
    rcases hx with rfl | rfl <;> simp
  have paid (x : ZMod M) (hx : x ∈ D) : x ∈ C := by
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len' : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (2*a+b) • g := by
    rw [← Int.toNat_of_nonneg ha,← Int.toNat_of_nonneg hb]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have cs : C.sum = (3:ℤ) • g := by simp [C,zsmul_eq_mul]; ring
  have sum' : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨eq,same⟩ := exterior_word_unique hv (ext_sub A g) inside outside paid old new
    (by simp [C,h.ne.symm]) sq len' sum'
  have ea := congrArg (Multiset.count (2*g)) eq
  have eb := congrArg (Multiset.count g) eq
  simp [C,D,Multiset.count_replicate,h.ne,h.ne.symm] at ea eb
  exact ⟨by omega,by omega,same⟩

structure Rule (A : Finset (ZMod M)) (g : ZMod M) (m k : ℕ)
    (P Q : Finset (ZMod M)) : Prop where
  src : P ⊆ exterior A g
  dst : Q ⊆ exterior A g
  size : m + P.card = k + Q.card
  diff : Q.val.sum - P.val.sum = (2*(m:ℤ) - k) • g

lemma rule_of_gap [NeZero M] (h : Anchor A g) (hv : Valid A)
    (src : S ⊆ exterior A g) (dst : T ⊆ exterior A g)
    (pos : 0 < m) (gap : extMark g T = extMark g S + m • g) :
    2 ≤ m ∧ ∃ k, 2 ≤ k ∧ Rule A g m k S T := by
  have eq := extMark_step gap
  have lower : (T.card : ℤ) - S.card + 2 ≤ m := by
    by_contra! hle
    have e := h.pay hv (Supported.of_sub dst) (Supported.of_sub src) T.nodup
      (a := 1 + (m:ℤ)) (b := 1 + (T.card : ℤ) - S.card - m) (by omega) (by omega)
      (by change (T.card:ℤ) - S.card = _; omega) (by convert eq using 2; omega)
    omega
  have two : 2 ≤ m := by
    by_contra! hm
    have e := h.pay hv (Supported.of_sub src) (Supported.of_sub dst) S.nodup
      (a := 0) (b := 2 + (S.card : ℤ) - T.card) le_rfl (by omega)
      (by change (S.card:ℤ) - T.card = _; omega) (by
        rw [show (2*0 + (2 + (S.card:ℤ) - T.card) - 3) =
          -((m:ℤ) + T.card - S.card) by omega,neg_smul,← eq,neg_sub])
    omega
  refine ⟨two,m + S.card - T.card,by omega,src,dst,by omega,?_⟩
  convert eq using 2
  omega

lemma sum_reduce (S T : Finset (ZMod M)) :
    (T\S).val.sum - (S\T).val.sum = T.val.sum - S.val.sum := by
  have p := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f:=id)
  have q := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f:=id)
  simp only [sdiff_inter_self_left, id_eq] at p q
  rw [inter_comm] at q
  rw [val_sum_id,val_sum_id,val_sum_id,val_sum_id]
  linear_combination p - q

lemma Rule.reduce (h : Rule A g m k S T) : Rule A g m k (S\T) (T\S) where
  src := sdiff_subset.trans h.src
  dst := sdiff_subset.trans h.dst
  size := by
    have p := card_sdiff_add_card_inter S T
    have q := card_sdiff_add_card_inter T S
    rw [inter_comm] at q
    have := h.size
    omega
  diff := (sum_reduce S T).trans h.diff

lemma Rule.displacement (h : Rule A g m k P Q) :
    disp P Q = -((2*(m:ℤ) - k) • g) := by
  rw [← h.diff,neg_sub]; rfl

lemma Rule.force (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1) (dj : Disjoint P Q') :
    m = n ∧ k = l ∧ Q.val + P'.val = P.val + Q'.val := by
  have sq : (P.val + Q'.val).Nodup := (P.disjUnion Q' dj).nodup
  have o := (Supported.of_sub r.src).add (Supported.of_sub t.dst)
  have f := (Supported.of_sub r.dst).add (Supported.of_sub t.src)
  have s := r.size
  have s' := t.size
  obtain ⟨eq,eq',word⟩ := h.pay hv o f sq
    (a:=1 + (n:ℤ) - m) (b:=1 + (k:ℤ) - l) (by omega) (by omega)
    (by rw [Multiset.card_add,Multiset.card_add]; simp only [← Finset.card_def]; omega)
    (by
      rw [Multiset.sum_add,Multiset.sum_add,
        show 2 * (1 + (n:ℤ) - m) + (1 + (k:ℤ) - l) - 3 =
          (2 * (n:ℤ) - l) - (2 * (m:ℤ) - k) by ring,sub_smul,← r.diff,← t.diff]
      abel)
  exact ⟨by omega,by omega,word⟩

lemma Rule.cross (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (dr : Disjoint P Q) (dt : Disjoint P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1)
    (distinct : P = P' → Q = Q' → False) : ∃ x ∈ P, x ∈ Q' := by
  by_contra f
  obtain ⟨rfl,rfl,_⟩ := r.force h hv t up dn (not_not.mp (mt not_disjoint_iff.mp f))
  have s := r.size
  have s' := t.size
  exact f (cross_of_disp hv (r.src.trans (ext_sub A g)) (r.dst.trans (ext_sub A g))
    (t.src.trans (ext_sub A g)) (t.dst.trans (ext_sub A g)) dr dt (by omega)
    (r.displacement.trans t.displacement.symm) distinct)

end
end FormalCenters
end

section
-- FormalCenters.Shortfall
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T L H : Finset (ZMod M)} {m k j u v w : ℕ}

lemma cap_copies (hx : Capacity A c {x} j) (i : ℕ) :
    Capacity A c (Multiset.replicate i x) (i*j) := by
  induction i with
  | zero => simpa using cap_empty A c
  | succ i ih =>
    rw [Multiset.replicate_succ,Nat.succ_mul,add_comm]
    simpa using hx.add ih

lemma Rule.insufficient (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k S T) (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (left : Capacity A 0 (exterior A g\S).val u) (right : Capacity A 0 T.val v)
    (extra : Capacity A 0 (Multiset.replicate (3+k-2*m) g) w) :
    u+v+w ≤ m-2 := by
  by_contra! no
  refine impossible_cap hv ((left.add right).add extra) (j:=m-1) (by omega) (by omega) ?_ ?_
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_replicate,← card_def,← card_def]
    have := r.size
    have := card_sdiff_add_card_eq_card r.src
    have := h.ext_size
    omega
  · have eq : (exterior A g\S).val.sum + S.val.sum = (exterior A g).val.sum :=
      congrArg Prod.fst (val_complement r.src)
    have add : (3+k-2*m) • g = (3-(2*(m:ℤ)-k)) • g := by
      rw [← natCast_zsmul]
      congr 1
      omega
    rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,add,
      sub_smul,← r.diff,show (3:ℤ) • g = 3*g by simp [zsmul_eq_mul],← h.ext_sum]
    linear_combination eq

lemma Rule.low_six (h : Anchor A g) (hv : Valid A) (r : Rule A g m k S T)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (incl : K ⊆ exterior A g) (out : K ⊆ outputs A 0) :
    (K\S).card + (K∩T).card ≤ m-2 := by
  have p := cap_outputs (sdiff_subset.trans out : K\S ⊆ outputs A 0)
  have q := cap_outputs (inter_subset_left.trans out : K∩T ⊆ outputs A 0)
  have left := p.more (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\S ⊆ A))
    (val_le_iff.mpr (sdiff_subset_sdiff incl (Subset.refl S)))
  have right := q.more (Supported.of_sub (r.dst.trans (ext_sub A g))) (val_le_iff.mpr inter_subset_right)
  have e := cap_copies (cap_single h.one 0) (3+k-2*m)
  simpa using r.insufficient h hv pos low left right e

lemma Rule.low_three (h : Anchor A g) (hv : Valid A) (r : Rule A g m k P Q)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k) (split : g ∈ outputs A 0)
    (lh : Disjoint L H) (l : L ⊆ exterior A g) (z : H ⊆ exterior A g)
    (ones : L ⊆ outputs A 0) (threes : ∀ x ∈ H, Capacity A 0 {x} 3) :
    (L\P).card + 3*(H\P).card + k + 5 ≤ 3*m := by
  have p := cap_outputs (sdiff_subset.trans ones : L\P ⊆ outputs A 0)
  have q : Capacity A 0 (H\P).val ((H\P).card * 3) := by
    simpa using cap_sum (H\P) (fun _ => 3) (fun x hx => threes x (sdiff_subset hx))
  have sub : (L\P).val + (H\P).val ≤ (exterior A g\P).val := by
    have d := lh.mono (show L\P ⊆ L from sdiff_subset) (show H\P ⊆ H from sdiff_subset)
    change ((L\P).disjUnion (H\P) d).val ≤ _
    apply val_le_iff.mpr
    intro x hx
    rcases mem_disjUnion.mp hx with hx | hx
    · exact sdiff_subset_sdiff l (Subset.refl P) hx
    · exact sdiff_subset_sdiff z (Subset.refl P) hx
  have left := (p.add q).more
    (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\P ⊆ A)) sub
  have right := cap_zero (Supported.of_sub (r.dst.trans (ext_sub A g))) 0
  have e := cap_copies (cap_output split) (3+k-2*m)
  have := r.insufficient h hv pos low left right e
  omega

end
end FormalCenters
end

section
-- FormalCenters.Carries
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

lemma carried (hy : y ∈ P) : (P.erase y).val.sum + y = P.val.sum := by
  rw [val_sum_id,val_sum_id]
  exact sum_erase_add _ _ hy

lemma no_equal_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 3 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (y2 : 2*y ∈ A) : False := by
  have yA := ext_sub A g (r.src hy)
  have old := ((Supported.of_sub (r.dst.trans (ext_sub A g))).cons yA).cons h.one
  have new := (Supported.of_sub ((erase_subset y P).trans (r.src.trans (ext_sub A g)))).cons y2
  have yn : y ∉ Q := disjoint_left.mp dj hy
  have gn : g ∉ Q := fun gh => anchor_not_ext A g (r.dst gh)
  have gy : g ≠ y := fun e => anchor_not_ext A g (r.src (e.symm ▸ hy))
  refine impossible_twice hv h.two old ?_ new ?_ ?_
  · simp [gy,gn,yn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy

lemma no_negative_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 4 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (hz : z ∈ P) (h2 : 2*y ∈ P) (z2 : 2*z ∈ A)
    (sep : [y,z,2*y].Nodup) : False := by
  have yA := ext_sub A g (r.src hy)
  have zA := ext_sub A g (r.src hz)
  have y2 := ext_sub A g (r.src h2)
  have old := (((Supported.of_sub (r.dst.trans (ext_sub A g))).cons y2).cons zA).cons yA
  have sub := (erase_subset z (P.erase y)).trans ((erase_subset y P).trans (r.src.trans (ext_sub A g)))
  have new := ((Supported.of_sub sub).cons h.two).cons z2
  have yn := disjoint_left.mp dj hy
  have zn := disjoint_left.mp dj hz
  have tn := disjoint_left.mp dj h2
  simp only [List.nodup_cons,List.mem_cons,not_or] at sep
  have hz' := mem_erase.mpr ⟨Ne.symm sep.1.1,hz⟩
  refine impossible_twice hv y2 old ?_ new ?_ ?_
  · simp [sep.1.1,sep.1.2.1,sep.2.1.1,yn,zn,tn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    have := card_erase_add_one hz'
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy - carried hz'

def mids (y z : ZMod M) : Finset (ZMod M) := {y,z}
def tips (y z : ZMod M) : Finset (ZMod M) := {2*y,2*z}
def otherFour (y z : ZMod M) := mids y z ∪ tips y z

structure Branches (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  separated : Disjoint (mids y z) (tips y z)
  mid_ext : mids y z ⊆ exterior A g
  tip_ext : tips y z ⊆ exterior A g
  low : mids y z ⊆ outputs A 0
  high : ∀ x ∈ tips y z, Capacity A 0 {x} 3
  step_in : ∀ x ∈ mids y z, 2*x ∈ A
  mid_card : (mids y z).card = 2
  tip_card : (tips y z).card = 2
  distinct : [y,z,2*y].Nodup

lemma Three.branches (t : Three A g y z) : Branches A g y z := by
  have yA := outputs_sub A 0 t.from_y
  have zA := outputs_sub A 0 t.from_z
  have m := t.separate
  simp only [List.nodup_cons,List.mem_cons,not_or] at m
  obtain ⟨⟨_,gy,gy',gz,gz',_⟩,⟨dy,dy',dz,dz',_⟩,⟨yy',yz,yz',_⟩,⟨uy,uv,_⟩,⟨zz',_⟩,_⟩ := m
  refine ⟨by simp [mids,tips,Ne.symm yy',Ne.symm yz',uy,Ne.symm zz'],?_,?_,?_,?_,?_,
    by simp [mids,yz],by simp [tips,uv],by simp [yz,yy',Ne.symm uy]⟩
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy,Ne.symm gy,yA⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz,Ne.symm gz,zA⟩))
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy',Ne.symm gy',t.to_y⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz',Ne.symm gz',t.to_z⟩))
  · exact insert_subset t.from_y (singleton_subset_iff.mpr t.from_z)
  · intro x hx
    simp only [tips,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ((cap_output t.from_y).add (cap_output t.from_y)).before yA
        (by simpa using t.to_y)
    · simpa using ((cap_output t.from_z).add (cap_output t.from_z)).before zA
        (by simpa using t.to_z)
  · intro x hx
    simp only [mids,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact t.to_y
    · exact t.to_z

lemma Branches.four (b : Branches A g y z) : (otherFour y z).card = 4 := by
  rw [otherFour,card_union_of_disjoint b.separated,b.mid_card,b.tip_card]

end
end FormalCenters
end

section
-- FormalCenters.Negative
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {m k : ℕ} {z : ZMod M}

lemma Three.mid_hit (t : Three A g y z) (le : (mids y z\P).card ≤ 1) :
    ∃ x ∈ mids y z, x ∈ P := by
  have := card_sdiff_add_card_inter (mids y z) P
  rw [t.branches.mid_card] at this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (mids y z ∩ P).card by omega)
  exact ⟨x,mem_inter.mp hx⟩

lemma Three.score (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (pos : 2 ≤ m) (low : 2*m ≤ 3+k) :
    (mids y z\P).card + 3*(tips y z\P).card + k + 5 ≤ 3*m := by
  have b := t.branches
  exact r.low_three h hv pos low t.from_g b.separated b.mid_ext b.tip_ext b.low b.high

lemma Three.restrict (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (dj : Disjoint P Q)
    (pos : 2 ≤ m) (big : 2 ≤ k) (short : m ≤ 4) (low : 2*m ≤ 3+k) :
    m = 4 ∧ 5 ≤ k ∧ k ≤ 7 := by
  have sc := t.score h hv r pos low
  by_cases four : m = 4
  · omega
  have three : m = 3 := by omega
  subst m
  have alt : k = 3 ∨ k = 4 := by omega
  exfalso
  rcases alt with rfl | rfl
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    exact no_equal_three h hv r dj xp (t.branches.step_in x hx)
  · have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact no_negative_three (y:=y) (z:=z) h hv r dj (ml (by simp [mids])) (ml (by simp [mids]))
      (tl (by simp [tips])) t.to_z t.branches.distinct

lemma Three.strip_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 k P Q) (lo : 5 ≤ k) (hi : k ≤ 6) :
    tips y z ⊆ P ∧ 1 ≤ (P\tips y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by omega)
  have incl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  refine ⟨incl,?_⟩
  by_cases six : k = 6
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    have one := card_pos.mpr (show (P\tips y z).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨xp,disjoint_left.mp t.branches.separated hx⟩⟩)
    omega
  · have sz := r.size
    have := card_le_card incl
    rw [t.branches.tip_card] at this
    omega

lemma Three.strip_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 7 P Q) :
    otherFour y z ⊆ P ∧ 1 ≤ (P\otherFour y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by decide)
  have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have incl : otherFour y z ⊆ P := union_subset ml tl
  have := card_le_card incl
  rw [t.branches.four] at this
  have sz := r.size
  exact ⟨incl,by omega⟩

end
end FormalCenters
end

section
-- FormalCenters.Measures
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Mask (E : Finset (ZMod M)) := ↥E.powerset
variable {T : Finset (ZMod M)} {s t : Finset (Inventory M)}
variable {i : Inventory M} {w : Inventory M → ℚ}

lemma cube_size (E : Finset (ZMod M)) : (Fintype.card (Mask E) : ℚ) = 2^E.card := by
  rw [Fintype.card_coe,card_powerset]
  norm_cast

lemma sum_masks (E : Finset (ZMod M)) (f : Finset (ZMod M) → ℚ) :
    (∑ S : Mask E, f S.val) = ∑ S ∈ E.powerset, f S := by
  rw [univ_eq_attach, sum_attach]

def prescribed (P Q S : Finset (ZMod M)) : ℚ := if P ⊆ S ∧ Disjoint S Q then 1 else 0

lemma prescribed_nonneg (P Q S : Finset (ZMod M)) : 0 ≤ prescribed P Q S := by
  unfold prescribed; split <;> norm_num

lemma sum_prescribed (hp : P ⊆ E) (hq : Q ⊆ E) (dj : Disjoint P Q) :
    (∑ S : Mask E, prescribed P Q S.val) = mass P.card Q.card * 2^E.card := by
  have le := card_le_card (union_subset hp hq)
  rw [card_union_of_disjoint dj] at le
  have eq : (∑ S ∈ E.powerset, prescribed P Q S) = ((cylinder E P Q).card : ℚ) := by
    unfold prescribed cylinder
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_masks E (prescribed P Q),eq,cylinder_card hp hq dj,mass]
  push_cast
  have pw := pow_add (2:ℚ) (P.card+Q.card) (E.card-(P.card+Q.card))
  rw [Nat.add_sub_of_le le] at pw
  rw [pw]
  field_simp

def cover (s : Finset (Inventory M)) (w : Inventory M → ℚ) (S : Finset (ZMod M)) :=
  ∑ i ∈ s, w i * prescribed i.1 i.2 S

def measure (s : Finset (Inventory M)) (w : Inventory M → ℚ) :=
  ∑ i ∈ s, w i * mass i.1.card i.2.card

lemma sum_cover (rows : Rows E s Prod.fst Prod.snd) (w : Inventory M → ℚ) :
    (∑ S : Mask E, cover s w S.val) = measure s w * 2^E.card := by
  unfold cover measure
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,sum_prescribed (rows.pos i hi) (rows.neg i hi) (rows.disj i hi),mul_assoc]

lemma cover_nonneg (s : Finset (Inventory M)) (S : Finset (ZMod M))
    (pos : ∀ i, 0 ≤ w i) : 0 ≤ cover s w S :=
  sum_nonneg fun i _ => mul_nonneg (pos i) (prescribed_nonneg ..)

lemma cover_low (pos : ∀ i, 0 ≤ w i) (hit : i ∈ s) (src : i.1 ⊆ S) (dst : Disjoint S i.2) :
    w i ≤ cover s w S := by
  have h : w i * prescribed i.1 i.2 S = w i := by simp [prescribed,src,dst]
  exact h ▸ (single_le_sum (f:=fun i => w i * prescribed i.1 i.2 S)
    (fun j _ => mul_nonneg (pos j) (prescribed_nonneg ..)) hit)

lemma cover_rule (pos : ∀ i, 0 ≤ w i) (hit : (S\T,T\S) ∈ s) :
    w (S\T,T\S) ≤ cover s w S :=
  cover_low pos hit sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)

abbrev unitWt (M : ℕ) : Inventory M → ℚ := fun _ => 1

lemma unitWt_pos (i : Inventory M) : 0 ≤ unitWt M i := zero_le_one

lemma measure_unit (s : Finset (Inventory M)) :
    measure s (unitWt M) = ∑ i ∈ s, mass i.1.card i.2.card := by
  simp [measure,unitWt]

end
end FormalCenters
end

section
-- FormalCenters.Toll
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def toll (K S : Finset (ZMod M)) : ℚ :=
  3/2 * prescribed ∅ K S + ∑ x ∈ K, 1/2 * prescribed {x} (K.erase x) S

lemma toll_nonneg (K S : Finset (ZMod M)) : 0 ≤ toll K S :=
  (add_nonneg) (mul_nonneg (by norm_num) (prescribed_nonneg ..))
    (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (prescribed_nonneg ..))

lemma toll_lower (K S : Finset (ZMod M)) :
    3/2 - ((K ∩ S).card : ℚ) ≤ toll K S := by
  by_cases many : 2 ≤ (K ∩ S).card
  · have h : (2:ℚ) ≤ (K ∩ S).card := by exact_mod_cast many
    linarith [toll_nonneg K S]
  have pos (x : ZMod M) (_ : x ∈ K) : 0 ≤ 1/2 * prescribed {x} (K.erase x) S :=
    mul_nonneg (by norm_num) (prescribed_nonneg ..)
  unfold toll
  by_cases dj : Disjoint S K
  · have e : prescribed ∅ K S = 1 := by simp [prescribed,dj]
    rw [e]
    linarith [sum_nonneg pos, Nat.cast_nonneg (α:=ℚ) (K ∩ S).card]
  obtain ⟨x,hx,hk⟩ := not_disjoint_iff.mp dj
  have one : (K ∩ S).card = 1 := by
    have := card_pos.mpr (show (K ∩ S).Nonempty from ⟨x,mem_inter.mpr ⟨hk,hx⟩⟩)
    omega
  have dj' : Disjoint S (K.erase x) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨ne,hK⟩ := mem_erase.mp he
    have := one_lt_card.mpr
      (show ∃ a ∈ K ∩ S, ∃ b ∈ K ∩ S, a ≠ b from
        ⟨y,mem_inter.mpr ⟨hK,hy⟩,x,mem_inter.mpr ⟨hk,hx⟩,ne⟩)
    omega
  have b := single_le_sum pos hk
  have e : prescribed {x} (K.erase x) S = 1 := by simp [prescribed,hx,dj']
  rw [e] at b
  rw [one,Nat.cast_one]
  linarith [prescribed_nonneg ∅ K S]

lemma sum_toll (sub : K ⊆ E) (size : K.card = 6) :
    (∑ S : Mask E, toll K S.val) = 9/128 * 2^E.card := by
  unfold toll
  rw [sum_add_distrib,← mul_sum,sum_prescribed (empty_subset _) sub (by simp),sum_comm]
  have each (x : ZMod M) (hx : x ∈ K) :
      (∑ S : Mask E, 1/2 * prescribed {x} (K.erase x) S.val) = 1/128 * 2^E.card := by
    have sz := card_erase_add_one hx
    rw [← mul_sum,sum_prescribed (singleton_subset_iff.mpr (sub hx))
      ((erase_subset x K).trans sub) (by simp),show (K.erase x).card = 5 by omega]
    norm_num [mass]
    ring
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,size]
  norm_num [mass]
  ring

def flipMask (E : Finset (ZMod M)) (S : Mask E) : Mask E :=
  ⟨E\S.val,mem_powerset.mpr sdiff_subset⟩

lemma flip_flip (E : Finset (ZMod M)) (S : Mask E) :
    flipMask E (flipMask E S) = S := by
  apply Subtype.ext
  change E\(E\S.val) = S.val
  ext x
  rw [mem_sdiff,mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨mem_powerset.mp S.prop h,fun a => a.2 h⟩⟩

def complementPerm (E : Finset (ZMod M)) : Equiv.Perm (Mask E) :=
  ⟨flipMask E,flipMask E,flip_flip E,flip_flip E⟩

lemma endpoints_toll (sub : K ⊆ E) (size : K.card = 6) (f : Equiv.Perm (Mask E)) :
    (∑ S : Mask E, (toll K (E\S.val) + toll K (f S).val)) = 9/64 * 2^E.card := by
  change (∑ S, (toll K (complementPerm E S).val + toll K (f S).val)) = _
  rw [sum_add_distrib,Equiv.sum_comp (complementPerm E) (fun S => toll K S.val),
    Equiv.sum_comp f (fun S => toll K S.val),sum_toll sub size]
  ring

end
end FormalCenters
end

section
-- FormalCenters.Family
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Tags := ℕ → ℕ → Prop
variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}

def family (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) : Finset (Inventory M) :=
  ((exterior A g).powerset ×ˢ (exterior A g).powerset).filter fun i =>
    Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2

lemma mem_family :
    i ∈ family A g tags ↔ Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,m,k,_,r⟩ := h
  exact mem_product.mpr ⟨mem_powerset.mpr r.src,mem_powerset.mpr r.dst⟩

lemma Rule.member (r : Rule A g m k S T) (type : tags m k) :
    (S\T,T\S) ∈ family A g tags := by
  refine mem_family.mpr ⟨?_,m,k,type,r.reduce⟩
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1

lemma family_rows (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows (exterior A g) (family A g tags) Prod.fst Prod.snd where
  pos i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.src
  neg i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.dst
  disj _ hi := (mem_family.mp hi).1
  inj _ _ _ _ p q := Prod.ext p q

lemma rows_A (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows A (family A g tags) Prod.fst Prod.snd where
  pos _ hi := ((family_rows A g tags).pos _ hi).trans (ext_sub A g)
  neg _ hi := ((family_rows A g tags).neg _ hi).trans (ext_sub A g)
  disj := (family_rows A g tags).disj
  inj _ _ _ _ p q := Prod.ext p q

lemma family_cross (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1) :
    Crossing (family A g tags) Prod.fst Prod.snd := by
  intro i hi j hj ne
  obtain ⟨di,m,k,ti,r⟩ := mem_family.mp hi
  obtain ⟨dj,n,l,tj,t⟩ := mem_family.mp hj
  obtain ⟨up,dn⟩ := close m k n l ti tj
  exact r.cross h hv t di dj up dn (fun a b => ne (Prod.ext a b))

lemma family_strip [NeZero M] (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1)
    (forced : ∀ i ∈ family A g tags, K ⊆ i.1 ∧ 1 ≤ (i.1\K).card + i.2.card) :
    measure (family A g tags) (unitWt M) ≤ mass K.card 0 * (1/2) := by
  have hc := family_cross h hv close
  have hd := (family_rows A g tags).disj
  have hx (i : Inventory M) (hi : i ∈ family A g tags) := (forced i hi).1
  have hy (i : Inventory M) (_ : i ∈ family A g tags) := empty_subset i.2
  rw [measure_unit,sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hx hy,card_empty]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _ _).le
  simp only [sdiff_empty]
  exact (hc.pin_pos hd hx).support_one
    (fun i hi => (hd i hi).mono_left sdiff_subset) (fun i hi => (forced i hi).2)

def band (m k : ℕ) : Tags := fun a b => a = m ∧ b = k

lemma mem_band :
    i ∈ family A g (band m k) ↔ Disjoint i.1 i.2 ∧ Rule A g m k i.1 i.2 := by
  rw [mem_family]
  unfold band
  simp

end
end FormalCenters
end

section
-- FormalCenters.Budget
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def Budget (A : Finset (ZMod M)) (g : ZMod M) (f : Equiv.Perm (Mask (exterior A g)))
    (tags : Tags) (q : ℚ) : Prop :=
  ∃ F : Mask (exterior A g) → ℚ,
    (∀ S, 0 ≤ F S) ∧ (∑ S, F S) ≤ q * 2^(exterior A g).card ∧
    ∀ S m k, Rule A g m k S.val (f S).val → 2 ≤ m → 2 ≤ k → m ≤ 4 → tags m k →
      5 - (m:ℚ) ≤ F S

def lowTag : Tags := fun m k => 2*m ≤ 3+k
def highTag : Tags := fun m k => 3+k < 2*m
def negTag : Tags := fun m k => m = 4 ∧ 5 ≤ k ∧ k ≤ 6

lemma budget_six (h : Anchor A g) (hv : Valid A) (six : LowOutputs A g)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  obtain ⟨K,incl,out,size⟩ := six
  refine ⟨fun S => toll K (exterior A g\S.val) + toll K (f S).val,
    fun _ => add_nonneg (toll_nonneg ..) (toll_nonneg ..),?_,?_⟩
  · rw [endpoints_toll incl size f]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  intro S m k r pos _ _ low
  have b := r.low_six h hv pos low incl out
  have take : K ∩ (exterior A g\S.val) = K\S.val := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,incl a.1,a.2⟩⟩
  have p := toll_lower K (exterior A g\S.val)
  rw [take] at p
  have q := toll_lower K (f S).val
  have b' : ((K\S.val).card : ℚ) + (K∩(f S).val).card + 2 ≤ m := by
    exact_mod_cast (show (K\S.val).card + (K∩(f S).val).card + 2 ≤ m by omega)
  linarith

variable [NeZero M] {z : ZMod M}

lemma Three.bound_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g negTag) (unitWt M) ≤ 1/8 := by
  have b := family_strip (tags:=negTag) (K:=tips y z) h hv
    (by unfold negTag; intros; omega) (by
      intro i hi
      obtain ⟨_,m,k,⟨rfl,lo,hi⟩,r⟩ := mem_family.mp hi
      exact t.strip_two h hv r lo hi)
  rw [t.branches.tip_card] at b
  norm_num [mass] at b
  exact b

lemma Three.bound_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g (band 4 7)) (unitWt M) ≤ 1/32 := by
  have b := family_strip (tags:=band 4 7) (K:=otherFour y z) h hv
    (by unfold band; intros; omega) (fun _ hi => t.strip_four h hv (mem_band.mp hi).2)
  rw [t.branches.four] at b
  norm_num [mass] at b
  exact b

lemma budget_three (h : Anchor A g) (hv : Valid A) (t : Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  refine ⟨fun S => cover (family A g negTag) (unitWt M) S.val +
    cover (family A g (band 4 7)) (unitWt M) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ unitWt_pos),?_,?_⟩
  · rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [t.bound_two h hv,t.bound_four h hv]) (by positivity)
  intro S m k r pos big short low
  have dj : Disjoint (S.val\(f S).val) ((f S).val\S.val) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  obtain ⟨rfl,lo,hi⟩ := t.restrict h hv r.reduce dj pos big short low
  norm_num
  by_cases eq : k = 7
  · exact le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos)
      (cover_rule unitWt_pos (r.member (tags:=band 4 7) ⟨rfl,eq⟩))
  · exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=negTag) ⟨rfl,lo,by omega⟩))
      (cover_nonneg _ _ unitWt_pos)

lemma budget_low (h : Anchor A g) (hv : Valid A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  rcases data with six | ⟨y,z,t⟩
  · exact budget_six h hv six f
  · exact budget_three h hv t f

end
end FormalCenters
end

section
-- FormalCenters.High
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {i j : Inventory M}

def rise : Tags := fun m k => 3 ≤ m ∧ m ≤ 4 ∧ 2 ≤ k ∧ k ≤ 3 ∧ k < m

abbrev flat (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 4 4)
abbrev marked (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 3 2)

def wt (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) : ℚ :=
  if i ∈ marked A g then 2 else 1

lemma wt_pos (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) :
    0 ≤ wt A g i := by unfold wt; split <;> norm_num

lemma flat_fixed (A : Finset (ZMod M)) (g : ZMod M) :
    Fixed A (flat A g) Prod.fst Prod.snd (-(4*g)) where
  toRows := rows_A A g _
  shift i hi := by
    have e := (mem_band.mp hi).2.displacement
    norm_num [zsmul_eq_mul] at e
    exact e

lemma flat_balanced (hi : i ∈ flat A g) : i.1.card = i.2.card :=
  Nat.add_left_cancel (mem_band.mp hi).2.size

lemma flat_pos (h : Anchor A g) (hi : i ∈ flat A g) : 1 ≤ i.1.card := by
  by_contra! p
  have a := flat_balanced hi
  have e := (flat_fixed A g).shift i hi
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),card_eq_zero.mp (show i.2.card = 0 by omega)] at e
  simp [disp,h.nz] at e

lemma marked_props (h : Anchor A g) (hi : i ∈ marked A g) :
    1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(4*g) := by
  have r := (mem_band.mp hi).2
  have s := r.size
  have d := r.displacement
  norm_num [zsmul_eq_mul] at d
  refine ⟨?_,by omega,d⟩
  by_contra! p
  obtain ⟨x,hx⟩ := card_eq_one.mp (show i.2.card = 1 by omega)
  have xA := (rows_A A g (band 3 2)).neg _ hi (show x ∈ i.2 by simp [hx])
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),hx] at d
  have same : x = 4*g := by simpa [disp] using d
  exact h.four (same ▸ xA)

lemma rise_others (hi : i ∈ family A g rise) (unmarked : i ∉ marked A g) :
    (i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(5*g)) ∨ i.2.card = i.1.card + 2 := by
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => unmarked (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_cases e : k = 2
  · exact .inr (by omega)
  · have m4 : m = 4 := by omega
    have k3 : k = 3 := by omega
    subst m k
    have d := r.displacement
    norm_num [zsmul_eq_mul] at d
    exact .inl ⟨by omega,d⟩

lemma rise_cross (h : Anchor A g) (hv : Valid A) :
    Crossing (family A g rise) Prod.fst Prod.snd :=
  family_cross h hv (by unfold rise; intros; omega)

lemma rise_pin (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g) (one : j.1.card = 1) :
    ∃ a, ∀ i ∈ family A g rise, a ∈ i.2 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  refine ⟨a,?_⟩
  intro i hi
  obtain ⟨_,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  by_contra hn
  have d : Disjoint j.1 i.2 := by simp [ha,hn]
  have := ((mem_band.mp hj).2.force h hv r (by omega) (by omega) d).2.1
  omega

lemma rise_pos (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g)
    (hi : i ∈ family A g rise) (gain : i.2.card = i.1.card + 1) : 1 ≤ i.1.card := by
  by_cases hi' : i ∈ marked A g
  · exact (marked_props h hi').1
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => hi' (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_contra! p
  have d : Disjoint i.1 j.2 := by rw [card_eq_zero.mp (show i.1.card = 0 by omega)]; simp
  have := (r.force h hv (mem_band.mp hj).2 (by omega) (by omega) d).2.1
  omega

lemma cover_high (A : Finset (ZMod M)) (g : ZMod M) {S T : Finset (ZMod M)} {m k : ℕ}
    (r : Rule A g m k S T) (big : 2 ≤ k) (short : m ≤ 4) (high : highTag m k) :
    5 - (m:ℚ) ≤ cover (flat A g) (unitWt M) S + cover (family A g rise) (wt A g) S := by
  unfold highTag at high
  by_cases eq : k = 4
  · have four : m = 4 := by omega
    subst m k
    norm_num
    exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=band 4 4) ⟨rfl,rfl⟩))
      (cover_nonneg _ _ (wt_pos A g))
  · have hr : rise m k := by unfold rise; omega
    have hit := cover_rule (wt_pos A g) (r.member hr)
    refine le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos) (le_trans ?_ hit)
    by_cases three : m = 3
    · have hC := r.member (tags:=band 3 2) ⟨three,by omega⟩
      rw [wt,ite_eq_left hC,three]
      norm_num
    · have four : m = 4 := by omega
      rw [four,wt]
      split <;> norm_num

end
end FormalCenters
end

section
-- FormalCenters.Bound
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

structure CenterCosts (A : Finset (ZMod M)) : Prop where
  sharp : Sharp A
  general : ∀ g, Anchor A g → measure (family A g rise) (wt A g) ≤ 135/232
  pinned : ∀ g, Anchor A g → ∀ i ∈ flat A g, i.1.card = 1 →
    measure (family A g rise) (wt A g) ≤ 1/2

variable [NeZero M]

lemma budget_high (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f highTag (27/32) := by
  refine ⟨fun S => cover (flat A g) (unitWt M) S.val + cover (family A g rise) (wt A g) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ (wt_pos A g)),?_,
    fun _ _ _ r _ b t u => cover_high A g r b t u⟩
  rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [measure_unit]
  have bal (i : Inventory M) (hi : i ∈ flat A g) := flat_balanced hi
  by_cases one : ∃ i ∈ flat A g, i.1.card = 1
  · obtain ⟨i,hi,e⟩ := one
    have first := (flat_fixed A g).balanced_strict board bal (neg_ne_zero.mpr h.nz)
    linarith [costs.pinned g h i hi e]
  · have big (i : Inventory M) (hi : i ∈ flat A g) : 2 ≤ i.1.card := by
      have := flat_pos h hi
      have : i.1.card ≠ 1 := fun e => one ⟨i,hi,e⟩
      omega
    have first := costs.sharp.bound (flat_fixed A g) bal big 0 (.inl rfl)
    linarith [costs.general g h]

lemma budget_exclusion (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z) : 2^A.card ≤ M := by
  obtain ⟨f,d,pos,gaps,size,_⟩ :=
    exterior_gaps board.valid h.one (ext_sub A g) (anchor_not_ext A g)
  obtain ⟨L,lp,ls,low⟩ := budget_low h board.valid data f
  obtain ⟨H,hp,hs,high⟩ := budget_high h board costs f
  have point (S : Mask (exterior A g)) (_ : S ∈ univ) :
      5 ≤ (d S : ℚ) + (L S + H S) := by
    have l := lp S
    have u := hp S
    by_cases small : d S ≤ 4
    · obtain ⟨p,k,b,r⟩ := rule_of_gap h board.valid (mem_powerset.mp S.prop)
        (mem_powerset.mp (f S).prop) (pos S) (gaps S)
      rcases le_or_gt (2*d S) (3+k) with le | lt
      · linarith [low S (d S) k r p b small le]
      · linarith [high S (d S) k r p b small lt]
    · have ge : (5:ℚ) ≤ d S := by exact_mod_cast (show 5 ≤ d S by omega)
      linarith
  have full := sum_le_sum point
  rw [sum_const,card_univ,nsmul_eq_mul,cube_size,sum_add_distrib,sum_add_distrib] at full
  have top : (∑ S, (d S : ℚ)) ≤ (M:ℚ) := by exact_mod_cast size
  have lower : (2:ℚ)^A.card ≤ M := by
    rw [← h.ext_size,pow_add]
    linarith
  exact_mod_cast lower

def FewPaths (A : Finset (ZMod M)) : Prop :=
  ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2

lemma center_exclusion (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : CenterCosts (shift A c)) (size : 6 ≤ (domain A c).card)
    (many : 7 ≤ (domain A c).card ∨ 3 ≤ (starts A c).card) : False := by
  have sub := shift_board board c
  obtain ⟨g,hg,data⟩ := choose_anchor sub (short_at_six board noFour size).translate
    (by rwa [shift_domain_zero,shift_size])
    (by rwa [shift_domain_zero,shift_starts_zero,shift_size,shift_size])
  have := budget_exclusion hg sub costs data
  rw [shift_size] at this
  omega

theorem centers (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : ∀ c, CenterCosts (shift A c)) : SixBound A ∧ FewPaths A := by
  constructor
  · intro c
    by_contra! h
    exact center_exclusion board short noFour (costs c) (by omega) (.inl h)
  · intro c size
    by_contra! h
    exact center_exclusion board short noFour (costs c) size.ge (.inr h)

end

end FormalCenters
end
