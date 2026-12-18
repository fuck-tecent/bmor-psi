import Conjectures.ArxivProblems.UniqueModulus.FormalReductionGaps
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionProjection

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Deletion
namespace Research.Modulus.Deletion
open Finset

abbrev Cube {X : Type*} (E : Finset X) := ↥E.powerset

variable {X : Type*} [DecidableEq X] {E : Finset X}

omit [DecidableEq X] in
theorem subset (S : Cube E) : S.val ⊆ E := mem_powerset.mp S.prop

def drop (S : Cube E) (i : X) : Cube E :=
  ⟨S.val.erase i,mem_powerset.mpr ((erase_subset _ _).trans (subset S))⟩

def removed (f : Cube E → Cube E) (S : Cube E) := S.val \ (f S).val
def added (f : Cube E → Cube E) (S : Cube E) := (f S).val \ S.val
def p (f : Cube E → Cube E) (S : Cube E) := (removed f S).card
def gain (f : Cube E → Cube E) (S : Cube E) : ℤ :=
  ((f S).val.card : ℤ) - S.val.card

theorem added_card (f : Cube E → Cube E) (S : Cube E) :
    ((added f S).card : ℤ) = p f S + gain f S := by
  have a := card_sdiff_add_card_inter S.val (f S).val
  have b := card_sdiff_add_card_inter (f S).val S.val
  rw [inter_comm] at b
  unfold added p removed gain
  omega

def receivers (f : Cube E → Cube E) (S : Cube E) :=
  (removed f S).image (drop S)

def senders (f : Cube E → Cube E) (active : Finset (Cube E)) (R : Cube E) :=
  active.filter fun S => R ∈ receivers f S

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

theorem drop_inj (S : Cube E) : Set.InjOn (drop S) ↑S.val := by
  intro i hi j hj e
  have eq : S.val.erase i = S.val.erase j := congrArg Subtype.val e
  by_contra ne
  exact notMem_erase i S.val (eq.symm ▸ (mem_erase.mpr ⟨ne,hi⟩))

theorem receivers_card (f : Cube E → Cube E) (S : Cube E) :
    (receivers f S).card = p f S := by
  exact card_image_of_injOn (fun _ hx _ hy =>
    drop_inj S (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

structure Sends (f : Cube E → Cube E) (R S : Cube E) (i : X) : Prop where
  outside : i ∉ R.val
  source : S.val = insert i R.val
  absent : i ∉ (f S).val

theorem Sends.idx (h : Sends f R S i) : i ∈ S.val := by rw [h.source]; simp
theorem Sends.mem (h : Sends f R S i) : i ∈ E := subset S h.idx
theorem Sends.deleted (h : Sends f R S i) : i ∈ removed f S :=
  mem_sdiff.mpr ⟨h.idx,h.absent⟩
theorem Sends.pos (h : Sends f R S i) : 0 < p f S := card_pos.mpr ⟨i,h.deleted⟩
theorem Sends.size (h : Sends f R S i) : S.val.card = R.val.card + 1 := by
  rw [h.source,card_insert_of_notMem h.outside]
theorem Sends.eq (h : Sends f R S i) : S.val.val = i ::ₘ R.val.val := by
  rw [h.source,insert_val_of_notMem h.outside]

theorem Sends.ne (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) : i ≠ j := by
  rintro rfl
  exact ne (Subtype.ext (h.source.trans h'.source.symm))

theorem Sends.other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) :
    j ∉ S.val := by
  rw [h.source]
  simp [h'.outside,Ne.symm (h.ne h' ne)]

theorem sends_iff : R ∈ receivers f S ↔ ∃ i, Sends f R S i := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨i,notMem_erase _ _,(insert_erase hin).symm,hout⟩
  · rintro ⟨i,h⟩
    refine mem_image.mpr ⟨i,h.deleted,Subtype.ext ?_⟩
    change S.val.erase i = R.val
    rw [h.source,erase_insert h.outside]

theorem sibling_indices {D : Finset (Cube E)}
    [Nonempty X] (family : ∀ S ∈ D, R ∈ receivers f S) :
    ∃ index : Cube E → X, (∀ S ∈ D, Sends f R S (index S)) ∧ Set.InjOn index ↑D := by
  classical
  choose! index hi using (fun S h => sends_iff.mp (family S h))
  refine ⟨index,hi,?_⟩
  intro S hs T ht e
  by_contra ne
  exact (hi S hs).ne (hi T ht) ne e

theorem sibling_bound {D : Finset (Cube E)} {F : Finset (Cube E)}
    (indices : Cube E → X)
    (send : ∀ S ∈ D, Sends f R S (indices S))
    (inj : Set.InjOn indices ↑D) (hs : S ∈ D)
    (part : F ⊆ D) (forces : ∀ T ∈ F, S ≠ T → indices T ∈ (f S).val) :
    (F.card : ℤ) - 1 ≤ p f S + gain f S := by
  have sub : (F.erase S).image indices ⊆ added f S := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨forces T mem ne.symm,
      (send S hs).other (send T (part mem)) ne.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F.erase S) : Set (Cube E)) ⊆ ↑D from
    fun _ h => part (mem_of_mem_erase h)))] at le
  have bound : F.card ≤ (F.erase S).card + 1 := by
    by_cases h : S ∈ F
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  rw [← added_card]
  omega

theorem transfer (f : Cube E → Cube E) (D : Finset (Cube E)) (w : Cube E → ℚ)
    (pos : ∀ S ∈ D, 0 < p f S) :
    (∑ R, ∑ S ∈ senders f D R, w S / (p f S : ℚ)) = ∑ S ∈ D, w S := by
  simp only [senders,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S h
  rw [sum_ite_mem,univ_inter,sum_const,receivers_card,nsmul_eq_mul]
  have ne : (p f S : ℚ) ≠ 0 := by exact_mod_cast (pos S h).ne'
  field_simp

end Research.Modulus.Deletion
end

section
-- FormalReduction.Terminal
namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem lift_nonzero_involution [NeZero m] {x : ZMod (2*m)}
    (nonzero : foldMap m x ≠ 0) (order : foldMap m x + foldMap m x = 0) :
    x+x = (m : ZMod (2*m)) := by
  apply (foldMap_kernel (x+x) (by rwa [map_add])).resolve_left
  exact fun e => nonzero ((foldMap_eq_zero_iff x).mpr e)

theorem four_ne_double_double {A : Finset (ZMod N)} (hv : Valid A)
    {a b c d x y : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hx : x ∈ A) (hy : y ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a+b+c+d ≠ x+x+(y+y) := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,c,d}
  let w : Multiset (ZMod N) := {x,x,y,y}
  have nd : v.Nodup := by simp [v,hab,hac,had,hbc,hbd,hcd]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have within : ∀ z ∈ w, z ∈ A := by
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub within (by simp [v,w])
    (by simpa [w,v,add_assoc] using eq.symm)
  have impossible : w.Nodup := same ▸ nd
  simp [w] at impossible

theorem fold_error_collision [NeZero m] {C : Finset (ZMod m)} (size : 3 ≤ C.card)
    (d : ZMod m → ZMod (2*m)) (hd : ∀ x ∈ C, foldMap m (d x) = 0) :
    ∃ x ∈ C, ∃ y ∈ C, d x = d y ∧ x ≠ y := by
  by_contra! h
  have inj : Set.InjOn d ↑C := fun x hx y hy => h x hx y hy
  have sub : C.image d ⊆ {0,(m : ZMod (2*m))} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa using foldMap_kernel _ (hd x hx)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have le : ({0, (m : ZMod (2*m))} : Finset _).card ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  omega

theorem no_split_involution [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    (nonzero : foldMap m a ≠ 0) (order : foldMap m a + foldMap m a = 0)
    {C : Finset (ZMod m)} (outside : foldMap m a ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  have lifts : ∀ x ∈ C, ∃ y ∈ A, foldMap m y = x := fun _ hx => mem_image.mp (covered hx)
  choose! f hf he using lifts
  have closed (x) (hx : x ∈ C) : x+x ∈ C :=
    cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have inj : Set.InjOn (fun x : ZMod m => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  let d := fun x => f x + f x - f (x+x)
  have err (x) (hx : x ∈ C) : foldMap m (d x) = 0 := by
    rw [show d x = f x + f x - f (x+x) from rfl, map_sub, map_add,
      he x hx, he _ (closed x hx), sub_self]
  obtain ⟨x,hx,y,hy,eq,ne⟩ := fold_error_collision size d err
  have collide : d x + d y = 0 := by
    rw [eq]
    exact (foldMap_eq_zero_iff _).mp (err y hy)
  have no (z) (hz : z ∈ C) : a ≠ f z ∧ a+m ≠ f z := by
    constructor
    · intro h
      exact outside (by rwa [h,he z hz])
    · intro h
      have eq := congrArg (foldMap m) h
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he z hz] at eq
      exact outside (eq.symm ▸ hz)
  have hxy : f (x+x) ≠ f (y+y) := by
    intro h
    have eq := congrArg (foldMap m) h
    rw [he _ (closed x hx), he _ (closed y hy)] at eq
    exact ne (inj hx hy eq)
  have dz : a+(a+m) = 0 := by
    rw [← add_assoc, lift_nonzero_involution nonzero order, half_add_half]
  apply four_ne_double_double hv ha hb (hf _ (closed x hx)) (hf _ (closed y hy))
    (hf x hx) (hf y hy) (by simpa using (half_ne_zero (m := m)))
    (no _ (closed x hx)).1 (no _ (closed y hy)).1
    (no _ (closed x hx)).2 (no _ (closed y hy)).2 hxy
  dsimp only [d] at collide
  rw [dz,zero_add]
  linear_combination -collide

theorem affine_cycle_sum {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D) :
    D.val.sum = D.card • c := by
  let f := fun x => x+x-c
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [show D.image f = D from cycle])
  have e := congrArg (fun Z : Finset (ZMod N) => ∑ x ∈ Z, x) (show D.image f = D from cycle)
  rw [sum_image inj] at e
  simp only [f, sum_sub_distrib, sum_add_distrib, sum_const] at e
  have val : D.val.sum = ∑ x ∈ D, x := by
    change _ = (D.val.map id).sum
    rw [Multiset.map_id]
  rw [val]
  exact add_left_cancel (sub_eq_iff_eq_add.mp e)

theorem affine_cycle_word {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D)
    {y : ZMod N} (hy : y ∈ D) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ D) ∧ w.card = k+1 ∧ w.sum = y + k • c := by
  induction k generalizing y with
  | zero => exact ⟨{y},by simpa,by simp,by simp⟩
  | succ k ih =>
    have hy' : y ∈ D.image (fun x => x+x-c) := by rwa [cycle]
    obtain ⟨x,hx,e⟩ := mem_image.mp hy'
    obtain ⟨w,within,len,total⟩ := ih hx
    refine ⟨x ::ₘ w,?_,by rw [Multiset.card_cons,len],?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact within z hz
    · rw [Multiset.sum_cons,total,add_nsmul,one_nsmul,← e]
      abel

theorem affine_cycle_obstruction {A D : Finset (ZMod N)} {h c y t : ZMod N}
    (hv : Valid A) (inside : D ⊆ A) (size : 3 ≤ D.card)
    (cycle : D.image (fun x => x+x-c) = D) (order : c+c = 0)
    (hy : y ∈ D) (opp : y+h ∈ A) (out : y+h ∉ D)
    (ht : t ∈ A) (tout : t ∉ D) (diff : t ≠ y+h) (dt : t+t = h) : False := by
  let k := D.card - 2
  obtain ⟨w,hw,len,sum⟩ := affine_cycle_word cycle hy k
  have sk : D.val.sum = k • c := by
    rw [affine_cycle_sum cycle]
    calc
      D.card • c = (k+2) • c := by rw [show k+2 = D.card from Nat.sub_add_cancel (by omega)]
      _ = k • c := by rw [add_nsmul,two_nsmul,order,add_zero]
  let v := t ::ₘ (y+h) ::ₘ D.val
  let W := t ::ₘ t ::ₘ t ::ₘ w
  have nd : v.Nodup := by simp [v, diff, tout, out,D.nodup]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    simp only [v, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ht
    · exact opp
    · exact inside hx
  have within : ∀ x ∈ W, x ∈ A := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | hx
    · exact ht
    · exact inside (hw _ hx)
  have length : W.card = v.card := by
    simp only [W,v,Multiset.card_cons,len]
    change k+1+1+1+1 = D.card+1+1
    dsimp [k]
    omega
  have weight : W.sum = v.sum := by
    simp only [W,v,Multiset.sum_cons,sum,sk,← dt]
    abel
  have same := subword_eq_of_valid hv sub within length weight
  have impossible : W.Nodup := same ▸ nd
  simp [W] at impossible

theorem valid_restrict {A B : Finset (ZMod N)} (hv : Valid A) (sub : B ⊆ A) :
    Valid B := by
  intro f len total x hx
  let g := fun y => if y ∈ B then f y else 1
  have length : (∑ y ∈ A, g y) = A.card := by
    have one : (∑ y ∈ A \ B, g y) = (A \ B).card := by
      exact (sum_congr rfl fun y hy => ite_eq_right (mem_sdiff.mp hy).2).trans (by simp)
    have inside : (∑ y ∈ B, g y) = B.card :=
      (sum_congr rfl fun y hy => ite_eq_left hy).trans len
    rw [← sum_sdiff sub,one,inside,card_sdiff_add_card_eq_card sub]
  have sums : (∑ y ∈ A, g y • y) = ∑ y ∈ A, y := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := fun z => z)]
    congr 1
    · exact sum_congr rfl fun y hy => by rw [show g y = 1 from ite_eq_right (mem_sdiff.mp hy).2,one_smul]
    · rw [← total]
      exact sum_congr rfl fun y hy => by rw [show g y = f y from ite_eq_left hy]
  simpa [g,hx] using hv g length sums x (sub hx)

theorem lift_partial_cycle [NeZero m] {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {C : Finset (ZMod m)} (mem : foldMap m a ∈ C)
    (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) :
    ∃ (c : ZMod (2*m)) (D : Finset (ZMod (2*m))), c+c = 0 ∧
      D ⊆ A ∧ D.image (fun x => x+x-c) = D ∧ D.image (foldMap m) = C ∧
        Set.InjOn (foldMap m) ↑D := by
  let E := A.filter (fun x => foldMap m x ∈ C)
  have EA : E ⊆ A := filter_subset _ _
  have proj : E.image (foldMap m) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (covered hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have hn : ¬ DoubleInj E := by
    have a1 : a ∈ E := mem_filter.mpr ⟨ha,mem⟩
    have a2 : a+m ∈ E := mem_filter.mpr ⟨hb,by simp [mem]⟩
    intro h
    apply half_ne_zero (m := m)
    have he : a+m = a := h a2 a1 ((foldMap_eq_iff _ _).mp (by simp))
    exact add_left_cancel (he.trans (add_zero _).symm)
  have closed : ∀ x ∈ E.image (foldMap m), x+x-0 ∈ E.image (foldMap m) := by
    rw [proj]
    intro x hx
    rw [sub_zero]
    exact cycle ▸ mem_image_of_mem (fun z => z+z) hx
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure (valid_restrict hv EA) hn closed
  let f := fun x => x+x-c
  let D := E.image f
  have de : D ⊆ E := image_subset_iff.mpr stable
  have dp : D.image (foldMap m) = C := by
    calc
      D.image (foldMap m) = (E.image (foldMap m)).image (fun x => x+x) := by
        dsimp only [D]
        rw [image_image,image_image]
        congr 1
        funext x
        simp [f,map_sub,map_add,hc]
      _ = C := by rw [proj,cycle]
  have perm : D.image f = D := by
    apply Subset.antisymm (image_mono f de)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have inD : foldMap m x ∈ D.image (foldMap m) := by
      rw [dp, ← proj]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := mem_image.mp inD
    exact mem_image.mpr ⟨y,hy,congrArg (· - c) ((foldMap_eq_iff _ _).mp he)⟩
  refine ⟨c,D,(foldMap_eq_zero_iff c).mp hc,de.trans EA,perm,dp,?_⟩
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [perm])
  intro x hx y hy he
  exact inj hx hy (congrArg (· - c) ((foldMap_eq_iff x y).mp he))

theorem no_split_cycle [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {t : ZMod (2*m)} (ht : t ∈ A)
    (nonzero : foldMap m t ≠ 0) (order : foldMap m t + foldMap m t = 0)
    {C : Finset (ZMod m)} (outside : foldMap m t ∉ C)
    (mem : foldMap m a ∈ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  obtain ⟨c,D,hc,inside,stable,proj,inj⟩ := lift_partial_cycle hv ha hb mem cycle covered
  have mem' : foldMap m a ∈ D.image (foldMap m) := by rwa [proj]
  obtain ⟨y,hy,he⟩ := mem_image.mp mem'
  have alt : y+m ∈ A := by
    rcases foldMap_kernel (y-a) (by rw [map_sub,he,sub_self]) with e | e
    · rwa [sub_eq_zero.mp e]
    · rw [sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]
      exact ha
  have ye : foldMap m (y+m) = foldMap m a := by rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he]
  have yout : y+m ∉ D := by
    intro yin
    have h : y+m = y := inj yin hy (ye.trans he.symm)
    exact half_ne_zero (m := m) (add_left_cancel (h.trans (add_zero _).symm))
  have tout : t ∉ D := fun h => outside (proj ▸ mem_image_of_mem (foldMap m) h)
  have diff : t ≠ y+m := fun h => outside (by rwa [h,ye])
  have card : C.card = D.card := by rw [← proj, card_image_of_injOn inj]
  exact affine_cycle_obstruction hv inside (by omega) stable hc hy alt yout ht tout diff
    (lift_nonzero_involution nonzero order)

theorem cycle_involution_terminal [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A) (hn : ¬ DoubleInj A)
    {t : ZMod m} (nonzero : t ≠ 0) (order : t+t = 0)
    {C : Finset (ZMod m)} (outside : t ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (proj : A.image (foldMap m) = insert t C) : False := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  have covered : C ⊆ A.image (foldMap m) := by rw [proj]; exact subset_insert _ _
  have inBase : foldMap m a ∈ insert t C := proj ▸ mem_image_of_mem _ ha
  rcases mem_insert.mp inBase with e | e
  · subst t
    exact no_split_involution hv ha hb nonzero order outside size cycle covered
  · have tin : t ∈ A.image (foldMap m) := by rw [proj]; exact mem_insert_self _ _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp tin
    exact no_split_cycle hv ha hb hu nonzero order outside e size cycle covered
end Research.Modulus
end

section
-- FormalReduction.Kept
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {x : ZMod N}

structure Stable (A C : Finset (ZMod N)) : Prop where
  valid : Valid A
  sub : C ⊆ A
  cycle : C.image (fun x => x+x) = C

theorem Stable.closed (h : Stable A C) (hx : x ∈ C) : x+x ∈ C :=
  h.cycle ▸ mem_image_of_mem (fun z => z+z) hx

theorem Stable.zero_sum (h : Stable A C) : C.val.sum = 0 := by
  have e := affine_cycle_sum (c := 0) (D := C) (by simpa using h.cycle)
  simpa only [smul_zero] using e

theorem Stable.payment (h : Stable A C) (hx : x ∈ C) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ y ∈ w, y ∈ C) ∧ w.card = k+1 ∧ w.sum = x ∧
      (k = 0 → w = {x}) ∧ (0 < k → ¬ w.Nodup) := by
  induction k generalizing x with
  | zero => exact ⟨{x},by simpa,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ C.image (fun z => z+z) by rwa [h.cycle])
    obtain ⟨w,inside,len,sum,one,many⟩ := ih hy
    refine ⟨y ::ₘ w,?_,by rw [Multiset.card_cons,len],by rw [Multiset.sum_cons,sum],by simp,?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact inside z hz
    · intro _ nd
      obtain ⟨absent,distinct⟩ := Multiset.nodup_cons.mp nd
      by_cases zero : k = 0
      · exact absent (by rw [one zero]; simp)
      · exact many (by omega) distinct

def kept (A C : Finset (ZMod N)) : Finset (Cube A) :=
  univ.filter (fun S => ¬ C ⊆ S.val)

def target (S : Cube A) : ZMod N := S.val.val.sum

variable {S T : Cube A}

theorem mem_kept : S ∈ kept A C ↔ ¬ C ⊆ S.val := by simp [kept]

theorem kept_down (hs : S ∈ kept A C) (less : T.val ⊆ S.val) : T ∈ kept A C :=
  mem_kept.mpr (fun sub => mem_kept.mp hs (sub.trans less))

theorem Stable.unique (h : Stable A C) (hs : S ∈ kept A C)
    {w : Multiset (ZMod N)} (inside : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ S.val.card) (sum : w.sum = target S) : w = S.val.val := by
  obtain ⟨z,hz,miss⟩ := not_subset.mp (mem_kept.mp hs)
  let k := S.val.card - w.card
  obtain ⟨v,pay,n,total,one,repeated⟩ := h.payment hz k
  let old := z ::ₘ S.val.val
  have nd : old.Nodup := Multiset.nodup_cons.mpr ⟨miss,S.val.nodup⟩
  have sub : old ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.sub hz
    · exact Deletion.subset S hx
  have support : ∀ x ∈ v+w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact h.sub (pay x hx)
    · exact inside x hx
  have eq := subword_eq_of_valid h.valid sub support
    (by rw [Multiset.card_add,n,Multiset.card_cons,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,sum,total,Multiset.sum_cons]; rfl)
  have zero : k = 0 := by
    by_contra! big
    have nd' : (v+w).Nodup := eq.symm ▸ nd
    exact repeated (by omega) (Multiset.nodup_add.mp nd').1
  rw [one zero,Multiset.singleton_add] at eq
  exact (Multiset.cons_inj_right z).mp eq

theorem Stable.inj (h : Stable A C) : Set.InjOn (target (A := A)) ↑(kept A C) := by
  intro S hs T ht eq
  apply Subtype.ext
  apply Finset.val_inj.mp
  rcases le_total S.val.card T.val.card with le | le
  · exact h.unique ht (fun _ hx => Deletion.subset S hx) le eq
  · exact (h.unique hs (fun _ hx => Deletion.subset T hx) le eq.symm).symm

theorem kept_count (sub : C ⊆ A) (large : 4 ≤ C.card) :
    15 * 2^A.card ≤ 16 * (kept A C).card := by
  let bad := (univ : Finset (Cube A)) \ kept A C
  have full (S : Cube A) (hs : S ∈ bad) : C ⊆ S.val := by
    exact not_not.mp (fun h => (mem_sdiff.mp hs).2 (mem_kept.mpr h))
  have small : bad.card ≤ (A \ C).powerset.card := by
    apply card_le_card_of_injOn (fun S => S.val \ C)
    · intro S _
      exact mem_powerset.mpr (sdiff_subset_sdiff (Deletion.subset S) (Subset.refl _))
    intro S hs T ht eq
    dsimp only at eq
    exact Subtype.ext (by
      rw [← sdiff_union_of_subset (full _ hs),← sdiff_union_of_subset (full _ ht),eq])
  rw [card_powerset] at small
  have b : 16 * bad.card ≤ 2^A.card := by
    rw [← card_sdiff_add_card_eq_card sub,pow_add,mul_comm (2^(A\C).card)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) large) small
  have partition := card_sdiff_add_card_eq_card (subset_univ (kept A C))
  rw [card_univ,Fintype.card_coe,card_powerset] at partition
  change bad.card + (kept A C).card = 2^A.card at partition
  omega

end Research.Modulus.Orbit
end

section
-- FormalReduction.Length
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {x b : ZMod N} {S : Cube A}

def AtLength (A : Finset (ZMod N)) (x : ZMod N) (k : ℕ) : Prop :=
  k = A.card ∨ ∃ w : Multiset (ZMod N),
    (∀ y ∈ w, y ∈ A) ∧ w.card = k ∧ w.sum = x

theorem at_cap (A : Finset (ZMod N)) (x : ZMod N) : ∃ k, AtLength A x k :=
  ⟨A.card,Or.inl rfl⟩

noncomputable def distance (A : Finset (ZMod N)) (x : ZMod N) : ℕ := by
  classical
  exact Nat.find (at_cap A x)

theorem distance_spec (A : Finset (ZMod N)) (x : ZMod N) : AtLength A x (distance A x) := by
  classical
  exact Nat.find_spec (at_cap A x)

theorem distance_le {k : ℕ} (h : AtLength A x k) : distance A x ≤ k := by
  classical
  exact Nat.find_min' (at_cap A x) h

theorem Stable.distance_eq (h : Stable A C) (hs : S ∈ kept A C) :
    distance A (target S) = S.val.card := by
  apply le_antisymm
  · exact distance_le (Or.inr ⟨S.val.val,fun _ hx => Deletion.subset S hx,rfl,rfl⟩)
  · rcases distance_spec A (target S) with e | ⟨w,inside,len,sum⟩
    · rw [e]
      exact card_le_card (Deletion.subset S)
    · by_contra! less
      have eq := h.unique hs inside (by omega) sum
      rw [eq,card_val] at len
      omega

theorem distance_double (hb : b ∈ A) (x : ZMod N) :
    distance A (x+(b+b)) ≤ distance A x + 2 := by
  rcases distance_spec A x with top | ⟨w,inside,len,sum⟩
  · have le : distance A (x+(b+b)) ≤ A.card := distance_le (Or.inl rfl)
    omega
  · apply distance_le
    right
    refine ⟨b ::ₘ b ::ₘ w,?_,by simp [len],?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      exact inside y hy
    · rw [Multiset.sum_cons,Multiset.sum_cons,sum]
      abel

noncomputable def increment (A : Finset (ZMod N)) (b x : ZMod N) : ℤ :=
  (distance A (x+(b+b)) : ℤ) - distance A x

theorem increment_le (hb : b ∈ A) (x : ZMod N) : increment A b x ≤ 2 := by
  have := distance_double hb x
  unfold increment
  omega

variable [NeZero N]

theorem increment_sum (A : Finset (ZMod N)) (b : ZMod N) : ∑ x, increment A b x = 0 := by
  unfold increment
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (b+b)) (fun x => (distance A x : ℤ)))

theorem partial_drift (hb : b ∈ A) (B : Finset (ZMod N)) :
    -2 * ((N : ℤ) - B.card) ≤ ∑ x ∈ B, increment A b x := by
  have full := sum_sdiff (f := increment A b) (subset_univ B)
  rw [increment_sum] at full
  have bound := sum_le_card_nsmul (univ \ B) (increment A b) 2
    (fun x _ => increment_le hb x)
  rw [nsmul_eq_mul,card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card] at bound
  have sub := card_le_card (subset_univ B)
  rw [card_univ,ZMod.card] at sub
  rw [Nat.cast_sub sub] at bound
  linarith

end Research.Modulus.Orbit
end

section
-- FormalReduction.Swaps
namespace Research.Modulus.Deletion
open Finset

variable {N : ℕ} {A E : Finset (ZMod N)}
    {f : Cube E → Cube E} {R S T U : Cube E} {i j k : ZMod N}

theorem difference (f : Cube E → Cube E) (S : Cube E) :
    (added f S).val.sum - (removed f S).val.sum =
      (f S).val.val.sum - S.val.val.sum := by
  have as_sum (F : Finset (ZMod N)) : F.val.sum = ∑ x ∈ F, x := by
    change F.val.sum = (F.val.map id).sum
    rw [Multiset.map_id]
  rw [as_sum,as_sum,as_sum,as_sum]
  exact sum_sdiff_sub_sum_sdiff

theorem Sends.added_other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hj : j ∈ (f S).val) : j ∈ added f S := mem_sdiff.mpr ⟨hj,h.other h' ne⟩

private theorem fixed_sum {M L : Finset (ZMod N)} (hi : i ∈ M) (out : i ∉ L)
    (sub : L ⊆ M) (cap : M.card ≤ L.card + 1) :
    M.val.sum = i + L.val.sum := by
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rwa [card_insert_of_notMem out])
  rw [← eq,insert_val_of_notMem out,Multiset.sum_cons]

theorem no_common_swap (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (L K : Finset (ZMod N))
    (il : i ∉ L) (jl : j ∉ L) (ik : i ∉ K) (jk : j ∉ K)
    (sl : L ⊆ removed f S) (tl : L ⊆ removed f T)
    (sk : K ⊆ added f S) (tk : K ⊆ added f T)
    (ps : p f S ≤ L.card + 1) (pt : p f T ≤ L.card + 1)
    (qs : (added f S).card ≤ K.card + 1) (qt : (added f T).card ≤ K.card + 1) : False := by
  rw [← difference,← difference,
    fixed_sum (h.added_other h' ne si) jk sk qs,fixed_sum h.deleted il sl ps,
    fixed_sum (h'.added_other h ne.symm tj) ik tk qt,fixed_sum h'.deleted jl tl pt] at same
  apply h.ne h' ne
  apply inj (outside h.mem) (outside h'.mem)
  change i+i = j+j
  linear_combination -same

theorem no_common_third (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (sk : k ∈ (f S).val) (tk : k ∈ (f T).val)
    (ps : p f S ≤ 1) (pt : p f T ≤ 1)
    (qs : (added f S).card ≤ 2) (qt : (added f T).card ≤ 2) : False := by
  apply no_common_swap inj outside h h' st same si tj ∅ {k}
    (by simp) (by simp) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (empty_subset _) (empty_subset _)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simpa) (by simpa) (by simpa) (by simpa)

end Research.Modulus.Deletion
end

section
-- FormalReduction.Returns
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b i j : ZMod N} {S T R : Cube A}
    {D : Finset (Cube A)} {f : Cube A → Cube A}

structure Returns (A C : Finset (ZMod N)) (b : ZMod N)
    (D : Finset (Cube A)) (f : Cube A → Cube A) : Prop extends Stable A C where
  label : b ∈ A
  absent : b+b ∉ A
  nonzero : b+b ≠ 0
  before : D ⊆ kept A C
  after : ∀ S ∈ D, f S ∈ kept A C
  step : ∀ S ∈ D, target (f S) = target S + (b+b)
  holes : (kept A C \ D).card + (kept A C).card ≤ N

theorem Stable.returns [NeZero N] (h : Stable A C)
    (label : b ∈ A) (absent : b+b ∉ A) (nz : b+b ≠ 0) :
    ∃ (D : Finset (Cube A)) (f : Cube A → Cube A), Returns A C b D f := by
  classical
  let K := kept A C
  let B := K.image target
  let shift (S : Cube A) := target S + (b+b)
  let D := K.filter fun S => shift S ∈ B
  have before : D ⊆ K := filter_subset _ _
  have ok : ∀ S ∈ D, ∃ T ∈ K, target T = shift S :=
    fun _ hs => mem_image.mp (mem_filter.mp hs).2
  have : Nonempty (Cube A) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  choose! f after step using ok
  refine ⟨D,f,h,label,absent,nz,before,after,step,?_⟩
  have count : (K \ D).card ≤ (univ \ B).card := by
    apply card_le_card_of_injOn shift
    · intro S hs
      obtain ⟨old,no⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (mem_filter.mpr ⟨old,e⟩)⟩
    · intro S hs T ht eq
      exact h.inj (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1 (add_right_cancel eq)
  have size : B.card = K.card := card_image_of_injOn h.inj
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,ZMod.card,size] at total
  exact (Nat.add_le_add_right count K.card).trans total.le

theorem Returns.delta (t : Returns A C b D f) (hs : S ∈ D) :
    (f S).val.val.sum - S.val.val.sum = b+b := by
  change target (f S) - target S = b+b
  rw [t.step S hs]
  abel

theorem Returns.gain_le (t : Returns A C b D f) (hs : S ∈ D) :
    gain f S ≤ 1 := by
  by_contra! h
  unfold gain at h
  let w := b ::ₘ b ::ₘ S.val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    simp only [w,Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact t.label
    · exact t.label
    · exact Deletion.subset S hx
  have eq := t.unique (t.after S hs) inside
    (by simp only [w,Multiset.card_cons,card_val]; omega)
    (by rw [t.step S hs]; unfold w target; rw [Multiset.sum_cons,Multiset.sum_cons]; abel)
  have nd : w.Nodup := eq.symm ▸ (f S).val.nodup
  simp [w] at nd

theorem Returns.pos (t : Returns A C b D f) (hs : S ∈ D) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  have le := t.gain_le hs
  have delta := (difference f S).trans (t.delta hs)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  by_cases zero : (added f S).card = 0
  · rw [card_eq_zero.mp zero,empty_val,Multiset.sum_zero] at delta
    exact t.nonzero delta.symm
  obtain ⟨x,e⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
  have mem : x ∈ A := Deletion.subset (f S)
    (mem_sdiff.mp (show x ∈ added f S by rw [e]; simp)).1
  have eq : x = b+b := by simpa [e] using delta
  exact t.absent (eq ▸ mem)

theorem Returns.receiver_kept (t : Returns A C b D f) (hs : S ∈ D)
    (h : Sends f R S i) : R ∈ kept A C := by
  apply kept_down (t.before hs)
  rw [h.source]
  exact subset_insert _ _

theorem Returns.receiver_higher (t : Returns A C b D f) (hs : S ∈ D)
    (hr : R ∈ D) (h : Sends f R S i) : gain f S < gain f R := by
  by_contra! le
  let w := i ::ₘ (f R).val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset (f R) hx
  have len : w.card ≤ (f S).val.card := by
    unfold gain at le
    rw [h.size] at le
    simp only [w,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = target (f S) := by
    rw [t.step S hs,show w.sum = i + target (f R) from Multiset.sum_cons ..,t.step R hr]
    unfold target
    rw [h.eq,Multiset.sum_cons]
    abel
  have eq := t.unique (t.after S hs) inside len sum
  exact h.absent (show i ∈ (f S).val.val by rw [← eq]; exact Multiset.mem_cons_self ..)

theorem Returns.sibling (t : Returns A C b D f)
    (hs : S ∈ D) (ht : T ∈ D) (h : Sends f R S i) (h' : Sends f R T j)
    (ne : S ≠ T) (same : gain f S = gain f T) : j ∈ (f S).val := by
  by_contra no
  let v := j ::ₘ (f S).val.val
  let w := i ::ₘ (f T).val.val
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨no,(f S).val.nodup⟩)).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h'.mem
    · exact Deletion.subset _ hx
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset _ hx
  have len : w.card = v.card := by
    unfold gain at same
    rw [h.size,h'.size] at same
    simp only [w,v,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = v.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons]
    change i + target (f T) = j + target (f S)
    rw [t.step T ht,t.step S hs]
    unfold target
    rw [h.eq,h'.eq,Multiset.sum_cons,Multiset.sum_cons]
    abel
  have eq := subword_eq_of_valid t.valid sub inside len sum
  have mem : i ∈ v := by rw [← eq]; exact Multiset.mem_cons_self ..
  exact h.absent ((Multiset.mem_cons.mp mem).resolve_left (h.ne h' ne))

theorem Returns.drift [NeZero N] (t : Returns A C b D f) :
    -2 * ((N : ℤ)-D.card) ≤ ∑ S ∈ D, gain f S := by
  have inj := t.inj.mono (show (↑D : Set (Cube A)) ⊆ ↑(kept A C) from fun _ hs => t.before hs)
  have le := partial_drift t.label (D.image target)
  rw [sum_image inj,card_image_of_injOn inj] at le
  apply le.trans
  apply le_of_eq
  apply sum_congr rfl
  intro S hs
  rw [increment,← t.step S hs,t.distance_eq (t.after _ hs),t.distance_eq (t.before hs)]
  rfl

end Research.Modulus.Orbit
end
