import Conjectures.ArxivProblems.UniqueModulus.FormalRowsGain
import Conjectures.ArxivProblems.UniqueModulus.FormalRowsNested
import Conjectures.ArxivProblems.UniqueModulus.FormalCentersBasic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalDomains.Mixed
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A : Finset (ZMod M)} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)} {v z : ZMod M} {i j k : ι}

def Shape (p q : ℕ) : Prop := (p = q+1 ∧ 1 ≤ q) ∨ p = q+2

def Small (P Q : ι → Finset (ZMod M)) (i : ι) : Prop :=
  (P i).card = 2 ∧ (Q i).card = 1

structure Mixed (A : Finset (ZMod M)) (s : Finset ι)
    (P Q : ι → Finset (ZMod M)) (v z : ZMod M) : Prop extends Rows A s P Q where
  cross : Crossing s P Q
  shape : ∀ i ∈ s, Shape (P i).card (Q i).card
  shifts : ∀ i ∈ s, Small P Q i → disp (P i) (Q i) = v ∨ disp (P i) (Q i) = z

theorem Mixed.negative_ne (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) {x y : ZMod M} (qi : Q i = {x}) (qj : Q j = {y}) : x ≠ y := by
  intro e
  have pos := h.cross.singleton hi hj ij qj
  exact disjoint_left.mp (h.disj i hi) pos (by simp [qi,e])

theorem Mixed.small_distinct (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  obtain ⟨u,qk⟩ := card_eq_one.mp sk.2
  have xy := h.negative_ne hi hj ij qi qj
  have xu := h.negative_ne hi hk ik qi qk
  have yu := h.negative_ne hj hk jk qj qk
  have xi := h.cross.singleton hj hi ij.symm qi
  have yj := h.cross.singleton hi hj ij qj
  have pi : P i = {y,u} := (eq_of_subset_of_card_le
    (insert_subset yj (singleton_subset_iff.mpr (h.cross.singleton hi hk ik qk)))
    (by rw [card_pair yu,si.1])).symm
  have pj : P j = {x,u} := (eq_of_subset_of_card_le
    (insert_subset xi (singleton_subset_iff.mpr (h.cross.singleton hj hk jk qk)))
    (by rw [card_pair xu,sj.1])).symm
  intro e
  rw [pi,pj,qi,qj] at e
  simp [disp,xu,yu] at e
  apply xy
  apply board.double _ (h.pos _ hj xi) _ (h.pos _ hi yj)
  linear_combination -e

theorem Mixed.no_third (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) : False := by
  have e₁ := h.small_distinct board hi hj hk ij ik jk si sj sk
  have e₂ := h.small_distinct board hi hk hj ik ij jk.symm si sk sj
  have e₃ := h.small_distinct board hj hk hi jk ij.symm ik.symm sj sk si
  have a := h.shifts i hi si
  have b := h.shifts j hj sj
  have c := h.shifts k hk sk
  grind

theorem Mixed.pins (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) (si : Small P Q i) (sj : Small P Q j) :
    ∃ X Y : Finset (ZMod M), X.card = 2 ∧ Y.card = 1 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  have xy := h.negative_ne hi hj ij qi qj
  have yj := h.cross.singleton hi hj ij qj
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yj,si.1])
  have pi : P i = {y,u} := by rw [← hu,insert_erase yj]
  refine ⟨{x,y},{u},card_pair xy,card_singleton _,?_⟩
  intro k hk ki kj
  have yp := h.cross.singleton hk hj kj qj
  refine ⟨insert_subset (h.cross.singleton hk hi ki qi) (singleton_subset_iff.mpr yp),
    singleton_subset_iff.mpr ?_⟩
  obtain ⟨a,ha,neg⟩ := h.cross i hi k hk ki.symm
  rw [pi,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (disjoint_left.mp (h.disj k hk) yp neg).elim
  · exact neg

theorem mixed_ratio {p q : ℕ} (h : Shape p q) (large : ¬ (p = 2 ∧ q = 1)) :
    ratio p q ≤ 5/16 := by
  unfold Shape at h
  by_cases b : 4 ≤ p+q
  · exact ratio_four_except b (by omega)
  have ep : p = 2 := by omega
  have eq : q = 0 := by omega
  norm_num [ep,eq,ratio,Nat.choose]

theorem Mixed.bound [NeZero M] (h : Mixed A s P Q v z) (board : Board A) :
    total s P Q ≤ 5/16 := by
  classical
  by_cases first : ∃ i ∈ s, Small P Q i
  · obtain ⟨i,hi,si⟩ := first
    have sub := erase_subset i s
    unfold total
    rw [← add_sum_erase s _ hi,si.1,si.2]
    by_cases second : ∃ j ∈ s.erase i, Small P Q j
    · obtain ⟨j,hj,sj⟩ := second
      have ne := (mem_erase.mp hj).1.symm
      obtain ⟨X,Y,x,y,pin⟩ := h.pins hi (sub hj) ne si sj
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have pins (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pin k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have hp (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).1
      have hq (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).2
      have d (k) (hk : k ∈ (s.erase i).erase j) := h.disj k (ss hk)
      have bound := ((h.cross.mono ss).pin d hp hq).support_one
        (fun k hk => (d k hk).mono sdiff_subset sdiff_subset) (by
          intro k hk
          have no := h.no_third board hi (sub hj) (ss hk) ne
            (mem_erase.mp (rest hk)).1.symm (mem_erase.mp hk).1.symm si sj
          unfold Small at no
          have p := card_le_card (hp k hk)
          have q := card_le_card (hq k hk)
          rw [card_sdiff_of_subset (hp k hk),card_sdiff_of_subset (hq k hk)]
          by_contra! low
          exact no ⟨by omega,by omega⟩)
      rw [← add_sum_erase _ _ hj,sj.1,sj.2,sum_mass_strip hp hq,x,y]
      unfold total at bound
      rw [show mass 2 1 = 1/8 by norm_num [mass]]
      linarith
    have pin (j) (hj : j ∈ s.erase i) :=
      h.cross.forced (sub hj) hi (mem_erase.mp hj).1 si.2
    have d (j) (hj : j ∈ s.erase i) := h.disj j (sub hj)
    have bound := ((h.cross.mono sub).pin_pos d pin).support_three
      (fun j hj => (d j hj).mono_left sdiff_subset) (by
        intro j hj
        have no : ¬ Small P Q j := fun sm => second ⟨j,hj,sm⟩
        have shape := h.shape j (sub hj)
        have pos : 0 < (Q j).card := card_pos.mpr (by
          obtain ⟨x,_,hx⟩ := h.cross i hi j (sub hj) (mem_erase.mp hj).1.symm
          exact ⟨x,hx⟩)
        unfold Small at no
        unfold Shape at shape
        rw [card_sdiff_of_subset (pin j hj),si.2]
        omega)
    rw [sum_mass_strip pin (Y := ∅) (fun _ _ => empty_subset _),si.2,card_empty]
    simp only [sdiff_empty]
    unfold total at bound
    rw [show mass 2 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
    linarith
  exact mass_bound h.disj h.cross (by norm_num)
    (fun i hi => mixed_ratio (h.shape i hi) (fun small => first ⟨i,hi,small⟩))

end
end FormalDomains
end

section
-- FormalDomains.Masks
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

def density (A : Finset (ZMod M)) (X : Finset ι) : ℚ := X.card / (2:ℚ)^A.card

abbrev Rule (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def pos (B : Finset (ZMod M)) (r : Rule M) := r.1 \ B
def neg (B : Finset (ZMod M)) (r : Rule M) := r.2 \ B

structure Masks (A : Finset (ZMod M)) (X : Finset ι) (z : ZMod M) where
  left : ι → Finset (ZMod M)
  right : ι → Finset (ZMod M)
  first : ∀ i ∈ X, left i ⊆ A
  second : ∀ i ∈ X, right i ⊆ A
  length : ∀ i ∈ X, (left i).card = (right i).card
  sum : ∀ i ∈ X, disp (left i) (right i) = z
  unique : Set.InjOn left ↑X

namespace Masks

def signs (h : Masks A X z) (i : ι) : Rule M :=
  (h.left i \ h.right i,h.right i \ h.left i)

def rows (h : Masks A X z) := X.image h.signs

def Frozen (h : Masks A X z) (B : Finset (ZMod M)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ x ∈ B,
    (x ∈ h.left i ↔ x ∈ h.left j) ∨ (x ∈ h.right i ↔ x ∈ h.right j)

theorem signs_mem (h : Masks A X z) {i : ι} (hi : i ∈ X) :
    h.signs i ∈ h.rows := mem_image_of_mem _ hi

theorem fixed (h : Masks A X z) : Fixed A h.rows Prod.fst Prod.snd z := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.first i hi)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.second i hi)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  · exact fun _ _ _ _ e f => Prod.ext e f
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    apply Eq.trans _ (h.sum i hi)
    simp only [signs,disp,val_sum_id]
    exact sum_sdiff_sub_sum_sdiff

theorem balanced (h : Masks A X z) (r) (hr : r ∈ h.rows) : r.1.card = r.2.card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have a := card_sdiff_add_card_inter (h.left i) (h.right i)
  have b := card_sdiff_add_card_inter (h.right i) (h.left i)
  rw [inter_comm,h.length i hi] at a
  unfold signs
  dsimp only
  omega

theorem crossing (h : Masks A X z) (board : Board A) :
    Crossing h.rows Prod.fst Prod.snd :=
  h.fixed.crossing_of_balanced board.valid h.balanced

theorem residual_cross (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Crossing h.rows (pos B) (neg B) := by
  apply (h.crossing board).strip
  intro r hr t ht x hp hn xb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨li,ri⟩ := mem_sdiff.mp hp
  obtain ⟨rj,lj⟩ := mem_sdiff.mp hn
  rcases freeze i hi j hj x xb with a | b
  · exact lj (a.mp li)
  · exact ri (b.mpr rj)

theorem residual_rows (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Rows A h.rows (pos B) (neg B) :=
  h.fixed.toRows.trim_of_crossing (C := B) (h.residual_cross board freeze)

theorem residual_disj (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    Disjoint (pos B r) (neg B r) := (h.fixed.disj r hr).mono sdiff_subset sdiff_subset

theorem recover (h : Masks A X z) (freeze : h.Frozen B) {i j : ι}
    (hi : i ∈ X) (hj : j ∈ X) (same : h.signs i = h.signs j)
    (free : h.left i \ B = h.left j \ B) : i = j := by
  apply h.unique hi hj
  ext x
  by_cases xb : x ∈ B
  · rcases freeze i hi j hj x xb with eq | eq
    · exact eq
    have e : x ∈ h.left i \ h.right i ↔ x ∈ h.left j \ h.right j :=
      Finset.ext_iff.mp (congrArg Prod.fst same) x
    have d : x ∈ h.right i \ h.left i ↔ x ∈ h.right j \ h.left j :=
      Finset.ext_iff.mp (congrArg Prod.snd same) x
    rw [mem_sdiff,mem_sdiff] at e d
    tauto
  have e := Finset.ext_iff.mp free x
  simpa [xb] using e

def fibers (_h : Masks A X z) (B : Finset (ZMod M)) (r : Rule M) :=
  (A \ B).powerset.filter fun T => Matches (A \ B) T (pos B r) (neg B r)

theorem tags (h : Masks A X z) (freeze : h.Frozen B) :
    X.card ≤ (h.rows.sigma (h.fibers B)).card := by
  apply card_le_card_of_injOn (fun i => ⟨h.signs i,h.left i \ B⟩)
  · intro i hi
    refine mem_sigma.mpr ⟨h.signs_mem hi,mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (h.first i hi) (Subset.refl _)),?_,?_⟩⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,b⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
  · intro i hi j hj e
    have a : h.signs i = h.signs j := congrArg Sigma.fst e
    have b : h.left i \ B = h.left j \ B :=
      congrArg (fun p : Σ _ : Rule M, Finset (ZMod M) => p.2) e
    exact h.recover freeze hi hj a b

theorem fiber_card (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    ((h.fibers B r).card : ℚ) = 2^(A \ B).card * mass (pos B r).card (neg B r).card := by
  have dis := h.residual_disj B r hr
  have fp : pos B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.pos r hr) (Subset.refl _)
  have fq : neg B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.neg r hr) (Subset.refl _)
  have eq := match_mass dis (A \ B)
  rw [sdiff_eq_empty_iff_subset.mpr fp,sdiff_eq_empty_iff_subset.mpr fq,
    card_empty,show mass 0 0 = 1 by norm_num [mass],mul_one] at eq
  rw [fibers,match_count dis,Nat.cast_pow,Nat.cast_ofNat]
  exact eq

theorem count (h : Masks A X z) (sub : B ⊆ A) (freeze : h.Frozen B) :
    2^B.card * density A X ≤ total h.rows (pos B) (neg B) := by
  have bound : (X.card : ℚ) ≤ (h.rows.sigma (h.fibers B)).card := by
    exact_mod_cast h.tags freeze
  rw [card_sigma,Nat.cast_sum] at bound
  have all : (X.card : ℚ) ≤ 2^(A \ B).card * total h.rows (pos B) (neg B) := by
    rw [total,mul_sum]
    exact bound.trans (sum_le_sum (fun r hr => (h.fiber_card B r hr).le))
  rw [density,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left all (show (0:ℚ) ≤ 2^B.card by positivity)
  rw [← mul_assoc,← pow_add,add_comm B.card,card_sdiff_add_card_eq_card sub,mul_comm (2^A.card : ℚ)] at scaled
  exact scaled

end Masks
end
end FormalDomains
end

section
-- FormalDomains.Parity
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

abbrev Grid (M : ℕ) := ZMod M × ZMod 2

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

def sig (S : Finset (ZMod M)) : Grid M := (S.val.sum,S.card)
def unitTag (a : ZMod M) : Grid M := (a,1)
def point (a : ZMod M) (S : Finset (ZMod M)) : Grid M := sig S - unitTag a
def reflect (A : Finset (ZMod M)) (x : Grid M) : Grid M := sig A - x
def reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) := X.image (reflect A)
def cube (A : Finset (ZMod M)) := A.powerset.image sig

theorem sig_complement (sub : S ⊆ A) : sig (A \ S) = sig A - sig S := by
  apply eq_sub_iff_add_eq.mpr
  apply Prod.ext
  · simp only [Prod.fst_add,sig,sum_val]
    exact sum_sdiff sub
  · simp only [Prod.snd_add,sig,← Nat.cast_add,card_sdiff_add_card_eq_card sub]

theorem sig_insert {a : ZMod M} (h : a ∉ S) : sig (insert a S) = unitTag a + sig S := by
  simp [sig,unitTag,insert_val_of_notMem h,card_insert_of_notMem h,add_comm]

@[simp] theorem reflect_reflect (A : Finset (ZMod M)) (x : Grid M) :
    reflect A (reflect A x) = x := sub_sub_cancel ..

theorem mem_reflSet {X : Finset (Grid M)} : x ∈ reflSet A X ↔ reflect A x ∈ X := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [reflect_reflect]
  · intro hx
    exact mem_image.mpr ⟨_,hx,reflect_reflect ..⟩

@[simp] theorem density_reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) :
    density A (reflSet A X) = density A X := by
  rw [density,density,reflSet,card_image_of_injective]
  exact Function.LeftInverse.injective (reflect_reflect A)

theorem padded (valid : Valid A) (zero : 0 ∈ A) (sub : S ⊆ A)
    (hw : Supported A w) (le : w.card ≤ S.card) (e : w.sum = S.val.sum) :
    w.Nodup ∧ S.card ≤ w.card + 1 := by
  let k := S.card - w.card
  have rep : Supported A (Multiset.replicate k 0) := by
    intro x hx
    rwa [Multiset.eq_of_mem_replicate hx]
  have eq := subword_eq_of_valid valid (val_le_iff.mpr sub) (hw.add rep)
    (by rw [Multiset.card_add,Multiset.card_replicate,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,e])
  have nd := S.nodup
  rw [← eq,Multiset.nodup_add] at nd
  refine ⟨nd.1,?_⟩
  have sk := nd.2.1
  have : k ≤ 1 := by
    match k with
    | 0 | 1 => omega
    | l+2 => simp [Multiset.replicate_succ] at sk
  unfold k at this
  omega

theorem sig_injective (valid : Valid A) (zero : 0 ∈ A)
    (hs : S ⊆ A) (ht : T ⊆ A) (e : sig S = sig T) : S = T := by
  have se : S.val.sum = T.val.sum := congrArg Prod.fst e
  have par := (ZMod.natCast_eq_natCast_iff' S.card T.card 2).mp (congrArg Prod.snd e)
  have length : S.card = T.card := by
    rcases le_total S.card T.card with le | le
    · have h := (padded valid zero ht (Supported.of_sub hs) le se).2
      rw [card_val] at h; omega
    · have h := (padded valid zero hs (Supported.of_sub ht) le se.symm).2
      rw [card_val] at h; omega
  exact same_subset (unique_of_valid valid) hs ht (Prod.ext se length)

theorem cube_card (valid : Valid A) (zero : 0 ∈ A) : (cube A).card = 2^A.card := by
  rw [cube,card_image_of_injOn,card_powerset]
  exact fun _ hs _ ht => sig_injective valid zero (mem_powerset.mp hs) (mem_powerset.mp ht)

section
variable [NeZero M]
def exterior (A : Finset (ZMod M)) := (univ : Finset (Grid M)) \ cube A

theorem exterior_small (valid : Valid A) (zero : 0 ∈ A) (short : M < 2^A.card) :
    density A (exterior A) < 1 := by
  have card : (exterior A).card < 2^A.card := by
    rw [exterior,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_prod,ZMod.card,ZMod.card,cube_card valid zero]
    omega
  rw [density,div_lt_one (by positivity)]
  exact_mod_cast card
end

def Repeated (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = x.1 ∧ w.card = m ∧ (m : ZMod 2) = x.2 ∧ ¬ w.Nodup

structure Frame (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop where
  at_point : Repeated A x m
  partner : ∃ k, m+k = A.card+2 ∧ Repeated A (reflect A x) k

namespace Frame

theorem other (h : Frame A x m) (e : m+n = A.card+2) :
    Frame A (reflect A x) n := by
  obtain ⟨k,ek,hk⟩ := h.partner
  have : k = n := by omega
  subst k
  exact ⟨hk,m,by omega,by rw [reflect_reflect]; exact h.at_point⟩

theorem shortest (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A)
    (hw : Supported A w) (e : w.sum = x.1) (p : (w.card : ZMod 2) = x.2) :
    m ≤ w.card := by
  obtain ⟨_,_,_,_,par,_⟩ := h.at_point
  obtain ⟨k,hk,v,hv,sv,cv,_,dup⟩ := h.partner
  have hp := (ZMod.natCast_eq_natCast_iff' w.card m 2).mp (p.trans par.symm)
  by_contra! less
  have l : (w+v).card ≤ A.card := by rw [Multiset.card_add]; omega
  have sum : (w+v).sum = A.val.sum := by
    rw [Multiset.sum_add,e,sv]
    change x.1 + (A.val.sum - x.1) = _
    abel
  have nd := (padded valid zero (Subset.refl _) (hw.add hv) l sum).1
  exact dup (Multiset.nodup_add.mp nd).2.1

theorem unique (h : Frame A x m) (g : Frame A x n) (valid : Valid A) (zero : 0 ∈ A) : m = n := by
  obtain ⟨w,hw,sw,rfl,pw,_⟩ := h.at_point
  obtain ⟨v,hv,sv,rfl,pv,_⟩ := g.at_point
  exact le_antisymm (h.shortest valid zero hv sv pv) (g.shortest valid zero hw sw pw)

theorem outside [NeZero M] (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A) :
    x ∈ exterior A := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  have sub := mem_powerset.mp hs
  have l := h.shortest valid zero (Supported.of_sub sub) rfl rfl
  obtain ⟨w,hw,sw,rfl,_,dup⟩ := h.at_point
  exact dup (padded valid zero sub hw l sw).1

end Frame
end
end FormalDomains
end

section
-- FormalDomains.Source
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A C D : Finset (ZMod M)} {w : ZMod M} {x : Grid M}

structure Active (A : Finset (ZMod M)) (w : ZMod M) : Prop where
  board : Board A
  shared : 0 ∈ domain A (-w)
  degree : 3 ≤ (domain A (-w)).card

def triple (w : ZMod M) := w+w+w
def extra (A : Finset (ZMod M)) (w : ZMod M) := (outputs A (-w)).erase w
def source (A : Finset (ZMod M)) (w : ZMod M) :=
  (A.erase w).powerset \ (A.erase w \ extra A w).powerset
def H (A : Finset (ZMod M)) (w : ZMod M) := (source A w).image (point w)
def Hstar (A : Finset (ZMod M)) (w : ZMod M) := reflSet A (H A w)

theorem mem_source : C ∈ source A w ↔ C ⊆ A ∧ w ∉ C ∧ ∃ x ∈ C, x ∈ extra A w := by
  rw [source,mem_sdiff,mem_powerset,mem_powerset,subset_erase]
  constructor
  · rintro ⟨⟨sub,miss⟩,ne⟩
    refine ⟨sub,miss,?_⟩
    by_contra! h
    exact ne fun x hx => mem_sdiff.mpr ⟨subset_erase.mpr ⟨sub,miss⟩ hx,h x hx⟩
  · rintro ⟨sub,miss,x,hx,he⟩
    exact ⟨⟨sub,miss⟩,fun h => (mem_sdiff.mp (h hx)).2 he⟩

theorem mem_H : x ∈ H A w ↔ ∃ C ∈ source A w, point w C = x := mem_image
theorem mem_Hstar : x ∈ Hstar A w ↔ reflect A x ∈ H A w := mem_reflSet

theorem reflected_point (sub : C ⊆ A) (w : ZMod M) :
    reflect A (point w C) = sig (A \ C) + unitTag w := by
  rw [reflect,point,sig_complement sub]; abel

namespace Active

theorem zero (h : Active A w) : 0 ∈ A := (mem_domain.mp h.shared).1

theorem output (h : Active A w) : w ∈ outputs A (-w) :=
  mem_image.mpr ⟨_,h.shared,by simp [step]⟩

theorem label (h : Active A w) : w ∈ A := outputs_sub A _ h.output

theorem ne_zero (h : Active A w) : w ≠ 0 := by
  intro e
  have neq := center_outside h.board ((by decide : 2 ≤ 3).trans h.degree)
  exact neq (by rw [e,neg_zero]; exact h.zero)

theorem triple_ne (h : Active A w) : triple w ≠ w := by
  intro e
  apply h.ne_zero
  apply h.board.double _ h.label _ h.zero
  unfold triple at e
  linear_combination e

theorem extra_triple (h : Active A w) (t : triple w ∈ A) : triple w ∈ extra A w := by
  have eq : step (-w) w = triple w := by simp [step,triple]
  exact mem_erase.mpr ⟨h.triple_ne,mem_image.mpr
    ⟨w,mem_domain.mpr ⟨h.label,eq.symm ▸ t⟩,eq⟩⟩

theorem frame (h : Active A w) (hc : C ∈ source A w) :
    Frame A (point w C) (C.card+1) := by
  obtain ⟨sub,miss,u,hu,ho⟩ := mem_source.mp hc
  obtain ⟨v,hv,len,sum,_,dup⟩ := split_outputs (Supported.of_sub sub)
    (singleton_subset_iff.mpr (mem_erase.mp ho).2) (val_le_iff.mpr (singleton_subset_iff.mpr hu))
  have hl := card_sdiff_add_card_eq_card sub
  constructor
  · refine ⟨v,hv,?_,?_,?_,dup (singleton_nonempty _)⟩
    · simpa [point,sig,unitTag,sub_eq_add_neg] using sum
    · simpa using len
    · change ((C.card+1 : ℕ) : ZMod 2) = (C.card : ZMod 2) - 1
      rw [Nat.cast_add,Nat.cast_one,sub_eq_add_neg,show -(1:ZMod 2) = 1 by decide]
  · refine ⟨(A\C).card+1,by omega,w ::ₘ (A\C).val,
      (Supported.of_sub (sdiff_subset (s:=A) (t:=C))).cons h.label,?_,
      by rw [Multiset.card_cons,card_val],?_,?_⟩
    · rw [reflected_point sub]
      simp [sig,unitTag,add_comm]
    · rw [reflected_point sub]
      simp [sig,unitTag]
    · intro nd
      exact (Multiset.nodup_cons.mp nd).1 (mem_sdiff.mpr ⟨h.label,miss⟩)

theorem point_inj (h : Active A w) (hc : C ∈ source A w) (hd : D ∈ source A w)
    (eq : point w C = point w D) : C = D :=
  sig_injective h.board.valid h.zero (mem_source.mp hc).1 (mem_source.mp hd).1
    (sub_left_inj.mp eq)

theorem mass_lower (h : Active A w) {k : ℕ} (big : k+1 ≤ (domain A (-w)).card) :
    2^(k+1) * density A (H A w) + 1 ≥ (2:ℚ)^k := by
  have sub : extra A w ⊆ A.erase w := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,outputs_sub _ _ mem⟩
  have gg : (extra A w).card + 1 = (domain A (-w)).card := by
    rw [← outputs_card h.board]
    exact card_erase_add_one h.output
  have n := card_erase_add_one h.label
  have size := card_sdiff_add_card_eq_card sub
  have formula : (H A w).card + 2^(A.erase w \ extra A w).card = 2^(A.erase w).card := by
    have e := card_sdiff_add_card_eq_card
      (powerset_mono.mpr (sdiff_subset (s:=A.erase w) (t:=extra A w)))
    rw [card_powerset,card_powerset] at e
    rw [H,card_image_of_injOn]
    · exact e
    · exact fun _ hc _ hd => h.point_inj hc hd
  have small : 2^(k+1) * 2^(A.erase w \ extra A w).card ≤ 2^A.card := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have scales : 2^(k+1) * 2^(A.erase w).card = 2^k * 2^A.card := by
    rw [← pow_add,← pow_add,show k+1+(A.erase w).card = k+A.card by omega]
  rw [← formula,mul_add] at scales
  rw [density,← mul_div_assoc,ge_iff_le,← sub_le_iff_le_add,le_div_iff₀ (by positivity),
    sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast (show 2^k * 2^A.card ≤ 2^(k+1) * (H A w).card + 2^A.card by omega)

theorem three (h : Active A w) : 3/8 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=2) h.degree
  norm_num at e
  linarith

theorem four (h : Active A w) (big : 4 ≤ (domain A (-w)).card) :
    7/16 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=3) big
  norm_num at e
  linarith

theorem exterior_H [NeZero M] (h : Active A w) : H A w ⊆ exterior A := by
  intro x hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hx
  exact (h.frame hc).outside h.board.valid h.zero

theorem exterior_Hstar [NeZero M] (h : Active A w) : Hstar A w ⊆ exterior A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hy
  have cp := card_sdiff_add_card_eq_card (mem_source.mp hc).1
  exact ((h.frame hc).other (n:=(A\C).card+1) (by omega)).outside h.board.valid h.zero

theorem triple_star (h : Active A w) (hc : C ∈ source A w) (hit : triple w ∈ C) :
    point w C ∈ Hstar A w := by
  obtain ⟨sub,miss,_⟩ := mem_source.mp hc
  let D := insert w (C.erase (triple w))
  have ds : D ⊆ A := insert_subset h.label ((erase_subset _ _).trans sub)
  have td : triple w ∉ D := by simp [D,h.triple_ne]
  have decent : A \ D ∈ source A w := mem_source.mpr
    ⟨sdiff_subset,fun e => (mem_sdiff.mp e).2 (mem_insert_self ..),
      triple w,mem_sdiff.mpr ⟨sub hit,td⟩,h.extra_triple (sub hit)⟩
  refine mem_Hstar.mpr (mem_H.mpr ⟨_,decent,?_⟩)
  have eq : sig C = unitTag (triple w) + sig (C.erase (triple w)) := by
    rw [← sig_insert (notMem_erase _ _),insert_erase hit]
  have eq' : sig D = unitTag w + sig (C.erase (triple w)) :=
    sig_insert (fun e => miss (mem_erase.mp e).2)
  have scale : unitTag (triple w) = unitTag w + unitTag w + unitTag w := by
    apply Prod.ext
    · rfl
    · exact (show (1:ZMod 2) = 1+1+1 by decide)
  rw [reflect,point,point,sig_complement ds,eq,eq',scale]
  abel

end Active
end
end FormalDomains
end

section
-- FormalDomains.Pair
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C : Finset (ZMod M)} {v z w : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem distinct_repeat {u t : Multiset (ZMod M)} (valid : Valid A)
    (hu : Supported A u) (ht : Supported A t) (len : u.card = t.card)
    (sum : u.sum = t.sum) (ne : u ≠ t) : ¬u.Nodup ∧ ¬t.Nodup := by
  constructor
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr hu)
      ht len.symm sum.symm).symm
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr ht) hu len sum)

theorem displaced_positive {P Q : Finset (ZMod M)}
    (h : disp P Q = z) (ne : z ≠ 0) : 1 ≤ P.card + Q.card := by
  by_contra! e
  have p := card_eq_zero.mp (show P.card = 0 by omega)
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  exact ne (by rw [← h,p,q]; simp [disp])

theorem gain_negative {P Q : Finset (ZMod M)} (sub : P ⊆ A)
    (h : disp P Q = z) (miss : z ∉ A) (gain : P.card = Q.card+1) : 1 ≤ Q.card := by
  by_contra! e
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show P.card = 1 by omega)
  apply miss
  rw [← h,hx,q]
  simpa [disp] using (sub (show x ∈ P by simp [hx]))

theorem Masks.half [NeZero M] (h : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : h.Frozen B)
    (big : ∀ r ∈ h.rows, 1 ≤ (pos B r).card + (neg B r).card) :
    2^B.card * density A X ≤ 1/2 :=
  (h.count sub freeze).trans ((h.residual_cross board freeze).support_one
    (h.residual_disj B) big)

def read (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  if hx : x ∈ H A w then (mem_H.mp hx).choose else ∅

def dualRead (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  A \ read A w (reflect A x)

theorem read_spec (hx : x ∈ H A w) :
    read A w x ∈ source A w ∧ point w (read A w x) = x := by
  rw [read,dite_eq_left hx]
  exact (mem_H.mp hx).choose_spec

theorem read_sub (hx : x ∈ H A w) : read A w x ⊆ A :=
  (mem_source.mp (read_spec hx).1).1

theorem read_miss (hx : x ∈ H A w) : w ∉ read A w x :=
  (mem_source.mp (read_spec hx).1).2.1

theorem dual_hit (hx : x ∈ Hstar A w) (h : Active A w) : w ∈ dualRead A w x :=
  mem_sdiff.mpr ⟨h.label,read_miss (mem_Hstar.mp hx)⟩

theorem read_frame (hx : x ∈ H A w) (h : Active A w) :
    Frame A x ((read A w x).card+1) := by
  have f := h.frame (read_spec hx).1
  rwa [(read_spec hx).2] at f

theorem read_sig (hx : x ∈ H A w) : sig (read A w x) = x + unitTag w :=
  sub_eq_iff_eq_add.mp (read_spec hx).2

theorem dual_sig (hx : x ∈ Hstar A w) : sig (dualRead A w x) = x - unitTag w := by
  have hr := mem_Hstar.mp hx
  rw [dualRead,sig_complement (read_sub hr),read_sig hr,reflect]
  abel

theorem dual_frame (hx : x ∈ Hstar A w) (h : Active A w) :
    Frame A x ((dualRead A w x).card+1) := by
  have hr := mem_Hstar.mp hx
  have l := card_sdiff_add_card_eq_card (read_sub hr)
  have f := (read_frame hr h).other (n:=(dualRead A w x).card+1)
    (by unfold dualRead; omega)
  rwa [reflect_reflect] at f

theorem read_unique (sub : X ⊆ H A w) : Set.InjOn (read A w) ↑X := by
  intro i hi j hj e
  exact (read_spec (sub hi)).2.symm.trans
    ((congrArg (point w) e).trans (read_spec (sub hj)).2)

theorem next_miss (h : Active A w) (hx : x ∈ H A w) (miss : x ∉ Hstar A w) :
    triple w ∉ read A w x := by
  intro hit
  have t := h.triple_star (read_spec hx).1 hit
  exact miss ((read_spec hx).2 ▸ t)

def J (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ H A z
def K (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ Hstar A z
def L (A : Finset (ZMod M)) (v : ZMod M) := K A v v

def direct (a : Active A v) (b : Active A z) (sub : X ⊆ J A v z) :
    Masks A X (v-z) where
  left := read A v
  right := read A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ hx := read_sub (mem_inter.mp (sub hx)).2
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (read_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (read_sig j)
    simp only [sig,Prod.fst_add,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

def reverse (a : Active A v) (b : Active A z) (sub : X ⊆ K A v z) :
    Masks A X (v+z) where
  left := read A v
  right := dualRead A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ _ := sdiff_subset
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (dual_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (dual_sig j)
    simp only [sig,Prod.fst_add,Prod.fst_sub,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

structure Pair (A : Finset (ZMod M)) (v z : ZMod M) : Prop where
  a : Active A v
  b : Active A z
  ne : v ≠ z

namespace Pair

theorem swap (h : Pair A v z) : Pair A z v := ⟨h.b,h.a,h.ne.symm⟩

theorem both (h : Pair A v z) : ({v,z} : Finset (ZMod M)) ⊆ A :=
  insert_subset h.a.label (singleton_subset_iff.mpr h.b.label)

theorem sum_ne (h : Pair A v z) : v + z ≠ 0 := by
  intro e
  have d : v - 0 = 0 - z := by linear_combination e
  exact h.a.ne_zero
    (h.a.board.difference h.a.label h.a.zero h.a.zero h.b.label
      h.a.ne_zero h.b.ne_zero.symm d).1

theorem double_ne (h : Pair A v z) : v+v-(z+z) ≠ 0 :=
  fun eq => h.ne (h.a.board.double _ h.a.label _ h.b.label (sub_eq_zero.mp eq))

end Pair
end
end FormalDomains
end

section
-- FormalDomains.Direct
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B P Q : Finset (ZMod M)} {v z t : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem Masks.trim_rule (m : Masks A X v) {r : Rule M} (hr : r ∈ m.rows)
    (hp : r.1 ∩ B = P) (hq : r.2 ∩ B = Q) :
    (pos B r).card + P.card = (neg B r).card + Q.card ∧
    disp (pos B r) (neg B r) = v - disp P Q := by
  subst P Q
  constructor
  · rw [pos,neg,card_sdiff_add_card_inter,card_sdiff_add_card_inter]
    exact m.balanced r hr
  · have eq := disp_strip (inter_subset_left (s₁:=r.1) (s₂:=B))
      (inter_subset_left (s₁:=r.2) (s₂:=B))
    rw [sdiff_inter_self_left,sdiff_inter_self_left,m.fixed.shift r hr] at eq
    exact eq

theorem Masks.half_extra [NeZero M] (m : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : m.Frozen B) (ha : t ∈ A) (hb : t ∉ B)
    (miss : ∀ i ∈ X, t ∉ m.left i) (big : ∀ r ∈ m.rows, 1 ≤ (pos B r).card) :
    2^(B.card+1) * density A X ≤ 1/2 := by
  rw [← card_insert_of_notMem hb]
  apply m.half board (insert_subset ha sub)
  · intro i hi j hj u hu
    rcases mem_insert.mp hu with rfl | e
    · exact Or.inl (iff_of_false (miss i hi) (miss j hj))
    · exact freeze i hi j hj u e
  · intro r hr
    have l := big r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have eq : pos (insert t B) (m.signs i) = pos B (m.signs i) := by
      ext u
      rw [pos,pos,mem_sdiff,mem_sdiff,mem_insert]
      constructor
      · exact fun ⟨p,q⟩ => ⟨p,fun e => q (Or.inr e)⟩
      · rintro ⟨p,q⟩
        refine ⟨p,?_⟩
        rintro (rfl | e)
        · exact miss i hi (mem_sdiff.mp p).1
        · exact q e
    rw [eq]
    omega

namespace Pair

theorem direct_hits (h : Pair A v z) (hx : x ∈ J A v z) :
    z ∈ read A v x ∧ v ∈ read A z x := by
  obtain ⟨i,j⟩ := mem_inter.mp hx
  have len := (direct h.a h.b (Subset.refl (J A v z))).length x hx
  have sum := (direct h.a h.b (Subset.refl (J A v z))).sum x hx
  change (read A v x).card = (read A z x).card at len
  change (read A v x).val.sum - (read A z x).val.sum = v-z at sum
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (read_sub i)).cons h.b.label)
    ((Supported.of_sub (read_sub j)).cons h.a.label)
    (by rw [Multiset.card_cons,Multiset.card_cons,card_val,card_val,len])
    (by rw [Multiset.sum_cons,Multiset.sum_cons]; linear_combination sum)
    (by
      intro eq
      have mem : v ∈ z ::ₘ (read A v x).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact read_miss i ((Multiset.mem_cons.mp mem).resolve_left h.ne))
  exact ⟨of_not_not fun miss => dup.1 (Multiset.nodup_cons.mpr ⟨miss,(read A v x).nodup⟩),
    of_not_not fun miss => dup.2 (Multiset.nodup_cons.mpr ⟨miss,(read A z x).nodup⟩)⟩

theorem direct_frozen (h : Pair A v z) (sub : X ⊆ J A v z) :
    (direct h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · have : u = z := mem_singleton.mp e
    subst u
    exact Or.inl (iff_of_true (h.direct_hits (sub hi)).1 (h.direct_hits (sub hj)).1)

theorem direct_pins (h : Pair A v z) (sub : X ⊆ J A v z)
    (r : Rule M) (hr : r ∈ (direct h.a h.b sub).rows) :
    r.1 ∩ {v,z} = {z} ∧ r.2 ∩ {v,z} = {v} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  obtain ⟨p,q⟩ := h.direct_hits (sub hi)
  change (read A v i \ read A z i) ∩ {v,z} = {z} ∧
    (read A z i \ read A v i) ∩ {v,z} = {v}
  constructor
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,rfl | e⟩
      · exact (read_miss s a).elim
      · exact e
    · rintro rfl
      exact ⟨⟨p,read_miss t⟩,Or.inr rfl⟩
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,e | rfl⟩
      · exact e
      · exact (read_miss t a).elim
    · rintro rfl
      exact ⟨⟨q,read_miss s⟩,Or.inl rfl⟩

theorem direct_fixed (h : Pair A v z) (sub : X ⊆ J A v z) :
    Fixed A (direct h.a h.b sub).rows (pos {v,z}) (neg {v,z}) (v+v-(z+z)) := by
  have f := (direct h.a h.b sub).fixed.trim_of_common
    (X:={z}) (Y:={v}) (C:={v,z})
    (fun r hr => (h.direct_pins sub r hr).1)
    (fun r hr => (h.direct_pins sub r hr).2)
  rw [show v-z-disp {z} {v} = v+v-(z+z) by simp [disp]; abel] at f
  exact f

theorem direct_bal (h : Pair A v z) (sub : X ⊆ J A v z) :
    ∀ r ∈ (direct h.a h.b sub).rows, (pos {v,z} r).card = (neg {v,z} r).card := by
  intro r hr
  obtain ⟨p,q⟩ := h.direct_pins sub r hr
  exact Nat.add_right_cancel (by simpa only [card_singleton] using
    ((direct h.a h.b sub).trim_rule hr p q).1 : (pos {v,z} r).card+1 = (neg {v,z} r).card+1)

theorem direct_bound [NeZero M] (h : Pair A v z) : density A (J A v z) < 1/12 := by
  have sub := Subset.refl (J A v z)
  have f := h.direct_fixed sub
  have est : total _ _ _ < 1/3 :=
    f.balanced_strict h.a.board (h.direct_bal sub) h.double_ne
  have c := (direct h.a h.b sub).count h.both (h.direct_frozen sub)
  rw [card_pair h.ne] at c
  linarith

theorem direct_zero (h : Pair A v z) (e : triple v = z) :
    density A (J A v z \ Hstar A v) = 0 := by
  have empty : J A v z \ Hstar A v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact next_miss h.a (mem_inter.mp hx).1 miss (e ▸ (h.direct_hits hx).1)
  simp [empty,density]

theorem direct_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A) :
    density A (J A v z \ Hstar A v) ≤ 1/16 := by
  by_cases eq : triple v = z
  · rw [h.direct_zero eq]; norm_num
  have sub : J A v z \ Hstar A v ⊆ J A v z := sdiff_subset
  have c := (direct h.a h.b sub).half_extra h.a.board h.both (h.direct_frozen sub) next
    (by simp [eq,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun r hr => by
      have pos := displaced_positive ((h.direct_fixed sub).shift r hr) h.double_ne
      rw [h.direct_bal sub r hr] at pos ⊢
      omega)
  rw [card_pair h.ne] at c
  linarith

end Pair
end
end FormalDomains
end
