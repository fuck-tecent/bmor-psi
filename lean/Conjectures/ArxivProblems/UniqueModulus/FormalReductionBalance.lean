import Conjectures.ArxivProblems.UniqueModulus.FormalReductionComparisons

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Balance
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}

theorem Moves.primary_sends (m : Moves A E g f r) (absent : 16*g ∉ A)
    (active : r S ∈ primary) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  rw [m.change] at size
  have delta := (difference f S).trans (m.step S)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  have hit (x : ZMod N) (hx : x ∈ [g,2*g,4*g,8*g]) (eq : 16*g = x) : False :=
    absent (eq.symm ▸ m.inside x hx)
  rcases (primary_facts _ active).2.2.2.2 with neg | hi | re | mid | last
  · omega
  · rw [hi,show high.2 = 1 from rfl] at size
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
    have mem : x ∈ A := m.exterior (Deletion.subset (f S)
      (mem_sdiff.mp (show x ∈ added f S by rw [hx]; simp)).1)
    rw [hi,show value high = 16 by decide,hx] at delta
    have e : x = 16*g := by simpa [zsmul_eq_mul] using delta
    exact absent (e ▸ mem)
  · rw [re,show red.2 = 0 from rfl] at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,re,show value red = 12 by decide] at delta
    have eq : 0 = 12*g := by simpa [zsmul_eq_mul] using delta
    exact hit (4*g) (by simp) (by linear_combination -eq)
  · rw [mid] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,mid] at delta
    have eq : 0 = 14*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit (2*g) (by simp) (by linear_combination -eq)
  · rw [last] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,last] at delta
    have eq : 0 = 15*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit g (by simp) (by linear_combination -eq)

def firstSet (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => r S ∈ primary)

def secondSet (f : Cube E → Cube E) (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => Secondary (r S) ∧ 0 < p f S)

theorem first_eligible (hs : S ∈ senders f (firstSet r) R) : Eligible f r R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2,send⟩

theorem second_eligible (hs : S ∈ senders f (secondSet f r) R) :
    Secondary (r S) ∧ R ∈ receivers f S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2.1,send⟩

theorem Moves.boost_le (m : Moves A E g f r) (R : Cube E) :
    (boost (r R) (senders f (firstSet r) R).card : ℚ) ≤
      if R ∈ secondSet f r then 1 else 0 := by
  unfold boost
  split
  · rename_i h
    have pos := m.boost_pos (D := senders f (firstSet r) R)
      (fun _ hs => first_eligible hs) h.1 h.2
    have mem : R ∈ secondSet f r := mem_filter.mpr ⟨mem_univ _,h.1,pos⟩
    rw [ite_eq_left mem,Nat.cast_one]
  · rw [Nat.cast_zero]
    split <;> norm_num

theorem Moves.local_balance (m : Moves A E g f r) (inj : DoubleInj A) (R : Cube E) :
    (∑ S ∈ senders f (firstSet r) R, fee (r S) (p f S)) +
    (∑ S ∈ senders f (secondSet f r) R, (1 : ℚ) / p f S) ≤
    (cost (r R) : ℚ) + weight (r R) + (if R ∈ secondSet f r then 1 else 0) := by
  have first := m.primary_fees inj (D := senders f (firstSet r) R) (fun _ hs => first_eligible hs)
  have second := m.secondary_fees (D := senders f (secondSet f r) R) (fun _ hs => second_eligible hs)
  have bump := m.boost_le R
  unfold budget allowance at first
  by_cases h : 16 ≤ cost (r R)
  · rw [ite_eq_left h] at first second
    push_cast at first
    linarith
  · rw [ite_eq_right h] at first second
    push_cast at first
    linarith

theorem Moves.nonnegative_cost (m : Moves A E g f r) (inj : DoubleInj A)
    (absent : 16*g ∉ A) : 0 ≤ ∑ S, cost (r S) := by
  have total := sum_le_sum (s := univ) (fun R _ => m.local_balance inj R)
  have first := transfer f (firstSet r) (fun S => (weight (r S) : ℚ))
    (fun _ hs => m.primary_sends absent (mem_filter.mp hs).2)
  have second := transfer f (secondSet f r) (fun _ => (1 : ℚ))
    (fun _ hs => (mem_filter.mp hs).2.2)
  have zero : ∑ S ∈ firstSet r, (weight (r S) : ℚ) = ∑ S, (weight (r S) : ℚ) := by
    rw [firstSet,sum_filter]
    apply sum_congr rfl
    intro S _
    split
    · rfl
    · rw [weight_off (by assumption),Nat.cast_zero]
  have ones : ∑ S, (if S ∈ secondSet f r then (1 : ℚ) else 0) =
      ∑ _S ∈ secondSet f r, (1 : ℚ) := by rw [sum_ite_mem,univ_inter]
  simp only [sum_add_distrib,fee] at total
  rw [first,second,zero,ones] at total
  have le : (0 : ℚ) ≤ ∑ S, (cost (r S) : ℚ) := by linarith
  exact_mod_cast le

end Research.Modulus.Path
end

section
-- FormalReduction.Extension
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

namespace Path

theorem Moves.gap_total {f : Equiv.Perm (Cube E)} {r : Cube E → Step}
    (m : Moves A E g f r) (inj : DoubleInj A) (absent : 16*g ∉ A) :
    16 * (2 : ℤ)^E.card ≤ ∑ S, (r S).1 := by
  have gains : ∑ S, (r S).2 = 0 := by
    simp_rw [← m.change]
    exact permutation_gains_sum_zero f (fun S => S.val.card)
  have total := m.nonnegative_cost inj absent
  simp only [cost,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,gains,
    Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at total
  linarith

variable [NeZero N]

theorem Core.extension (h : Core A E g) (inj : DoubleInj A)
    (short : N < 16 * 2^E.card) : 16*g ∈ A := by
  by_contra absent
  obtain ⟨f,d,pos,step,bound,_⟩ :=
    exterior_gaps h.valid (h.inside g (by simp)) h.exterior (h.outside g (by simp))
  let r (S : Cube E) : Step := (d S,gain f S)
  have m : Moves A E g f r := by
    refine ⟨h,fun S => ?_,fun S => rfl,fun S => ?_⟩
    · change 0 < (d S : ℤ)
      exact_mod_cast pos S
    · rw [extMark_step (step S)]
      simp only [value,r,gain]
      rw [← add_sub_assoc]
  have total : (16 : ℤ)*2^E.card ≤ ∑ S, (d S : ℤ) := m.gap_total inj absent
  have main : 16*2^E.card ≤ ∑ S, d S := by exact_mod_cast total
  exact (not_le_of_gt short) (main.trans bound)

end Path

theorem four_path_extension [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    16*g ∈ A := by
  let C := [g,2*g,4*g,8*g].toFinset
  let E := A \ C
  have sub : C ⊆ A := fun _ h => path _ (List.mem_toFinset.mp h)
  have size : C.card = 4 := List.toFinset_card_of_nodup nd
  have eq : E.card + 4 = A.card := size ▸ card_sdiff_add_card_eq_card sub
  have h : Path.Core A E g := ⟨hv,nd,path,sdiff_subset,
    fun _ hx he => (mem_sdiff.mp he).2 (List.mem_toFinset.mpr hx)⟩
  apply h.extension inj
  rw [← eq,pow_add,mul_comm] at short
  exact short

theorem double_window (inj : DoubleInj A) (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) (next : 16*g ∈ A) :
    (∀ x ∈ [2*g,2*(2*g),4*(2*g),8*(2*g)], x ∈ A) ∧
    [2*g,2*(2*g),4*(2*g),8*(2*g)].Nodup := by
  constructor
  · intro x hx
    simp only [show 2*(2*g) = 4*g by ring,show 4*(2*g) = 8*g by ring,
      show 8*(2*g) = 16*g by ring,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact next | exact path _ (by simp)
  have d := nd.map_on (f := fun x => x+x) fun x hx y hy => inj (path _ hx) (path _ hy)
  simp only [List.map_cons,List.map_nil,← two_mul] at d
  rwa [show 4*(2*g) = 2*(4*g) by ring,
    show 8*(2*g) = 2*(8*g) by ring]

theorem four_path_iterates [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup)
    (k : ℕ) : (2 : ZMod N)^k*g ∈ A := by
  induction k generalizing g with
  | zero => simpa using path g (by simp)
  | succ k ih =>
    obtain ⟨mem,d⟩ := double_window inj path nd (four_path_extension short hv inj path nd)
    rw [pow_succ,mul_assoc]
    exact ih mem d

theorem four_path_cycle [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∃ C ⊆ A, 4 ≤ C.card ∧ C.image (fun x => x+x) = C := by
  classical
  let reach (x : ZMod N) := ∃ k : ℕ, (2 : ZMod N)^k*g = x
  let C := A.filter reach
  have sub : C ⊆ A := filter_subset _ _
  have mem (k : ℕ) : (2 : ZMod N)^k*g ∈ C :=
    mem_filter.mpr ⟨four_path_iterates short hv inj path nd k, k,rfl⟩
  have contains : [g,2*g,4*g,8*g].toFinset ⊆ C := by
    intro x hx
    have e := List.mem_toFinset.mp hx
    simp at e
    rcases e with rfl | rfl | rfl | rfl
    · simpa using mem 0
    · simpa using mem 1
    · simpa [show (2 : ZMod N)^2 = 4 by ring] using mem 2
    · simpa [show (2 : ZMod N)^3 = 8 by ring] using mem 3
  have bound := card_le_card contains
  rw [List.toFinset_card_of_nodup nd] at bound
  refine ⟨C,sub,bound,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2
    rw [← two_mul,← mul_assoc,← pow_succ']
    exact mem _
  · rw [card_image_of_injOn (inj.mono (show (↑C : Set (ZMod N)) ⊆ ↑A from fun _ hx => sub hx))]

end Research.Modulus
end

section
-- FormalReduction.Closure
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {D : Finset (Cube A)} {f : Cube A → Cube A}

namespace Orbit

theorem Returns.gain_total (t : Returns A C b D f) :
    (∑ S ∈ D, gain f S) + D.card ≤
      2 * ((level f D 1).card : ℤ) + (level f D 0).card := by
  have item (S) (hs : S ∈ D) : gain f S + 1 ≤
      (if gain f S = 1 then 2 else 0) + (if gain f S = 0 then 1 else 0) := by
    have := t.gain_le hs
    split_ifs <;> omega
  have bound := sum_le_sum item
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bound
  unfold level
  rw [mul_comm (2 : ℤ)]
  exact bound

theorem Returns.density [NeZero N] (t : Returns A C b D f) (inj : DoubleInj A) :
    16 * (kept A C).card ≤ 15 * N := by
  have holes := t.holes
  have partition := card_sdiff_add_card_eq_card t.before
  have one := t.level_one inj
  have zero := t.level_zero inj
  have drift := t.drift
  have total := t.gain_total
  omega

theorem Stable.closure [NeZero N] (h : Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  intro x hx
  by_contra! no
  obtain ⟨D,f,t⟩ := h.returns hx no.1 no.2
  have le := t.density inj
  have ge := kept_count h.sub large
  omega

end Orbit

theorem four_path_closure [NeZero N] {g : ZMod N}
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  obtain ⟨C,sub,size,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.closure ⟨hv,sub,cycle⟩ size short inj

end Research.Modulus
end

section
-- FormalReduction.Outside
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C D : Finset (ZMod N)}
    {t x : ZMod N}

theorem Stable.forces_cycle (h : Stable A C) (sub : D ⊆ A)
    (nonempty : D.Nonempty) (zero : D.val.sum = 0) : C ⊆ D := by
  by_contra miss
  let S : Cube A := ⟨D,mem_powerset.mpr sub⟩
  have kept : S ∈ kept A C := mem_kept.mpr miss
  have same := h.unique kept (w := 0) (by simp) (by simp) (by rw [Multiset.sum_zero]; exact zero.symm)
  obtain ⟨y,hy⟩ := nonempty
  have : y ∈ (0 : Multiset (ZMod N)) := same.symm ▸ (show y ∈ S.val.val from hy)
  simp at this

theorem Stable.no_zero (h : Stable A C) (large : 2 ≤ C.card) : (0 : ZMod N) ∉ A := by
  intro zero
  have e := h.forces_cycle (D := {0}) (singleton_subset_iff.mpr zero)
    (singleton_nonempty _) (by simp)
  have := card_le_card e
  rw [card_singleton] at this
  omega

theorem Stable.forces_stable (h : Stable A C) (inj : DoubleInj A)
    (sub : D ⊆ A) (nonempty : D.Nonempty) (closed : ∀ y ∈ D, y+y ∈ D) :
    C ⊆ D := by
  have cycle : D.image (fun y => y+y) = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact closed _ hz
    · rw [card_image_of_injOn (inj.mono (show (↑D : Set (ZMod N)) ⊆ ↑A from
        fun _ hx => sub hx))]
  exact h.forces_cycle sub nonempty (Stable.zero_sum ⟨h.valid,sub,cycle⟩)

theorem Stable.odd (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) : Odd C.card := by
  by_contra notOdd
  have even := Nat.not_odd_iff_even.mp notOdd
  let w := Multiset.replicate C.card t
  have inside : ∀ y ∈ w, y ∈ A := fun _ hy => (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have zero : w.sum = 0 := by
    obtain ⟨k,e⟩ := even
    rw [Multiset.sum_replicate,e,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp [w]) (zero.trans h.zero_sum.symm)
  have nd : w.Nodup := same.symm ▸ C.nodup
  have count := Multiset.nodup_iff_count_le_one.mp nd t
  have : C.card ≤ 1 := by simpa [w] using count
  omega

theorem Stable.no_predecessor (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) (hx : x ∈ A) (step : x+x = t) : False := by
  obtain ⟨k,hk⟩ := h.odd large ht order
  let w := x ::ₘ x ::ₘ Multiset.replicate (C.card-2) t
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    simp only [w,Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hx
    · exact hx
    · exact (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have sum : w.sum = C.val.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_replicate,← add_assoc,step,h.zero_sum,
      (add_comm),← succ_nsmul,show C.card-2+1 = k+k by omega,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp only [w,Multiset.card_cons,Multiset.card_replicate,card_val]; omega) sum
  have nd : w.Nodup := same.symm ▸ C.nodup
  simp [w] at nd

theorem Stable.outsider (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0)
    (hx : x ∈ A) (out : x ∉ C) : x+x = 0 := by
  by_contra nz
  let D := (A \ C).filter (fun z => z+z ≠ 0)
  have sub : D ⊆ A := (filter_subset _ _).trans sdiff_subset
  have mem : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,out⟩,nz⟩
  have more : ∀ y ∈ D, y+y ∈ D := by
    intro y hy
    obtain ⟨diff,nonzero⟩ := mem_filter.mp hy
    obtain ⟨inA,no⟩ := mem_sdiff.mp diff
    have step := (closed y inA).resolve_right nonzero
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨step,?_⟩,?_⟩
    · intro yes
      obtain ⟨z,hz,eq⟩ := mem_image.mp (show y+y ∈ C.image (fun z => z+z) by rwa [h.cycle])
      exact no ((inj (h.sub hz) inA eq) ▸ hz)
    · exact fun order => h.no_predecessor large step order inA rfl
  have covers := h.forces_stable inj sub ⟨x,mem⟩ more
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  exact (mem_sdiff.mp (mem_filter.mp (covers hy)).1).2 hy

theorem Stable.shape (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0) :
    A = C ∨ ∃ t : ZMod N, t ∉ C ∧ t ≠ 0 ∧ t+t = 0 ∧ A = insert t C ∧ Odd C.card := by
  by_cases sub : A ⊆ C
  · exact Or.inl (Subset.antisymm sub h.sub)
  obtain ⟨t,ht,out⟩ := not_subset.mp sub
  have order := h.outsider large inj closed ht out
  have nz : t ≠ 0 := fun e => h.no_zero large (e ▸ ht)
  refine Or.inr ⟨t,out,nz,order,Subset.antisymm ?_ (insert_subset ht h.sub),h.odd large ht order⟩
  intro y hy
  by_cases inside : y ∈ C
  · exact mem_insert_of_mem inside
  have eq := inj hy ht ((h.outsider large inj closed hy inside).trans order.symm)
  exact mem_insert.mpr (Or.inl eq)

end Research.Modulus.Orbit
end

section
-- FormalReduction.Order
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {g : ZMod N}

namespace Orbit

def iterate (g : ZMod N) (k : ℕ) := (2 : ZMod N)^k * g

@[simp] theorem iterate_zero (g : ZMod N) : iterate g 0 = g := by simp [iterate]

theorem iterate_step (g : ZMod N) (k : ℕ) :
    iterate g (k+1) = iterate g k + iterate g k := by
  rw [iterate,pow_succ',mul_assoc,two_mul]
  rfl

theorem iterate_add (g : ZMod N) (k j : ℕ) :
    iterate g (k+j) = iterate (iterate g j) k := by
  simp [iterate,pow_add,mul_assoc]

theorem Stable.iter_mem (h : Stable A C) (hg : g ∈ C) (k : ℕ) : iterate g k ∈ C := by
  induction k with
  | zero => rwa [iterate_zero]
  | succ k ih => rw [iterate_step]; exact h.closed ih

theorem Stable.iter_inj (h : Stable A C) (inj : DoubleInj A) (k : ℕ) :
    Set.InjOn (fun x : ZMod N => iterate x k) ↑C := by
  intro x hx y hy eq
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    apply inj (h.sub (h.iter_mem hx k)) (h.sub (h.iter_mem hy k))
    change iterate x k + iterate x k = iterate y k + iterate y k
    rwa [← iterate_step,← iterate_step]

theorem Stable.period_exists (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
  have maps : Set.MapsTo (iterate g) ↑(range (C.card+1)) ↑C :=
    fun k _ => h.iter_mem hg k
  obtain ⟨i,hi,j,hj,diff,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range]; omega) maps
  have reduce (u v : ℕ) (lt : u < v) (hv : v ∈ range (C.card+1))
      (same : iterate g u = iterate g v) :
      ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
    have := mem_range.mp hv
    refine ⟨v-u,by omega,by omega,h.iter_inj inj u (h.iter_mem hg _) hg ?_⟩
    change iterate (iterate g (v-u)) u = iterate g u
    rw [← iterate_add,Nat.add_sub_of_le lt.le,same]
  rcases lt_or_gt_of_ne diff with lt | lt
  · exact reduce i j lt hj eq
  · exact reduce j i lt hi eq.symm

theorem Stable.orbit (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    iterate g C.card = g ∧ (range C.card).image (iterate g) = C := by
  obtain ⟨k,pos,le,eq⟩ := h.period_exists inj hg
  let D := (range k).image (iterate g)
  have sub : D ⊆ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.iter_mem hg _
  have mem : g ∈ D := mem_image.mpr ⟨0,mem_range.mpr pos,iterate_zero _⟩
  have closed (x) (hx : x ∈ D) : x+x ∈ D := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← iterate_step]
    have := mem_range.mp hi
    by_cases last : i+1 = k
    · rwa [last,eq]
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have covers := h.forces_stable inj (sub.trans h.sub) ⟨g,mem⟩ closed
  have size : C.card ≤ k := (card_le_card covers).trans
    (card_image_le.trans (card_range _).le)
  rw [le_antisymm size le]
  exact ⟨eq,Subset.antisymm sub covers⟩

end Orbit

theorem anchored_order_floor [NeZero N] (hv : Valid A) (hg : g ∈ C)
    (sub : C ⊆ A) (contained : ∀ x ∈ C, x ∈ AddSubgroup.zmultiples g) :
    2^(C.card-1) ≤ addOrderOf g := by
  classical
  let H := AddSubgroup.zmultiples g
  let K := C.erase g
  have less : K ⊆ A.erase g := erase_subset_erase _ sub
  have inside (S : Cube K) : extMark g S.val ∈ H := by
    apply H.sub_mem
    · exact H.multiset_sum_mem _ (fun x hx =>
        contained x (mem_of_mem_erase (Deletion.subset S hx)))
    · exact H.nsmul_mem (AddSubgroup.mem_zmultiples g) _
  let f (S : Cube K) : H := ⟨_,inside S⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact exterior_mark_injective hv (sub hg) ((erase_subset g C).trans sub)
      (notMem_erase _ _) (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_powerset,show K.card = C.card-1 from card_erase_of_mem hg,
    Fintype.card_zmultiples] at count
  exact count

namespace Orbit

theorem Stable.order [NeZero N] (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    addOrderOf g + 1 = 2^C.card := by
  obtain ⟨period,orbit⟩ := h.orbit inj hg
  have contained (x) (hx : x ∈ C) : x ∈ AddSubgroup.zmultiples g := by
    rw [← orbit] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have mem := (AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples g) (2^i)
    simpa [nsmul_eq_mul,iterate] using mem
  have floor := anchored_order_floor h.valid hg h.sub contained
  have pos := card_pos.mpr (show C.Nonempty from ⟨g,hg⟩)
  have pow : 2^C.card = 2^(C.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  have dvd : addOrderOf g ∣ 2^C.card-1 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,sub_mul,one_mul,sub_eq_zero]
    exact period
  have nn := Nat.one_le_pow (C.card-1) 2 (by decide)
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
  omega

end Orbit
end Research.Modulus
end
