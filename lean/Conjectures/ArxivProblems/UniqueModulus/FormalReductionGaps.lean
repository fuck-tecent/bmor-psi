import Conjectures.ArxivProblems.UniqueModulus.EndpointWitnesses

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Gaps
namespace Research.Modulus
open Finset

theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps

omit [NeZero N] in

theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step

theorem permutation_gains_sum_zero {I : Type*} [Fintype I] (f : Equiv.Perm I)
    (r : I → ℕ) : ∑ i, ((r (f i) : ℤ) - (r i : ℤ)) = 0 := by
  rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (r i : ℤ)),sub_self]

end Research.Modulus
end

section
-- FormalReduction.Payment
namespace Research.Modulus
open Finset

theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

namespace Path

abbrev Step := ℤ × ℤ

def Pay (v t : ℤ) : Prop :=
  0 ≤ t ∧ t ≤ v ∧ v/8 + (v % 2) + (v/2) % 2 + (v/4) % 2 ≤ t

instance (v t : ℤ) : Decidable (Pay v t) := by unfold Pay; infer_instance

def value (a : Step) := a.1 + a.2

def Test (a b : Step) : Prop := Pay (15 + value a - value b) (4 + a.2 - b.2)

instance (a b : Step) : Decidable (Test a b) := by unfold Test; infer_instance

theorem test_self (a : Step) : Test a a := by
  unfold Test
  rw [add_sub_cancel_right,add_sub_cancel_right]
  decide

theorem pay_counts {v t : ℤ} (pay : Pay v t) :
    ∃ a b c e : ℕ, (a : ℤ) + 2*b + 4*c + 8*e = v ∧
      (a : ℤ) + b + c + e = t := by
  unfold Pay at pay
  let q := v/8
  let b₀ := (v % 2)
  let b₁ := (v/2) % 2
  let b₂ := (v/4) % 2
  let r := t-(q+b₀+b₁+b₂)
  let u := min q r
  let z := min (b₂+2*u) (r-u)
  let w := r-u-z
  have hu : 0 ≤ u ∧ u ≤ q := by unfold u r b₀ b₁ b₂ q; omega
  have hz : 0 ≤ z ∧ z ≤ b₂+2*u := by
    have := min_le_right q r
    unfold z
    have : 0 ≤ b₂ := by unfold b₂; omega
    omega
  have hw : 0 ≤ w ∧ w ≤ b₁+2*z := by unfold w z u r b₀ b₁ b₂ q; omega
  refine ⟨(b₀+2*w).toNat,(b₁+2*z-w).toNat,(b₂+2*u-z).toNat,(q-u).toNat,?_⟩
  have nn : 0 ≤ b₀ := by unfold b₀; omega
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  constructor
  · have isv : b₀+2*b₁+4*b₂+8*q = v := by unfold b₀ b₁ b₂ q; omega
    omega
  · unfold w r
    omega

theorem slope {a : Step} (pos : 0 < a.1) (fwd : ¬ Test a 0) (rev : ¬ Test 0 a) :
    12 ≤ a.1 ∧ 7*a.2 < a.1 := by
  simp only [Test,Pay,value,Prod.fst_zero,Prod.snd_zero] at fwd rev
  omega

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

structure Core (A E : Finset (ZMod N)) (g : ZMod N) : Prop where
  valid : Valid A
  nd : [g,2*g,4*g,8*g].Nodup
  inside : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A
  exterior : E ⊆ A
  outside : ∀ x ∈ [g,2*g,4*g,8*g], x ∉ E

theorem Core.compare (h : Core A E g)
    {a b : Step} {U V : Multiset (ZMod N)}
    (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E) (sq : U.Nodup)
    (length : (U.card : ℤ) - V.card = a.2 - b.2)
    (sum : U.sum - V.sum = (value a - value b) • g) (can : Test a b) :
    a = b ∧ V = U := by
  obtain ⟨x,y,z,w,amt,cost⟩ := pay_counts can
  let C : Multiset (ZMod N) := ↑[g,2*g,4*g,8*g]
  let D := Multiset.replicate x g + Multiset.replicate y (2*g) +
    Multiset.replicate z (4*g) + Multiset.replicate w (8*g)
  have paid : ∀ t ∈ D, t ∈ C := by
    intro t ht
    simp only [D,Multiset.mem_add] at ht
    rcases ht with ((hx|hx)|hx)|hx <;> rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (15 + value a - value b) • g := by
    rw [← amt]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have cs : C.sum = (15 : ℤ) • g := by
    simp [C,zsmul_eq_mul]
    ring
  have total : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs,sub_smul,add_smul]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨same,eq⟩ := exterior_word_unique h.valid h.exterior
    (C := C) (D := D) (U := U) (V := V)
    (fun t ht => h.inside t (Multiset.mem_coe.mp ht))
    (fun t ht => h.outside t (Multiset.mem_coe.mp ht))
    paid old new (Multiset.coe_nodup.mpr h.nd) sq len total
  have one (t : ZMod N) (ht : t ∈ C) : D.count t = 1 := by
    rw [same]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr h.nd) ht
  have hx := one g (by simp [C])
  have hy := one (2*g) (by simp [C])
  have hz := one (4*g) (by simp [C])
  have hw := one (8*g) (by simp [C])
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨n12,n14,n18,_⟩,⟨n24,n28,_⟩,⟨n48,_⟩,_⟩ := nd
  simp [D,Multiset.count_replicate,n12,n14,n18,n24,n28,n48,
    Ne.symm n12,Ne.symm n14,Ne.symm n18,Ne.symm n24,Ne.symm n28,Ne.symm n48] at hx hy hz hw
  refine ⟨Prod.ext ?_ ?_,eq⟩ <;> unfold value at amt <;> omega

end Path
end Research.Modulus
end
