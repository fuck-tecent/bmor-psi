import Conjectures.ArxivProblems.UniqueModulus.AntipodalTransfer
import Mathlib.Data.ZMod.Units

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible

theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, ite_eq_right (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)

theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]

end FullFiber

section Cyclic

variable {N m : ℕ}

def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A

def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩

theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]

theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)

theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩

theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht

theorem valid_fold_step {A : Finset (ZMod N)} (hN : 0 < N)
    (hv : Valid A) (h : ¬ DoubleInj A) :
    ∃ m > 0, N = 2*m ∧ ∃ B : Finset (ZMod m),
      Valid B ∧ B.card + 1 = A.card ∧
      (m < 2^B.card ↔ N < 2^A.card) := by
  obtain ⟨m, rfl⟩ := even_of_not_doubleInj h
  have hm : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨vb,card⟩ := fold_preserves hv h
  refine ⟨m,hm,rfl,_,vb,card,?_⟩
  rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)]

theorem valid_fold_to_injective {A : Finset (ZMod N)}
    (hN : 0 < N) (hv : Valid A) :
    ∃ (m k : ℕ) (hm : m ∣ N), 0 < m ∧ N = 2^k * m ∧
      let B := A.image (ZMod.castHom hm (ZMod m))
      Valid B ∧ DoubleInj B ∧ B.card + k = A.card ∧
        (m < 2^B.card ↔ N < 2^A.card) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : DoubleInj A
    · refine ⟨N,0,dvd_refl N,hN,by simp,?_⟩
      have eq : A.image (ZMod.castHom (dvd_refl N) (ZMod N)) = A := by
        rw [ZMod.castHom_self]
        exact image_id
      simpa only [eq, Nat.add_zero, iff_self, and_true] using And.intro hv h
    obtain ⟨p,rfl⟩ := even_of_not_doubleInj h
    have hp : 0 < p := by omega
    have : NeZero p := ⟨by omega⟩
    obtain ⟨hb, card⟩ := fold_preserves hv h
    obtain ⟨m,k,hm,pos,eq,rest⟩ := ih p (by omega) hp hb
    let dv := dvd_trans hm (dvd_mul_left p 2)
    refine ⟨m,k+1,dv,pos,?_,?_⟩
    · rw [pow_succ, mul_comm _ 2, mul_assoc, ← eq]
    · have comp :
          (A.image (foldMap p)).image (ZMod.castHom hm (ZMod m)) =
          A.image (ZMod.castHom dv (ZMod m)) := by
        rw [image_image]
        change A.image ((ZMod.castHom hm (ZMod m)).comp (foldMap p)) = _
        rw [foldMap, ZMod.castHom_comp]
      simp only [comp] at rest
      obtain ⟨valid, inj, size, small⟩ := rest
      exact ⟨valid, inj, by omega, small.trans (by
        rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)])⟩

theorem fold_lifts_closure [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) {C : ZMod m}
    (closed : ∀ x ∈ A.image (foldMap m), x+x-C ∈ A.image (foldMap m)) :
    ∃ c : ZMod (2*m), foldMap m c = C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  apply affine_doubling_lifts (foldMap m).toAddMonoidHom hv half_ne_zero
    (half_add_half m) foldMap_kernel ha hb
  intro x hx
  exact mem_image.mp (closed _ (mem_image_of_mem _ hx))

theorem valid_fold_induction
    (P : ∀ M : ℕ, Finset (ZMod M) → Prop)
    (base : ∀ (M) (B : Finset (ZMod M)), 0 < M → Valid B → DoubleInj B → P M B)
    (lift : ∀ (m) (A : Finset (ZMod (2*m))), 0 < m → Valid A → ¬ DoubleInj A →
      P m (A.image (foldMap m)) → P (2*m) A)
    {A : Finset (ZMod N)} (hN : 0 < N) (hv : Valid A) :
    P N A := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hn : DoubleInj A
    · exact base N A hN hv hn
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj hn
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    exact lift m A hm hv hn (ih m (by omega) hm (fold_preserves hv hn).1)
end Cyclic
end Research.Modulus
end

section
-- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩

theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.valid_iff (ab : AffineEquivalent A B) : Valid A ↔ Valid B :=
  ⟨ab.valid,ab.symm.valid⟩

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

theorem AffineEquivalent.doubleInj_iff (ab : AffineEquivalent A B) :
    DoubleInj A ↔ DoubleInj B := ⟨ab.doubleInj,ab.symm.doubleInj⟩

theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩

theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]

end Research.Modulus
end
