import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the solution of Green problem 26 by @LearnChtholly.
Source https://github.com/lefttosolve2/open-math-agents
proofs/Green26.green_26.variants.open.lean
Git blob 2111a7ae2c978fd4cc24193134fd0effa2266b5b
Changes for this submission include modularization, toolchain compatibility edits,
and an explicit construction of the selected summands in the final theorem.
-/
noncomputable section
open scoped BigOperators Classical Matrix Pointwise
namespace z145
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
structure z1 (R : Type*) (m : ℕ) where
  coeff : Finset (Fin m) → R
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z1.ext {R : Type*} {m : ℕ} {a b : z1 R m} (h : ∀ S, a.coeff S = b.coeff S) : a = b := by
  cases a; cases b; congr; funext S; exact h S
namespace z1
section CommRing
variable {R : Type*} [CommRing R] {m : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Zero (z1 R m) := ⟨⟨fun _ => 0⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : One (z1 R m) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Add (z1 R m) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Neg (z1 R m) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Sub (z1 R m) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : SMul R (z1 R m) := ⟨fun r a => ⟨fun S => r * a.coeff S⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Mul (z1 R m) :=
  ⟨fun a b => ⟨fun S => ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I)⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma zero_coeff (S : Finset (Fin m)) : (0 : z1 R m).coeff S = 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma one_coeff (S : Finset (Fin m)) :
    (1 : z1 R m).coeff S = if S = ∅ then 1 else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma add_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma neg_coeff (a : z1 R m) (S : Finset (Fin m)) :
    (-a).coeff S = -a.coeff S := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma sub_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z76 (r : R) (a : z1 R m) (S : Finset (Fin m)) :
    (r • a).coeff S = r * a.coeff S := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mul_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a * b).coeff S = ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mul_assoc_aux (a b c : z1 R m) : (a * b) * c = a * (b * c) := by
  apply z1.ext; intro S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x ∈ S.powerset, ∑ i ∈ x.powerset, a.coeff i * b.coeff (x \ i) * c.coeff (S \ x)
      = ∑ p ∈ S.powerset.sigma (fun x => x.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1) :=
        Finset.sum_sigma' S.powerset (fun x => x.powerset)
          (fun x i => a.coeff i * b.coeff (x \ i) * c.coeff (S \ x))
    _ = ∑ q ∈ S.powerset.sigma (fun x => (S \ x).powerset),
          a.coeff q.1 * (b.coeff q.2 * c.coeff ((S \ q.1) \ q.2)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hxS, hxI⟩, hnot⟩
              exact ⟨hxS, fun hxJ => hnot ⟨hxJ, hxI⟩⟩
            · rintro ⟨hxS, hxJ⟩
              exact ⟨⟨hxS, fun hxI => hxJ (h.2 hxI)⟩, fun h' => hxJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ x ∈ S.powerset, ∑ i ∈ (S \ x).powerset,
          a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)) :=
        (Finset.sum_sigma' S.powerset (fun x => (S \ x).powerset)
          (fun x i => a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)))).symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mul_comm_aux (a b : z1 R m) : a * b = b * a := by
  apply z1.ext; intro S
  simp only [mul_coeff]
  refine Finset.sum_nbij' (fun I => S \ I) (fun I => S \ I) ?_ ?_ ?_ ?_ ?_
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI), mul_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma one_mul_aux (a : z1 R m) : (1 : z1 R m) * a = a := by
  apply z1.ext; intro S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : CommRing (z1 R m) :=
  { add_assoc a b c := by apply z1.ext; intro S; exact add_assoc _ _ _
    zero_add a := by apply z1.ext; intro S; exact zero_add _, add_zero a := by apply z1.ext; intro S; exact add_zero _

    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel a := by apply z1.ext; intro S; exact neg_add_cancel _, add_comm a b := by apply z1.ext; intro S; exact add_comm _ _

    sub_eq_add_neg a b := by apply z1.ext; intro S; exact sub_eq_add_neg _ _
    left_distrib a b c := by
      apply z1.ext; intro S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
    right_distrib a b c := by
      apply z1.ext; intro S; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
    zero_mul a := by apply z1.ext; intro S; simp [mul_coeff]
    mul_zero a := by apply z1.ext; intro S; simp [mul_coeff]
    mul_assoc := mul_assoc_aux
    one_mul := one_mul_aux
    mul_one a := by rw [mul_comm_aux, one_mul_aux]
    mul_comm := mul_comm_aux }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z302 : R →+* z1 R m where
  toFun r := r • 1
  map_one' := by apply z1.ext; intro S; simp
  map_mul' r s := by
    apply z1.ext; intro S; simp only [z76, one_coeff, mul_coeff]
    rw [Finset.sum_eq_single ∅]
    · by_cases h : S = ∅ <;> simp [h]
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  map_zero' := by apply z1.ext; intro S; simp
  map_add' r s := by
    apply z1.ext; intro S; by_cases h : S = ∅ <;> simp [h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance : Algebra R (z1 R m) where
  algebraMap := z302
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    apply z1.ext; intro S
    simp only [z76, mul_coeff, z302, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, one_coeff]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma algebraMap_coeff (r : R) (S : Finset (Fin m)) :
    (algebraMap R (z1 R m) r).coeff S = if S = ∅ then r else 0 := by
  change (r • (1 : z1 R m)).coeff S = _
  by_cases h : S = ∅ <;> simp [h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → z1 R m) (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_coeff, ih, Finset.sum_insert ha]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def map {S : Type*} [CommRing S] (φ : R →+* S) : z1 R m →+* z1 S m where
  toFun a := ⟨fun I => φ (a.coeff I)⟩
  map_one' := by apply z1.ext; intro I; by_cases h : I = ∅ <;> simp [h]
  map_mul' a b := by apply z1.ext; intro I; simp [mul_coeff, map_sum, map_mul]
  map_zero' := by apply z1.ext; intro I; simp
  map_add' a b := by apply z1.ext; intro I; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma map_coeff {S : Type*} [CommRing S] (φ : R →+* S)
    (a : z1 R m) (I : Finset (Fin m)) :
    (map φ a).coeff I = φ (a.coeff I) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def monom (I : Finset (Fin m)) : z1 R m :=
  ⟨fun J => if J = I then 1 else 0⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z227 (I J : Finset (Fin m)) :
    (monom I : z1 R m).coeff J = if J = I then 1 else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma monom_empty : (monom ∅ : z1 R m) = 1 := by
  apply z1.ext; intro J; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z252 (I J : Finset (Fin m)) :
    (monom I : z1 R m) * monom J = if Disjoint I J then monom (I ∪ J) else 0 := by
  apply z1.ext; intro S
  simp only [mul_coeff, z227]
  by_cases hIJ : Disjoint I J
  · rw [if_pos hIJ, z227]
    by_cases hS : S = I ∪ J
    · subst hS
      rw [if_pos rfl, Finset.sum_eq_single I]
      · simp [Finset.union_sdiff_cancel_left hIJ]
      · intro K _ hK; simp [hK]
      · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h
    · rw [if_neg hS]
      refine Finset.sum_eq_zero fun K hK => ?_
      by_cases hKI : K = I
      · subst hKI
        have hne : S \ K ≠ J := by
          intro heq
          apply hS
          rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hK)]
        simp [hne]
      · simp [hKI]
  · rw [if_neg hIJ, zero_coeff]
    refine Finset.sum_eq_zero fun K hK => ?_
    by_cases hKI : K = I
    · subst hKI
      have hne : S \ K ≠ J := by
        intro heq
        apply hIJ
        rw [← heq]
        exact disjoint_sdiff_self_right
      simp [hne]
    · simp [hKI]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def var (k : Fin m) : z1 R m := monom {k}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma var_coeff (k : Fin m) (S : Finset (Fin m)) :
    (var k : z1 R m).coeff S = if S = {k} then 1 else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma var_mul_self (k : Fin m) : (var k : z1 R m) * var k = 0 := by
  simp [var, z252]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma var_sq (k : Fin m) : (var k : z1 R m) ^ 2 = 0 := by
  rw [sq, var_mul_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma prod_var (I : Finset (Fin m)) : ∏ k ∈ I, (var k : z1 R m) = monom I := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, var, z252]
      have hdisj : Disjoint ({a} : Finset (Fin m)) s := Finset.disjoint_singleton_left.mpr ha
      rw [if_pos hdisj, Finset.singleton_union]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z3 (v : Fin m → R) : z1 R m :=
  ∑ k : Fin m, v k • var k
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z93 (v : Fin m → R) (S : Finset (Fin m)) :
    (z3 v).coeff S = ∑ k : Fin m, if S = {k} then v k else 0 := by
  simp [z3]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z24 (v : Fin m → R) (k : Fin m) :
    (z3 v).coeff {k} = v k := by
  rw [z93, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ k) h
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z7 (v : Fin m → R) {S : Finset (Fin m)} (hS : S.card ≠ 1) :
    (z3 v).coeff S = 0 := by
  rw [z93]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : S ≠ {k} := fun h => hS (by rw [h, Finset.card_singleton])
  simp [hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z92 {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin m → R) :
    map φ (z3 v) = z3 (fun k => φ (v k)) := by
  apply z1.ext; intro I
  simp only [map_coeff, z93, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma linForm_add (u v : Fin m → R) : z3 (u + v) = z3 u + z3 v := by
  apply z1.ext; intro I
  simp only [z93, add_coeff, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma linForm_smul (r : R) (v : Fin m → R) : z3 (r • v) = r • z3 v := by
  apply z1.ext; intro I
  simp only [z93, z76, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma linForm_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → R) :
    z3 (∑ i ∈ s, f i) = ∑ i ∈ s, z3 (f i) := by
  induction s using Finset.induction_on with
  | empty => apply z1.ext; intro I; simp [z93]
  | insert a s ha ih => rw [Finset.sum_insert ha, linForm_add, ih, Finset.sum_insert ha]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z14 (e : ℕ) (a : z1 R m) : Prop :=
  ∀ S : Finset (Fin m), S.card ≠ e → a.coeff S = 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.zero (e : ℕ) : z14 e (0 : z1 R m) := fun _ _ => rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.one : z14 0 (1 : z1 R m) := fun S hS => by
  simp [Finset.card_eq_zero.not.mp hS]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.add {e} {a b : z1 R m} (ha : z14 e a) (hb : z14 e b) :
    z14 e (a + b) := fun S hS => by simp [ha S hS, hb S hS]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.neg {e} {a : z1 R m} (ha : z14 e a) :
    z14 e (-a) := fun S hS => by simp [ha S hS]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.smul {e} (r : R) {a : z1 R m} (ha : z14 e a) :
    z14 e (r • a) := fun S hS => by simp [ha S hS]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.z3 (v : Fin m → R) : z14 1 (z3 v) :=
  fun _ hS => z7 v hS
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.mul {e₁ e₂} {a b : z1 R m} (ha : z14 e₁ a) (hb : z14 e₂ b) :
    z14 (e₁ + e₂) (a * b) := by
  intro S hS
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hsub := Finset.mem_powerset.mp hI
  by_cases h1 : I.card = e₁
  · have h2 : (S \ I).card ≠ e₂ := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z14.pow {e} {a : z1 R m} (ha : z14 e a) :
    ∀ k : ℕ, z14 (k * e) (a ^ k)
  | 0 => by simpa using z14.one
  | k + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (ha.pow k).mul ha
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z42 (v : Fin m → R) :
    ∀ (k : ℕ) (S : Finset (Fin m)),
      ((z3 v) ^ k).coeff S = if S.card = k then (k.factorial : R) * ∏ a ∈ S, v a else 0
  | 0, S => by
      simp only [pow_zero, one_coeff, Nat.factorial_zero, Nat.cast_one, one_mul]
      by_cases h : S = ∅
      · subst h; simp
      · have hne : S.card ≠ 0 := Finset.card_eq_zero.not.mpr h
        simp [h, hne]
  | k + 1, S => by
      rw [pow_succ, mul_coeff]
      by_cases hS : S.card = k + 1
      · rw [if_pos hS]
        have hsub : S.image (fun a => S.erase a) ⊆ S.powerset := by
          intro I hI
          rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.erase_subset a S)
        have hsum_eq :
            ∑ I ∈ S.powerset, ((z3 v) ^ k).coeff I * (z3 v).coeff (S \ I) =
            ∑ I ∈ S.image (fun a => S.erase a),
              ((z3 v) ^ k).coeff I * (z3 v).coeff (S \ I) := by
          symm
          refine Finset.sum_subset hsub fun I hI hnot => ?_
          by_cases h1 : (S \ I).card = 1
          · exfalso
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
            have haS : a ∈ S := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
            have hIeq : I = S.erase a := by
              ext b
              simp only [Finset.mem_erase]
              constructor
              · intro hb
                refine ⟨fun hba => ?_, Finset.mem_powerset.mp hI hb⟩
                subst hba
                exact (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self b)).2 hb
              · rintro ⟨hba, hbS⟩
                by_contra hbI
                have hmem : b ∈ S \ I := Finset.mem_sdiff.mpr ⟨hbS, hbI⟩
                rw [ha_eq, Finset.mem_singleton] at hmem
                exact hba hmem
            exact hnot (Finset.mem_image.mpr ⟨a, haS, hIeq.symm⟩)
          · rw [z7 v h1, mul_zero]
        rw [hsum_eq, Finset.sum_image]
        · have hterm : ∀ a ∈ S,
              ((z3 v) ^ k).coeff (S.erase a) * (z3 v).coeff (S \ S.erase a) =
              (k.factorial : R) * ∏ b ∈ S, v b := by
            intro a ha
            have hsdiff : S \ S.erase a = {a} := by
              ext b
              simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro ⟨hbS, hnot⟩
                by_contra hne
                exact hnot ⟨hne, hbS⟩
              · rintro rfl
                exact ⟨ha, fun h => h.1 rfl⟩
            have hcard : (S.erase a).card = k := by
              rw [Finset.card_erase_of_mem ha, hS]; omega
            rw [hsdiff, z42 v k (S.erase a), if_pos hcard, z24,
                mul_assoc, ← Finset.prod_erase_mul S v ha]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul,
              Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        · intro a ha b hb heq
          dsimp only at heq
          by_contra hne
          have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩
          rw [heq] at hb_in
          exact (Finset.mem_erase.mp hb_in).1 rfl
      · rw [if_neg hS]
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [z42 v k I]
        by_cases hIcard : I.card = k
        · rw [if_pos hIcard]
          have hne1 : (S \ I).card ≠ 1 := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
            omega
          rw [z7 v hne1, mul_zero]
        · rw [if_neg hIcard, zero_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z68 {p : ℕ} [CharP R p] (hp : p.Prime) (v : Fin m → R) :
    (z3 v) ^ p = 0 := by
  apply z1.ext; intro S
  rw [z42, zero_coeff]
  split_ifs with hS
  · have hdvd : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_mul]
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma homog_one_pow_char_eq_zero {p : ℕ} [CharP R p] (hp : p.Prime)
    {u : z1 R m} (hu : z14 1 u) : u ^ p = 0 := by
  have heq : u = z3 (fun k => u.coeff {k}) := by
    apply z1.ext; intro S
    by_cases hS : S.card = 1
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
      simp
    · rw [hu S hS, z7 _ hS]
  rw [heq]
  exact z68 hp _
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def toSqZero : MvPolynomial (Fin m) R →ₐ[R] z1 R m :=
  MvPolynomial.aeval (var : Fin m → z1 R m)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma toSqZero_X (k : Fin m) : toSqZero (MvPolynomial.X k : MvPolynomial (Fin m) R) = var k := by
  simp [toSqZero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def sqfreeDeg (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ a ∈ S, Finsupp.single a 1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z71 (S : Finset (Fin m)) (k : Fin m) :
    sqfreeDeg S k = if k ∈ S then 1 else 0 := by
  unfold sqfreeDeg
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hk : k = a
      · subst hk; simp [ha]
      · have hne : a ≠ k := Ne.symm hk
        simp [hk, hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma toSqZero_monomial (d : Fin m →₀ ℕ) (r : R) :
    toSqZero (MvPolynomial.monomial d r) =
      if ∀ k, d k ≤ 1 then r • monom d.support else 0 := by
  rw [toSqZero, MvPolynomial.aeval_monomial]
  split_ifs with hd
  · rw [← prod_var, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hpos : 0 < d k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have h1 : d k = 1 := by have := hd k; omega
    rw [h1, pow_one]
  · push_neg at hd
    obtain ⟨k, hk⟩ := hd
    have hk_supp : k ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [Finsupp.prod, ← Finset.mul_prod_erase d.support _ hk_supp]
    have hpow0 : (var k : z1 R m) ^ d k = 0 := by
      have : d k = (d k - 2) + 2 := by omega
      rw [this, pow_add, var_sq, mul_zero]
    rw [hpow0, zero_mul, mul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z203 (P : MvPolynomial (Fin m) R) (S : Finset (Fin m)) :
    (toSqZero P).coeff S = P.coeff (sqfreeDeg S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
      rw [toSqZero_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d = sqfreeDeg S
      · subst h
        have hle : ∀ k, sqfreeDeg S k ≤ 1 := fun k => by rw [z71]; split_ifs <;> omega
        have hsupp : (sqfreeDeg S).support = S := by
          ext k; simp [Finsupp.mem_support_iff, z71]
        rw [if_pos hle, if_pos rfl, z76, hsupp, z227, if_pos rfl, mul_one]
      · rw [if_neg h]
        split_ifs with hle
        · rw [z76, z227]
          have hne : S ≠ d.support := by
            intro heq
            apply h
            ext k
            rw [z71, heq]
            have := hle k
            by_cases hk : d k = 0
            · have hnot : k ∉ d.support := by simp [Finsupp.mem_support_iff, hk]
              simp [hnot, hk]
            · have hmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hk
              rw [if_pos hmem]; omega
          rw [if_neg hne, mul_zero]
        · rfl
  | add P Q ihP ihQ =>
      rw [map_add, add_coeff, ihP, ihQ]
      exact (congrArg (fun f => f (sqfreeDeg S)) (AddMonoidAlgebra.coeff_add P Q)).symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma toSqZero_linForm (v : Fin m → R) :
    toSqZero (∑ k : Fin m, MvPolynomial.C (v k) * MvPolynomial.X k) = z3 v := by
  simp only [map_sum, map_mul, toSqZero_X, z3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toSqZero, MvPolynomial.aeval_C, ← Algebra.smul_def]
end CommRing
end z1
section Support
variable {K : Type*} [Field K] {m : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def vecSupp (v : Fin m → K) : Finset (Fin m) :=
  Finset.univ.filter fun a => v a ≠ 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z23 (W : Submodule K (Fin m → K)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∃ w ∈ W, w a ≠ 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z16 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) : Submodule K (Fin m → K) :=
  { add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
      ⟨U.add_mem ha hb, fun i hi => by simp [ha' i hi, hb' i hi]⟩
    carrier := {w ∈ U | ∀ a, a ∉ S → w a = 0}
    zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
    smul_mem' := fun r _ ⟨ha, ha'⟩ =>
      ⟨U.smul_mem r ha, fun i hi => by simp [ha' i hi]⟩ }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z118 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    z16 U S ≤ U := fun _ hw => hw.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z150 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    z23 (z16 U S) ⊆ S := by
  intro a ha
  obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
  by_contra hnot
  exact hwa (hw.2 a hnot)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z186 {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    W ≤ z16 U (z23 W) := by
  intro w hw
  refine ⟨hWU hw, fun a ha => ?_⟩
  by_contra hne
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, w, hw, hne⟩)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def BU (p : ℕ) (U : Submodule K (Fin m → K)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin m) =>
    S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma BU_le_set (p : ℕ) (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    BU p U ≤ S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)) :=
  Finset.inf'_le _ (Finset.mem_univ S)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z163 (p : ℕ) {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    BU p U ≤ (z23 W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) := by
  have hle : Module.finrank K W ≤ Module.finrank K (z16 U (z23 W)) :=
    Submodule.finrank_mono (z186 hWU)
  have h1 := BU_le_set p U (z23 W)
  have h2 : Module.finrank K U - Module.finrank K (z16 U (z23 W))
      ≤ Module.finrank K U - Module.finrank K W := Nat.sub_le_sub_left hle _
  have h3 := Nat.mul_le_mul_left (2 * (p - 1)) h2
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z169 (p : ℕ) (U : Submodule K (Fin m → K)) :
    ∃ W ≤ U, (z23 W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) = BU p U := by
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset (Fin m) =>
      S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)))
  refine ⟨z16 U S, z118 U S, le_antisymm ?_ (z163 p (z118 U S))⟩
  have hcard : (z23 (z16 U S)).card ≤ S.card :=
    Finset.card_le_card (z150 U S)
  have hBUeq : BU p U = S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)) := hS
  rw [hBUeq]
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma BU_le_top (p : ℕ) (U : Submodule K (Fin m → K)) :
    BU p U ≤ 2 * (p - 1) * Module.finrank K U := by
  have h := z163 p (bot_le : (⊥ : Submodule K (Fin m → K)) ≤ U)
  have hsupp : z23 (⊥ : Submodule K (Fin m → K)) = ∅ := by
    ext a; simp [z23]
  rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add] at h
  exact h
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma BU_gt_iff {p : ℕ} (hp : 2 ≤ p) (U : Submodule K (Fin m → K)) :
    2 * (p - 1) * Module.finrank K U < BU p U + p ↔
    ∀ W ≤ U, W ≠ ⊥ → (2 * Module.finrank K W - 1) * (p - 1) ≤ (z23 W).card := by
  constructor
  · intro hBU W hWU hWne
    have h1 := z163 p hWU
    have hw_pos : 1 ≤ Module.finrank K W := by
      have hne0 : Module.finrank K W ≠ 0 := fun hz => hWne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
    have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
        2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
    have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
        = 2 * (p - 1) * Module.finrank K W := by
      zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
      ring
    omega
  · intro hcond
    obtain ⟨W, hWU, hWeq⟩ := z169 p U
    rw [← hWeq]
    by_cases hW : W = ⊥
    · subst hW
      have hsupp : z23 (⊥ : Submodule K (Fin m → K)) = ∅ := by
        ext a; simp [z23]
      rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add]
      omega
    · have hc := hcond W hWU hW
      have hw_pos : 1 ≤ Module.finrank K W := by
        have hne0 : Module.finrank K W ≠ 0 := fun hz => hW (Submodule.finrank_eq_zero.mp hz)
        omega
      have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
      have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
          2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
      have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
          = 2 * (p - 1) * Module.finrank K W := by
        zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
        ring
      omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z176 {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) F :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)
  let emb : (Fin r → F) →ₗ[F] (Fin r ⊕ Fin c → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) F F).symm.toLinearMap ∘ₗ
      LinearMap.inl F (Fin r → F) (Fin c → F)
  have hemb_apply : ∀ (v : Fin r → F) (i : Fin r ⊕ Fin c),
      emb v i = Sum.elim v 0 i := by
    intro v i; cases i <;> rfl
  have hrange : LinearMap.range A.mulVecLin = Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨M.mulVec (x ∘ Sum.inr), ⟨x ∘ Sum.inr, rfl⟩, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 z, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have hinj : Function.Injective emb := by
    intro a b hab
    ext i
    have h := congrFun hab (Sum.inl i)
    simpa [hemb_apply] using h
  change Module.finrank F (LinearMap.range A.mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hrange]
  have hdom : LinearMap.range (emb.domRestrict (LinearMap.range M.mulVecLin)) =
      Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v; simp [Submodule.mem_map]
  rw [← hdom]
  exact (LinearEquiv.ofInjective (emb.domRestrict (LinearMap.range M.mulVecLin))
    (fun a b h => Subtype.ext (hinj h))).finrank_eq.symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z253 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K₁) :
    (A.map φ).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, hform⟩ := Matrix.exists_rank_normal_form A
  have hVdet : IsUnit (V.map φ).det := by
    have h : (V.map φ).det = φ V.det := by simpa using (φ.map_det V).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map φ
  have hUdet : IsUnit (U.map φ).det := by
    have h : (U.map φ).det = φ U.det := by simpa using (φ.map_det U).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map φ
  have hmap_form : (V.map φ) * (A.map φ) * (U.map φ) =
      (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂) 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hform]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    cases e i <;> cases e j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hr1 : (A.map φ).rank = ((V.map φ) * (A.map φ) * (U.map φ)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (U.map φ) ((V.map φ) * (A.map φ)) hUdet,
        Matrix.rank_mul_eq_right_of_isUnit_det (V.map φ) (A.map φ) hVdet]
  rw [hr1, hmap_form, Matrix.rank_submatrix _ e e]
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂)
      (0 : Matrix (Fin A.rank) (Fin (Fintype.card ι - A.rank)) K₂) 0 0) =
      Matrix.diagonal (Sum.elim (fun _ => (1 : K₂)) (fun _ => 0)) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.rank_diagonal]
  have heq : Fintype.card {i : Fin A.rank ⊕ Fin (Fintype.card ι - A.rank) //
      Sum.elim (fun _ => (1 : K₂)) (fun _ => 0) i ≠ 0} = Fintype.card (Fin A.rank) := by
    refine Fintype.card_congr
      { toFun := fun x => match x with
          | ⟨Sum.inl a, _⟩ => a
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
        left_inv := fun x => match x with
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        right_inv := fun _ => rfl }
  simpa using heq
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z81 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {r c : ℕ} (M : Matrix (Fin r) (Fin c) K₁) :
    (M.map φ).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) K₁ :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₁) M
      (0 : Matrix (Fin c) (Fin r) K₁) (0 : Matrix (Fin c) (Fin c) K₁)
  have hAmap : A.map φ = Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₂) (M.map φ)
      (0 : Matrix (Fin c) (Fin r) K₂) (0 : Matrix (Fin c) (Fin c) K₂) := by
    ext i j; cases i <;> cases j <;> simp [A, Matrix.fromBlocks]
  rw [← z176 (M.map φ), ← hAmap, z253 φ A, z176]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z11 {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Submodule F (Fin m → F) :=
  Submodule.span F (Set.range fun i : Fin n => fun a : Fin m => M i a)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z97 {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Module.finrank F (z11 M) = M.rank := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z38 {F : Type*} [Field F] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (hli : LinearIndependent F (fun i : Fin n => fun a : Fin m => M i a))
    (S : Finset (Fin m)) :
    Module.finrank F (z16 (z11 M) S) +
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then 0 else M i a).rank = n := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) := Mᵀ.mulVecLin
  have hf_apply : ∀ c a, f c a = ∑ i : Fin n, M i a * c i := by
    intro c a; simp [f, Matrix.vecMul, dotProduct, mul_comm]
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ i : Fin n, c i • (fun a => M i a) = 0 := by
      ext a
      have ha := congrFun hc a
      rw [hf_apply] at ha
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using ha
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  let M' : Matrix (Fin n) (Fin m) F := Matrix.of fun i a => if a ∈ S then 0 else M i a
  let g : (Fin n → F) →ₗ[F] (Fin m → F) := M'ᵀ.mulVecLin
  have hg_apply : ∀ c a, g c a = if a ∈ S then 0 else f c a := by
    intro c a
    simp only [g, M', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, hf_apply]
    split_ifs <;> simp
  have hmap_ker : Submodule.map f (LinearMap.ker g) = z16 (z11 M) S := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, fun a ha => ?_⟩
      · have hlin : f c = ∑ i : Fin n, c i • (fun a => M i a) := by
          ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hlin]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · have ha' := congrFun hc a
        rw [hg_apply, if_neg ha] at ha'
        exact ha'
    · rintro ⟨hvU, hvS⟩
      rw [z11, Submodule.mem_span_range_iff_exists_fun] at hvU
      obtain ⟨c, rfl⟩ := hvU
      refine ⟨c, ?_, ?_⟩
      · ext a
        rw [hg_apply]
        split_ifs with ha
        · rfl
        · have h1 := hvS a ha
          rw [hf_apply]
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
      · ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hfin1 : Module.finrank F (z16 (z11 M) S) = Module.finrank F (LinearMap.ker g) := by
    rw [← hmap_ker]
    have hdom : LinearMap.range (f.domRestrict (LinearMap.ker g)) =
        Submodule.map f (LinearMap.ker g) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (f.domRestrict (LinearMap.ker g))
      (fun a b h => Subtype.ext (hf_inj h))).finrank_eq.symm
  have hfin2 : Module.finrank F (LinearMap.range g) = M'.rank := by
    rw [← Matrix.rank_transpose]; rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker g
  rw [Module.finrank_fin_fun] at hnull
  rw [hfin1, ← hfin2]
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z114 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    LinearIndependent K₂ (fun i : Fin n => fun a : Fin m => (M.map φ) i a) := by
  have hrank : M.rank = n := by
    rw [← z97, z11, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [z81, hrank]
  let f : (Fin n → K₂) →ₗ[K₂] (Fin m → K₂) := (M.map φ)ᵀ.mulVecLin
  have hrange : Module.finrank K₂ (LinearMap.range f) = n := by
    change ((M.map φ)ᵀ).rank = n
    rw [Matrix.rank_transpose, hrank₂]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, Module.finrank_fin_fun] at hnull
  have hker0 : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfc : f c = 0 := by
    ext a
    have ha := congrFun hc a
    simpa [f, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
  have hmem : c ∈ LinearMap.ker f := hfc
  rw [hker0, Submodule.mem_bot] at hmem
  exact fun i => congrFun hmem i
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z303 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    (p : ℕ) {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    BU p (z11 (M.map φ)) = BU p (z11 M) := by
  have hli₂ := z114 φ M hli
  have hrank : M.rank = n := by
    rw [← z97, z11, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [z81, hrank]
  unfold BU
  congr 1
  ext S
  have h1 := z38 M hli S
  have h2 := z38 (M.map φ) hli₂ S
  have hM'eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₂) else (M.map φ) i a) =
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₁) else M i a).map φ := by
    ext i a; simp only [Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [hM'eq, z81] at h2
  have heq : Module.finrank K₂ (z16 (z11 (M.map φ)) S) =
      Module.finrank K₁ (z16 (z11 M) S) := by omega
  rw [z97, z97, hrank, hrank₂, heq]
end Support

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
abbrev z0 (R : Type*) (m n : ℕ) := Finset (Fin m) × Finset (Fin n) → R
namespace z0
section Basic
variable {R : Type*} [CommRing R] {m n : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def mulA (a : z1 R m) (x : z0 R m n) : z0 R m n :=
  fun p => ∑ J ∈ p.1.powerset, a.coeff J * x (p.1 \ J, p.2)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z35 (a : z1 R m) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    mulA a x (S, I) = ∑ J ∈ S.powerset, a.coeff J * x (S \ J, I) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z54 (x : z0 R m n) : mulA (0 : z1 R m) x = 0 := by
  ext ⟨S, I⟩; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z25 (a : z1 R m) : mulA a (0 : z0 R m n) = 0 := by
  ext ⟨S, I⟩; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mulA_one (x : z0 R m n) : mulA (1 : z1 R m) x = x := by
  ext ⟨S, I⟩
  simp only [z35, z1.one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ; simp [hJ]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z79 (a b : z1 R m) (x : z0 R m n) :
    mulA (a + b) x = mulA a x + mulA b x := by
  ext ⟨S, I⟩; simp [add_mul, Finset.sum_add_distrib]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z36 (a : z1 R m) (x y : z0 R m n) :
    mulA a (x + y) = mulA a x + mulA a y := by
  ext ⟨S, I⟩; simp [mul_add, Finset.sum_add_distrib]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z102 (r : R) (a : z1 R m) (x : z0 R m n) :
    mulA (r • a) x = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_assoc]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z89 (a : z1 R m) (r : R) (x : z0 R m n) :
    mulA a (r • x) = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_left_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mulA_mul (a b : z1 R m) (x : z0 R m n) :
    mulA (a * b) x = mulA a (mulA b x) := by
  ext ⟨S, L⟩
  simp only [z35, z1.mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ y ∈ S.powerset, ∑ i ∈ y.powerset, a.coeff i * b.coeff (y \ i) * x (S \ y, L)
      = ∑ p ∈ S.powerset.sigma (fun y => y.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * x (S \ p.1, L) :=
        Finset.sum_sigma' S.powerset (fun y => y.powerset)
          (fun y i => a.coeff i * b.coeff (y \ i) * x (S \ y, L))
    _ = ∑ q ∈ S.powerset.sigma (fun y => (S \ y).powerset),
          a.coeff q.1 * (b.coeff q.2 * x ((S \ q.1) \ q.2, L)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext k
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hkS, hkI⟩, hnot⟩
              exact ⟨hkS, fun hkJ => hnot ⟨hkJ, hkI⟩⟩
            · rintro ⟨hkS, hkJ⟩
              exact ⟨⟨hkS, fun hkI => hkJ (h.2 hkI)⟩, fun h' => hkJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ y ∈ S.powerset, ∑ i ∈ (S \ y).powerset,
          a.coeff y * (b.coeff i * x ((S \ y) \ i, L)) :=
        (Finset.sum_sigma' S.powerset (fun y => (S \ y).powerset)
          (fun y i => a.coeff y * (b.coeff i * x ((S \ y) \ i, L)))).symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def mulALin (a : z1 R m) : z0 R m n →ₗ[R] z0 R m n where
  toFun := mulA a
  map_add' := z36 a
  map_smul' := z89 a
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z80 (a : z1 R m) (x : z0 R m n) :
    mulALin a x = mulA a x := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def extSign (i : Fin n) (I : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < i)).card
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma extSign_sq (i : Fin n) (I : Finset (Fin n)) : extSign i I * extSign i I = 1 := by
  simp [extSign, ← pow_add, ← two_mul, pow_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z283 (i : Fin n) (I : Finset (Fin n)) :
    extSign i (insert i I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z296 (i : Fin n) (I : Finset (Fin n)) :
    extSign i (I.erase i) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt hlt, hk⟩, hlt⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z155 {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (insert j I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd (lt_trans hij hlt) (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z113 {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∉ I) :
    extSign i (insert j I) = -extSign i I := by
  unfold extSign
  have hfilt : (insert j I).filter (· < i) = insert j (I.filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, hji⟩
      · exact ⟨Or.inr hk, hlt⟩
  have hnot : j ∉ I.filter (· < i) := fun h => hj (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z174 {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (I.erase j) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt hij), hk⟩, hlt⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z175 {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∈ I) :
    extSign i (I.erase j) = -extSign i I := by
  have h1 := z113 hji (Finset.notMem_erase j I)
  rw [Finset.insert_erase hj] at h1
  omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def eps (i : Fin n) : z0 R m n →ₗ[R] z0 R m n where
  toFun x p := if i ∈ p.2 then (extSign i p.2 : R) * x (p.1, p.2.erase i) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def iota (i : Fin n) : z0 R m n →ₗ[R] z0 R m n where
  toFun x p := if i ∉ p.2 then (extSign i p.2 : R) * x (p.1, insert i p.2) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma eps_apply (i : Fin n) (x : z0 R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    eps i x (S, I) = if i ∈ I then (extSign i I : R) * x (S, I.erase i) else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z52 (i : Fin n) (x : z0 R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    iota i x (S, I) = if i ∉ I then (extSign i I : R) * x (S, insert i I) else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma eps_mulA (i : Fin n) (a : z1 R m) (x : z0 R m n) :
    eps i (mulA a x) = mulA a (eps i x) := by
  ext ⟨S, I⟩
  simp only [eps_apply, z35]
  split_ifs with hi
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma iota_mulA (i : Fin n) (a : z1 R m) (x : z0 R m n) :
    iota i (mulA a x) = mulA a (iota i x) := by
  ext ⟨S, I⟩
  simp only [z52, z35]
  by_cases hi : i ∉ I
  · simp only [if_pos hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp [hi]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma eps_self (i : Fin n) (x : z0 R m n) : eps i (eps i x) = 0 := by
  ext ⟨S, I⟩; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma iota_self (i : Fin n) (x : z0 R m n) : iota i (iota i x) = 0 := by
  ext ⟨S, I⟩; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z259 (i j : Fin n) (x : z0 R m n) :
    eps i (eps j x) + eps j (eps i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, eps_apply]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z175 hij hi, z174 hij I, Finset.erase_right_comm]
      push_cast; ring
    · simp
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_gt hji, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z174 hji I, z175 hji hj, Finset.erase_right_comm]
      push_cast; ring
  · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [hi, hj, hj']
  · have hi' : i ∉ I.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp [hi, hj, hi']
  · simp [hi, hj]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z139 (i j : Fin n) (x : z0 R m n) :
    iota i (iota j x) + iota j (iota i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, z52]
  by_cases hi : i ∉ I <;> by_cases hj : j ∉ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∉ insert i I := by simp [ne_of_gt hij, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z113 hij hi, z155 hij I, Finset.insert_comm]
      push_cast; ring
    · simp
    · have hj' : j ∉ insert i I := by simp [ne_of_lt hji, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z155 hji I, z113 hji hj, Finset.insert_comm]
      push_cast; ring
  · push_neg at hj
    have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
    simp [hi, hj, hj']
  · push_neg at hi
    have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
    simp [hi, hj, hi']
  · simp [hi, hj]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z53 (i j : Fin n) (x : z0 R m n) :
    eps i (iota j x) + iota j (eps i x) = if i = j then x else 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, eps_apply, z52]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [if_neg (ne_of_lt hij), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_gt hij)]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', hcomm,
          z175 hij hi, z155 hij I]
      push_cast; ring
    · push_neg at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
  · rw [if_pos rfl]
    by_cases hi : i ∈ I
    · have hnot : i ∉ I.erase i := Finset.notMem_erase i I
      rw [if_pos hi, if_pos hnot, if_neg (not_not.mpr hi), add_zero,
          z296, Finset.insert_erase hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
    · have hmem : i ∈ insert i I := Finset.mem_insert_self i I
      rw [if_neg hi, if_pos hi, if_pos hmem, zero_add,
          z283, Finset.erase_insert hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
  · rw [if_neg (ne_of_gt hji), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_lt hji)]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', hcomm,
          z174 hji I, z113 hji hj]
      push_cast; ring
    · push_neg at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z202 (i j k : Fin n) (x : z0 R m n) :
    iota i (iota j (eps k x)) - eps k (iota i (iota j x)) =
      (if j = k then iota i x else 0) - (if i = k then iota j x else 0) := by
  have h1 : iota j (eps k x) = (if k = j then x else 0) - eps k (iota j x) :=
    eq_sub_of_add_eq' (z53 k j x)
  have h2 : iota i (eps k (iota j x)) =
      (if k = i then iota j x else 0) - eps k (iota i (iota j x)) :=
    eq_sub_of_add_eq' (z53 k i (iota j x))
  rw [h1, map_sub, h2]
  have hjk : (k = j) ↔ (j = k) := eq_comm
  have hik : (k = i) ↔ (i = k) := eq_comm
  by_cases h1' : j = k <;> by_cases h2' : i = k
  · simp [h1', h2']
  · have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h2', h2'']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    simp [h1', h1'', h2']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h1'', h2', h2'']
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z18 (p : ℕ) (S : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z6 (p : ℕ) (h : ℤ) (x : z0 R m n) : Prop :=
  ∀ S I, z18 p S I ≠ h → x (S, I) = 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def weightProj (p : ℕ) (h : ℤ) : z0 R m n →ₗ[R] z0 R m n where
  toFun x q := if z18 p q.1 q.2 = h then x q else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma weightProj_apply (p : ℕ) (h : ℤ) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    weightProj p h x (S, I) = if z18 p S I = h then x (S, I) else 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma isWeight_weightProj (p : ℕ) (h : ℤ) (x : z0 R m n) :
    z6 p h (weightProj p h x) := fun S I hne => by simp [hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.weightProj_eq {p : ℕ} {h : ℤ} {x : z0 R m n} (hx : z6 p h x) :
    weightProj p h x = x := by
  ext ⟨S, I⟩
  by_cases h' : z18 p S I = h
  · simp [h']
  · simp [h', hx S I h']
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.zero (p : ℕ) (h : ℤ) : z6 p h (0 : z0 R m n) := fun _ _ _ => rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.add {p h} {x y : z0 R m n} (hx : z6 p h x) (hy : z6 p h y) :
    z6 p h (x + y) := fun S I hne => by simp [hx S I hne, hy S I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.neg {p h} {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (-x) := fun S I hne => by simp [hx S I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.sub {p h} {x y : z0 R m n} (hx : z6 p h x) (hy : z6 p h y) :
    z6 p h (x - y) := fun S I hne => by simp [hx S I hne, hy S I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.smul {p h} (r : R) {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (r • x) := fun S I hne => by simp [hx S I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.sum {ι : Type*} {p h} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z6 p h (f i)) : z6 p h (∑ i ∈ s, f i) := by
  intro S I hne
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S I hne
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.mulA {p e : ℕ} {h : ℤ} {a : z1 R m} {x : z0 R m n}
    (ha : a.z14 e) (hx : z6 p h x) :
    z6 p (h + 2 * (e : ℤ)) (mulA a x) := by
  intro S I hne
  rw [z35]
  refine Finset.sum_eq_zero fun J hJ => ?_
  by_cases hJe : J.card = e
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : z18 p (S \ J) I ≠ h := by
      unfold z18 at hne ⊢
      omega
    rw [hx (S \ J) I hne', mul_zero]
  · rw [ha J hJe, zero_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.eps {p : ℕ} {h : ℤ} (i : Fin n) {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h + ((p : ℤ) - 2)) (eps i x) := by
  intro S I hne
  rw [eps_apply]
  split_ifs with hi
  · have hcard : ((I.erase i).card : ℤ) + 1 = (I.card : ℤ) := by
      have := Finset.card_erase_add_one hi
      omega
    have hne' : z18 p S (I.erase i) ≠ h := by
      unfold z18 at hne ⊢
      intro heq
      apply hne
      rw [← hcard, ← heq]
      ring
    rw [hx S (I.erase i) hne', mul_zero]
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z6.iota {p : ℕ} {h : ℤ} (i : Fin n) {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h - ((p : ℤ) - 2)) (iota i x) := by
  intro S I hne
  rw [z52]
  by_cases hi : i ∉ I
  · rw [if_pos hi]
    have hcard : ((insert i I).card : ℤ) = (I.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    have hne' : z18 p S (insert i I) ≠ h := by
      unfold z18 at hne ⊢
      intro heq
      apply hne
      rw [hcard] at heq
      rw [← heq]
      ring
    rw [hx S (insert i I) hne', mul_zero]
  · rw [if_neg hi]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z2 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    z0 R m n →ₗ[R] z0 R m n :=
  ∑ i : Fin n,
    (mulALin (z1.z3 (u i)) ∘ₗ eps i +
     (τ i) • (mulALin ((z1.z3 (u i)) ^ (p - 1)) ∘ₗ iota i))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z21 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z2 p u τ x =
      ∑ i : Fin n,
        (mulA (z1.z3 (u i)) (eps i x) +
         τ i • mulA ((z1.z3 (u i)) ^ (p - 1)) (iota i x)) := by
  simp [z2, LinearMap.sum_apply]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z49 {p : ℕ} (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R)
    {h : ℤ} {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h + (p : ℤ)) (z2 p u τ x) := by
  rw [z21]
  refine z6.sum Finset.univ _ fun i _ => z6.add ?_ ?_
  · have h1 := (hx.eps i).mulA (z1.z14.z3 (u i))
    have heq : h + ((p : ℤ) - 2) + 2 * (1 : ℕ) = h + (p : ℤ) := by push_cast; ring
    rwa [heq] at h1
  · have h2 := (hx.iota i).mulA ((z1.z14.z3 (u i)).pow (p - 1))
    have h2' := h2.smul (τ i)
    have heq : h - ((p : ℤ) - 2) + 2 * (((p - 1) * 1 : ℕ) : ℤ) = h + (p : ℤ) := by
      rw [mul_one, Nat.cast_sub hp]; push_cast; ring
    rwa [heq] at h2'
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z83 {p : ℕ} [CharP R p] (hp : p.Prime)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z2 p u τ (z2 p u τ x) = 0 := by
  let a : Fin n → z1 R m := fun i => z1.z3 (u i)
  let b : Fin n → z1 R m := fun i => τ i • (a i ^ (p - 1))
  let Dε : z0 R m n →ₗ[R] z0 R m n := ∑ i : Fin n, mulALin (a i) ∘ₗ eps i
  let Dι : z0 R m n →ₗ[R] z0 R m n := ∑ i : Fin n, mulALin (b i) ∘ₗ iota i
  have hD : z2 p u τ = Dε + Dι := by
    ext x q
    simp only [z2, Dε, Dι, b, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, z80, z102,
      Finset.sum_add_distrib]
    rfl
  have hε2 : ∀ y : z0 R m n, Dε (Dε y) = 0 := by
    intro y
    have hsum : Dε (Dε y) = ∑ q : Fin n × Fin n, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dε, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, eps_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [eps_self, z25]
    have hgt : ∑ q ∈ gtSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) =
        ∑ q ∈ ltSet, mulA (a q.1 * a q.2) (eps q.2 (eps q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (a i) (a j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← z36, z259, z25]
  have hι2 : ∀ y : z0 R m n, Dι (Dι y) = 0 := by
    intro y
    have hsum : Dι (Dι y) = ∑ q : Fin n × Fin n, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, iota_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [iota_self, z25]
    have hgt : ∑ q ∈ gtSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) =
        ∑ q ∈ ltSet, mulA (b q.1 * b q.2) (iota q.2 (iota q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (b i) (b j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← z36, z139, z25]
  have hcross : Dε (Dι x) + Dι (Dε x) = 0 := by
    have h1 : Dε (Dι x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (eps i (iota j x)) := by
      simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, eps_mulA, ← mulA_mul]
    have h2 : Dι (Dε x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (iota j (eps i x)) := by
      have h2' : Dι (Dε x) = ∑ j : Fin n, ∑ i : Fin n, mulA (b j * a i) (iota j (eps i x)) := by
        simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [z80, iota_mulA, ← mulA_mul]
      rw [h2', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (b j) (a i)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← z36, z53]
    split_ifs with hij
    · subst hij
      have hpow0 : a i * b i = 0 := by
        dsimp only [a, b]
        rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le,
            z1.z68 hp (u i), smul_zero]
      rw [hpow0, z54]
    · rw [z25]
  rw [hD]
  simp only [LinearMap.add_apply, map_add, hε2, hι2, zero_add, add_zero]
  rw [add_comm]
  exact hcross
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z19 {S : Type*} [CommRing S] (φ : R →+* S) (x : z0 R m n) : z0 S m n :=
  fun q => φ (x q)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z56 {S : Type*} [CommRing S] (φ : R →+* S)
    (x : z0 R m n) (q : Finset (Fin m) × Finset (Fin n)) :
    z19 φ x q = φ (x q) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z277 {S : Type*} [CommRing S] (φ : R →+* S) :
    z19 φ (0 : z0 R m n) = 0 := by ext q; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mapExt_add {S : Type*} [CommRing S] (φ : R →+* S) (x y : z0 R m n) :
    z19 φ (x + y) = z19 φ x + z19 φ y := by ext q; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z264 {S : Type*} [CommRing S] (φ : R →+* S) (x y : z0 R m n) :
    z19 φ (x - y) = z19 φ x - z19 φ y := by ext q; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z48 {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (x : z0 R m n) :
    z19 φ (r • x) = φ r • z19 φ x := by ext q; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mapExt_mulA {S : Type*} [CommRing S] (φ : R →+* S)
    (a : z1 R m) (x : z0 R m n) :
    z19 φ (mulA a x) = mulA (z1.map φ a) (z19 φ x) := by
  ext ⟨I, J⟩; simp [map_sum, map_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mapExt_eps {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : z0 R m n) :
    z19 φ (eps i x) = eps i (z19 φ x) := by
  ext ⟨I, J⟩; simp only [z56, eps_apply]; split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma mapExt_iota {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : z0 R m n) :
    z19 φ (iota i x) = iota i (z19 φ x) := by
  ext ⟨I, J⟩; simp only [z56, z52]; split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z47 {S : Type*} [CommRing S] (φ : R →+* S) {p : ℕ} {h : ℤ}
    {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (z19 φ x) := fun I J hne => by simp [hx I J hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z31 {S : Type*} [CommRing S] (φ : R →+* S)
    (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z19 φ (z2 p u τ x) =
      z2 p (fun i a => φ (u i a)) (fun i => φ (τ i)) (z19 φ x) := by
  rw [z21, z21]
  ext ⟨I, J⟩
  simp only [z56, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_add, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrFun (mapExt_mulA φ (z1.z3 (u i)) (eps i x)) (I, J)
  have h2 := congrFun (mapExt_mulA φ ((z1.z3 (u i)) ^ (p - 1)) (iota i x)) (I, J)
  simp only [z56, mapExt_eps, mapExt_iota, z1.z92, map_pow] at h1 h2
  rw [h1, h2]
end Basic
end z0
section CohomologyDefs
variable {R : Type*} [CommRing R] {m n : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z28 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (x : z0 R m n) : Prop :=
  z0.z6 p h x ∧ D x = 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z5 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (x : z0 R m n) : Prop :=
  ∃ y : z0 R m n, z0.z6 p (h - (p : ℤ)) y ∧ D y = x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z8 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) : Prop :=
  ∀ x : z0 R m n, z28 p D h x → z5 p D h x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z55 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) : Prop :=
  ∃ x : z0 R m n, z28 p D h x ∧ ¬ z5 p D h x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z78 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) :
    ¬ z8 p D h ↔ z55 p D h := by
  unfold z8 z55
  push_neg
  rfl
end CohomologyDefs

section CycleBoundary
variable {R : Type*} [CommRing R] {m n p : ℕ} {D : z0 R m n →ₗ[R] z0 R m n} {h : ℤ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.zero : z28 p D h (0 : z0 R m n) :=
  ⟨z0.z6.zero p h, map_zero D⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.add {x y : z0 R m n} (hx : z28 p D h x) (hy : z28 p D h y) :
    z28 p D h (x + y) :=
  ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.neg {x : z0 R m n} (hx : z28 p D h x) :
    z28 p D h (-x) :=
  ⟨hx.1.neg, by rw [map_neg, hx.2, neg_zero]⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.sub {x y : z0 R m n} (hx : z28 p D h x) (hy : z28 p D h y) :
    z28 p D h (x - y) :=
  ⟨hx.1.sub hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.smul (r : R) {x : z0 R m n} (hx : z28 p D h x) :
    z28 p D h (r • x) :=
  ⟨hx.1.smul r, by rw [map_smul, hx.2, smul_zero]⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z28.sum {ι : Type*} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z28 p D h (f i)) :
    z28 p D h (∑ i ∈ s, f i) :=
  ⟨z0.z6.sum s f (fun i hi => (hf i hi).1),
   by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (hf i hi).2⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.zero : z5 p D h (0 : z0 R m n) :=
  ⟨0, z0.z6.zero p (h - (p : ℤ)), map_zero D⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.add {x y : z0 R m n} (hx : z5 p D h x) (hy : z5 p D h y) :
    z5 p D h (x + y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux + uy, hux.add huy, map_add D ux uy⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.neg {x : z0 R m n} (hx : z5 p D h x) :
    z5 p D h (-x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg, map_neg D u⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.sub {x y : z0 R m n} (hx : z5 p D h x) (hy : z5 p D h y) :
    z5 p D h (x - y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux - uy, hux.sub huy, map_sub D ux uy⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.smul (r : R) {x : z0 R m n} (hx : z5 p D h x) :
    z5 p D h (r • x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨r • u, hu.smul r, map_smul D r u⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.sum {ι : Type*} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z5 p D h (f i)) :
    z5 p D h (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (z5.zero (p := p) (D := D) (h := h))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.isWeight
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    {x : z0 R m n} (hx : z5 p D h x) :
    z0.z6 p h x := by
  rcases hx with ⟨y, hy, rfl⟩
  have h1 := hD_wt (h - (p : ℤ)) y hy
  rwa [sub_add_cancel] at h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z5.isCycle
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    {x : z0 R m n} (hx : z5 p D h x) :
    z28 p D h x :=
  ⟨hx.isWeight hD_wt, by rcases hx with ⟨y, _, rfl⟩; exact hD_sq y⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z265 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (z : z0 R m n) :
    Ideal R :=
  { add_mem' {a b} ha hb := by
      show z5 p D h ((a + b) • z)
      rw [add_smul]
      exact ha.add hb
    carrier := {r : R | z5 p D h (r • z)}
    zero_mem' := by
      show z5 p D h ((0 : R) • z)
      rw [zero_smul]
      exact z5.zero
    smul_mem' c {a} ha := by
      show z5 p D h ((c • a) • z)
      rw [smul_eq_mul, mul_smul]
      exact ha.smul c }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z195 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ)
    (z : z0 R m n) {r : R} :
    r ∈ z265 p D h z ↔ z5 p D h (r • z) := Iff.rfl
end CycleBoundary
section FieldExt
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z33 {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : ℕ}
    (ρ : L →ₗ[K] K) (y : z0 L m n) : z0 K m n :=
  fun q => ρ (y q)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z275 {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n p : ℕ} {h : ℤ} (ρ : L →ₗ[K] K) {y : z0 L m n} (hy : z0.z6 p h y) :
    z0.z6 p h (z33 ρ y) := fun S I hne => by
  simp only [z33, hy S I hne, map_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z249 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (a : z1 K m) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.mulA (z1.map φ a) y) = z0.mulA a (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.z35, z1.map_coeff, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsmul : φ (a.coeff J) * y (S \ J, I) = (a.coeff J) • y (S \ J, I) := rfl
  rw [hsmul, map_smul, smul_eq_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma retractExt_eps {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.eps i y) = z0.eps i (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.eps_apply]
  by_cases hi : i ∈ I
  · rw [if_pos hi, if_pos hi]
    have hsmul : ((z0.extSign i I : ℤ) : L) * y (S, I.erase i) =
        ((z0.extSign i I : ℤ) : K) • y (S, I.erase i) := by
      show _ = φ ((z0.extSign i I : ℤ) : K) * y (S, I.erase i)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [if_neg hi, if_neg hi, map_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma retractExt_iota {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.iota i y) = z0.iota i (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.z52]
  by_cases hi : i ∉ I
  · rw [if_pos hi, if_pos hi]
    have hsmul : ((z0.extSign i I : ℤ) : L) * y (S, insert i I) =
        ((z0.extSign i I : ℤ) : K) • y (S, insert i I) := by
      show _ = φ ((z0.extSign i I : ℤ) : K) * y (S, insert i I)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [if_neg hi, if_neg hi, map_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z250 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} (u : Fin n → Fin m → K) (τ : Fin n → K) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.z2 p (fun i a => φ (u i a)) (fun i => φ (τ i)) y) =
        z0.z2 p u τ (z33 ρ y) := by
  intro _ ρ
  rw [z0.z21, z0.z21]
  ext ⟨S, I⟩
  simp only [z33, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ρ (z0.mulA (z1.z3 (fun a => φ (u i a))) (z0.eps i y) (S, I)) =
      z0.mulA (z1.z3 (u i)) (z0.eps i (z33 ρ y)) (S, I) := by
    rw [← z1.z92 φ (u i)]
    have := congrFun (z249 φ (z1.z3 (u i)) (z0.eps i y) ρ) (S, I)
    simpa only [z33, retractExt_eps φ i y ρ] using this
  have h2 : ρ (φ (τ i) * z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I)) =
      τ i * z0.mulA ((z1.z3 (u i)) ^ (p - 1))
        (z0.iota i (z33 ρ y)) (S, I) := by
    have hsmul : φ (τ i) * z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I) =
        (τ i) • z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I) := rfl
    rw [hsmul, map_smul, smul_eq_mul, ← z1.z92 φ (u i), ← map_pow]
    congr 1
    have := congrFun (z249 φ ((z1.z3 (u i)) ^ (p - 1)) (z0.iota i y) ρ)
      (S, I)
    simpa only [z33, retractExt_iota φ i y ρ] using this
  rw [h1, h2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z208 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} {u : Fin n → Fin m → K} {τ : Fin n → K} {h : ℤ}
    (hz : z55 p (z0.z2 p u τ) h) :
    z55 p (z0.z2 p (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  rcases hz with ⟨x, hx_cyc, hx_nbdry⟩
  refine ⟨z0.z19 φ x, ?_, ?_⟩
  · refine ⟨z0.z47 φ hx_cyc.1, ?_⟩
    rw [← z0.z31 φ p u τ x, hx_cyc.2, z0.z277]
  · rintro ⟨y, hy_wt, hy_eq⟩
    let b := Module.Basis.ofVectorSpace K L
    have h1ne : b.repr (1 : L) ≠ 0 := by
      intro h0
      have : (1 : L) = 0 := by
        simpa [h0] using (b.repr.symm_apply_apply (1 : L)).symm
      exact one_ne_zero this
    obtain ⟨α, hα⟩ : ∃ α, b.repr (1 : L) α ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact h1ne (Finsupp.ext hall)
    let ρ : L →ₗ[K] K := (b.repr (1 : L) α)⁻¹ • b.coord α
    have hρ1 : ρ (1 : L) = 1 := by
      simp only [ρ, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
      exact inv_mul_cancel₀ hα
    have hρ_retract : z33 ρ (z0.z19 φ x) = x := by
      ext q
      simp only [z33, z0.z56]
      have hsmul : φ (x q) = (x q) • (1 : L) := by
        show φ (x q) = φ (x q) * 1
        rw [mul_one]
      rw [hsmul, map_smul, hρ1, smul_eq_mul, mul_one]
    apply hx_nbdry
    refine ⟨z33 ρ y, z275 ρ hy_wt, ?_⟩
    rw [← z250 φ u τ y ρ, hy_eq, hρ_retract]
end FieldExt
section Lemma3
variable {R R' : Type*} [CommRing R] [CommRing R'] {m n p : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z122 (π : R →+* R') (hπ : Function.Surjective π)
    {h : ℤ} {x' : z0 R' m n} (hx' : z0.z6 p h x') :
    ∃ x : z0 R m n, z0.z6 p h x ∧ z0.z19 π x = x' := by
  let x : z0 R m n := fun q =>
    if z0.z18 p q.1 q.2 = h then Classical.choose (hπ (x' q)) else 0
  refine ⟨x, ?_, ?_⟩
  · intro S I hne
    simp [x, hne]
  · ext ⟨S, I⟩
    simp only [z0.z56, x]
    split_ifs with hwt
    · exact Classical.choose_spec (hπ (x' (S, I)))
    · rw [map_zero, hx' S I hwt]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z98 (π : R →+* R') (l : R)
    (hker : RingHom.ker π = Ideal.span {l})
    {h : ℤ} {x : z0 R m n} (hx : z0.z6 p h x)
    (h0 : z0.z19 π x = 0) :
    ∃ y : z0 R m n, z0.z6 p h y ∧ x = l • y := by
  have hdvd : ∀ q, ∃ r : R, x q = l * r := by
    intro q
    have hq : x q ∈ RingHom.ker π := by
      rw [RingHom.mem_ker]
      exact congrFun h0 q
    rw [hker, Ideal.mem_span_singleton] at hq
    exact hq
  let y : z0 R m n := fun q =>
    if z0.z18 p q.1 q.2 = h then Classical.choose (hdvd q) else 0
  refine ⟨y, ?_, ?_⟩
  · intro S I hne
    simp [y, hne]
  · ext ⟨S, I⟩
    simp only [Pi.smul_apply, smul_eq_mul, y]
    split_ifs with hwt
    · exact Classical.choose_spec (hdvd (S, I))
    · rw [mul_zero, hx S I hwt]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z148 (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    {x y : z0 R m n} (hxy : l • x = l • y) : x = y := by
  ext q
  have h1 : l * (x q - y q) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact congrFun hxy q
  exact sub_eq_zero.mp (hl_reg _ h1)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z173
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {h : ℤ}
    (hh : z8 p D h)
    (hhp : z8 p D (h + (p : ℤ))) :
    z8 p D' h := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  intro x' hx'
  obtain ⟨x, hx_wt, hx_map⟩ := z122 π hπ hx'.1
  have hDx_map : z0.z19 π (D x) = 0 := by
    rw [hcomm, hx_map, hx'.2]
  obtain ⟨w, hw_wt, hDx_eq⟩ :=
    z98 π l hker (hD_wt h x hx_wt) hDx_map
  have hDw : D w = 0 := by
    apply z148 l hl_reg
    rw [smul_zero, ← map_smul, ← hDx_eq, hD_sq]
  have hw_bdry : z5 p D (h + (p : ℤ)) w := hhp w ⟨hw_wt, hDw⟩
  rcases hw_bdry with ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : z28 p D h (x - l • u) := by
    refine ⟨hx_wt.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDx_eq, hDu, sub_self]
  rcases hh (x - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
  rw [← hcomm, hDy, z0.z264, z0.z48, hπl, zero_smul, sub_zero, hx_map]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z168
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {b : ℤ} {w z : z0 R m n}
    (hvan : z8 p D (b - (p : ℤ)))
    (hz_wt : z0.z6 p (b - (p : ℤ)) z)
    (hDz : D z = l • w) :
    z28 p D' (b - (p : ℤ)) (z0.z19 π z) ∧
      ∀ r : R, z5 p D' (b - (p : ℤ)) (π r • z0.z19 π z) ↔
        z5 p D b (r • w) := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  refine ⟨⟨z0.z47 π hz_wt, ?_⟩, ?_⟩
  · rw [← hcomm, hDz, z0.z48, hπl, zero_smul]
  · intro r
    constructor
    · rintro ⟨y', hy'_wt, hDy'⟩
      obtain ⟨y, hy_wt, hy_map⟩ := z122 π hπ hy'_wt
      have hDy_wt : z0.z6 p (b - (p : ℤ)) (D y) := by
        have h1 := hD_wt ((b - (p : ℤ)) - (p : ℤ)) y hy_wt
        rwa [sub_add_cancel] at h1
      have hdiff_wt : z0.z6 p (b - (p : ℤ)) (r • z - D y) :=
        (hz_wt.smul r).sub hDy_wt
      have hdiff_map : z0.z19 π (r • z - D y) = 0 := by
        rw [z0.z264, z0.z48, hcomm, hy_map, hDy', sub_self]
      obtain ⟨u, hu_wt, hu_eq⟩ := z98 π l hker hdiff_wt hdiff_map
      refine ⟨u, hu_wt, ?_⟩
      apply z148 l hl_reg
      rw [← map_smul, ← hu_eq, map_sub, map_smul, hDz, hD_sq, sub_zero, smul_comm]
    · rintro ⟨u, hu_wt, hDu⟩
      have hcyc : z28 p D (b - (p : ℤ)) (r • z - l • u) := by
        refine ⟨(hz_wt.smul r).sub (hu_wt.smul l), ?_⟩
        rw [map_sub, map_smul, map_smul, hDz, hDu, smul_comm, sub_self]
      rcases hvan (r • z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
      refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
      rw [← hcomm, hDy, z0.z264, z0.z48, z0.z48,
        hπl, zero_smul, sub_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z239
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {b : ℤ} {w : z0 R m n}
    (hvan : z8 p D (b - (p : ℤ)))
    (hlw : z5 p D b (l • w)) :
    ∃ z : z0 R m n,
      z0.z6 p (b - (p : ℤ)) z ∧
      D z = l • w ∧
      z28 p D' (b - (p : ℤ)) (z0.z19 π z) ∧
      ∀ r : R, z5 p D' (b - (p : ℤ)) (π r • z0.z19 π z) ↔
        z5 p D b (r • w) := by
  rcases hlw with ⟨z, hz_wt, hDz⟩
  have hann := z168 π hπ l hl_reg hker D D' hD_wt hD_sq hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hDz, hann.1, hann.2⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z254
    (π : R →+* R') (l : R) (hl_ker : π l = 0)
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {h : ℤ} {z w : z0 R m n}
    (hvan : z8 p D h)
    (hz : z0.z6 p h z)
    (hDz : D z = l • w)
    (hnot : ¬ z5 p D' h (z0.z19 π z)) :
    ¬ z5 p D (h + (p : ℤ)) w := by
  rintro ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : z28 p D h (z - l • u) := by
    refine ⟨hz.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDz, hDu, sub_self]
  rcases hvan (z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  apply hnot
  refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
  rw [← hcomm, hDy, z0.z264, z0.z48, hl_ker, zero_smul, sub_zero]
end Lemma3
section PolyGrading
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z26 {K : Type*} [CommRing K] {σ : Type*} (e : σ →₀ ℕ) :
    (0 : MvPolynomial σ K).coeff e = 0 := by
  rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z101 {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f + g).coeff e = f.coeff e + g.coeff e := by
  exact MvPolynomial.coeff_add e f g
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z271 {K : Type*} [CommRing K] {σ : Type*}
    (f : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (-f).coeff e = -f.coeff e := by
  have h := z101 (-f) f e
  rw [neg_add_cancel, z26] at h
  exact eq_neg_of_add_eq_zero_left h.symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma poly_coeff_sub {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f - g).coeff e = f.coeff e - g.coeff e := by
  rw [sub_eq_add_neg, z101, z271, ← sub_eq_add_neg]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z9 (K : Type*) [CommRing K] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z180 (K : Type*) [CommRing K] (d : ℕ) (c : K) :
    z9 K d (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z9]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z199 (K : Type*) [CommRing K] (d : ℕ) :
    z9 K d (MvPolynomial.X (0 : Fin (d + 1))) = 0 := by
  simp [z9]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z107 (K : Type*) [CommRing K] (d : ℕ) (i : Fin d) :
    z9 K d (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [z9]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z231 (K : Type*) [CommRing K] (d : ℕ) (g : MvPolynomial (Fin d) K) :
    z9 K d (MvPolynomial.rename Fin.succ g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, z107]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z59 (K : Type*) [CommRing K] (d : ℕ) :
    Function.Surjective (z9 K d) :=
  fun g => ⟨MvPolynomial.rename Fin.succ g, z231 K d g⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z128 {d : ℕ} (e' : Fin d →₀ ℕ) :
    Finsupp.mapDomain Fin.succ e' (0 : Fin (d + 1)) = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i hi
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z129 {d : ℕ} (e' : Fin d →₀ ℕ) (i : Fin d) :
    Finsupp.mapDomain Fin.succ e' i.succ = e' i :=
  Finsupp.mapDomain_apply_of_injective (Fin.succ_injective d) e' i
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z196 {d : ℕ} (e' : Fin d →₀ ℕ) :
    (Finsupp.mapDomain Fin.succ e').sum (fun _ k => k) = e'.sum (fun _ k => k) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z156 {K : Type*} [CommRing K] {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) K) (e' : Fin d →₀ ℕ) :
    (z9 K d f).coeff e' = f.coeff (Finsupp.mapDomain Fin.succ e') := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [z9, MvPolynomial.eval₂Hom_monomial]
    let gvar : Fin (d + 1) → MvPolynomial (Fin d) K :=
      Fin.cases (motive := fun _ => MvPolynomial (Fin d) K) 0 MvPolynomial.X
    by_cases h0 : e 0 = 0
    · let e₀ : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have he : e = Finsupp.mapDomain Fin.succ e₀ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, z128]
        · intro j
          rw [z129]
          exact (Finsupp.comapDomain_apply Fin.succ e _ j).symm
      have hprod : e.prod (fun i k => gvar i ^ k) = MvPolynomial.monomial e₀ (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        have hsupp : e.support = e₀.support.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          ext i
          simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hi
            refine Fin.cases (fun h => absurd h0 h) (fun j hj => ⟨j, hj, rfl⟩) i hi
          · rintro ⟨j, hj, rfl⟩
            exact hj
        conv_lhs => rw [hsupp, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [gvar, e₀, Finsupp.comapDomain_apply]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e₀ = e' ↔ e = Finsupp.mapDomain Fin.succ e' := by
        constructor
        · rintro rfl; exact he
        · intro h
          ext j
          rw [Finsupp.comapDomain_apply, h, z129]
      by_cases h1 : e₀ = e'
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    · have h0mem : (0 : Fin (d + 1)) ∈ e.support := Finsupp.mem_support_iff.mpr h0
      have hprod0 : e.prod (fun i k => gvar i ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero h0mem ?_
        simp [gvar, zero_pow h0]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod0, mul_zero, z26, MvPolynomial.coeff_monomial]
      have hne : e ≠ Finsupp.mapDomain Fin.succ e' := by
        intro heq
        apply h0
        rw [heq, z128]
      rw [if_neg hne]
  | add p q hp hq =>
    rw [map_add, z101, z101, hp, hq]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z109 (K : Type*) [CommRing K] (d : ℕ) :
    RingHom.ker (z9 K d) = Ideal.span {MvPolynomial.X (0 : Fin (d + 1))} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    have hpos : ∀ e ∈ f.support, 1 ≤ e 0 := by
      intro e he
      by_contra hlt
      have h0 : e 0 = 0 := by omega
      let e' : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have hmap : Finsupp.mapDomain Fin.succ e' = e := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, z128]
        · intro j; rw [z129, Finsupp.comapDomain_apply]
      have hcoeff0 : f.coeff e = 0 := by
        rw [← hmap, ← z156, hf, z26]
      exact (Finsupp.mem_support_iff.mp he) hcoeff0
    let g : MvPolynomial (Fin (d + 1)) K :=
      ∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (f.coeff e)
    refine ⟨g, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have heq : Finsupp.single (0 : Fin (d + 1)) 1 + (e - Finsupp.single 0 1) = e := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hi : (0 : Fin (d + 1)) = i
      · subst hi
        have h1 := hpos e he
        rw [if_pos rfl]
        omega
      · rw [if_neg hi]
        omega
    rw [heq]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact z199 K d
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z96 {K : Type*} [CommRing K] {σ : Type*} (i : σ)
    (f : MvPolynomial σ K) (h : MvPolynomial.X i * f = 0) : f = 0 := by
  ext e
  rw [z26]
  have h1 : (MvPolynomial.X i * f).coeff (Finsupp.single i 1 + e) = f.coeff e := by
    rw [MvPolynomial.X, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single i 1, e)]
    · simp [MvPolynomial.coeff_monomial]
    · rintro ⟨a, b⟩ hab hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with ha
      · exfalso
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        subst ha
        have hb : b = e := add_left_cancel hab
        subst hb
        rfl
      · simp
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [← h1, h, z26]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z167 {K : Type*} [CommRing K] {σ : Type*} {p : ℕ} [CharP K p] :
    CharP (MvPolynomial σ K) p :=
  ⟨fun n => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := K)), MvPolynomial.C_eq_zero,
      CharP.cast_eq_zero_iff K p n]⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z10 {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.sum (fun _ k => k) ≠ b → f.coeff e = 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.zero {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) :
    z10 b (0 : MvPolynomial σ K) := fun e _ => z26 e
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.C {K : Type*} [CommRing K] {σ : Type*} (c : K) :
    z10 0 (MvPolynomial.C c : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0; simp at he
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.X {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    z10 1 (MvPolynomial.X i : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_X]
  split_ifs with h1
  · subst h1; simp at he
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.add {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    {f g : MvPolynomial σ K} (hf : z10 b f) (hg : z10 b g) :
    z10 b (f + g) := fun e he => by
  rw [z101, hf e he, hg e he, add_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.smul {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    (c : K) {f : MvPolynomial σ K} (hf : z10 b f) :
    z10 b (c • f) := fun e he => by
  rw [MvPolynomial.coeff_smul, hf e he, smul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z10.mul {K : Type*} [CommRing K] {σ : Type*} {a b : ℕ}
    {f g : MvPolynomial σ K} (hf : z10 a f) (hg : z10 b g) :
    z10 (a + b) (f * g) := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
    rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  by_cases ha : p.1.sum (fun _ k => k) = a
  · have hb : p.2.sum (fun _ k => k) ≠ b := by omega
    rw [hg p.2 hb, mul_zero]
  · rw [hf p.1 ha, zero_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z232 {K : Type*} [CommRing K] {d b : ℕ}
    {f : MvPolynomial (Fin (d + 1)) K} (hf : z10 b f) :
    z10 b (z9 K d f) := by
  intro e' he'
  rw [z156]
  apply hf
  rwa [z196]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z108 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) : Prop :=
  ∀ S I e, (x (S, I)).coeff e ≠ 0 → I.card + 2 * (e.sum fun _ k => k) = j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z75 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) : z0 (MvPolynomial (Fin d) K) m n :=
  fun q =>
    ∑ e ∈ (x q).support.filter (fun e => q.2.card + 2 * (e.sum fun _ k => k) = j),
      MvPolynomial.monomial e ((x q).coeff e)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z44 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) (S : Finset (Fin m)) (I : Finset (Fin n))
    (e : Fin d →₀ ℕ) :
    (z75 j x (S, I)).coeff e =
      if I.card + 2 * (e.sum fun _ k => k) = j then (x (S, I)).coeff e else 0 := by
  simp only [z75, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j
  · rw [if_pos hj]
    by_cases hmem : e ∈ (x (S, I)).support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hj⟩) hnot
    · have h0 : (x (S, I)).coeff e = 0 := by
        simpa [Finsupp.mem_support_iff] using hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun hbe => hmem (hbe ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ e := fun hbe => hj (hbe ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z197 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z108 j (z75 j x) := by
  intro S I e hne
  rw [z44] at hne
  by_contra h
  exact hne (if_neg h)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z108.jProj_eq {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z75 j x = x := by
  ext ⟨S, I⟩ e
  rw [z44]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hx S I e hne)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z207 {K : Type*} [CommRing K] {d m n p : ℕ} {h : ℤ} (j : ℕ)
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z0.z6 p h x) :
    z0.z6 p h (z75 j x) := by
  intro S I hne
  ext e
  rw [z44, hx S I hne, z26, ite_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) :
    z75 j (0 : z0 (MvPolynomial (Fin d) K) m n) = 0 := by
  ext ⟨S, I⟩ e
  simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_add {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (x + y) = z75 j x + z75 j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.add_apply, z101, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_neg {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (-x) = -z75 j x := by
  ext ⟨S, I⟩ e
  simp only [Pi.neg_apply, z271, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_sub {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (x - y) = z75 j x - z75 j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.sub_apply, poly_coeff_sub, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_sum {K : Type*} [CommRing K] {d m n : ℕ} {ι : Type*} (j : ℕ)
    (s : Finset ι) (f : ι → z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (∑ i ∈ s, f i) = ∑ i ∈ s, z75 j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [jProj_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, jProj_add, ih]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma exists_sum_jProj {K : Type*} [CommRing K] {d m n : ℕ}
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    ∃ J : ℕ, x = ∑ j ∈ Finset.range J, z75 j x := by
  let M : ℕ := Finset.univ.sup fun q : Finset (Fin m) × Finset (Fin n) =>
    (x q).support.sup fun e => q.2.card + 2 * (e.sum fun _ k => k)
  refine ⟨M + 1, ?_⟩
  ext ⟨S, I⟩ e
  rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  simp only [z44]
  by_cases h0 : (x (S, I)).coeff e = 0
  · rw [h0]
    symm
    refine Finset.sum_eq_zero fun j _ => by simp
  · have hmem_supp : e ∈ (x (S, I)).support := Finsupp.mem_support_iff.mpr h0
    have hle1 : I.card + 2 * (e.sum fun _ k => k) ≤
        (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) :=
      Finset.le_sup (f := fun e' => I.card + 2 * (e'.sum fun _ k => k)) hmem_supp
    have hle2 : (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) ≤ M :=
      Finset.le_sup (f := fun q : Finset (Fin m) × Finset (Fin n) =>
        (x q).support.sup fun e' => q.2.card + 2 * (e'.sum fun _ k => k))
        (Finset.mem_univ (S, I))
    have hlt : I.card + 2 * (e.sum fun _ k => k) < M + 1 := Nat.lt_succ_of_le (le_trans hle1 hle2)
    rw [Finset.sum_eq_single (I.card + 2 * (e.sum fun _ k => k))]
    · simp
    · intro b _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z257 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (a : z1 K m) (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.mulA (z1.map MvPolynomial.C a) (z75 j x) =
      z75 j (z0.mulA (z1.map MvPolynomial.C a) x) := by
  ext ⟨S, I⟩ e
  simp only [z0.z35, z1.map_coeff, z44, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]
  split_ifs with hj
  · rfl
  · simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_eps {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.eps i (z75 j x) = z75 (j + 1) (z0.eps i x) := by
  ext ⟨S, I⟩ e
  simp only [z0.eps_apply, z44]
  by_cases hi : i ∈ I
  · rw [if_pos hi, if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, z44]
    have hcard : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
    have hiff : (I.erase i).card + 2 * (e.sum fun _ k => k) = j ↔
        I.card + 2 * (e.sum fun _ k => k) = j + 1 := by omega
    by_cases h1 : (I.erase i).card + 2 * (e.sum fun _ k => k) = j
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero]
  · rw [if_neg hi, if_neg hi, z26, ite_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_zero_eps {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 0 (z0.eps i x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z44, z0.eps_apply, Pi.zero_apply, z26]
  by_cases hi : i ∈ I
  · have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hne : I.card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [if_neg hne]
  · rw [if_neg hi, z26, ite_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_iota_succ {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.iota i (z75 (j + 1) x) = z75 j (z0.iota i x) := by
  ext ⟨S, I⟩ e
  simp only [z0.z52, z44]
  by_cases hi : i ∉ I
  · rw [if_pos hi, if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, z44]
    have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
    have hiff : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1 ↔
        I.card + 2 * (e.sum fun _ k => k) = j := by omega
    by_cases h1 : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero]
  · rw [if_neg hi, if_neg hi, z26, ite_self]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma iota_jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.iota i (z75 0 x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z0.z52, Pi.zero_apply, z26]
  by_cases hi : i ∉ I
  · rw [if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, z44]
    have hpos : 0 < (insert i I).card := Finset.card_pos.mpr ⟨i, Finset.mem_insert_self i I⟩
    have hne : (insert i I).card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · rw [if_neg hi, z26]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z151 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    l • z75 j x = z75 (j + 2) (l • x) := by
  ext ⟨S, I⟩ e
  simp only [Pi.smul_apply, smul_eq_mul, z44, MvPolynomial.coeff_mul]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j + 2
  · rw [if_pos hj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) = j := by omega
      rw [if_pos hj2]
    · rw [hl p.1 h1, zero_mul, zero_mul]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) ≠ j := by omega
      rw [if_neg hj2, mul_zero]
    · rw [hl p.1 h1, zero_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z136 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ} (hj : j < 2)
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (l • x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z44, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z26]
  split_ifs with he
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have hne1 : p.1.sum (fun _ k => k) ≠ 1 := by omega
    rw [hl p.1 hne1, zero_mul]
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z108.smul_homog1 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z108 (j + 2) (l • x) := by
  rw [← hx.jProj_eq, z151 j hl x]
  exact z197 (j + 2) (l • x)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z125 {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ (z75 j x) =
      z75 (j + 1) (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [z0.z21, z0.z21, jProj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jProj_add]
  have h1 : z0.mulA (z1.z3 (fun a => MvPolynomial.C (u i a)))
      (z0.eps i (z75 j x)) =
      z75 (j + 1) (z0.mulA (z1.z3 (fun a => MvPolynomial.C (u i a)))
        (z0.eps i x)) := by
    rw [← z1.z92 MvPolynomial.C (u i), jProj_eps, z257]
  have h2 : τ i • z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
      (z0.iota i (z75 j x)) =
      z75 (j + 1) (τ i • z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
        (z0.iota i x)) := by
    cases j with
    | zero =>
      rw [iota_jProj_zero, z0.z25, smul_zero,
        z136 (by omega : 0 + 1 < 2) (hτ i)]
    | succ k =>
      rw [← z1.z92 MvPolynomial.C (u i), ← map_pow,
        jProj_iota_succ, z257, z151 k (hτ i)]
  rw [h1, h2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z256 {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 0 (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) = 0 := by
  rw [z0.z21, jProj_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [jProj_add, ← z1.z92 MvPolynomial.C (u i), ← z257,
    jProj_zero_eps, z0.z25, zero_add,
    z136 (by omega : 0 < 2) (hτ i)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z108.z2 {K : Type*} [CommRing K] {d m n p j : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z108 (j + 1) (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [← hx.jProj_eq, z125 j u τ hτ x]
  exact z197 (j + 1) _
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z297 {K : Type*} [CommRing K] {d m n j : ℕ}
    {x : z0 (MvPolynomial (Fin (d + 1)) K) m n} (hx : z108 j x) :
    z108 j (z0.z19 (z9 K d) x) := by
  intro S I e' hne
  simp only [z0.z56, z156] at hne
  have h1 := hx S I (Finsupp.mapDomain Fin.succ e') hne
  rwa [z196] at h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma jProj_isBoundary {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {h : ℤ} {x : z0 (MvPolynomial (Fin d) K) m n}
    (hx : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h x) :
    z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h (z75 j x) := by
  rcases hx with ⟨y, hy_wt, rfl⟩
  cases j with
  | zero =>
    rw [z256 u τ hτ y]
    exact z5.zero
  | succ k =>
    exact ⟨z75 k y, z207 k hy_wt, z125 k u τ hτ y⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z141 {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {h : ℤ} {z : z0 (MvPolynomial (Fin d) K) m n}
    (hz : z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h z)
    (hnb : ¬ z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h z) :
    ∃ j : ℕ,
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let z' := z75 j z
      z28 p D h z' ∧
      z108 j z' ∧
      ¬ z5 p D h z' ∧
      ∀ l : MvPolynomial (Fin d) K, z10 1 l →
        z5 p D h (l • z) → z5 p D h (l • z') := by
  let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
  obtain ⟨J, hsum⟩ := exists_sum_jProj z
  have hex : ∃ j ∈ Finset.range J, ¬ z5 p D h (z75 j z) := by
    by_contra hall
    push_neg at hall
    apply hnb
    rw [hsum]
    exact z5.sum (Finset.range J) (fun j => z75 j z) hall
  rcases hex with ⟨j, _, hj_nb⟩
  refine ⟨j, ?_, z197 j z, hj_nb, ?_⟩
  · refine ⟨z207 j hz.1, ?_⟩
    show D (z75 j z) = 0
    rw [z125 j u τ hτ z, hz.2, jProj_zero]
  · intro l hl hlb
    show z5 p D h (l • z75 j z)
    rw [z151 j hl z]
    exact jProj_isBoundary (j + 2) u τ hτ hlb
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z185 {K : Type*} [CommRing K] {d m n p jw : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin (d + 1)) K)
    (hτ : ∀ i, z10 1 (τ i))
    {b : ℤ} {w : z0 (MvPolynomial (Fin (d + 1)) K) m n}
    (hjw : z108 jw w)
    (hvan : z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) (b - (p : ℤ)))
    (hlw : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
      ((MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w)) :
    let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
    let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a)) (fun i => z9 K d (τ i))
    ∃ z : z0 (MvPolynomial (Fin (d + 1)) K) m n,
      z0.z6 p (b - (p : ℤ)) z ∧
      z108 (jw + 1) z ∧
      D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w ∧
      z28 p D' (b - (p : ℤ)) (z0.z19 (z9 K d) z) ∧
      z108 (jw + 1) (z0.z19 (z9 K d) z) ∧
      ∀ r : MvPolynomial (Fin (d + 1)) K,
        z5 p D' (b - (p : ℤ)) (z9 K d r • z0.z19 (z9 K d) z) ↔
          z5 p D b (r • w) := by
  let _ : CharP (MvPolynomial (Fin (d + 1)) K) p := z167
  let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
  let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a)) (fun i => z9 K d (τ i))
  rcases hlw with ⟨z₀, hz₀_wt, hDz₀⟩
  let z := z75 (jw + 1) z₀
  have hz_wt : z0.z6 p (b - (p : ℤ)) z := z207 (jw + 1) hz₀_wt
  have hz_j : z108 (jw + 1) z := z197 (jw + 1) z₀
  have hDz : D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w := by
    show D (z75 (jw + 1) z₀) = _
    rw [z125 (jw + 1) u τ hτ z₀, hDz₀]
    exact (hjw.smul_homog1 (z10.X (0 : Fin (d + 1)))).jProj_eq
  have hcomm : ∀ x, z0.z19 (z9 K d) (D x) = D' (z0.z19 (z9 K d) x) := by
    intro x
    have h1 := z0.z31 (z9 K d) p
      (fun i a => MvPolynomial.C (u i a)) τ x
    simpa only [z180] using h1
  have hann := z168
    (z9 K d) (z59 K d)
    (MvPolynomial.X (0 : Fin (d + 1))) (z96 (0 : Fin (d + 1)))
    (z109 K d)
    D D'
    (fun h' x hx => z0.z49 hp.one_le _ _ hx)
    (fun x => z0.z83 hp _ _ x)
    hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hz_j, hDz, hann.1, z297 hz_j, hann.2⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z220 {K : Type*} [CommRing K] {m n j : ℕ}
    {x : z0 (MvPolynomial (Fin 0) K) m n} (hj : z108 j x) (hx : x ≠ 0) :
    j ≤ n ∧ ∀ S I, x (S, I) ≠ 0 → I.card = j := by
  have hcard : ∀ S I, x (S, I) ≠ 0 → I.card = j := by
    intro S I hSI
    have hex : ∃ e : Fin 0 →₀ ℕ, (x (S, I)).coeff e ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hSI
      ext e
      rw [hall e, z26]
    rcases hex with ⟨e, he⟩
    have he0 : e = 0 := Finsupp.ext fun i => i.elim0
    have h1 := hj S I e he
    rw [he0, Finsupp.sum_zero_index, mul_zero, add_zero] at h1
    exact h1
  refine ⟨?_, hcard⟩
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  rw [← hcard S I hSI]
  exact Finset.card_le_univ I |>.trans (by simp)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z258 {K : Type*} [CommRing K] {m n p : ℕ} {h : ℤ}
    {x : z0 (MvPolynomial (Fin 0) K) m n}
    (hj : z108 n x) (hw : z0.z6 p h x) (hx : x ≠ 0) :
    ((p : ℤ) - 2) * (n : ℤ) ≤ h := by
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  have hI : I.card = n := (z220 hj hx).2 S I hSI
  have hwt : z0.z18 p S I = h := by
    by_contra hne
    exact hSI (hw S I hne)
  rw [← hwt, z0.z18, hI]
  linarith [Nat.cast_nonneg (α := ℤ) S.card]
end PolyGrading
end z145
end
