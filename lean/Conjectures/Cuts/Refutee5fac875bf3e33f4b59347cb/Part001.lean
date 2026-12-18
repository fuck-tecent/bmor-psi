import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace Erdos789
open scoped Finset
def IsSubsetSumSeparatingCard (n m : ℕ) : Prop :=
  ∀ A : Finset ℤ, #A = n → ∃ B : Finset ℤ, B ⊆ A ∧ m ≤ #B ∧
    (∀ᵉ (T ⊆ B) (S ⊆ B), S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)

/-- The subset sum threshold $h(n)$, for each positive $n$, is the maximal separating
cardinality of subset sums for $n$. -/
noncomputable def subsetSumThreshold (n : ℕ): ℕ :=
  sSup { m | IsSubsetSumSeparatingCard n m }

end Erdos789
section



















open Erdos789 Filter
open scoped Asymptotics


def SeparatesSizes (B : Finset ℤ) : Prop :=
  ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
    ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

lemma SeparatesSizes.of_subset {A B : Finset ℤ} (hA : SeparatesSizes A) (hBA : B ⊆ A) :
    SeparatesSizes B :=
  fun T hT S hS => hA T (hT.trans hBA) S (hS.trans hBA)


def HasCapacityBound (A : Finset ℤ) (k : ℕ) : Prop :=
  ∀ B ⊆ A, SeparatesSizes B → B.card ≤ k

lemma HasCapacityBound.threshold_le {A : Finset ℤ} {k : ℕ} (h : HasCapacityBound A k) :
    subsetSumThreshold A.card ≤ k := by
  unfold subsetSumThreshold
  apply csSup_le'
  intro m hm
  obtain ⟨B, hBA, hmB, hB⟩ := hm A rfl
  exact hmB.trans (h B hBA hB)
end




section
open Matrix


def SqTwRough (L r : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → b ≤ L → Nat.Coprime b r

theorem SqTwRough_one (L : ℕ) : SqTwRough L 1 :=
  fun _ _ _ => Nat.coprime_one_right _

theorem SqTwRough_mul {L a b : ℕ} (ha : SqTwRough L a) (hb : SqTwRough L b) :
    SqTwRough L (a * b) :=
  fun k hk hkL => (ha k hk hkL).mul_right (hb k hk hkL)

theorem SqTwRough_dvd {L a b : ℕ} (ha : SqTwRough L a) (hd : b ∣ a) :
    SqTwRough L b :=
  fun k hk hkL => Nat.Coprime.of_dvd_right hd (ha k hk hkL)

theorem SqTwRough_of_primes {L r : ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → p ≤ L → ¬p ∣ r) : SqTwRough L r := by
  intro b hb hbL
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := b.gcd r) hn
  exact h p hp ((Nat.le_of_dvd hb (hd.trans (Nat.gcd_dvd_left b r))).trans hbL)
    (hd.trans (Nat.gcd_dvd_right b r))


theorem SqTwKernel_card {U V : Type*} [AddGroup U] [AddGroup V]
    (f : U →+ V) (hf : Function.Surjective f) :
    Nat.card f.ker * Nat.card V = Nat.card U := by
  have eq := f.ker.card_mul_index
  rwa [AddSubgroup.index_ker, f.range_eq_top_of_surjective hf, AddSubgroup.card_top] at eq

theorem SqTwKernel_card_zmod {U : Type*} [AddGroup U] {m : ℕ}
    (f : U →+ ZMod m) (hf : Function.Surjective f) :
    Nat.card f.ker * m = Nat.card U := by
  simpa only [Nat.card_zmod] using SqTwKernel_card f hf

theorem SqTwCoprime_annihilators {V : Type*} [AddGroup V] {a b : ℕ}
    (hc : Nat.Coprime a b) {v : V} (ha : a • v = 0) (hb : b • v = 0) : v = 0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb)
  rw [hc.gcd_eq_one] at hd
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd



theorem SqTwFactor {U V T : Type*} [AddGroup U] [AddGroup V] [AddGroup T]
    (f : U →+ V) (hf : Function.Surjective f) (χ : U →+ T) {b : ℕ}
    (hb : ∀ x, b • χ x = 0) (hc : Nat.Coprime b (Nat.card f.ker)) :
    ∃! ψ : V →+ T, ψ.comp f = χ := by
  have hk : f.ker ≤ χ.ker := by
    intro x hx
    apply SqTwCoprime_annihilators hc (hb x)
    have h : Nat.card f.ker • (⟨x, hx⟩ : f.ker) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    have hz : Nat.card f.ker • x = 0 := congrArg Subtype.val h
    rw [← map_nsmul, hz, map_zero]
  let ψ := f.liftOfSurjective hf (G₃ := T) ⟨χ, hk⟩
  have hp : ψ.comp f = χ := by
    exact AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨ψ, hp, ?_⟩
  intro ψ' hψ'
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun (hψ'.trans hp.symm) x

section
variable {ι κ : Type*} [Fintype ι]


def SqTwRows (A : Matrix ι κ ℤ) : Submodule ℤ (κ → ℤ) :=
  Aᵀ.mulVecLin.range

theorem SqTwRows_mem {A : Matrix ι κ ℤ} {x : κ → ℤ} :
    x ∈ SqTwRows A ↔ ∃ z, z ᵥ* A = x := by
  simp only [SqTwRows, LinearMap.mem_range, mulVecLin_apply, mulVec_transpose]

theorem SqTwRows_row (A : Matrix ι κ ℤ) (i : ι) : A i ∈ SqTwRows A := by
  classical
  refine SqTwRows_mem.mpr ⟨Pi.single i 1, ?_⟩
  ext j
  simp [vecMul, single_dotProduct]


abbrev SqTwQuot (A : Matrix ι κ ℤ) := (κ → ℤ) ⧸ SqTwRows A

theorem SqTwQuot_card [DecidableEq ι] (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Nat.card (SqTwQuot A) = A.det.natAbs := by
  let f := Aᵀ.mulVecLin
  have hi : Function.Injective f :=
    Matrix.mulVec_injective_of_det_ne_zero (by rwa [det_transpose])
  have eq := Submodule.natAbs_det_equiv (SqTwRows A) (LinearEquiv.ofInjective f hi)
  change (LinearMap.det f).natAbs = Nat.card (SqTwQuot A) at eq
  rw [← eq, show f = toLin' Aᵀ from (Matrix.toLin'_apply' _).symm,
    LinearMap.det_toLin', det_transpose]

theorem SqTwQuot_finite [DecidableEq ι] (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Finite (SqTwQuot A) := by
  apply (Nat.card_pos_iff.mp _).2
  rw [SqTwQuot_card A hA]
  exact Int.natAbs_pos.mpr hA

variable [Fintype κ]


def SqTwEval (m : ℕ) (u : κ → ℤ) : (κ → ℤ) →+ ZMod m where
  toFun x := ((x ⬝ᵥ u : ℤ) : ZMod m)
  map_zero' := by simp
  map_add' x y := by simp only [add_dotProduct, Int.cast_add]

theorem SqTwEval_apply (m : ℕ) (u x : κ → ℤ) :
    SqTwEval m u x = ((x ⬝ᵥ u : ℤ) : ZMod m) := rfl


def SqTwKills (A : Matrix ι κ ℤ) (m : ℕ) (u : κ → ℤ) : Prop :=
  ∀ i, (m : ℤ) ∣ (A *ᵥ u) i

theorem SqTwKills_iff {A : Matrix ι κ ℤ} {m : ℕ} {u : κ → ℤ} :
    SqTwKills A m u ↔ SqTwRows A ≤ (SqTwEval m u).toIntLinearMap.ker := by
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := SqTwRows_mem.mp hx
    change (((z ᵥ* A ⬝ᵥ u : ℤ) : ZMod m)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← dotProduct_mulVec]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  · intro h i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h (SqTwRows_row A i))


def SqTwProjection {A : Matrix ι κ ℤ} {m : ℕ} {u : κ → ℤ} (h : SqTwKills A m u) :
    SqTwQuot A →+ ZMod m :=
  ((SqTwRows A).liftQ (SqTwEval m u).toIntLinearMap (SqTwKills_iff.mp h)).toAddMonoidHom

theorem SqTwProjection_apply {A : Matrix ι κ ℤ} {m : ℕ} {u : κ → ℤ}
    (h : SqTwKills A m u) (x : κ → ℤ) :
    SqTwProjection h (Submodule.Quotient.mk x) = SqTwEval m u x := rfl


def SqTwPrimitive (m : ℕ) (u : κ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → ∃ i, ¬ (p : ℤ) ∣ u i

theorem SqTwEval_surjective {m : ℕ} {u : κ → ℤ} (hm : 0 < m)
    (hp : SqTwPrimitive m u) : Function.Surjective (SqTwEval m u) := by
  classical
  let H := (SqTwEval m u).range
  let d := Nat.card H
  have h : d * H.index = m := H.card_mul_index.trans (Nat.card_zmod m)
  have hd : (d : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (left_ne_zero_of_mul
    (show d * H.index ≠ 0 by rw [h]; exact hm.ne'))
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.index_eq_one.mp
  by_contra hi
  obtain ⟨p, hprime, hpi⟩ := Nat.exists_prime_and_dvd hi
  obtain ⟨i, hui⟩ := hp p hprime (h ▸ dvd_mul_of_dvd_right hpi d)
  have hu : (u i : ZMod m) ∈ H :=
    ⟨Pi.single i 1, by simp [SqTwEval_apply, single_dotProduct]⟩
  have hz : d • (⟨_, hu⟩ : H) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
  have hu' : d • (u i : ZMod m) = 0 := congrArg Subtype.val hz
  have hdv : (m : ℤ) ∣ (d : ℤ) * u i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
    exact hu'
  have hmul : (d : ℤ) * H.index = (m : ℤ) := by exact_mod_cast h
  rw [← hmul, mul_dvd_mul_iff_left hd] at hdv
  exact hui ((Int.natCast_dvd_natCast.mpr hpi).trans hdv)

theorem SqTwProjection_surjective {A : Matrix ι κ ℤ} {m : ℕ} {u : κ → ℤ}
    (h : SqTwKills A m u) (hm : 0 < m) (hp : SqTwPrimitive m u) :
    Function.Surjective (SqTwProjection h) := by
  intro y
  obtain ⟨x, rfl⟩ := SqTwEval_surjective hm hp y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem SqTwProjection_ker_card [DecidableEq ι] {A : Matrix ι ι ℤ} {m r : ℕ}
    {u : ι → ℤ} (h : SqTwKills A m u) (hm : 0 < m) (hp : SqTwPrimitive m u)
    (hA : A.det ≠ 0) (hd : A.det.natAbs = m * r) :
    Nat.card (SqTwProjection h).ker = r := by
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [SqTwKernel_card_zmod _ (SqTwProjection_surjective h hm hp),
    SqTwQuot_card A hA, hd, mul_comm]

end
end




section
open Matrix



def SqTwAdjoin {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ)
    (D : Matrix κ κ ℤ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ :=
  fromBlocks A 0 B D


def SqTwPut (κ : Type*) {ι : Type*} : (ι → ℤ) →ₗ[ℤ] ((ι ⊕ κ) → ℤ) where
  toFun x := Sum.elim x 0
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

theorem SqTwPut_apply (κ : Type*) {ι : Type*} (x : ι → ℤ) :
    SqTwPut κ x = Sum.elim x 0 := rfl

theorem SqTwPut_dot (κ : Type*) [Fintype κ] {ι : Type*} [Fintype ι]
    (x : ι → ℤ) (u : ι ⊕ κ → ℤ) :
    SqTwPut κ x ⬝ᵥ u = x ⬝ᵥ (u ∘ Sum.inl) := by
  simp [dotProduct, Fintype.sum_sum_type, SqTwPut_apply]

theorem SqTwPut_length (κ : Type*) [Fintype κ] {ι : Type*} [Fintype ι]
    (x : ι → ℤ) :
    ∑ i, (SqTwPut κ x i).natAbs = ∑ i, (x i).natAbs := by
  simp [Fintype.sum_sum_type, SqTwPut_apply]

section
variable {ι κ : Type*}

theorem SqTwAdjoin_row (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    (i : ι) : (SqTwAdjoin A B D) (Sum.inl i) = SqTwPut κ (A i) := by
  funext j
  cases j <;> rfl

variable [Fintype ι] [Fintype κ]

theorem SqTwAdjoin_mem (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    {x : ι → ℤ} (hx : x ∈ SqTwRows A) :
    SqTwPut κ x ∈ SqTwRows (SqTwAdjoin A B D) := by
  obtain ⟨z, rfl⟩ := SqTwRows_mem.mp hx
  refine SqTwRows_mem.mpr ⟨SqTwPut κ z, ?_⟩
  simp only [SqTwAdjoin, SqTwPut_apply, vecMul_fromBlocks, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_vecMul, vecMul_zero, add_zero]

theorem SqTwAdjoin_reflect [DecidableEq κ] (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ)
    (D : Matrix κ κ ℤ) (hD : D.det ≠ 0) {x : ι → ℤ} :
    SqTwPut κ x ∈ SqTwRows (SqTwAdjoin A B D) ↔ x ∈ SqTwRows A := by
  refine ⟨?_, SqTwAdjoin_mem A B D⟩
  intro hx
  obtain ⟨z, hz⟩ := SqTwRows_mem.mp hx
  simp only [SqTwAdjoin, SqTwPut_apply, vecMul_fromBlocks, vecMul_zero, zero_add] at hz
  have hh : z ∘ Sum.inr = (0 : κ → ℤ) := by
    apply Matrix.mulVec_injective_of_det_ne_zero (M := Dᵀ) (by rwa [det_transpose])
    rw [mulVec_transpose, mulVec_zero]
    exact (Sum.elim_eq_iff.mp hz).2
  rw [hh, zero_vecMul, add_zero] at hz
  exact SqTwRows_mem.mpr ⟨z ∘ Sum.inl, (Sum.elim_eq_iff.mp hz).1⟩


def SqTwInclude (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    SqTwQuot A →ₗ[ℤ] SqTwQuot (SqTwAdjoin A B D) :=
  (SqTwRows A).mapQ (SqTwRows _) (SqTwPut κ) (fun _ hx => SqTwAdjoin_mem A B D hx)

theorem SqTwInclude_mk (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    (x : ι → ℤ) : SqTwInclude A B D (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk (SqTwPut κ x) := rfl

theorem SqTwInclude_injective [DecidableEq κ] (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ)
    (D : Matrix κ κ ℤ) (hD : D.det ≠ 0) :
    Function.Injective (SqTwInclude A B D) := by
  intro x y he
  rw [← sub_eq_zero, ← map_sub] at he
  rw [← sub_eq_zero]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (SqTwRows A) (x - y)
  rw [← hz, SqTwInclude_mk, Submodule.Quotient.mk_eq_zero, SqTwAdjoin_reflect A B D hD] at he
  rwa [← hz, Submodule.Quotient.mk_eq_zero]

theorem SqTwKills_adjoin_iff (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ)
    (D : Matrix κ κ ℤ) (m : ℕ) (u : ι → ℤ) (v : κ → ℤ) :
    SqTwKills (SqTwAdjoin A B D) m (Sum.elim u v) ↔
      SqTwKills A m u ∧ ∀ i, (m : ℤ) ∣ (B *ᵥ u + D *ᵥ v) i := by
  simp only [SqTwKills, SqTwAdjoin, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, Sum.forall, Sum.elim_inl, Sum.elim_inr]

omit [Fintype ι] [Fintype κ] in
theorem SqTwPrimitive_left {m : ℕ} {u : ι → ℤ} (hu : SqTwPrimitive m u)
    (v : κ → ℤ) : SqTwPrimitive m (Sum.elim u v) := by
  intro p hp hpm
  obtain ⟨i, hi⟩ := hu p hp hpm
  exact ⟨Sum.inl i, hi⟩

variable [DecidableEq ι] [DecidableEq κ]

theorem SqTwAdjoin_det (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (SqTwAdjoin A B D).det = A.det * D.det := det_fromBlocks_zero₁₂ _ _ _

theorem SqTwAdjoin_card (A : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) :
    Nat.card (SqTwQuot (SqTwAdjoin A B D)) = Nat.card (SqTwQuot A) * D.det.natAbs := by
  rw [SqTwQuot_card _ (by rw [SqTwAdjoin_det]; exact mul_ne_zero hA hD),
    SqTwAdjoin_det, Int.natAbs_mul, SqTwQuot_card _ hA]


theorem SqTwExtend_solve (D : Matrix κ κ ℤ) {m : ℕ}
    (hc : Nat.Coprime m D.det.natAbs) (w : κ → ℤ) :
    ∃ v : κ → ℤ, ∀ i, (m : ℤ) ∣ (w + D *ᵥ v) i := by
  obtain ⟨a, b, hab⟩ := (show IsCoprime (m : ℤ) D.det from
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hc))
  refine ⟨(-b) • (D.adjugate *ᵥ w), fun i => ?_⟩
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨a * w i, ?_⟩
  linear_combination -(w i) * hab

theorem SqTwExtend_unique (D : Matrix κ κ ℤ) {m : ℕ}
    (hc : Nat.Coprime m D.det.natAbs) {w v v' : κ → ℤ}
    (h : ∀ i, (m : ℤ) ∣ (w + D *ᵥ v) i)
    (h' : ∀ i, (m : ℤ) ∣ (w + D *ᵥ v') i) :
    ∀ i, (m : ℤ) ∣ v i - v' i := by
  have hz : ∀ j, (m : ℤ) ∣ (D *ᵥ (v - v')) j := by
    intro j
    rw [mulVec_sub]
    simpa only [Pi.add_apply, Pi.sub_apply, add_sub_add_left_eq_sub] using
      dvd_sub (h j) (h' j)
  have hc' : IsCoprime (m : ℤ) D.det :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hc)
  intro i
  have he : (m : ℤ) ∣ (D.adjugate *ᵥ D *ᵥ (v - v')) i :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hz j) _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at he
  exact hc'.dvd_of_dvd_mul_left he



structure SqTwLocal (A : Matrix ι ι ℤ) (m L : ℕ) (u : ι → ℤ) : Prop where
  pos : 0 < m
  det_ne : A.det ≠ 0
  kills : SqTwKills A m u
  primitive : SqTwPrimitive m u
  order : ∃ r, A.det.natAbs = m * r ∧ SqTwRough L r

theorem SqTwLocal_kernel {A : Matrix ι ι ℤ} {m L : ℕ} {u : ι → ℤ}
    (h : SqTwLocal A m L u) : SqTwRough L (Nat.card (SqTwProjection h.kills).ker) := by
  obtain ⟨r, hr, hrough⟩ := h.order
  rwa [SqTwProjection_ker_card h.kills h.pos h.primitive h.det_ne hr]

theorem SqTwLocal_extend {A : Matrix ι ι ℤ} {m L : ℕ} {u : ι → ℤ}
    (h : SqTwLocal A m L u) (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    (hD : D.det ≠ 0) (hr : SqTwRough L D.det.natAbs)
    (hc : Nat.Coprime m D.det.natAbs) :
    ∃ v : κ → ℤ, SqTwLocal (SqTwAdjoin A B D) m L (Sum.elim u v) := by
  obtain ⟨v, hv⟩ := SqTwExtend_solve D hc (B *ᵥ u)
  refine ⟨v, h.pos, ?_, (SqTwKills_adjoin_iff ..).mpr ⟨h.kills, hv⟩,
    SqTwPrimitive_left h.primitive v, ?_⟩
  · rw [SqTwAdjoin_det]
    exact mul_ne_zero h.det_ne hD
  · obtain ⟨r, he, hr'⟩ := h.order
    exact ⟨r * D.det.natAbs, by rw [SqTwAdjoin_det, Int.natAbs_mul, he, mul_assoc],
      SqTwRough_mul hr' hr⟩

theorem SqTwLocal_graph {A : Matrix ι ι ℤ} {m L : ℕ} {u : ι → ℤ}
    (h : SqTwLocal A m L u) (C : Matrix κ ι ℤ) :
    SqTwLocal (SqTwAdjoin A (-C) 1) m L (Sum.elim u (C *ᵥ u)) := by
  refine ⟨h.pos, ?_, (SqTwKills_adjoin_iff ..).mpr ⟨h.kills, ?_⟩,
    SqTwPrimitive_left h.primitive _, ?_⟩
  · simpa only [SqTwAdjoin_det, det_one, mul_one] using h.det_ne
  · intro i
    simp [neg_mulVec]
  · simpa only [SqTwAdjoin_det, det_one, mul_one] using h.order

end
end




section
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] {m q r d : ℕ}

def sqMPull (f : G →+ ZMod m) (q : ℕ) : AddSubgroup (G × ℤ) := {
  carrier := {p | (p.2:ZMod m) = (q:ZMod m) * f p.1}, add_mem' := by
    rintro ⟨x,n⟩ ⟨y,k⟩ (hn : (n:ZMod m) = (q:ZMod m)*f x) (hk : (k:ZMod m) = (q:ZMod m)*f y)
    simp [hn,hk,mul_add]
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨x,n⟩ (hn : (n:ZMod m) = (q:ZMod m)*f x)
    simp [hn] }

def sqMPullL (f : G →+ ZMod m) (q : ℕ) : sqMPull f q →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.val.2) (fun _ _ => rfl)

def sqMPullY (f : G →+ ZMod m) (q : ℕ) : sqMPull f q :=
  ⟨(0,m),by change ((m:ℤ):ZMod m) = (q:ZMod m)*f 0; simp⟩

lemma sqMPullY_label (f : G →+ ZMod m) (q : ℕ) :
    sqMPullL f q (sqMPullY f q) = (m:ℤ) := rfl

variable {f : G →+ ZMod m}

lemma sqMPullL_surj (hf : Function.Surjective f) (hq : Nat.Coprime q m) :
    Function.Surjective (sqMPullL f q) := by
  intro n
  let u := ZMod.unitOfCoprime q hq
  obtain ⟨x,hx⟩ := hf ((↑(u⁻¹):ZMod m)*(n:ZMod m))
  have he : (n:ZMod m) = (q:ZMod m) * f x := by
    rw [hx,←mul_assoc]
    change _ = ((↑u:ZMod m) * ↑(u⁻¹)) * _
    rw [Units.mul_inv,one_mul]
  exact ⟨⟨(x,n),he⟩,rfl⟩

def sqMPullKernel (f : G →+ ZMod m) (hq : Nat.Coprime q m) :
    (sqMPullL f q).ker ≃ f.ker where
  toFun x := ⟨x.val.val.1,by
    have he : (x.val.val.2:ZMod m) = (q:ZMod m)*f x.val.val.1 := x.val.property
    have hz : x.val.val.2 = 0 := x.property
    rw [hz,Int.cast_zero] at he
    exact (ZMod.unitOfCoprime q hq).isUnit.mul_right_eq_zero.mp he.symm⟩
  invFun x := ⟨⟨(x.val,0),by
    change ((0:ℤ):ZMod m) = (q:ZMod m)*f x.val
    rw [AddMonoidHom.mem_ker.mp x.property,Int.cast_zero,mul_zero]⟩,rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Eq.symm (show x.val.val.2 = 0 from x.property))
  right_inv _ := rfl

def sqMPullInc (f : G →+ ZMod m) (he : q = d*r) : sqMPull f r →+ sqMPull f q where
  toFun x := ⟨(x.val.1,(d:ℤ)*x.val.2),by
    have hx : (x.val.2:ZMod m) = (r:ZMod m)*f x.val.1 := x.property
    change (((d:ℤ)*x.val.2:ℤ):ZMod m) = (q:ZMod m)*f x.val.1
    rw [Int.cast_mul,Int.cast_natCast,hx,he,Nat.cast_mul,mul_assoc]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [mul_add]

lemma sqMPullInc_label (f : G →+ ZMod m) (he : q = d*r) (x : sqMPull f r) :
    sqMPullL f q (sqMPullInc f he x) = (d:ℤ)*sqMPullL f r x := rfl

lemma sqMPullInc_unit (f : G →+ ZMod m) (he : q = d*r) :
    sqMPullInc f he (sqMPullY f r) = d • sqMPullY f q := by
  apply Subtype.ext
  change ((0:G),(d:ℤ)*m) = d • ((0:G),(m:ℤ))
  simp

end



section
open Filter

section

variable {α β κ a b : ℝ} {t : ℕ}

noncomputable def SqMdQ (α : ℝ) (t : ℕ) := ⌊(t:ℝ)^α⌋₊

noncomputable def SqMdB (α : ℝ) (t : ℕ) := ⌈(SqMdQ α t:ℝ)^(1/100:ℝ)⌉₊

noncomputable def SqMdT (t : ℕ) := (Real.log (t:ℝ))^5

lemma SqMdPower_eventually (ha : 0 < a) (K : ℝ) :
    ∀ᶠ t : ℕ in atTop, K ≤ (t:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop K

lemma SqMdLog_eventually (K : ℝ) : ∀ᶠ t : ℕ in atTop, K ≤ Real.log (t:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

lemma SqMdPolylog (ha : 0 < a) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log (t:ℝ))^n ≤ (t:ℝ)^a := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (n:ℝ) ha).const_mul_left K).def
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh] with t ht
  change ‖K * (Real.log (t:ℝ))^(n:ℝ)‖ ≤ 1 * ‖(t:ℝ)^a‖ at ht
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul] at ht
  exact (le_abs_self _).trans ht

lemma SqMdPower_compare (hab : a < b) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log (t:ℝ))^n * (t:ℝ)^a ≤ (t:ℝ)^b := by
  filter_upwards [SqMdPolylog (sub_pos.mpr hab) K n, eventually_gt_atTop (0:ℕ)] with t h ht
  rw [Real.rpow_sub (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).mp h

lemma SqMdPower_const (hab : a < b) (K : ℝ) :
    ∀ᶠ t : ℕ in atTop, K * (t:ℝ)^a ≤ (t:ℝ)^b := by
  simpa only [pow_zero,mul_one] using SqMdPower_compare hab K 0

lemma SqMdExp_poly (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^K ≤ Real.exp (SqMdT t) := by
  filter_upwards [SqMdLog_eventually K, SqMdLog_eventually 1, eventually_gt_atTop (0:ℕ)]
    with t hk hl ht
  rw [← Real.exp_log (pow_pos (show (0:ℝ) < t by positivity) K), Real.log_pow,
    Real.exp_le_exp, SqMdT]
  exact (mul_le_mul_of_nonneg_right hk (by linarith)).trans
    ((pow_two (Real.log (t:ℝ))).ge.trans (pow_le_pow_right₀ hl (by decide : 2 ≤ 5)))

lemma SqMdQ_bounds (hα : 0 < α) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^(α/2) ≤ (SqMdQ α t:ℝ) ∧
      (t:ℝ)^α ≤ 2*SqMdQ α t ∧ (SqMdQ α t:ℝ) ≤ (t:ℝ)^α := by
  filter_upwards [SqMdPower_const (show α/2 < α by linarith) 2,
    SqMdPower_eventually hα 2] with t ha ht
  have hh : (t:ℝ)^α < (SqMdQ α t:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨by linarith, by linarith, Nat.floor_le (by positivity)⟩

lemma SqMdB_bounds (hα : 0 < α) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^(α/200) ≤ (SqMdB α t:ℝ) ∧
      (SqMdB α t:ℝ) ≤ 2*(t:ℝ)^(α/100) ∧ 2 ≤ SqMdB α t ∧ SqMdB α t ≤ SqMdQ α t := by
  filter_upwards [SqMdQ_bounds hα, SqMdPower_eventually (show 0 < α/200 by linarith) 2,
    eventually_ge_atTop (1:ℕ)] with t hq ht ht'
  have ht'' : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have hh : (1:ℝ) ≤ (t:ℝ)^(α/100) := Real.one_le_rpow ht'' (by linarith)
  have hc : (1:ℝ) ≤ SqMdQ α t :=
    (Real.one_le_rpow ht'' (show 0 ≤ α/2 by linarith)).trans hq.1
  have hl : (t:ℝ)^(α/200) ≤ (SqMdB α t:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show α/200 = (α/2)*(1/100) by ring, Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hq.1 (by norm_num)
  refine ⟨hl,?_,by exact_mod_cast ht.trans hl,?_⟩
  · have hh' : (SqMdQ α t:ℝ)^(1/100:ℝ) ≤ (t:ℝ)^(α/100) := by
      rw [show α/100 = α*(1/100) by ring, Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hq.2.2 (by norm_num)
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  · apply Nat.ceil_le.mpr
    exact (Real.rpow_le_rpow_of_exponent_le hc (by norm_num : (1/100:ℝ) ≤ 1)).trans
      (Real.rpow_one _).le

end
end





section
open Finset
open scoped BigOperators Classical

variable {B H M j l p k : ℕ}

def sqMPeriod (B p : ℕ) := (p-1)/B+1
def sqMPoint (B k r : ℕ) := k*B+r+1
def sqMPort (B H j k : ℕ) : Finset ℕ :=
  (range B).filter fun r => r % (k+1) = j % (k+1) ∧ sqMPoint B k r ≤ H

def sqMJump (B H j : ℕ) :=
  (∏ r ∈ range B, (r+1))^3 *
    ∏ k ∈ range (H/B+1), ∏ r ∈ sqMPort B H j k, sqMPoint B k r

def sqMSteps (B H n : ℕ) := ∏ j ∈ range n, sqMJump B H j

lemma sqMJump_pos (B H j : ℕ) : 0 < sqMJump B H j := by
  unfold sqMJump
  refine Nat.mul_pos (pow_pos (prod_pos fun i _ => by omega) _) ?_
  exact prod_pos fun _ _ => prod_pos fun _ _ => Nat.succ_pos _

lemma sqMSteps_pos (B H j : ℕ) : 0 < sqMSteps B H j :=
  prod_pos fun i _ => sqMJump_pos B H i

lemma sqMSteps_zero (B H : ℕ) : sqMSteps B H 0 = 1 := by simp [sqMSteps]

lemma sqMSteps_succ (B H j : ℕ) :
    sqMSteps B H (j+1) = sqMSteps B H j * sqMJump B H j := prod_range_succ _ _

lemma sqMSteps_dvd (B H : ℕ) (hj : j ≤ l) : sqMSteps B H j ∣ sqMSteps B H l :=
  prod_dvd_prod_of_subset _ _ _ (range_mono hj)

lemma sqMJump_coprime (h : SqTwRough H M) (hB : B ≤ H) (j : ℕ) :
    Nat.Coprime (sqMJump B H j) M := by
  apply Nat.Coprime.mul_left
  · apply Nat.Coprime.pow_left
    exact Nat.Coprime.prod_left fun i hi => h _ (Nat.succ_pos _) ((mem_range.mp hi).trans_le hB)
  · apply Nat.Coprime.prod_left
    intro k _
    exact Nat.Coprime.prod_left fun i hi => h _ (Nat.succ_pos _) (mem_filter.mp hi).2.2

lemma sqMSteps_coprime (h : SqTwRough H M) (hB : B ≤ H) (j : ℕ) :
    Nat.Coprime (sqMSteps B H j) M :=
  Nat.Coprime.prod_left fun _ _ => sqMJump_coprime h hB _

lemma sqMPort_bound (B H j k : ℕ) : (sqMPort B H j k).card ≤ B/(k+1)+1 := by
  let f (i : ℕ) := i/(k+1)
  rw [← card_range (B/(k+1)+1)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hh : i/(k+1) ≤ B/(k+1) := Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le
    exact mem_range.mpr (Nat.lt_succ_of_le hh)
  · intro i hi r hr he
    have hv := Nat.mod_add_div i (k+1)
    have hw := Nat.mod_add_div r (k+1)
    change i/(k+1) = r/(k+1) at he
    rw [he,(mem_filter.mp hi).2.1,← (mem_filter.mp hr).2.1] at hv
    exact hv.symm.trans hw

lemma sqMNext_mod (j r k : ℕ) : ∃ i, j ≤ i ∧ i < j+(k+1) ∧ r % (k+1) = i % (k+1) := by
  have hr := Nat.mod_lt r (by omega : 0 < k+1)
  have hj := Nat.mod_lt j (by omega : 0 < k+1)
  have he := Nat.mod_add_div j (k+1)
  by_cases h : j % (k+1) ≤ r % (k+1)
  · refine ⟨r % (k+1)+(k+1)*(j/(k+1)),by omega,by omega,?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  · refine ⟨r % (k+1)+(k+1)*(j/(k+1)+1),?_,?_,?_⟩
    · rw [mul_add,mul_one]; omega
    · rw [mul_add,mul_one]; omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

lemma sqMJump_hits (hB : 0 < B) (hp : 0 < p) (h : p ≤ H) (j : ℕ) :
    ∃ i, j ≤ i ∧ i < j+sqMPeriod B p ∧ p ∣ sqMJump B H i := by
  let k := (p-1)/B
  let r := (p-1) % B
  obtain ⟨i,hi,hu,he⟩ := sqMNext_mod j r k
  have hk : k ∈ range (H/B+1) := mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (by omega : p-1 ≤ H)))
  have hr : r ∈ range B := mem_range.mpr (Nat.mod_lt _ hB)
  have hv : sqMPoint B k r = p := by
    unfold sqMPoint k r
    rw [mul_comm,add_comm _ ((p-1) % B),Nat.mod_add_div]
    omega
  have ha : r ∈ sqMPort B H i k := mem_filter.mpr ⟨hr,he,hv.le.trans h⟩
  refine ⟨i,hi,hu,dvd_mul_of_dvd_right ?_ _⟩
  exact dvd_trans (hv ▸ dvd_rfl : p ∣ sqMPoint B k r)
    (dvd_trans (dvd_prod_of_mem _ ha) (dvd_prod_of_mem _ hk))

end



section
open Finset
open scoped BigOperators ComplexConjugate Classical

section

variable {ι κ K : Type*} [Fintype ι] [Fintype κ]

theorem SqMdExpectProd [AddCommMonoid K] [Module ℚ≥0 K] (f : ι × κ → K) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ f

theorem SqMdExpectPi [DecidableEq ι] [Field K] [CharZero K] (f : ι → κ → K) :
    (𝔼 x : ι → κ, ∏ i, f i (x i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ, Fintype.prod_sum]

theorem SqMdExpectPow [Field K] [CharZero K] (ι : Type*) [Fintype ι] [DecidableEq ι] (f : κ → K) :
    (𝔼 x : ι → κ, ∏ i, f (x i)) = (𝔼 j, f j) ^ Fintype.card ι := by
  simpa only [prod_const, card_univ] using SqMdExpectPi (fun _ : ι => f)

theorem SqMdExpectConj (f : ι → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem SqMdExpectNorm (f : ι → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem SqMdExpectNormSq (f : ι → ℂ) :
    (↑(‖𝔼 i, f i‖ ^ 2) : ℂ) = 𝔼 i, 𝔼 j, f i * conj (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, SqMdExpectConj,
    Fintype.expect_mul_expect]


noncomputable def SqMdInd (P : Prop) : ℝ := if P then 1 else 0

lemma SqMdInd_one {P : Prop} (h : P) : SqMdInd P = 1 := ite_eq_left h

lemma SqMdInd_zero {P : Prop} (h : ¬P) : SqMdInd P = 0 := ite_eq_right h

lemma SqMdInd_nonneg (P : Prop) : 0 ≤ SqMdInd P := by unfold SqMdInd; split <;> norm_num

lemma SqMdInd_le (P : Prop) : SqMdInd P ≤ 1 := by unfold SqMdInd; split <;> norm_num

lemma SqMdInd_mono {P Q : Prop} (h : P → Q) : SqMdInd P ≤ SqMdInd Q := by
  by_cases hp : P
  · rw [SqMdInd_one hp, SqMdInd_one (h hp)]
  · rw [SqMdInd_zero hp]
    exact SqMdInd_nonneg _

lemma SqMdInd_and (P Q : Prop) : SqMdInd (P ∧ Q) = SqMdInd P * SqMdInd Q := by
  by_cases hp : P <;> simp [SqMdInd, hp]

lemma SqMdInd_card (P : ι → Prop) :
    (𝔼 i, SqMdInd (P i)) = ((univ.filter P).card : ℝ) / Fintype.card ι := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [SqMdInd]

end

section


noncomputable def SqMdE (x : UnitAddCircle) : ℂ := x.toCircle

theorem SqMdE_zero : SqMdE 0 = 1 := by simp [SqMdE]

theorem SqMdE_norm (x : UnitAddCircle) : ‖SqMdE x‖ = 1 := Circle.norm_coe _

theorem SqMdE_add (x y : UnitAddCircle) : SqMdE (x + y) = SqMdE x * SqMdE y := by
  rw [SqMdE, AddCircle.toCircle_add, Circle.coe_mul]; rfl

theorem SqMdE_neg (x : UnitAddCircle) : SqMdE (-x) = conj (SqMdE x) := by
  rw [SqMdE, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]; rfl

theorem SqMdE_sub (x y : UnitAddCircle) :
    SqMdE (x - y) = SqMdE x * conj (SqMdE y) := by
  rw [sub_eq_add_neg, SqMdE_add, SqMdE_neg]

theorem SqMdE_nsmul (x : UnitAddCircle) (n : ℕ) :
    SqMdE (n • x) = SqMdE x ^ n := by
  rw [SqMdE, AddCircle.toCircle_nsmul, Circle.coe_pow]; rfl

theorem SqMdE_sum {ι : Type*} (s : Finset ι) (x : ι → UnitAddCircle) :
    SqMdE (∑ i ∈ s, x i) = ∏ i ∈ s, SqMdE (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [SqMdE_zero]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, SqMdE_add, ih]

lemma SqMdLift (x : UnitAddCircle) :
    ∃ a : ℝ, (a : UnitAddCircle) = x ∧ |a| = ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ∃ a : ℝ, (a : UnitAddCircle) = (y : UnitAddCircle) ∧ |a| = ‖(y : UnitAddCircle)‖
  refine ⟨y - (round y : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  rw [AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round y, by simp⟩

lemma SqMdHalf (x : UnitAddCircle) : ‖x‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period (x := x) 1 one_ne_zero

lemma SqMdShort {a : ℝ} (ha : |a| ≤ 1/2) : ‖(a : UnitAddCircle)‖ = |a| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using ha)

lemma SqMdMulNorm {x : UnitAddCircle} {n : ℕ} (h : n * ‖x‖ ≤ 1/2) :
    ‖n • x‖ = n * ‖x‖ := by
  obtain ⟨a, rfl, ha⟩ := SqMdLift x
  have he : |n • a| = n * ‖(a : UnitAddCircle)‖ := by
    rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ha]
  rw [← AddCircle.coe_nsmul, SqMdShort (he.trans_le h), he]

lemma SqMdE_real (a : ℝ) :
    SqMdE (a : UnitAddCircle) = Complex.exp (Complex.I * ↑(2 * Real.pi * a)) := by
  rw [SqMdE, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]

lemma SqMdE_dist_upper (a : ℝ) : ‖SqMdE (a : UnitAddCircle) - 1‖ ≤ 8 * |a| := by
  rw [SqMdE_real]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  gcongr
  linarith [Real.pi_le_four]

lemma SqMdE_dist_lower (x : UnitAddCircle) : 4 * ‖x‖ ≤ ‖SqMdE x - 1‖ := by
  obtain ⟨a, rfl, ha⟩ := SqMdLift x
  have h : |a| ≤ 1/2 := ha.trans_le (SqMdHalf _)
  have he : 2 * Real.pi * a / 2 = Real.pi * a := by ring
  have hp : |Real.pi * a| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  rw [SqMdE_real, Complex.norm_exp_I_mul_ofReal_sub_one, he, ← ha,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end
end




section
open Finset
open scoped BigOperators ComplexConjugate

section

noncomputable def SqMdDir (B : ℕ) (x : UnitAddCircle) : ℂ :=
  𝔼 i : Fin B, SqMdE (i.val • x)

lemma SqMdDir_sum (B : ℕ) (x : UnitAddCircle) :
    (B : ℂ) * SqMdDir B x = ∑ j ∈ range B, SqMdE (j • x) := by
  rw [SqMdDir, ← Fin.sum_univ_eq_sum_range, ← Fintype.card_mul_expect, Fintype.card_fin]

lemma SqMdDir_geom (B : ℕ) (x : UnitAddCircle) :
    ((B : ℂ) * SqMdDir B x) * (SqMdE x - 1) = SqMdE (B • x) - 1 := by
  rw [SqMdDir_sum]
  simp_rw [SqMdE_nsmul]
  exact geom_sum_mul _ _

lemma SqMdDir_le {B : ℕ} (hB : 0 < B) (x : UnitAddCircle) : ‖SqMdDir B x‖ ≤ 1 := by
  have : NeZero B := ⟨hB.ne'⟩
  apply (SqMdExpectNorm _).trans
  exact expect_le univ_nonempty (fun _ _ => (SqMdE_norm _).le)

lemma SqMdDir_tail (B : ℕ) (x : UnitAddCircle) :
    (2 * B * ‖x‖) * ‖SqMdDir B x‖ ≤ 1 := by
  have he := congrArg norm (SqMdDir_geom B x)
  rw [norm_mul, norm_mul, Complex.norm_natCast] at he
  have hh := norm_sub_le (SqMdE (B • x)) 1
  rw [SqMdE_norm, norm_one, ← he] at hh
  have hl := mul_le_mul_of_nonneg_left (SqMdE_dist_lower x)
    (show (0:ℝ) ≤ B * ‖SqMdDir B x‖ by positivity)
  linarith

lemma SqMdSubNorm (z w : ℂ) :
    ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2 * (z * conj w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma SqMdDir_variance (B : ℕ) (x : UnitAddCircle) :
    (∑ j ∈ range B, ‖SqMdE (j • x) - SqMdDir B x‖^2) = B * (1 - ‖SqMdDir B x‖^2) := by
  simp_rw [SqMdSubNorm, SqMdE_norm]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum,
    ← sum_mul, ← SqMdDir_sum, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

lemma SqMdDir_pair (B k j : ℕ) (x : UnitAddCircle) :
    (4 * ‖k • x‖)^2 ≤ 2 * (‖SqMdE (j • x) - SqMdDir B x‖^2 +
      ‖SqMdE ((k+j) • x) - SqMdDir B x‖^2) := by
  have he : SqMdE ((k+j) • x) - SqMdE (j • x) =
      (SqMdE (k • x) - 1) * SqMdE (j • x) := by
    rw [add_smul, SqMdE_add, sub_mul, one_mul]
  have h := norm_sub_le (SqMdE ((k+j) • x) - SqMdDir B x) (SqMdE (j • x) - SqMdDir B x)
  rw [sub_sub_sub_cancel_right, he, norm_mul, SqMdE_norm, mul_one] at h
  have hs := pow_le_pow_left₀ (by positivity) ((SqMdE_dist_lower _).trans h) 2
  nlinarith [sq_nonneg (‖SqMdE (j • x) - SqMdDir B x‖ -
    ‖SqMdE ((k+j) • x) - SqMdDir B x‖)]

lemma SqMdDir_shift {B k : ℕ} (hk : k+k ≤ B) (x : UnitAddCircle) :
    k * (4 * ‖k • x‖)^2 ≤ 2 * (B * (1 - ‖SqMdDir B x‖^2)) := by
  let f (j : ℕ) := ‖SqMdE (j • x) - SqMdDir B x‖^2
  calc
    _ = ∑ _j ∈ range k, (4 * ‖k • x‖)^2 := by simp
    _ ≤ ∑ j ∈ range k, 2 * (f j + f (k+j)) :=
      sum_le_sum fun j _ => SqMdDir_pair _ _ _ _
    _ = 2 * ∑ j ∈ range (k+k), f j := by rw [← mul_sum, sum_add_distrib, sum_range_add]
    _ ≤ 2 * ∑ j ∈ range B, f j := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hk)
        (fun _ _ _ => sq_nonneg _)) (by norm_num)
    _ = _ := by rw [show (∑ j ∈ range B, f j) = _ from SqMdDir_variance B x]

lemma SqMdDir_small {B : ℕ} (hB : 2 ≤ B) {x : UnitAddCircle} (hx : B * ‖x‖ ≤ 1) :
    (B * ‖x‖)^2 / 4 ≤ 1 - ‖SqMdDir B x‖^2 := by
  let k := B / 2
  have hk : k+k ≤ B := by unfold k; omega
  have h₁ : (k : ℝ) + k ≤ B := by exact_mod_cast hk
  have h₂ : (B : ℝ) ≤ 3 * k := by exact_mod_cast (show B ≤ 3 * k by unfold k; omega)
  have hc : k * ‖x‖ ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)]
  have hs := SqMdDir_shift hk x
  rw [SqMdMulNorm hc] at hs
  have hp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h₂ 3) (sq_nonneg ‖x‖)
  apply le_of_mul_le_mul_left _ hp
  linarith [show 0 ≤ (k : ℝ)^3 * ‖x‖^2 by positivity]

lemma SqMdDir_large {B : ℕ} {x : UnitAddCircle} (hx : 1 ≤ B * ‖x‖) :
    ‖SqMdDir B x‖^2 ≤ 1/4 := by
  have he := SqMdDir_tail B x
  have hd : ‖SqMdDir B x‖ ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (SqMdDir B x))]
  nlinarith [norm_nonneg (SqMdDir B x)]


theorem SqMdGap {B : ℕ} (hB : 2 ≤ B) (x : UnitAddCircle) :
    min 1 ((B * ‖x‖)^2) / 4 ≤ 1 - ‖SqMdDir B x‖^2 := by
  rcases le_total (B * ‖x‖) 1 with h | h
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (SqMdDir_small hB h)
  · linarith [min_le_left (1:ℝ) ((B * ‖x‖)^2), SqMdDir_large h]


theorem SqMdGap_unscaled {B : ℕ} (hB : 2 ≤ B) (x : UnitAddCircle) :
    ‖x‖^2 ≤ 1 - ‖SqMdDir B x‖^2 := by
  have ht : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hu := mul_le_mul_of_nonneg_right ht (norm_nonneg x)
  refine le_trans ?_ (SqMdGap hB x)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_min_iff]
  constructor
  · nlinarith [SqMdHalf x, norm_nonneg x]
  · nlinarith [pow_le_pow_left₀ (by positivity) hu 2]


theorem SqMdDir_decay {B : ℕ} (hB : 2 ≤ B) (x : UnitAddCircle) :
    ‖SqMdDir B x‖^2 * (1 + (B * ‖x‖)^2 / 4) ≤ 1 := by
  rcases le_total (B * ‖x‖) 1 with h | h
  · have hs : ‖SqMdDir B x‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (SqMdDir_le (by omega : 0 < B) x) 2
    linarith [SqMdDir_small hB h, mul_le_mul_of_nonneg_right hs (sq_nonneg (B * ‖x‖))]
  · have he := pow_le_pow_left₀ (by positivity) (SqMdDir_tail B x) 2
    linarith [SqMdDir_large h]

end
end




section
open Finset
open scoped BigOperators ComplexConjugate Classical

section

variable {ι I A : Type*} [Fintype I] [AddCommGroup A] {B : ℕ}

abbrev SqMdDraw (ι : Type*) (B : ℕ) := ι × Fin B × Fin B

def SqMdEps (d : Fin B × Fin B) : ℤ := (d.1.val : ℤ) - d.2.val

def SqMdEval (f : ι → A) (w : I → SqMdDraw ι B) : A :=
  ∑ i, SqMdEps (w i).2 • f (w i).1

def SqMdFix (v : I → A) (d : I → Fin B × Fin B) : A :=
  ∑ i, SqMdEps (d i) • v i

theorem SqMdEval_fixed (f : ι → A) (a : I → ι) (d : I → Fin B × Fin B) :
    SqMdEval f (fun i => (a i, d i)) = SqMdFix (f ∘ a) d := rfl

theorem SqMdFix_char (v : I → ℤ) (d : I → Fin B × Fin B) (x : UnitAddCircle) :
    SqMdFix v d • x = SqMdFix (fun i => v i • x) d := by
  simp only [SqMdFix, zsmul_eq_mul, sum_smul, mul_smul, Int.cast_id]

theorem SqMdEval_char (ρ : ι → ℤ) (w : I → SqMdDraw ι B) (x : UnitAddCircle) :
    SqMdEval ρ w • x = SqMdEval (fun i => ρ i • x) w := by
  simp only [SqMdEval, zsmul_eq_mul, sum_smul, mul_smul, Int.cast_id]

theorem SqMdDigit_char (B : ℕ) (x : UnitAddCircle) :
    (𝔼 d : Fin B × Fin B, SqMdE (SqMdEps d • x)) = ↑(‖SqMdDir B x‖^2) := by
  rw [SqMdExpectProd, SqMdDir, SqMdExpectNormSq]
  simp only [SqMdEps, sub_smul, natCast_zsmul, SqMdE_sub]

theorem SqMdFix_product [DecidableEq I] (B : ℕ) (v : I → UnitAddCircle) :
    (𝔼 d : I → Fin B × Fin B, SqMdE (SqMdFix v d)) =
      ↑(∏ i, ‖SqMdDir B (v i)‖^2) := by
  simp only [SqMdFix, SqMdE_sum]
  rw [SqMdExpectPi (fun i d => SqMdE (SqMdEps d • v i))]
  simp only [SqMdDigit_char, Complex.ofReal_prod]

theorem SqMdFix_norm [DecidableEq I] (B : ℕ) (v : I → UnitAddCircle) :
    ‖𝔼 d : I → Fin B × Fin B, SqMdE (SqMdFix v d)‖ =
      ∏ i, ‖SqMdDir B (v i)‖^2 := by
  rw [SqMdFix_product, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

variable [Fintype ι]

theorem SqMdDraw_char (B : ℕ) (v : ι → UnitAddCircle) :
    (𝔼 w : SqMdDraw ι B, SqMdE (SqMdEps w.2 • v w.1)) =
      ↑(𝔼 i, ‖SqMdDir B (v i)‖^2) := by
  rw [SqMdExpectProd, Complex.ofReal_expect]
  simp only [SqMdDigit_char]

theorem SqMdEval_product (B : ℕ) (I : Type*) [Fintype I] [DecidableEq I] (v : ι → UnitAddCircle) :
    (𝔼 w : I → SqMdDraw ι B, SqMdE (SqMdEval v w)) =
      ↑((𝔼 i, ‖SqMdDir B (v i)‖^2)^Fintype.card I) := by
  simp only [SqMdEval, SqMdE_sum]
  rw [SqMdExpectPow I (fun w : SqMdDraw ι B => SqMdE (SqMdEps w.2 • v w.1)),
    SqMdDraw_char, Complex.ofReal_pow]

lemma SqMdPower_bound {a γ : ℝ} (ha : 0 ≤ a) (hg : γ ≤ 1 - a) (n : ℕ) :
    a^n ≤ Real.exp (-(n * γ)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (-γ)]) _

variable [Nonempty ι]

lemma SqMdMean_gap {γ : ℝ} (hB : 2 ≤ B) {v : ι → UnitAddCircle}
    (hv : γ ≤ 𝔼 i, ‖v i‖^2) :
    γ ≤ 1 - 𝔼 i, ‖SqMdDir B (v i)‖^2 := by
  have h := expect_le_expect (s := univ) (fun i _ => SqMdGap_unscaled hB (v i))
  rw [expect_sub_distrib, Fintype.expect_const] at h
  exact hv.trans h

theorem SqMdEval_gap (I : Type*) [Fintype I] [DecidableEq I] {γ : ℝ} (hB : 2 ≤ B)
    {v : ι → UnitAddCircle} (hv : γ ≤ 𝔼 i, ‖v i‖^2) :
    ‖𝔼 w : I → SqMdDraw ι B, SqMdE (SqMdEval v w)‖ ≤
      Real.exp (-(Fintype.card I * γ)) := by
  rw [SqMdEval_product, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact SqMdPower_bound (by positivity) (SqMdMean_gap hB hv) _



theorem SqMdFix_average (I : Type*) [Fintype I] [DecidableEq I] {γ : ℝ} (hB : 2 ≤ B)
    {v : ι → UnitAddCircle} (hv : γ ≤ 𝔼 i, ‖v i‖^2) :
    (𝔼 a : I → ι, ‖𝔼 d : I → Fin B × Fin B, SqMdE (SqMdFix (v ∘ a) d)‖) ≤
      Real.exp (-(Fintype.card I * γ)) := by
  simp only [SqMdFix_norm, Function.comp_apply]
  rw [SqMdExpectPow I (fun i => ‖SqMdDir B (v i)‖^2)]
  exact SqMdPower_bound (by positivity) (SqMdMean_gap hB hv) _


theorem SqMdEval_scaled (I : Type*) [Fintype I] [DecidableEq I] (hB : 2 ≤ B) (v : ι → UnitAddCircle) :
    ‖𝔼 w : I → SqMdDraw ι B, SqMdE (SqMdEval v w)‖ ≤
      Real.exp (-(Fintype.card I * ((𝔼 i, min 1 ((B * ‖v i‖)^2)) / 4))) := by
  rw [SqMdEval_product, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply SqMdPower_bound (by positivity)
  have he := expect_le_expect (s := univ) (fun i _ => SqMdGap hB (v i))
  rwa [← expect_div, expect_sub_distrib, Fintype.expect_const] at he

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {ι Ω I : Type*} [Fintype ι] [Fintype Ω] [Fintype I] {m a b C N B : ℕ}
  {x : UnitAddCircle} {γ ε : ℝ} {ρ : ι → ℤ}


def SqMdSpread (ρ : ι → ℤ) (m C : ℕ) (γ : ℝ) : Prop :=
  ∀ x : UnitAddCircle, x ≠ 0 → m • x = 0 →
    (∃ b : ℕ, 0 < b ∧ b ≤ C ∧ b • x = 0) → γ ≤ 𝔼 i, ‖ρ i • x‖^2


def SqMdPoly (L : Ω → ℤ) (C : ℕ) (ε : ℝ) : Prop :=
  ∀ x : UnitAddCircle, x ≠ 0 → (∃ b : ℕ, 0 < b ∧ b ≤ C ∧ b • x = 0) →
    ‖𝔼 w, SqMdE (L w • x)‖ ≤ ε



def SqMdLabel (ρ : ι → ℤ) (m a : ℕ) (c : ℤ)
    (w : (I → SqMdDraw ι B) × Fin N) : ℤ :=
  c + (a : ℤ) * SqMdEval ρ w.1 + (m : ℤ) * w.2.val

lemma SqMdCoprime_ne (ha : Nat.Coprime a m) (hm : m • x = 0) (hx : x ≠ 0) :
    a • x ≠ 0 := by
  intro h
  have he := gcd_nsmul_eq_zero.mpr ⟨h, hm⟩
  rw [ha.gcd_eq_one, one_smul] at he
  exact hx he

theorem SqMdSpread_scale (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (hx : x ≠ 0) (hm : m • x = 0)
    (hb : ∃ b : ℕ, 0 < b ∧ b ≤ C ∧ b • x = 0) :
    γ ≤ 𝔼 i, ‖ρ i • a • x‖^2 := by
  refine hs _ (SqMdCoprime_ne ha hm hx) (by rw [smul_comm, hm, smul_zero]) ?_
  obtain ⟨b,hb,hbc,he⟩ := hb
  exact ⟨b,hb,hbc,by rw [smul_comm, he, smul_zero]⟩

lemma SqMdTorsion_size (hx : x ≠ 0) (hb : 0 < b) (he : b • x = 0) :
    1/2 < b * ‖x‖ := by
  by_contra! h
  have hg := SqMdMulNorm h
  rw [he, norm_zero] at hg
  have hh : (0:ℝ) < b * ‖x‖ := by have := norm_pos_iff.mpr hx; positivity
  exact hh.ne hg


theorem SqMdDir_rational (hx : x ≠ 0) (hb : 0 < b) (he : b • x = 0)
    (hN : 0 < N) : ‖SqMdDir N x‖ ≤ b / (N : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < N)).mpr
  have h := mul_le_mul_of_nonneg_left (SqMdDir_tail N x) (Nat.cast_nonneg (α := ℝ) b)
  have hc := mul_le_mul_of_nonneg_right (SqMdTorsion_size hx hb he).le
    (show (0:ℝ) ≤ N * ‖SqMdDir N x‖ by positivity)
  linarith

omit [Fintype ι] in
theorem SqMdLabel_char (ρ : ι → ℤ) (m a : ℕ) (c : ℤ) (x : UnitAddCircle)
    (w : (I → SqMdDraw ι B) × Fin N) :
    SqMdE (SqMdLabel ρ m a c w • x) =
      SqMdE (c • x) * SqMdE (SqMdEval (fun i => ρ i • a • x) w.1) *
        SqMdE (w.2.val • m • x) := by
  rw [SqMdLabel, add_smul, add_smul, SqMdE_add, SqMdE_add, mul_comm (a:ℤ),
    mul_smul, natCast_zsmul, SqMdEval_char, mul_comm (m:ℤ), mul_smul, natCast_zsmul,
    natCast_zsmul]

theorem SqMdLabel_product (ρ : ι → ℤ) (m a : ℕ) (c : ℤ) (x : UnitAddCircle)
    (I : Type*) [Fintype I] [DecidableEq I] (B N : ℕ) :
    ‖𝔼 w : (I → SqMdDraw ι B) × Fin N, SqMdE (SqMdLabel ρ m a c w • x)‖ =
      ‖𝔼 w : I → SqMdDraw ι B, SqMdE (SqMdEval (fun i => ρ i • a • x) w)‖ *
        ‖SqMdDir N (m • x)‖ := by
  rw [SqMdExpectProd]
  simp only [SqMdLabel_char]
  rw [← Fintype.expect_mul_expect, ← mul_expect, norm_mul, norm_mul, SqMdE_norm, one_mul]
  rfl

theorem SqMdLabel_poly [DecidableEq I] [Nonempty ι] (hs : SqMdSpread ρ m C γ)
    (ha : Nat.Coprime a m) (hB : 2 ≤ B) (hN : 0 < N)
    (hprog : (C : ℝ) / N ≤ ε) (hword : Real.exp (-(Fintype.card I * γ)) ≤ ε)
    (c : ℤ) : SqMdPoly (Ω := (I → SqMdDraw ι B) × Fin N) (SqMdLabel ρ m a c) C ε := by
  intro x hx hb
  rw [SqMdLabel_product]
  by_cases hm : m • x = 0
  · have hg := SqMdEval_gap I hB (SqMdSpread_scale hs ha hx hm hb)
    exact (mul_le_of_le_one_right (norm_nonneg _) (SqMdDir_le hN _)).trans (hg.trans hword)
  · obtain ⟨b,hb,hbc,he⟩ := hb
    have hg := SqMdDir_rational hm hb (by rw [smul_comm, he, smul_zero]) hN
    have : NeZero B := ⟨by omega⟩
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg.trans
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hbc) (by positivity)).trans hprog))
    exact (SqMdExpectNorm _).trans (expect_le univ_nonempty fun _ _ => (SqMdE_norm _).le)



theorem SqMdLabel_fixed_poly [DecidableEq I] [Nonempty ι] (hs : SqMdSpread ρ m C γ)
    (ha : Nat.Coprime a m) (hB : 2 ≤ B) (hN : 0 < N)
    (hprog : (C : ℝ) / N ≤ ε) (hword : Real.exp (-(Fintype.card I * γ)) ≤ ε)
    (c : ℤ) (d : SqMdDraw ι B) :
    SqMdPoly (Ω := (I → SqMdDraw ι B) × Fin N)
      (fun w => SqMdLabel ρ m a c w + (a : ℤ) * SqMdEps d.2 * ρ d.1) C ε := by
  have he : (fun w : (I → SqMdDraw ι B) × Fin N =>
      SqMdLabel ρ m a c w + (a : ℤ) * SqMdEps d.2 * ρ d.1) =
      SqMdLabel ρ m a (c + (a : ℤ) * SqMdEps d.2 * ρ d.1) := by
    funext w
    unfold SqMdLabel
    ring
  rw [he]
  exact SqMdLabel_poly hs ha hB hN hprog hword _

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {b n : ℕ} {x : UnitAddCircle}

noncomputable def SqMdRoot (b : ℕ) : UnitAddCircle :=
  ((1 / (b : ℝ) : ℝ) : UnitAddCircle)

lemma SqMdRoot_order (hb : 0 < b) : addOrderOf (SqMdRoot b) = b :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hb

lemma SqMdRoot_kill (hb : 0 < b) : b • SqMdRoot b = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, SqMdRoot_order hb]

lemma SqMdRoot_ne (k : Fin b) (hk : k.val ≠ 0) : k.val • SqMdRoot b ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [SqMdRoot_order (Nat.zero_le k.val |>.trans_lt k.isLt)] at hd
  exact k.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd)

lemma SqMdE_inj : Function.Injective SqMdE :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

lemma SqMdDir_zero (hb : 0 < b) (hx : x ≠ 0) (he : b • x = 0) : SqMdDir b x = 0 := by
  have h := SqMdDir_geom b x
  rw [he, SqMdE_zero, sub_self] at h
  have hne : SqMdE x - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← SqMdE_zero]; exact SqMdE_inj.ne hx)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)).resolve_left (Nat.cast_ne_zero.mpr hb.ne')

lemma SqMdDir_trivial (hb : 0 < b) : SqMdDir b 0 = 1 := by
  have : NeZero b := ⟨hb.ne'⟩
  simp only [SqMdDir, smul_zero, SqMdE_zero, Fintype.expect_const]

theorem SqMdMod_expand (hb : 0 < b) (t : ℤ) :
    (SqMdInd ((b : ℤ) ∣ t) : ℂ) =
      𝔼 k : Fin b, SqMdE (t • k.val • SqMdRoot b) := by
  have ht : (b : ℤ) ∣ t ↔ t • SqMdRoot b = 0 := by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, SqMdRoot_order hb]
  have hs : (𝔼 k : Fin b, SqMdE (t • k.val • SqMdRoot b)) =
      SqMdDir b (t • SqMdRoot b) :=
    expect_congr rfl fun k _ => by rw [smul_comm]
  rw [hs]
  by_cases hd : (b : ℤ) ∣ t
  · rw [SqMdInd_one hd, Complex.ofReal_one, ht.mp hd, SqMdDir_trivial hb]
  · rw [SqMdInd_zero hd, Complex.ofReal_zero, SqMdDir_zero hb (mt ht.mpr hd)]
    rw [smul_comm, SqMdRoot_kill hb, smul_zero]

end

section

variable {Ω ι I : Type*} [Fintype Ω] [Fintype ι] [Fintype I] {L : Ω → ℤ}
  {C b B m a : ℕ} {γ ε : ℝ}

def SqMdMod (L : Ω → ℤ) (b : ℕ) (D : ℝ) : Prop :=
  ∀ c : ℤ, (𝔼 w, SqMdInd ((b : ℤ) ∣ L w - c)) ≤ 1 / (b : ℝ) + D

noncomputable def SqMdErr (L : Ω → ℤ) (b : ℕ) : ℝ :=
  𝔼 k : Fin b, if k.val = 0 then 0 else ‖𝔼 w, SqMdE (L w • k.val • SqMdRoot b)‖

lemma SqMdErr_nonneg (L : Ω → ℤ) (b : ℕ) : 0 ≤ SqMdErr L b := by
  apply expect_nonneg
  intro k _
  split <;> positivity

lemma SqMdMod_mono (h : SqMdMod L b γ) (he : γ ≤ ε) : SqMdMod L b ε :=
  fun c => (h c).trans (add_le_add_right he _)

lemma SqMdExpect_shift (L : Ω → ℤ) (c : ℤ) (x : UnitAddCircle) :
    ‖𝔼 w, SqMdE ((L w - c) • x)‖ = ‖𝔼 w, SqMdE (L w • x)‖ := by
  simp only [sub_smul, SqMdE_sub]
  rw [← expect_mul, norm_mul, ← SqMdE_neg, SqMdE_norm, mul_one]



theorem SqMdMod_err [Nonempty Ω] (L : Ω → ℤ) (hb : 0 < b) :
    SqMdMod L b (SqMdErr L b) := by
  intro c
  have he : (𝔼 k : Fin b, SqMdInd (k.val = 0)) = 1 / (b : ℝ) := by
    have hx (k : Fin b) : k.val = 0 ↔ k = ⟨0,hb⟩ := by simp [Fin.ext_iff]
    simp [SqMdInd, hx]
  rw [← he, SqMdErr, ← expect_add_distrib]
  let P (w : Ω) := SqMdInd ((b : ℤ) ∣ L w - c)
  have hnn : 0 ≤ 𝔼 w, P w := expect_nonneg fun _ _ => SqMdInd_nonneg _
  calc
    _ = ‖((𝔼 w, P w : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ‖𝔼 k : Fin b, 𝔼 w, SqMdE ((L w - c) • k.val • SqMdRoot b)‖ := by
      simp only [P, Complex.ofReal_expect, SqMdMod_expand hb]
      rw [expect_comm]
    _ ≤ _ := by
      apply (SqMdExpectNorm _).trans
      refine expect_le_expect fun k _ => ?_
      rw [SqMdExpect_shift]
      by_cases hk : k.val = 0
      · simp [SqMdInd, hk, SqMdE_zero]
      · simp [SqMdInd, hk]

lemma SqMdPoly_mod [Nonempty Ω] (h : SqMdPoly L C ε) (he : 0 ≤ ε)
    (hb : 0 < b) (hc : b ≤ C) : SqMdMod L b ε := by
  have : NeZero b := ⟨hb.ne'⟩
  apply SqMdMod_mono (SqMdMod_err L hb)
  refine expect_le univ_nonempty fun k _ => ?_
  split
  · exact he
  · rename_i hk
    exact h _ (SqMdRoot_ne k hk) ⟨b,hb,hc,by rw [smul_comm, SqMdRoot_kill hb, smul_zero]⟩

omit [Fintype ι] in
lemma SqMdFix_scale_char (a : ℕ) (ρ : ι → ℤ) (u : I → ι) (x : UnitAddCircle)
    (d : I → Fin B × Fin B) :
    ((a : ℤ) * SqMdFix (ρ ∘ u) d) • x = SqMdFix ((fun i => ρ i • a • x) ∘ u) d := by
  rw [mul_comm, mul_smul, natCast_zsmul, SqMdFix_char]
  rfl

lemma SqMdErr_freq [DecidableEq I] [Nonempty ι] {ρ : ι → ℤ} (hs : SqMdSpread ρ m C γ)
    (ha : Nat.Coprime a m) (hB : 2 ≤ B) (hb : 0 < b) (hc : b ≤ C) (hd : b ∣ m)
    (k : Fin b) (hk : k.val ≠ 0) :
    (𝔼 u : I → ι, ‖𝔼 d : I → Fin B × Fin B,
      SqMdE (((a : ℤ) * SqMdFix (ρ ∘ u) d) • k.val • SqMdRoot b)‖) ≤
      Real.exp (-(Fintype.card I * γ)) := by
  let x := k.val • SqMdRoot b
  have hkx : b • x = 0 := by unfold x; rw [smul_comm, SqMdRoot_kill hb, smul_zero]
  have hm : m • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkx).trans hd)
  have hv := SqMdSpread_scale hs ha (SqMdRoot_ne k hk) hm ⟨b,hb,hc,hkx⟩
  simp only [SqMdFix_scale_char]
  exact SqMdFix_average I (v := fun i => ρ i • a • k.val • SqMdRoot b) hB hv



theorem SqMdErr_average [DecidableEq I] [Nonempty ι] {ρ : ι → ℤ} (hs : SqMdSpread ρ m C γ)
    (ha : Nat.Coprime a m) (hB : 2 ≤ B) (hb : 0 < b) (hc : b ≤ C) (hd : b ∣ m) :
    (𝔼 u : I → ι, SqMdErr (fun d : I → Fin B × Fin B =>
        (a : ℤ) * SqMdFix (ρ ∘ u) d) b) ≤ Real.exp (-(Fintype.card I * γ)) := by
  have : NeZero b := ⟨hb.ne'⟩
  unfold SqMdErr
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro k _
  by_cases hk : k.val = 0
  · simp only [hk, ite_true, expect_const_zero, (Real.exp_pos _).le]
  · simp only [hk, ite_false]
    exact SqMdErr_freq hs ha hB hb hc hd k hk

end
end




section
open Finset
open scoped Pointwise

section

variable {G : Type*} [AddCommGroup G]


def SqCgSymm (S : Finset G) : Prop :=
  0 ∈ S ∧ ∀ x ∈ S, -x ∈ S


def SqCgGroup (S : Finset G) : Prop :=
  SqCgSymm S ∧ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S

def SqCgSubgroup (S : Finset G) (hS : SqCgGroup S) : AddSubgroup G := {
  carrier := S
  zero_mem' := hS.1.1, add_mem' := fun {x y} hx hy => hS.2 x hx y hy
  neg_mem' := fun {x} hx => hS.1.2 x hx }

lemma SqCgGroup_killed {S : Finset G} (hS : SqCgGroup S) {x : G} (hx : x ∈ S) :
    S.card • x = 0 := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  have hd := (SqCgSubgroup S hS).addOrderOf_dvd_natCard (x := x) hx
  change addOrderOf x ∣ Nat.card {u // u ∈ S} at hd
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hd

variable [DecidableEq G] {S : Finset G} {n m h r : ℕ}

lemma SqCgMono (hs : 0 ∈ S) (hle : m ≤ n) : m • S ⊆ n • S :=
  Finset.nsmul_subset_nsmul_right hs hle

lemma SqCgSeed (hs : 0 ∈ S) (hn : 0 < n) : S ⊆ n • S := by
  simpa only [one_nsmul] using SqCgMono hs (show 1 ≤ n from hn)

lemma SqCgNeg (hS : SqCgSymm S) : SqCgSymm (n • S) := by
  induction n with
  | zero =>
    simp [SqCgSymm]
  | succ n ih =>
    rw [succ_nsmul]
    refine ⟨?_, ?_⟩
    · simpa only [zero_add] using Finset.add_mem_add ih.1 hS.1
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
      rw [neg_add]
      exact Finset.add_mem_add (ih.2 _ hy) (hS.2 _ hz)

lemma SqCgFixed (hs : 0 ∈ S) (hf : (n+1) • S ⊆ n • S) (hn : n ≤ m) :
    m • S = n • S := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [succ_nsmul, ih, ← succ_nsmul]
    exact Finset.Subset.antisymm hf (SqCgMono hs n.le_succ)

lemma SqCgStable (hS : SqCgSymm S) (hf : (n+1) • S ⊆ n • S) (hn : n ≤ h) :
    SqCgGroup (h • S) := by
  refine ⟨SqCgNeg hS, fun x hx y hy => ?_⟩
  have hm := Finset.add_mem_add hx hy
  rw [← add_nsmul, SqCgFixed hS.1 hf (show n ≤ h+h by omega),
    ← SqCgFixed hS.1 hf hn] at hm
  exact hm



lemma SqCgThree (hS : SqCgSymm S) (hn : n + 1 ≤ h) (hne : ¬SqCgGroup (h • S)) :
    (n • S).card + S.card ≤ ((n+3) • S).card := by
  have hg : ¬((n+1+1) • S ⊆ (n+1) • S) := fun hf => hne (SqCgStable hS hf hn)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hg
  let V := S.image (x + ·)
  have hc : V.card = S.card := Finset.card_image_of_injective S (add_right_injective x)
  have hd : Disjoint (n • S) V := by
    refine Finset.disjoint_left.mpr fun y hy hyv => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyv
    apply hx'
    rw [succ_nsmul]
    simpa only [add_neg_cancel_right] using Finset.add_mem_add hy (hS.2 z hz)
  have hv : V ⊆ (n+3) • S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rw [succ_nsmul]
    exact Finset.add_mem_add hx hz
  have hu := Finset.card_le_card (Finset.union_subset
    (SqCgMono hS.1 (show n ≤ n+3 by omega)) hv)
  rwa [Finset.card_union_of_disjoint hd, hc] at hu

lemma SqCgGrowth (hS : SqCgSymm S) (hne : ¬SqCgGroup (h • S)) (hr : 3*r ≤ h) :
    r * S.card ≤ (h • S).card := by
  suffices haux : r * S.card ≤ ((3*r) • S).card from
    haux.trans (Finset.card_le_card (SqCgMono hS.1 hr))
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ] at hr ⊢
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans
      (SqCgThree hS (by omega) hne)


theorem SqCgSaturates (hS : SqCgSymm S) (hr : 3*r ≤ h)
    (hsmall : (h • S).card < r * S.card) : SqCgGroup (h • S) := by
  by_contra hn
  exact (SqCgGrowth hS hn hr).not_gt hsmall

lemma SqCgGroupGenerated (hS : SqCgSymm S) (hh : 0 < h) (hG : SqCgGroup (h • S)) :
    (↑(h • S) : Set G) = AddSubgroup.closure (↑S : Set G) := by
  refine Set.Subset.antisymm ?_ (AddSubgroup.closure_le (K := SqCgSubgroup _ hG) |>.mpr
    (SqCgSeed hS.1 hh))
  suffices hs : ∀ n : ℕ, ∀ x ∈ n • S, x ∈ AddSubgroup.closure (↑S : Set G) from hs h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    exact (AddSubgroup.closure _).add_mem (ih _ hy) (AddSubgroup.subset_closure hz)

end
end




section
open Finset
open scoped BigOperators Classical Pointwise

section

variable {b : ℕ} {u : UnitAddCircle}

noncomputable def SqMdGrid {b : ℕ} (s : Fin b) : UnitAddCircle :=
  s.val • SqMdRoot b

noncomputable def SqMdRoots (b : ℕ) := (univ : Finset (Fin b)).image SqMdGrid

lemma SqMdGrid_inj (hb : 0 < b) : Function.Injective (SqMdGrid (b := b)) := by
  intro i j h
  apply Fin.ext
  exact nsmul_injOn_Iio_addOrderOf (by rw [SqMdRoot_order hb]; exact i.isLt)
    (by rw [SqMdRoot_order hb]; exact j.isLt) h

lemma SqMdRoots_mem (hb : 0 < b) : u ∈ SqMdRoots b ↔ b • u = 0 := by
  unfold SqMdRoots
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [SqMdGrid, smul_comm, SqMdRoot_kill hb, smul_zero]
  · intro hu
    obtain ⟨n,hn,he⟩ := (AddCircle.nsmul_eq_zero_iff hb).mp hu
    refine ⟨⟨n,hn⟩,mem_univ _,?_⟩
    change n • SqMdRoot b = u
    rw [SqMdRoot, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    simpa using he

lemma SqMdGrid_exists (hb : 0 < b) (hu : b • u = 0) : ∃ i : Fin b, SqMdGrid i = u := by
  obtain ⟨i,_,hi⟩ := mem_image.mp ((SqMdRoots_mem hb).mpr hu)
  exact ⟨i,hi⟩

lemma SqMdRoots_card (hb : 0 < b) : (SqMdRoots b).card = b := by
  rw [SqMdRoots, card_image_of_injective _ (SqMdGrid_inj hb), card_univ, Fintype.card_fin]

lemma SqMdRoot_avg (hb : 0 < b) (hu : b • u = 0) (hne : u ≠ 0) :
    1 / 32 ≤ (𝔼 s : Fin b, ‖s.val • u‖^2) := by
  have : NeZero b := ⟨hb.ne'⟩
  have h (x : UnitAddCircle) : 1 - (SqMdE x).re ≤ 32 * ‖x‖^2 := by
    obtain ⟨a, rfl, ha⟩ := SqMdLift x
    have hh := pow_le_pow_left₀ (norm_nonneg _) (SqMdE_dist_upper a) 2
    rw [SqMdSubNorm, SqMdE_norm, norm_one, map_one, mul_one, ha] at hh
    linarith
  have hp := expect_le_expect (s := univ) (fun s : Fin b => fun _ => h (s.val • u))
  rw [expect_sub_distrib, Fintype.expect_const, ← Complex.re_expect, ← mul_expect] at hp
  change 1 - (SqMdDir b u).re ≤ _ at hp
  rw [SqMdDir_zero hb hne hu, Complex.zero_re] at hp
  linarith

end

section

variable {I : Type*} [Fintype I] {b n r : ℕ} {h : I → Fin b}
  {x y : ℝ} {u v : UnitAddCircle}

noncomputable def SqMdOrbit (h : I → Fin b) (u : UnitAddCircle) : ℝ :=
  ∑ i, ‖(h i).val • u‖^2

noncomputable def SqMdWeight (h : I → Fin b) : ℕ :=
  (univ.filter fun i => (h i).val ≠ 0).card

noncomputable def SqMdSpectrum (h : I → Fin b) (x : ℝ) :=
  (SqMdRoots b).filter fun u => SqMdOrbit h u ≤ x

lemma SqMdSpectrum_mem (hb : 0 < b) :
    u ∈ SqMdSpectrum h x ↔ b • u = 0 ∧ SqMdOrbit h u ≤ x := by
  rw [SqMdSpectrum, mem_filter, SqMdRoots_mem hb]

lemma SqMdSpectrum_card (hb : 0 < b) :
    (SqMdSpectrum h x).card ≤ b :=
  (card_le_card (filter_subset _ _)).trans (SqMdRoots_card hb).le

lemma SqMdSpectrum_symm (hb : 0 < b) (hx : 0 ≤ x) : SqCgSymm (SqMdSpectrum h x) := by
  constructor
  · simp [SqMdSpectrum_mem hb, SqMdOrbit, hx]
  · intro u hu
    simpa only [SqMdSpectrum_mem hb, smul_neg, neg_eq_zero, SqMdOrbit, norm_neg] using hu

lemma SqMdOrbit_nonneg (h : I → Fin b) (u : UnitAddCircle) : 0 ≤ SqMdOrbit h u :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma SqMdOrbit_le (h : I → Fin b) (u : UnitAddCircle) :
    SqMdOrbit h u ≤ SqMdWeight h := by
  rw [SqMdOrbit, SqMdWeight, ← sum_boole]
  apply sum_le_sum
  intro i _
  by_cases hi : (h i).val = 0
  · simp [hi]
  · rw [ite_eq_left hi]
    nlinarith [SqMdHalf ((h i).val • u), norm_nonneg ((h i).val • u)]

lemma SqMdOrbit_mean (hb : 0 < b) (h : I → Fin b) :
    (SqMdWeight h : ℝ) / 32 ≤ 𝔼 s : Fin b, SqMdOrbit h (SqMdGrid s) := by
  rw [SqMdWeight, ← sum_boole, sum_div]
  unfold SqMdOrbit
  rw [expect_sum_comm]
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    have hu := SqMdRoot_avg hb (u := (h i).val • SqMdRoot b)
      (by rw [smul_comm, SqMdRoot_kill hb, smul_zero]) (SqMdRoot_ne (h i) hi)
    refine hu.trans (le_of_eq (expect_congr rfl fun s _ => ?_))
    rw [SqMdGrid, smul_comm]
  · rw [zero_div]
    exact expect_nonneg fun _ _ => sq_nonneg _


lemma SqMdOrbit_add (h : I → Fin b) (u v : UnitAddCircle) (n : ℕ) :
    (n:ℝ) * SqMdOrbit h (u + v) ≤
      (n+1:ℝ) * (SqMdOrbit h u + n * SqMdOrbit h v) := by
  simp only [SqMdOrbit, mul_sum, ← sum_add_distrib, smul_add]
  apply sum_le_sum
  intro i _
  let a := (h i).val • u
  let c := (h i).val • v
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a c) 2) (Nat.cast_nonneg (α := ℝ) n)
  change (n:ℝ) * ‖a+c‖^2 ≤ (n+1:ℝ) * (‖a‖^2 + n * ‖c‖^2)
  linarith [sq_nonneg (‖a‖ - n * ‖c‖)]

lemma SqMdSpectrum_nsmul (hb : 0 < b) (h : I → Fin b) (n : ℕ) :
    n • SqMdSpectrum h x ⊆ SqMdSpectrum h ((n:ℝ)^2*x) := by
  induction n with
  | zero =>
    simp [SqMdSpectrum_mem hb, SqMdOrbit]
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [succ_nsmul]
    intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hu
    obtain ⟨hv₁,hv₂⟩ := (SqMdSpectrum_mem hb).mp (ih hv)
    obtain ⟨hw₁,hw₂⟩ := (SqMdSpectrum_mem hb).mp hw
    refine (SqMdSpectrum_mem hb).mpr ⟨by rw [smul_add, hv₁, hw₁, add_zero], ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply le_of_mul_le_mul_left _ hn'
    refine (SqMdOrbit_add h v w n).trans ?_
    rw [Nat.cast_succ]
    calc
      _ ≤ ((n:ℝ)+1) * (n^2*x + n*x) := by gcongr
      _ = _ := by ring



theorem SqMdSpectrum_growth (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 < r)
    (hy : ((3*r:ℕ):ℝ)^2*x ≤ y) (hw : y < (SqMdWeight h : ℝ) / 32)
    (he : SqMdOrbit h (SqMdRoot b) ≤ x) :
    r * (SqMdSpectrum h x).card ≤ (SqMdSpectrum h y).card := by
  have : NeZero b := ⟨hb.ne'⟩
  have hs := SqMdSpectrum_symm (h := h) hb hx
  have ht : (3*r) • SqMdSpectrum h x ⊆ SqMdSpectrum h y := by
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := (SqMdSpectrum_mem hb).mp (SqMdSpectrum_nsmul hb h (3*r) hu)
    exact (SqMdSpectrum_mem hb).mpr ⟨hu₁,hu₂.trans hy⟩
  refine (SqCgGrowth hs ?_ le_rfl).trans (card_le_card ht)
  intro hg
  have hu := SqCgSeed hs.1 (show 0 < 3*r by omega)
    ((SqMdSpectrum_mem hb).mpr ⟨SqMdRoot_kill hb,he⟩)
  have hall (s : Fin b) : SqMdOrbit h (SqMdGrid s) ≤ y :=
    ((SqMdSpectrum_mem hb).mp (ht ((SqCgSubgroup _ hg).nsmul_mem hu s.val))).2
  exact hw.not_ge ((SqMdOrbit_mean hb h).trans (expect_le univ_nonempty fun s _ => hall s))

end
end


section
open Finset

open scoped BigOperators Classical



noncomputable def SqAnInd (p : Prop) : ℝ := if p then 1 else 0
noncomputable def SqAnProb {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  𝔼 x, SqAnInd (p x)

theorem SqAnInd_true {p : Prop} (hp : p) : SqAnInd p = 1 := ite_eq_left hp
theorem SqAnInd_false {p : Prop} (hp : ¬p) : SqAnInd p = 0 := ite_eq_right hp
theorem SqAnInd_nonneg (p : Prop) : 0 ≤ SqAnInd p := by unfold SqAnInd; split <;> norm_num
theorem SqAnInd_le (p : Prop) : SqAnInd p ≤ 1 := by unfold SqAnInd; split <;> norm_num
theorem SqAnInd_mono {p q : Prop} (h : p → q) : SqAnInd p ≤ SqAnInd q := by
  by_cases hp : p
  · rw [SqAnInd_true hp, SqAnInd_true (h hp)]
  · rw [SqAnInd_false hp]; exact SqAnInd_nonneg _

theorem SqAnInd_or (p q : Prop) : SqAnInd (p ∨ q) ≤ SqAnInd p + SqAnInd q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [SqAnInd, hp, hq]

theorem SqAnInd_neg (p : Prop) : SqAnInd (¬p) = 1 - SqAnInd p := by
  by_cases hp : p <;> simp [SqAnInd, hp]

theorem SqAnInd_and (p q : Prop) : SqAnInd (p ∧ q) = SqAnInd p * SqAnInd q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [SqAnInd, hp, hq]

variable {Ω I ι : Type*} [Fintype Ω]

theorem SqAnSum_ind (s : Finset I) (p : I → Prop) [DecidablePred p] :
    ∑ i ∈ s, SqAnInd (p i) = (s.filter p).card := by
  have hi (i : I) : SqAnInd (p i) = if p i then 1 else 0 := by
    by_cases h : p i <;> simp [SqAnInd, h]
  simp_rw [hi]
  rw [← sum_filter]
  simp

theorem SqAnCount_le {s : Finset I} {p q : I → Prop} (h : ∀ i ∈ s, p i → q i) :
    ∑ i ∈ s, SqAnInd (p i) ≤ ∑ i ∈ s, SqAnInd (q i) :=
  sum_le_sum (fun i hi => SqAnInd_mono (h i hi))

theorem SqAnProb_card (p : Ω → Prop) [DecidablePred p] :
    SqAnProb p = ((univ.filter p).card : ℝ) / Fintype.card Ω := by
  rw [SqAnProb, Fintype.expect_eq_sum_div_card, SqAnSum_ind]

theorem SqAnProb_nonneg (p : Ω → Prop) : 0 ≤ SqAnProb p :=
  expect_nonneg (fun _ _ => SqAnInd_nonneg _)

theorem SqAnProb_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) :
    SqAnProb p ≤ SqAnProb q :=
  expect_le_expect (fun x _ => SqAnInd_mono (h x))

theorem SqAnProb_bad [Nonempty Ω] {p : Ω → Prop} (h : SqAnProb p < 1) :
    ∃ x, ¬p x := by
  by_contra! h'
  have he : SqAnProb p = 1 := by
    unfold SqAnProb
    simp only [SqAnInd_true (h' _), Fintype.expect_const]
  linarith

theorem SqAnProb_union (s : Finset I) (p : I → Ω → Prop) :
    SqAnProb (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, SqAnProb (p i) := by
  unfold SqAnProb
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  by_cases hx : ∃ i ∈ s, p i x
  · rw [SqAnInd_true hx]
    obtain ⟨i,hi,h⟩ := hx
    exact (SqAnInd_true h).ge.trans
      (single_le_sum (f := fun i => SqAnInd (p i x)) (fun _ _ => SqAnInd_nonneg _) hi)
  · rw [SqAnInd_false hx]
    exact sum_nonneg (fun _ _ => SqAnInd_nonneg _)

theorem SqAnProb_union_le [Fintype I] (p : I → Ω → Prop) {u : ℝ}
    (h : ∀ i, SqAnProb (p i) ≤ u) :
    SqAnProb (fun x => ∃ i, p i x) ≤ Fintype.card I * u := by
  have hh := SqAnProb_union univ p
  simp only [mem_univ, true_and] at hh
  exact hh.trans (by simpa using sum_le_sum (s:=univ) (fun i _ => h i))

theorem SqAnProb_markov (p : Ω → Prop) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    {u : ℝ} (h : ∀ x, p x → u ≤ f x) :
    u * SqAnProb p ≤ 𝔼 x, f x := by
  rw [SqAnProb, mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : p x
  · simpa only [SqAnInd_true hx, mul_one] using h x hx
  · rw [SqAnInd_false hx, mul_zero]; exact hf x

theorem SqAnE_prod [Fintype I] [DecidableEq I] {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜]
    (f : I → Ω → 𝕜) :
    (𝔼 x : I → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem SqAnE_on [Fintype I] [DecidableEq I] [Nonempty Ω] {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜]
    (s : Finset I) (f : I → Ω → 𝕜) :
    (𝔼 x : I → Ω, ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, 𝔼 y, f i y := by
  let g (i : I) (y : Ω) : 𝕜 := if i ∈ s then f i y else 1
  have h := SqAnE_prod g
  have h1 (i : I) : (𝔼 y, g i y) = if i ∈ s then 𝔼 y, f i y else 1 := by
    by_cases hi : i ∈ s <;> simp [g, hi]
  simp_rw [h1] at h
  simp only [g, prod_ite_mem_eq] at h
  exact h

theorem SqAnE_iid {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜]
    (n : ℕ) (f : Ω → 𝕜) :
    (𝔼 x : Fin n → Ω, ∏ i, f (x i)) = (𝔼 y, f y)^n := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    SqAnE_prod (fun _ : Fin n => f)



theorem SqAnProb_select [Fintype I] [DecidableEq I] [Nonempty Ω] (p : Ω → Prop) {u : ℝ}
    (h : SqAnProb p ≤ u) (n : ℕ) :
    SqAnProb (fun x : I → Ω => n ≤ (univ.filter fun i => p (x i)).card) ≤
      (Nat.choose (Fintype.card I) n : ℝ) * u^n := by
  let q (s : Finset I) (x : I → Ω) := ∀ i ∈ s, p (x i)
  have he (s : Finset I) (x : I → Ω) :
      SqAnInd (q s x) = ∏ i ∈ s, SqAnInd (p (x i)) := by
    by_cases hx : q s x
    · rw [SqAnInd_true hx]
      exact (prod_eq_one (fun i hi => SqAnInd_true (hx i hi))).symm
    rw [SqAnInd_false hx]
    unfold q at hx
    push Not at hx
    obtain ⟨i,hi,hh⟩ := hx
    exact (prod_eq_zero hi (SqAnInd_false hh)).symm
  have hm (s : Finset I) (hs : s ∈ powersetCard n univ) : SqAnProb (q s) ≤ u^n := by
    unfold SqAnProb
    simp_rw [he]
    rw [SqAnE_on s (fun _ => fun y => SqAnInd (p y)), prod_const, (mem_powersetCard.mp hs).2]
    exact pow_le_pow_left₀ (SqAnProb_nonneg p) h _
  calc
    _ ≤ SqAnProb (fun x : I → Ω => ∃ s ∈ powersetCard n univ, q s x) := by
      apply SqAnProb_mono
      intro x hx
      obtain ⟨s,hs,hh⟩ := exists_subset_card_eq hx
      exact ⟨s, mem_powersetCard.mpr ⟨subset_univ _,hh⟩, fun i hi => (mem_filter.mp (hs hi)).2⟩
    _ ≤ _ := (SqAnProb_union _ q).trans (by simpa using sum_le_sum hm)

end




section
open Finset
open scoped BigOperators Classical ComplexConjugate

section

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {ξ : Ω → ℤ} {δ : ℝ}


def SqMdSparse (ξ : Ω → ℤ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1/2 ∧ ∀ f : ℤ → ℂ,
    (𝔼 w, f (ξ w)) = (1-δ)*f 0 + δ*(f 1 + f (-1))/2

noncomputable def SqMdSign (S : Finset I) (w : I × Fin 2) : ℤ :=
  if w.1 ∈ S then (if w.2 = 0 then 1 else -1) else 0

theorem SqMdSparse_sign [Nonempty I] (S : Finset I) (hs : 2*S.card ≤ Fintype.card I) :
    SqMdSparse (SqMdSign S) (S.card / (Fintype.card I:ℝ)) := by
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_, fun f => ?_⟩
  · have hh : (2:ℝ)*S.card ≤ Fintype.card I := by exact_mod_cast hs
    linarith
  have hh (i : I) : (𝔼 j : Fin 2, f (SqMdSign S (i,j))) =
      f 0 + (if i ∈ S then (f 1 + f (-1))/2 - f 0 else 0) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_two]
    by_cases hi : i ∈ S <;> simp [SqMdSign, hi]
  rw [SqMdExpectProd]
  simp_rw [hh]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  ring

lemma SqMdSparse_char (hs : SqMdSparse ξ δ) (x : UnitAddCircle) :
    (𝔼 w, SqMdE (ξ w • x)) = ((1-δ+δ*(SqMdE x).re:ℝ):ℂ) := by
  rw [hs.2.2 (fun n => SqMdE (n • x))]
  simp only [zero_smul, one_smul, neg_smul, SqMdE_zero, SqMdE_neg, Complex.add_conj,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem SqMdSparse_decay (hs : SqMdSparse ξ δ) (x : UnitAddCircle) :
    ‖𝔼 w, SqMdE (ξ w • x)‖ ≤ Real.exp (-(8*δ*‖x‖^2)) := by
  have hr := (abs_le.mp (Complex.abs_re_le_norm (SqMdE x))).1
  rw [SqMdE_norm] at hr
  have ha : 0 ≤ 1-δ+δ*(SqMdE x).re := by
    linarith [hs.2.1, mul_le_mul_of_nonneg_left hr hs.1]
  rw [SqMdSparse_char hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hb := pow_le_pow_left₀ (by positivity) (SqMdE_dist_lower x) 2
  rw [SqMdSubNorm, SqMdE_norm, norm_one, map_one, mul_one] at hb
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left hb hs.1]

variable [DecidableEq I] {b : ℕ}

def SqMdDot (h : I → Fin b) (R : I → ℤ) : ℤ :=
  ∑ i, R i * ((h i).val : ℤ)

def SqMdRow (ξ : Ω → ℤ) (X : I → ℤ) (w : I → Ω) (i : I) := X i + ξ (w i)

lemma SqMdRow_char (ξ : Ω → ℤ) (X : I → ℤ) (h : I → Fin b) (z : UnitAddCircle) :
    (𝔼 w, SqMdE (SqMdDot h (SqMdRow ξ X w) • z)) =
      SqMdE (SqMdDot h X • z) * ∏ i, 𝔼 a, SqMdE (ξ a • (h i).val • z) := by
  have hh (w : I → Ω) :
      SqMdE (SqMdDot h (SqMdRow ξ X w) • z) =
      SqMdE (SqMdDot h X • z) * ∏ i, SqMdE (ξ (w i) • (h i).val • z) := by
    unfold SqMdDot SqMdRow
    simp only [add_mul, sum_add_distrib, add_smul, SqMdE_add, sum_smul, mul_smul,
      natCast_zsmul, SqMdE_sum]
  simp_rw [hh]
  rw [← mul_expect, SqMdExpectPi (fun i a => SqMdE (ξ a • (h i).val • z))]

theorem SqMdRow_decay (hs : SqMdSparse ξ δ) (X : I → ℤ) (h : I → Fin b)
    (z : UnitAddCircle) :
    ‖𝔼 w, SqMdE (SqMdDot h (SqMdRow ξ X w) • z)‖ ≤
      Real.exp (-(8*δ*SqMdOrbit h z)) := by
  rw [SqMdRow_char, norm_mul, SqMdE_norm, one_mul, norm_prod, SqMdOrbit, mul_sum,
    ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => SqMdSparse_decay hs _)

noncomputable def SqMdRowAvg (h : I → Fin b) (δ : ℝ) : ℝ :=
  𝔼 s : Fin b, Real.exp (-(8*δ*SqMdOrbit h (SqMdGrid s)))

theorem SqMdRow_atom [Nonempty Ω] (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : I → ℤ) (h : I → Fin b) (c : ℤ) :
    SqAnProb (fun w => (b:ℤ) ∣ SqMdDot h (SqMdRow ξ X w) - c) ≤ SqMdRowAvg h δ := by
  let L (w : I → Ω) := SqMdDot h (SqMdRow ξ X w)
  let P (w : I → Ω) := SqMdInd ((b:ℤ) ∣ L w - c)
  have hn : 0 ≤ 𝔼 w, P w := expect_nonneg fun _ _ => SqMdInd_nonneg _
  calc
    _ = ‖((𝔼 w, P w : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      rfl
    _ = ‖𝔼 s : Fin b, 𝔼 w, SqMdE ((L w - c) • SqMdGrid s)‖ := by
      simp only [P, Complex.ofReal_expect, SqMdMod_expand hb, SqMdGrid]
      rw [expect_comm]
    _ ≤ _ := by
      refine (SqMdExpectNorm _).trans (expect_le_expect fun s _ => ?_)
      rw [SqMdExpect_shift]
      exact SqMdRow_decay hs X h (SqMdGrid s)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω J : Type*} [Fintype I] [Fintype Ω] [Fintype J]
  {b : ℕ} {h : I → Fin b} {x δ τ : ℝ} {ξ : Ω → ℤ}

lemma SqMdSpectrum_freq (hb : 0 < b) (h : I → Fin b) (x : ℝ) :
    (SqMdSpectrum h x).card =
      (univ.filter fun s : Fin b => SqMdOrbit h (SqMdGrid s) ≤ x).card := by
  rw [SqMdSpectrum, SqMdRoots, filter_image, card_image_of_injective _ (SqMdGrid_inj hb)]


theorem SqMdRowAvg_dense (hb : 0 < b) (hδ : 0 ≤ δ) (h : I → Fin b) (x : ℝ) :
    SqMdRowAvg h δ ≤ (SqMdSpectrum h x).card / (b:ℝ) + Real.exp (-(8*δ*x)) := by
  have : NeZero b := ⟨hb.ne'⟩
  have hp := SqMdInd_card (fun s : Fin b => SqMdOrbit h (SqMdGrid s) ≤ x)
  rw [Fintype.card_fin] at hp
  rw [SqMdSpectrum_freq hb, ← hp, ← Fintype.expect_const (ι := Fin b) (Real.exp _),
    ← expect_add_distrib]
  apply expect_le_expect
  intro s _
  by_cases hu : SqMdOrbit h (SqMdGrid s) ≤ x
  · rw [SqMdInd_one hu]
    refine le_trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
      (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact mul_nonneg (by positivity) (SqMdOrbit_nonneg _ _)
  · rw [SqMdInd_zero hu, zero_add]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_of_not_ge hu) (by positivity)))

lemma SqMdSparse_gain {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    u ≤ (1+v) * (1-Real.exp (-u)) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right hv 1)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))))
  linarith



theorem SqMdRowAvg_sparse (hb : 0 < b) (hδ : 0 ≤ δ) {L : ℕ} (hw : SqMdWeight h ≤ L)
    (ht : 32*τ*(1+8*δ*L) ≤ 8*δ) :
    SqMdRowAvg h δ ≤ Real.exp (-(τ*SqMdWeight h)) := by
  have : NeZero b := ⟨hb.ne'⟩
  have hh (s : Fin b) :
      8*δ*SqMdOrbit h (SqMdGrid s) ≤ (1+8*δ*L) *
        (1 - Real.exp (-(8*δ*SqMdOrbit h (SqMdGrid s)))) :=
    SqMdSparse_gain (mul_nonneg (by positivity) (SqMdOrbit_nonneg _ _))
      (mul_le_mul_of_nonneg_left ((SqMdOrbit_le _ _).trans (by exact_mod_cast hw))
        (by positivity))
  have hg := expect_le_expect (s := univ) (fun s _ => hh s)
  rw [← mul_expect, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at hg
  have ha := mul_le_mul_of_nonneg_left (SqMdOrbit_mean hb h)
    (show 0 ≤ 8*δ by positivity)
  have hc := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (SqMdWeight h))
  unfold SqMdRowAvg
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_left _ (show 0 < 1+8*δ*L by positivity)
  linarith


def SqMdKernel (R : J → I → ℤ) (h : I → Fin b) : Prop :=
  ∀ j, (b:ℤ) ∣ SqMdDot h (R j)

def SqMdRows (ξ : Ω → ℤ) (X : J → I → ℤ) (w : J → I → Ω) (j : J) : I → ℤ :=
  SqMdRow ξ (X j) (w j)

variable [DecidableEq I] [DecidableEq J] [Nonempty Ω]

theorem SqMdKernel_prob (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (h : I → Fin b) :
    SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) h) ≤
      SqMdRowAvg h δ ^ Fintype.card J := by
  let P (j : J) (z : I → Ω) := (b:ℤ) ∣ SqMdDot h (SqMdRow ξ (X j) z)
  have hh (w : J → I → Ω) :
      SqAnInd (SqMdKernel (SqMdRows ξ X w) h) = ∏ j, SqAnInd (P j (w j)) := by
    change SqAnInd (∀ j, P j (w j)) = _
    by_cases hw : ∀ j, P j (w j)
    · rw [SqAnInd_true hw]
      exact (prod_eq_one (fun j _ => SqAnInd_true (hw j))).symm
    rw [SqAnInd_false hw]
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    exact (prod_eq_zero (mem_univ j) (SqAnInd_false hj)).symm
  unfold SqAnProb
  simp_rw [hh]
  rw [SqMdExpectPi (fun j z => SqAnInd (P j z)), ← card_univ, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => SqAnInd_nonneg _)
  intro j _
  simpa only [P, SqAnProb, sub_zero] using SqMdRow_atom hb hs (X j) h 0

theorem SqMdKernel_prob_dense (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (h : I → Fin b) (x : ℝ) :
    SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) h) ≤
      ((SqMdSpectrum h x).card / (b:ℝ) + Real.exp (-(8*δ*x))) ^ Fintype.card J :=
  (SqMdKernel_prob hb hs X h).trans (pow_le_pow_left₀
    (expect_nonneg fun _ _ => (Real.exp_pos _).le) (SqMdRowAvg_dense hb hs.1 h x) _)

theorem SqMdKernel_prob_sparse (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) {L : ℕ} (hw : SqMdWeight h ≤ L) (ht : 32*τ*(1+8*δ*L) ≤ 8*δ) :
    SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) h) ≤
      Real.exp (-(Fintype.card J * τ)) ^ SqMdWeight h := by
  refine (SqMdKernel_prob hb hs X h).trans ((pow_le_pow_left₀
    (expect_nonneg fun _ _ => (Real.exp_pos _).le) (SqMdRowAvg_sparse hb hs.1 hw ht) _).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω J : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype J]
  {b L : ℕ} {u δ τ : ℝ} {ξ : Ω → ℤ}

noncomputable def SqMdCost (D : Finset (Fin b)) (h : I → Fin b) :=
  (univ.filter fun i => h i ∉ D).card

lemma SqMdCost_sum (I : Type*) [Fintype I] [DecidableEq I] (D : Finset (Fin b))
    (hu : 0 ≤ u) :
    (∑ h : I → Fin b, u ^ SqMdCost D h) ≤ (D.card + b*u) ^ Fintype.card I := by
  let f (v : Fin b) : ℝ := if v ∉ D then u else 1
  have he (h : I → Fin b) : u ^ SqMdCost D h = ∏ i, f (h i) := by
    rw [SqMdCost, ← prod_const]
    exact prod_filter (s := univ) (fun i => h i ∉ D) (fun _ => u)
  have hn (v : Fin b) : 0 ≤ f v := by unfold f; split <;> positivity
  have hf (v : Fin b) : f v ≤ (if v ∈ D then (1:ℝ) else 0) + u := by
    by_cases hv : v ∈ D <;> simp [hv, f, hu]
  have hs := sum_le_sum (s := univ) (fun v _ => hf v)
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : I => f), prod_const, card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hn _) hs _

lemma SqMdCost_card (hb : 0 < b) (D : Finset (Fin b)) (T : Finset (I → Fin b))
    (ht : ∀ h ∈ T, SqMdCost D h ≤ L) :
    (T.card : ℝ) ≤ (b:ℝ)^L * (D.card + 1:ℝ)^Fintype.card I := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hm := SqMdCost_sum I D (inv_nonneg.mpr hb'.le)
  rw [mul_inv_cancel₀ hb'.ne'] at hm
  have hi (h : I → Fin b) (h' : h ∈ T) : (1:ℝ) ≤ (b:ℝ)^L * ((b:ℝ)⁻¹)^SqMdCost D h := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by exact_mod_cast hb) (ht h h'))
  calc
    _ = ∑ _h ∈ T, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum hi
    _ = (b:ℝ)^L * ∑ h ∈ T, ((b:ℝ)⁻¹)^SqMdCost D h := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (subset_univ T) (fun _ _ _ => by positivity)).trans hm) (by positivity)

lemma SqMdWeight_sum (I : Type*) [Fintype I] [DecidableEq I] (hb : 0 < b)
    (hu : 0 ≤ u) (T : Finset (I → Fin b)) (ht : ∀ h ∈ T, 0 < SqMdWeight h) :
    (∑ h ∈ T, u ^ SqMdWeight h) ≤ Real.exp (Fintype.card I * (b*u)) - 1 := by
  let z : Fin b := ⟨0,hb⟩
  let O (_ : I) := z
  have ho : SqMdWeight O = 0 := by simp [SqMdWeight, O, z]
  have hno : O ∉ T := fun h => (ht O h).ne' ho
  have he (h : I → Fin b) : SqMdWeight h = SqMdCost {z} h := by
    simp [SqMdWeight, SqMdCost, Fin.ext_iff, z]
  rw [le_sub_iff_add_le, add_comm, ← pow_zero u, ← ho, ← sum_insert (f := fun h => u ^ SqMdWeight h) hno]
  simp_rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    ((SqMdCost_sum I {z} hu).trans ?_)
  rw [card_singleton, Nat.cast_one, add_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

noncomputable def SqMdThin (I : Type*) [Fintype I] [DecidableEq I] (b L : ℕ) :=
  (univ : Finset (I → Fin b)).filter fun h => 0 < SqMdWeight h ∧ SqMdWeight h ≤ L

noncomputable def SqMdThinErr (i j b : ℕ) (τ : ℝ) :=
  Real.exp (i * (b * Real.exp (-(j * τ)))) - 1

variable [Nonempty Ω] [DecidableEq J]



theorem SqMdThin_count (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (ht : 32*τ*(1+8*δ*L) ≤ 8*δ) :
    (∑ h ∈ SqMdThin I b L, SqAnProb (fun w => SqMdKernel (SqMdRows ξ X w) h)) ≤
      SqMdThinErr (Fintype.card I) (Fintype.card J) b τ := by
  refine le_trans ?_ (SqMdWeight_sum I hb (Real.exp_pos _).le (SqMdThin I b L)
    (fun h hh => (mem_filter.mp hh).2.1))
  exact sum_le_sum fun h hh => SqMdKernel_prob_sparse hb hs X (mem_filter.mp hh).2.2 ht

theorem SqMdThin_prob (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (ht : 32*τ*(1+8*δ*L) ≤ 8*δ) :
    SqAnProb (fun w => ∃ h ∈ SqMdThin I b L, SqMdKernel (SqMdRows ξ X w) h) ≤
      SqMdThinErr (Fintype.card I) (Fintype.card J) b τ :=
  (SqAnProb_union _ _).trans (SqMdThin_count hb hs X ht)

end
end
