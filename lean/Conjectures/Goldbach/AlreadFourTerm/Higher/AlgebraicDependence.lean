import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M06258 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open MvPolynomial

namespace w450958

variable {σ τ : Type}

def w526300 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w567830 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w526300 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w526300
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w526300]

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, Int.natAbs_neg]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (P + Q) (P.support ∪ Q.support) support_add,
    w567830 P (P.support ∪ Q.support) Finset.subset_union_left,
    w567830 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w856059 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w802252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w802252]
  · simp [w526300, support_monomial, hc]

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w856059 _ _).trans ?_
  unfold w526300
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w856059 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w289370, Int.natAbs_mul]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w289370]
  rfl

theorem w192587 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w775602]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w473754 (P : MvPolynomial σ ℤ) (n : ℕ) : w526300 (P ^ n) ≤ w526300 P ^ n := by
  simpa using w192587 (Finset.range n) fun _ => P

theorem w097468 (f : σ → τ) (P : MvPolynomial σ ℤ) : w526300 (rename f P) ≤ w526300 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, w289370]

theorem w663916 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem w585398 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem w312832 (P : MvPolynomial σ ℤ) (i : σ) :
    w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (w663916 P ha i)

theorem infLeHt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ w526300 (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ w526300 (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := w856059 _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w231464 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem w721313 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change w526300 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, w289370]
  norm_num

theorem w191211 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change w526300 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, w289370]

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (w423254 P).le.trans hP.2⟩

theorem w996726 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc w526300 (P + Q) ≤ w526300 P + w526300 Q := w187810 _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (w748342 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc w526300 (P ^ k) ≤ w526300 P ^ k := w473754 _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(w585398 P i).trans (hP.1.trans (by omega)), ?_⟩
  calc w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := w312832 P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring

theorem w903527 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (w097468 f P).trans hP.2⟩

theorem w797177 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha)

theorem w418337 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := infLeHt s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring

theorem w524220 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact w248387 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w225877 {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, BddDegA b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ w526300 (C (P.coeff d)) * w526300 (∏ i ∈ d.support, Q i ^ d i) := w748342 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, w289370]
        refine Nat.mul_le_mul_left _ ((w192587 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hsum))

theorem w459499 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA g' (Q i)) : BddDegA (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (w225877 P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc w526300 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (w856059 _ _).trans (Finset.sum_le_sum fun d hd => (w225877 P hP.1 Q hQ hd).2)
      _ = w526300 P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

theorem w509983 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (u : ℤˣ) : BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using w480969 hP

theorem w975226 {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have htermA : ∀ p : Equiv.Perm τ, BddDegA (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    w509983 (w524220 Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := infLeHt Finset.univ _ fun p (_ : p ∈ Finset.univ) => htermA p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have w618006 : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ w618006
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf

theorem w044159 {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : BddDegA g P) : BddDegA g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs := (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

theorem w957480 (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]

theorem w672789 (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [w957480, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

theorem w887712 {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : BddDegA g R) (a : σ →₀ ℕ) :
    BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine w044159 (Finsupp.sumElim a) (fun b b' h => ?_) (w672789 R a) (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem w670129 {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : BddDegA g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1), fun k => ?_⟩
  refine w044159 (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem w976146 (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl

theorem w244046 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : w596923 g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [w976146 R]
  have htermA : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        w526300 (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := w903527 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (w748342 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, w289370, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := infLeHt _ _ htermA
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

end w450958

open w450958 in
theorem w951798 : w450958 := by
  intro σ τ g g' P Q
  refine ⟨w586498, w231464 g, w721313, fun m hm => w191211 hm, w480969, w996726,
    w248387, w266155, w954167, w903527, w797177,
    fun hP f hf => w459499 hP f hf, fun s f hf => ⟨w418337 s f hf, w524220 s f hf⟩,
    fun M hM => w975226 M hM, fun R hR a => w887712 hR a,
    fun R hR => w670129 hR, fun R hR => w244046 hR⟩

end Arithmetic.V.w618655
end
end

/- P.M83234 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w199437

theorem w627757 {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanA]

theorem w486278 {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanA⟩ := w627757 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, w382661, w487726⟩ := w627757 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card w382661
    rw [w487726, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := w382661
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanA]
    exact Submodule.subset_span ⟨m, rfl⟩

theorem w835024 {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (L : IntermediateField ℚ K)
    (N : Matrix n n K) (h : ∀ i j, N i j ∈ L) : N.det ∈ L := by
  let N' : Matrix n n L := fun i j => ⟨N i j, h i j⟩
  have hN : N = L.val.mapMatrix N' := by
    ext i j
    rfl
  rw [hN, ← AlgHom.map_det]
  exact N'.det.2

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

theorem w568469 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp

theorem v190449 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_self_pow (by omega) (b + 2)).trans' (by omega)).trans (hG.2 b)

theorem w632534 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : G (G (G b)) ≤ G^[99] b := by
  have hidAux : id ≤ G := fun c => v190449 hG c
  have h := Function.id_le_iterate_of_id_le hidAux 96 (G^[3] b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact h

end w199437

theorem w351493 : w769760 := by
  intro G G' hGG' w571516 hR E g L μ ι _ A b hι w914168 w050337
  classical
  obtain ⟨c', hc'⟩ := w050337
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := w199437.w486278 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkkImpl
    by_contra hNeA
    exact hdetAux (Matrix.det_zero_of_column_eq hNeA fun i => by simp [M, hkkImpl])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have mulLeAdd : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetAux]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · have hG := hGG'.1
    have htop : G (G (G g)) ≤ G' g := (w199437.w632534 hG g).trans (hGG'.2 g)
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have w795981 : ∀ k₁ k₂, M k₁ k₂ ∈ L ∧ w854558 g E.y (M k₁ k₂) := fun k₁ k₂ => (w914168 (f k₁)).2 (e k₂)
      have hentry : ∀ k₁ k₂, M.updateCol k (b ∘ f) k₁ k₂ ∈ L ∧
          w854558 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact (w914168 (f k₁)).1
        · exact w795981 k₁ k₂
      have hvalAux : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hvalAux]
      have hd := (hR E g (Fin r)).2 M hcard fun k₁ k₂ => (w795981 k₁ k₂).2
      have hn := (hR E g (Fin r)).2 _ hcard fun k₁ k₂ => (hentry k₁ k₂).2
      have hinv := (w571516 E (G g) _ _ hd hd).2.2.2.1
      have hn' := w199437.w968506 (w199437.v190449 hG (G g)) hn
      have hprodA := (w571516 E (G (G g)) _ _ hinv hn').2.1
      exact ⟨L.mul_mem (L.inv_mem (w199437.w835024 L M fun k₁ k₂ => (w795981 k₁ k₂).1))
        (w199437.w835024 L _ fun k₁ k₂ => (hentry k₁ k₂).1), w199437.w968506 htop hprodA⟩
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      have h1 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
      exact ⟨L.zero_mem, w199437.w568469 _
        (h1.trans (((w199437.v190449 hG _).trans (w199437.v190449 hG _)).trans htop))⟩
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hspanA m)
    have hlinAux : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlinAux, ← hc', hlinAux]
    simp only [mulLeAdd, hc']

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M20717 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial Module IntermediateField

private theorem w184356 {σ R : Type} [CommRing R] (f : σ → Polynomial R)
    (hf : ∀ i, (f i).natDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval f P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap ℤ (Polynomial R) (P.coeff d)).natDegree = 0 := by
    rw [eq_intCast]; exact Polynomial.natDegree_intCast _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left _ (hf i)).trans (by simp))

private theorem w143332 {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) (B : ℕ) (hint : ∀ l, IsIntegral F (w l)) (hdegAux : ∀ l, (minpoly F (w l)).natDegree ≤ B) :
    finrank F (adjoin F (Set.range w)) ≤ B ^ Fintype.card ι := by
  classical
  have key : ∀ s : Finset ι, finrank F (adjoin F (w '' s)) ≤ B ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union,
        Finset.card_insert_of_notMem ha, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
      rw [adjoin.finrank (hint a)]
      exact hdegAux a
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

private theorem finrankEqSum {F K ι : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) [FiniteDimensional F (adjoin F (Set.range w))] :
    ∃ n : ι → ℕ, (∀ l, n l ≤ finrank F (adjoin F (Set.range w)) ^ 2) ∧
      adjoin F (Set.range w) = F⟮∑ l, (n l : K) * w l⟯ := by
  classical
  set L := adjoin F (Set.range w) with hL
  set D := finrank F L with den12
  let Ω := AlgebraicClosure F
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  have hA : Fintype.card (L →ₐ[F] Ω) = D := AlgHom.card F L Ω
  let v : ι → L := fun l => ⟨w l, subset_adjoin F _ (Set.mem_range_self l)⟩
  let mvPLeCard := (Finset.univ : Finset ((L →ₐ[F] Ω) × (L →ₐ[F] Ω))).filter fun p => p.1 ≠ p.2
  let lin : (L →ₐ[F] Ω) × (L →ₐ[F] Ω) → MvPolynomial ι Ω := fun p => ∑ l, C (p.1 (v l) - p.2 (v l)) * X l
  have w451081 : ∀ p ∈ mvPLeCard, lin p ≠ 0 := by
    intro p hp hzeroA
    apply (Finset.mem_filter.1 hp).2
    apply adjoin_algHom_ext
    rintro _ ⟨l, rfl⟩
    have h := congrArg (fun q : MvPolynomial ι Ω => q.coeff (Finsupp.single l 1)) hzeroA
    simp only [lin, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero] at h
    exact sub_eq_zero.1 h
  let S : ι → Finset Ω := fun _ => (Finset.range (D ^ 2 + 1)).image (Nat.cast : ℕ → Ω)
  have hdegAux : ∀ l, (∏ p ∈ mvPLeCard, lin p).degreeOf l < (S l).card := by
    intro l
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h1 : (∏ p ∈ mvPLeCard, lin p).totalDegree ≤ mvPLeCard.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
    have h2 : mvPLeCard.card ≤ D ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Finset.card_univ, Fintype.card_prod, hA, sq]
    have := degreeOf_le_totalDegree (∏ p ∈ mvPLeCard, lin p) l
    omega
  obtain ⟨x, hxS, hxQ⟩ : ∃ x : ι → Ω, (∀ l, x l ∈ S l) ∧ eval x (∏ p ∈ mvPLeCard, lin p) ≠ 0 := by
    by_contra! h
    exact (Finset.prod_ne_zero_iff.2 w451081) (eq_zero_of_eval_zero_at_prod_finset _ S hdegAux h)
  have hx : ∀ l, ∃ k, k ≤ D ^ 2 ∧ (k : Ω) = x l := by
    intro l
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.1 (hxS l)
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hkx⟩
  choose n hn hnx using hx
  refine ⟨n, hn, ?_⟩
  let ϑ : L := ∑ l, (n l : L) * v l
  have hValuePos_4 : (ϑ : K) = ∑ l, (n l : K) * w l := by simp [ϑ, v]
  have hdist : ∀ σ τ : L →ₐ[F] Ω, σ ≠ τ → σ ϑ ≠ τ ϑ := by
    intro σ τ hNeA heq
    have hmem : (σ, τ) ∈ mvPLeCard := Finset.mem_filter.2 ⟨Finset.mem_univ _, hNeA⟩
    have h := Finset.prod_ne_zero_iff.1 (by simpa [map_prod] using hxQ) (σ, τ) hmem
    apply h
    simp only [lin, map_sum, map_mul, eval_C, eval_X, ← hnx]
    rw [← sub_eq_zero] at heq
    rw [← heq]
    simp only [ϑ, map_sum, map_mul, map_natCast]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hint : IsIntegral F ϑ := IsIntegral.of_finite F ϑ
  have w639494 : (minpoly F ϑ).map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hinj : Function.Injective fun σ : L →ₐ[F] Ω => σ ϑ := fun σ τ h => by
    by_contra hNeA
    exact hdist σ τ hNeA h
  have hD : D ≤ (minpoly F ϑ).natDegree := by
    rw [← hA]
    calc Fintype.card (L →ₐ[F] Ω)
        = (Finset.univ.image fun σ : L →ₐ[F] Ω => σ ϑ).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((minpoly F ϑ).map (algebraMap F Ω)).roots.toFinset.card := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots w639494, Polynomial.IsRoot,
            Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      _ ≤ _ := (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have w427263 : IsIntegral F (ϑ : K) := IntermediateField.isIntegral_iff.1 hint
  have hle : F⟮(ϑ : K)⟯ ≤ L := adjoin_simple_le_iff.2 ϑ.2
  rw [← hValuePos_4]
  refine (eq_of_le_of_finrank_le hle ?_).symm
  rw [adjoin.finrank w427263, ← IntermediateField.minpoly_eq]
  exact hD

private theorem w372673 {G : ℕ → ℕ} (hD : w016549 G) (E : w198150) (g : ℕ) {γ ι : Type}
    [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K) (hc : E.FamA g c) (hw : E.FamA g w)
    (halg : ∀ l, IsAlgebraic (gen c) (w l)) (l : ι) : (minpoly (gen c) (w l)).natDegree ≤ G g := by
  have hcard : Fintype.card Unit ≤ g := by
    have := Fintype.card_pos_iff.2 ⟨l⟩
    have := hw.2.1
    rw [Fintype.card_unit]
    omega
  have hz : E.FamA g (fun _ : Unit => w l) := ⟨hw.1, hcard, fun _ => hw.2.2 l⟩
  have hnot : ¬ AlgebraicIndependent (gen c) (fun _ : Unit => w l) := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h (halg l)
  obtain ⟨P, hPb, hP0, i, w513159⟩ := hD E g γ Unit c (fun _ => w l) hc hz hnot
  let f : γ ⊕ Unit → Polynomial (gen c) :=
    Sum.elim (fun j => Polynomial.C ⟨c j, subset_adjoin _ _ ⟨j, rfl⟩⟩) fun _ => Polynomial.X
  have heval : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.aeval (w l) (aeval f R) = aeval (Sum.elim c fun _ => w l) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f]
  have hderiv : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.derivative (aeval f R) = aeval f (pderiv (Sum.inr ()) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f, Derivation.leibniz] <;> ring
  have hNeA : aeval f P ≠ 0 := by
    intro h0
    apply w513159
    rw [← heval, ← hderiv, h0]
    simp
  have oneLeExpExp : Polynomial.aeval (w l) (aeval f P) = 0 := by rw [heval]; exact hP0
  refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hNeA oneLeExpExp)).trans ?_
  refine (w184356 f (fun j => ?_) P).trans hPb.1
  cases j <;> simp [f]

private theorem w586498Aux20717 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : BddDegA e H) :
    BddDegA e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506Aux20717 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x :=
  let ⟨H, h0, hb, hz⟩ := hx
  ⟨H, h0, w586498Aux20717 h hb, hz⟩

private theorem w085218 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem w324033 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w085218 hG) hij b

private theorem w407962 {ι : Type} [Fintype ι] (n : ι → ℕ) (e : ℕ) (he : 1 ≤ e) (hs : ∑ l, n l ≤ 2 ^ e) :
    BddDegA e (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ) := by
  classical
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine le_trans ?_ hs
    have hsub : (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).support ⊆
        Finset.univ.image fun l => Finsupp.single l 1 := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, coeff_sum] at hd
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [coeff_C_mul, coeff_X] at hk
      split_ifs at hk with h
      · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩
      · simp at hk
    have hcoeff : ∀ l, (∑ k, C (n k : ℤ) * X k : MvPolynomial ι ℤ).coeff (Finsupp.single l 1) = n l := by
      intro l
      simp only [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc _ ≤ ∑ d ∈ Finset.univ.image (fun l => Finsupp.single l 1),
          ((∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).coeff d).natAbs := Finset.sum_le_sum_of_subset hsub
      _ = ∑ l, n l := by
          rw [Finset.sum_image fun a _ b _ h => (Finsupp.single_left_inj one_ne_zero).1 h]
          simp only [hcoeff, Int.natAbs_natCast]

theorem w985522 : w723332 := by
  intro G G' hGG' hR w886360 E g γ ι _ _ c w hc hw halg
  classical
  have hG := hGG'.1
  have hdegAux := w372673 w886360 E g c w hc hw halg
  have hint : ∀ l, IsIntegral (gen c) (w l) := fun l => (halg l).isIntegral
  have : FiniteDimensional (gen c) (adjoin (gen c) (Set.range w)) :=
    finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  have hDle := w143332 w (G g) hint hdegAux
  obtain ⟨n, hn, w102878⟩ := finrankEqSum (F := gen c) w
  have hgB : g + 2 ≤ G g := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (hG.2 g)
  have h2g : 2 * g + 1 ≤ G g + 2 := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    nlinarith
  have hcard : Fintype.card ι ≤ g := hw.2.1
  have w634891 : finrank (gen c) (adjoin (gen c) (Set.range w)) ≤ G g ^ g :=
    hDle.trans (Nat.pow_le_pow_right (by omega) hcard)
  have hbig : G g ^ (2 * g + 1) ≤ G (G g) :=
    calc G g ^ (2 * g + 1) ≤ (G g + 2) ^ (2 * g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h2g
      _ ≤ G (G g) := hG.2 _
  have hsum : ∑ l, n l ≤ 2 ^ G (G g) :=
    calc ∑ l, n l ≤ ∑ _l : ι, G g ^ g * G g ^ g :=
          Finset.sum_le_sum fun l _ => (hn l).trans (by rw [sq]; exact Nat.mul_le_mul w634891 w634891)
      _ = Fintype.card ι * (G g ^ g * G g ^ g) := by simp
      _ ≤ G g * (G g ^ g * G g ^ g) := Nat.mul_le_mul_right _ (by omega)
      _ = G g ^ (2 * g + 1) := by ring
      _ ≤ G (G g) := hbig
      _ ≤ 2 ^ G (G g) := Nat.lt_two_pow_self.le
  have h3 : G (G (G g)) ≤ G' g := by
    have := w324033 hG (show 3 ≤ 99 by norm_num) g
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this.trans (hGG'.2 g)
  have h2 : G (G g) ≤ G' g := (w085218 hG _).trans h3
  have liftAux_38 : G g ≤ G (G g) := w085218 hG _
  have hmem : ∀ l, w l ∈ adjoin (gen c) (Set.range w) := fun l => subset_adjoin _ _ ⟨l, rfl⟩
  have w577423 : ∑ l, (n l : E.K) * w l ∈ adjoin (gen c) (Set.range w) :=
    sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (hmem l)
  have w596670 : IsIntegral (gen c) (∑ l, (n l : E.K) * w l) :=
    IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite (gen c)
      (⟨_, w577423⟩ : adjoin (gen c) (Set.range w)))
  refine ⟨∑ l, (n l : E.K) * w l, ?_, ?_, w596670.isAlgebraic, ?_, fun l => w102878 ▸ hmem l⟩
  · exact sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (subset_adjoin _ _ ⟨l, rfl⟩)
  · have hq : w913216 (G (G g)) w (∑ l, (n l : E.K) * w l) :=
      ⟨∑ l, C (n l : ℤ) * X l, 1, w407962 n _ (by omega) hsum,
        ⟨by simp, by rw [support_one]; simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    exact w968506Aux20717 h3
      ((hR E (G (G g)) ι).1 w _ (fun l => w968506Aux20717 (by omega) (hw.2.2 l)) hq)
  · rw [← adjoin.finrank w596670, ← w102878]
    exact w634891.trans ((Nat.pow_le_pow_right (by omega) (by omega : g ≤ 2 * g + 1)).trans (hbig.trans h2))

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M61829 -/
section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private theorem w586498Aux61829 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : BddDegA e P) :
    BddDegA e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem w968506Aux61829 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498Aux61829 hee hb, hz⟩

private theorem w424165Aux61829 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b := by
  have hpowA : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have hgood := hG.2 b
  omega

private theorem w560497 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgood := hG.2 b
  nlinarith

private theorem w772363 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (w424165Aux61829 h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem w672789 {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem w302375 {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem w887712 {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : BddDegA e R)
    (a : α →₀ ℕ) : BddDegA e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← w672789]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [w302375] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [w672789]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem w903527 {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA e P) {f : σ → τ}
    (hf : Function.Injective f) : BddDegA e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem w041121 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra htrAux
  have w627888 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, htrAux⟩
  have := hmax _ w627888
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem w523646 : w856814 := by
  intro G G' hL w571516 hC E g ι _ z hz hDepPos_3
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := w041121 z hDepPos_3
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have w220392 : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, hJA, hIJ⟩ := w220392.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have w611094 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (hJA.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset w611094).fintype
  have w050912 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have w033702 : (Set.range E.y).encard ≤ J.encard :=
    (w050912.encard_le_eRk_of_subset (Set.subset_union_right.trans hJA.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have w154645 : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have w094396 : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have w454308 : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have w363120 : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := w154645.symm
        _ ≤ J.encard := w033702
        _ ≤ I.encard + Q.encard := w363120
        _ ≤ S.card + Fintype.card Q := by rw [w454308]; exact add_le_add w094396 le_rfl
    exact_mod_cast h
  have w940895 : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← w454308, ← w154645]
      exact Set.encard_le_encard w611094
    exact_mod_cast h
  have w435797 : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 hJA.indep
  have w687786 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert w435797.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set w718370 := Subalgebra.algebraicClosure R₀ E.K
  have w369572 : AlgebraicIndependent w718370 (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 w687786).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have hPowEqAeval : ∀ t, w854558 (G g) E.y (E.y t) := (w571516 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have w839725 : g ≤ G g := w424165Aux61829 hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have w595072 : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have w480896 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := w560497 hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have saturatedFam : E.FamA (G g) w := by
    refine ⟨hz.1.trans w839725, w480896, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := w611094 q q.2
      change w854558 (G g) E.y (q : E.K)
      rw [← ht]
      exact hPowEqAeval t
    · exact w968506Aux61829 w839725 (hz.2.2 i₀)
    · exact w968506Aux61829 w839725 (hz.2.2 s)
  obtain ⟨H, hH0, w954584, w387121⟩ := hC E (G g) (Q ⊕ Option S) w saturatedFam w595072
  have w231329 : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 hH0
  obtain ⟨a, ha⟩ := ne_zero_iff.1 w231329
  have hcb : BddDegA (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := w887712 w954584 a
  have w467999 : ∀ o, v o ∈ w718370 := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] w718370 := aeval fun o => ⟨v o, w467999 o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* w718370) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have hmapAux : map (φ : MvPolynomial (Option S) ℤ →+* w718370) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    w369572.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact w387121)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q w718370 => P.coeff a) hmapAux
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact w586498Aux61829 (w772363 hL g) (w903527 hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end Arithmetic.V.w618655.CardAbs
end

/- P.M50911 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private lemma w105824 {σ : Type} {q : MvPolynomial σ ℤ} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).totalDegree = n * q.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hq) hq, ih]
    ring

private lemma w548354 {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    {q : MvPolynomial σ ℤ} (hW : W.Monic) (hc : ∀ k, (W.coeff k).totalDegree ≤ g) (h : W.eval q = 0) :
    q.totalDegree ≤ g := by
  by_contra hd
  push Not at hd
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hd
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hW.coeff_natDegree, one_mul] at h
  obtain ⟨m, hm⟩ : ∃ m, W.natDegree = m + 1 := by
    rcases hn : W.natDegree with _ | m
    · rw [hn] at h
      simp at h
    · exact ⟨m, rfl⟩
  rw [hm] at h
  have hS : (∑ i ∈ Finset.range (m + 1), W.coeff i * q ^ i).totalDegree ≤ g + m * q.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (W.coeff i * q ^ i).totalDegree ≤ (W.coeff i).totalDegree + (q ^ i).totalDegree := totalDegree_mul _ _
      _ ≤ g + m * q.totalDegree := by
        rw [w105824 hq]
        exact add_le_add (hc i) (Nat.mul_le_mul_right _ hi')
  have heq := congrArg totalDegree (eq_neg_of_add_eq_zero_right h)
  rw [totalDegree_neg, w105824 hq] at heq
  rw [← heq] at hS
  nlinarith

private lemma w845376 {P : Polynomial ℂ} (hP : P.Monic) {x : ℂ} (hx : P.eval x = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖x‖ ≤ 1
  · linarith
  push Not at h1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hx
  obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := by
    rcases hn : P.natDegree with _ | m
    · rw [hn] at hx
      simp at hx
    · exact ⟨m, rfl⟩
  rw [hm] at hx hS ⊢
  have hle : ‖x‖ ^ (m + 1) ≤ (∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖) * ‖x‖ ^ m := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right hx, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at hle
  have : ‖x‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖ :=
    le_of_mul_le_mul_left (by linarith [hle]) hpos
  linarith

private lemma w644810 {τ : Type} [Fintype τ] (P : MvPolynomial τ ℤ) {z : τ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval₂ (Int.castRingHom ℂ) z P‖ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) := by
  rw [eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simp [norm_prod, hz]

private lemma w340971 {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (e : ℕ) :
    ∑ j : Fin N, ω ^ ((j : ℕ) * e) = if N ∣ e then (N : ℂ) else 0 := by
  have hs : ∑ j : Fin N, ω ^ ((j : ℕ) * e) = ∑ j ∈ Finset.range N, (ω ^ e) ^ j := by
    simp_rw [mul_comm _ e, pow_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (ω ^ e) ^ j) N
  rw [hs]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd e).mpr h]
    simp
  · have h1 : ω ^ e ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd e).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm e N, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]

private lemma w267772 {N a m : ℕ} (ha : a < N) (hm : m < N) : N ∣ a + (N - m) ↔ a = m := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · have h2 : N * (c + 1 + 1) = N * c + 2 * N := by ring
      omega
  · intro h
    subst h
    exact ⟨1, by omega⟩

private lemma w108630 {τ : Type} [Fintype τ] [DecidableEq τ] {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (P : MvPolynomial τ ℤ) (hP : ∀ a ∈ P.support, ∀ i, a i < N) (m : τ →₀ ℕ) (hm : ∀ i, m i < N) :
    (P.coeff m : ℂ) * (N : ℂ) ^ Fintype.card τ =
      ∑ k : τ → Fin N, eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) P * ∏ i, ω ^ ((k i : ℕ) * (N - m i)) := by
  simp_rw [eval₂_eq', Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ a ∈ P.support, ∑ k : τ → Fin N, (Int.castRingHom ℂ) (P.coeff a) * (∏ i, (ω ^ (k i : ℕ)) ^ a i) *
      ∏ i, ω ^ ((k i : ℕ) * (N - m i)) = if a = m then (P.coeff a : ℂ) * (N : ℂ) ^ Fintype.card τ else 0 := by
    intro a ha
    have h1 : ∀ k : τ → Fin N, (Int.castRingHom ℂ) (P.coeff a) * (∏ i, (ω ^ (k i : ℕ)) ^ a i) *
        ∏ i, ω ^ ((k i : ℕ) * (N - m i)) = (P.coeff a : ℂ) * ∏ i, ω ^ ((k i : ℕ) * (a i + (N - m i))) := by
      intro k
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, mul_add]
    simp_rw [h1, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (κ := fun _ => Fin N) (fun i (j : Fin N) => ω ^ ((j : ℕ) * (a i + (N - m i))))]
    simp_rw [w340971 hω, w267772 (hP a ha _) (hm _)]
    by_cases ham : a = m
    · subst ham
      simp
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ m i := by
        by_contra hNeA
        push Not at hNeA
        exact ham (Finsupp.ext hNeA)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [ham]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    simp

private lemma w571760 {τ : Type} [Fintype τ] {g : ℕ} {W : Polynomial (MvPolynomial τ ℤ)}
    {q : MvPolynomial τ ℤ} (hW : W.Monic) (w703229 : w596923 g W) (hq : W.eval q = 0) (m : τ →₀ ℕ) :
    ((q.coeff m).natAbs : ℝ) ≤ 1 + g * 2 ^ g := by
  classical
  have hdegAux : q.totalDegree ≤ g := w548354 hW (fun k => (w703229.2 k).1) hq
  by_cases hm : m ∈ q.support
  swap
  · rw [notMem_support_iff.mp hm]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity
  have hN : g + 1 ≠ 0 := by omega
  have hω := Complex.isPrimitiveRoot_exp (g + 1) hN
  set ω := Complex.exp (2 * Real.pi * Complex.I / ((g + 1 : ℕ) : ℂ))
  have hexpAux : ∀ a ∈ q.support, ∀ i, a i < g + 1 := fun a ha i =>
    Nat.lt_succ_of_le (((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree q i)).trans hdegAux)
  have honeA : ‖ω‖ = 1 := hω.norm'_eq_one hN
  have hvalAux : ∀ k : τ → Fin (g + 1),
      ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q‖ ≤ 1 + g * 2 ^ g := by
    intro k
    have hz : ∀ i, ‖ω ^ (k i : ℕ)‖ = 1 := fun i => by rw [norm_pow, honeA, one_pow]
    set φ := eval₂Hom (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ))
    have h0 : (W.map φ).eval (φ q) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq, map_zero]
    have hc := w845376 (hW.map φ) h0
    rw [hW.natDegree_map] at hc
    calc ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q‖ = ‖φ q‖ := rfl
      _ ≤ 1 + ∑ i ∈ Finset.range W.natDegree, ‖(W.map φ).coeff i‖ := hc
      _ ≤ 1 + ∑ i ∈ Finset.range W.natDegree, (2 : ℝ) ^ g := by
        gcongr with i hi
        rw [Polynomial.coeff_map]
        refine (w644810 _ hz).trans ?_
        exact_mod_cast (w703229.2 i).2
      _ ≤ 1 + g * 2 ^ g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact_mod_cast w703229.1
  have hc := w108630 hω q hexpAux m (hexpAux m hm)
  have hle : ‖(q.coeff m : ℂ)‖ * ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ ≤
      ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ * (1 + g * 2 ^ g) := by
    calc ‖(q.coeff m : ℂ)‖ * ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ
        = ‖(q.coeff m : ℂ) * ((g + 1 : ℕ) : ℂ) ^ Fintype.card τ‖ := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖∑ k : τ → Fin (g + 1), eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q *
          ∏ i, ω ^ ((k i : ℕ) * (g + 1 - m i))‖ := by rw [hc]
      _ ≤ ∑ k : τ → Fin (g + 1), ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q *
          ∏ i, ω ^ ((k i : ℕ) * (g + 1 - m i))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : τ → Fin (g + 1), (1 + g * 2 ^ g : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_prod]
        simp only [norm_pow, honeA, one_pow, Finset.prod_const_one, mul_one]
        exact hvalAux k
      _ = ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ * (1 + g * 2 ^ g) := by
        simp [Finset.card_univ]
        ring
  have hpos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ := by positivity
  have h2 : ‖(q.coeff m : ℂ)‖ ≤ 1 + g * 2 ^ g := le_of_mul_le_mul_right (by linarith [hle]) hpos
  rw [Complex.norm_intCast] at h2
  simpa [Nat.cast_natAbs] using h2

private lemma w797177 {τ : Type} [Fintype τ] {g : ℕ} (q : MvPolynomial τ ℤ) (hdegAux : q.totalDegree ≤ g) :
    q.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  have hexpAux : ∀ a ∈ q.support, ∀ i, a i ≤ g := fun a ha i =>
    ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree q i)).trans hdegAux
  calc q.support.card ≤ (Finset.univ : Finset (τ → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) g, by omega⟩)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext i
        have h := congrArg (fun f : τ → Fin (g + 1) => (f i : ℕ)) hab
        simp only at h
        rw [min_eq_left (hexpAux a ha i), min_eq_left (hexpAux b hb i)] at h
        exact h
    _ = (g + 1) ^ Fintype.card τ := by simp [Finset.card_univ]

private lemma w016201 {G : ℕ → ℕ} (hG : ValH G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    refine (w016201 hG k x).trans ((?_ : _ ≤ _ + 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _)))
    omega

theorem w043554 : w609052 := by
  intro G G' hG g τ _ W q hτ hW w703229 hq
  have hdegAux : q.totalDegree ≤ g := w548354 hW (fun k => (w703229.2 k).1) hq
  have w048693 : (g + 2) ^ (g + 2) ≤ G' g := by
    refine (hG.1.2 g).trans ((w016201 hG.1 98 (G g)).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact hG.2 g
  have hsq : g * g + 2 * g ≤ (g + 2) ^ (g + 2) := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  refine ⟨hdegAux.trans (by nlinarith), ?_⟩
  have hcoefA : ∀ a, (q.coeff a).natAbs ≤ 1 + g * 2 ^ g := fun a => by
    exact_mod_cast w571760 hW w703229 hq a
  have hg2 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  calc ∑ a ∈ q.support, (q.coeff a).natAbs ≤ ∑ _a ∈ q.support, (1 + g * 2 ^ g) := Finset.sum_le_sum fun a _ => hcoefA a
    _ = q.support.card * (1 + g * 2 ^ g) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ g) ^ g * (2 ^ g * 2 ^ g) := by
      gcongr
      · exact (w797177 q hdegAux).trans
          ((Nat.pow_le_pow_right (by omega) hτ).trans (Nat.pow_le_pow_left hg2 g))
      · nlinarith
    _ = 2 ^ (g * g + 2 * g) := by
      rw [← pow_mul, ← pow_add, two_mul]
      ring
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) (hsq.trans w048693)

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M71204 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w556011

variable {σ : Type}

def w879643 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w533389 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w879643 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem w940600 (P Q : MvPolynomial σ ℤ) : w879643 (P + Q) ≤ w879643 P + w879643 Q := by
  classical
  rw [w533389 (P + Q) (P.support ∪ Q.support) support_add,
    w533389 P _ Finset.subset_union_left, w533389 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w948875 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w879643 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w879643 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w879643]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w940600 _ _).trans (Nat.add_le_add_left ih _)

theorem w697656 (m : σ →₀ ℕ) (c : ℤ) : w879643 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w879643]
  · simp [w879643, support_monomial, hc]

theorem w807457 (P Q : MvPolynomial σ ℤ) : w879643 (P * Q) ≤ w879643 P * w879643 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w948875 _ _).trans ?_
  unfold w879643
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w948875 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w697656, Int.natAbs_mul]

theorem w447239 : w879643 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w697656]
  rfl

theorem w435184 (P : MvPolynomial σ ℤ) (k : ℕ) : w879643 (P ^ k) ≤ w879643 P ^ k := by
  induction k with
  | zero => simp [w447239]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w807457 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (h : g ≤ g') : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w002415 (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w879643 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [w447239]
  exact Nat.one_le_two_pow

theorem w981276 {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : BddDegA g c) (ha : BddDegA g a) (m : ℕ) :
    BddDegA (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change w879643 (c * a ^ m) ≤ _
  refine (w807457 _ _).trans ((Nat.mul_le_mul hc.2 ((w435184 _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem w284832 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : BddDegA g H) (k : ℕ) :
    BddDegA g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  constructor
  · by_cases hk : k ≤ H.totalDegree
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_optionEquivLeft_add_le ℤ σ H k hk).trans hH.1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans_lt (Nat.lt_of_not_le hk)
  · refine le_trans ?_ hH.2
    have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) := by
      intro d d' h
      ext i
      simpa using DFunLike.congr_fun h (some i)
    change ∑ d ∈ _, _ ≤ _
    simp_rw [optionEquivLeft_coeff_coeff]
    rw [← Finset.sum_image (f := fun u => (H.coeff u).natAbs) (fun d _ d' _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
    exact mem_support_iff.mpr hd

theorem w930964 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : BddDegA g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem w833056 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : BddDegA g H) :
    w596923 (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := w930964 hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact w002415 _
  · refine w586498 (w981276 (w284832 hH k)
      (w284832 hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem w468602 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem w731817 (E : w198150) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem w499395 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have hitAux : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(hitAux 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (hitAux 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem w812485 (E : w198150) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (w731817 E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (w731817 E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem w416521 (E : w198150) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := w812485 E hx
  have hφ : ∀ r, IsFractionRing.lift (w731817 E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (w731817 E)
  have w780153 : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (w731817 E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, w780153⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact w780153
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end w556011

open w556011 in
theorem w198417 : w512911 := by
  intro G G' hL oneLeExpExp E g x hcard hx hxs
  obtain ⟨H, hH0, w954584, w708344⟩ := hxs
  have hψ := w731817 E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    hH0 ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (w468602 E.y x H).trans w708344
  have hdegAux : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, w879549, hq⟩ := w416521 E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdegAux _ x).trans (by rw [hPx, mul_zero]))
  have hqb := oneLeExpExp (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (w833056 w954584) w879549
  obtain ⟨hg, hG⟩ := w499395 hL g
  exact ⟨q, _, w586498 hqb hG, w586498 (w284832 w954584 _) hg, ha, hq⟩

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M01663 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma w954784 {σ : Type} (A B : MvPolynomial σ ℤ) :
    w661807 (A + B) ≤ w661807 A + w661807 B := by
  unfold w661807
  calc ∑ a ∈ (A + B).support, ((A + B).coeff a).natAbs
      ≤ ∑ a ∈ (A + B).support, ((A.coeff a).natAbs + (B.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (A.coeff a) (B.coeff a)
    _ = ∑ a ∈ (A + B).support, (A.coeff a).natAbs + ∑ a ∈ (A + B).support, (B.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_)
          (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_) <;>
        · rw [mem_support_iff]
          exact fun h' => h (by rw [h', Int.natAbs_zero])

private lemma w236470 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w954784 _ _).trans (by gcongr)

private lemma w502933 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : w661807 (monomial s c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private lemma w342055 {σ : Type} (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg]

private lemma w552099 {σ τ : Type} (L : MvPolynomial σ ℤ →ₗ[ℤ] MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ)
    (K k : ℕ) (hL : ∀ s ∈ P.support, w661807 (L (monomial s (P.coeff s))) ≤ K * (P.coeff s).natAbs ∧
      (L (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + k) :
    w661807 (L P) ≤ K * w661807 P ∧ (L P).totalDegree ≤ P.totalDegree + k := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, ← P.as_sum]
  refine ⟨(w236470 _ _).trans ?_, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => (hL s hs).2)⟩
  rw [w661807, Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => (hL s hs).1

private lemma w355040 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    w661807 (pderiv i P) ≤ P.totalDegree * w661807 P ∧ (pderiv i P).totalDegree ≤ P.totalDegree := by
  simpa using w552099 (pderiv i).toLinearMap P P.totalDegree 0 fun s hs => by
    have hdegAux : Finsupp.degree s ≤ P.totalDegree := le_totalDegree hs
    have hsi : s i ≤ Finsupp.degree s := by
      simpa using Finsupp.degree_mono (show Finsupp.single i (s i) ≤ s from fun j => by
        by_cases h : j = i <;> simp [h])
    refine ⟨?_, ?_⟩
    · change w661807 (pderiv i (monomial s (P.coeff s))) ≤ _
      simp only [pderiv_monomial, w502933, Int.natAbs_mul, Int.natAbs_natCast]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hsi.trans hdegAux)
    · change (pderiv i (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + 0
      rw [pderiv_monomial, add_zero]
      exact (totalDegree_monomial_le _ _).trans
        ((Finsupp.degree_mono tsub_le_self).trans hdegAux)

private lemma w284147 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  simpa using (w552099 (rename (R := ℤ) f).toLinearMap P 1 0 fun s hs => by
    refine ⟨by rw [AlgHom.toLinearMap_apply, rename_monomial, w502933, one_mul], ?_⟩
    rw [AlgHom.toLinearMap_apply, add_zero]
    exact (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))).1

private lemma w028779 {σ : Type} (j : σ) (P : MvPolynomial σ ℤ) :
    w661807 (P * X j) ≤ w661807 P := by
  simpa using (w552099 (LinearMap.mulRight ℤ (X j : MvPolynomial σ ℤ)) P 1 1 fun s hs => by
    simp only [LinearMap.mulRight_apply, X, monomial_mul_monomial, mul_one, w502933, one_mul, le_refl,
      true_and]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    exact Nat.add_le_add_right (le_totalDegree hs) 1).1

private lemma w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (v : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ ℤ)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := ℤ) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

private lemma w586498Aux01663 {σ : Type} {a b : ℕ} (hab : a ≤ b) {P : MvPolynomial σ ℤ} (hP : BddDegA a P) :
    BddDegA b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private lemma w968506Aux01663 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hx : w854558 a y x)
    (hab : a ≤ b) : w854558 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498Aux01663 hab hb, he⟩

private lemma w424165Aux01663 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

theorem w001969 : w546834 := by
  intro G G' hL hA hR hS E g D x hD hx
  obtain ⟨P, hPb, hP0, hP1⟩ := hS E g x hx
  let v : Option E.τ → E.K := fun o => o.elim x E.y
  let w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i => D (E.y i)
  have hchain : aeval v (pderiv none P) * D x + ∑ i, aeval v (pderiv (some i) P) * D (E.y i) = 0 := by
    have := w936188 D v P
    rw [hP0, map_zero, Fintype.sum_option] at this
    exact this.symm
  let N : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)
  let B : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P)
  have hB : aeval w B = aeval v (pderiv none P) := by simp [B, w, aeval_rename]
  have hN : aeval w N = -∑ i, aeval v (pderiv (some i) P) * D (E.y i) := by simp [N, w, aeval_rename]
  set L := g + 2 * G g + 1 with hLdef
  have hpd : ∀ o, w661807 (pderiv o P) ≤ G g * 2 ^ G g ∧ (pderiv o P).totalDegree ≤ G g := fun o => by
    obtain ⟨h1, h2⟩ := w355040 o P
    exact ⟨h1.trans (Nat.mul_le_mul hPb.1 hPb.2), h2.trans hPb.1⟩
  have hpowA : G g * 2 ^ G g ≤ 2 ^ L ∧ g * (G g * 2 ^ G g) ≤ 2 ^ L := by
    have h1 : G g * 2 ^ G g ≤ 2 ^ G g * 2 ^ G g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h2 : g * (G g * 2 ^ G g) ≤ 2 ^ g * (2 ^ G g * 2 ^ G g) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
    rw [← pow_add] at h1 h2
    rw [← pow_add] at h2
    exact ⟨h1.trans (Nat.pow_le_pow_right two_pos (by omega)), h2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  have w287275 : BddDegA L B :=
    ⟨(totalDegree_rename_le _ _).trans ((hpd none).2.trans (by omega)),
      (w284147 _ _).trans ((hpd none).1.trans hpowA.1)⟩
  have w285842 : BddDegA L N := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : _ → _ ⊕ E.τ) (pderiv (some i) P)).trans (hpd (some i)).2
      omega
    · show w661807 N ≤ 2 ^ L
      calc w661807 N = w661807 (∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := w342055 _
        _ ≤ ∑ i, w661807 (rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := w236470 _ _
        _ ≤ ∑ _i : E.τ, G g * 2 ^ G g := Finset.sum_le_sum fun i _ =>
            (w028779 _ _).trans ((w284147 _ _).trans (hpd _).1)
        _ = Fintype.card E.τ * (G g * 2 ^ G g) := by simp
        _ ≤ g * (G g * 2 ^ G g) := Nat.mul_le_mul_right _ hD.1
        _ ≤ 2 ^ L := hpowA.2
  have hq : w913216 L w (D x) :=
    ⟨N, B, w285842, w287275, by rw [hB]; exact hP1, by rw [hB, hN]; linear_combination hchain⟩
  have hgg : g ≤ G g := by have := w424165Aux01663 hL.1 g; omega
  have hw : ∀ l, w854558 L E.y (w l) := by
    rintro ((_ | i) | i)
    · exact w968506Aux01663 hx (by omega)
    · exact w968506Aux01663 ((hA E g x x hx hx).2.2.2.2.1 i) (by omega)
    · exact w968506Aux01663 (hD.2.2 i) (by omega)
  refine w968506Aux01663 ((hR E L _).1 w (D x) hw hq) ?_
  have hidAux : id ≤ G := fun b => by have := w424165Aux01663 hL.1 b; simp only [id]; omega
  have h3 : G^[3] g ≤ G^[99] g := Function.monotone_iterate_of_id_le hidAux (by norm_num : 3 ≤ 99) g
  have w406982 : L ≤ G (G g) := by have := w424165Aux01663 hL.1 (G g); omega
  calc G L ≤ G (G (G g)) := hL.1.1 w406982
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := h3
    _ ≤ G' g := hL.2 g

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M97318 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private theorem w803655 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (h : w854558 g y x) : w854558 g (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have hfunAux : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hfunAux, ← comp_aeval_apply, he, map_zero]

private theorem w101362 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {g : ℕ} {y : τ → A} {x : A} (h : w854558 g (f ∘ y) (f x)) : w854558 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have hfunAux : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hfunAux, ← comp_aeval_apply] at he
  rw [map_zero]
  exact he

private theorem w968506Aux97318 {A τ : Type} [CommRing A] {g g' : ℕ} (hg : g ≤ g') {y : τ → A} {x : A}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem w499395 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hinf : ∀ c, c ≤ G c := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2) |>.le.trans' (by omega)).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : c + 2 ≤ c + 2)).trans (h.1.2 c))
  have hitAux : ∀ n c, c ≤ G^[n] c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply']; exact (ih c).trans (hinf _)
  calc G b ≤ G^[98] (G b) := hitAux 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := h.2 b

private theorem w873164 (E : w198150) (L : IntermediateField ℚ E.K) (hyL : ∀ i, E.y i ∈ L) {g : ℕ}
    {x : E.K} (h : w854558 g E.y x) : IsIntegral L x := by
  obtain ⟨H, hH, -, he⟩ := h
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := by
    intro hind
    have hmapAux : MvPolynomial.map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h0
      apply hH
      exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by rw [h0, map_zero])
    apply hmapAux
    apply hind.eq_zero_of_aeval_eq_zero
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    exact he
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact hDepPos_3 (AlgebraicIndependent.option_iff.2 ⟨E.indep, hx⟩)
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i)
  exact (IsAlgebraic.tower_top_of_subalgebra_le hle halg).isIntegral

private theorem w999207 {F K Ω κ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K] [Fintype κ] (w : κ → K)
    (hw : LinearIndependent F w) (u : κ → Ω) (h : ∀ σ : K →ₐ[F] Ω, ∑ k, σ (w k) * u k = 0) : u = 0 := by
  classical
  let B := Module.Basis.sumExtend hw
  have : Finite (κ ⊕ Module.Basis.sumExtendIndex hw) := Module.Finite.finite_basis B
  have : Finite (Module.Basis.sumExtendIndex hw) := Finite.of_injective (Sum.inr : _ → κ ⊕ _) Sum.inr_injective
  have : Fintype (Module.Basis.sumExtendIndex hw) := Fintype.ofFinite _
  have hB : ∀ k, B (Sum.inl k) = w k := by
    intro k
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hcard : Fintype.card (κ ⊕ Module.Basis.sumExtendIndex hw) = Fintype.card (K →ₐ[F] Ω) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis B]
  let e := Fintype.equivOfCardEq hcard
  have hdetAux : (Algebra.embeddingsMatrixReindex F Ω B e).det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis F B
    apply (algebraMap F Ω).injective
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Ω (b := B) e, h0]
    simp
  let U : κ ⊕ Module.Basis.sumExtendIndex hw → Ω := Sum.elim u 0
  have hU : Matrix.vecMul U (Algebra.embeddingsMatrixReindex F Ω B e) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_symm, Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hB]
    simpa [mul_comm] using h (e j)
  have hU0Aux : U = 0 := by
    by_contra hNeA
    exact hdetAux (Matrix.exists_vecMul_eq_zero_iff.1 ⟨U, hNeA, hU⟩)
  funext k
  exact congrFun hU0Aux (Sum.inl k)

theorem w681519 : w527163 := by
  intro G G' hGG' w571516 w050874 E g L ι _ z x hyL hz hx hxs
  classical
  obtain ⟨b, hbz, hspanA, hli⟩ := exists_linearIndependent L (Set.range z)
  let index : b → ι := fun v => (hbz v.2).choose
  have w219502 : ∀ v, z (index v) = v := fun v => (hbz v.2).choose_spec
  have w303540 : Function.Injective index := fun v v' h => Subtype.ext (by rw [← w219502 v, ← w219502 v', h])
  have : Finite b := Finite.of_injective index w303540
  have : Fintype b := Fintype.ofFinite _
  have hcard : Fintype.card b ≤ g := (Fintype.card_le_of_injective index w303540).trans hz.2.1
  have hxb : x ∈ Submodule.span L (Set.range (Subtype.val : b → E.K)) := by
    rw [Subtype.range_coe, hspanA]
    exact hxs
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hxb
  let K1 : IntermediateField L E.K := IntermediateField.adjoin L (b : Set E.K)
  have hint : ∀ v ∈ (b : Set E.K), IsIntegral L v := by
    intro v hvAux
    have := hz.2.2 (index ⟨v, hvAux⟩)
    rw [w219502] at this
    exact w873164 E L hyL this
  have : FiniteDimensional L K1 := IntermediateField.finiteDimensional_adjoin hint
  let w : b → K1 := fun v => ⟨v, IntermediateField.subset_adjoin L _ v.2⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp K1.val.toLinearMap hli
  have hxK : x ∈ K1 := by
    rw [← hd]
    exact K1.sum_mem fun v _ => K1.smul_mem (IntermediateField.subset_adjoin L _ v.2)
  let x1 : K1 := ⟨x, hxK⟩
  have hx1 : x1 = ∑ v, d v • w v := Subtype.ext (by simp [x1, w, hd])
  let Ω := AlgebraicClosure E.K
  let E' : w198150 :=
    { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y,
      indep := E.indep.map' (f := (algebraMap E.K Ω).toRatAlgHom) (algebraMap E.K Ω).injective }
  have htrAux : ∀ a : K1, w854558 g E.y (a : E.K) → ∀ σ : K1 →ₐ[L] Ω, w854558 g E'.y (σ a) := by
    intro a ha σ
    let y1A : E.τ → K1 := fun i => algebraMap L K1 ⟨E.y i, hyL i⟩
    have h1 : w854558 g y1A a := w101362 (K1.val : K1 →+* E.K) Subtype.val_injective ha
    have h2 := w803655 (σ : K1 →+* Ω) h1
    have hy : (σ : K1 →+* Ω) ∘ y1A = E'.y := by
      funext i
      simp only [Function.comp_apply, RingHom.coe_coe, y1A, AlgHom.commutes, E']
      exact IsScalarTower.algebraMap_apply L E.K Ω _
    rw [hy] at h2
    exact h2
  have w711671 : ∀ v, w854558 g E.y ((w v : K1) : E.K) := fun v => by
    show w854558 g E.y (v : E.K)
    rw [← w219502 v]
    exact hz.2.2 _
  have w507174 : ∀ σ : K1 →ₐ[L] Ω, σ x1 = ∑ v, σ (w v) * algebraMap L Ω (d v) := by
    intro σ
    rw [hx1, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  obtain ⟨c, hc, hcs⟩ := w050874 E' g ⊤ (K1 →ₐ[L] Ω) b (fun σ v => σ (w v)) (fun σ => σ x1) hcard
    (fun σ => ⟨⟨IntermediateField.mem_top, htrAux x1 hx σ⟩,
      fun v => ⟨IntermediateField.mem_top, htrAux (w v) (w711671 v) σ⟩⟩)
    ⟨fun v => algebraMap L Ω (d v), fun σ => (w507174 σ).symm⟩
  have w215363 : ∀ v, c v = algebraMap L Ω (d v) := by
    have h0 := w999207 w hw (fun v => c v - algebraMap L Ω (d v)) (fun σ => by
      simp only [mul_sub, Finset.sum_sub_distrib, hcs σ, w507174 σ, sub_self])
    intro v
    exact sub_eq_zero.1 (congrFun h0 v)
  have w681995 : ∀ v, w854558 (G g) E.y (d v : E.K) := by
    intro v
    apply w101362 (algebraMap E.K Ω) (algebraMap E.K Ω).injective
    have := (hc v).2
    rw [w215363 v, IsScalarTower.algebraMap_apply L E.K Ω] at this
    exact this
  have w603328 : w854558 (G g) E.y (0 : E.K) := by
    have := (w571516 E g x x hx hx).2.2.2.2.2 0 (by simp)
    simpa using this
  refine ⟨Function.extend index (fun v => (d v : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ v, index v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [w303540.extend_apply]
      exact ⟨(d v).2, w968506Aux97318 (w499395 hGG' g) (w681995 v)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨L.zero_mem, w968506Aux97318 (w499395 hGG' g) w603328⟩
  · rw [← hd]
    refine Fintype.sum_of_injective index w303540 _ _ (fun j hj => ?_) (fun v => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
      simp
    · rw [w303540.extend_apply, w219502 v]
      rfl

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M84715 -/
section
noncomputable section
namespace Arithmetic.V.w618655
namespace CardAbs
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma w586498Aux84715 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506Aux84715 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498Aux84715 h hb, he⟩

private lemma w701293 {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : w854558 k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma w188650 (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma v312080 (hG : ValH G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (w188650 hG g)) h

private lemma w208898 {E : w198150} (hG : ValH G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : w854558 (G^[k] g) E.y x) : w854558 (G^[k'] g) E.y x :=
  w968506Aux84715 (v312080 hG h g) hx

private lemma w308609 (hA : w353828 G) {E : w198150} {g k : ℕ} {a b : E.K} (ha : w854558 (G^[k] g) E.y a)
    (hb : w854558 (G^[k] g) E.y b) : w854558 (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma w488814 (hA : w353828 G) {E : w198150} {g k : ℕ} {a b : E.K} (ha : w854558 (G^[k] g) E.y a)
    (hb : w854558 (G^[k] g) E.y b) : w854558 (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma w791442 (hA : w353828 G) {E : w198150} {g k : ℕ} {a : E.K} (ha : w854558 (G^[k] g) E.y a) :
    w854558 (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma w044425 (hG : ValH G) (E : w198150) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (G^[1] g) E.y (m : E.K) := by
  have h := w188650 hG g
  refine w701293 E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma w457663 (hA : w353828 G) (hG : ValH G) {E : w198150} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (S : Multiset ι) :
    w854558 (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using w044425 hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact w488814 hA (w208898 hG (k := 0) (by omega) (hw a)) ih

private lemma w008680 (hA : w353828 G) (hG : ValH G) {E : w198150} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, w854558 (G^[T] g) E.y (f a)) :
    w854558 (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w208898 hG hT (w044425 hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact w308609 hA (w208898 hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma w893820 (hA : w353828 G) (hG : ValH G) {E : w198150} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : BddDegA g P) :
    w854558 (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine w208898 hG (by omega) (w008680 hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have hprodA : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have hdegAux : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [hprodA, eq_intCast]
  exact w488814 hA (k := g + 1) (w208898 hG (by omega) (w044425 hG E _ hc))
    (w208898 hG (by omega) (w457663 hA hG w hw _))

private lemma w936542 (hA : w353828 G) (hG : ValH G) {E : w198150} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, w854558 g E.y (M i j)) :
    w854558 (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine w208898 hG ?_ (w008680 hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine w488814 hA (k := g + 1) (w208898 hG (by omega) (w044425 hG E _ hs))
      (w208898 hG ?_ (w457663 hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma finsuppLeCard (hG : ValH G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := v312080 hG (k := 2) (by norm_num) g
  have h1 := w188650 hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have hk1Aux : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have hk2Aux : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem w856862 : w935471 := by
  intro G G' hJA hA
  have hG : ValH G := hJA.1
  have hfin : ∀ {E : w198150} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → w854558 (G^[k] g) E.y x →
      w854558 (G' g) E.y x :=
    fun hk hx => w968506Aux84715 ((v312080 hG hk _).trans (hJA.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, hb0Aux, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ hb0Aux, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (finsuppLeCard hG g).1; omega) ?_
    exact w488814 hA (w208898 hG (by omega) (w893820 hA hG w hw a ha))
      (w791442 hA (w893820 hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (finsuppLeCard hG g).2 (w936542 hA hG M hcard hM)

end CardAbs
end Arithmetic.V.w618655
end
end

/- P.M16114 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private theorem w996856 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem w094590 {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : BddDegA g p) :
    BddDegA (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (w996856 _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem w586498Aux16114 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w759716Aux16114 {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have hidAux : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (hidAux b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (hidAux g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def w288856 (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (w288856 ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def w734835 (ι : Type) : MvPolynomial ι ℚ →+* w288856 ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem w422074 (ι : Type) : Function.Injective (w734835 ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (w288856 ι) := charZero_of_injective_ringHom (w422074 ι)

private def w631281 (ι : Type) : MvPolynomial ι ℤ →+* w288856 ι :=
  (w734835 ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem w193784 (ι : Type) : Function.Injective (w631281 ι) :=
  (w422074 ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem w291260 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev w926581 (ι : Type) [Fintype ι] : w198150 where
  K := w288856 ι
  τ := ι
  y := w631281 ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (w734835 ι).toRatAlgHom) (w422074 ι)
    convert this using 1
    funext i
    simp [w631281]

private theorem w353551 {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem w469906 : w131980 := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have hfam : (w926581 ι).FamA (g + 1) (fun o => w631281 ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), w353551 _, w094590 (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (w631281 ι (f o)) (w631281 ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((w291260 (w631281 ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, hH0, w954584, w387121⟩ := hC (w926581 ι) (g + 1) (Option ι) _ hfam (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, hH0, w586498Aux16114 w954584 ((w759716Aux16114 hL.1 g).trans (hL.2 g)), ?_⟩
  apply w193784 ι
  rw [map_zero]
  exact (w291260 (w631281 ι) f H).symm.trans w387121

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M31319 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private lemma w304536 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom x).comp (optionEquivLeft κ ι).toRingEquiv.toRingHom =
      (aeval (fun o : Option ι => o.elim x z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C]
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private lemma w493502 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin κ (Set.range z)) x) :
    (aeval (R := κ) z).toRingHom.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let S := Algebra.adjoin κ (Set.range z)
  have hmem : ∀ a : MvPolynomial ι κ, aeval z a ∈ S := by
    intro a
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z]
    exact ⟨a, rfl⟩
  let ψ : MvPolynomial ι κ →+* S := (aeval z).toRingHom.codRestrict S.toSubsemiring hmem
  have hψ : Function.Surjective ψ := by
    rintro ⟨s, hs⟩
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, rfl⟩
  have hlift : p ∈ Polynomial.lifts ψ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hψ _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  refine ⟨q, hqm, ?_⟩
  have hcomp : (algebraMap S K).comp ψ = (aeval z).toRingHom := by
    ext a <;> rfl
  rw [← hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

theorem w906852 : w234781 := by
  intro κ K ι _ _ _ _ z x g P hz hx hP hdegAux hPx
  classical
  let A := MvPolynomial ι κ
  let _ : Algebra A K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := hz
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hxA : IsIntegral A x := w493502 z x hx
  have hQ : Polynomial.aeval x (optionEquivLeft κ ι P) = 0 := by
    rw [Polynomial.aeval_def]
    exact (w304536 z x P).trans hPx
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hxA hQ
  set m := minpoly A x
  let M := (optionEquivLeft κ ι).symm m
  have monicAux_38 : optionEquivLeft κ ι M = m := AlgEquiv.apply_symm_apply _ _
  have hPowBound_76 : P = M * (optionEquivLeft κ ι).symm q := by
    rw [← map_mul, ← hq, AlgEquiv.symm_apply_apply]
  have hM0Aux : M ≠ 0 := by
    intro h
    exact hP (by rw [hPowBound_76, h, zero_mul])
  have hq0Aux : (optionEquivLeft κ ι).symm q ≠ 0 := by
    intro h
    exact hP (by rw [hPowBound_76, h, mul_zero])
  have w802968 : M.totalDegree ≤ g := by
    rw [hPowBound_76, totalDegree_mul_of_isDomain hM0Aux hq0Aux] at hdegAux
    omega
  refine ⟨m, minpoly.monic hxA, ?_, ?_, minpoly.aeval A x⟩
  · rw [← monicAux_38, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree M none).trans w802968
  · intro k
    rw [← monicAux_38]
    exact (totalDegree_coeff_optionEquivLeft_le (R := κ) (S₁ := ι) M k).trans w802968

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M25993 -/
section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private theorem w586498Aux25993 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : BddDegA e P) :
    BddDegA e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem w968506Aux25993 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498Aux25993 hee hb, hz⟩

private theorem w854326 {σ : Type} (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem w759716Aux25993 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have hpowA : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have hgood := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem w058427 : w418181 := by
  classical
  intro G G' hL finrankLog_3 arithmeticAllDegreesForm g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, BddDegA g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact w586498Aux25993 hg (w854326 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using w586498Aux25993 hg (w854326 i)
      · simpa [hi] using hρ i hi
  have key := finrankLog_3 ι F T ρ x (X l) (G g) hx (arithmeticAllDegreesForm g ι _ hcard hb)
  rw [aeval_X] at key
  exact w968506Aux25993 ((w759716Aux25993 hL.1 g).trans (hL.2 g)) key

end Arithmetic.V.w618655.CardAbs
end

/- P.M98119 -/
section
namespace Arithmetic.V.w618655.w798481.w682428
open MvPolynomial

variable {σ κ : Type}

def w879643 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w533389 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    w879643 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

theorem w815113 (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (P.coeff a).natAbs ≤ w879643 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.1 ha]

theorem w658737 : w879643 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w879643]

theorem w697656 (a : σ →₀ ℕ) (c : ℤ) : w879643 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w879643]
  · simp [w879643, support_monomial, hc]

theorem w995382 (P : MvPolynomial σ ℤ) : w879643 (-P) = w879643 P := by
  simp [w879643, support_neg]

theorem w940600 (P Q : MvPolynomial σ ℤ) : w879643 (P + Q) ≤ w879643 P + w879643 Q := by
  classical
  rw [w533389 (support_add (p := P) (q := Q)),
    w533389 (Finset.subset_union_left (s₂ := Q.support)),
    w533389 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem w948875 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    w879643 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, w879643 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w658737]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w940600 _ _).trans (Nat.add_le_add_left ih _)

theorem w807457 (P Q : MvPolynomial σ ℤ) : w879643 (P * Q) ≤ w879643 P * w879643 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w948875 _ _).trans ?_
  rw [w879643, w879643, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w948875 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w697656, Int.natAbs_mul]

theorem w447239 : w879643 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using w697656 (σ := σ) 0 1

theorem w075989 (i : σ) (n : ℕ) : w879643 (X i ^ n : MvPolynomial σ ℤ) = 1 := by
  rw [X_pow_eq_monomial, w697656]
  rfl

theorem w435184 (P : MvPolynomial σ ℤ) (n : ℕ) : w879643 (P ^ n) ≤ w879643 P ^ n := by
  induction n with
  | zero => simp [w447239]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w807457 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w909676 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    w879643 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, w879643 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w447239]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w807457 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w812080 (n : ℕ) (P : MvPolynomial σ ℤ) :
    w879643 (homogeneousComponent n P) ≤ w879643 P := by
  classical
  rw [w879643, support_homogeneousComponent]
  refine (Finset.sum_le_sum fun a ha => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ P.support))
  rw [coeff_homogeneousComponent, ite_eq_left (Finset.mem_filter.1 ha).2]

theorem w861881 (f : κ → MvPolynomial σ ℤ) {L : ℕ} (hL : 1 ≤ L)
    (hf : ∀ k, w879643 (f k) ≤ L) (P : MvPolynomial κ ℤ) :
    w879643 (aeval f P) ≤ w879643 P * L ^ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w948875 _ _).trans ?_
  rw [w879643, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, C_apply, Finsupp.prod]
  refine (w807457 _ _).trans ?_
  rw [w697656]
  refine Nat.mul_le_mul_left _ ((w909676 _ _).trans ?_)
  calc ∏ k ∈ a.support, w879643 (f k ^ a k) ≤ ∏ k ∈ a.support, L ^ a k :=
        Finset.prod_le_prod fun k _ => (w435184 _ _).trans (Nat.pow_le_pow_left (hf k) _)
    _ = L ^ (a.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ P.totalDegree := Nat.pow_le_pow_right hL (le_totalDegree ha)

theorem w490466 {R : Type} [CommSemiring R] {P : MvPolynomial κ R} {a : κ →₀ ℕ}
    (ha : a ∈ P.support) (k : κ) : a k ≤ P.totalDegree :=
  (Finsupp.le_degree k a).trans (le_totalDegree ha)

theorem w797177 [Fintype κ] {R : Type} [CommSemiring R] (P : MvPolynomial κ R) :
    P.support.card ≤ (P.totalDegree + 1) ^ Fintype.card κ := by
  classical
  calc P.support.card ≤ (Finset.univ : Finset (κ → Fin (P.totalDegree + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun a k => (⟨min (a k) P.totalDegree, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin _))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun a ha b hb hab => ?_
        ext k
        have h1 := w490466 ha k
        have h2 := w490466 hb k
        have h3 := congrArg Fin.val (congrFun hab k)
        simp only at h3
        rwa [min_eq_left h1, min_eq_left h2] at h3
    _ = _ := by simp

theorem w216889 {R : Type} [CommRing R]
    {p f : MvPolynomial σ R} {m : ℕ} (hf : f.IsHomogeneous m) (n : ℕ) :
    homogeneousComponent n (p * f) =
      if m ≤ n then homogeneousComponent (n - m) p * f else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  have key : ∀ j, homogeneousComponent n (homogeneousComponent j p * f) =
      if n = j + m then homogeneousComponent j p * f else 0 := fun j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j p).mul hf))
  simp_rw [key]
  split_ifs with hmn
  · rw [Finset.sum_eq_single (n - m)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hj
      rw [ite_eq_left (by omega), homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range] at hj
      omega
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem w723360 {R : Type} [CommRing R] [Fintype κ]
    (b f : κ → MvPolynomial σ R) {m n : ℕ} (hf : ∀ k, (f k).IsHomogeneous m) (hmn : m ≤ n) :
    homogeneousComponent n (∑ k, b k * f k) = ∑ k, homogeneousComponent (n - m) (b k) * f k := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [w216889 (hf k), ite_eq_left hmn]

theorem w007020 [Fintype κ] (P : MvPolynomial κ ℤ) :
    ∃ s : κ → MvPolynomial κ ℤ, P = C (P.coeff 0) + ∑ k, X k * s k ∧
      ∀ k, w879643 (s k) ≤ w879643 P ∧ (s k).totalDegree ≤ P.totalDegree := by
  classical
  by_cases hκ : IsEmpty κ
  · refine ⟨0, ?_, fun k => isEmptyElim k⟩
    simpa using P.eq_C_of_isEmpty
  obtain ⟨k₀⟩ := not_isEmpty_iff.1 hκ
  let pick : (κ →₀ ℕ) → κ := fun a => if h : ∃ k, a k ≠ 0 then h.choose else k₀
  let T := P.support.filter (· ≠ 0)
  have hMonomialE : ∀ a ∈ T, X (pick a) * monomial (a - Finsupp.single (pick a) 1) (P.coeff a) =
      monomial a (P.coeff a) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_filter.1 ha).2
    have hex : ∃ k, a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (Finsupp.ext h)
    have hk : a (pick a) ≠ 0 := by
      simp only [pick, dite_eq_left hex]
      exact hex.choose_spec
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
  refine ⟨fun k => ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a), ?_,
    fun k => ⟨?_, ?_⟩⟩
  · have hk : ∀ k, X k * ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a) =
        ∑ a ∈ T with pick a = k, monomial a (P.coeff a) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨w404379, rfl⟩ := Finset.mem_filter.1 ha
      exact hMonomialE a w404379
    rw [Finset.sum_congr rfl fun k _ => hk k,
      show ∑ k, ∑ a ∈ T with pick a = k, monomial a (P.coeff a) =
        ∑ a ∈ T, monomial a (P.coeff a) from Finset.sum_fiberwise T pick _]
    conv_lhs => rw [P.as_sum, ← Finset.sum_filter_add_sum_filter_not P.support (· ≠ 0)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single 0, C_apply]
    · intro b hb hb0Aux
      exact absurd (Finset.mem_filter.1 hb).2 (not_not.2 hb0Aux)
    · intro h0
      rw [notMem_support_iff.1 fun h => h0 (Finset.mem_filter.2 ⟨h, not_not.2 rfl⟩)]
      simp
  · refine (w948875 _ _).trans ?_
    simp_rw [w697656]
    exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    have w745873 : a ∈ P.support := Finset.mem_of_mem_filter a (Finset.mem_of_mem_filter a ha)
    calc (monomial (a - Finsupp.single k 1) (P.coeff a)).totalDegree
        ≤ (a - Finsupp.single k 1).degree := totalDegree_monomial_le _ _
      _ ≤ a.degree := Finsupp.degree_mono tsub_le_self
      _ ≤ P.totalDegree := le_totalDegree w745873

end Arithmetic.V.w618655.w798481.w682428
end

/- P.M58619 -/
section
namespace Arithmetic.V.w618655.w798481.w682428
open MvPolynomial

variable {ι κ : Type} [Finite ι]

theorem w945877 (f : κ → MvPolynomial ι ℤ)
    (h : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) :
    ∃ N, ∀ i, X i ^ N ∈ Ideal.span (Set.range fun k => map (Int.castRingHom ℚ) (f k)) := by
  have := Fintype.ofFinite ι
  have hradAux : ∀ i, X i ∈
      (Ideal.span (Set.range fun k => map (Int.castRingHom ℚ) (f k))).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h x fun k => by
      have := (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
      rwa [← algebraMap_int_eq, aeval_map_algebraMap] at this
    simp [hx0]
  choose N hN using hradAux
  refine ⟨∑ i, N i, fun i => ?_⟩
  rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
    (Finset.mem_univ i)), pow_add]
  exact Ideal.mul_mem_left _ _ (hN i)

theorem w420376 [Finite κ] {K : Type} [Field K] (f : κ → MvPolynomial ι K)
    {m N : ℕ}
    (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (hN : ∀ i, X i ^ N ∈ Ideal.span (Set.range f)) (i : ι) :
    IsIntegral (Algebra.adjoin K (Set.range f)) (X i : MvPolynomial ι K) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set A := Algebra.adjoin K (Set.range f)
  let S : Set (MvPolynomial ι K) := Set.range fun e : ι → Fin (N + m) =>
    monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) 1
  let V : Submodule A (MvPolynomial ι K) := Submodule.span A S
  have hsum : ∀ p : MvPolynomial ι K, (∀ a ∈ p.support, monomial a (1 : K) ∈ V) → p ∈ V := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [show monomial a (p.coeff a) = p.coeff a • monomial a (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_of_tower_mem _ _ (hp a ha)
  have hmono : ∀ n, ∀ a : ι →₀ ℕ, a.degree = n → monomial a (1 : K) ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha
    by_cases finsuppSingle_53 : ∀ j, a j < N + m
    · refine Submodule.subset_span ⟨fun j => ⟨a j, finsuppSingle_53 j⟩, ?_⟩
      ext j
      simp
    push Not at finsuppSingle_53
    obtain ⟨j, hj⟩ := finsuppSingle_53
    have hmn : m ≤ n := ha ▸ (by omega : m ≤ a j).trans (Finsupp.le_degree j a)
    have hmem : monomial a (1 : K) ∈ Ideal.span (Set.range f) := by
      have : monomial a (1 : K) = monomial (a - Finsupp.single j N) 1 * X j ^ N := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 (by omega)
      rw [this]
      exact Ideal.mul_mem_left _ _ (hN j)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    have hhom : monomial a (1 : K) = ∑ k, homogeneousComponent (n - m) (c k) * f k := by
      rw [← w723360 c f hf hmn, hc,
        homogeneousComponent_eq_self (isHomogeneous_monomial _ ha)]
    rw [hhom]
    refine Submodule.sum_mem _ fun k _ => ?_
    have w715245 : f k ∈ A := Algebra.subset_adjoin ⟨k, rfl⟩
    have : homogeneousComponent (n - m) (c k) * f k =
        (⟨f k, w715245⟩ : A) • homogeneousComponent (n - m) (c k) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]
    refine Submodule.smul_mem _ _ (hsum _ fun b hb => ih (n - m) (by omega) b ?_)
    rw [support_homogeneousComponent] at hb
    exact (Finset.mem_filter.1 hb).2
  have htop : V = ⊤ := eq_top_iff.2 fun p _ => hsum p fun a _ => hmono _ a rfl
  have : Module.Finite A (MvPolynomial ι K) :=
    ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]; exact htop⟩⟩
  exact IsIntegral.of_finite A _

end Arithmetic.V.w618655.w798481.w682428
end

/- P.M29224 -/
section
namespace Arithmetic.V.w618655

private theorem w726273 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem w109543 : w011933 := fun _ hG =>
  w726273 hG (w726273 hG (Computable.const 99) Computable.id) Computable.id

end Arithmetic.V.w618655
end

/- P.M88644 -/
section

end

/- P.M99342 -/
section

end

/- P.M68574 -/
section

end

/- P.M92417 -/
section

end

/- P.M99776 -/
section

end

/- P.M25757 -/
section

end

/- P.M56796 -/
section

end

/- P.M57370 -/
section

end

/- P.M92035 -/
section

end

/- P.M20992 -/
section

end

/- P.M31518 -/
section

end

/- P.M82603 -/
section

end
