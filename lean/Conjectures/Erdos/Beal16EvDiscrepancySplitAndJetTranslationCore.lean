import Mathlib

namespace Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux

section Conjunct1

private def multiIndexSet (f d : ℕ) : Finset (Fin f → ℕ) :=
  (Fintype.piFinset (fun _ : Fin f => Finset.range (d + 1))).filter
    (fun I => Finset.univ.sum I ≤ d)

private lemma mem_multiIndexSet {f d : ℕ} {I : Fin f → ℕ} :
    I ∈ multiIndexSet f d ↔ Finset.univ.sum I ≤ d := by
  simp only [multiIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : I i ≤ Finset.univ.sum I :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_choose_add (f d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), Nat.choose (f + k) f = Nat.choose (f + 1 + d) (f + 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : f + 1 + (d + 1) = (f + 1 + d) + 1 := by omega
    have h2 : f + (d + 1) = f + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega

private lemma card_multiIndexSet (f d : ℕ) :
    (multiIndexSet f d).card = Nat.choose (f + d) f := by
  induction f generalizing d with
  | zero =>
    have hEq : multiIndexSet 0 d = Finset.univ := by
      ext I
      simp only [mem_multiIndexSet, Finset.mem_univ, iff_true]
      simp
    rw [hEq]
    simp
  | succ f ih =>
    have hEq :
        multiIndexSet (f + 1) d =
          (Finset.range (d + 1)).biUnion
            (fun k => (multiIndexSet f (d - k)).image (fun I => Fin.snoc (α := fun _ => ℕ) I k)) := by
      ext J
      simp only [mem_multiIndexSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hJ
        have hsum : (∑ i : Fin f, J i.castSucc) + J (Fin.last f) ≤ d := by
          simpa [Fin.sum_univ_castSucc] using hJ
        refine ⟨J (Fin.last f), by omega, fun i => J i.castSucc, by omega, ?_⟩
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i
          simp [Fin.snoc_castSucc]
      · rintro ⟨k, hk, I, hI, rfl⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        change Finset.univ.sum I + k ≤ d
        omega
    rw [hEq, Finset.card_biUnion]
    · have hcard : ∀ k ∈ Finset.range (d + 1),
          ((multiIndexSet f (d - k)).image (fun I => Fin.snoc (α := fun _ => ℕ) I k)).card =
            Nat.choose (f + (d - k)) f := by
        intro k _
        rw [Finset.card_image_of_injective]
        · exact ih (d - k)
        · intro I₁ I₂ h
          ext i
          have hi := congr_fun h i.castSucc
          simpa [Fin.snoc_castSucc] using hi
      rw [Finset.sum_congr rfl hcard]
      have href :
          ∑ k ∈ Finset.range (d + 1), Nat.choose (f + (d - k)) f =
            ∑ k ∈ Finset.range (d + 1), Nat.choose (f + k) f := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => Nat.choose (f + k) f) (d + 1))
      rw [href, sum_choose_add]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro J hJ₁ hJ₂
      rcases Finset.mem_image.mp hJ₁ with ⟨I₁, _, rfl⟩
      rcases Finset.mem_image.mp hJ₂ with ⟨I₂, _, hEq'⟩
      have hlast := congr_fun hEq' (Fin.last f)
      simp only [Fin.snoc_last] at hlast
      exact hne hlast.symm

private def fdeg {f : ℕ} (d : Fin f →₀ ℕ) : ℕ := Finset.univ.sum d

private lemma fdeg_zero {f : ℕ} : fdeg (0 : Fin f →₀ ℕ) = 0 := by
  simp [fdeg]

private lemma fdeg_add {f : ℕ} (a b : Fin f →₀ ℕ) : fdeg (a + b) = fdeg a + fdeg b := by
  simp [fdeg, Finset.sum_add_distrib]

private lemma fdeg_single {f : ℕ} (i : Fin f) (n : ℕ) : fdeg (Finsupp.single i n) = n := by
  simp [fdeg, Finsupp.single_apply]

private lemma eq_zero_of_fdeg_eq_zero {f : ℕ} {d : Fin f →₀ ℕ} (h : fdeg d = 0) : d = 0 := by
  ext i
  have hi : d i = 0 := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  simpa using hi

private lemma fdeg_equivFunOnFinite_symm {f : ℕ} (I : Fin f → ℕ) :
    fdeg (Finsupp.equivFunOnFinite.symm I) = Finset.univ.sum I := rfl

private def HasDegGe {A : Type} [CommRing A] {f : ℕ} (k : ℕ) (p : MvPolynomial (Fin f) A) : Prop :=
  ∀ d : Fin f →₀ ℕ, fdeg d < k → AddMonoidAlgebra.coeff p d = 0

private def HasDegLe {A : Type} [CommRing A] {f : ℕ} (k : ℕ) (p : MvPolynomial (Fin f) A) : Prop :=
  ∀ d : Fin f →₀ ℕ, k < fdeg d → AddMonoidAlgebra.coeff p d = 0

private lemma HasDegGe.add {A : Type} [CommRing A] {f k : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegGe k p) (hq : HasDegGe k q) : HasDegGe k (p + q) := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hd, hq d hd, add_zero]

private lemma HasDegGe.mul {A : Type} [CommRing A] {f k₁ k₂ : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegGe k₁ p) (hq : HasDegGe k₂ q) : HasDegGe (k₁ + k₂) (p * q) := by
  intro d hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : fdeg x.1 + fdeg x.2 = fdeg d := by rw [← fdeg_add, hsum]
  by_cases h1 : fdeg x.1 < k₁
  · rw [hp x.1 h1, zero_mul]
  · have h2 : fdeg x.2 < k₂ := by omega
    rw [hq x.2 h2, mul_zero]

private lemma HasDegGe.mul_right {A : Type} [CommRing A] {f k : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegGe k p) : HasDegGe k (p * q) := by
  have hq : HasDegGe 0 q := fun _ h => (Nat.not_lt_zero _ h).elim
  simpa using hp.mul hq

private lemma HasDegGe.mul_left {A : Type} [CommRing A] {f k : ℕ} {p q : MvPolynomial (Fin f) A}
    (hq : HasDegGe k q) : HasDegGe k (p * q) := by
  have hp : HasDegGe 0 p := fun _ h => (Nat.not_lt_zero _ h).elim
  simpa using hp.mul hq

private lemma HasDegGe.pow {A : Type} [CommRing A] {f : ℕ} {r : MvPolynomial (Fin f) A}
    (hr : HasDegGe 1 r) : ∀ n : ℕ, HasDegGe n (r ^ n)
  | 0 => fun _ h => (Nat.not_lt_zero _ h).elim
  | n + 1 => by
    rw [pow_succ]
    exact (HasDegGe.pow hr n).mul hr

private lemma HasDegLe.zero {A : Type} [CommRing A] {f k : ℕ} :
    HasDegLe k (0 : MvPolynomial (Fin f) A) := by
  intro d _
  simp

private lemma HasDegLe.add {A : Type} [CommRing A] {f k : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegLe k p) (hq : HasDegLe k q) : HasDegLe k (p + q) := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hd, hq d hd, add_zero]

private lemma HasDegLe.sub {A : Type} [CommRing A] {f k : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegLe k p) (hq : HasDegLe k q) : HasDegLe k (p - q) := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp d hd, hq d hd, sub_zero]

private lemma HasDegLe.mono {A : Type} [CommRing A] {f k₁ k₂ : ℕ} {p : MvPolynomial (Fin f) A}
    (hk : k₁ ≤ k₂) (hp : HasDegLe k₁ p) : HasDegLe k₂ p := by
  intro d hd
  exact hp d (lt_of_le_of_lt hk hd)

private lemma HasDegLe.sum {A : Type} [CommRing A] {f k : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → MvPolynomial (Fin f) A)
    (hF : ∀ x ∈ s, HasDegLe k (F x)) : HasDegLe k (∑ x ∈ s, F x) := by
  intro d hd
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun x hx => hF x hx d hd

private lemma HasDegLe.C {A : Type} [CommRing A] {f : ℕ} (a : A) :
    HasDegLe 0 (MvPolynomial.C a : MvPolynomial (Fin f) A) := by
  intro d hd
  have hne : d ≠ 0 := by
    intro h0
    rw [h0, fdeg_zero] at hd
    omega
  exact MvPolynomial.coeff_C_of_ne_zero hne a

private lemma HasDegLe.X {A : Type} [CommRing A] {f : ℕ} (i : Fin f) :
    HasDegLe 1 (MvPolynomial.X i : MvPolynomial (Fin f) A) := by
  intro d hd
  have hne : Finsupp.single i 1 ≠ d := by
    intro hEq
    rw [← hEq, fdeg_single] at hd
    omega
  rw [MvPolynomial.coeff_X]
  exact ite_eq_right hne

private lemma HasDegLe.mul {A : Type} [CommRing A] {f k₁ k₂ : ℕ} {p q : MvPolynomial (Fin f) A}
    (hp : HasDegLe k₁ p) (hq : HasDegLe k₂ q) : HasDegLe (k₁ + k₂) (p * q) := by
  intro d hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : fdeg x.1 + fdeg x.2 = fdeg d := by rw [← fdeg_add, hsum]
  by_cases h1 : k₁ < fdeg x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : k₂ < fdeg x.2 := by omega
    rw [hq x.2 h2, mul_zero]

private lemma HasDegLe.one {A : Type} [CommRing A] {f : ℕ} :
    HasDegLe 0 (1 : MvPolynomial (Fin f) A) := by
  simpa using HasDegLe.C (A := A) (f := f) (1 : A)

private lemma HasDegLe.pow {A : Type} [CommRing A] {f k : ℕ} {p : MvPolynomial (Fin f) A}
    (hp : HasDegLe k p) : ∀ n : ℕ, HasDegLe (n * k) (p ^ n)
  | 0 => by simpa using HasDegLe.one
  | n + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact (HasDegLe.pow hp n).mul hp

private lemma HasDegLe.finset_prod {A : Type} [CommRing A] {f : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (k : ι → ℕ) (F : ι → MvPolynomial (Fin f) A)
    (hF : ∀ i ∈ s, HasDegLe (k i) (F i)) :
    HasDegLe (∑ i ∈ s, k i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasDegLe.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx]

private lemma prod_X_pow_eq_monomial_symm {A : Type} [CommRing A] {f : ℕ} (I : Fin f → ℕ) :
    (Finset.univ.prod (fun i : Fin f => (MvPolynomial.X i : MvPolynomial (Fin f) A) ^ (I i))) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm I) (1 : A) := by
  simp_rw [MvPolynomial.X_pow_eq_monomial]
  rw [← MvPolynomial.monomial_sum_one]
  refine congr_arg (fun d => MvPolynomial.monomial d (1 : A)) ?_
  ext j
  rw [finsupp_sum_apply]
  simp [Finsupp.single_apply]

private lemma C_mul_prod_X_pow_eq_monomial {A : Type} [CommRing A] {f : ℕ}
    (a : A) (I : Fin f → ℕ) :
    MvPolynomial.C a *
        Finset.univ.prod (fun i : Fin f => (MvPolynomial.X i : MvPolynomial (Fin f) A) ^ (I i)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm I) a := by
  rw [prod_X_pow_eq_monomial_symm, MvPolynomial.C_mul_monomial, mul_one]

private lemma eq_sum_multiIndexSet_of_hasDegLe {A : Type} [CommRing A] {f L : ℕ}
    {g : MvPolynomial (Fin f) A} (hg : HasDegLe L g) :
    g = ∑ I ∈ multiIndexSet f L,
      MvPolynomial.C (AddMonoidAlgebra.coeff g (Finsupp.equivFunOnFinite.symm I)) *
        Finset.univ.prod (fun i : Fin f => (MvPolynomial.X i : MvPolynomial (Fin f) A) ^ (I i)) := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_sum]
  simp_rw [C_mul_prod_X_pow_eq_monomial]
  have hterm : ∀ I : Fin f → ℕ,
      AddMonoidAlgebra.coeff
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm I)
            (AddMonoidAlgebra.coeff g (Finsupp.equivFunOnFinite.symm I))) d =
        if I = Finsupp.equivFunOnFinite d then AddMonoidAlgebra.coeff g d else 0 := by
    intro I
    rw [MvPolynomial.coeff_monomial]
    by_cases hI : I = Finsupp.equivFunOnFinite d
    · subst hI
      simp
    · have hne : Finsupp.equivFunOnFinite.symm I ≠ d := by
        intro hEq
        apply hI
        simpa using congr_arg Finsupp.equivFunOnFinite hEq
      simp [hI, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hd : fdeg d ≤ L
  · have hmem : Finsupp.equivFunOnFinite d ∈ multiIndexSet f L := by
      rw [mem_multiIndexSet]
      simpa [fdeg] using hd
    rw [ite_eq_left hmem]
  · have hnot : Finsupp.equivFunOnFinite d ∉ multiIndexSet f L := by
      rw [mem_multiIndexSet]
      simpa [fdeg] using hd
    rw [ite_eq_right hnot]
    exact hg d (Nat.lt_of_not_ge hd)

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (r : R) :
    ∀ n : ℕ, (1 - r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum r n]
    ring

private lemma conjunct1 :
    ∀ (A : Type) [CommRing A] (f J L : ℕ), J ≤ L →
      let rowSet : Finset (Fin f → ℕ) :=
        (Fintype.piFinset (fun _ : Fin f => Finset.range (L + 1))).filter
          (fun I => Finset.univ.sum I ≤ L)
      let colSet : Finset (Fin f → ℕ) :=
        (Fintype.piFinset (fun _ : Fin f => Finset.range (J + 1))).filter
          (fun R => Finset.univ.sum R ≤ J)
      rowSet.card = Nat.choose (f + L) f ∧
      colSet.card = Nat.choose (f + J) f ∧
      ∀ (h : MvPolynomial (Fin f) A) (z : Fin f → A),
        IsUnit (MvPolynomial.eval z h) →
        let shiftPoly : MvPolynomial (Fin f) A →ₐ[A] MvPolynomial (Fin f) A :=
          MvPolynomial.aeval (fun i : Fin f => MvPolynomial.C (z i) + MvPolynomial.X i)
        let S : (Fin f → ℕ) → (Fin f → ℕ) → A := fun I R =>
          AddMonoidAlgebra.coeff
            (shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
            (Finsupp.equivFunOnFinite.symm R)
        ∃ W : (Fin f → ℕ) → (Fin f → ℕ) → A,
          ∀ R₁ ∈ colSet, ∀ R₂ ∈ colSet,
            rowSet.sum (fun I => W R₁ I * S I R₂) = if R₁ = R₂ then (1 : A) else 0 := by
  intro A _ f J L hJL
  dsimp only
  refine ⟨card_multiIndexSet f L, card_multiIndexSet f J, ?_⟩
  intro h z hunit
  let rowSet : Finset (Fin f → ℕ) := multiIndexSet f L
  let colSet : Finset (Fin f → ℕ) := multiIndexSet f J
  let shiftPoly : MvPolynomial (Fin f) A →ₐ[A] MvPolynomial (Fin f) A :=
    MvPolynomial.aeval (fun i : Fin f => MvPolynomial.C (z i) + MvPolynomial.X i)
  let invShiftPoly : MvPolynomial (Fin f) A →ₐ[A] MvPolynomial (Fin f) A :=
    MvPolynomial.aeval (fun i : Fin f => MvPolynomial.X i - MvPolynomial.C (z i))
  have hshift_inv : ∀ p : MvPolynomial (Fin f) A, shiftPoly (invShiftPoly p) = p := by
    have hcomp : shiftPoly.comp invShiftPoly = AlgHom.id A (MvPolynomial (Fin f) A) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [shiftPoly, invShiftPoly]
    intro p
    exact AlgHom.congr_fun hcomp p
  have hconst_shift : AddMonoidAlgebra.coeff (shiftPoly h) 0 = MvPolynomial.eval z h := by
    have hcomp : (MvPolynomial.aeval (0 : Fin f → A)).comp shiftPoly = MvPolynomial.aeval z := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [shiftPoly]
    have hev : MvPolynomial.eval (0 : Fin f → A) (shiftPoly h) = MvPolynomial.eval z h := by
      have := AlgHom.congr_fun hcomp h
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
    rw [← hev, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  obtain ⟨u, hu⟩ := hunit
  let r : MvPolynomial (Fin f) A := 1 - MvPolynomial.C (↑u⁻¹ : A) * shiftPoly h
  have hr0 : AddMonoidAlgebra.coeff r 0 = 0 := by
    change AddMonoidAlgebra.coeff (1 - MvPolynomial.C (↑u⁻¹ : A) * shiftPoly h) 0 = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_one_zero]
    have hCmul : AddMonoidAlgebra.coeff (MvPolynomial.C (↑u⁻¹ : A) * shiftPoly h) 0 =
        (↑u⁻¹ : A) * AddMonoidAlgebra.coeff (shiftPoly h) 0 := by
      exact MvPolynomial.coeff_C_mul 0 (↑u⁻¹ : A) (shiftPoly h)
    rw [hCmul, hconst_shift, ← hu]
    simp
  have hr1 : HasDegGe 1 r := by
    intro d hd
    have hd0 : d = 0 := eq_zero_of_fdeg_eq_zero (by omega)
    rw [hd0, hr0]
  have hrpow : HasDegGe (J + 1) (r ^ (J + 1)) := hr1.pow (J + 1)
  let q : MvPolynomial (Fin f) A :=
    MvPolynomial.C (↑u⁻¹ : A) * ∑ k ∈ Finset.range (J + 1), r ^ k
  have hhq : shiftPoly h * q = 1 - r ^ (J + 1) := by
    have h1r : 1 - r = MvPolynomial.C (↑u⁻¹ : A) * shiftPoly h := by
      dsimp [r]
      ring
    calc
      shiftPoly h * q
          = (MvPolynomial.C (↑u⁻¹ : A) * shiftPoly h) * ∑ k ∈ Finset.range (J + 1), r ^ k := by
            dsimp [q]; ring
      _ = (1 - r) * ∑ k ∈ Finset.range (J + 1), r ^ k := by rw [← h1r]
      _ = 1 - r ^ (J + 1) := one_sub_mul_geom_sum r (J + 1)
  let pFun : (Fin f → ℕ) → MvPolynomial (Fin f) A := fun R₁ =>
    let t := q * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm R₁) (1 : A)
    ∑ R ∈ colSet,
      MvPolynomial.C (AddMonoidAlgebra.coeff t (Finsupp.equivFunOnFinite.symm R)) *
        Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (R i))
  let gFun : (Fin f → ℕ) → MvPolynomial (Fin f) A := fun R₁ => invShiftPoly (pFun R₁)
  refine ⟨fun R₁ I => AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I), ?_⟩
  intro R₁ _ R₂ hR₂
  have hgLe : HasDegLe L (gFun R₁) := by
    have hgLeJ : HasDegLe J (gFun R₁) := by
      dsimp [gFun, pFun]
      rw [map_sum]
      apply HasDegLe.sum
      intro R hR
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      have hC : HasDegLe 0
          (MvPolynomial.C (AddMonoidAlgebra.coeff
            (q * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm R₁) 1)
            (Finsupp.equivFunOnFinite.symm R)) : MvPolynomial (Fin f) A) := HasDegLe.C _
      have hprod : HasDegLe (∑ i : Fin f, R i)
          (∏ i : Fin f, invShiftPoly ((MvPolynomial.X i : MvPolynomial (Fin f) A) ^ (R i))) := by
        apply HasDegLe.finset_prod
        intro i _
        rw [map_pow]
        have hlin : HasDegLe 1 (invShiftPoly (MvPolynomial.X i : MvPolynomial (Fin f) A)) := by
          simp only [invShiftPoly, MvPolynomial.aeval_X]
          exact (HasDegLe.X i).sub ((HasDegLe.C (z i)).mono (Nat.zero_le 1))
        simpa using hlin.pow (R i)
      have hmul := hC.mul hprod
      rw [zero_add] at hmul
      exact hmul.mono (mem_multiIndexSet.mp hR)
    exact hgLeJ.mono hJL
  have hgExpand :
      gFun R₁ = ∑ I ∈ rowSet,
        MvPolynomial.C (AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I)) *
          Finset.univ.prod (fun i : Fin f => (MvPolynomial.X i : MvPolynomial (Fin f) A) ^ (I i)) :=
    eq_sum_multiIndexSet_of_hasDegLe hgLe
  have hsumEq :
      rowSet.sum (fun I =>
        AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I) *
          AddMonoidAlgebra.coeff
            (shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
            (Finsupp.equivFunOnFinite.symm R₂)) =
      AddMonoidAlgebra.coeff (shiftPoly h * pFun R₁) (Finsupp.equivFunOnFinite.symm R₂) := by
    have h1 :
        ∑ I ∈ rowSet,
          AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I) *
            AddMonoidAlgebra.coeff
              (shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
              (Finsupp.equivFunOnFinite.symm R₂) =
        AddMonoidAlgebra.coeff
          (∑ I ∈ rowSet,
            MvPolynomial.C (AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I)) *
              shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
          (Finsupp.equivFunOnFinite.symm R₂) := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      symm
      exact MvPolynomial.coeff_C_mul _ _ _
    rw [h1]
    refine congr_arg (fun p => AddMonoidAlgebra.coeff p (Finsupp.equivFunOnFinite.symm R₂)) ?_
    calc
      ∑ I ∈ rowSet,
          MvPolynomial.C (AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I)) *
            shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i)))
          = ∑ I ∈ rowSet,
              shiftPoly (h * (MvPolynomial.C (AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I)) *
                Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i)))) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [map_mul, map_mul, map_mul]
            simp only [shiftPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            ring
      _ = shiftPoly (h * ∑ I ∈ rowSet,
            MvPolynomial.C (AddMonoidAlgebra.coeff (gFun R₁) (Finsupp.equivFunOnFinite.symm I)) *
              Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))) := by
            rw [Finset.mul_sum, map_sum]
      _ = shiftPoly (h * gFun R₁) := by rw [← hgExpand]
      _ = shiftPoly h * shiftPoly (invShiftPoly (pFun R₁)) := by rw [map_mul]
      _ = shiftPoly h * pFun R₁ := by rw [hshift_inv]
  refine hsumEq.trans ?_
  let mR₁ : MvPolynomial (Fin f) A := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm R₁) 1
  have htrunc : HasDegGe (J + 1) (q * mR₁ - pFun R₁) := by
    intro d hd
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hpcoeff : AddMonoidAlgebra.coeff (pFun R₁) d = AddMonoidAlgebra.coeff (q * mR₁) d := by
      dsimp [pFun, mR₁]
      rw [MvPolynomial.coeff_sum]
      simp_rw [C_mul_prod_X_pow_eq_monomial]
      have hterm : ∀ R : Fin f → ℕ,
          AddMonoidAlgebra.coeff
              (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm R)
                (AddMonoidAlgebra.coeff (q * mR₁) (Finsupp.equivFunOnFinite.symm R))) d =
            if R = Finsupp.equivFunOnFinite d then AddMonoidAlgebra.coeff (q * mR₁) d else 0 := by
        intro R
        rw [MvPolynomial.coeff_monomial]
        by_cases hR : R = Finsupp.equivFunOnFinite d
        · subst hR
          simp
        · have hne : Finsupp.equivFunOnFinite.symm R ≠ d := by
            intro hEq
            apply hR
            simpa using congr_arg Finsupp.equivFunOnFinite hEq
          simp [hR, hne]
      dsimp only [mR₁] at hterm
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      have hmem : Finsupp.equivFunOnFinite d ∈ colSet := by
        rw [mem_multiIndexSet]
        change fdeg d ≤ J
        omega
      rw [ite_eq_left hmem]
    rw [hpcoeff, sub_self]
  have hdiff : HasDegGe (J + 1) (mR₁ - shiftPoly h * pFun R₁) := by
    have hid : mR₁ - shiftPoly h * pFun R₁ =
        r ^ (J + 1) * mR₁ + shiftPoly h * (q * mR₁ - pFun R₁) := by
      have hmul : shiftPoly h * (q * mR₁) = (1 - r ^ (J + 1)) * mR₁ := by
        rw [← mul_assoc, hhq]
      linear_combination -hmul
    rw [hid]
    exact hrpow.mul_right.add htrunc.mul_left
  have hdR₂ : fdeg (Finsupp.equivFunOnFinite.symm R₂) < J + 1 := by
    rw [fdeg_equivFunOnFinite_symm]
    have := mem_multiIndexSet.mp hR₂
    omega
  have hzero := hdiff (Finsupp.equivFunOnFinite.symm R₂) hdR₂
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hzero
  have hEq : AddMonoidAlgebra.coeff (shiftPoly h * pFun R₁) (Finsupp.equivFunOnFinite.symm R₂) =
      AddMonoidAlgebra.coeff mR₁ (Finsupp.equivFunOnFinite.symm R₂) :=
    (sub_eq_zero.mp hzero).symm
  rw [hEq]
  dsimp [mR₁]
  rw [MvPolynomial.coeff_monomial]
  by_cases h12 : R₁ = R₂
  · subst h12
    simp
  · have hne : Finsupp.equivFunOnFinite.symm R₁ ≠ Finsupp.equivFunOnFinite.symm R₂ :=
      fun hEq' => h12 (Finsupp.equivFunOnFinite.symm.injective hEq')
    simp [h12, hne]

end Conjunct1

section Conjunct2

private lemma choose_le_pow (f L : ℕ) : Nat.choose (f + L) f ≤ (L + 1) ^ f := by
  rw [← card_multiIndexSet f L]
  have hsub : multiIndexSet f L ⊆ Fintype.piFinset (fun _ : Fin f => Finset.range (L + 1)) :=
    Finset.filter_subset _ _
  calc
    (multiIndexSet f L).card
        ≤ (Fintype.piFinset (fun _ : Fin f => Finset.range (L + 1))).card :=
          Finset.card_le_card hsub
    _ = (L + 1) ^ f := by simp

private lemma choose_div_choose_le (f M j : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (hM : (M : ℝ) ≤ C * (j : ℝ)) :
    (Nat.choose (f + M) f : ℝ) / (Nat.choose (f + j) f : ℝ) ≤ C ^ f := by
  induction f with
  | zero =>
    simp
  | succ f ih =>
    have hrecM : ((f + 1 : ℕ) : ℝ) * (Nat.choose (f + 1 + M) (f + 1) : ℝ) =
        ((f + 1 + M : ℕ) : ℝ) * (Nat.choose (f + M) f : ℝ) := by
      have hnat : (f + 1 + M) * Nat.choose (f + M) f =
          Nat.choose (f + 1 + M) (f + 1) * (f + 1) := by
        have h := Nat.add_one_mul_choose_eq (f + M) f
        have ha : f + M + 1 = f + 1 + M := by omega
        rw [ha] at h
        exact h
      exact_mod_cast (by linarith : (f + 1) * Nat.choose (f + 1 + M) (f + 1) =
        (f + 1 + M) * Nat.choose (f + M) f)
    have hrecj : ((f + 1 : ℕ) : ℝ) * (Nat.choose (f + 1 + j) (f + 1) : ℝ) =
        ((f + 1 + j : ℕ) : ℝ) * (Nat.choose (f + j) f : ℝ) := by
      have hnat : (f + 1 + j) * Nat.choose (f + j) f =
          Nat.choose (f + 1 + j) (f + 1) * (f + 1) := by
        have h := Nat.add_one_mul_choose_eq (f + j) f
        have ha : f + j + 1 = f + 1 + j := by omega
        rw [ha] at h
        exact h
      exact_mod_cast (by linarith : (f + 1) * Nat.choose (f + 1 + j) (f + 1) =
        (f + 1 + j) * Nat.choose (f + j) f)
    have hpos_f1 : (0 : ℝ) < ((f + 1 : ℕ) : ℝ) := by positivity
    have hpos_j1 : (0 : ℝ) < ((f + 1 + j : ℕ) : ℝ) := by positivity
    have hpos_cj : (0 : ℝ) < (Nat.choose (f + j) f : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : f ≤ f + j)
    have hpos_cj1 : (0 : ℝ) < (Nat.choose (f + 1 + j) (f + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : f + 1 ≤ f + 1 + j)
    have hratio :
        (Nat.choose (f + 1 + M) (f + 1) : ℝ) / (Nat.choose (f + 1 + j) (f + 1) : ℝ) =
          (((f + 1 + M : ℕ) : ℝ) / ((f + 1 + j : ℕ) : ℝ)) *
            ((Nat.choose (f + M) f : ℝ) / (Nat.choose (f + j) f : ℝ)) := by
      have hM' : (Nat.choose (f + 1 + M) (f + 1) : ℝ) =
          ((f + 1 + M : ℕ) : ℝ) * (Nat.choose (f + M) f : ℝ) / ((f + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hpos_f1]
        linarith
      have hj' : (Nat.choose (f + 1 + j) (f + 1) : ℝ) =
          ((f + 1 + j : ℕ) : ℝ) * (Nat.choose (f + j) f : ℝ) / ((f + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hpos_f1]
        linarith
      rw [hM', hj']
      field_simp [ne_of_gt hpos_f1, ne_of_gt hpos_j1, ne_of_gt hpos_cj]
    rw [hratio, pow_succ']
    have hfac : ((f + 1 + M : ℕ) : ℝ) / ((f + 1 + j : ℕ) : ℝ) ≤ C := by
      rw [div_le_iff₀ hpos_j1]
      push_cast
      have hf1 : (0 : ℝ) ≤ (f : ℝ) + 1 := by positivity
      nlinarith
    have hnonneg : 0 ≤ (Nat.choose (f + M) f : ℝ) / (Nat.choose (f + j) f : ℝ) := by positivity
    have hC0 : 0 ≤ C := by linarith
    exact mul_le_mul hfac ih hnonneg hC0

private lemma conjunct2 :
    ∀ (f K T L_a L_b : ℕ) (ρ : ℝ),
      1 ≤ K → 0 < ρ → ρ ≤ 1 → (6 : ℝ) ≤ ρ * (T : ℝ) →
      L_a ≤ 8 * K * T → L_b ≤ 8 * K * T →
      let J : ℕ := Nat.floor (ρ * (T : ℝ))
      let jstar : ℕ := J / 2
      ρ * (T : ℝ) / 3 ≤ (jstar : ℝ) ∧
      Nat.choose (f + L_a) f + Nat.choose (f + L_b) f ≤ 2 * (8 * K * T + 1) ^ f ∧
      (((Nat.choose (f + L_a) f + Nat.choose (f + L_b) f : ℕ) : ℝ) /
        (Nat.choose (f + jstar) f : ℝ)) ≤ 2 * (48 * (K : ℝ) / ρ) ^ f := by
  intro f K T L_a L_b ρ hK hρ0 hρ1 hρT hLa hLb
  dsimp only
  set J : ℕ := Nat.floor (ρ * (T : ℝ))
  set jstar : ℕ := J / 2
  have hJ6 : 6 ≤ J := Nat.le_floor hρT
  have hJlt : ρ * (T : ℝ) < (J : ℝ) + 1 := Nat.lt_floor_add_one (ρ * (T : ℝ))
  have hj_nat : J + 1 ≤ 3 * jstar := by omega
  have hj_bound : ρ * (T : ℝ) / 3 ≤ (jstar : ℝ) := by
    have hj_real : (J : ℝ) + 1 ≤ 3 * (jstar : ℝ) := by exact_mod_cast hj_nat
    linarith
  refine ⟨hj_bound, ?_, ?_⟩
  · have ha : Nat.choose (f + L_a) f ≤ (8 * K * T + 1) ^ f :=
      (choose_le_pow f L_a).trans (Nat.pow_le_pow_left (by omega) f)
    have hb : Nat.choose (f + L_b) f ≤ (8 * K * T + 1) ^ f :=
      (choose_le_pow f L_b).trans (Nat.pow_le_pow_left (by omega) f)
    omega
  · set C : ℝ := 48 * (K : ℝ) / ρ
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hC1 : 1 ≤ C := by
      dsimp [C]
      rw [le_div_iff₀ hρ0]
      linarith
    have hCj : 8 * (K : ℝ) * (T : ℝ) ≤ C * (jstar : ℝ) := by
      have hstep : 16 * (K : ℝ) * (T : ℝ) = C * (ρ * (T : ℝ) / 3) := by
        dsimp [C]
        field_simp [ne_of_gt hρ0]
        ring
      have hC0 : 0 ≤ C := by linarith
      have hKT0 : 0 ≤ (K : ℝ) * (T : ℝ) := by positivity
      calc
        8 * (K : ℝ) * (T : ℝ) ≤ 16 * (K : ℝ) * (T : ℝ) := by linarith
        _ = C * (ρ * (T : ℝ) / 3) := hstep
        _ ≤ C * (jstar : ℝ) := mul_le_mul_of_nonneg_left hj_bound hC0
    have hLa_r : (L_a : ℝ) ≤ C * (jstar : ℝ) :=
      (show (L_a : ℝ) ≤ 8 * (K : ℝ) * (T : ℝ) by exact_mod_cast hLa).trans hCj
    have hLb_r : (L_b : ℝ) ≤ C * (jstar : ℝ) :=
      (show (L_b : ℝ) ≤ 8 * (K : ℝ) * (T : ℝ) by exact_mod_cast hLb).trans hCj
    have ha := choose_div_choose_le f L_a jstar C hC1 hLa_r
    have hb := choose_div_choose_le f L_b jstar C hC1 hLb_r
    push_cast
    rw [add_div]
    linarith

end Conjunct2

section Conjunct3

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  have hmul : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    rw [mul_comm]
    exact one_sub_mul_geom_sum r n
  rw [hmul]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nonneg hx n]

private lemma bernoulli_17_16 : ∀ k : ℕ, 1 + (k : ℝ) / 16 ≤ ((17 : ℝ) / 16) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := bernoulli_17_16 k
    rw [pow_succ]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

private lemma conjunct3 :
    ∀ (m : ℕ) (Lstar Lprime η : ℝ),
      (1024 : ℝ) ≤ Lstar → 0 ≤ η →
      let r0 : ℝ := (17 : ℝ) / 16
      let Lk : ℕ → ℝ := fun k => Lstar * r0 ^ k
      Lk m ≤ Lprime →
      let σk : ℕ → ℝ := fun k =>
        Real.exp (-(Lk k) / 32) + Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) + η
      (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime)) ≤ 48 ∧
      (Finset.range (m + 1)).sum (fun k => Real.exp (-(Lk k) / 64)) ≤
        2 * Real.exp (-Lstar / 64) ∧
      (Finset.range (m + 1)).sum (fun k => Lk k / σk k) ≤
        48 * Real.exp (Lstar / 32) * Lprime := by
  intro m Lstar Lprime η hLstar hη
  dsimp only
  intro hLprime
  set r0 : ℝ := (17 : ℝ) / 16
  set Lk : ℕ → ℝ := fun k => Lstar * r0 ^ k
  set σk : ℕ → ℝ := fun k =>
    Real.exp (-(Lk k) / 32) + Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) + η
  have hLstar_pos : 0 < Lstar := by linarith
  have hr0_pos : 0 < r0 := by dsimp [r0]; norm_num
  have hLk_pos : ∀ k, 0 < Lk k := fun k => mul_pos hLstar_pos (pow_pos hr0_pos k)
  have hLprime_pos : 0 < Lprime := lt_of_lt_of_le (hLk_pos m) hLprime
  have hsum1 : (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime)) ≤ 48 := by
    set q : ℝ := Real.sqrt ((16 : ℝ) / 17)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq_le : q ≤ (47 : ℝ) / 48 := by
      dsimp [q]
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hq1 : q < 1 := by linarith
    have hterm : ∀ k ∈ Finset.range (m + 1), Real.sqrt (Lk k / Lprime) ≤ q ^ (m - k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdiv : Lk k / Lprime ≤ ((16 : ℝ) / 17) ^ (m - k) := by
        have h1 : Lk k / Lprime ≤ Lk k / Lk m :=
          div_le_div_of_nonneg_left (le_of_lt (hLk_pos k)) (hLk_pos m) hLprime
        have h2 : Lk k / Lk m = ((16 : ℝ) / 17) ^ (m - k) := by
          dsimp [Lk, r0]
          have hpow_split : ((17 : ℝ) / 16) ^ m = ((17 : ℝ) / 16) ^ k * ((17 : ℝ) / 16) ^ (m - k) := by
            rw [← pow_add, Nat.add_sub_cancel' hkm]
          rw [hpow_split]
          have hinv : ((17 : ℝ) / 16) ^ (m - k) * ((16 : ℝ) / 17) ^ (m - k) = 1 := by
            rw [← mul_pow]
            norm_num
          have hne1 : Lstar ≠ 0 := ne_of_gt hLstar_pos
          have hne2 : ((17 : ℝ) / 16) ^ k ≠ 0 := by positivity
          have hne3 : ((17 : ℝ) / 16) ^ (m - k) ≠ 0 := by positivity
          rw [div_eq_iff (mul_ne_zero hne1 (mul_ne_zero hne2 hne3))]
          calc
            Lstar * ((17 : ℝ) / 16) ^ k
                = Lstar * ((17 : ℝ) / 16) ^ k * 1 := by ring
            _ = Lstar * ((17 : ℝ) / 16) ^ k *
                  (((17 : ℝ) / 16) ^ (m - k) * ((16 : ℝ) / 17) ^ (m - k)) := by rw [hinv]
            _ = ((16 : ℝ) / 17) ^ (m - k) *
                  (Lstar * (((17 : ℝ) / 16) ^ k * ((17 : ℝ) / 16) ^ (m - k))) := by ring
        exact h1.trans (le_of_eq h2)
      calc
        Real.sqrt (Lk k / Lprime) ≤ Real.sqrt (((16 : ℝ) / 17) ^ (m - k)) := Real.sqrt_le_sqrt hdiv
        _ = q ^ (m - k) := by
          dsimp [q]
          rw [sqrt_pow_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 17)]
    calc
      (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime))
          ≤ (Finset.range (m + 1)).sum (fun k => q ^ (m - k)) := Finset.sum_le_sum hterm
      _ = (Finset.range (m + 1)).sum (fun k => q ^ k) := by
            simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun k => q ^ k) (m + 1))
      _ ≤ 1 / (1 - q) := geom_sum_le_inv hq0 hq1 (m + 1)
      _ ≤ 1 / (1 - (47 : ℝ) / 48) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            linarith
      _ = 48 := by norm_num
  have hsum2 :
      (Finset.range (m + 1)).sum (fun k => Real.exp (-(Lk k) / 64)) ≤
        2 * Real.exp (-Lstar / 64) := by
    set e1 : ℝ := Real.exp (-1)
    have he1_pos : 0 ≤ e1 := le_of_lt (Real.exp_pos _)
    have he1_le : e1 ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      dsimp [e1]
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      exact h2
    have he1_lt : e1 < 1 := by linarith
    have hterm : ∀ k ∈ Finset.range (m + 1),
        Real.exp (-(Lk k) / 64) ≤ Real.exp (-Lstar / 64) * e1 ^ k := by
      intro k _
      have hLk_ge : Lstar + 64 * (k : ℝ) ≤ Lk k := by
        have hb := bernoulli_17_16 k
        have hmul : Lstar * (1 + (k : ℝ) / 16) ≤ Lstar * ((17 : ℝ) / 16) ^ k :=
          mul_le_mul_of_nonneg_left hb (le_of_lt hLstar_pos)
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp [Lk, r0]
        nlinarith
      have hexp_le : -(Lk k) / 64 ≤ -Lstar / 64 + (k : ℝ) * (-1) := by linarith
      calc
        Real.exp (-(Lk k) / 64)
            ≤ Real.exp (-Lstar / 64 + (k : ℝ) * (-1)) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (-Lstar / 64) * Real.exp ((k : ℝ) * (-1)) := Real.exp_add _ _
        _ = Real.exp (-Lstar / 64) * e1 ^ k := by
              dsimp [e1]
              rw [Real.exp_nat_mul]
    calc
      (Finset.range (m + 1)).sum (fun k => Real.exp (-(Lk k) / 64))
          ≤ (Finset.range (m + 1)).sum (fun k => Real.exp (-Lstar / 64) * e1 ^ k) :=
            Finset.sum_le_sum hterm
      _ = Real.exp (-Lstar / 64) * (Finset.range (m + 1)).sum (fun k => e1 ^ k) := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp (-Lstar / 64) * (1 / (1 - e1)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv he1_pos he1_lt (m + 1)) (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-Lstar / 64) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            rw [div_le_iff₀ (by linarith : 0 < 1 - e1)]
            linarith
      _ = 2 * Real.exp (-Lstar / 64) := by ring
  have hsum3 :
      (Finset.range (m + 1)).sum (fun k => Lk k / σk k) ≤
        48 * Real.exp (Lstar / 32) * Lprime := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        Lk k / σk k ≤ Real.exp (Lstar / 32) * Lprime * Real.sqrt (Lk k / Lprime) := by
      intro k _
      have hsq_pos : 0 < Real.sqrt (Lk k / Lprime) :=
        Real.sqrt_pos.mpr (div_pos (hLk_pos k) hLprime_pos)
      have hden_pos : 0 < Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) :=
        mul_pos (Real.exp_pos _) hsq_pos
      have hden_le : Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) ≤ σk k := by
        dsimp [σk]
        have he0 : 0 < Real.exp (-(Lk k) / 32) := Real.exp_pos _
        linarith
      have h1 : Lk k / σk k ≤ Lk k / (Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime)) :=
        div_le_div_of_nonneg_left (le_of_lt (hLk_pos k)) hden_pos hden_le
      have h2 : Lk k / (Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime)) =
          Real.exp (Lstar / 32) * Lprime * Real.sqrt (Lk k / Lprime) := by
        have hsq : Real.sqrt (Lk k / Lprime) * Real.sqrt (Lk k / Lprime) = Lk k / Lprime :=
          Real.mul_self_sqrt (le_of_lt (div_pos (hLk_pos k) hLprime_pos))
        have hexp : Real.exp (Lstar / 32) * Real.exp (-Lstar / 32) = 1 := by
          rw [← Real.exp_add]
          have : Lstar / 32 + -Lstar / 32 = 0 := by ring
          rw [this, Real.exp_zero]
        rw [div_eq_iff (ne_of_gt hden_pos)]
        calc
          Lk k = Lprime * (Lk k / Lprime) := by
                field_simp [ne_of_gt hLprime_pos]
          _ = Lprime * (Real.sqrt (Lk k / Lprime) * Real.sqrt (Lk k / Lprime)) := by rw [hsq]
          _ = 1 * Lprime * (Real.sqrt (Lk k / Lprime) * Real.sqrt (Lk k / Lprime)) := by ring
          _ = (Real.exp (Lstar / 32) * Real.exp (-Lstar / 32)) * Lprime *
                (Real.sqrt (Lk k / Lprime) * Real.sqrt (Lk k / Lprime)) := by rw [hexp]
          _ = Real.exp (Lstar / 32) * Lprime * Real.sqrt (Lk k / Lprime) *
                (Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime)) := by ring
      exact h1.trans (le_of_eq h2)
    calc
      (Finset.range (m + 1)).sum (fun k => Lk k / σk k)
          ≤ (Finset.range (m + 1)).sum (fun k => Real.exp (Lstar / 32) * Lprime * Real.sqrt (Lk k / Lprime)) :=
            Finset.sum_le_sum hterm
      _ = Real.exp (Lstar / 32) * Lprime *
            (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime)) := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp (Lstar / 32) * Lprime * 48 :=
            mul_le_mul_of_nonneg_left hsum1 (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hLprime_pos))
      _ = 48 * Real.exp (Lstar / 32) * Lprime := by ring
  exact ⟨hsum1, hsum2, hsum3⟩

end Conjunct3

section Conjunct4

private lemma conjunct4 :
    ∀ (n : ℕ) (B lam β u₁ u₂ : ℝ),
      1 ≤ n → 0 < B → 0 < lam → 0 < β → 0 ≤ u₁ → 0 ≤ u₂ →
      β * (n : ℝ) < u₁ + u₂ →
      let X : ℝ := (n : ℝ) * B
      let κ : ℝ := 10000 / β
      let Nstar : ℕ := Nat.ceil (Real.exp (1000 * X))
      Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤
        max (Real.exp (-(lam * β * X / 2))) (2 * Real.exp (-(4000 * X))) := by
  intro n B lam β u₁ u₂ hn hB hlam hβ hu₁ hu₂ hsum
  dsimp only
  set X : ℝ := (n : ℝ) * B
  set κ : ℝ := 10000 / β
  set Nstar : ℕ := Nat.ceil (Real.exp (1000 * X))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hXpos : 0 < X := mul_pos (by linarith) hB
  by_cases h1 : β * (n : ℝ) / 2 ≤ u₁
  · refine le_trans ?_ (le_max_left _ _)
    have hmin : min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤ 1 := min_le_left _ _
    have hstep1 :
        Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤
          Real.exp (-(lam * B * u₁)) := by
      simpa using mul_le_mul_of_nonneg_left hmin (le_of_lt (Real.exp_pos _))
    refine hstep1.trans (Real.exp_le_exp.mpr ?_)
    have hlamB : 0 < lam * B := mul_pos hlam hB
    have hmul : lam * B * (β * (n : ℝ) / 2) ≤ lam * B * u₁ :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hlamB)
    have heq : lam * B * (β * (n : ℝ) / 2) = lam * β * X / 2 := by dsimp [X]; ring
    linarith
  · have h2 : β * (n : ℝ) / 2 ≤ u₂ := by linarith
    refine le_trans ?_ (le_max_right _ _)
    have hexp1 : Real.exp (-(lam * B * u₁)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ lam * B * u₁ := by positivity
      linarith
    have hmin_nonneg : 0 ≤ min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) := by
      apply le_min (by norm_num)
      positivity
    have hstep1 :
        Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤
          (Nstar : ℝ) * Real.exp (-(κ * B * u₂)) := by
      calc
        Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂)))
            ≤ 1 * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) :=
              mul_le_mul_of_nonneg_right hexp1 hmin_nonneg
        _ = min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) := one_mul _
        _ ≤ (Nstar : ℝ) * Real.exp (-(κ * B * u₂)) := min_le_right _ _
    have hNstar : (Nstar : ℝ) ≤ 2 * Real.exp (1000 * X) := by
      have hceil : (Nstar : ℝ) < Real.exp (1000 * X) + 1 :=
        Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _))
      have hge1 : (1 : ℝ) ≤ Real.exp (1000 * X) := Real.one_le_exp (by linarith)
      linarith
    have hκ : 5000 * X ≤ κ * B * u₂ := by
      have hκB : 0 < κ * B := mul_pos (div_pos (by norm_num) hβ) hB
      have hmul : κ * B * (β * (n : ℝ) / 2) ≤ κ * B * u₂ :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hκB)
      have heq : κ * B * (β * (n : ℝ) / 2) = 5000 * X := by
        dsimp [κ, X]
        field_simp [ne_of_gt hβ]
        ring
      linarith
    calc
      Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂)))
          ≤ (Nstar : ℝ) * Real.exp (-(κ * B * u₂)) := hstep1
      _ ≤ (2 * Real.exp (1000 * X)) * Real.exp (-(5000 * X)) := by
            apply mul_le_mul hNstar (Real.exp_le_exp.mpr (by linarith))
              (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 2 * (Real.exp (1000 * X) * Real.exp (-(5000 * X))) := by ring
      _ = 2 * Real.exp (1000 * X + -(5000 * X)) := by rw [← Real.exp_add]
      _ = 2 * Real.exp (-(4000 * X)) := by ring_nf

end Conjunct4

section Conjunct5

private lemma conjunct5 :
    ∀ (n : ℕ) (e L_c l_M s_A C_dim w : ℝ),
      1 ≤ n → 0 < e → 0 ≤ L_c → 0 ≤ w →
      let B : ℕ :=
        1 + Nat.floor ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e))
      ¬ (85 * e * (n : ℝ) * (B : ℝ) ≤
          L_c + (n : ℝ) * (l_M + s_A * Real.log C_dim) + (2 * w + e) * Real.log 2) := by
  intro n e L_c l_M s_A C_dim w hn he hLc hw
  dsimp only
  intro hle
  set M : ℝ := l_M + s_A * Real.log C_dim
  set K : ℝ := L_c + (2 * w + e) * Real.log 2
  set B : ℕ := 1 + Nat.floor ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e))
  have h85e : 0 < 85 * e := by linarith
  have hfloor :
      (L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e) < (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e))
    have hB : (B : ℝ) = (Nat.floor ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e)) : ℝ) + 1 := by
      dsimp [B]
      push_cast
      ring
    linarith
  have hmul1 : K + M < 85 * e * (B : ℝ) := by
    have h1 := (div_lt_iff₀ h85e).mp hfloor
    dsimp [K, M]
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmul2 : (n : ℝ) * (K + M) < 85 * e * (n : ℝ) * (B : ℝ) := by
    have h := mul_lt_mul_of_pos_left hmul1 hn_pos
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    nlinarith
  have hKn : K ≤ (n : ℝ) * K := by nlinarith
  have hstrict : K + (n : ℝ) * M < 85 * e * (n : ℝ) * (B : ℝ) := by linarith
  dsimp [K, M] at hstrict
  linarith

end Conjunct5

end Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux

theorem Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCore :
    ((∀ (A : Type) [CommRing A] (f J L : ℕ), J ≤ L →
      let rowSet : Finset (Fin f → ℕ) :=
        (Fintype.piFinset (fun _ : Fin f => Finset.range (L + 1))).filter
          (fun I => Finset.univ.sum I ≤ L)
      let colSet : Finset (Fin f → ℕ) :=
        (Fintype.piFinset (fun _ : Fin f => Finset.range (J + 1))).filter
          (fun R => Finset.univ.sum R ≤ J)
      rowSet.card = Nat.choose (f + L) f ∧
      colSet.card = Nat.choose (f + J) f ∧
      ∀ (h : MvPolynomial (Fin f) A) (z : Fin f → A),
        IsUnit (MvPolynomial.eval z h) →
        let shiftPoly : MvPolynomial (Fin f) A →ₐ[A] MvPolynomial (Fin f) A :=
          MvPolynomial.aeval (fun i : Fin f => MvPolynomial.C (z i) + MvPolynomial.X i)
        let S : (Fin f → ℕ) → (Fin f → ℕ) → A := fun I R =>
          AddMonoidAlgebra.coeff
            (shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
            (Finsupp.equivFunOnFinite.symm R)
        ∃ W : (Fin f → ℕ) → (Fin f → ℕ) → A,
          ∀ R₁ ∈ colSet, ∀ R₂ ∈ colSet,
            rowSet.sum (fun I => W R₁ I * S I R₂) = if R₁ = R₂ then (1 : A) else 0) ∧
    (∀ (f K T L_a L_b : ℕ) (ρ : ℝ),
      1 ≤ K → 0 < ρ → ρ ≤ 1 → (6 : ℝ) ≤ ρ * (T : ℝ) →
      L_a ≤ 8 * K * T → L_b ≤ 8 * K * T →
      let J : ℕ := Nat.floor (ρ * (T : ℝ))
      let jstar : ℕ := J / 2
      ρ * (T : ℝ) / 3 ≤ (jstar : ℝ) ∧
      Nat.choose (f + L_a) f + Nat.choose (f + L_b) f ≤ 2 * (8 * K * T + 1) ^ f ∧
      (((Nat.choose (f + L_a) f + Nat.choose (f + L_b) f : ℕ) : ℝ) /
        (Nat.choose (f + jstar) f : ℝ)) ≤ 2 * (48 * (K : ℝ) / ρ) ^ f) ∧
    (∀ (m : ℕ) (Lstar Lprime η : ℝ),
      (1024 : ℝ) ≤ Lstar → 0 ≤ η →
      let r0 : ℝ := (17 : ℝ) / 16
      let Lk : ℕ → ℝ := fun k => Lstar * r0 ^ k
      Lk m ≤ Lprime →
      let σk : ℕ → ℝ := fun k =>
        Real.exp (-(Lk k) / 32) + Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) + η
      (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime)) ≤ 48 ∧
      (Finset.range (m + 1)).sum (fun k => Real.exp (-(Lk k) / 64)) ≤
        2 * Real.exp (-Lstar / 64) ∧
      (Finset.range (m + 1)).sum (fun k => Lk k / σk k) ≤
        48 * Real.exp (Lstar / 32) * Lprime) ∧
    (∀ (n : ℕ) (B lam β u₁ u₂ : ℝ),
      1 ≤ n → 0 < B → 0 < lam → 0 < β → 0 ≤ u₁ → 0 ≤ u₂ →
      β * (n : ℝ) < u₁ + u₂ →
      let X : ℝ := (n : ℝ) * B
      let κ : ℝ := 10000 / β
      let Nstar : ℕ := Nat.ceil (Real.exp (1000 * X))
      Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤
        max (Real.exp (-(lam * β * X / 2))) (2 * Real.exp (-(4000 * X)))) ∧
    (∀ (n : ℕ) (e L_c l_M s_A C_dim w : ℝ),
      1 ≤ n → 0 < e → 0 ≤ L_c → 0 ≤ w →
      let B : ℕ :=
        1 + Nat.floor ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e))
      ¬ (85 * e * (n : ℝ) * (B : ℝ) ≤
          L_c + (n : ℝ) * (l_M + s_A * Real.log C_dim) + (2 * w + e) * Real.log 2))) :=
  ⟨Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux.conjunct1,
   Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux.conjunct2,
   Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux.conjunct3,
   Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux.conjunct4,
   Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCoreAux.conjunct5⟩
