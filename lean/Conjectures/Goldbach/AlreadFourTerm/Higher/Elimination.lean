import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M51805 -/
section
namespace Arithmetic.V.w850248

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {L : Type} [Field L] [CharZero L] [Algebra K L]

noncomputable def w199132 (d : Derivation ℚ K L) (hκ : ∀ x ∈ κ, d x = 0) : IntermediateField κ K := {
  carrier := {y | d y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero], add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := hκ c c.2
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero] }

theorem w840994 (d : Derivation ℚ K L) (C : IntermediateField κ K) (hC : ∀ c ∈ C, d c = 0)
    (x : K) (p : Polynomial C) :
    d (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) • d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, add_smul]
  | monomial n a =>
    have ha : d (algebraMap C K a) = 0 := hC _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, ha, smul_zero, add_zero, map_mul, map_natCast, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul K]

theorem w122785 : w469660 := by
  intro K _ _ κ L _ _ _ ι T hT d hκ w416322
  let C := w199132 d hκ
  have hC : ∀ c ∈ C, d c = 0 := fun _ hc => hc
  have hle : Algebra.adjoin κ (Set.range T) ≤ C.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact w416322 i
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) x := hT.isAlgebraic.isAlgebraic x
  have w680506 : IsAlgebraic C x := IsAlgebraic.tower_top_of_subalgebra_le hle halg
  have : CharZero C := (algebraMap C K).charZero
  have hsep : (minpoly C x).Separable := (minpoly.irreducible w680506.isIntegral).separable
  have h0 := w840994 d C hC x (minpoly C x)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval C x))

end Arithmetic.V.w850248
end

/- P.M22727 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement MvPolynomial

namespace w203079

variable (P : Pair)

theorem w142221 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b (p * p') = w806722 P b p * w806722 P b p' := map_mul _ _ _

theorem w578410 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    w806722 P b (p ^ e) = w806722 P b p ^ e := map_pow _ _ _

theorem w274323 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b (p + p') = w806722 P b p + w806722 P b p' := map_add _ _ _

theorem w113025 (b : Fin (P.M + 1)) (z : ℤ) : w806722 P b (C z) = z := by
  simp [w806722]

theorem w492101 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : w806722 P b p ∈ P.chartA b := by
  have h : w806722 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.chartA, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem w654537 (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.chartA b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [w142221, hp, hp']
        push_cast
        ring, add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [w274323, w142221, w142221, w113025, w113025, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [w113025, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.chartA b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [w806722]⟩)
  exact hle hy

theorem w159114 {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.chartA (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, w806722 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => w654537 P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [w142221, w113025, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem w396534 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) : P.w317210 b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.chartA b).zero_mem⟩

theorem w807128 {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b))
    (y : ι → P.K) (hy : ∀ i, P.w317210 b q (y i)) :
    ∃ s : P.chartA b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.chartA b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.chartA b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem w704516 {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem psEqMvP {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.w248041 m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.chartA b)) :
    ∃ s : P.chartA b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, w806722 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', w806722 P b (C i a) * ∏ l, P.w965591 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          w806722 P b (S * P.g j ^ n) * U a l i = w806722 P b p ∧
          w806722 P b (S * P.g j ^ n) * (U a l i)⁻¹ = w806722 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.w317210 b q (w806722 P b (P.g j) ^ n * u i a e i') ∧
      P.w317210 b q (w806722 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose hNeA n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => w806722 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => w806722 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.w317210 b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.w317210 b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, w396534 P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, w712930⟩ := w807128 P b q y hy
  obtain ⟨E, hE, p, hp⟩ := w159114 P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, w712930 z])
  have hS : w806722 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, w806722 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let srMvP2 : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let mvPEqDet : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let w931262 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then mvPEqDet (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, w492101 P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, srMvP2, w931262, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, w492101 P b (p none)⟩ : P.chartA b) = (E : P.chartA b) * s₀ :=
      Subtype.ext (by show w806722 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have squarefree10 : IsUnit (E : P.chartA b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.chartA b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h squarefree10)
    · exact hs₀ h
  · intro T' hT' i
    have hzeroA : ∀ a, Fintype.card ι ≤ a → w806722 P b (srMvP2 i a) * ∏ l, P.w965591 (w931262 a l) = 0 := by
      intro a ha
      simp [srMvP2, not_lt.2 ha, w806722]
    rw [w704516 hT' (fun a => w806722 P b (srMvP2 i a) * ∏ l, P.w965591 (w931262 a l)) hzeroA]
    calc w806722 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.w965591 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.w965591 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), w806722 P b (srMvP2 i a) * ∏ l, P.w965591 (w931262 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : srMvP2 i (e x) = p (some (Sum.inl (i, x))) := by simp only [srMvP2, dif_pos hlt, hx]
          have hU : w931262 (e x) = mvPEqDet x := by simp only [w931262, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, mvPEqDet, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : w931262 a = mvPEqDet (e.symm ⟨a, h⟩) := by simp only [w931262, dif_pos h]
      rw [hU]
      refine ⟨hNeA _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, w142221, w578410, hS]
        simp only [y, mvPEqDet, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, w142221, w578410, hS]
        simp only [y, mvPEqDet, Sum.elim_inr]
        ring
    · have hU : w931262 a = fun _ _ => 1 := by simp only [w931262, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end w203079

open w203079 in
theorem w770600 : w203079 := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U hexpAux hunit using fun b q => psEqMvP P hf b q
  have honeA : ∀ b, ∃ c : PrimeSpectrum (P.chartA b) →₀ P.chartA b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra hNeA
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ hNeA
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.chartA b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using honeA
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := w159114 P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ msLeVolume := Fintype.card ι
            algMapIff := Finset.univ.sup fun x : ι => T x.1 x.2
            chartA := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then w806722 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.chartA b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, w806722 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have w574969 : w806722 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [w142221, w574969, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact hexpAux _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M98637 -/
section
namespace Arithmetic.V.w159965

open Module TrivSqZeroExt

theorem w383939 {K : Type} [Field K] [CharZero K] {ι : Type} {x : ι → K}
    (hx : IsTranscendenceBasis ℚ x) (v : ι → K) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) = v i := by
  classical
  let hValueNonneg_29 : (MvPolynomial ι ℚ) →ₐ[ℚ] TrivSqZeroExt K K := MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have h0 : (fstHom ℚ K K).comp hValueNonneg_29 = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by simp [hValueNonneg_29]
  have h0Aux : ∀ p, (hValueNonneg_29 p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (hValueNonneg_29 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0Aux, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial ι ℚ) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι ℚ)) (g := hValueNonneg_29.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) p) = hValueNonneg_29 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra ℚ (FractionRing (MvPolynomial ι ℚ)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι ℚ) ≃+* IntermediateField.adjoin ℚ (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let trivSqZeroExtToRingHom : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (trivSqZeroExtToRingHom l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom ℚ K K).toRingHom.comp σ1 =
        L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι ℚ)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, h0Aux, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hx' : ∀ i, trivSqZeroExtToRingHom ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = inl (x i) + inr (v i) := by
    intro i
    have : e.symm ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ =
        algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (MvPolynomial.X i) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_X]
    show σ1 (e.symm _) = _
    rw [this, hσ1]
    simp [hValueNonneg_29]
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := trivSqZeroExtToRingHom.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hkerAux : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker π)).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ hkerAux
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hkerAux y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (x i)).snd = v i
    have h : σ (x i) = trivSqZeroExtToRingHom ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :=
      σ.commutes ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [h, hx']
    simp

theorem w084953 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (b : Basis (Fin n) K (Derivation ℚ K K)) (s : Fin (n + 1) → K) : ¬ AlgebraicIndependent ℚ s := by
  intro hs
  classical
  obtain ⟨T, w941848, hT⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range s) hs.to_subtype_range
  choose D hD using fun j : Fin (n + 1) =>
    w383939 hT fun t : T => if (t : K) = s j then (1 : K) else 0
  have hDs : ∀ j l, D j (s l) = if l = j then 1 else 0 := by
    intro j l
    rw [show s l = ((⟨s l, w941848 ⟨l, rfl⟩⟩ : T) : K) from rfl, hD j, hs.injective.eq_iff]
    congr
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun E => Derivation.coeFnAddMonoidHom E (s i)) hg
    simp only [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply,
      Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hDs, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have := Module.Finite.of_basis b
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at h
  simp at h

end Arithmetic.V.w159965
end

/- P.M78545 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.w727860
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2

theorem w325248 {S : Type} [CommRing S] (Ψ : MulSubgroups S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem w797579 {S : Type} [CommRing S] (Ψ : MulSubgroups S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact w325248 Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem w104459 {S ι : Type} [CommRing S] (Ψ : MulSubgroups S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem w992719 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem w369012 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
    {M M' : R} {g : ℕ} (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (w992719 Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (w992719 Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, hMulEqOne_2, one_pow, one_mul]

theorem w007457 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem finsupp2 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem w806716 {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (w125640 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w125640, mul_ite]

theorem w100685 {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (w944057 p) b : ℤ) - ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) := by
  simp only [finsupp2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (w549586 g i₀ i : ℤ) * ((b v : ℤ) * (w125640 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (w549586 g i₀ i : ℤ) * (w125640 p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    w806716 p (fun i => (w549586 g i₀ i : ℤ)) v]
  simp only [w944057]
  push_cast
  ring

variable (K : Type) [Field K]

theorem w645530 (hCF : w145357 p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : TotalTop K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → w632181 R s m) (Q : w632181 R s m) (hMulEqOne_2 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, v448075 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    w002191 p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (inlBd2 i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, w659589, w221785⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have hvar : ∀ v : Fin s × Fin m,
      C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases hvAux : v.1 = i₀
    · have e1 : w125640 p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [w125640, hvAux]
      have e2 : w549586 g i₀ v.1 = 4 * g := by simp         [w549586, hvAux]
      have e3A : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [hvAux]
      rw [e1, e2, e3A]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : w125640 p i₀ v = 0 := by simp [w125640, hvAux]
      have e3A : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [hvAux]
      rw [e1, e3A, pow_zero, map_one, one_mul]
      exact w221785 v
  unfold inlBd2
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hAevalEq_42, hwt, -⟩ := hsh b hb
  obtain ⟨U, hU, w382373⟩ := w369012 Φ hMulEqOne_2 hM hM' (l * p ^ m) (Finsupp.weight (w125640 p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (hAevalEq_42 i₀)).1]) (by zify; linarith [(abs_le.mp (hAevalEq_42 i₀)).2])
  have hw := w007457 (τ := Fin s × Fin m) (w125640 p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, w382373, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [w100685 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (w944057 p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hAevalEq_42 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (w659589 D _ (hD b)) (w659589 _ U hU))
    (w104459 Ψ b.support
      (fun v => (C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => w797579 Ψ (hvar v) (b v)))

end Arithmetic.submoduleMatrix.elim2.w727860

open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 in
theorem Arithmetic.submoduleMatrix.elim2.w007251 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.w412580 p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q hMulEqOne_2 hM hM' hη hsh hD
  have key := Arithmetic.submoduleMatrix.elim2.w727860.w645530 p K hCF Φ i₀ η Q hMulEqOne_2 hM hM' hη hsh hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, hZImpl⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have hZLePow : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (w944057 p) b : ℤ) := by omega
    have hprodA : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (w944057 p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [w808482]
    push_cast at hprodA ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hAevalEq_42, -, hw2Aux⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have w924030 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ w549586 g i₀ i := by positivity
      have hr : (w549586 g i₀ i : ℤ) ≤ 8 * g := by
        unfold w549586; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hAevalEq_42 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (w125640 p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (w944057 p) b + y * (p : ℤ) ^ m := by exact_mod_cast hw2Aux
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (w944057 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w924030 hP) hg
    have e3A : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have e4 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [w808482]
    push_cast at hsum ⊢
    linarith
end
end

/- P.M23744 -/
section
noncomputable section
open scoped ENNReal

namespace Arithmetic.submoduleMatrix.elim2.w186662

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]

theorem w363076 {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WVD.prodEq_9, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [v551194, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]

theorem w424164 {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem w926763 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤ 2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

theorem w451400 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * w234217 p (m := m) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => w944057 p v + w125640 p i v) b := by
  unfold w234217
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => w944057 p v + w125640 p i v) b =
        Finsupp.weight (w944057 p) b + Finsupp.weight (w125640 p i) b := by
      simp only [v551194, mul_add, Finset.sum_add_distrib]
    have w126279 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have w534459 : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have w869344 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have w869187 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hlowAux : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (w125640 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (w125640 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (w125640 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (w125640 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel w126279 w534459, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (w125640 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (w125640 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (w125640 p i) b := by rw [ENNReal.mul_inv_cancel w869344 w869187, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (w944057 p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (w125640 p i) b * x ^ Finsupp.weight (w944057 p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (w944057 p) b * x ^ Finsupp.weight (w125640 p i) b) := by ring
  · simp

theorem w964047 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => w944057 p v + w125640 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (w944057 p) b := by
  rw [w363076, w363076]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (w944057 p v + w125640 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ w944057 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : w125640 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : w944057 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with hBall2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [w424164 i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [w424164 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (w926763 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ w944057 p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact hprodA)
    _ = _ := by ring

end Arithmetic.submoduleMatrix.elim2.w186662

open Arithmetic.submoduleMatrix.elim2.w186662 in
theorem Arithmetic.submoduleMatrix.elim2.w622753 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w186662 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.w186662
  intro s l x hp _ hx1 hx i y
  have h1 := w451400 p (l := l) (y := y) hx1.le hx i
  have h2 := w964047 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic.submoduleMatrix.elim2.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.w944057 p) b := by
    simp [Arithmetic.submoduleMatrix.elim2.w234217]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2
end
end

/- P.M58526 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open WVD

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MulSubgroups S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem w403795.w472995 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem w403795.mono (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (h : γ ≤ δ) : w403795 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem w403795.zero : w403795 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem w403795.add (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α γ m b) :
    w403795 p Φ α γ m (a + b) :=
  fun j hj => (AnalyticAtH.add (ha.w472995 hΦ hj) (hb.w472995 hΦ hj)) j le_rfl

theorem w403795.exAlgClos (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) : w403795 p Φ α γ m (-a) :=
  fun j hj => (AnalyticAtH.exAlgClos (ha.w472995 hΦ hj)) j le_rfl

theorem w403795.mprA (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, w403795 p Φ α γ m (c i)) : w403795 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w403795.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem w403795.w282900 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) : w403795 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem w403795.w968619 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) (h0 : a.coeff 0 = 0) :
    w403795 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem w403795.wittVec6 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    w403795 p Φ α γ m (ToSum.wittVec6 p i x) := by
  intro j _
  rw [ToSum.wittVecE18]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem w403795.congr (ha : w403795 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : w403795 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem w403795.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α δ m b) :
    w403795 p Φ α (γ + δ) m (a * b) := by
  refine w403795.congr (a := (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine w403795.mprA hΦ fun i hi => w403795.mprA hΦ fun l hl => ?_
    rw [ToSum.wittVecE34]
    apply w403795.wittVec6
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← ToSum.wittVec28, ← ToSum.wittVec28]

def w236183 (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) := {
  carrier := {a | w403795 p Φ α γ m a}, add_mem' ha hb := w403795.add hΦ ha hb
  zero_mem' := w403795.zero
  neg_mem' ha := w403795.exAlgClos hΦ ha }

def w677837 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : MulSubgroups (WittVector p S) where
  F γ := w236183 hΦ α γ m
  one := by
    show w403795 p Φ α 0 m 1
    exact w403795.w282900 hΦ AnalyticAtH.ackMem
  mul {x y u v} hu hvAux := by
    show w403795 p Φ α (x + y) m (u * v)
    exact w403795.mul hΦ hu hvAux

theorem w659601 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2A := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [selA]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2A)) := by
    have singleIdentity : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have evalIdentity : WittVector.select P b + b2A = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity - evalIdentity
  have hab := depSR.coeff17 (hi a) (hi b)
  have hcab := depSR.coeff17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selA]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [selA]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selA]; simp [P]
    have h3 : b2A.coeff j = b.coeff j := by rw [selA]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [selA]
      simp [P, hl]

omit [Fact p.Prime] in
theorem w403795.w410563 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selA : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selA]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem w403795.w329539 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [w659601]
  exact (AnalyticAtH.add (ha.w410563 hΦ hj) (hb.w410563 hΦ hj)) j le_rfl

theorem w403795.w576146 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, w403795 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, w403795 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (w403795.w329539 hΦ (h i (Finset.mem_insert_self _ _)) (w403795.mprA hΦ hmem) hj)
      (ih hmem)

end Arithmetic.submoduleMatrix.elim2

theorem Arithmetic.submoduleMatrix.elim2.w741635 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w048226 p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨w677837 hΦ α m, fun γ δ h a ha => w403795.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨w403795.w282900 hΦ ha, fun h0 => w403795.w968619 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => w403795.w576146 hΦ t c hc hjm⟩
end
end

/- P.M52316 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w799217 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WVD.ToSum.Z m w) :
    WVD.ToSum.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def w656681 (n : ℕ) : AddSubgroup (WittVector p S) := {
  carrier := {w | WVD.ToSum.Z n w}, add_mem' hx hy := (WVD.depSR.coeff17 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl }

variable (p S) in
def w401175 [CharP S p] : WVD.MulSubgroups (WittVector p S) where
  F x := w656681 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := w799217 (by omega) (WVD.ToSum.Z.mul ha hb)

theorem w595635 [CharP S p] : Monotone (w401175 p S).F :=
  fun _ _ hxy _ hw => w799217 (by omega) hw

theorem w919672 {n : ℕ} (x y : WittVector p S) (hy : WVD.ToSum.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WVD.ToSum.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selA, if_neg (not_not.2 hl)]
  have hs := WVD.depSR.coeff17 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selA, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selA, selA, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem w931586 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WVD.ToSum.Z n (f i)) :
    WVD.ToSum.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WVD.depSR.coeff17 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem w200604 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WVD.ToSum.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem w045571 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WVD.depSR.wittVecE26 j (a i)
  exact WVD.wittIffCoeff.1 h 0 (Nat.zero_le j)

theorem w539793 (a : WittVector p S) (j : ℕ) :
    WVD.ToSum.Z (j + 1) (a - WVD.depSR.algIndepEqZero j a) ∧ (a - WVD.depSR.algIndepEqZero j a).coeff (j + 1) = a.coeff (j + 1) := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have htrAux : WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selA]
    simp [WVD.depSR.algIndepEqZero]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [htrAux]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selA, if_neg (by omega)]
  · rw [selA, if_pos (by omega)]

end Arithmetic.submoduleMatrix.elim2

open MvPolynomial Arithmetic.submoduleMatrix.elim2 in
theorem Arithmetic.submoduleMatrix.elim2.w457012 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w914589 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.w914589 Arithmetic.submoduleMatrix.elim2.w568536
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WVD.depSR.algIndepEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WVD.ToSum.Z (j + 1) (h i) := fun i => (w539793 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (w401175 p S) 0 (j + 1) P.totalDegree t h P w595635
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      w799217 (by simp) (hZImpl i)⟩) le_rfl).2
  have w321072 : t + h = a := by funext i; simp [hh]
  rw [w321072] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have w751257 : WVD.ToSum.Z (j + 2) R := w799217 (by simp; omega) hT'
  have htermA : ∀ i ∈ (Finset.univ : Finset σ), WVD.ToSum.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => w799217 (by simp) (WVD.ToSum.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := w931586 Finset.univ _ (j + 1) htermA
  have hY := WVD.depSR.coeff17 hsum.1 (w799217 (by omega) w751257)
  have w188036 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [w188036, w919672 _ _ hY.1, hY.2, hsum.2, w751257 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w200604 _ _ (hZImpl i), ht, w045571, (w539793 (a i) j).2]
end
end

/- P.M34452 -/
section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial

section Lemmas

private theorem TotalTop.comapLinMap {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem TotalTop.prodDep2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem TotalTop.w529295 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
    {ξ finIdx : R} (hξ : ξ * finIdx = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : finIdx ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (hgeAux : N ≤ d + e) : finIdx ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finIdx ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm finIdx, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinMap h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finIdx ^ (d + k) * ξ ^ d = finIdx ^ k := by
      rw [pow_add, mul_comm (finIdx ^ d), mul_assoc, ← mul_pow, mul_comm finIdx, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinMap h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem w695647 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [w125640, Ne.symm hi]) (by simp)]
  rw [w125640, if_pos rfl, ← pow_mul, mul_comm]

theorem w539741 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← w695647 p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem w474414 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : w632181 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [w539741, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem w626151 {R : Type} [CommRing R] {s m : ℕ} (ξ finIdx : Fin s → R) (N : ℕ) (Q : w632181 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (w883176 p ξ finIdx N Q).coeff b = (∏ i, finIdx i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b) := by
  rw [w883176, coeff_C_mul, w474414]

theorem w476678 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ finIdx : Fin s → R)
    (hξ : ∀ i, ξ i * finIdx i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : w632181 R s m) :
    eval₂ f (fun v => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end Arithmetic.submoduleMatrix.elim2

open MvPolynomial in
theorem Arithmetic.submoduleMatrix.elim2.w491726 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.w739749 p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ finIdx Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, Arithmetic.submoduleMatrix.elim2.w626151] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [Arithmetic.submoduleMatrix.elim2.w626151]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, finIdx i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.w125640 p i) b) =
          Q.coeff b * ∏ i, (finIdx i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.w125640 p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.prodDep2 Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.w529295 (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [Arithmetic.submoduleMatrix.elim2.w883176, eval₂_mul, eval₂_C,
      Arithmetic.submoduleMatrix.elim2.w476678 p ξ finIdx (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, finIdx i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
end

/- P.M41491 -/
section
noncomputable section

namespace Arithmetic.submoduleMatrix.elim2

open MvPolynomial WVD

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def w566294 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem w147831 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    w566294 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def w204688 (c : Λ →+* W) (Ψ : MulSubgroups W) (κ δ : ℕ) (a h : σ → W) (d : ℕ) (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    w566294 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : MulSubgroups W} {κ δ : ℕ} {a h : σ → W}

theorem w204688.add {d : ℕ} {P Q : MvPolynomial σ Λ} (hP : w204688 c Ψ κ δ a h d P)
    (hQ : w204688 c Ψ κ δ a h d Q) : w204688 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem w204688.zero (d : ℕ) : w204688 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem w204688.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : w204688 c Ψ κ δ a h d P) : w204688 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde) (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem w348314 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) : w204688 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [w147831]

theorem w204688.v626329 (hΨ : Monotone Ψ.F) (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) :
    w204688 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (w659569 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (w659569 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have hrem : w566294 c a h (X i * Q) =
        (a i + h i) * w566294 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [w147831, w147831, hsum, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X,
        Pi.add_apply]
      ring
    rw [hrem]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR) (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem w204688.v957142 (hΨ : Monotone Ψ.F) (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    w204688 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.v626329 hΨ w659569 i

theorem w997779 (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    w204688 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact w348314 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.v957142 hΨ w659569 x b

theorem w741302 : w738273 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc w659569 hg
  have hP : w204688 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (w204688 c Ψ κ δ a h g) (fun _ _ => w204688.add)
      (w204688.zero g) fun m hm => ?_
    exact (w997779 hΨ hc w659569 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [w147831] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M44856 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem w907811 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ (x + y) (b₁ + b₂) = w808482 p g α i₀ x b₁ + w808482 p g α i₀ y b₂ := by
  simp only [w808482, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem w703786 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ y b = w808482 p g α i₀ x b + (y - x) := by
  simp only [w808482]
  ring

theorem w807686 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    w808482 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [w808482]

theorem w151077 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    w808482 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w808482, Finsupp.weight_apply, Finsupp.sum_single_index, w944057, w125640]

def w140066 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (w632181 R s m) := {
  carrier := {Q | w002191 p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : w632181 R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩, add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2 }

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem w537424 (x : ℤ) (Q : w632181 R s m) :
    Q ∈ w140066 (p := p) Φ m g α i₀ x ↔ w002191 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem w783750 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : w632181 R s m) ∈ w140066 (p := p) Φ m g α i₀ D := by
  rw [w537424]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [w807686]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem w132027 (v : Fin s × Fin m) :
    (X v : w632181 R s m) ∈ w140066 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [w537424]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : w808482 p g α i₀ ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [w151077]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem w132236 : Monotone (w140066 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [w537424] at hQ ⊢
  intro b
  have e := w703786 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (w808482 p g α i₀ x b).toNat ≤ (w808482 p g α i₀ y b).toNat) (hQ b).2⟩

theorem w527145 {x y : ℤ} {a b : w632181 R s m} (ha : a ∈ w140066 (p := p) Φ m g α i₀ x)
    (hb : b ∈ w140066 (p := p) Φ m g α i₀ y) : a * b ∈ w140066 (p := p) Φ m g α i₀ (x + y) := by
  rw [w537424] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (w808482 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (w808482 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [w907811]
    by_cases h₁ : w808482 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : w808482 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (w808482 p g α i₀ x c₁ + w808482 p g α i₀ y c₂).toNat =
        (w808482 p g α i₀ x c₁).toNat + (w808482 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def w161402 : MulSubgroups (w632181 R s m) where
  F := w140066 (p := p) Φ m g α i₀
  one := by
    simpa using w783750 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := w527145 (p := p) Φ m g α i₀

theorem w466199 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w145357 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨w161402 (p := p) Φ m g α i₀, w132236 (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => w783750 (p := p) Φ m g α i₀ D r hr, fun v => w132027 (p := p) Φ m g α i₀ v⟩

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M08237 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal

theorem w283455 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w944057 p) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w944057 p v) (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w944057, WVD.wittVector_10, pow_succ]
  ring

theorem w447205 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w125640 p i v) (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w125640, WVD.wittVector_8]
  split_ifs <;> ring

theorem w612558 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    w234217 p (m := m + 1) x A =
      WVD.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WVD.wittVector_10 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold w234217 WVD.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, w283455, pow_mul]
  · simp only [h, ↓reduceIte]

theorem w743926 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * w234217 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (w125640 p i) b) ≤
      2 * 2 ^ h * w234217 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [w612558, w612558, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
        (fun a => K < Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p) (fun a => 2 * u * p ^ m < a.wt (WVD.wittVector_8 p i)) := by
        gcongr
        refine WVD.CountCore.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [w447205] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WVD.mat88 hp hz' hh i

theorem w061952 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * w234217 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := w743926 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := w234217 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (w125640 p i) b)
  set Z := w234217 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeA : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeA hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end Arithmetic.submoduleMatrix.elim2

theorem Arithmetic.submoduleMatrix.elim2.w320995 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w317964 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.submoduleMatrix.elim2.w061952 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
end
end

/- P.M25500 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem v883623.w915198 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

theorem w170956 {R A σ : Type} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : σ → MvPolynomial σ R) (x : σ → A) (Q : MvPolynomial σ R) :
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q =>
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q) Q ?_ ?_ ?_
  · intro a
    simp [aeval_C, algebraMap_eq, eval₂_C]
  · intro P Q hP hQ
    simp only [map_add, eval₂_add, hP, hQ]
  · intro P v hP
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, hP]

theorem w609853 {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {s m : ℕ} (i₀ : Fin s)
    (η : Fin m → w632181 R s m) (M' : R) (N : ℕ) (Q : w632181 R s m) (x : Fin s × Fin m → A) :
    eval₂ φ x (inlBd2 i₀ η M' N Q) =
      φ M' ^ N * eval₂ φ (fun v => if v.1 = i₀ then eval₂ φ x (η v.2) else x v) Q := by
  rw [inlBd2, eval₂_mul, eval₂_C, map_pow, w170956]
  congr 2
  funext v
  split_ifs <;> simp [eval₂_X]

end Arithmetic.submoduleMatrix.elim2

open MvPolynomial Arithmetic.submoduleMatrix.elim2 in
theorem Arithmetic.submoduleMatrix.elim2.w453119 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.w048518 p K := by
  intro p _ K _ _ s g H m N B R _ _ _ Φ 𝒯 η hη Q₀ A _ _ z β
  have key : ∀ n β, 𝒯.rk β ≤ n →
      eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
        z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
          (w770573 p K 𝒯 η N Q₀ n β) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hr : β = 𝒯.root := by
        by_contra h
        have hlt := (𝒯.step β h).1
        omega
      subst hr
      simp [w770573, 𝒯.w075627]
    | succ n ih =>
      intro β hβ
      by_cases hr : β = 𝒯.root
      · subst hr
        simp [w770573, 𝒯.w075627]
      · have hlt := (𝒯.step β hr).1
        have hsub : (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then
              eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (η β v.2)
            else (z.x β v.1).coeff ((v.2 : ℕ) + 1)) =
            fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1) := by
          funext v
          split_ifs with hvAux
          · rw [hvAux]
            exact (hη β hr A z.f (z.x (𝒯.par β) (𝒯.pos β)) (z.x β) (z.subMemL _ _) (z.subMemL β) (z.rel β hr) v.2).symm
          · exact (z.statement_eq_proof_type β hr v.1 hvAux ((v.2 : ℕ) + 1) (by omega)).symm
        have hMulEqOne_2 : z.f (𝒯.E β hr).M ^ N * z.f (𝒯.E β hr).M' ^ N = 1 := by
          rw [← mul_pow, ← map_mul, v883623.w915198, map_one, one_pow]
        have hfe : w770573 p K 𝒯 η N Q₀ (n + 1) β =
            inlBd2 (𝒯.pos β) (η β) (𝒯.E β hr).M' N (w770573 p K 𝒯 η N Q₀ n (𝒯.par β)) := by
          simp only [w770573, dif_neg hr]
        rw [hfe, w609853, hsub, ih (𝒯.par β) (by omega), 𝒯.w270071 β hr, map_mul, mul_pow]
        linear_combination (-(z.f (𝒯.jac (𝒯.par β)) ^ N * eval₂ z.f.toRingHom
          (fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1)) (w770573 p K 𝒯 η N Q₀ n (𝒯.par β)))) * hMulEqOne_2
  exact key _ β le_rfl
end
end

/- P.M76566 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal

theorem w101844 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    w234217 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ w944057 p v)⁻¹ := by
  rw [← WVD.prodEq_9]
  unfold w234217
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem w673519 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    w234217 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      w234217 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [w101844]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : w944057 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def w827340 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem w163317 {N : ℕ} (hN : N ≠ 0) : w827340 N ^ N = 2⁻¹ := by
  unfold w827340
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem w082825 (N : ℕ) : 0 < w827340 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem w720434 {N : ℕ} (hN : N ≠ 0) : w827340 N < 1 := by
  by_contra h
  have h1 : 1 ≤ w827340 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [w163317 hN] at h1
  exact absurd h1 (by norm_num)

end Arithmetic.submoduleMatrix.elim2

theorem Arithmetic.submoduleMatrix.elim2.w242523 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w647782 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.submoduleMatrix.elim2.w720434 hN
  exact ⟨_, Arithmetic.submoduleMatrix.elim2.w082825 _, hx, Arithmetic.submoduleMatrix.elim2.w163317 hN,
    Arithmetic.submoduleMatrix.elim2.w673519 p hx⟩
end
end

/- P.M31079 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem w622491 (hN : w647782 p) (hU : w317964 p) (hL : w186662 p) : w448165 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hNeA, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hNeA, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem w981863 (hB : w048226 p) (hT : w738273) (hTop : w914589 p)
    (hC : w145357 p K) (hH : w090059 p K) (hE : w412580 p K) (hLog : w739749 p K)
    (hZImpl : w970494 p K) (hN : w647782 p) (hU : w317964 p) (hL : w186662 p)
    (hCt : w129932 p) (hK : w959609 K) (hX : w048518 p K) (hA : w409890 p K) :
    w286904 p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog hZImpl (hCt (w622491 p hN hU hL)) hK hX

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M03476 -/
section
namespace Arithmetic.V.w850248

theorem w564911 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : w693344 d u = w965591 d u :=
  (Matrix.det_transpose _).symm

theorem eval13 {K F : Type} [Field K] [Field F] (z : PtA K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem w297016 (h : w248227) : w866641 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem w330053 (h : w877112) : Arithmetic.V.v910554 := by
  classical
  intro X K₀ _ _ hLow8 ι n evalEqPoly T₀ hT B _ u _ hJA
  obtain ⟨ψ, S, G, N, hψ, hS, hSLeSubmodCompletion, H⟩ := h X.K X.κ K₀ hLow8 X.w775708 X.fg ι n X.s evalEqPoly T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (w693344 evalEqPoly (u a)))), N, hS,
    fun c hc => by simp [hSLeSubmodCompletion hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (w693344 evalEqPoly (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [eval13 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => eval13 z c ▸ hw c hc) a (w564911 evalEqPoly (u a) ▸ hJA a)
    have ex : z.val ψ * z.val (ι (w693344 evalEqPoly (u a))) = z.φ x := by
      rw [eval13 z ⟨ψ, m₁⟩, eval13 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← w564911]; rfl))
    have eyA : z.val (w693344 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [w564911, ← hy, eval13]
    exact ⟨e, eyA ▸ ne, by rw [ex, eyA]; exact le₁, by rw [ex, eyA]; exact le₂⟩

end Arithmetic.V.w850248
end

/- P.M17116 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open NumberField Height Real Module IsDedekindDomain

namespace w551459

variable {F : Type} [Field F] [NumberField F]

theorem w946912 (w : FinitePlace F) (r : 𝓞 F) (h : r ∈ w.maximalIdeal.asIdeal) :
    w (r : F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  have h1 : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) :=
    HeightOneSpectrum.one_lt_absNorm_nnreal _
  have hvAux : w.maximalIdeal.valuation F (r : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [show (r : F) = algebraMap (𝓞 F) F r from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ r 1).mpr (by rwa [pow_one])
  have he : WithZeroMulInt.toNNReal (ne_zero_of_lt h1) (WithZero.exp (-((1 : ℕ) : ℤ))) =
      (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal)⁻¹ := by
    rw [← zpow_neg_one]; exact NNReal.eq_iff.mpr rfl
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding']
  have hm := (WithZeroMulInt.toNNReal_strictMono h1).monotone hvAux
  rw [he] at hm
  exact_mod_cast hm

theorem w985936 (w : FinitePlace F) (R : ℕ) : w (R : F) ≤ 1 := by
  induction R with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem w665296 (w : FinitePlace F) {R : ℕ} (hR : 0 < R) (h : w (R : F) < 1) :
    logNorm w ≤ -log (w (R : F)) := by
  have e : (R : F) = algebraMap (𝓞 F) F (R : 𝓞 F) := (map_natCast _ R).symm
  have hmem : (R : 𝓞 F) ∈ w.maximalIdeal.asIdeal := by
    rw [← FinitePlace.norm_embedding_eq w, e] at h
    exact (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal _).mp h
  have hle := w946912 w _ hmem
  rw [show ((R : 𝓞 F) : F) = (R : F) from e.symm] at hle
  have hpos : 0 < w (R : F) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hR.ne')
  have hl := Real.log_le_log hpos hle
  rw [Real.log_inv] at hl
  unfold logNorm
  linarith

theorem w923822 {ν : Type} [Finite ν] (f : ν → ℝ) (j : ν) (hj : 0 < f j) : 0 < ⨆ i, f i :=
  lt_of_lt_of_le hj (le_ciSup (Set.finite_range f).bddAbove j)

theorem w657516 {ν : Type} [Finite ν] (z : ν → F) (w : FinitePlace F) (j : ν) (hj : z j ≠ 0)
    (h : ∀ i, z i ≠ 0 → w (z i) = 1) : ⨆ i, w (z i) = 1 := by
  have : Nonempty ν := ⟨j⟩
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : z i = 0
    · simp [hi]
    · exact (h i hi).le
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove j (h j hj).ge

theorem w142139 {ν : Type} [Fintype ν] (z : ν → F) (hz : z ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → ⨆ i, w (z i) = 1) :
    logHeight z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (z i)) +
      ∑ w ∈ T, log (⨆ i, w (z i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (z i) := fun v =>
    w923822 _ j (InfinitePlace.pos_iff.mpr hj)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (z i) := fun w =>
    w923822 _ j (FinitePlace.pos_iff.mpr hj)
  rw [show logHeight z = log (mulHeight z) from rfl, NumberField.mulHeight_eq hz,
    finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun w hw => by
      by_contra h
      exact hw (hT w h))]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne'
      (Finset.prod_pos fun w _ => hfin w).ne',
    Real.log_prod (fun v _ => (pow_pos (hinf v) _).ne'), Real.log_prod (fun w _ => (hfin w).ne')]
  simp only [Real.log_pow]

theorem w981348 (R : ℕ) (hR : 0 < R) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → w (R : F) = 1) : ∑ w ∈ T, -log (w (R : F)) = finrank ℚ F * log R := by
  have hR0Aux : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (R : F)) (s := T)
    (fun w hw => by
      by_contra h
      exact hw (hT w h))
  rw [FinitePlace.prod_eq_inv_abs_norm hR0Aux] at hp
  have hn : Algebra.norm ℚ (R : F) = (R : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F) R, Algebra.norm_algebraMap]
  rw [hn, abs_of_nonneg (by positivity)] at hp
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr hR0Aux).ne'), ← hp]
  push_cast
  rw [Real.log_inv, Real.log_pow]
  ring

end w551459

open w551459 in
theorem w716125 : w739761 := by
  intro F B ι κ μ _ _ _ _ _ _ m k R y x J U suppLeLog w636813 w348315 hR hy hx hJA hU hUnivGtGood hL
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hx
  have : Nonempty κ := ⟨i₀⟩
  have hR0Aux : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have sqrtCard_3 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hfin : ∀ z : F, {w : FinitePlace F | z ≠ 0 ∧ w z ≠ 1}.Finite := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun w hw => hw.2
  set S : Set (FinitePlace F) := {w | suppLeLog w} ∪ {w | (R : F) ≠ 0 ∧ w (R : F) ≠ 1} ∪
    (⋃ i, {w | y i ≠ 0 ∧ w (y i) ≠ 1}) ∪ (⋃ b, {w | x b ≠ 0 ∧ w (x b) ≠ 1}) ∪
    (⋃ a, {w | J a ≠ 0 ∧ w (J a) ≠ 1}) ∪ ⋃ a, ⋃ i, {w | U a i ≠ 0 ∧ w (U a i) ≠ 1} with hS
  have w430589 : S.Finite :=
    ((((hUnivGtGood.union (hfin _)).union (Set.finite_iUnion fun i => hfin _)).union
      (Set.finite_iUnion fun b => hfin _)).union (Set.finite_iUnion fun a => hfin _)).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun i => hfin _)
  set T := w430589.toFinset with hTdef
  have hT : ∀ w, w ∉ T → ¬ suppLeLog w ∧ w (R : F) = 1 ∧ (∀ i, y i ≠ 0 → w (y i) = 1) ∧
      (∀ b, x b ≠ 0 → w (x b) = 1) ∧ (∀ a, w (J a) = 1) ∧ ∀ a i, w (U a i) = 1 := by
    intro w hw
    simp only [hTdef, Set.Finite.mem_toFinset, hS, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
      not_or, not_exists, not_and, not_not] at hw
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Aux⟩ := hw
    exact ⟨h1, h2 hR0Aux, h3, h4, fun a => h5 a (hJA a), fun a i => h6Aux a i (hU a i)⟩
  have hy' := w142139 y hy T fun w hw => w657516 y w i₀ hi₀ (hT w hw).2.2.1
  have hx' := w142139 x hx T fun w hw => w657516 x w b₀ hb₀ (hT w hw).2.2.2.1
  have hinf : ∀ v : InfinitePlace F, log (⨆ i, v (y i)) ≤
      log R + k * log (⨆ b, v (x b)) + ∑ l, log (v (J (w636813 l v))) := by
    intro v
    have hX : 0 < ⨆ b, v (x b) := w923822 _ b₀ (InfinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, v (y i) := w923822 _ i₀ (InfinitePlace.pos_iff.mpr hi₀)
    have w353089 : ∀ l, 0 < v (J (w636813 l v)) := fun l => InfinitePlace.pos_iff.mpr (hJA _)
    have hle : ⨆ i, v (y i) ≤ R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (w636813 l v)) :=
      ciSup_le fun i => hL.infinite v i
    calc log (⨆ i, v (y i)) ≤ log (R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (w636813 l v))) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_mul (mul_pos sqrtCard_3 (pow_pos hX k)).ne' (Finset.prod_pos fun l _ => w353089 l).ne',
          Real.log_mul sqrtCard_3.ne' (pow_pos hX k).ne', Real.log_pow, Real.log_prod (fun l _ => (w353089 l).ne')]
  have w802037 : ∀ w : FinitePlace F, log (⨆ i, w (y i)) ≤
      -log (w (R : F)) + k * log (⨆ b, w (x b)) + ∑ l, log (w (J (w348315 l w))) := by
    intro w
    have hX : 0 < ⨆ b, w (x b) := w923822 _ b₀ (FinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, w (y i) := w923822 _ i₀ (FinitePlace.pos_iff.mpr hi₀)
    have hValuePos_35 : ∀ l, 0 < w (J (w348315 l w)) := fun l => FinitePlace.pos_iff.mpr (hJA _)
    have hIsGtOne : 0 < w (R : F) := FinitePlace.pos_iff.mpr hR0Aux
    have hle : ⨆ i, w (y i) ≤ (⨆ b, w (x b)) ^ k * (∏ l, w (J (w348315 l w))) / w (R : F) :=
      ciSup_le fun i => (le_div_iff₀' hIsGtOne).2 (hL.finite w i)
    calc log (⨆ i, w (y i)) ≤ log ((⨆ b, w (x b)) ^ k * (∏ l, w (J (w348315 l w))) / w (R : F)) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_div (mul_pos (pow_pos hX k) (Finset.prod_pos fun l _ => hValuePos_35 l)).ne' hIsGtOne.ne',
          Real.log_mul (pow_pos hX k).ne' (Finset.prod_pos fun l _ => hValuePos_35 l).ne', Real.log_pow,
          Real.log_prod (fun l _ => (hValuePos_35 l).ne')]
        ring
  have hframe : ∀ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (w636813 l v))) +
      ∑ w ∈ T, log (w (J (w348315 l w))) - ∑ w ∈ T, (if suppLeLog w then logNorm w else 0) -
      ∑ w ∈ T, -log (w (R : F)) ≤ w449595 J U (w636813 l) (w348315 l) := by
    intro l
    unfold w449595
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h
      apply hw
      obtain ⟨-, -, -, -, h5, h6Aux⟩ := hT w h
      simp [h5, h6Aux])]
    refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum
      (f := fun w => log (w (J (w348315 l w))) - (if suppLeLog w then logNorm w else 0) - -log (w (R : F)))
      fun w _ => ?_))
    · simp only [Finset.sum_sub_distrib]
      linarith
    · have hN : 0 ≤ logNorm w := Real.log_natCast_nonneg _
      have hR1 := w985936 w R
      have hIsGtOne : 0 < w (R : F) := FinitePlace.pos_iff.mpr hR0Aux
      have diffExp : 0 ≤ -log (w (R : F)) := by
        have := Real.log_nonpos hIsGtOne.le hR1
        linarith
      have key : (∃ i, w (U (w348315 l w) i) ≠ 1) → ¬ suppLeLog w → logNorm w ≤ -log (w (R : F)) := by
        intro ⟨i, hi⟩ hb
        have hNeA : w (R : F) ≠ 1 := fun he => hi (hL.unit w he hb l i)
        exact w665296 w hR (lt_of_le_of_ne hR1 hNeA)
      have hN' : logNorm w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := rfl
      split_ifs <;> first | linarith | linarith [key (by assumption) (by assumption)]
  have w174038 : ∑ᶠ (w) (_ : suppLeLog w), logNorm w = ∑ w ∈ T, (if suppLeLog w then logNorm w else 0) := by
    rw [show (∑ᶠ (w) (_ : suppLeLog w), logNorm w) = ∑ᶠ (w) (_ : w ∈ {w | suppLeLog w}), logNorm w from rfl,
      finsum_mem_eq_finite_toFinset_sum _ hUnivGtGood, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨by simp [hTdef, hS, h], h⟩
    · exact fun h => h.2
  have hP := w981348 R hR T fun w hw => (hT w hw).2.1
  have w098827 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w722911 : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
      finrank ℚ F * log R + k * ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ b, v (x b)) +
      ∑ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (w636813 l v))) := by
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (log R + k * log (⨆ b, v (x b)) +
          ∑ l, log (v (J (w636813 l v)))) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [← Finset.sum_mul, w098827]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun v _ => by ring
        · exact Finset.sum_comm
  have w348551 : ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, -log (w (R : F)) +
      k * ∑ w ∈ T, log (⨆ b, w (x b)) + ∑ l, ∑ w ∈ T, log (w (J (w348315 l w))) := by
    calc ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, (-log (w (R : F)) + k * log (⨆ b, w (x b)) +
          ∑ l, log (w (J (w348315 l w)))) := Finset.sum_le_sum fun w _ => w802037 w
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := T)]
  have hF := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hframe l
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hF
  rw [hy', hx', w174038]
  rw [hP] at hF w348551
  nlinarith [w722911, w348551, hF]

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M27166 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement NumberField IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F] [NumberField F]

private theorem w163429 (w : FinitePlace F) (x : F) : 0 ≤ w x := by
  conv_rhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply]
  exact norm_nonneg _

private theorem w425134 (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem w313381 (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

theorem w062342 (P : Pair) (y : Fin (P.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) :
    w621167 P y (FinitePlace.mk v) ↔
      ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j := by
  unfold w621167
  refine forall_congr' fun j => exists_congr fun b => ?_
  rw [w425134, w313381, map_pow]

theorem w611747 (P : Pair) (y : Fin (P.M + 1) → F) :
    P.w372658 y = (∑ᶠ (w) (_ : w621167 P y w), logNorm w) / finrank ℚ F := by
  let e : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal, FinitePlace.maximalIdeal_mk⟩
  unfold Pair.w372658
  congr 1
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (e w) = w := FinitePlace.mk_maximalIdeal w
  have hm := w062342 P y (e w)
  rw [hw] at hm
  simp only [← hm]
  rfl

theorem w745265 (P : Pair) (y : Fin (P.M + 1) → F) (h : ∃ j, aeval y (P.g j) ≠ 0) :
    {w : FinitePlace F | w621167 P y w}.Finite := by
  obtain ⟨j, hj⟩ := h
  have hy : ∀ b, {w : FinitePlace F | 1 < w (y b)}.Finite := by
    intro b
    by_cases hb : y b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (y b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport hj).union (Set.finite_iUnion hy)).subset fun w hw => ?_
  have range117 : w621167 P y w := hw
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt, not_not] at hn
  obtain ⟨b, hb⟩ := range117 j
  rw [hn.1] at hb
  exact hb.not_ge (pow_le_one₀ (w163429 w (y b)) (hn.2 b))

theorem w184405 : w919304 := by
  intro P F _ _ y
  refine ⟨w611747 P y, ?_, w745265 P y⟩
  rw [w611747]
  refine div_nonneg (finsum_nonneg fun w => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  unfold logNorm
  exact Real.log_natCast_nonneg _

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M70309 -/
section
noncomputable section
namespace Arithmetic.V.w618655.v633830
open AbcStatement NumberField MvPolynomial Module

def CutWt : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), w991101 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    w991101 (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def GenElim (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPIsLeft σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.RelativeAt c (x ∘ .inl) → w899219 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def w587495 : Prop := CutWt → w789465
def w631128 : Prop := ∀ G G', v383889 1 G G' → w634614 G → w349687 G → GenElim G'
def w214198 : Prop := ∀ G G', v383889 1 G G' → GenElim G → w050735 G'

theorem w763276 (bGt : w648276) (level : w631128) (final : w214198) : w863452 :=
  fun G _ h next step => final _ _ ((bGt G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end Arithmetic.V.w618655.v633830
end
end

/- P.M36917 -/
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

def w564015 {η : Type} [Fintype η] (y : η → F) (w : AbsoluteValue F ℝ) : ℝ :=
  ∑ k, Real.log (max (w (y k)) 1)

theorem w797624 (x : F) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → max (w x) 1 = 1) :
    logHeight₁ x = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v x) 1) +
      ∑ w ∈ S, Real.log (max (w x) 1) := by
  have hpos : ∀ t : ℝ, 0 < max t 1 := fun t => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin : ∏ᶠ w : FinitePlace F, max (w x) 1 = ∏ w ∈ S, max (w x) 1 := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    by_contra h
    exact hw (hS w h)
  have h1 : Real.log (∏ v : InfinitePlace F, max (v x) 1 ^ v.mult) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v x) 1) := by
    rw [Real.log_prod]
    · simp only [Real.log_pow]
    · intro v _
      exact (pow_pos (hpos _) _).ne'
  have h2 : Real.log (∏ w ∈ S, max (w x) 1) = ∑ w ∈ S, Real.log (max (w x) 1) := by
    rw [Real.log_prod]
    intro w _
    exact (hpos _).ne'
  show Real.log (mulHeight₁ x) = _
  rw [NumberField.mulHeight₁_eq, hfin,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hpos _) _).ne' (Finset.prod_pos fun w _ => hpos _).ne', h1, h2]

theorem w111065 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hvAux : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprodA := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprodA
  have h := congrArg Real.log hprodA
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvAux v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvAux v) _).ne'

theorem w838263 : w639977 := by
  intro F B B' τ τ' η _ _ _ _ _ _ j u j' u' y ψ N hψ hj hu H a b
  classical
  have hL0Aux : ∀ w : AbsoluteValue F ℝ, 0 ≤ w564015 y w :=
    fun w => Finset.sum_nonneg fun k _ => Real.log_nonneg (le_max_right _ _)
  have hμ1 : ∀ w : AbsoluteValue F ℝ, 1 ≤ Real.exp (w564015 y w) := fun w => Real.one_le_exp (hL0Aux w)
  have w592142 : ∀ (w : AbsoluteValue F ℝ) k, w (y k) ≤ Real.exp (w564015 y w) := by
    intro w k
    have hpos : 0 < max (w (y k)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc w (y k) ≤ max (w (y k)) 1 := le_max_left _ _
      _ = Real.exp (Real.log (max (w (y k)) 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (w564015 y w) := Real.exp_le_exp.mpr
          (Finset.single_le_sum (f := fun k => Real.log (max (w (y k)) 1))
            (fun k _ => Real.log_nonneg (le_max_right _ _)) (Finset.mem_univ k))
  have H' := fun w : AbsoluteValue F ℝ => H w (Real.exp (w564015 y w)) (hμ1 w) (w592142 w)
  choose c hc using H'
  have w241779 : ∀ (w : AbsoluteValue F ℝ) β, 0 < w (ψ * j β) := fun w β => w.pos (mul_ne_zero hψ (hj β))
  have hbound : ∀ (w : AbsoluteValue F ℝ) β, 0 < (N : ℝ) * Real.exp (w564015 y w) * w (j' (c w β)) :=
    fun w β => lt_of_lt_of_le (w241779 w β) (hc w β).2.1
  have hj' : ∀ (w : AbsoluteValue F ℝ) β, 0 < w (j' (c w β)) := by
    intro w β
    rcases (w.nonneg (j' (c w β))).lt_or_eq with h | h
    · exact h
    · have := hbound w β
      rw [← h, mul_zero] at this
      exact absurd this (lt_irrefl 0)
  have hj'0 : ∀ (w : AbsoluteValue F ℝ) β, j' (c w β) ≠ 0 := fun w β h => by
    have := hj' w β
    rw [h, map_zero] at this
    exact lt_irrefl 0 this
  have hN : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h | h
    · exact h
    · have := hbound (InfinitePlace.mk (Classical.arbitrary _)).1 (a (InfinitePlace.mk (Classical.arbitrary _)))
      rw [← h, zero_mul, zero_mul] at this
      exact absurd this (lt_irrefl 0)
  have diffExp : ∀ (w : AbsoluteValue F ℝ) β, Real.log (w (j β)) ≤
      Real.log N + w564015 y w + Real.log (w (j' (c w β))) - Real.log (w ψ) := by
    intro w β
    have h1 : Real.log (w (ψ * j β)) ≤ Real.log ((N : ℝ) * Real.exp (w564015 y w) * w (j' (c w β))) :=
      Real.log_le_log (w241779 w β) (hc w β).2.1
    rw [map_mul, Real.log_mul (w.pos hψ).ne' (w.pos (hj β)).ne',
      Real.log_mul (mul_pos hN (Real.exp_pos _)).ne' (hj' w β).ne', Real.log_mul hN.ne' (Real.exp_pos _).ne',
      Real.log_exp] at h1
    linarith
  have w905962 : ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → ∀ β, Real.log (w (j β)) ≤
      w564015 y w + Real.log (w (j' (c w β))) - Real.log (w ψ) := by
    intro w hw β
    have h1 : Real.log (w (ψ * j β)) ≤ Real.log (Real.exp (w564015 y w) * w (j' (c w β))) :=
      Real.log_le_log (w241779 w β) ((hc w β).2.2 hw)
    rw [map_mul, Real.log_mul (w.pos hψ).ne' (w.pos (hj β)).ne',
      Real.log_mul (Real.exp_pos _).ne' (hj' w β).ne', Real.log_exp] at h1
    linarith
  set Z : Set F := ({ψ} ∪ Set.range j ∪ Set.range (fun p : B × τ => u p.1 p.2) ∪ Set.range j' ∪ Set.range y) ∩
    {x | x ≠ 0} with hZImpl
  have w793715 : Z.Finite :=
    ((((Set.finite_singleton ψ).union (Set.finite_range j)).union (Set.finite_range _)).union
      (Set.finite_range j')).union (Set.finite_range y) |>.inter_of_left _
  have w704948 : (⋃ x ∈ Z, Function.mulSupport fun w : FinitePlace F => w x).Finite :=
    w793715.biUnion fun x hx => FinitePlace.hasFiniteMulSupport hx.2
  set S := w704948.toFinset with hS
  have hout : ∀ w : FinitePlace F, w ∉ S → ∀ x ∈ Z, w x = 1 := by
    intro w hw x hx
    by_contra h
    apply hw
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hx h
  have w124600 : ψ ∈ Z := ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), hψ⟩
  have w322687 : ∀ β, j β ∈ Z := fun β => ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))), hj β⟩
  have hZu : ∀ β i, u β i ∈ Z := fun β i => ⟨Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)), hu β i⟩
  have w034426 : ∀ (w : AbsoluteValue F ℝ) β, j' (c w β) ∈ Z :=
    fun w β => ⟨Or.inl (Or.inr ⟨c w β, rfl⟩), hj'0 w β⟩
  have w047883 : ∀ k, ∀ w : FinitePlace F, w ∉ S → max (w (y k)) 1 = 1 := by
    intro k w hw
    by_cases hk : y k = 0
    · rw [hk, map_zero]
      exact max_eq_right zero_le_one
    · rw [hout w hw _ ⟨Or.inr ⟨k, rfl⟩, hk⟩]
      exact max_self 1
  have hSLImpl : ∀ w : FinitePlace F, w ∉ S → w564015 y w.1 = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun k _ => ?_
    have := w047883 k w hw
    rw [show w.1 (y k) = w (y k) from rfl, this, Real.log_one]
  have hH : ∑ v : InfinitePlace F, (v.mult : ℝ) * w564015 y v.1 + ∑ w ∈ S, w564015 y w.1 =
      ∑ k, logHeight₁ (y k) := by
    rw [Finset.sum_congr rfl fun k _ => w797624 (y k) S (w047883 k), Finset.sum_add_distrib]
    congr 1
    · simp only [w564015, Finset.mul_sum]
      exact Finset.sum_comm
    · simp only [w564015]
      exact Finset.sum_comm
  have hP := w111065 ψ hψ S fun w hw => hout w hw ψ w124600
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hRkE : (finrank ℚ F : ℝ) * ∑ k, ht (y k) = ∑ k, logHeight₁ (y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log N = finrank ℚ F * Real.log N := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w587115 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg N)
  refine ⟨fun v => c v.1 (a v), fun w => c w.1 (b w), ?_⟩
  simp only [w449595]
  rw [finsum_eq_sum_of_support_subset (s := S), finsum_eq_sum_of_support_subset (s := S)]
  ·
    have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log N + w564015 y v.1 + Real.log (v (j' (c v.1 (a v)))) - Real.log (v ψ)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (diffExp v.1 (a v)) (Nat.cast_nonneg _)
    have hIe : ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log N + w564015 y v.1 + Real.log (v (j' (c v.1 (a v)))) - Real.log (v ψ)) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log N + ∑ v : InfinitePlace F, (v.mult : ℝ) * w564015 y v.1 +
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (c v.1 (a v)))) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hF : ∀ w ∈ S, (Real.log (w (j (b w))) -
          if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (Real.log (w (j' (c w.1 (b w)))) -
          if ∃ i, w (u' (c w.1 (b w)) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
        w564015 y w.1 - Real.log (w ψ) := by
      intro w _
      have h1 := w905962 w.1 (fun x x' => FinitePlace.add_le w x x') (b w)
      have h2 : (if ∃ i, w (u' (c w.1 (b w)) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
          if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        by_cases h' : ∃ i, w (u' (c w.1 (b w)) i) ≠ 1
        · obtain ⟨i', hi'⟩ := h'
          obtain ⟨i, hi⟩ := (hc w.1 (b w)).1 i'
          have h : ∃ i, w (u (b w) i) ≠ 1 := ⟨i, hi ▸ hi'⟩
          rw [ite_eq_left ⟨i', hi'⟩, ite_eq_left h]
        · rw [ite_eq_right h']
          split_ifs
          · exact Real.log_natCast_nonneg _
          · exact le_refl 0
      have h3 : Real.log (w (j (b w))) ≤ w564015 y w.1 + Real.log (w (j' (c w.1 (b w)))) - Real.log (w ψ) := h1
      linarith
    have hFs := Finset.sum_le_sum hF
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hFs ⊢
    have hexpAux : (finrank ℚ F : ℝ) * (N + ∑ k, ht (y k)) = finrank ℚ F * N + finrank ℚ F * ∑ k, ht (y k) := by
      ring
    have w490760 : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left w587115 hd.le
    linarith
  ·
    intro w hw
    by_contra w945463
    have hArithActionEq_2 : w ∉ S := w945463
    simp only [Function.mem_support, ne_eq] at hw
    apply hw
    rw [ite_eq_right, hout w hArithActionEq_2 _ (w034426 w.1 (b w)), Real.log_one, sub_zero]
    push Not
    intro i'
    obtain ⟨i, hi⟩ := (hc w.1 (b w)).1 i'
    rw [hi]
    exact hout w hArithActionEq_2 _ (hZu _ i)
  ·
    intro w hw
    by_contra w945463
    have hArithActionEq_2 : w ∉ S := w945463
    simp only [Function.mem_support, ne_eq] at hw
    apply hw
    rw [ite_eq_right, hout w hArithActionEq_2 _ (w322687 (b w)), Real.log_one, sub_zero]
    push Not
    intro i
    exact hout w hArithActionEq_2 _ (hZu _ i)

end Arithmetic.V.CharZeroH
end
end

/- P.M21716 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : PtA K F)

theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem algMap2 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [w557432 z (mul_mem h h'), w557432 z h, w557432 z h', ← map_mul]
  rfl

theorem v286949 {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [w557432 z (neg_mem h), w557432 z h, ← map_neg]
  rfl

theorem valEqOne : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

theorem w361599 (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem valEqZero2 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

end Values

section w421791
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem w377777 (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (w021680 c x f) = w021680 (k ∘ c) (k ∘ x) f := by
  simp only [w021680, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem w417466 (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (w930919 c x Θ a) = w930919 (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => w377777 k c x f

theorem mvP7 (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end w421791

section w459132
variable {K F γ ι : Type} [Field K] [Field F] (z : PtA K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem w647016 (f : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x f ∈ z.A ∧ z.val (w021680 c x f) = w021680 (z.val ∘ c) (z.val ∘ x) f := by
  have e := w377777 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, w377777, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (w557432 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (w557432 z (hx i)).symm]

theorem w385043 (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ a ∈ z.A ∧ z.val (w930919 c x Θ a) = w930919 (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := w417466 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, w417466, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (w557432 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (w557432 z (hx i)).symm,
    ← w557432 z hΘ]

end w459132

theorem w921950 {K F γ : Type} [Field K] [Field F] (z : PtA K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := mvP7 z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, mvP7, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (w557432 z (hc j)).symm]

theorem w697139 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : w693344 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * w693344 d u := by
  unfold w693344
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem w314014 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : w693344 d (u ∘ π) = w693344 d u ∨ w693344 d (u ∘ π) = -w693344 d u := by
  rw [w697139]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

set_option maxHeartbeats 800000 in
theorem w695742 : w008195 := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.w775708
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, elimPos, hcomplete, hdl, hW, w298783, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (w021680 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => w693344 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (v064536 c) hs elimPos hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ hdegAux z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have hValuePos_4 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (w021680 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have hvAux : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, w693344 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨w906454, w730721⟩ := w647016 z c X.T hc hT 𝓜.dl
  have w703458 : w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← w730721]
    intro h0
    have h1 := algMap2 z w906454 hinv
    rw [mul_inv_cancel₀ hdl, valEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hsatAux : w094771 (v064536 c) (z.val ∘ c) := by
    intro g hg
    rw [← (w921950 z c hc g).2, (RingHom.mem_ker).1 hg, valEqZero2]
  have hW' : w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (w385043 z c X.T hc hT ϑ hValuePos_4 𝓜.W).2, hW, valEqZero2]
  have w785962 : ∀ f, w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← w730721, ← (w385043 z c X.T hc hT ϑ hValuePos_4 (𝓜.el f)).2, ← w298783 f, Function.comp_apply,
      algMap2 z w906454 (hvAux f)]
  have hj : ∀ β, (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = z.val (w693344 X.D (ξ β)) ∨
      (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = -z.val (w693344 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← algMap2 z (hvAux _) (hL β), h1, valEqOne]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← v286949 z (hL β), ← algMap2 z (hvAux _) (neg_mem (hL β)), h1, valEqOne]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = w (z.val (w693344 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have w488747 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w404716 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have hcondImpl : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : w449595 (fun β => (z.val (v (𝓜.primrecGtUnpair2 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold w449595
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [w488747]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [w404716]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcondImpl w (b w)).1 h1) h2
      · exact absurd ((hcondImpl w (b w)).2 h2) h1
      · rfl
  exact hF F hdegAux J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc hsatAux (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) w703458 hW' w785962 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end Arithmetic.V.w972680
end
end

/- P.M78025 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open NumberField IsDedekindDomain

theorem w441799 : w839990 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have hvAux : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero hvAux).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hvAux, NNReal.coe_zpow, NNReal.coe_natCast, WithZero.toAdd_unzero_eq_log]

end Arithmetic.V.v756704
end
end
