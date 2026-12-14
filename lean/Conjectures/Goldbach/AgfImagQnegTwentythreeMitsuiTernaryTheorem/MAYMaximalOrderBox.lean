import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYEisensteinField

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardGenerator

section Principal

variable {O : Type*} [CommRing O] [IsDomain O]

def principal (x : O) : Ideal O := Ideal.span {x}

theorem principal_eq_iff_unit {x y : O} :
    principal x = principal y ↔ ∃ u : Oˣ, y = (u : O) * x := by
  rw [principal, principal, Ideal.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u, hu.symm.trans (mul_comm x _)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u, (mul_comm x _).trans hu.symm⟩

theorem associate_difference_factor {x y : O} (h : principal x = principal y) :
    ∃ u : Oˣ, y = (u : O)*x ∧
      |Algebra.norm ℤ (y-x)| = |Algebra.norm ℤ x| * |Algebra.norm ℤ ((u : O)-1)| := by
  obtain ⟨u, hu⟩ := principal_eq_iff_unit.mp h
  refine ⟨u, hu, ?_⟩
  have hdiff : y-x = x*((u : O)-1) := by rw [hu]; ring
  rw [hdiff, map_mul, abs_mul]

variable [Module.Free ℤ O] [Module.Finite ℤ O]

theorem associate_difference_lower {x y : O} (h : principal x = principal y) (hne : x ≠ y) :
    |Algebra.norm ℤ x| ≤ |Algebra.norm ℤ (y-x)| := by
  obtain ⟨u,hu,hf⟩ := associate_difference_factor h
  have hun : (u : O)-1 ≠ 0 := by
    intro h₀
    exact hne (by simpa only [sub_eq_zero.mp h₀, one_mul] using hu.symm)
  have hunit : 1 ≤ |Algebra.norm ℤ ((u : O)-1)| :=
    Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hun)
  rw [hf]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hunit (abs_nonneg (Algebra.norm ℤ x))

theorem eq_of_small_difference {x y : O} (h : principal x = principal y)
    (hsmall : |Algebra.norm ℤ (y-x)| < |Algebra.norm ℤ x|) : x = y := by
  by_contra hne
  exact hsmall.not_ge (associate_difference_lower h hne)

theorem principal_injOn (S : Finset O)
    (hsmall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
       |Algebra.norm ℤ (y-x)| < |Algebra.norm ℤ x|) :
    Set.InjOn principal (S : Set O) := by
  intro x hx y hy heq
  by_contra hne
  exact (hsmall x hx y hy hne).not_ge (associate_difference_lower heq hne)

noncomputable def idealImage (S : Finset O) : Finset (Ideal O) := by
  classical
  exact S.image principal

theorem card_idealImage (S : Finset O)
    (hsmall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
       |Algebra.norm ℤ (y-x)| < |Algebra.norm ℤ x|) :
    (idealImage S).card = S.card := by
  classical
  exact Finset.card_image_of_injOn (principal_injOn S hsmall)

end Principal

theorem integers_eq_of_small_difference {K : Type*} [Field K] [NumberField K]
    {x y : NumberField.RingOfIntegers K}
    (h : Ideal.span {x} = Ideal.span {y})
    (hsmall : |Algebra.norm ℤ (y-x)| < |Algebra.norm ℤ x|) : x = y :=
  eq_of_small_difference h hsmall

open MaynardPureNorm

theorem coefficient_difference_norm_le {n : ℕ} (hn : 0 < n) (θ : ℤ) (a b : ℕ → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hab : ∀ i < n, |b i - a i| ≤ B) :
    |Algebra.norm ℤ (element n θ b - element n θ a)| ≤
      (n.factorial : ℤ) * (max 1 |θ| * B)^n := by
  have hdiff : element n θ b - element n θ a = element n θ (fun i => b i-a i) := by
    simp only [element, sub_smul, Finset.sum_sub_distrib]
  rw [hdiff, ← det_eq_norm hn]
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun r s : Fin n =>
    if s.val ≤ r.val then b (r.val-s.val)-a (r.val-s.val)
    else θ * (b (n+r.val-s.val)-a (n+r.val-s.val)))
  have hM : ∀ i j, (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (A i j) ≤ max 1 |θ| * B := by
    intro i j
    rw [AbsoluteValue.abs_apply]
    dsimp [A]
    split_ifs with h
    · exact (hab _ (by omega)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 |θ|) hB)
    · rw [abs_mul]
      exact mul_le_mul (le_max_right 1 |θ|) (hab _ (by omega)) (abs_nonneg _)
        ((show 0 ≤ (1 : ℤ) by decide).trans (le_max_left 1 |θ|))
  simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using Matrix.det_le hM

theorem pure_generator_eq_of_small_coefficients {n : ℕ} (hn : 0 < n) (θ : ℤ)
    [IsDomain (AdjoinRoot (purePolynomial n θ))] (a b : ℕ → ℤ)
    (h : principal (element n θ a) = principal (element n θ b))
    (B : ℤ) (hB : 0 ≤ B) (hab : ∀ i < n, |b i-a i| ≤ B)
    (hsize : (n.factorial : ℤ) * (max 1 |θ| * B)^n < |Algebra.norm ℤ (element n θ a)|) :
    element n θ a = element n θ b := by
  let : Module.Free ℤ (AdjoinRoot (purePolynomial n θ)) := Module.Free.of_basis (basis hn θ)
  let : Module.Finite ℤ (AdjoinRoot (purePolynomial n θ)) := Module.Finite.of_basis (basis hn θ)
  exact eq_of_small_difference h ((coefficient_difference_norm_le hn θ a b B hB hab).trans_lt hsize)

theorem element_eq_iff_coefficients {n : ℕ} (hn : 0 < n) (θ : ℤ) (a b : ℕ → ℤ) :
    element n θ a = element n θ b ↔ ∀ i : Fin n, a i.val = b i.val := by
  have hrepr (c : ℕ → ℤ) :
      element n θ c = (basis hn θ).equivFun.symm (fun i : Fin n => c i.val) := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [element, basis_apply]
  rw [hrepr a, hrepr b, (basis hn θ).equivFun.symm.injective.eq_iff]
  exact funext_iff

def boxCoeff {m N : ℕ} (a : Fin m → Fin N) (i : ℕ) : ℤ :=
  if hi : i < m then (((a ⟨i,hi⟩).val + 1 : ℕ) : ℤ) else 0

noncomputable def boxGenerator (n k N : ℕ) (θ : ℤ) (a : Fin (n-k) → Fin N) :
    AdjoinRoot (purePolynomial n θ) := element n θ (boxCoeff a)

theorem boxGenerator_injective {n : ℕ} (hn : 0 < n) (k N : ℕ) (θ : ℤ) :
    Function.Injective (boxGenerator n k N θ) := by
  intro a b h
  funext i
  apply Fin.ext
  have hc := (element_eq_iff_coefficients hn θ (boxCoeff a) (boxCoeff b)).mp h
    ⟨i.val, i.isLt.trans_le (Nat.sub_le n k)⟩
  simpa [boxCoeff, i.isLt] using hc

theorem box_principal_injOn {n : ℕ} (hn : 0 < n) (k N : ℕ) (θ : ℤ)
    [IsDomain (AdjoinRoot (purePolynomial n θ))] (A : Finset (Fin (n-k) → Fin N))
    (B : ℤ) (hB : 0 ≤ B)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin (n-k), |((b i).val : ℤ) - ((a i).val : ℤ)| ≤ B)
    (hsize : ∀ a ∈ A, (n.factorial : ℤ) * (max 1 |θ| * B)^n <
      |Algebra.norm ℤ (boxGenerator n k N θ a)|) :
    Set.InjOn (fun a => principal (boxGenerator n k N θ a)) (A : Set (Fin (n-k) → Fin N)) := by
  intro a ha b hb heq
  apply boxGenerator_injective hn k N θ
  apply pure_generator_eq_of_small_coefficients hn θ (boxCoeff a) (boxCoeff b) heq B hB _ (hsize a ha)
  intro i _
  by_cases hi : i < n-k
  · simpa [boxCoeff, hi] using hdiam a ha b hb ⟨i,hi⟩
  · simpa only [boxCoeff, hi, ↓reduceDIte, sub_self, abs_zero] using hB

end MaynardGenerator

namespace MaynardMaximal

open Polynomial NumberField MaynardPureNorm MaynardGenerator

abbrev PureOrder (n θ : ℕ) := AdjoinRoot (purePolynomial n (θ : ℤ))

abbrev RationalOrder (n θ : ℕ) := AdjoinRoot (purePolynomial n (θ : ℚ))

noncomputable def toRational (n θ : ℕ) : PureOrder n θ →+* RationalOrder n θ :=
  AdjoinRoot.lift (Int.castRingHom _) (AdjoinRoot.root (purePolynomial n (θ : ℚ))) (by
    change ((X : ℤ[X])^n - C (θ:ℤ)).eval₂ (Int.castRingHom (RationalOrder n θ))
      (AdjoinRoot.root (purePolynomial n (θ:ℚ))) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, root_pow]
    simp)

theorem toRational_root (n θ : ℕ) :
    toRational n θ (AdjoinRoot.root (purePolynomial n (θ : ℤ))) =
      AdjoinRoot.root (purePolynomial n (θ : ℚ)) := AdjoinRoot.lift_root _

theorem toRational_element (n θ : ℕ) (c : ℕ → ℤ) :
    toRational n θ (element n (θ : ℤ) c) =
      element n (θ : ℚ) (fun i => (c i : ℚ)) := by
  simp only [element, map_sum, Algebra.smul_def, map_mul, map_pow, toRational_root, map_intCast]
  simp [AdjoinRoot.algebraMap_eq, toRational]

private theorem coordinate_function {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) (θ : R) (c : ℕ → R) :
    (basis hn θ).equivFun (element n θ c) = fun i : Fin n => c i.val := by
  apply (basis hn θ).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  simp only [element, basis_apply]

private theorem represents {n θ : ℕ} (hn : 0 < n) (x : PureOrder n θ) :
    ∃ c : ℕ → ℤ, element n (θ : ℤ) c = x := by
  let b := basis hn (θ : ℤ)
  let c (i : ℕ) : ℤ := if hi : i<n then b.equivFun x ⟨i,hi⟩ else 0
  refine ⟨c, b.equivFun.injective ?_⟩
  rw [show b.equivFun (element n (θ : ℤ) c) = _ from coordinate_function hn (θ:ℤ) c]
  funext i
  simp only [c, i.isLt, ↓reduceDIte]

theorem toRational_injective {n θ : ℕ} (hn : 0 < n) : Function.Injective (toRational n θ) := by
  intro x y hxy
  obtain ⟨c,rfl⟩ := represents hn x
  obtain ⟨d,rfl⟩ := represents hn y
  rw [toRational_element, toRational_element] at hxy
  have hc := congrArg ((basis hn (θ : ℚ)).equivFun) hxy
  rw [coordinate_function, coordinate_function] at hc
  apply (element_eq_iff_coefficients hn (θ : ℤ) c d).mpr
  intro i
  exact (@Int.cast_injective ℚ _ _ ) (congrFun hc i)

theorem toRational_norm {n θ : ℕ} (hn : 0 < n) (x : PureOrder n θ) :
    (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (toRational n θ x) := by
  obtain ⟨c,rfl⟩ := represents hn x
  rw [toRational_element]
  rw [← det_eq_norm hn (θ : ℤ) c, ← det_eq_norm hn (θ : ℚ) (fun i => (c i : ℚ))]
  exact cast_pure_det n θ c

section Lift

variable {K : Type*} [Field K] [NumberField K] {n θ : ℕ}

noncomputable def orderToIntegers (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    PureOrder n θ →+* 𝓞 K := by
  let g := e.toRingEquiv.toRingHom.comp (toRational n θ)
  let : Module.Finite ℤ (PureOrder n θ) := Module.Finite.of_basis (basis hn (θ:ℤ))
  exact g.codRestrict (integralClosure ℤ K).toSubring (fun x => by
    exact IsIntegral.map g.toIntAlgHom (Algebra.IsIntegral.isIntegral (R := ℤ) x))

theorem coe_orderToIntegers (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) (x : PureOrder n θ) :
    ((orderToIntegers hn e x : 𝓞 K) : K) = e (toRational n θ x) := rfl

theorem orderToIntegers_injective (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    Function.Injective (orderToIntegers hn e) := by
  intro x y h
  apply (toRational_injective hn)
  apply e.injective
  exact congrArg (fun t : 𝓞 K => (t : K)) h

theorem integer_norm (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) (x : PureOrder n θ) :
    Algebra.norm ℤ (orderToIntegers hn e x) = Algebra.norm ℤ x := by
  apply (@Int.cast_injective ℚ _ _)
  rw [Algebra.coe_norm_int, coe_orderToIntegers, Algebra.norm_eq_of_algEquiv]
  exact (toRational_norm hn x).symm

noncomputable def integralGenerator (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) {k N : ℕ}
    (a : Fin (n-k) → Fin N) : 𝓞 K :=
  orderToIntegers hn e (boxGenerator n k N (θ:ℤ) a)

theorem integer_norm_frozen (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) {k N : ℕ}
    (a : Fin (n-k) → Fin N) :
    Algebra.norm ℤ (integralGenerator hn e a) =
      (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then boxCoeff a (r.val-s.val)
        else (θ:ℤ) * boxCoeff a (n+r.val-s.val))).det := by
  rw [integralGenerator, integer_norm]
  exact (det_eq_norm hn (θ:ℤ) (boxCoeff a)).symm

theorem rational_norm_frozen (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) {k N : ℕ}
    (a : Fin (n-k) → Fin N) :
    Algebra.norm ℚ ((integralGenerator hn e a : 𝓞 K) : K) =
      (((Matrix.of (fun r s : Fin n => if s.val ≤ r.val then boxCoeff a (r.val-s.val)
        else (θ:ℤ) * boxCoeff a (n+r.val-s.val))).det : ℤ) : ℚ) := by
  rw [← Algebra.coe_norm_int, integer_norm_frozen]

theorem maximal_ideal_injOn (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) {k N : ℕ}
    (A : Finset (Fin (n-k) → Fin N)) (B : ℤ) (hB : 0 ≤ B)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin (n-k), |((b i).val : ℤ) - ((a i).val : ℤ)| ≤ B)
    (hsize : ∀ a ∈ A, (n.factorial : ℤ) * (max 1 |(θ:ℤ)| * B)^n <
      |Algebra.norm ℤ (integralGenerator hn e a)|) :
    Set.InjOn (fun a => (Ideal.span {integralGenerator hn e a} : Ideal (𝓞 K)))
      (A : Set (Fin (n-k) → Fin N)) := by
  intro a ha b hb heq
  have hsm : |Algebra.norm ℤ (integralGenerator hn e b - integralGenerator hn e a)| <
     |Algebra.norm ℤ (integralGenerator hn e a)| := by
    apply lt_of_le_of_lt _ (hsize a ha)
    change |Algebra.norm ℤ (orderToIntegers hn e _ - orderToIntegers hn e _)| ≤ _
    rw [← map_sub, integer_norm]
    apply coefficient_difference_norm_le hn (θ:ℤ) (boxCoeff a) (boxCoeff b) B hB
    intro i _
    by_cases hi : i < n-k
    · simpa [boxCoeff,hi] using hdiam a ha b hb ⟨i,hi⟩
    · simpa only [boxCoeff,hi,↓reduceDIte,sub_self,abs_zero] using hB
  exact boxGenerator_injective hn k N (θ:ℤ)
    (orderToIntegers_injective hn e (integers_eq_of_small_difference heq hsm))

end Lift

noncomputable def frozenDet {n k N : ℕ} (θ : ℕ) (a : Fin (n-k) → Fin N) : ℤ :=
  (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then boxCoeff a (r.val-s.val)
    else (θ:ℤ) * boxCoeff a (n+r.val-s.val))).det

noncomputable def idealBoxImage {K α : Type*} [Field K] (g : α → 𝓞 K) (A : Finset α) :
    Finset (Ideal (𝓞 K)) := by
  classical
  exact A.image fun a => Ideal.span {g a}

section IdealNorm

variable {K : Type*} [Field K] [NumberField K] {n θ : ℕ}

theorem principal_absNorm_frozen (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {k N : ℕ} (a : Fin (n-k) → Fin N) :
    Ideal.absNorm (Ideal.span {integralGenerator hn e a} : Ideal (𝓞 K)) = (frozenDet θ a).natAbs := by
  rw [Ideal.absNorm_span_singleton, integer_norm_frozen]
  rfl

theorem prime_ideal_of_frozen_prime (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {k N : ℕ} (a : Fin (n-k) → Fin N) (hp : (frozenDet θ a).natAbs.Prime) :
    (Ideal.span {integralGenerator hn e a} : Ideal (𝓞 K)).IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [principal_absNorm_frozen]
  exact (Nat.irreducible_iff_nat_prime _).mpr hp

theorem count_positive_prime_norms (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {k N : ℕ} (A : Finset (Fin (n-k) → Fin N))
    (hi : Set.InjOn (fun a => (Ideal.span {integralGenerator hn e a} : Ideal (𝓞 K)))
      (A : Set (Fin (n-k) → Fin N))) :
    (A.filter (fun a => 2 ≤ frozenDet θ a ∧ (frozenDet θ a).natAbs.Prime)).card =
      ((idealBoxImage (integralGenerator hn e)
        (A.filter (fun a => 2 ≤ frozenDet θ a))).filter (fun I => (Ideal.absNorm I).Prime)).card := by
  classical
  let f (a : Fin (n-k) → Fin N) : Ideal (𝓞 K) := Ideal.span {integralGenerator hn e a}
  let positive := A.filter (fun a => 2 ≤ frozenDet θ a)
  let good := A.filter (fun a => 2 ≤ frozenDet θ a ∧ (frozenDet θ a).natAbs.Prime)
  have habs (a : Fin (n-k) → Fin N) :
      Ideal.absNorm (f a) = (frozenDet θ a).natAbs := principal_absNorm_frozen hn e a
  have hs : (good.image f) = (positive.image f).filter (fun I => (Ideal.absNorm I).Prime) := by
    ext I
    constructor
    · intro hI
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨hA,hp,hpr⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hA,hp⟩,rfl⟩,
        (habs a).symm ▸ hpr⟩
    · intro hI
      obtain ⟨hm,hpr⟩ := Finset.mem_filter.mp hI
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hA,hp⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hA,hp,(habs a) ▸ hpr⟩,rfl⟩
  have hgood : Set.InjOn f (good : Set (Fin (n-k) → Fin N)) := hi.mono (Finset.filter_subset ..)
  exact (Finset.card_image_of_injOn hgood).symm.trans (congrArg Finset.card hs)

end IdealNorm

theorem frozen_maximal_model {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField hn hθ
    letI := radical_number_field hn hθ
    ∃ g : PureOrder n θ →+* 𝓞 (RadicalAlgebra n θ), Function.Injective g ∧
      (∀ x : PureOrder n θ, Algebra.norm ℤ (g x) = Algebra.norm ℤ x) ∧
      (∀ (k N : ℕ) (a : Fin (n-k) → Fin N),
        let w := g (boxGenerator n k N (θ:ℤ) a)
        Algebra.norm ℤ w = frozenDet θ a ∧
        Algebra.norm ℚ (w : RadicalAlgebra n θ) = ((frozenDet θ a : ℤ) : ℚ)) ∧
      ∀ (k N : ℕ) (A : Finset (Fin (n-k) → Fin N)) (B : ℤ), 0 ≤ B →
        (∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin (n-k), |((b i).val : ℤ) - ((a i).val : ℤ)| ≤ B) →
        (∀ a ∈ A, (n.factorial : ℤ) * (max 1 |(θ:ℤ)| * B)^n < |frozenDet θ a|) →
        let h := fun a : Fin (n-k) → Fin N => g (boxGenerator n k N (θ:ℤ) a)
        Set.InjOn (fun a => (Ideal.span {h a} : Ideal (𝓞 (RadicalAlgebra n θ))))
          (A : Set (Fin (n-k) → Fin N)) ∧ (idealBoxImage h A).card = A.card := by
  let := radicalField hn hθ
  let := radical_number_field hn hθ
  let e : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := AlgEquiv.refl
  refine ⟨orderToIntegers hn e, orderToIntegers_injective hn e, integer_norm hn e, ?_, ?_⟩
  · intro k N a
    exact ⟨integer_norm_frozen hn e a, rational_norm_frozen hn e a⟩
  · classical
    intro k N A B hB hdiam hsize
    have hlarge (a) (ha : a ∈ A) :
        (n.factorial : ℤ) * (max 1 |(θ:ℤ)| * B)^n < |Algebra.norm ℤ (integralGenerator hn e a)| := by
      rw [integer_norm_frozen]
      exact hsize a ha
    have hi := maximal_ideal_injOn hn e A B hB hdiam hlarge
    exact ⟨hi, Finset.card_image_of_injOn hi⟩

end MaynardMaximal
