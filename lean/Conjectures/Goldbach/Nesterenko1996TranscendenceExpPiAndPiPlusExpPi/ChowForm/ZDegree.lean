import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Resultant

/-!
# Polynomial `z`-Degree Bézout Bound for the Chow Resultant

Over `R₀ = Polynomial K` for a characteristic-0 field `K` (in particular `K = ℂ`),
we define `polyZDeg` (maximum `z`-degree over all monomial coefficients), prove exact
additivity `polyZDeg (f * g) = polyZDeg f + polyZDeg g` for nonzero `f, g`, and prove the
exact `z`-degree Bézout bound:

`polyZDeg (resultant h𝔭 hdim hQ_hom) ≤ D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section PolyZDegBasic

/-- Maximum `z`-degree of all `Polynomial K` coefficients of `g : MvPolynomial σ (Polynomial K)`. -/
noncomputable def polyZDeg {σ K : Type*} [CommSemiring K]
    (g : MvPolynomial σ (Polynomial K)) : ℕ :=
  g.support.sup fun e => (g.coeff e).natDegree

lemma coeff_natDegree_le_polyZDeg {σ K : Type*} [CommSemiring K]
    (g : MvPolynomial σ (Polynomial K)) (e : σ →₀ ℕ) :
    (g.coeff e).natDegree ≤ polyZDeg g := by
  classical
  by_cases he : e ∈ g.support
  · exact Finset.le_sup (f := fun u => (g.coeff u).natDegree) he
  · rw [Finsupp.notMem_support_iff.mp he, Polynomial.natDegree_zero]
    exact Nat.zero_le _

lemma polyZDeg_le_iff {σ K : Type*} [CommSemiring K]
    {g : MvPolynomial σ (Polynomial K)} {N : ℕ} :
    polyZDeg g ≤ N ↔ ∀ e, (g.coeff e).natDegree ≤ N := by
  refine ⟨fun h e => (coeff_natDegree_le_polyZDeg g e).trans h, fun h => ?_⟩
  exact Finset.sup_le fun e _ => h e

lemma polyZDeg_zero {σ K : Type*} [CommSemiring K] :
    polyZDeg (0 : MvPolynomial σ (Polynomial K)) = 0 := by
  simp [polyZDeg]

lemma polyZDeg_C {σ K : Type*} [CommSemiring K] (p : Polynomial K) :
    polyZDeg (MvPolynomial.C p : MvPolynomial σ (Polynomial K)) = p.natDegree := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [polyZDeg]
  · apply le_antisymm
    · rw [polyZDeg_le_iff]
      intro e
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact le_rfl
      · simp
    · simpa [MvPolynomial.coeff_C] using
        coeff_natDegree_le_polyZDeg (MvPolynomial.C p : MvPolynomial σ (Polynomial K)) 0

/-- Coefficient of `z ^ k` in `g : MvPolynomial σ (Polynomial K)` as an element of `MvPolynomial σ K`. -/
noncomputable def zSlice {σ K : Type*} [CommSemiring K] (k : ℕ)
    (g : MvPolynomial σ (Polynomial K)) : MvPolynomial σ K :=
  ∑ e ∈ g.support, MvPolynomial.monomial e ((g.coeff e).coeff k)

lemma zSlice_coeff {σ K : Type*} [CommSemiring K] (k : ℕ)
    (g : MvPolynomial σ (Polynomial K)) (e : σ →₀ ℕ) :
    (zSlice k g).coeff e = (g.coeff e).coeff k := by
  classical
  change (MvPolynomial.lcoeff K e) (zSlice k g) = _
  dsimp only [zSlice]
  rw [map_sum]
  by_cases he : e ∈ g.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]; simp
    · intro u _ hne
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he, Polynomial.coeff_zero]
    · intro u hu
      have hne : u ≠ e := fun h0 => he (h0 ▸ hu)
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim

lemma zSlice_eq_zero_of_gt {σ K : Type*} [CommSemiring K]
    {g : MvPolynomial σ (Polynomial K)} {k : ℕ} (hk : polyZDeg g < k) :
    zSlice k g = 0 := by
  ext e
  rw [zSlice_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (coeff_natDegree_le_polyZDeg g e) hk)

lemma zSlice_polyZDeg_ne_zero {σ K : Type*} [CommSemiring K]
    {g : MvPolynomial σ (Polynomial K)} (hg : g ≠ 0) :
    zSlice (polyZDeg g) g ≠ 0 := by
  classical
  have hsup : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image g.support (fun u => (g.coeff u).natDegree) hsup
  have hdeg : (g.coeff e).natDegree = polyZDeg g :=
    le_antisymm (coeff_natDegree_le_polyZDeg g e) (Finset.sup_le fun u hu => hmax u hu)
  intro h0
  have hc := congr_arg (fun q : MvPolynomial σ K => q.coeff e) h0
  rw [zSlice_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← hdeg] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr (Finsupp.mem_support_iff.mp he) hc

lemma zSlice_mul {σ K : Type*} [CommSemiring K] (k : ℕ)
    (f g : MvPolynomial σ (Polynomial K)) :
    zSlice k (f * g) = ∑ ab ∈ Finset.antidiagonal k, zSlice ab.1 f * zSlice ab.2 g := by
  classical
  ext e
  rw [zSlice_coeff, MvPolynomial.coeff_mul]
  change (Polynomial.lcoeff K k) (∑ x ∈ Finset.antidiagonal e, f.coeff x.1 * g.coeff x.2) =
    (MvPolynomial.lcoeff K e) (∑ ab ∈ Finset.antidiagonal k, zSlice ab.1 f * zSlice ab.2 g)
  rw [map_sum, map_sum]
  simp only [Polynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, Polynomial.coeff_mul,
    MvPolynomial.coeff_mul, zSlice_coeff]
  exact Finset.sum_comm

lemma polyZDeg_mul_le {σ K : Type*} [CommSemiring K]
    (f g : MvPolynomial σ (Polynomial K)) :
    polyZDeg (f * g) ≤ polyZDeg f + polyZDeg g := by
  rw [polyZDeg_le_iff]
  intro e
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [← zSlice_coeff, zSlice_mul]
  have h0 : ∑ ab ∈ Finset.antidiagonal k, zSlice ab.1 f * zSlice ab.2 g = 0 := by
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : polyZDeg f < ab.1
    · rw [zSlice_eq_zero_of_gt h1, zero_mul]
    · have h2 : polyZDeg g < ab.2 := by omega
      rw [zSlice_eq_zero_of_gt h2, mul_zero]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- Exact additivity of `polyZDeg` over an integral domain `K`. -/
theorem polyZDeg_mul {σ K : Type*} [CommRing K] [IsDomain K]
    {f g : MvPolynomial σ (Polynomial K)} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyZDeg (f * g) = polyZDeg f + polyZDeg g := by
  apply le_antisymm (polyZDeg_mul_le f g)
  have htop : zSlice (polyZDeg f + polyZDeg g) (f * g) =
      zSlice (polyZDeg f) f * zSlice (polyZDeg g) g := by
    rw [zSlice_mul, Finset.sum_eq_single (polyZDeg f, polyZDeg g)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = polyZDeg f + polyZDeg g := Finset.mem_antidiagonal.mp hab
      by_cases h1 : polyZDeg f < ab.1
      · rw [zSlice_eq_zero_of_gt h1, zero_mul]
      · have h2 : polyZDeg g < ab.2 := by
          by_contra hle
          exact hne (Prod.ext (by omega) (by omega))
        rw [zSlice_eq_zero_of_gt h2, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have hne : zSlice (polyZDeg f + polyZDeg g) (f * g) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (zSlice_polyZDeg_ne_zero hf) (zSlice_polyZDeg_ne_zero hg)
  by_contra hlt
  exact hne (zSlice_eq_zero_of_gt (by omega))

theorem polyZDeg_prod {σ K ι : Type*} [CommRing K] [IsDomain K]
    (s : Finset ι) (f : ι → MvPolynomial σ (Polynomial K))
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polyZDeg (∏ i ∈ s, f i) = ∑ i ∈ s, polyZDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using polyZDeg_C (σ := σ) (1 : Polynomial K)
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [polyZDeg_mul ha hprod, ih hs]

theorem polyZDeg_le_of_dvd {σ K : Type*} [CommRing K] [IsDomain K]
    {f g : MvPolynomial σ (Polynomial K)} (hg : g ≠ 0) (hdvd : f ∣ g) :
    polyZDeg f ≤ polyZDeg g := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := fun h0 => hg (by rw [h0, zero_mul])
  have hq : q ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
  rw [polyZDeg_mul hf hq]
  omega

end PolyZDegBasic

section ReversePoly

/-- Reverse a univariate polynomial `p` of degree `≤ N`: `revPoly N p = ∑_k p_k * X^(N - k)`. -/
noncomputable def revPoly {K : Type*} [Semiring K] (N : ℕ) (p : Polynomial K) : Polynomial K :=
  ∑ k ∈ p.support, Polynomial.monomial (N - k) (p.coeff k)

lemma revPoly_coeff_sub {K : Type*} [Semiring K] {N k : ℕ} {p : Polynomial K}
    (hp : p.natDegree ≤ N) (hk : k ≤ N) :
    (revPoly N p).coeff (N - k) = p.coeff k := by
  classical
  change (Polynomial.lcoeff K (N - k)) (revPoly N p) = _
  dsimp only [revPoly]
  rw [map_sum]
  by_cases hmem : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.lcoeff_apply]
    · intro j hj hne
      have hjle : j ≤ N := (Polynomial.le_natDegree_of_mem_supp j hj).trans hp
      rw [Polynomial.lcoeff_apply]
      exact Finsupp.single_eq_of_ne fun h0 => hne (by omega)
    · intro hnot; exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hmem).symm
    · intro j hj
      have hjle : j ≤ N := (Polynomial.le_natDegree_of_mem_supp j hj).trans hp
      have hne : j ≠ k := fun h0 => hmem (h0 ▸ hj)
      rw [Polynomial.lcoeff_apply]
      exact Finsupp.single_eq_of_ne fun h0 => hne (by omega)

lemma eval₂_revPoly_inv {K F : Type*} [Field K] [Field F] (ι : K →+* F) {z : F} (hz : z ≠ 0)
    {N : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ N) :
    z ^ N * Polynomial.eval₂ ι z⁻¹ p = Polynomial.eval₂ ι z (revPoly N p) := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  dsimp only [revPoly]
  change _ = (Polynomial.eval₂RingHom ι z) (∑ k ∈ p.support, Polynomial.monomial (N - k) (p.coeff k))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ N := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, inv_pow]
  have hpow : z ^ N * (z ^ k)⁻¹ = z ^ (N - k) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hz), ← pow_add, Nat.sub_add_cancel hkle]
  calc z ^ N * (ι (p.coeff k) * (z ^ k)⁻¹)
      = ι (p.coeff k) * (z ^ N * (z ^ k)⁻¹) := by ring
    _ = ι (p.coeff k) * z ^ (N - k) := by rw [hpow]

/-- Reverse every `Polynomial K` coefficient of `g` at degree `N`. -/
noncomputable def revZ {σ K : Type*} [CommSemiring K] (N : ℕ)
    (g : MvPolynomial σ (Polynomial K)) : MvPolynomial σ (Polynomial K) :=
  ∑ e ∈ g.support, MvPolynomial.monomial e (revPoly N (g.coeff e))

lemma revZ_coeff {σ K : Type*} [CommSemiring K] (N : ℕ)
    (g : MvPolynomial σ (Polynomial K)) (e : σ →₀ ℕ) :
    (revZ N g).coeff e = revPoly N (g.coeff e) := by
  classical
  change (MvPolynomial.lcoeff (Polynomial K) e) (revZ N g) = _
  dsimp only [revZ]
  rw [map_sum]
  by_cases he : e ∈ g.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]; simp
    · intro u _ hne
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he]; simp [revPoly]
    · intro u hu
      have hne : u ≠ e := fun h0 => he (h0 ▸ hu)
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim

end ReversePoly

section ResultantZDeg

variable {K : Type u} [Field K] [CharZero K]

/-- The image of `z = Polynomial.X` in `E1 (Polynomial K) m`. -/
private noncomputable def zE1 (K : Type u) [Field K] (m : ℕ) : E1 (Polynomial K) m :=
  algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) (MvPolynomial.C Polynomial.X)

private lemma zE1_ne_zero (K : Type u) [Field K] (m : ℕ) : zE1 K m ≠ 0 := by
  intro h0
  have h1 : (MvPolynomial.C Polynomial.X : R1 (Polynomial K) m) = MvPolynomial.C 0 :=
    IsFractionRing.injective (R1 (Polynomial K) m) (E1 (Polynomial K) m)
      (by rw [show algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) (MvPolynomial.C Polynomial.X) =
        zE1 K m from rfl, h0, map_zero, map_zero])
  exact Polynomial.X_ne_zero (MvPolynomial.C_injective _ _ h1)

/-- The `z ↦ z⁻¹` embedding `R1 (Polynomial K) m →+* E1 (Polynomial K) m`. -/
private noncomputable def invEmb (K : Type u) [Field K] (m : ℕ) :
    R1 (Polynomial K) m →+* E1 (Polynomial K) m :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom
      ((algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)).comp
        (MvPolynomial.C.comp Polynomial.C))
      (zE1 K m)⁻¹)
    (fun p => algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) (MvPolynomial.X p))

private lemma zE1_pow_mul_invEmb (K : Type u) [Field K] (m : ℕ)
    {N : ℕ} {g : R1 (Polynomial K) m} (hg : polyZDeg g ≤ N) :
    zE1 K m ^ N * invEmb K m g =
      algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) (revZ N g) := by
  classical
  set ιK : K →+* E1 (Polynomial K) m :=
    (algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)).comp
      (MvPolynomial.C.comp Polynomial.C)
  have heval_z : ∀ p : Polynomial K,
      Polynomial.eval₂ ιK (zE1 K m) p =
        algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) (MvPolynomial.C p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.eval₂_add, map_add, map_add, ih₁, ih₂]
    | monomial k c =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul,
        map_pow, map_pow]
      rfl
  conv_lhs => rw [g.as_sum, map_sum, Finset.mul_sum]
  dsimp only [revZ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : (g.coeff e).natDegree ≤ N := (coeff_natDegree_le_polyZDeg g e).trans hg
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul]
  have hprod : invEmb K m (e.prod fun p k => MvPolynomial.X p ^ k) =
      algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)
        (e.prod fun p k => MvPolynomial.X p ^ k) := by
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_pow, map_pow, invEmb, MvPolynomial.eval₂Hom_X']
  rw [hprod]
  have hC : zE1 K m ^ N * invEmb K m (MvPolynomial.C (g.coeff e)) =
      algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)
        (MvPolynomial.C (revPoly N (g.coeff e))) := by
    dsimp only [invEmb]
    rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
      eval₂_revPoly_inv ιK (zE1_ne_zero K m) hdeg, heval_z]
  rw [← mul_assoc, hC]

private lemma invEmb_injective (K : Type u) [Field K] (m : ℕ) :
    Function.Injective (invEmb K m) := by
  intro g₁ g₂ h
  suffices h0 : g₁ - g₂ = 0 by exact sub_eq_zero.mp h0
  set g := g₁ - g₂
  have hg0 : invEmb K m g = 0 := by rw [map_sub, h, sub_self]
  set N := polyZDeg g
  have hrev0 : revZ N g = 0 := by
    apply IsFractionRing.injective (R1 (Polynomial K) m) (E1 (Polynomial K) m)
    rw [← zE1_pow_mul_invEmb K m (le_refl N), hg0, mul_zero, map_zero]
  ext e k
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
  by_cases hkle : k ≤ N
  · have h1 := congr_arg (fun q : Polynomial K => q.coeff (N - k))
      (congr_arg (fun r : R1 (Polynomial K) m => r.coeff e) hrev0)
    rw [revZ_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero,
      revPoly_coeff_sub (coeff_natDegree_le_polyZDeg g e) hkle] at h1
    exact h1
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (coeff_natDegree_le_polyZDeg g e) (by omega))

private lemma isIntegral_hom_sum {R A ι : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    (s : Finset ι) (g : ι → A) (h : ∀ x ∈ s, @IsIntegral R A _ _ f.toAlgebra (g x)) :
    @IsIntegral R A _ _ f.toAlgebra (∑ x ∈ s, g x) :=
  letI : Algebra R A := f.toAlgebra
  IsIntegral.sum g h

private lemma isIntegral_hom_mul {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    {x y : A} (hx : @IsIntegral R A _ _ f.toAlgebra x) (hy : @IsIntegral R A _ _ f.toAlgebra y) :
    @IsIntegral R A _ _ f.toAlgebra (x * y) :=
  letI : Algebra R A := f.toAlgebra
  IsIntegral.mul hx hy

private lemma isIntegral_hom_prod {R A ι : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    (s : Finset ι) (g : ι → A) (h : ∀ x ∈ s, @IsIntegral R A _ _ f.toAlgebra (g x)) :
    @IsIntegral R A _ _ f.toAlgebra (∏ x ∈ s, g x) :=
  letI : Algebra R A := f.toAlgebra
  IsIntegral.prod g h

private lemma exists_fin_coords_zdeg {e : Fin 4 →₀ ℕ} {D : ℕ}
    (he : ∑ k : Fin 4, e k = D) :
    ∃ coords : Fin D → Fin 4, ∀ {A : Type*} [CommMonoid A] (x : Fin 4 → A),
      ∏ k : Fin 4, x k ^ e k = ∏ r : Fin D, x (coords r) := by
  let a0 := e 0
  let a1 := e 1
  let a2 := e 2
  have hsum : a0 + a1 + a2 + e 3 = D := by
    simpa [a0, a1, a2, Fin.sum_univ_four, add_assoc] using he
  let coords : Fin D → Fin 4 := fun r =>
    if r.val < a0 then 0
    else if r.val < a0 + a1 then 1
    else if r.val < a0 + a1 + a2 then 2
    else 3
  refine ⟨coords, fun {A} _ x => ?_⟩
  let g : ℕ → A := fun r =>
    if r < a0 then x 0
    else if r < a0 + a1 then x 1
    else if r < a0 + a1 + a2 then x 2
    else x 3
  have hcoords_eq : (∏ r : Fin D, x (coords r)) = ∏ r ∈ Finset.range D, g r := by
    rw [← Fin.prod_univ_eq_prod_range g D]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [coords, g]
    split_ifs <;> rfl
  rw [hcoords_eq, ← hsum, Fin.prod_univ_four,
    Finset.prod_range_add g (a0 + a1 + a2) (e 3),
    Finset.prod_range_add g (a0 + a1) a2,
    Finset.prod_range_add g a0 a1]
  have h0 : ∏ r ∈ Finset.range a0, g r = x 0 ^ a0 := by
    calc ∏ r ∈ Finset.range a0, g r = ∏ _r ∈ Finset.range a0, x 0 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a0 := Finset.mem_range.mp hr
          simp [g, hlt]
      _ = x 0 ^ a0 := by simp
  have h1 : ∏ r ∈ Finset.range a1, g (a0 + r) = x 1 ^ a1 := by
    calc ∏ r ∈ Finset.range a1, g (a0 + r) = ∏ _r ∈ Finset.range a1, x 1 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a1 := Finset.mem_range.mp hr
          have hge : ¬ a0 + r < a0 := by omega
          have hlt1 : a0 + r < a0 + a1 := by omega
          simp [g, hge, hlt1]
      _ = x 1 ^ a1 := by simp
  have h2 : ∏ r ∈ Finset.range a2, g (a0 + a1 + r) = x 2 ^ a2 := by
    calc ∏ r ∈ Finset.range a2, g (a0 + a1 + r) = ∏ _r ∈ Finset.range a2, x 2 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a2 := Finset.mem_range.mp hr
          have hge0 : ¬ a0 + a1 + r < a0 := by omega
          have hge1 : ¬ a0 + a1 + r < a0 + a1 := by omega
          have hlt2 : a0 + a1 + r < a0 + a1 + a2 := by omega
          simp [g, hge0, hge1, hlt2]
      _ = x 2 ^ a2 := by simp
  have h3 : ∏ r ∈ Finset.range (e 3), g (a0 + a1 + a2 + r) = x 3 ^ e 3 := by
    calc ∏ r ∈ Finset.range (e 3), g (a0 + a1 + a2 + r) = ∏ _r ∈ Finset.range (e 3), x 3 := by
          refine Finset.prod_congr rfl fun r _ => ?_
          have hge0 : ¬ a0 + a1 + a2 + r < a0 := by omega
          have hge1 : ¬ a0 + a1 + a2 + r < a0 + a1 := by omega
          have hge2 : ¬ a0 + a1 + a2 + r < a0 + a1 + a2 := by omega
          simp [g, hge0, hge1, hge2]
      _ = x 3 ^ e 3 := by simp
  rw [h0, h1, h2, h3]

set_option maxHeartbeats 400000 in
/-- Exact `z`-degree Bézout bound for the Chow resultant over `Polynomial K`:
`polyZDeg (resultant h𝔭 hdim hQ_hom) ≤ D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q`. -/
theorem resultant_zDeg_le
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial K))} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) (Polynomial K)} (hQ_hom : Q.IsHomogeneous D) :
    polyZDeg (resultant h𝔭 hdim hQ_hom) ≤
      D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial K) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 (Polynomial K) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 (Polynomial K) m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  set t := polyZDeg (chowForm h𝔭 hdim)
  set T := polyZDeg Q
  set d := chowDeg h𝔭 hdim
  set N := D * t + d * T
  -- Build the involution `invE1 : E1 →+* E1` swapping `z ↔ z⁻¹` and fixing `X p`!
  have hunit_inv : ∀ y : nonZeroDivisors (R1 (Polynomial K) m), IsUnit (invEmb K m y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero y.2 (invEmb_injective K m (by rw [h0, map_zero]))
  let invE1 : E1 (Polynomial K) m →+* E1 (Polynomial K) m :=
    IsLocalization.lift (M := nonZeroDivisors (R1 (Polynomial K) m)) hunit_inv
  have hinvE1_eq : ∀ g : R1 (Polynomial K) m,
      invE1 (algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) g) = invEmb K m g := fun g =>
    IsLocalization.lift_eq hunit_inv g
  have hinvE1_z : invE1 (zE1 K m) = (zE1 K m)⁻¹ := by
    conv_lhs => rw [zE1]
    rw [hinvE1_eq, invEmb, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
  have hinvE1_invEmb : ∀ g : R1 (Polynomial K) m,
      invE1 (invEmb K m g) = algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) g := by
    intro g
    have hcomp : invE1.comp (invEmb K m) = algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, invEmb, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
          Polynomial.hom_eval₂, map_inv₀, hinvE1_z, inv_inv]
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.eval₂_add, map_add, map_add, ih₁, ih₂]
        | monomial k c =>
          rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul,
            map_pow, map_pow]
          have hc : invE1 (algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)
              (MvPolynomial.C (Polynomial.C c))) =
              algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)
                (MvPolynomial.C (Polynomial.C c)) := by
            rw [hinvE1_eq, invEmb, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C]
            rfl
          rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hc]
          rfl
      · intro p
        rw [RingHom.comp_apply, invEmb, MvPolynomial.eval₂Hom_X', hinvE1_eq, invEmb,
          MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun hcomp g
  -- Use `invEmb` via an explicit `RingHom` (no local `Algebra` shadowing!)
  have hinv_mem : ∀ {M : ℕ} {g : R1 (Polynomial K) m}, polyZDeg g ≤ M →
      @IsIntegral (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _
        (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
        ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m) (zE1 K m))⁻¹ ^ M *
          algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) g) := by
    intro M g hg
    have hEq : (algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m) (zE1 K m))⁻¹ ^ M *
        algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) g =
        algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m) (invEmb K m (revZ M g)) := by
      have hz_ne : algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m) (zE1 K m) ≠ 0 := by
        intro h0
        exact zE1_ne_zero K m ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).injective
          (by rw [h0, map_zero]))
      have h1 := congr_arg (algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m))
        (zE1_pow_mul_invEmb K m (N := M) (g := revZ M g) ?_)
      · have hrevrev : revZ M (revZ M g) = g := by
          ext e k
          rw [revZ_coeff, revZ_coeff]
          by_cases hk : k ≤ M
          · have hdeg_rev : (revPoly M (g.coeff e)).natDegree ≤ M := by
              dsimp only [revPoly]
              refine (Polynomial.natDegree_sum_le _ _).trans ?_
              refine Finset.sup_le fun j _ => ?_
              exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le M j)
            have hsub : M - (M - k) = k := Nat.sub_sub_self hk
            have h2 := revPoly_coeff_sub (N := M) (k := M - k) hdeg_rev (Nat.sub_le M k)
            rw [hsub] at h2
            rw [h2, revPoly_coeff_sub ((coeff_natDegree_le_polyZDeg g e).trans hg) hk]
          · have hgt1 : M < k := by omega
            have hdeg_rev2 : (revPoly M (revPoly M (g.coeff e))).natDegree ≤ M := by
              dsimp only [revPoly]
              refine (Polynomial.natDegree_sum_le _ _).trans ?_
              refine Finset.sup_le fun j _ => ?_
              exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le M j)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rev2 hgt1),
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt ((coeff_natDegree_le_polyZDeg g e).trans hg) hgt1)]
        rw [hrevrev, map_mul, map_pow, ← IsScalarTower.algebraMap_apply
          (R1 (Polynomial K) m) (E1 (Polynomial K) m) (Omega (Polynomial K) m)] at h1
        rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow, one_mul]
      · rw [polyZDeg_le_iff]
        intro e
        rw [revZ_coeff]
        dsimp only [revPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun j _ => ?_
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le M j)
    rw [hEq]
    exact @isIntegral_algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _
      (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
      (revZ M g)
  -- Step 1: Apply `kronecker_dedekind_prod` under `invEmb`-algebra to `zΩ⁻¹ ^ t * toUniΩ (evalRowsLtOmega F)`!
  set zΩ : Omega (Polynomial K) m := algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m) (zE1 K m)
  let toUniΩ : MvPolynomial (Fin 4) (Omega (Polynomial K) m) →+* Polynomial (Omega (Polynomial K) m) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun r : Fin 4 => Polynomial.X ^ r.val)
  let toUniR1 : MvPolynomial (Fin (m + 1) × Fin 4) (Polynomial K) →ₐ[Polynomial K]
      Polynomial (R1 (Polynomial K) m) :=
    MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
      Fin.lastCases (Polynomial.X ^ p.2.val) (fun j => Polynomial.C (MvPolynomial.X (j, p.2))) p.1
  have hcompat : (Polynomial.mapRingHom (algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m))).comp
      toUniR1.toRingHom = toUniΩ.comp (evalRowsLtOmega (Polynomial K) m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C, Polynomial.coe_mapRingHom]
      dsimp only [toUniR1, toUniΩ]
      rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply (Polynomial K) (R1 (Polynomial K) m) (Polynomial (R1 (Polynomial K) m)),
        Polynomial.algebraMap_eq, Polynomial.map_C,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (R1 (Polynomial K) m) (Omega (Polynomial K) m)]
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom]
      rcases p with ⟨j, r⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [evalRowsLtOmega_X_last]
        dsimp only [toUniR1, toUniΩ]
        rw [MvPolynomial.aeval_X, Fin.lastCases_last, MvPolynomial.eval₂Hom_X',
          Polynomial.map_pow, Polynomial.map_X]
      · rw [evalRowsLtOmega_X_castSucc]
        dsimp only [toUniR1, toUniΩ]
        rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc, Polynomial.map_C, MvPolynomial.eval₂Hom_C]
  -- Every coefficient `n` of `toUniR1 (chowForm)` has `polyZDeg ≤ t`!
  have htoUniR1_zdeg : ∀ n : ℕ, polyZDeg ((toUniR1 (chowForm h𝔭 hdim)).coeff n) ≤ t := by
    have hpoly_sum : ∀ {s : Finset ((Fin (m + 1) × Fin 4) →₀ ℕ)}
        (f : ((Fin (m + 1) × Fin 4) →₀ ℕ) → R1 (Polynomial K) m),
        (∀ u ∈ s, polyZDeg (f u) ≤ t) → polyZDeg (∑ u ∈ s, f u) ≤ t := by
      intro s f hf
      rw [polyZDeg_le_iff]
      intro e
      change ((MvPolynomial.lcoeff (Polynomial K) e) (∑ u ∈ s, f u)).natDegree ≤ t
      rw [map_sum]
      refine (Polynomial.natDegree_sum_le s _).trans ?_
      refine Finset.sup_le fun u hu => ?_
      dsimp only [Function.comp_apply]
      rw [MvPolynomial.lcoeff_apply]
      exact (coeff_natDegree_le_polyZDeg (f u) e).trans (hf u hu)
    intro n
    conv_lhs => rw [(chowForm h𝔭 hdim).as_sum, map_sum]
    change polyZDeg ((Polynomial.lcoeff (R1 (Polynomial K) m) n) (∑ u ∈ _, _)) ≤ t
    rw [map_sum]
    refine hpoly_sum _ fun u hu => ?_
    rw [Polynomial.lcoeff_apply]
    have hmon : toUniR1 (MvPolynomial.monomial u ((chowForm h𝔭 hdim).coeff u)) =
        Polynomial.C (MvPolynomial.C ((chowForm h𝔭 hdim).coeff u) *
          ∏ p ∈ (Finset.univ : Finset (Fin m × Fin 4)),
            MvPolynomial.X p ^ u (p.1.castSucc, p.2)) *
          Polynomial.X ^ (∑ r : Fin 4, u (Fin.last m, r) * r.val) := by
      rw [MvPolynomial.monomial_eq, map_mul]
      have hC : toUniR1 (MvPolynomial.C ((chowForm h𝔭 hdim).coeff u)) =
          Polynomial.C (MvPolynomial.C ((chowForm h𝔭 hdim).coeff u)) := by
        dsimp only [toUniR1]
        rw [MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply (Polynomial K) (R1 (Polynomial K) m)
            (Polynomial (R1 (Polynomial K) m)), Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      rw [hC, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        map_prod, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
      have hlt : (∏ j : Fin m, ∏ r : Fin 4, toUniR1 (MvPolynomial.X (j.castSucc, r) ^ u (j.castSucc, r))) =
          Polynomial.C (∏ p : Fin m × Fin 4, MvPolynomial.X p ^ u (p.1.castSucc, p.2)) := by
        rw [Fintype.prod_prod_type, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [map_pow, map_pow]
        dsimp only [toUniR1]
        rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc]
      have hlast : (∏ r : Fin 4, toUniR1 (MvPolynomial.X (Fin.last m, r) ^ u (Fin.last m, r))) =
          Polynomial.X ^ (∑ r : Fin 4, u (Fin.last m, r) * r.val) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [map_pow]
        dsimp only [toUniR1]
        rw [MvPolynomial.aeval_X, Fin.lastCases_last, ← pow_mul, mul_comm]
      rw [hlt, hlast, ← mul_assoc, ← Polynomial.C_mul]
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [polyZDeg_le_iff]
      intro e
      have hmono_eq : MvPolynomial.C ((chowForm h𝔭 hdim).coeff u) *
          ∏ p : Fin m × Fin 4, MvPolynomial.X p ^ u (p.1.castSucc, p.2) =
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun p : Fin m × Fin 4 => u (p.1.castSucc, p.2))
            ((chowForm h𝔭 hdim).coeff u) := by
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rfl
      rw [hmono_eq, MvPolynomial.coeff_monomial]
      split_ifs
      · exact coeff_natDegree_le_polyZDeg (chowForm h𝔭 hdim) u
      · simp
    · simp [polyZDeg_zero]
  -- Now apply `kronecker_dedekind_prod` under `invEmb`-algebra!
  set f : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m) →
      Polynomial (Omega (Polynomial K) m) := fun σ =>
    ∑ r : Fin 4, Polynomial.C (betaPoint h𝔭 hdim σ r) * Polynomial.X ^ r.val
  have hf_img : toUniΩ (evalRowsLtOmega (Polynomial K) m (chowForm h𝔭 hdim)) =
      Polynomial.C (algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim)) *
        ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m), f σ := by
    rw [chowForm_splits h𝔭 hdim, map_mul]
    dsimp only [toUniΩ]
    rw [MvPolynomial.eval₂Hom_C, splitProd, map_prod]
    refine congr_arg
      (Polynomial.C (algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim)) * ·)
      (Finset.prod_congr rfl fun σ _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, mul_comm]
  have hkd_inv : ∀ k : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m) → Fin 4,
      @IsIntegral (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _
        (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
        (zΩ⁻¹ ^ t * algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim) *
          ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
            betaPoint h𝔭 hdim σ (k σ)) := by
    intro k
    have hint_coeffs : ∀ n : ℕ,
        @IsIntegral (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _
          (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
          ((Polynomial.C (zΩ⁻¹ ^ t *
              algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim)) *
            ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m), f σ).coeff n) := by
      intro n
      rw [map_mul, mul_assoc, Polynomial.coeff_C_mul, ← hf_img]
      have h1 := RingHom.congr_fun hcompat (chowForm h𝔭 hdim)
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom] at h1
      rw [← h1, Polynomial.coeff_map]
      exact hinv_mem (htoUniR1_zdeg n)
    have hprod := @kronecker_dedekind_prod (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _ _ _
      (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
      Finset.univ
      (zΩ⁻¹ ^ t * algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim))
      f hint_coeffs (fun σ => (k σ).val)
    have hf_coeff : ∀ σ, (f σ).coeff (k σ).val = betaPoint h𝔭 hdim σ (k σ) := by
      intro σ
      change (Polynomial.lcoeff (Omega (Polynomial K) m) (k σ).val) (f σ) = _
      dsimp only [f]
      rw [map_sum, Finset.sum_eq_single (k σ)]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro r _ hne
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hne' : (k σ).val ≠ r.val := fun h0 => hne (Fin.ext h0.symm)
        exact ite_eq_right_iff.mpr fun h0 => (hne' h0).elim
      · intro hnot; exact (hnot (Finset.mem_univ (k σ))).elim
    simpa [hf_coeff] using hprod
  -- Step 2: `zΩ⁻¹ ^ N * algebraMap R₁ Ω (resultant ...)` is `invEmb`-integral over `R₁`!
  have hres_inv_int :
      @IsIntegral (R1 (Polynomial K) m) (Omega (Polynomial K) m) _ _
        (((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)).toAlgebra)
        (zΩ⁻¹ ^ N * algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m)
          (resultant h𝔭 hdim hQ_hom)) := by
    rw [resultant_algebraMap_Omega h𝔭 hdim hQ_hom]
    have hQ_eval : ∀ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
        MvPolynomial.eval₂ (algebraMap (Polynomial K) (Omega (Polynomial K) m))
          (betaPoint h𝔭 hdim σ) Q =
          ∑ e ∈ Q.support, algebraMap (Polynomial K) (Omega (Polynomial K) m) (Q.coeff e) *
            ∏ r : Fin 4, betaPoint h𝔭 hdim σ r ^ e r := fun σ =>
      MvPolynomial.eval₂_eq' (algebraMap (Polynomial K) (Omega (Polynomial K) m))
        (betaPoint h𝔭 hdim σ) Q
    simp_rw [hQ_eval]
    rw [Finset.prod_sum, ← mul_assoc, Finset.mul_sum]
    refine isIntegral_hom_sum ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m))
      _ _ fun E hE => ?_
    have hE_mem : ∀ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
        E σ (Finset.mem_univ σ) ∈ Q.support := fun σ =>
      Finset.mem_pi.mp hE σ (Finset.mem_univ σ)
    let eOf : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m) → (Fin 4 →₀ ℕ) :=
      fun σ => E σ (Finset.mem_univ σ)
    have hcoords : ∀ σ, ∃ coords : Fin D → Fin 4,
        ∏ r : Fin 4, betaPoint h𝔭 hdim σ r ^ eOf σ r =
          ∏ j : Fin D, betaPoint h𝔭 hdim σ (coords j) := by
      intro σ
      have hdeg : ∑ r : Fin 4, eOf σ r = D := by
        have h1 := hQ_hom (Finsupp.mem_support_iff.mp (hE_mem σ))
        have h2 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (eOf σ) = ∑ r : Fin 4, eOf σ r := by
          rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
          simp
        exact h2.symm.trans h1
      obtain ⟨coords, hc⟩ := exists_fin_coords_zdeg hdeg
      exact ⟨coords, hc (betaPoint h𝔭 hdim σ)⟩
    let cOf : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m) → Fin D → Fin 4 :=
      fun σ => Classical.choose (hcoords σ)
    have hcOf_spec : ∀ σ, ∏ r : Fin 4, betaPoint h𝔭 hdim σ r ^ eOf σ r =
        ∏ j : Fin D, betaPoint h𝔭 hdim σ (cOf σ j) := fun σ =>
      Classical.choose_spec (hcoords σ)
    have hcard : Fintype.card (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m) = d := by
      rw [AlgHom.card (E1 (Polynomial K) m) (L1 𝔭 m) (Omega (Polynomial K) m),
        ← chowDeg_eq_finrank h𝔭 hdim]
    have hrewrite :
        zΩ⁻¹ ^ N * (algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim)) ^ D *
          ∏ σ ∈ Finset.univ.attach,
            algebraMap (Polynomial K) (Omega (Polynomial K) m) (Q.coeff (E σ.1 σ.2)) *
              ∏ r : Fin 4, betaPoint h𝔭 hdim σ.1 r ^ E σ.1 σ.2 r =
        (∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
          (zΩ⁻¹ ^ T * algebraMap (Polynomial K) (Omega (Polynomial K) m) (Q.coeff (eOf σ)))) *
        (∏ j : Fin D,
          (zΩ⁻¹ ^ t * algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (chowLead h𝔭 hdim) *
            ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
              betaPoint h𝔭 hdim σ (cOf σ j))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
        hcard, Finset.prod_attach Finset.univ (fun σ =>
          algebraMap (Polynomial K) (Omega (Polynomial K) m) (Q.coeff (eOf σ))),
        Finset.prod_attach Finset.univ (fun σ => ∏ r : Fin 4, betaPoint h𝔭 hdim σ r ^ eOf σ r)]
      have hswap : (∏ j : Fin D, ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
            betaPoint h𝔭 hdim σ (cOf σ j)) =
          ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial K) m] Omega (Polynomial K) m),
            ∏ r : Fin 4, betaPoint h𝔭 hdim σ r ^ eOf σ r := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun σ _ => (hcOf_spec σ).symm
      rw [hswap, mul_pow, ← pow_mul, ← pow_mul]
      have hNpow : zΩ⁻¹ ^ N = zΩ⁻¹ ^ (t * D) * zΩ⁻¹ ^ (T * d) := by
        rw [← pow_add]; congr 1; dsimp only [N]; ring
      rw [hNpow]
      ring
    rw [hrewrite]
    refine isIntegral_hom_mul ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m)) ?_ ?_
    · refine isIntegral_hom_prod ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m))
        _ _ fun σ _ => ?_
      have hC : algebraMap (Polynomial K) (Omega (Polynomial K) m) (Q.coeff (eOf σ)) =
          algebraMap (R1 (Polynomial K) m) (Omega (Polynomial K) m) (MvPolynomial.C (Q.coeff (eOf σ))) := by
        rw [IsScalarTower.algebraMap_apply (Polynomial K) (R1 (Polynomial K) m) (Omega (Polynomial K) m)]
        rfl
      rw [hC]
      refine hinv_mem (M := T) (g := MvPolynomial.C (Q.coeff (eOf σ))) ?_
      rw [polyZDeg_C]
      exact coeff_natDegree_le_polyZDeg Q (eOf σ)
    · refine isIntegral_hom_prod ((algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).comp (invEmb K m))
        _ _ fun j _ => hkd_inv (fun σ => cOf σ j)
  -- Step 3: Pull back to `E₁` and apply `invE1` to get `zE1 ^ N * invEmb R ∈ R₁`!
  have hE1_int : IsIntegral (R1 (Polynomial K) m)
      (zE1 K m ^ N * invEmb K m (resultant h𝔭 hdim hQ_hom)) := by
    obtain ⟨p, hp_monic, hp_root⟩ := hres_inv_int
    refine ⟨p, hp_monic, ?_⟩
    have h0 : Polynomial.eval₂ (invEmb K m)
        ((zE1 K m)⁻¹ ^ N * algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m)
          (resultant h𝔭 hdim hQ_hom)) p = 0 := by
      apply (algebraMap (E1 (Polynomial K) m) (Omega (Polynomial K) m)).injective
      rw [map_zero, Polynomial.hom_eval₂, map_mul, map_pow, map_inv₀,
        ← IsScalarTower.algebraMap_apply (R1 (Polynomial K) m) (E1 (Polynomial K) m) (Omega (Polynomial K) m)]
      exact hp_root
    have h1 := congr_arg invE1 h0
    rw [map_zero, Polynomial.hom_eval₂, map_mul, map_pow, map_inv₀, hinvE1_z, inv_inv,
      hinvE1_eq] at h1
    have hcomp : invE1.comp (invEmb K m) = algebraMap (R1 (Polynomial K) m) (E1 (Polynomial K) m) :=
      RingHom.ext hinvE1_invEmb
    rw [hcomp] at h1
    exact h1
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hE1_int
  -- Step 4: Multiply `algebraMap R₁ E₁ h = zE1 ^ N * invEmb R` by `zE1 ^ M` (`M = polyZDeg R`)!
  set R := resultant h𝔭 hdim hQ_hom
  set M := polyZDeg R
  have heq_R1 : MvPolynomial.C (Polynomial.X ^ M) * h =
      MvPolynomial.C (Polynomial.X ^ N) * revZ M R := by
    apply IsFractionRing.injective (R1 (Polynomial K) m) (E1 (Polynomial K) m)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hh, ← zE1_pow_mul_invEmb K m (le_refl M)]
    change zE1 K m ^ M * (zE1 K m ^ N * invEmb K m R) = zE1 K m ^ N * (zE1 K m ^ M * invEmb K m R)
    ring
  -- Compare `z`-coefficients for every monomial `e` of `R`!
  rw [polyZDeg_le_iff]
  intro e
  by_contra hgt
  push Not at hgt
  set n := (R.coeff e).natDegree
  have hn_le_M : n ≤ M := coeff_natDegree_le_polyZDeg R e
  have hRe_ne : R.coeff e ≠ 0 := by
    intro h0
    have hn0 : n = 0 := by dsimp only [n]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hce := congr_arg (fun q : Polynomial K => q.coeff (N + (M - n)))
    (congr_arg (fun g : R1 (Polynomial K) m => g.coeff e) heq_R1)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, revZ_coeff] at hce
  have hlhs0 : (Polynomial.X ^ M * h.coeff e).coeff (N + (M - n)) = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun hge => (by omega : False).elim
  have hrhs_ne : (Polynomial.X ^ N * revPoly M (R.coeff e)).coeff (N + (M - n)) ≠ 0 := by
    rw [add_comm N (M - n), Polynomial.coeff_X_pow_mul, revPoly_coeff_sub hn_le_M hn_le_M]
    exact Polynomial.leadingCoeff_ne_zero.mpr hRe_ne
  exact hrhs_ne (hce.symm.trans hlhs0)

end ResultantZDeg

end Nesterenko1996.ChowForm
