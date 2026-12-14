import Mathlib
import Conjectures.Erdos.P1083.Part001

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PowerFree.DegreeBudgets
noncomputable section
namespace OAI
universe u
open scoped BigOperators
open Matrix
open scoped BigOperators
namespace QuarticPowerFree
section
open MvPolynomial
open scoped BigOperators
theorem minimal_prime_separators {R ι : Type*} [CommRing R] [Fintype ι]
    (J : Ideal R) (P : ι → Ideal R) (hP : ∀ i, P i ∈ J.minimalPrimes)
    (hPi : Function.Injective P) :
    ∃ b : ι → R, (∀ i, b i ∉ P i) ∧ (∀ i j, i ≠ j → b i ∈ P j) := by
  classical
  have hex : ∀ i j : ι, i ≠ j → ∃ a : R, a ∈ P j ∧ a ∉ P i := by
    intro i j hij
    by_contra hh
    have hji : P j ≤ P i := by
      intro a ha
      by_contra hn
      exact hh ⟨a,ha,hn⟩
    have he : P i = P j := le_antisymm ((hP i).2 (hP j).1 hji) hji
    exact hij (hPi he)
  choose a ha using hex
  let b : ι → R := fun i => ∏ j : {j : ι // i ≠ j}, a i j j.property
  refine ⟨b,?_,?_⟩
  · intro i
    have : (P i).IsPrime := (hP i).isPrime
    simp only [b, Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and, not_exists]
    intro j
    exact (ha i j j.property).2
  · intro i j hij
    have : (P j).IsPrime := (hP j).isPrime
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨⟨j,hij⟩,Finset.mem_univ _,(ha i j hij).1⟩
theorem component_hilbert_sum_le_shift {n : ℕ} {K ι : Type*} [Field K] [Fintype ι]
    (J : Ideal (MvPolynomial (Fin n) K))
    (P : ι → Ideal (MvPolynomial (Fin n) K)) (hPr : ∀ i, (P i).IsPrime)
    (hJP : ∀ i, J ≤ P i) (b : ι → MvPolynomial (Fin n) K)
    (hb : ∀ i, b i ∉ P i) (hsep : ∀ i j, i ≠ j → b i ∈ P j)
    (B T : ℕ) (hB : ∀ i, (b i).totalDegree ≤ B) :
    (∑ i, Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K (P i)).toLinearMap)) ≤
      Module.finrank K ((totalSpace (T+B)).map (Ideal.Quotient.mkₐ K J).toLinearMap) := by
  classical
  let V := fun i => (totalSpace T).map (Ideal.Quotient.mkₐ K (P i)).toLinearMap
  let W := (totalSpace (T+B)).map (Ideal.Quotient.mkₐ K J).toLinearMap
  let f : ∀ i, totalSpace (σ := Fin n) (K := K) T →ₗ[K] V i := fun i =>
    { toFun := fun x => ⟨Ideal.Quotient.mk (P i) x.val, ⟨x.val,x.property,rfl⟩⟩
      map_add' := by intros; ext; simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact (Ideal.Quotient.mkₐ K (P i)).toLinearMap.map_smul c x.val }
  have hf : ∀ i, LinearMap.range (f i) = ⊤ := by
    intro i
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,p,hp,hpy⟩
    exact ⟨⟨p,hp⟩,Subtype.ext hpy⟩
  let (i : ι) : Module.Free K (V i) := Module.Free.of_divisionRing K (V i)
  let (i : ι) : Module.Projective K (V i) := Module.Projective.of_free
  choose l hl using fun i => (f i).exists_rightInverse_of_surjective (hf i)
  have hli : ∀ i (x : V i), Ideal.Quotient.mk (P i) (l i x).val = x.val := by
    intro i x
    exact congrArg Subtype.val (LinearMap.congr_fun (hl i) x)
  let L : (∀ i, V i) →ₗ[K] W :=
    { toFun := fun x => ⟨Ideal.Quotient.mk J (∑ i, b i * (l i (x i)).val), by
        refine ⟨∑ i, b i * (l i (x i)).val, ?_, rfl⟩
        apply Submodule.sum_mem
        intro i _
        apply mem_totalSpace.mpr
        exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hB i)
          (mem_totalSpace.mp (l i (x i)).property)).trans_eq (Nat.add_comm B T))⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Pi.add_apply, map_add, AddMemClass.coe_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp only [Pi.smul_apply, map_smul, SetLike.val_smul, mul_smul_comm,
          ← Finset.smul_sum]
        exact (Ideal.Quotient.mkₐ K J).toLinearMap.map_smul c _ }
  have hL : Function.Injective L := by
    intro x y hxy
    funext i
    have : (P i).IsPrime := hPr i
    apply Subtype.ext
    have hh := congrArg (fun z : W => Ideal.Quotient.factor (hJP i) z.val) hxy
    change Ideal.Quotient.mk (P i) (∑ j, b j * (l j (x j)).val) =
      Ideal.Quotient.mk (P i) (∑ j, b j * (l j (y j)).val) at hh
    have hs (z : ∀ j, V j) : Ideal.Quotient.mk (P i) (∑ j, b j * (l j (z j)).val) =
        Ideal.Quotient.mk (P i) (b i) * (z i).val := by
      rw [map_sum, Finset.sum_eq_single i, map_mul, hli]
      · intro j _ hji
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hsep j i hji),zero_mul]
      · simp
    rw [hs, hs] at hh
    exact mul_left_cancel₀ (fun hz => hb i (Ideal.Quotient.eq_zero_iff_mem.mp hz)) hh
  let := totalSpace_finite (n := n) (K := K) T
  let := totalSpace_finite (n := n) (K := K) (T+B)
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hL
theorem component_hilbert_coeff_sum_le {n h : ℕ} {K ι : Type*} [Field K] [Fintype ι]
    (J : Ideal (MvPolynomial (Fin n) K))
    (P : ι → Ideal (MvPolynomial (Fin n) K)) (hPr : ∀ i, P i ∈ J.minimalPrimes)
    (hPi : Function.Injective P) (D : Polynomial ℚ) (S : ι → Polynomial ℚ)
    (hD : ∀ᶠ T : ℕ in Filter.atTop,
      (Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap) : ℚ) = D.eval (T : ℚ))
    (hS : ∀ i, ∀ᶠ T : ℕ in Filter.atTop,
      (Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K (P i)).toLinearMap) : ℚ) = (S i).eval (T : ℚ))
    (hdD : D.natDegree ≤ h) (hdS : ∀ i, (S i).natDegree ≤ h) :
    ∑ i, (S i).coeff h ≤ D.coeff h := by
  classical
  obtain ⟨b,hb,hsep⟩ := minimal_prime_separators J P hPr hPi
  let B := Finset.univ.sup (fun i => (b i).totalDegree)
  have hB : ∀ i, (b i).totalDegree ≤ B := fun i => Finset.le_sup (f := fun i => (b i).totalDegree) (Finset.mem_univ i)
  have hsum : (∑ i, S i).natDegree ≤ h :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => hdS i)
  have hshift : (Polynomial.taylor (B : ℚ) D).natDegree ≤ h := by simpa using hdD
  have hDT : ∀ᶠ T : ℕ in Filter.atTop,
      (Module.finrank K ((totalSpace (T+B)).map (Ideal.Quotient.mkₐ K J).toLinearMap) : ℚ) =
        D.eval ((T+B : ℕ) : ℚ) := by
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hD
    exact Filter.eventually_atTop.mpr ⟨N,fun T hT => hN (T+B) (by omega)⟩
  have hle : ∀ᶠ T : ℕ in Filter.atTop,
      (∑ i, S i).eval (T : ℚ) ≤ (Polynomial.taylor (B : ℚ) D).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_all.mpr hS,hDT] with T hs hd
    rw [Polynomial.eval_finsetSum,Polynomial.taylor_eval,← Nat.cast_add,← hd]
    simp_rw [← hs]
    exact_mod_cast component_hilbert_sum_le_shift J P (fun i => (hPr i).isPrime)
      (fun i => (hPr i).le) b hb hsep B T hB
  have hc := coeff_le_of_eventually_nat_eval_le (∑ i, S i) (Polynomial.taylor (B : ℚ) D)
    h hsum hshift hle
  rw [coeff_taylor_high D (B : ℚ) h hdD] at hc
  simpa only [Polynomial.finsetSum_coeff] using hc
theorem polynomial_eq_of_eventually_nat_eval_eq (P Q : Polynomial ℚ)
    (he : ∀ᶠ T : ℕ in Filter.atTop, P.eval (T : ℚ) = Q.eval (T : ℚ)) : P = Q := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ici_infinite N).image (Nat.cast_injective (R := ℚ)).injOn).mono
  rintro _ ⟨T,hT,rfl⟩
  exact hN T hT
noncomputable def coordinateHilbert {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Polynomial ℚ :=
  (coordinate_hilbert_eventually_polynomial I).choose
noncomputable def affineDimension {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : ℕ := (coordinateHilbert I).natDegree
noncomputable def affineDegree {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : ℚ :=
  ((affineDimension I).factorial : ℚ) * (coordinateHilbert I).coeff (affineDimension I)
theorem coordinateHilbert_eventually {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : ∀ᶠ T : ℕ in Filter.atTop,
    (Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K I).toLinearMap) : ℚ) =
      (coordinateHilbert I).eval (T : ℚ) := by
  obtain ⟨N,hN⟩ := (coordinate_hilbert_eventually_polynomial I).choose_spec.2
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩
theorem one_le_affineDegree {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) : 1 ≤ affineDegree I := by
  obtain ⟨P,_,_,_,hc,N,hN⟩ := coordinate_hilbert_degree_independent I hI
  have he : P = coordinateHilbert I := by
    apply polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [Filter.eventually_atTop.mpr ⟨N,hN⟩,coordinateHilbert_eventually I] with T hp hq
    exact hp.symm.trans hq
  rw [he] at hc
  have hf : (0 : ℚ) < ((affineDimension I).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  calc
    1 = ((affineDimension I).factorial : ℚ) * ((affineDimension I).factorial : ℚ)⁻¹ :=
      (mul_inv_cancel₀ hf.ne').symm
    _ ≤ affineDegree I := mul_le_mul_of_nonneg_left hc hf.le
theorem proper_cut_component_dimension {n h : ℕ} {K : Type u} [Field K]
    (I Q : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] [Q.IsPrime]
    (p : MvPolynomial (Fin n) K) (hp : p ∉ I)
    (hQ : Q ∈ (I ⊔ Ideal.span {p}).minimalPrimes) (hd : affineDimension I = h+1) :
    affineDimension Q = h :=
  proper_cut_hilbert_purity I Q p hp hQ _ _ _ (coordinateHilbert_eventually I)
    (coordinateHilbert_eventually _) (coordinateHilbert_eventually Q) hd
theorem proper_cut_sum_affineDegree_le {n h : ℕ} {K : Type u} {ι : Type*}
    [Field K] [Fintype ι] (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (p : MvPolynomial (Fin n) K) (hp : p ∉ I) (hd : affineDimension I = h+1)
    (Q : ι → Ideal (MvPolynomial (Fin n) K))
    (hQ : ∀ i, Q i ∈ (I ⊔ Ideal.span {p}).minimalPrimes) (hQi : Function.Injective Q) :
    ∑ i, affineDegree (Q i) ≤ (p.totalDegree : ℚ) * affineDegree I := by
  classical
  let J := I ⊔ Ideal.span {p}
  have hdim : ∀ i, affineDimension (Q i) = h := by
    intro i
    let := (hQ i).isPrime
    exact proper_cut_component_dimension I (Q i) p hp (hQ i) hd
  have hj := proper_cut_hilbert_polynomial I p hp (coordinateHilbert I) (coordinateHilbert J)
    ((coordinateHilbert_eventually I).mono (fun _ ht => ht.symm))
    ((coordinateHilbert_eventually J).mono (fun _ ht => ht.symm)) h hd.le
  have hc := component_hilbert_coeff_sum_le J Q hQ hQi (coordinateHilbert J)
    (fun i => coordinateHilbert (Q i)) (coordinateHilbert_eventually J)
    (fun i => coordinateHilbert_eventually (Q i)) hj.1 (fun i => (hdim i).le)
  have hf : (0 : ℚ) ≤ (h.factorial : ℚ) := Nat.cast_nonneg _
  calc
    ∑ i, affineDegree (Q i) = (h.factorial : ℚ) * ∑ i, (coordinateHilbert (Q i)).coeff h := by
      simp only [affineDegree, hdim, Finset.mul_sum]
    _ ≤ (h.factorial : ℚ) * (coordinateHilbert J).coeff h := mul_le_mul_of_nonneg_left hc hf
    _ ≤ (h.factorial : ℚ) * ((p.totalDegree : ℚ) * (h+1) * (coordinateHilbert I).coeff (h+1)) :=
      mul_le_mul_of_nonneg_left hj.2 hf
    _ = (p.totalDegree : ℚ) * affineDegree I := by
      rw [affineDegree, hd, Nat.factorial_succ]
      push_cast
      ring
theorem proper_cut_component_card_le {n h : ℕ} {K : Type u} {ι : Type*}
    [Field K] [Fintype ι] (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (p : MvPolynomial (Fin n) K) (hp : p ∉ I) (hd : affineDimension I = h+1)
    (Q : ι → Ideal (MvPolynomial (Fin n) K))
    (hQ : ∀ i, Q i ∈ (I ⊔ Ideal.span {p}).minimalPrimes) (hQi : Function.Injective Q) :
    (Fintype.card ι : ℚ) ≤ (p.totalDegree : ℚ) * affineDegree I := by
  have hi : (Fintype.card ι : ℚ) ≤ ∑ i, affineDegree (Q i) := by
    calc
      (Fintype.card ι : ℚ) = ∑ _i : ι, (1 : ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_affineDegree (Q i) (hQ i).isPrime.ne_top
  exact hi.trans (proper_cut_sum_affineDegree_le I p hp hd Q hQ hQi)
end
open MvPolynomial
def DeterminedInDegree {σ ι K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (z : ι → σ → ℤ) (D : ℕ) : Prop :=
  ∀ p : MvPolynomial σ K, p.totalDegree ≤ D →
    ((∀ i, eval (fun l => (z i l : K)) p = 0) ↔ p ∈ I)
theorem totalDegree_map_ringEquiv {σ K : Type*} [CommSemiring K]
    (τ : K ≃+* K) (p : MvPolynomial σ K) :
    (MvPolynomial.map τ.toRingHom p).totalDegree = p.totalDegree := by
  classical
  simp only [totalDegree, support_map_of_injective p (f := τ.toRingHom) τ.injective]
theorem eval_integer_point_map {σ K : Type*} [CommRing K]
    (τ : K ≃+* K) (p : MvPolynomial σ K) (z : σ → ℤ) :
    eval (fun i => (z i : K)) (MvPolynomial.map τ.toRingHom p) =
      τ (eval (fun i => (z i : K)) p) := by
  rw [eval_map]
  change eval₂ τ.toRingHom (fun i => (z i : K)) p =
    τ.toRingHom (eval₂ (RingHom.id K) (fun i => (z i : K)) p)
  simpa only [RingHom.comp_id, map_intCast] using
    (hom_eval₂ p (RingHom.id K) τ.toRingHom (fun i => (z i : K))).symm
theorem determined_equations_invariant {σ ι K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (z : ι → σ → ℤ) (D : ℕ)
    (h : DeterminedInDegree I z D) (τ : K ≃+* K)
    (p : MvPolynomial σ K) (hp : p.totalDegree ≤ D) :
    MvPolynomial.map τ.toRingHom p ∈ I ↔ p ∈ I := by
  rw [← h _ (by simpa only [totalDegree_map_ringEquiv] using hp), ← h p hp]
  simp only [eval_integer_point_map, map_eq_zero_iff τ τ.injective]
theorem bounded_cut_or_determined {σ ι K : Type*}
    [Fintype σ] [Fintype ι] [Field K] [CharZero K]
    (I : Ideal (MvPolynomial σ K)) (z : ι → σ → ℤ)
    (hzI : ∀ p ∈ I, ∀ i, eval (fun l => (z i l : K)) p = 0)
    (D : ℕ) (H : ℝ) (hH : 1 ≤ H) (hz : ∀ i l, |(z i l : ℝ)| ≤ H) :
    (∃ G : MvPolynomial σ ℤ,
      G.totalDegree ≤ D ∧
      (∀ m, |((G.coeff m : ℤ) : ℝ)| ≤
        integralKernelHeight ((D + Fintype.card σ).choose (Fintype.card σ)) (H^D)) ∧
      (∀ i, eval (z i) G = 0) ∧ MvPolynomial.map (Int.castRingHom K) G ∉ I) ∨
    DeterminedInDegree I z D := by
  classical
  obtain ⟨G,hdeg,hheight,hvan,hspan⟩ :=
    exists_bounded_degree_vanishing_polynomials (F := K) z H hH hz D
  by_cases hGI : ∀ a, MvPolynomial.map (Int.castRingHom K) (G a) ∈ I
  · right
    intro p hp
    constructor
    · intro hvanp
      exact (Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact hGI a) :
        Submodule.span K (Set.range (fun a => MvPolynomial.map (Int.castRingHom K) (G a))) ≤
          I.restrictScalars K) (hspan p hp hvanp)
    · exact hzI p
  · left
    obtain ⟨a,ha⟩ := not_forall.mp hGI
    exact ⟨G a,hdeg a,hheight a,hvan a,ha⟩
end QuarticPowerFree
end OAI
end

-- DistinctDistances.Foundations.Affine
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
structure AffineVariety (n : ℕ) where
  ideal : Ideal (Poly n)
  isRadical : ideal.IsRadical
namespace AffineVariety
variable {n : ℕ}
theorem ext {V W : AffineVariety n} (h : V.ideal = W.ideal) : V = W := by
  cases V
  cases W
  cases h
  rfl
def points (V : AffineVariety n) : Set (Point n) := MvPolynomial.zeroLocus ℂ V.ideal
instance : Membership (Point n) (AffineVariety n) := ⟨fun V x => x ∈ V.points⟩
def ofIdeal (I : Ideal (Poly n)) : AffineVariety n := ⟨I.radical, I.radical_isRadical⟩
theorem vanishingIdeal_isRadical (T : Set (Point n)) :
    (MvPolynomial.vanishingIdeal ℂ T).IsRadical := by
  intro f hf x hx
  obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp hf
  have hz : (MvPolynomial.aeval x f) ^ r = 0 := by
    simpa using hr x hx
  exact eq_zero_of_pow_eq_zero hz
def closure (T : Set (Point n)) : AffineVariety n :=
  ⟨MvPolynomial.vanishingIdeal ℂ T, vanishingIdeal_isRadical T⟩
def empty : AffineVariety n := ofIdeal ⊤
def whole : AffineVariety n := ofIdeal ⊥
def IsIrreducible (V : AffineVariety n) : Prop := V.ideal.IsPrime
def IsComponentOf (V : AffineVariety n) (I : Ideal (Poly n)) : Prop :=
  V.ideal ∈ I.minimalPrimes
abbrev Component (V : AffineVariety n) := {P : Ideal (Poly n) // P ∈ V.ideal.minimalPrimes}
def Component.variety {V : AffineVariety n} (W : V.Component) : AffineVariety n :=
  ⟨W.val, W.property.isPrime.isRadical⟩
theorem Component.irreducible {V : AffineVariety n} (W : V.Component) :
    W.variety.IsIrreducible := W.property.isPrime
noncomputable instance componentFinite (V : AffineVariety n) : Fintype V.Component :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) V.ideal).fintype
noncomputable abbrev hilbertPolynomial (V : AffineVariety n) : Polynomial ℚ :=
  OAI.QuarticPowerFree.coordinateHilbert V.ideal
noncomputable abbrev dimension (V : AffineVariety n) : ℕ :=
  OAI.QuarticPowerFree.affineDimension V.ideal
noncomputable abbrev degree (V : AffineVariety n) : ℚ :=
  OAI.QuarticPowerFree.affineDegree V.ideal
noncomputable abbrev restrictionSpace (V : AffineVariety n) (D : ℕ) :
    Submodule ℂ (Poly n ⧸ V.ideal) :=
  (OAI.QuarticPowerFree.totalSpace D).map (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap
instance restrictionSpace_finite (V : AffineVariety n) (D : ℕ) :
    Module.Finite ℂ (V.restrictionSpace D) := by
  letI := OAI.QuarticPowerFree.totalSpace_finite (n := n) (K := ℂ) D
  infer_instance
noncomputable def hilbert (V : AffineVariety n) (D : ℕ) : ℕ :=
  Module.finrank ℂ (V.restrictionSpace D)
def IsPure (V : AffineVariety n) (k : ℕ) : Prop :=
  ∀ W : V.Component, W.variety.dimension = k
def Subvariety (V W : AffineVariety n) : Prop := W.ideal ≤ V.ideal
def intersection (V W : AffineVariety n) : AffineVariety n := ofIdeal (V.ideal ⊔ W.ideal)
def union (V W : AffineVariety n) : AffineVariety n :=
  ⟨V.ideal ⊓ W.ideal, V.isRadical.inf W.isRadical⟩
def cut (V : AffineVariety n) (f : Poly n) : AffineVariety n :=
  ofIdeal (V.ideal ⊔ Ideal.span {f})
def DefinedInDegree (V : AffineVariety n) (L : ℕ) : Prop :=
  ∃ E : Set (Poly n), (∀ f ∈ E, f.totalDegree ≤ L) ∧
    (Ideal.span E).radical = V.ideal
@[simp] theorem vanishingIdeal_points (V : AffineVariety n) :
    MvPolynomial.vanishingIdeal ℂ V.points = V.ideal := by
  exact (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical V.ideal).trans V.isRadical.radical
@[simp] theorem points_ofIdeal (I : Ideal (Poly n)) :
    (ofIdeal I).points = MvPolynomial.zeroLocus ℂ I := by
  apply le_antisymm
  · exact MvPolynomial.zeroLocus_anti_mono Ideal.le_radical
  · intro x hx f hf
    exact MvPolynomial.radical_le_vanishingIdeal_zeroLocus I hf x hx
theorem subset_closure (T : Set (Point n)) : T ⊆ (closure T).points :=
  MvPolynomial.zeroLocus_vanishingIdeal_le T
theorem subvariety_iff_points_subset (V W : AffineVariety n) :
    V.Subvariety W ↔ V.points ⊆ W.points := by
  constructor
  · exact MvPolynomial.zeroLocus_anti_mono
  · intro h
    have hi := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) h
    simpa only [vanishingIdeal_points, Subvariety] using hi
theorem points_eq_iff (V W : AffineVariety n) : V.points = W.points ↔ V = W := by
  constructor
  · intro h
    apply ext
    simpa only [vanishingIdeal_points] using congrArg (MvPolynomial.vanishingIdeal ℂ) h
  · rintro rfl
    rfl
theorem points_components (V : AffineVariety n) :
    V.points = ⋃ W : V.Component, W.variety.points := by
  ext x
  constructor
  · intro hx
    have hle : V.ideal ≤ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n)) := by
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).2 (hx f hf)
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
    refine Set.mem_iUnion.mpr ⟨⟨P, hP⟩, ?_⟩
    change x ∈ MvPolynomial.zeroLocus ℂ P
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).1 (hPx hf)
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨W, hxW⟩ := hx
    change x ∈ MvPolynomial.zeroLocus ℂ W.val at hxW
    change x ∈ MvPolynomial.zeroLocus ℂ V.ideal
    have hrad : sInf V.ideal.minimalPrimes = V.ideal := by
      rw [Ideal.sInf_minimalPrimes, V.isRadical.radical]
    have hle : V.ideal ≤ W.val := by
      calc
        V.ideal = sInf V.ideal.minimalPrimes := hrad.symm
        _ ≤ W.val := sInf_le W.property
    intro f hf
    exact hxW f (hle hf)
theorem hilbert_eventually (V : AffineVariety n) :
    ∀ᶠ D : ℕ in Filter.atTop, (V.hilbert D : ℚ) = V.hilbertPolynomial.eval (D : ℚ) :=
  OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal
theorem one_le_degree (V : AffineVariety n) (hV : V.ideal ≠ ⊤) : 1 ≤ V.degree :=
  OAI.QuarticPowerFree.one_le_affineDegree V.ideal hV
theorem points_nonempty_of_isIrreducible (V : AffineVariety n)
    (hV : V.IsIrreducible) : V.points.Nonempty := by
  by_contra h
  have hEmpty : V.points = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have htop : V.ideal = ⊤ := by
    rw [← V.vanishingIdeal_points, hEmpty, MvPolynomial.vanishingIdeal_empty]
  exact hV.ne_top htop
theorem hilbert_mono (V W : AffineVariety n) (h : V.Subvariety W) (D : ℕ) :
    V.hilbert D ≤ W.hilbert D :=
  OAI.QuarticPowerFree.quotient_hilbert_le W.ideal V.ideal h D
end AffineVariety
noncomputable def hilbertOfSet {n : ℕ} (T : Set (Point n)) (D : ℕ) : ℕ :=
  (AffineVariety.closure T).hilbert D
def envelope {n : ℕ} (T : Set (Point n)) (D : ℕ) : AffineVariety n :=
  AffineVariety.ofIdeal (Ideal.span {f : Poly n |
    f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D})
theorem envelope_hilbert {n : ℕ} (T : Set (Point n)) (D : ℕ) :
    (envelope T D).hilbert D = hilbertOfSet T D := by
  classical
  let W := envelope T D
  let V := AffineVariety.closure T
  let I := MvPolynomial.vanishingIdeal ℂ T
  have hgen : Ideal.span {f : Poly n | f ∈ I ∧ f.totalDegree ≤ D} ≤ I :=
    Ideal.span_le.mpr fun _ hf => hf.1
  have hIrad : I.IsRadical := AffineVariety.vanishingIdeal_isRadical T
  have hle : W.ideal ≤ V.ideal := by
    change (Ideal.span {f : Poly n | f ∈ I ∧ f.totalDegree ≤ D}).radical ≤ I
    exact hIrad.radical_le_iff.mpr hgen
  let φ : (Poly n ⧸ W.ideal) →ₗ[ℂ] (Poly n ⧸ V.ideal) :=
    (Ideal.Quotient.factorₐ ℂ hle).toLinearMap
  have hφ_mk (p : Poly n) :
      φ ((Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p) =
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap p := by
    simp [φ]
  let e : W.restrictionSpace D →ₗ[ℂ] V.restrictionSpace D :=
    { toFun := fun x => ⟨φ x.val, by
        rcases x.property with ⟨p, hp, hpx⟩
        refine ⟨p, hp, ?_⟩
        calc
          (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap p =
              φ ((Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p) := (hφ_mk p).symm
          _ = φ x.val := congrArg φ hpx
      ⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact φ.map_add x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact φ.map_smul c x.val }
  have hzero : ∀ x : W.restrictionSpace D, e x = 0 → x = 0 := by
    intro x hx
    rcases x.property with ⟨p, hp, hpx⟩
    have hφzero : φ x.val = 0 := by
      simpa [e] using congrArg Subtype.val hx
    have hpzero : (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap p = 0 := by
      calc
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap p =
            φ ((Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p) := (hφ_mk p).symm
        _ = φ x.val := congrArg φ hpx
        _ = 0 := hφzero
    have hpV : p ∈ V.ideal := Ideal.Quotient.eq_zero_iff_mem.mp hpzero
    have hpT : p ∈ I := by simpa [V, AffineVariety.closure, I] using hpV
    have hpdeg : p.totalDegree ≤ D := OAI.QuarticPowerFree.mem_totalSpace.mp hp
    have hpgen : p ∈ {f : Poly n | f ∈ I ∧ f.totalDegree ≤ D} := ⟨hpT, hpdeg⟩
    have hpW : p ∈ W.ideal := by
      change p ∈ (Ideal.span {f : Poly n | f ∈ I ∧ f.totalDegree ≤ D}).radical
      exact Ideal.le_radical (Ideal.subset_span hpgen)
    apply Subtype.ext
    calc
      x.val = (Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p := hpx.symm
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpW
  have hinj : Function.Injective e := by
    intro x y hxy
    have heqzero : e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hxy0 : x - y = 0 := hzero (x - y) heqzero
    exact sub_eq_zero.mp hxy0
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨p, hp, hpy⟩ := y.property
    let x : W.restrictionSpace D :=
      ⟨(Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p, ⟨p, hp, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    calc
      φ ((Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap p) =
          (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap p := hφ_mk p
      _ = y.val := hpy
  change Module.finrank ℂ (W.restrictionSpace D) = Module.finrank ℂ (V.restrictionSpace D)
  exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq
namespace AffineFamily
variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (AffineVariety n)
def IsPure (F : Family n) (k : ℕ) : Prop :=
  ∀ V ∈ F, V.IsIrreducible ∧ V.dimension = k
noncomputable def degree (F : Family n) : ℚ := ∑ V ∈ F, V.degree
def locus (F : Family n) : AffineVariety n :=
  AffineVariety.ofIdeal (⨅ V ∈ F, V.ideal)
noncomputable def hilbert (F : Family n) (D : ℕ) : ℕ := (locus F).hilbert D
def ComponentsDefinedInDegree (F : Family n) (L : ℕ) : Prop :=
  ∃ E : Set (Poly n), (∀ f ∈ E, f.totalDegree ≤ L) ∧
    ∀ V ∈ F, V.IsComponentOf (Ideal.span E)
theorem points_locus (F : Family n) :
    (locus F).points = ⋃ V ∈ F, V.points := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hnot' : ¬ ∃ V : AffineVariety n, ∃ (_ : V ∈ F), x ∈ V.points := by
      simpa only [Set.mem_iUnion] using hnot
    have hchoose : ∀ V ∈ F, ∃ f : Poly n, f ∈ V.ideal ∧ MvPolynomial.aeval x f ≠ 0 := by
      intro V hV
      have hVnot : x ∉ V.points := by
        intro hxV
        exact hnot' ⟨V, ⟨hV, hxV⟩⟩
      have hnotforall : ¬ ∀ f, f ∈ V.ideal → MvPolynomial.aeval x f = 0 := by
        simpa [AffineVariety.points, MvPolynomial.mem_zeroLocus_iff] using hVnot
      push Not at hnotforall
      exact hnotforall
    let g : AffineVariety n → Poly n := fun V =>
      if hV : V ∈ F then Classical.choose (hchoose V hV) else 1
    have hg : ∀ V, V ∈ F → g V ∈ V.ideal ∧ MvPolynomial.aeval x (g V) ≠ 0 := by
      intro V hV
      simpa [g, hV] using Classical.choose_spec (hchoose V hV)
    let p : Poly n := ∏ V ∈ F, g V
    have hp : p ∈ ⨅ V ∈ F, V.ideal := by
      simp only [Ideal.mem_iInf]
      intro V hV
      dsimp [p]
      rw [← Finset.mul_prod_erase F g hV]
      exact Ideal.mul_mem_right _ V.ideal (hg V hV).1
    have hpx : MvPolynomial.aeval x p ≠ 0 := by
      dsimp [p]
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro V hV
      exact (hg V hV).2
    have hxzero : MvPolynomial.aeval x p = 0 := by
      have hx' : ∀ q ∈ (⨅ V ∈ F, V.ideal), MvPolynomial.aeval x q = 0 := by
        simpa [locus, AffineVariety.points_ofIdeal] using hx
      exact hx' p hp
    exact hpx hxzero
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨V, hV, hxV⟩ := hx
    have hle : (⨅ W ∈ F, W.ideal) ≤ V.ideal := iInf₂_le V hV
    have hxinf : x ∈ MvPolynomial.zeroLocus ℂ (⨅ W ∈ F, W.ideal) :=
      MvPolynomial.zeroLocus_anti_mono hle hxV
    simpa [locus, AffineVariety.points_ofIdeal] using hxinf
private theorem prime_same_dimension_eq {n k : ℕ}
    (I J : Ideal (Poly n)) [I.IsPrime] [J.IsPrime]
    (hIJ : I ≤ J)
    (hI : OAI.QuarticPowerFree.affineDimension I = k)
    (hJ : OAI.QuarticPowerFree.affineDimension J = k) : I = J := by
  classical
  by_contra hne
  have hlt : I < J := lt_of_le_of_ne hIJ hne
  obtain ⟨p, hpJ, hpI⟩ := SetLike.exists_of_lt hlt
  have hcut : I ⊔ Ideal.span {p} ≤ J :=
    sup_le hIJ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ))
  let P := OAI.QuarticPowerFree.coordinateHilbert I
  let Q := OAI.QuarticPowerFree.coordinateHilbert (I ⊔ Ideal.span {p})
  have hP : ∀ᶠ T : ℕ in Filter.atTop,
      P.eval (T : ℚ) =
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ I).toLinearMap) : ℚ) := by
    exact (OAI.QuarticPowerFree.coordinateHilbert_eventually I).mono
      (fun _ h => h.symm)
  have hQ : ∀ᶠ T : ℕ in Filter.atTop,
      Q.eval (T : ℚ) =
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ (I ⊔ Ideal.span {p})).toLinearMap) : ℚ) := by
    exact (OAI.QuarticPowerFree.coordinateHilbert_eventually _).mono
      (fun _ h => h.symm)
  have hI' : P.natDegree = k := by
    simpa [P, OAI.QuarticPowerFree.affineDimension] using hI
  by_cases hk : k = 0
  · have hcutInfo := OAI.QuarticPowerFree.proper_cut_hilbert_polynomial
      I p hpI P Q hP hQ 0 (by rw [hI', hk]; omega)
    have hcoeffP : P.coeff 1 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hI', hk]
      omega
    have hcoeffQ : Q.coeff 0 ≤ 0 := by
      simpa [hcoeffP] using hcutInfo.2
    have hcutDim : OAI.QuarticPowerFree.affineDimension
        (I ⊔ Ideal.span {p}) = 0 := by
      have hQdim : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hcutInfo.1
      simpa [Q, OAI.QuarticPowerFree.affineDimension] using hQdim
    have hcutProper : I ⊔ Ideal.span {p} ≠ ⊤ := by
      intro htop
      have htopJ : (⊤ : Ideal (Poly n)) ≤ J := htop ▸ hcut
      exact Ideal.IsPrime.ne_top' (top_le_iff.mp htopJ)
    have hdegreeQ : OAI.QuarticPowerFree.affineDegree
        (I ⊔ Ideal.span {p}) = Q.coeff 0 := by
      simp [OAI.QuarticPowerFree.affineDegree, Q, hcutDim]
    have hpositive := OAI.QuarticPowerFree.one_le_affineDegree
      (I ⊔ Ideal.span {p}) hcutProper
    rw [hdegreeQ] at hpositive
    have : (1 : ℚ) ≤ 0 := hpositive.trans hcoeffQ
    norm_num at this
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let d := k - 1
    have hdegP : P.natDegree ≤ d + 1 := by
      rw [hI']
      omega
    have hcutInfo := OAI.QuarticPowerFree.proper_cut_hilbert_polynomial
      I p hpI P Q hP hQ d hdegP
    have hnon : ∀ᶠ T : ℕ in Filter.atTop,
        0 ≤ (OAI.QuarticPowerFree.coordinateHilbert J).eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J] with T hT
      rw [← hT]
      positivity
    have hle : ∀ᶠ T : ℕ in Filter.atTop,
        (OAI.QuarticPowerFree.coordinateHilbert J).eval (T : ℚ) ≤ Q.eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J,
        OAI.QuarticPowerFree.coordinateHilbert_eventually (I ⊔ Ideal.span {p})]
        with T hJT hQT
      rw [← hJT, ← hQT]
      exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le
        (I ⊔ Ideal.span {p}) J hcut T
    have hdimJ : (OAI.QuarticPowerFree.coordinateHilbert J).natDegree ≤ d := by
      exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _
        hnon hle).trans hcutInfo.1
    have hJ' : (OAI.QuarticPowerFree.coordinateHilbert J).natDegree = k := by
      simpa [OAI.QuarticPowerFree.affineDimension] using hJ
    have : k ≤ d := by omega
    dsimp [d] at this
    omega
theorem prime_same_dimension_eq_of_le {n k : ℕ}
    (I J : Ideal (Poly n)) [I.IsPrime] [J.IsPrime]
    (hIJ : I ≤ J)
    (hI : OAI.QuarticPowerFree.affineDimension I = k)
    (hJ : OAI.QuarticPowerFree.affineDimension J = k) : I = J :=
  prime_same_dimension_eq I J hIJ hI hJ
private theorem locus_ideal_eq_iInf (F : Family n) :
    (locus F).ideal = ⨅ V ∈ F, V.ideal := by
  classical
  have hrad : (⨅ V ∈ F, V.ideal).IsRadical := by
    apply Ideal.isRadical_iInf
    intro V
    apply Ideal.isRadical_iInf
    intro _
    exact V.isRadical
  simpa [locus, AffineVariety.ofIdeal] using hrad.radical
private theorem hilbert_locus_le_sum (F : Family n) (D : ℕ) :
    (locus F).hilbert D ≤ ∑ V ∈ F, V.hilbert D := by
  classical
  let ι : Type := {V : AffineVariety n // V ∈ F}
  letI : Fintype ι := Fintype.ofFinset F (fun _ => Iff.rfl)
  let J : Ideal (Poly n) := ⨅ V ∈ F, V.ideal
  have hW : (locus F).ideal = J := by
    simpa [J] using locus_ideal_eq_iInf F
  have hle (i : ι) : (locus F).ideal ≤ i.val.ideal := by
    rw [hW]
    change (⨅ V ∈ F, V.ideal) ≤ i.val.ideal
    exact iInf₂_le i.val i.property
  let φ (i : ι) :
      (Poly n ⧸ (locus F).ideal) →ₗ[ℂ] (Poly n ⧸ i.val.ideal) :=
    (Ideal.Quotient.factorₐ ℂ (hle i)).toLinearMap
  have hφ_mk (i : ι) (p : Poly n) :
      φ i ((Ideal.Quotient.mkₐ ℂ (locus F).ideal).toLinearMap p) =
        (Ideal.Quotient.mkₐ ℂ i.val.ideal).toLinearMap p := by
    simp [φ]
  let fᵢ (i : ι) : (locus F).restrictionSpace D →ₗ[ℂ] i.val.restrictionSpace D :=
    { toFun := fun x => ⟨φ i x.val, by
        rcases x.property with ⟨p, hp, hpx⟩
        refine ⟨p, hp, ?_⟩
        calc
          (Ideal.Quotient.mkₐ ℂ i.val.ideal).toLinearMap p = φ i
              ((Ideal.Quotient.mkₐ ℂ (locus F).ideal).toLinearMap p) :=
                (hφ_mk i p).symm
          _ = φ i x.val := congrArg (φ i) hpx
      ⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (φ i).map_add x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact (φ i).map_smul c x.val }
  let f : (locus F).restrictionSpace D →ₗ[ℂ] ∀ i : ι, i.val.restrictionSpace D :=
    { toFun := fun x i => fᵢ i x
      map_add' := by
        intro x y
        funext i
        exact (fᵢ i).map_add x y
      map_smul' := by
        intro c x
        funext i
        exact (fᵢ i).map_smul c x }
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x.property with ⟨p, hp, hpx⟩
    rcases y.property with ⟨q, hq, hqy⟩
    have hmem : p - q ∈ J := by
      change p - q ∈ (⨅ V ∈ F, V.ideal)
      simp only [Ideal.mem_iInf]
      intro V hV
      let i : ι := ⟨V, hV⟩
      have hi : φ i x.val = φ i y.val := by
        have h := congrArg (fun z => (z i).val) hxy
        exact h
      rw [← hpx, ← hqy, hφ_mk i p, hφ_mk i q] at hi
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem p q).mp hi
    have hmemW : p - q ∈ (locus F).ideal := by
      rw [hW]
      exact hmem
    apply Subtype.ext
    calc
      x.val = (Ideal.Quotient.mkₐ ℂ (locus F).ideal).toLinearMap p := hpx.symm
      _ = (Ideal.Quotient.mkₐ ℂ (locus F).ideal).toLinearMap q :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem p q).2 hmemW
      _ = y.val := hqy
  letI (i : ι) : Module.Free ℂ (i.val.restrictionSpace D) :=
    Module.Free.of_divisionRing ℂ (i.val.restrictionSpace D)
  have hfin : Module.finrank ℂ ((locus F).restrictionSpace D) ≤
      ∑ i : ι, Module.finrank ℂ (i.val.restrictionSpace D) := by
    simpa only [Module.finrank_pi_fintype] using
      (LinearMap.finrank_le_finrank_of_injective hf)
  change Module.finrank ℂ ((locus F).restrictionSpace D) ≤
    ∑ V ∈ F, Module.finrank ℂ (V.restrictionSpace D)
  rw [← Finset.sum_coe_sort (s := F)
    (f := fun V => Module.finrank ℂ (V.restrictionSpace D))]
  exact hfin
theorem hilbert_le_sum (F : Family n) (D : ℕ) :
    hilbert F D ≤ ∑ V ∈ F, V.hilbert D := hilbert_locus_le_sum F D
theorem degree_locus (F : Family n) (k : ℕ) (hF : IsPure F k) :
    (locus F).degree = degree F := by
  classical
  by_cases hFempty : F = ∅
  · subst F
    have htop : (locus (∅ : Family n)).ideal = ⊤ := by
      simp [locus, AffineVariety.ofIdeal]
    have hpoly : OAI.QuarticPowerFree.coordinateHilbert (⊤ : Ideal (Poly n)) = 0 := by
      apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually
        (⊤ : Ideal (Poly n))] with T hT
      have hzero : Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ (⊤ : Ideal (Poly n))).toLinearMap) = 0 := by
        have hmk : (Ideal.Quotient.mkₐ ℂ (⊤ : Ideal (Poly n))).toLinearMap = 0 := by
          ext p
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)
        rw [hmk]
        simp
      rw [hzero] at hT
      simpa using hT.symm
    have hdegreeTop : OAI.QuarticPowerFree.affineDegree (⊤ : Ideal (Poly n)) = 0 := by
      simp [OAI.QuarticPowerFree.affineDegree, OAI.QuarticPowerFree.affineDimension, hpoly]
    simp only [degree, Finset.sum_empty]
    change OAI.QuarticPowerFree.affineDegree ((locus (∅ : Family n)).ideal) = 0
    rw [htop]
    exact hdegreeTop
  · let ι : Type := {V : AffineVariety n // V ∈ F}
    letI : Fintype ι := Fintype.ofFinset F (fun _ => Iff.rfl)
    have hι : Nonempty ι := by
      obtain ⟨V, hV⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      exact ⟨⟨V, hV⟩⟩
    let J : Ideal (Poly n) := (locus F).ideal
    have hJ : J = ⨅ V ∈ F, V.ideal := by
      simpa [J] using (locus_ideal_eq_iInf F)
    let P : ι → Ideal (Poly n) := fun i => i.val.ideal
    have hPprime (i : ι) : (P i).IsPrime := (hF i.val i.property).1
    have hPdim (i : ι) : OAI.QuarticPowerFree.affineDimension (P i) = k := by
      simpa [P, AffineVariety.dimension] using (hF i.val i.property).2
    have hJP (i : ι) : J ≤ P i := by
      rw [hJ]
      exact iInf₂_le i.val i.property
    have hPinj : Function.Injective P := by
      intro i j hij
      apply Subtype.ext
      exact AffineVariety.ext hij
    have hmin (i : ι) : P i ∈ J.minimalPrimes := by
      letI : (P i).IsPrime := hPprime i
      obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le (hJP i)
      have hQprime : Q.IsPrime := hQ.isPrime
      letI : Q.IsPrime := hQprime
      have hcontained : ∃ j : ι, P j ≤ Q := by
        by_contra hn
        have hchoose : ∀ j : ι, ∃ a : Poly n, a ∈ P j ∧ a ∉ Q := by
          intro j
          by_contra hh
          have hle : P j ≤ Q := by
            intro a ha
            by_contra hna
            exact hh ⟨a, ha, hna⟩
          exact hn ⟨j, hle⟩
        choose a ha using hchoose
        have hprodJ : (∏ j : ι, a j) ∈ J := by
          rw [hJ]
          simp only [Ideal.mem_iInf]
          intro V hV
          let j : ι := ⟨V, hV⟩
          rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j)]
          exact Ideal.mul_mem_right _ V.ideal (ha j).1
        have hprodNotQ : (∏ j : ι, a j) ∉ Q := by
          simp only [Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and, not_exists]
          exact fun j => (ha j).2
        exact hprodNotQ (hQ.le hprodJ)
      obtain ⟨j, hjQ⟩ := hcontained
      letI : (P j).IsPrime := hPprime j
      have hji : P j ≤ P i := hjQ.trans hQle
      have hsame := prime_same_dimension_eq (P j) (P i) hji (hPdim j) (hPdim i)
      have hji' : j = i := hPinj hsame
      subst j
      have hle : P i ≤ Q := by simpa using hjQ
      have hEq : P i = Q := le_antisymm hle hQle
      rw [hEq]
      exact hQ
    let PJ : Polynomial ℚ := OAI.QuarticPowerFree.coordinateHilbert J
    let Q : ι → Polynomial ℚ := fun i => OAI.QuarticPowerFree.coordinateHilbert (P i)
    let S : Polynomial ℚ := ∑ i : ι, Q i
    have hPJev : ∀ᶠ T : ℕ in Filter.atTop,
        ((locus F).hilbert T : ℚ) = PJ.eval (T : ℚ) := by
      simpa [PJ, J, AffineVariety.hilbertPolynomial] using
        (AffineVariety.hilbert_eventually (locus F))
    have hQev (i : ι) : ∀ᶠ T : ℕ in Filter.atTop,
        (i.val.hilbert T : ℚ) = (Q i).eval (T : ℚ) := by
      simpa [Q, P, AffineVariety.hilbertPolynomial] using
        (AffineVariety.hilbert_eventually i.val)
    have hUpperEval : ∀ᶠ T : ℕ in Filter.atTop,
        PJ.eval (T : ℚ) ≤ S.eval (T : ℚ) := by
      filter_upwards [hPJev, Filter.eventually_all.mpr hQev] with T hJev hQall
      calc
        PJ.eval (T : ℚ) = ((locus F).hilbert T : ℚ) := hJev.symm
        _ ≤ ∑ i : ι, (i.val.hilbert T : ℚ) := by
          have hrank := hilbert_locus_le_sum F T
          rw [← Finset.sum_coe_sort (s := F)
            (f := fun V => V.hilbert T)] at hrank
          exact_mod_cast hrank
        _ = ∑ i : ι, (Q i).eval (T : ℚ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hQall i
        _ = S.eval (T : ℚ) := by simp [S, Polynomial.eval_finsetSum]
    have hSdegree : S.natDegree ≤ k := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      have hdim : (Q i).natDegree = k := by
        simpa [Q, P, OAI.QuarticPowerFree.affineDimension] using hPdim i
      exact hdim.le
    have hPJnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ PJ.eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J] with T hT
      rw [← hT]
      positivity
    have hPJdegree_le : PJ.natDegree ≤ k := by
      exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
        PJ S hPJnonneg hUpperEval).trans hSdegree
    have hsub (i : ι) : i.val.Subvariety (locus F) := by
      change (locus F).ideal ≤ i.val.ideal
      rw [locus_ideal_eq_iInf F]
      exact iInf₂_le i.val i.property
    have hmemberEval (i : ι) : ∀ᶠ T : ℕ in Filter.atTop,
        (Q i).eval (T : ℚ) ≤ PJ.eval (T : ℚ) := by
      filter_upwards [hQev i, hPJev] with T hQi hJev
      rw [← hQi, ← hJev]
      exact_mod_cast AffineVariety.hilbert_mono i.val (locus F) (hsub i) T
    have hmemberNonneg (i : ι) : ∀ᶠ T : ℕ in Filter.atTop,
        0 ≤ (Q i).eval (T : ℚ) := by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually (P i)] with T hT
      rw [← hT]
      positivity
    obtain ⟨i₀⟩ := hι
    have hk_le_PJ : k ≤ PJ.natDegree := by
      have hle := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
        (Q i₀) PJ (hmemberNonneg i₀) (hmemberEval i₀)
      have hdim : (Q i₀).natDegree = k := by
        simpa [Q, P, OAI.QuarticPowerFree.affineDimension] using hPdim i₀
      simpa [hdim] using hle
    have hPJdegree : PJ.natDegree = k := le_antisymm hPJdegree_le hk_le_PJ
    have hcoeffUpper : PJ.coeff k ≤ S.coeff k := by
      exact OAI.QuarticPowerFree.coeff_le_of_eventually_nat_eval_le
        PJ S k hPJdegree_le hSdegree hUpperEval
    have hD : ∀ᶠ T : ℕ in Filter.atTop,
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ J).toLinearMap) : ℚ) = PJ.eval (T : ℚ) := by
      exact OAI.QuarticPowerFree.coordinateHilbert_eventually J
    have hSeq (i : ι) : ∀ᶠ T : ℕ in Filter.atTop,
        (Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ (P i)).toLinearMap) : ℚ) = (Q i).eval (T : ℚ) := by
      exact OAI.QuarticPowerFree.coordinateHilbert_eventually (P i)
    have hQdegree (i : ι) : (Q i).natDegree ≤ k := by
      have hdim : (Q i).natDegree = k := by
        simpa [Q, P, OAI.QuarticPowerFree.affineDimension] using hPdim i
      exact hdim.le
    have hcoeffLower := OAI.QuarticPowerFree.component_hilbert_coeff_sum_le
      J P hmin hPinj PJ Q hD hSeq hPJdegree_le hQdegree
    have hScoeff : S.coeff k = ∑ i : ι, (Q i).coeff k := by
      simp [S, Polynomial.finsetSum_coeff]
    have hcoeffLower' : ∑ i : ι, (Q i).coeff k ≤ PJ.coeff k := hcoeffLower
    have hcoeffPJ : PJ.coeff k = ∑ i : ι, (Q i).coeff k := by
      apply le_antisymm
      · rw [← hScoeff]
        exact hcoeffUpper
      · exact hcoeffLower'
    have hdegreeSum : degree F = (k.factorial : ℚ) * ∑ i : ι, (Q i).coeff k := by
      unfold degree
      rw [← Finset.sum_coe_sort (s := F) (f := fun V => V.degree)]
      rw [Finset.mul_sum]
      congr 1
      funext i
      change OAI.QuarticPowerFree.affineDegree (P i) = _
      have hdim : (Q i).natDegree = k := by
        simpa [Q, P, OAI.QuarticPowerFree.affineDimension] using hPdim i
      rw [OAI.QuarticPowerFree.affineDegree]
      simp [OAI.QuarticPowerFree.affineDimension, hdim, Q, P]
    have hdimLocus : (locus F).dimension = k := by
      change PJ.natDegree = k
      exact hPJdegree
    calc
      (locus F).degree = (k.factorial : ℚ) * PJ.coeff k := by
        change (OAI.QuarticPowerFree.affineDimension (locus F).ideal).factorial *
          (OAI.QuarticPowerFree.coordinateHilbert (locus F).ideal).coeff
            (OAI.QuarticPowerFree.affineDimension (locus F).ideal) = _
        rw [show OAI.QuarticPowerFree.affineDimension (locus F).ideal = k by
          simpa [AffineVariety.dimension] using hdimLocus]
      _ = (k.factorial : ℚ) * ∑ i : ι, (Q i).coeff k := by rw [hcoeffPJ]
      _ = degree F := hdegreeSum.symm
end AffineFamily
end
end DistinctDistances
end

-- DistinctDistances.Bridges.Hypersurfaces
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem totalDegree_pos_of_not_isUnit {n : ℕ} (f : Poly n) (hf : f ≠ 0)
    (hunit : ¬ IsUnit f) : 0 < f.totalDegree := by
  by_contra h
  have hdeg : f.totalDegree = 0 := Nat.eq_zero_of_not_pos h
  have he : f = MvPolynomial.C (f.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc : f.coeff 0 ≠ 0 := by
    intro hz
    apply hf
    rw [he, hz, map_zero]
  apply hunit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
def primeHypersurface {n : ℕ} (f : Poly (n + 1))
    (hp : (Ideal.span {f}).IsPrime) : AffineVariety (n + 1) :=
  ⟨Ideal.span {f}, hp.isRadical⟩
theorem primeHypersurface_hilbertPolynomial {n : ℕ} (f : Poly (n + 1))
    (hp : (Ideal.span {f}).IsPrime) (hf : f ≠ 0) :
    (primeHypersurface f hp).hilbertPolynomial =
      OAI.QuarticPowerFree.hypersurfaceHilbertPolynomial n f.totalDegree := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [(primeHypersurface f hp).hilbert_eventually,
    Filter.eventually_ge_atTop f.totalDegree] with D hD hdeg
  exact hD.symm.trans (OAI.QuarticPowerFree.hypersurface_hilbert_polynomial f hf D hdeg)
theorem primeHypersurface_dimension {n : ℕ} (f : Poly (n + 1))
    (hp : (Ideal.span {f}).IsPrime) (hf : f ≠ 0) (hdeg : 0 < f.totalDegree) :
    (primeHypersurface f hp).dimension = n := by
  change (primeHypersurface f hp).hilbertPolynomial.natDegree = n
  rw [primeHypersurface_hilbertPolynomial f hp hf]
  apply le_antisymm (OAI.QuarticPowerFree.hypersurfaceHilbertPolynomial_degree n f.totalDegree)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [OAI.QuarticPowerFree.hypersurfaceHilbertPolynomial_coeff]
  exact div_ne_zero (by exact_mod_cast hdeg.ne') (by exact_mod_cast Nat.factorial_ne_zero n)
end
end DistinctDistances.Bridges
end

-- OAI.NumberTheory.PowerFree.PointInterpolation
noncomputable section
namespace OAI
universe u
open scoped BigOperators
open Matrix
open scoped BigOperators
namespace QuarticPowerFree
section
open MvPolynomial
open scoped BigOperators
end
section
open MvPolynomial
open scoped Classical
theorem affineDimension_independent_coordinates {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    ∃ j : Fin (affineDimension I) → Fin n,
      Function.Injective j ∧
      AlgebraicIndependent K (fun a => Ideal.Quotient.mk I (X (j a))) := by
  obtain ⟨P,j,hj,hi,_,N,hN⟩ := coordinate_hilbert_degree_independent I hI
  have he : P = coordinateHilbert I := by
    apply polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [Filter.eventually_atTop.mpr ⟨N,hN⟩,coordinateHilbert_eventually I] with T hp hq
    exact hp.symm.trans hq
  subst P
  exact ⟨j,hj,hi⟩
theorem determined_bounded_patch {n D : ℕ} {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hD : affineDegree I ≤ D) (z : ι → Fin n → ℤ)
    (hdet : DeterminedInDegree I z D)
    (hzI : ∀ p ∈ I, ∀ i, eval (fun l => (z i l : K)) p = 0)
    (H : ℝ) (hH : 1 ≤ H) (hz : ∀ i l, |(z i l : ℝ)| ≤ H) :
    ∃ J : Set (Fin n), Nat.card J = affineDimension I ∧
      ∃ G : ↥(Jᶜ) → MvPolynomial (Fin n) ℤ,
        (∀ i, (G i).totalDegree ≤ D) ∧
        (∀ i m, |(((G i).coeff m : ℤ) : ℝ)| ≤ integralKernelHeight ((D+n).choose n) (H^D)) ∧
        (∀ i, MvPolynomial.map (Int.castRingHom K) (G i) ∈ I) ∧
        Matrix.det (fun i l : ↥(Jᶜ) => pderiv l.val (MvPolynomial.map (Int.castRingHom K) (G i))) ∉ I := by
  obtain ⟨j,_,hj⟩ := affineDimension_independent_coordinates I (Ideal.IsPrime.ne_top inferInstance)
  obtain hc | hp := bounded_patch_or_cut I (coordinateHilbert I) le_rfl
    (coordinateHilbert_eventually I) hD j hj z hzI H hH hz
  · obtain ⟨G,hG,_,hvan,hnot⟩ := hc
    have hd : (MvPolynomial.map (Int.castRingHom K) G).totalDegree ≤ D := by
      simpa only [totalDegree, support_map_of_injective G (f := Int.castRingHom K) (Int.cast_injective (α := K))] using hG
    have hv : ∀ i, eval (fun l => (z i l : K)) (MvPolynomial.map (Int.castRingHom K) G) = 0 := by
      intro i
      have he := map_eval (Int.castRingHom K) (z i) G
      rw [hvan i, map_zero] at he
      exact he.symm
    exact (hnot ((hdet _ hd).mp hv)).elim
  · exact hp
theorem point_on_minimal_component {n : ℕ} {K : Type*} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (z : Fin n → K)
    (hz : ∀ p ∈ J, eval z p = 0) :
    ∃ Q ∈ J.minimalPrimes, ∀ p ∈ Q, eval z p = 0 := by
  let P := RingHom.ker (eval z)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le (show J ≤ P from hz)
  exact ⟨Q,hQ,fun p hp => hQP hp⟩
end
open MvPolynomial
theorem zeroDim_isMaximal {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : affineDimension I = 0) : I.IsMaximal := by
  have ht := hilbert_natDegree_eq_trdeg I (coordinateHilbert I) (coordinateHilbert_eventually I)
  change (affineDimension I : Cardinal) = _ at ht
  rw [hd, Nat.cast_zero] at ht
  let : Algebra.IsAlgebraic K (MvPolynomial (Fin n) K ⧸ I) := trdeg_eq_zero_iff.mp ht.symm
  exact Ideal.Quotient.maximal_of_isField I (isField_of_isIntegral_of_isField' (R := K)
    (S := MvPolynomial (Fin n) K ⧸ I) (Field.toIsField K))
theorem zeroDim_eq_point {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : affineDimension I = 0) (z : Fin n → K)
    (hz : ∀ p ∈ I, eval z p = 0) : I = RingHom.ker (eval z) := by
  apply (zeroDim_isMaximal I hd).eq_of_le (RingHom.ker_isPrime _).ne_top
  exact hz
theorem zeroDim_determined {n D : ℕ} {ι K : Type*} [Nonempty ι] [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : affineDimension I = 0) (z : ι → Fin n → ℤ)
    (hz : ∀ p ∈ I, ∀ i, eval (fun l => (z i l : K)) p = 0) : DeterminedInDegree I z D := by
  intro p _
  constructor
  · intro hp
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [zeroDim_eq_point I hd (fun l => (z i l : K)) (fun q hq => hz q hq i)]
    exact hp i
  · exact hz p
open MvPolynomial
open scoped BigOperators
open scoped Classical
structure IntegerPatch (n : ℕ) where
  free : Set (Fin n)
  equations : ↥(freeᶜ) → MvPolynomial (Fin n) ℤ
noncomputable def IntegerPatch.minor {n : ℕ} (P : IntegerPatch n) : MvPolynomial (Fin n) ℤ :=
  Matrix.det (fun i j : ↥(P.freeᶜ) => pderiv j.val (P.equations i))
def IntegerPatch.On {n : ℕ} {K : Type*} [Field K]
    (P : IntegerPatch n) (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  Nat.card P.free = affineDimension I ∧
  (∀ i, MvPolynomial.map (Int.castRingHom K) (P.equations i) ∈ I) ∧
  MvPolynomial.map (Int.castRingHom K) P.minor ∉ I
def IntegerPatch.Bounded {n : ℕ} (P : IntegerPatch n) (D : ℕ) (H : ℝ) : Prop :=
  ∃ d ≤ D, (∀ i, (P.equations i).totalDegree ≤ d) ∧
    ∀ i m, |(((P.equations i).coeff m : ℤ) : ℝ)| ≤
      integralKernelHeight ((d+n).choose n) (H^d)
def PointOn {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin n → ℤ) : Prop :=
  ∀ p ∈ I, eval (fun l => (z l : K)) p = 0
theorem IntegerPatch.Bounded.mono {n D E : ℕ} {P : IntegerPatch n} {H : ℝ}
    (h : P.Bounded D H) (hDE : D ≤ E) : P.Bounded E H := by
  obtain ⟨d,hd,hdeg,hheight⟩ := h
  exact ⟨d,hd.trans hDE,hdeg,hheight⟩
theorem map_integer_minor {n : ℕ} {K : Type*} [Field K] (P : IntegerPatch n) :
    MvPolynomial.map (Int.castRingHom K) P.minor =
      Matrix.det (fun i j : ↥(P.freeᶜ) => pderiv j.val
        (MvPolynomial.map (Int.castRingHom K) (P.equations i))) := by
  let M : Matrix ↥(P.freeᶜ) ↥(P.freeᶜ) (MvPolynomial (Fin n) ℤ) :=
    fun i j => pderiv j.val (P.equations i)
  have he := (MvPolynomial.map (Int.castRingHom K)).map_det M
  calc
    MvPolynomial.map (Int.castRingHom K) P.minor =
      Matrix.det (fun i j => MvPolynomial.map (Int.castRingHom K) (M i j)) := he
    _ = _ := by congr 1; funext i j; exact pderiv_map.symm
theorem determined_integer_patch {n D : ℕ} {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hD : affineDegree I ≤ D) (z : ι → Fin n → ℤ)
    (hdet : DeterminedInDegree I z D)
    (hzI : ∀ i, PointOn I (z i))
    (H : ℝ) (hH : 1 ≤ H) (hz : ∀ i l, |(z i l : ℝ)| ≤ H) :
    ∃ P : IntegerPatch n, P.On I ∧ P.Bounded D H := by
  obtain ⟨J,hJ,G,hdeg,hheight,hGI,hminor⟩ := determined_bounded_patch I hD z hdet
    (fun p hp i => hzI i p hp) H hH hz
  let P : IntegerPatch n := ⟨J,G⟩
  refine ⟨P,⟨hJ,hGI,?_⟩,D,le_rfl,hdeg,hheight⟩
  simpa only [map_integer_minor] using hminor
theorem IntegerPatch.minor_degree_le {n D : ℕ} {P : IntegerPatch n} {H : ℝ}
    (h : P.Bounded D H) : P.minor.totalDegree ≤ n * D := by
  obtain ⟨d,hd,hdeg,_⟩ := h
  apply (jacobian_minor_degree P.equations Subtype.val d hdeg).trans
  apply Nat.mul_le_mul
  · simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun x : Fin n => x ∈ P.freeᶜ)
  · exact (Nat.sub_le _ _).trans hd
theorem bounded_cut_components {n h e D : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (he : affineDegree I ≤ e) (p : MvPolynomial (Fin n) K)
    (hp : p ∉ I) (hpD : p.totalDegree ≤ D) (hd : affineDimension I = h+1) :
    ∃ Q : Finset (Ideal (MvPolynomial (Fin n) K)),
      Q.card ≤ D*e ∧
      (∀ J ∈ Q, J.IsPrime ∧ I ≤ J ∧ affineDimension J = h ∧ affineDegree J ≤ D*e) ∧
      (∀ z : Fin n → K, (∀ F ∈ I, eval z F = 0) → eval z p = 0 →
        ∃ J ∈ Q, ∀ F ∈ J, eval z F = 0) := by
  classical
  let J := I ⊔ Ideal.span {p}
  let Q := (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J).toFinset
  have hQ : ∀ q : Q, q.val ∈ J.minimalPrimes := fun q =>
    (Set.Finite.mem_toFinset _).mp q.property
  have hsum : ∑ q ∈ Q, affineDegree q ≤ (D*e : ℕ) := by
    calc
      ∑ q ∈ Q, affineDegree q ≤ (p.totalDegree : ℚ) * affineDegree I := by
        simpa only [Finset.univ_eq_attach, Finset.sum_attach] using
          proper_cut_sum_affineDegree_le I p hp hd (fun q : Q => q.val) hQ Subtype.val_injective
      _ ≤ (D : ℚ) * e := mul_le_mul (by exact_mod_cast hpD) he
        ((one_le_affineDegree I Ideal.IsPrime.ne_top').trans' zero_le_one) (Nat.cast_nonneg _)
      _ = (D*e : ℕ) := by norm_cast
  have hnonneg : ∀ q ∈ Q, (0 : ℚ) ≤ affineDegree q := fun q hq =>
    zero_le_one.trans (one_le_affineDegree q (hQ ⟨q,hq⟩).isPrime.ne_top)
  refine ⟨Q,?_,?_,?_⟩
  · have hc : (Q.card : ℚ) ≤ ∑ q ∈ Q, affineDegree q := by
      calc
        (Q.card : ℚ) = ∑ _q ∈ Q, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => one_le_affineDegree q (hQ ⟨q,hq⟩).isPrime.ne_top
    exact_mod_cast hc.trans hsum
  · intro q hq
    have hm := hQ ⟨q,hq⟩
    let := hm.isPrime
    refine ⟨hm.isPrime,?_,proper_cut_component_dimension I q p hp hm hd,?_⟩
    · exact le_sup_left.trans hm.1.2
    · simpa only [Nat.cast_mul] using (Finset.single_le_sum hnonneg hq).trans hsum
  · intro z hz hpz
    obtain ⟨q,hq,hzq⟩ := point_on_minimal_component J z (show J ≤ RingHom.ker (eval z) from
      sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpz)))
    exact ⟨q,(Set.Finite.mem_toFinset _).mpr hq,hzq⟩
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.IntegerPatches
noncomputable section
namespace OAI
universe u
open scoped BigOperators
open Matrix
open scoped BigOperators
namespace QuarticPowerFree
section
open MvPolynomial
open scoped Classical
theorem totalDegree_int_map {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (p : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.map (Int.castRingHom K) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective p (f := Int.castRingHom K)
    (Int.cast_injective (α := K))]
theorem eval_int_map {n : ℕ} {K : Type*} [Field K]
    (p : MvPolynomial (Fin n) ℤ) (z : Fin n → ℤ) :
    eval (fun l => (z l : K)) (MvPolynomial.map (Int.castRingHom K) p) = (eval z p : K) :=
  (map_eval (Int.castRingHom K) z p).symm
theorem integer_patch_step {n D : ℕ} {K : Type*} [Field K] [CharZero K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (hD : affineDegree I ≤ D)
    (S : Finset (Fin n → ℤ)) (hSI : ∀ z ∈ S, PointOn I z)
    (H : ℝ) (hH : 1 ≤ H) (hz : ∀ z ∈ S, ∀ l, |(z l : ℝ)| ≤ H) :
    ∃ p : MvPolynomial (Fin n) K, p ∉ I ∧ p.totalDegree ≤ (n+1)*D ∧
      ∃ L : List (IntegerPatch n), L.length ≤ 1 ∧
        (∀ P ∈ L, P.On I ∧ P.Bounded D H ∧
          DeterminedInDegree I (fun z : S => z.val) D) ∧
        ∀ z ∈ S, eval (fun l => (z l : K)) p = 0 ∨
          ∃ P ∈ L, eval z P.minor ≠ 0 := by
  obtain hc | hd := bounded_cut_or_determined I (fun z : S => z.val)
    (fun p hp z => hSI z.val z.property p hp) D H hH (fun z => hz z.val z.property)
  · obtain ⟨G,hG,_,hvan,hnot⟩ := hc
    refine ⟨MvPolynomial.map (Int.castRingHom K) G,hnot,?_,[],by simp,by simp,?_⟩
    · rw [totalDegree_int_map]
      exact hG.trans (Nat.le_mul_of_pos_left D (Nat.succ_pos n))
    · intro z hzs
      left
      rw [eval_int_map, hvan ⟨z,hzs⟩, Int.cast_zero]
  · obtain ⟨P,hPI,hP⟩ := determined_integer_patch I hD (fun z : S => z.val) hd
      (fun z => hSI z.val z.property) H hH (fun z => hz z.val z.property)
    refine ⟨MvPolynomial.map (Int.castRingHom K) P.minor,hPI.2.2,?_,[P],by simp,?_,?_⟩
    · rw [totalDegree_int_map]
      exact (P.minor_degree_le hP).trans (Nat.mul_le_mul_right D (Nat.le_succ n))
    · simpa using And.intro hPI (And.intro hP hd)
    · intro z _
      by_cases h : eval z P.minor = 0
      · left
        rw [eval_int_map,h,Int.cast_zero]
      · exact Or.inr ⟨P,by simp,h⟩
end
section
open MvPolynomial
open scoped Classical
def EquationLock {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℤ)) (D : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin n) K, p.totalDegree ≤ D →
    ((∀ z ∈ S, PointOn I z → eval (fun l => (z l : K)) p = 0) ↔ p ∈ I)
theorem PointOn.mono {n : ℕ} {K : Type*} [Field K]
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) {z : Fin n → ℤ}
    (hz : PointOn J z) : PointOn I z := fun p hp => hz p (hIJ hp)
theorem equationLock_of_determined {n D E : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℤ))
    (hS : ∀ z ∈ S, PointOn I z) (h : DeterminedInDegree I (fun z : S => z.val) D)
    (hED : E ≤ D) : EquationLock I S E := by
  intro p hp
  rw [← h p (hp.trans hED)]
  constructor
  · intro he z
    exact he z.val z.property (hS z.val z.property)
  · intro he z hz _
    exact he ⟨z,hz⟩
theorem EquationLock.of_filter {n D : ℕ} {K : Type*} [Field K]
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J)
    (S : Finset (Fin n → ℤ)) (h : EquationLock J (S.filter (PointOn I)) D) :
    EquationLock J S D := by
  intro p hp
  rw [← h p hp]
  constructor
  · intro he z hz hj
    exact he z (Finset.mem_filter.mp hz).1 hj
  · intro he z hz hj
    exact he z (Finset.mem_filter.mpr ⟨hz,hj.mono hIJ⟩) hj
def patchNextDegree (n D e : ℕ) : ℕ := ((n+1)*max e D)*e
def patchDegreeBudget (n D : ℕ) : ℕ → ℕ → ℕ
  | 0,e => max e D
  | h+1,e => max (max e D) (patchDegreeBudget n D h (patchNextDegree n D e))
def patchCountBudget (n D : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | h+1,e => 1+patchNextDegree n D e * patchCountBudget n D h (patchNextDegree n D e)
theorem le_patchDegreeBudget (n D h e : ℕ) : max e D ≤ patchDegreeBudget n D h e := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.le_max_left _ _
theorem one_le_patchCountBudget (n D h e : ℕ) : 1 ≤ patchCountBudget n D h e := by
  cases h <;> simp only [patchCountBudget] <;> omega
def GoodPatchPiece {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℤ))
    (D h B : ℕ) (H : ℝ) (C : Ideal (MvPolynomial (Fin n) K) × IntegerPatch n) : Prop :=
  C.1.IsPrime ∧ I ≤ C.1 ∧ affineDimension C.1 ≤ h ∧ affineDegree C.1 ≤ B ∧
    C.2.On C.1 ∧ C.2.Bounded B H ∧ EquationLock C.1 S D
def PatchPieceCovers {n : ℕ} {K : Type*} [Field K]
    (C : Ideal (MvPolynomial (Fin n) K) × IntegerPatch n) (z : Fin n → ℤ) : Prop :=
  PointOn C.1 z ∧ eval z C.2.minor ≠ 0
theorem zeroDim_patch_cover {n D : ℕ} {K : Type*} [Field K] [CharZero K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (hd : affineDimension I = 0)
    (hD : affineDegree I ≤ D) (S : Finset (Fin n → ℤ)) (hS : S.Nonempty)
    (hSI : ∀ z ∈ S, PointOn I z) (H : ℝ) (hH : 1 ≤ H)
    (hz : ∀ z ∈ S, ∀ l, |(z l : ℝ)| ≤ H) :
    ∃ P : IntegerPatch n, P.On I ∧ P.Bounded D H ∧
      EquationLock I S D ∧ ∀ z ∈ S, PatchPieceCovers (I,P) z := by
  let : Nonempty S := hS.to_subtype
  have hdet : DeterminedInDegree I (fun z : S => z.val) D :=
    zeroDim_determined I hd _ (fun p hp z => hSI z.val z.property p hp)
  obtain ⟨P,hPI,hP⟩ := determined_integer_patch I hD (fun z : S => z.val) hdet
    (fun z => hSI z.val z.property) H hH (fun z => hz z.val z.property)
  refine ⟨P,hPI,hP,equationLock_of_determined I S hSI hdet le_rfl,?_⟩
  intro z hzs
  refine ⟨hSI z hzs,?_⟩
  intro hzero
  apply hPI.2.2
  rw [zeroDim_eq_point I hd (fun l => (z l : K)) (hSI z hzs)]
  change eval (fun l => (z l : K)) (MvPolynomial.map (Int.castRingHom K) P.minor) = 0
  rw [eval_int_map,hzero,Int.cast_zero]
theorem list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem bounded_integer_patch_cover {n : ℕ} {K : Type u} [Field K] [CharZero K]
    (D h e : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : affineDimension I ≤ h) (he : affineDegree I ≤ e)
    (S : Finset (Fin n → ℤ)) (hSI : ∀ z ∈ S, PointOn I z)
    (H : ℝ) (hH : 1 ≤ H) (hz : ∀ z ∈ S, ∀ l, |(z l : ℝ)| ≤ H) :
    ∃ L : List (Ideal (MvPolynomial (Fin n) K) × IntegerPatch n),
      L.length ≤ patchCountBudget n D h e ∧
      (∀ C ∈ L, GoodPatchPiece I S D h (patchDegreeBudget n D h e) H C) ∧
      ∀ z ∈ S, ∃ C ∈ L, PatchPieceCovers C z := by
  classical
  induction h generalizing e I S with
  | zero =>
    by_cases hS : S.Nonempty
    · have hd : affineDimension I = 0 := Nat.eq_zero_of_le_zero hdim
      obtain ⟨P,hPI,hP,hl,hcov⟩ := zeroDim_patch_cover I hd
        (he.trans (by exact_mod_cast Nat.le_max_left e D)) S hS hSI H hH hz
      refine ⟨[(I,P)],by simp [patchCountBudget],?_,?_⟩
      · intro C hC
        have hC : C = (I,P) := by simpa using hC
        subst C
        refine ⟨inferInstance,le_rfl,hdim,?_,hPI,hP,?_⟩
        · exact he.trans (by exact_mod_cast Nat.le_max_left e D)
        · intro p hp
          exact hl p (hp.trans (Nat.le_max_right _ _))
      · intro z hzs
        exact ⟨(I,P),by simp,hcov z hzs⟩
    · refine ⟨[],by simp,by simp,?_⟩
      intro z hzs
      exact (hS ⟨z,hzs⟩).elim
  | succ h ih =>
    by_cases hS : S.Nonempty
    swap
    · refine ⟨[],by simp,by simp,?_⟩
      intro z hzs
      exact (hS ⟨z,hzs⟩).elim
    by_cases hd : affineDimension I = 0
    · obtain ⟨P,hPI,hP,hl,hcov⟩ := zeroDim_patch_cover I hd
        (he.trans (by exact_mod_cast Nat.le_max_left e D)) S hS hSI H hH hz
      have hB := le_patchDegreeBudget n D (h+1) e
      refine ⟨[(I,P)],?_,?_,?_⟩
      · simpa using one_le_patchCountBudget n D (h+1) e
      · intro C hC
        have hC : C = (I,P) := by simpa using hC
        subst C
        refine ⟨inferInstance,le_rfl,hdim,?_,hPI,hP.mono hB,?_⟩
        · exact he.trans (by exact_mod_cast (Nat.le_max_left e D).trans hB)
        · intro p hp
          exact hl p (hp.trans (Nat.le_max_right _ _))
      · intro z hzs
        exact ⟨(I,P),by simp,hcov z hzs⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hkh : k ≤ h := by omega
    obtain ⟨p,hp,hpD,L₀,hL₀,hgood₀,hcover₀⟩ := integer_patch_step I
      (he.trans (by exact_mod_cast Nat.le_max_left e D)) S hSI H hH hz
    let E := patchNextDegree n D e
    obtain ⟨Q,hcard,hQ,hcoverQ⟩ := bounded_cut_components I he p hp hpD hk
    let S' := fun q : Q => S.filter (PointOn q.val)
    have hc : ∀ q : Q, ∃ L : List (Ideal (MvPolynomial (Fin n) K) × IntegerPatch n),
        L.length ≤ patchCountBudget n D h E ∧
        (∀ C ∈ L, GoodPatchPiece q.val (S' q) D h (patchDegreeBudget n D h E) H C) ∧
        ∀ z ∈ S' q, ∃ C ∈ L, PatchPieceCovers C z := by
      intro q
      have hq := hQ q.val q.property
      let := hq.1
      apply ih E q.val (hq.2.2.1.le.trans hkh)
        (by simpa only [E,patchNextDegree,Nat.cast_mul] using hq.2.2.2) (S' q)
      · intro z hzs
        exact (Finset.mem_filter.mp hzs).2
      · intro z hzs
        exact hz z (Finset.mem_filter.mp hzs).1
    choose L hlen hgood hcover using hc
    let R := Q.attach.toList.flatMap L
    have hRlen : R.length ≤ Q.card * patchCountBudget n D h E := by
      simpa [R] using list_flatMap_length_le Q.attach.toList L (patchCountBudget n D h E)
        (fun q _ => hlen q)
    refine ⟨L₀.map (fun P => (I,P)) ++ R,?_,?_,?_⟩
    · simp only [List.length_append,List.length_map]
      exact (Nat.add_le_add hL₀ hRlen).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) 1)
    · intro C hC
      rcases List.mem_append.mp hC with hC | hC
      · obtain ⟨P,hPL,rfl⟩ := List.mem_map.mp hC
        obtain ⟨hPI,hP,hdet⟩ := hgood₀ P hPL
        have hB := le_patchDegreeBudget n D (h+1) e
        refine ⟨inferInstance,le_rfl,hdim,?_,hPI,hP.mono hB,?_⟩
        · exact he.trans (by exact_mod_cast (Nat.le_max_left e D).trans hB)
        · exact equationLock_of_determined I S hSI hdet (Nat.le_max_right _ _)
      · obtain ⟨q,_,hCL⟩ := List.mem_flatMap.mp hC
        obtain ⟨hpq,hIq,hdq,heq,hOn,hBound,hLock⟩ := hgood q C hCL
        have hB : patchDegreeBudget n D h E ≤ patchDegreeBudget n D (h+1) e := Nat.le_max_right _ _
        refine ⟨hpq,(hQ q.val q.property).2.1.trans hIq,hdq.trans (Nat.le_succ _),?_,
          hOn,hBound.mono hB,?_⟩
        · exact heq.trans (by exact_mod_cast hB)
        · exact hLock.of_filter hIq S
    · intro z hzs
      rcases hcover₀ z hzs with hpz | ⟨P,hPL,hPz⟩
      · obtain ⟨q,hq,hzq⟩ := hcoverQ (fun l => (z l : K)) (hSI z hzs) hpz
        obtain ⟨C,hCL,hCz⟩ := hcover ⟨q,hq⟩ z (Finset.mem_filter.mpr ⟨hzs,hzq⟩)
        refine ⟨C,List.mem_append_right _ ?_,hCz⟩
        exact List.mem_flatMap.mpr ⟨⟨q,hq⟩,by simp,hCL⟩
      · exact ⟨(I,P),List.mem_append_left _ (List.mem_map.mpr ⟨P,hPL,rfl⟩),hSI z hzs,hPz⟩
end
open MvPolynomial
open scoped Classical
def evaluationSpace {n : ℕ} (S : Finset (Fin n → ℤ)) (D : ℕ) :
    Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) D) :=
  { add_mem' := by intro p q hp hq z hz; simpa using congrArg₂ (· + ·) (hp z hz) (hq z hz)
    carrier := {p | ∀ z ∈ S, eval (fun l => (z l : ℂ)) p.val = 0}
    zero_mem' := by simp
    smul_mem' := by intro a p hp z hz; simp [hp z hz] }
noncomputable def evaluationCell {n : ℕ} {K : Type*} [Field K]
    (S : Finset (Fin n → ℤ)) (I : Ideal (MvPolynomial (Fin n) K))
    (z : Fin n → ℤ) (Q : Finset ℕ) : Finset (Fin n → ℤ) :=
  S.filter fun w => PointOn I w ∧ ∀ p ∈ Q, ∀ l, (p : ℤ) ∣ w l-z l
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.PatchBounds
noncomputable section
namespace OAI
universe u
open scoped BigOperators
open Matrix
open scoped BigOperators
namespace QuarticPowerFree
open MvPolynomial
def kernelDegreeBudget (D : ℕ) : ℕ → ℕ → ℕ
  | 0, e => e
  | h+1, e => max e (kernelDegreeBudget D h (D*e))
def kernelCountBudget (D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, e => 1+(D*e)*kernelCountBudget D h (D*e)
theorem le_kernelDegreeBudget (D h e : ℕ) : e ≤ kernelDegreeBudget D h e := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.le_max_left _ _
theorem one_le_kernelCountBudget (D h e : ℕ) : 1 ≤ kernelCountBudget D h e := by
  cases h <;> simp only [kernelCountBudget] <;> omega
theorem bounded_kernel_components {n D : ℕ} {K : Type u} [Field K]
    (F : Set (MvPolynomial (Fin n) K))
    (hF : ∀ p ∈ F, p.totalDegree ≤ D) (h e : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : affineDimension I ≤ h) (he : affineDegree I ≤ e) :
    ∃ L : List (Ideal (MvPolynomial (Fin n) K)),
      L.length ≤ kernelCountBudget D h e ∧
      (∀ J ∈ L, J.IsPrime ∧ I ≤ J ∧ affineDimension J ≤ affineDimension I ∧
        affineDegree J ≤ kernelDegreeBudget D h e ∧ F ⊆ J ∧
        (¬ F ⊆ I → affineDimension J < affineDimension I)) ∧
      (∀ z : Fin n → K, (∀ p ∈ I, eval z p = 0) →
        (∀ p ∈ F, eval z p = 0) → ∃ J ∈ L, ∀ p ∈ J, eval z p = 0) := by
  classical
  induction h generalizing e I with
  | zero =>
    by_cases hFI : F ⊆ I
    · refine ⟨[I],le_rfl,?_,?_⟩
      · intro J hJ
        have hj : J = I := by simpa using hJ
        subst J
        exact ⟨inferInstance,le_rfl,le_rfl,he,hFI,fun hn => (hn hFI).elim⟩
      · intro z hz _
        exact ⟨I,by simp,hz⟩
    · refine ⟨[],by simp [kernelCountBudget],by simp,?_⟩
      intro z hz hFz
      exfalso
      apply hFI
      rw [zeroDim_eq_point I (Nat.eq_zero_of_le_zero hd) z hz]
      exact hFz
  | succ h ih =>
    by_cases hFI : F ⊆ I
    · refine ⟨[I],one_le_kernelCountBudget D (h+1) e,?_,?_⟩
      · intro J hJ
        have hj : J = I := by simpa using hJ
        subst J
        refine ⟨inferInstance,le_rfl,le_rfl,?_,hFI,fun hn => (hn hFI).elim⟩
        exact he.trans (by exact_mod_cast le_kernelDegreeBudget D (h+1) e)
      · intro z hz _
        exact ⟨I,by simp,hz⟩
    by_cases hd0 : affineDimension I = 0
    · refine ⟨[],by simp,by simp,?_⟩
      intro z hz hFz
      exfalso
      apply hFI
      rw [zeroDim_eq_point I hd0 z hz]
      exact hFz
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hkh : k ≤ h := by omega
    obtain ⟨p,hpF,hpI⟩ : ∃ p ∈ F, p ∉ I := by
      exact Set.not_subset.mp hFI
    obtain ⟨Q,hQcard,hQ,hQcov⟩ := bounded_cut_components I he p hpI (hF p hpF) hk
    have hc : ∀ q : Q, ∃ L : List (Ideal (MvPolynomial (Fin n) K)),
        L.length ≤ kernelCountBudget D h (D*e) ∧
        (∀ J ∈ L, J.IsPrime ∧ q.val ≤ J ∧ affineDimension J ≤ affineDimension q.val ∧
          affineDegree J ≤ kernelDegreeBudget D h (D*e) ∧ F ⊆ J ∧
          (¬ F ⊆ q.val → affineDimension J < affineDimension q.val)) ∧
        (∀ z : Fin n → K, (∀ p ∈ q.val, eval z p = 0) →
          (∀ p ∈ F, eval z p = 0) → ∃ J ∈ L, ∀ p ∈ J, eval z p = 0) := by
      intro q
      obtain ⟨hprime,_,hdq,heq⟩ := hQ q.val q.property
      let := hprime
      exact ih (D*e) q.val (hdq.le.trans hkh) (by simpa only [Nat.cast_mul] using heq)
    choose L hlen hgood hcover using hc
    let R := Q.attach.toList.flatMap L
    refine ⟨R,?_,?_,?_⟩
    · have hh : R.length ≤ Q.card * kernelCountBudget D h (D*e) := by
        simpa only [R,Finset.length_toList,Finset.card_attach] using
          list_flatMap_length_le Q.attach.toList L (kernelCountBudget D h (D*e))
            (fun q _ => hlen q)
      exact (hh.trans (Nat.mul_le_mul_right _ hQcard)).trans
        (Nat.le_add_left _ _)
    · intro J hJ
      obtain ⟨q,_,hJL⟩ := List.mem_flatMap.mp hJ
      obtain ⟨hpJ,hqJ,hdJ,heJ,hFJ,_⟩ := hgood q J hJL
      have hend : affineDimension J < affineDimension I := by
        have hdq := (hQ q.val q.property).2.2.1
        omega
      refine ⟨hpJ,(hQ q.val q.property).2.1.trans hqJ,hend.le,?_,hFJ,fun _ => hend⟩
      exact heJ.trans (by exact_mod_cast Nat.le_max_right e (kernelDegreeBudget D h (D*e)))
    · intro z hz hFz
      obtain ⟨q,hq,hzq⟩ := hQcov z hz (hFz p hpF)
      obtain ⟨J,hJL,hzJ⟩ := hcover ⟨q,hq⟩ z hzq hFz
      exact ⟨J,List.mem_flatMap.mpr ⟨⟨q,hq⟩,by simp,hJL⟩,hzJ⟩
theorem affineDimension_antitone {n : ℕ} {K : Type u} [Field K]
    (I J : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] [J.IsPrime]
    (hIJ : I ≤ J) : affineDimension J ≤ affineDimension I := by
  have ht := trdeg_le_of_surjective (Ideal.Quotient.factorₐ K hIJ)
    (Ideal.Quotient.factor_surjective hIJ)
  rw [← hilbert_natDegree_eq_trdeg I (coordinateHilbert I) (coordinateHilbert_eventually I),
    ← hilbert_natDegree_eq_trdeg J (coordinateHilbert J) (coordinateHilbert_eventually J)] at ht
  exact_mod_cast ht
theorem bounded_kernel_patch_cover {n D A h e : ℕ} {K : Type u} [Field K] [CharZero K]
    (F : Set (MvPolynomial (Fin n) K)) (hF : ∀ p ∈ F, p.totalDegree ≤ D)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : affineDimension I ≤ h) (he : affineDegree I ≤ e)
    (S : Finset (Fin n → ℤ)) (H : ℝ) (hH : 1 ≤ H)
    (hz : ∀ z ∈ S, ∀ l, |(z l : ℝ)| ≤ H) :
    ∃ L : List (Ideal (MvPolynomial (Fin n) K) × IntegerPatch n),
      L.length ≤ kernelCountBudget D h e * patchCountBudget n A h (kernelDegreeBudget D h e) ∧
      (∀ C ∈ L,
        GoodPatchPiece I S A h (patchDegreeBudget n A h (kernelDegreeBudget D h e)) H C ∧
        F ⊆ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
        (¬ F ⊆ I → affineDimension C.1 < affineDimension I)) ∧
      ∀ z ∈ S, PointOn I z → (∀ p ∈ F, eval (fun l => (z l : K)) p = 0) →
        ∃ C ∈ L, PatchPieceCovers C z := by
  classical
  obtain ⟨Q,hQlen,hQ,hQcov⟩ := bounded_kernel_components F hF h e I hd he
  let S' := fun q : {q // q ∈ Q} => S.filter (PointOn q.val)
  have hc : ∀ q : {q // q ∈ Q}, ∃ L : List (Ideal (MvPolynomial (Fin n) K) × IntegerPatch n),
      L.length ≤ patchCountBudget n A h (kernelDegreeBudget D h e) ∧
      (∀ C ∈ L, GoodPatchPiece q.val (S' q) A h
        (patchDegreeBudget n A h (kernelDegreeBudget D h e)) H C) ∧
      ∀ z ∈ S' q, ∃ C ∈ L, PatchPieceCovers C z := by
    intro q
    obtain ⟨hprime,_,hdq,heq,_⟩ := hQ q.val q.property
    let := hprime
    apply bounded_integer_patch_cover A h (kernelDegreeBudget D h e) q.val (hdq.trans hd) heq
      (S' q)
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · exact hH
    · intro z hzs; exact hz z (Finset.mem_filter.mp hzs).1
  choose L hlen hgood hcover using hc
  let R := Q.attach.flatMap L
  refine ⟨R,?_,?_,?_⟩
  · have hh : R.length ≤ Q.length * patchCountBudget n A h (kernelDegreeBudget D h e) := by
      simpa only [R,List.length_attach] using list_flatMap_length_le Q.attach L
        (patchCountBudget n A h (kernelDegreeBudget D h e)) (fun q _ => hlen q)
    exact hh.trans (Nat.mul_le_mul_right _ hQlen)
  · intro C hC
    obtain ⟨q,_,hCL⟩ := List.mem_flatMap.mp hC
    obtain ⟨hpq,hIq,hdq,heq,hFq,hstrict⟩ := hQ q.val q.property
    obtain ⟨hpC,hqC,hdC,heC,hOn,hBound,hLock⟩ := hgood q C hCL
    let := hpq
    let := hpC
    have hdim := affineDimension_antitone q.val C.1 hqC
    refine ⟨⟨hpC,hIq.trans hqC,hdC,heC,hOn,hBound,hLock.of_filter hqC S⟩,
      hFq.trans hqC,hdim.trans hdq,?_⟩
    exact fun hn => hdim.trans_lt (hstrict hn)
  · intro z hz hIz hFz
    obtain ⟨q,hq,hzq⟩ := hQcov (fun l => (z l : K)) hIz hFz
    obtain ⟨C,hCL,hCz⟩ := hcover ⟨q,hq⟩ z (Finset.mem_filter.mpr ⟨hz,hzq⟩)
    refine ⟨C,List.mem_flatMap.mpr ⟨⟨q,hq⟩,?_,hCL⟩,hCz⟩
    exact List.mem_attach Q ⟨q,hq⟩
noncomputable def stagedEvaluationSpace {n : ℕ} (S : Finset (Fin n → ℤ)) (d E : ℕ) :
    Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E) :=
  (totalSpace d).comap (totalSpace E).subtype ⊓ evaluationSpace S E
def stagedKernelPolynomials {n : ℕ} (d E : ℕ)
    (W : Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E)) :
    Set (MvPolynomial (Fin n) ℂ) :=
  {p | ∃ v ∈ W, (v : MvPolynomial (Fin n) ℂ) = p ∧ p.totalDegree ≤ d}
theorem stagedKernelPolynomials_degree {n d E : ℕ}
    (W : Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E))
    (p : MvPolynomial (Fin n) ℂ) (hp : p ∈ stagedKernelPolynomials d E W) :
    p.totalDegree ≤ d := hp.choose_spec.2.2
structure KernelGeometry (n : ℕ) where
  points : Finset (Fin n → ℤ)
  height : ℝ
  one_le_height : 1 ≤ height
  bounded : ∀ z ∈ points, ∀ l, |(z l : ℝ)| ≤ height
def KernelParent {n : ℕ} (h e : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  I.IsPrime ∧ affineDimension I ≤ h ∧ affineDegree I ≤ e
noncomputable def kernelChildList {n E : ℕ} (G : KernelGeometry n) (d A h e : ℕ)
    (I : Ideal (MvPolynomial (Fin n) ℂ))
    (W : Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E)) :
    List (Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n) := by
  classical
  exact if hi : KernelParent h e I then
    letI := hi.1
    (bounded_kernel_patch_cover (A := A) (stagedKernelPolynomials d E W)
      (stagedKernelPolynomials_degree W) I hi.2.1 hi.2.2 G.points G.height
      G.one_le_height G.bounded).choose
  else []
noncomputable def firstCoveringChild {n : ℕ} (z : Fin n → ℤ)
    (s : Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)
    (L : List (Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)) :
    Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n := by
  classical
  exact (L.find? (fun C => decide (PatchPieceCovers C z))).getD s
open MvPolynomial
open scoped BigOperators
open scoped Classical
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.PrimeBlocks
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
open scoped BigOperators
open scoped BigOperators
def BlockSample (P : Finset ℕ) (ell T : ℕ) :=
  Σ j : Fin T, (P.powersetCard (ell+j.val+1))
noncomputable instance (P : Finset ℕ) (ell T : ℕ) : Fintype (BlockSample P ell T) :=
  inferInstanceAs (Fintype (Σ j : Fin T, (P.powersetCard (ell+j.val+1))))
noncomputable def blockWeight (P : Finset ℕ) (ell T : ℕ)
    (a : BlockSample P ell T) : ℝ :=
  ((T : ℝ) * ((P.powersetCard (ell+a.1.val+1)).card : ℝ))⁻¹
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.RegularBlocks
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
open scoped BigOperators
open MvPolynomial
noncomputable def cumulativeBlockPrimes {r : ℕ} (B : Fin r → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun j => j.val ≤ i).biUnion B
def pathDegreeBudget (n : ℕ) (d : ℕ → ℕ) (A h e : ℕ) : ℕ → ℕ
  | 0 => e
  | i+1 => patchDegreeBudget n A h (kernelDegreeBudget (d i) h (pathDegreeBudget n d A h e i))
noncomputable def physicalKernel {n r E : ℕ} (G : KernelGeometry n) (d : ℕ → ℕ)
    (z : Fin n → ℤ) (i : ℕ) (s : Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)
    (B : Fin r → Finset ℕ) : Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E) :=
  stagedEvaluationSpace (evaluationCell G.points s.1 z (cumulativeBlockPrimes B i)) (d i) E
noncomputable def physicalNext {n E : ℕ} (G : KernelGeometry n) (d : ℕ → ℕ)
    (A h e : ℕ) (z : Fin n → ℤ) (i : ℕ)
    (s : Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)
    (W : Submodule ℂ (totalSpace (σ := Fin n) (K := ℂ) E)) :
    Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n :=
  firstCoveringChild z s (kernelChildList G (d i) A h (pathDegreeBudget n d A h e i) s.1 W)
open MvPolynomial
open scoped BigOperators
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.DeformedRoots
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
open MvPolynomial
open scoped Matrix
noncomputable def shiftedParameterPolynomial {κ R : Type*} [CommRing R]
    (a : κ → R) : MvPolynomial κ R →+* MvPolynomial (Unit ⊕ κ) R :=
  eval₂Hom C (fun i => X (Sum.inr i) + C (a i))
@[simp] theorem eval_shiftedParameterPolynomial {κ R : Type*} [CommRing R]
    (a : κ → R) (p : MvPolynomial κ R) (z : Unit ⊕ κ → R) :
    eval z (shiftedParameterPolynomial a p) = eval (fun i => z (Sum.inr i) + a i) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [shiftedParameterPolynomial]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp [shiftedParameterPolynomial]
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.ResidueBounds
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
section
open MvPolynomial MonomialOrder
open scoped MonomialOrder
end
section
open MvPolynomial
theorem totalDegree_linear_substitute_le {σ τ K : Type*} [CommSemiring K]
    (F : σ → MvPolynomial τ K) (hF : ∀ i, (F i).totalDegree ≤ 1)
    (p : MvPolynomial σ K) :
    (eval₂ C F p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, eval₂_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    (∑ i ∈ m.support, (F i ^ m i).totalDegree) ≤
        ∑ i ∈ m.support, m i := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hF i))
    _ ≤ p.totalDegree := le_totalDegree hm
noncomputable def partialEval {ι κ K : Type*} [CommSemiring K] (x : ι → K) :
    MvPolynomial (ι ⊕ κ) K →+* MvPolynomial κ K :=
  eval₂Hom C (Sum.elim (fun i => C (x i)) X)
@[simp] theorem eval_partialEval {ι κ K : Type*} [CommSemiring K]
    (x : ι → K) (y : κ → K) (p : MvPolynomial (ι ⊕ κ) K) :
    eval y (partialEval x p) = eval (Sum.elim x y) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [partialEval]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, hp]
    congr 1
    cases a <;> simp [partialEval]
end
open scoped BigOperators
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.AdaptiveFibres
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
section
open MvPolynomial
open scoped BigOperators
open scoped Classical
open scoped Classical
noncomputable def adaptiveStateAt {K V σ α : Type*} [Field K] [AddCommGroup V]
    [Module K V] (W : ℕ → σ → α → Submodule K V)
    (next : ℕ → σ → Submodule K V → σ) : ℕ → ℕ → σ → α → σ
  | 0, _, s, _ => s
  | m+1, i, s, a =>
    let t := adaptiveStateAt W next m i s a
    next (i+m) t (W (i+m) t a)
noncomputable def physicalStateAt {n r E : ℕ} (G : KernelGeometry n) (d : ℕ → ℕ)
    (A h e : ℕ) (start : G.points → Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)
    (B : Fin r → Finset ℕ) (i : ℕ) (z : G.points) :
    Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n :=
  adaptiveStateAt (physicalKernel (E := E) G d z.val) (physicalNext G d A h e z.val) i 0 (start z) B
@[simp] theorem physicalStateAt_zero {n r E : ℕ} (G : KernelGeometry n) (d : ℕ → ℕ)
    (A h e : ℕ) (start : G.points → Ideal (MvPolynomial (Fin n) ℂ) × IntegerPatch n)
    (B : Fin r → Finset ℕ) (z : G.points) : physicalStateAt (E := E) G d A h e start B 0 z = start z := rfl
noncomputable def pastBlockPrimes {r : ℕ} (B : Fin r → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun j => j.val < i).biUnion B
@[simp] theorem pastBlockPrimes_zero {r : ℕ} (B : Fin r → Finset ℕ) :
    pastBlockPrimes B 0 = ∅ := by simp [pastBlockPrimes]
end
section
open MvPolynomial
open scoped BigOperators
open scoped Classical
open scoped Classical
end
open MvPolynomial
open scoped BigOperators
open scoped Classical
open scoped Classical
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.HilbertSimplex
noncomputable section
namespace OAI
open scoped BigOperators
open Matrix
open scoped BigOperators
open scoped BigOperators
namespace QuarticPowerFree
section
open scoped BigOperators
theorem extend_independent_finset {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] (v : ι → V) (S A : Finset ι)
    (hAS : A ⊆ S) (hA : LinearIndepOn K v (A : Set ι)) (m : ℕ)
    (hAm : A.card ≤ m) (hm : m ≤ Module.finrank K (Submodule.span K (v '' (S : Set ι)))) :
    ∃ B : Finset ι, A ⊆ B ∧ B ⊆ S ∧ B.card = m ∧ LinearIndepOn K v (B : Set ι) := by
  classical
  have hsub : (A : Set ι) ⊆ (S : Set ι) := hAS
  let T := hA.extend hsub
  have hTs : T ⊆ (S : Set ι) := hA.extend_subset hsub
  have hfin : T.Finite := S.finite_toSet.subset hTs
  let B := hfin.toFinset
  have hli : LinearIndepOn K v (B : Set ι) := by
    simpa only [B, Set.Finite.coe_toFinset] using hA.linearIndepOn_extend hsub
  have hspan : Submodule.span K (v '' (B : Set ι)) =
      Submodule.span K (v '' (S : Set ι)) := by
    simpa only [B, Set.Finite.coe_toFinset] using hA.span_image_extend_eq_span_image hsub
  have hcard : Module.finrank K (Submodule.span K (v '' (B : Set ι))) = B.card := by
    have hh := finrank_span_eq_card (hli.linearIndependent_restrict)
    change Module.finrank K (Submodule.span K (Set.range (fun a : B => v a))) = _ at hh
    have hr : Set.range (fun a : B => v a) = v '' (B : Set ι) := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩; exact ⟨a,a.property,rfl⟩
      · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
    rw [hr] at hh
    simpa using hh
  have hAB : A ⊆ B := fun a ha => hfin.mem_toFinset.mpr (hA.subset_extend hsub ha)
  have hBS : B ⊆ S := fun a ha => hTs (hfin.mem_toFinset.mp ha)
  have hmB : m ≤ B.card := by rw [← hcard,hspan]; exact hm
  obtain ⟨C,hAC,hCB,hC⟩ := Finset.exists_subsuperset_card_eq hAB hAm hmB
  exact ⟨C,hAC,hCB.trans hBS,hC,hli.mono hCB⟩
open scoped BigOperators
open MvPolynomial
noncomputable def monomialWeight {σ : Type*} [Fintype σ]
    (ω : σ → ℝ) (a : σ →₀ ℕ) : ℝ := ∑ i, ω i*(a i : ℝ)
noncomputable def weightedExponentBound {σ : Type*} [Fintype σ]
    (ω : σ → ℝ) (T : ℝ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ⌊T/ω i⌋₊)
noncomputable def weightedMonomials {σ : Type*} [Fintype σ]
    (ω : σ → ℝ) (T : ℝ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.Iic (weightedExponentBound ω T)).filter fun a => monomialWeight ω a ≤ T
noncomputable def weightedFunctions {σ K : Type*} [Fintype σ] [Field K]
    (I : Ideal (MvPolynomial σ K)) (ω : σ → ℝ) (T : ℝ) :
    Submodule K (MvPolynomial σ K ⧸ I) :=
  Submodule.span K ((fun a => Ideal.Quotient.mk I (monomial a (1:K))) ''
    (weightedMonomials ω T : Set (σ →₀ ℕ)))
instance weightedFunctions_finite {σ K : Type*} [Fintype σ] [Field K]
    (I : Ideal (MvPolynomial σ K)) (ω : σ → ℝ) (T : ℝ) :
    Module.Finite K (weightedFunctions I ω T) := by
  classical
  exact Module.Finite.span_of_finite K ((weightedMonomials ω T).finite_toSet.image _)
end
open scoped BigOperators
open MvPolynomial
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.WeightedSlabs
noncomputable section
namespace OAI
namespace QuarticPowerFree
section
open scoped BigOperators
def simplexPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N+1)).biUnion Finset.HasAntidiagonal.antidiagonal
@[simp] theorem mem_simplexPairs (x : ℕ × ℕ) (N : ℕ) :
    x ∈ simplexPairs N ↔ x.1+x.2 ≤ N := by
  simp only [simplexPairs, Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨n, hn, he⟩; omega
  · intro h; exact ⟨_, by omega, rfl⟩
end
abbrev NatTriple := ℕ × ℕ × ℕ
def tripleDivides (m x : NatTriple) : Prop := m.1 ≤ x.1 ∧ m.2.1 ≤ x.2.1 ∧ m.2.2 ≤ x.2.2
instance (m x : NatTriple) : Decidable (tripleDivides m x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def firstSlab (i : ℕ) : (ℕ × ℕ) ↪ NatTriple where
  toFun x := (i,x)
  inj' := by intro x y h; exact congrArg Prod.snd h
def secondSlab (u j : ℕ) : (ℕ × ℕ) ↪ NatTriple where
  toFun x := (u+x.1,j,x.2)
  inj' := by
    intro x y h
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
      (congrArg (fun z : NatTriple => z.2.2) h)
def thirdSlab (u v k : ℕ) : (ℕ × ℕ) ↪ NatTriple where
  toFun x := (u+x.1,v+x.2,k)
  inj' := by
    intro x y h
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
      (Nat.add_left_cancel (congrArg (fun z : NatTriple => z.2.1) h))
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.WeightedHypersurfaces
noncomputable section
namespace OAI
namespace QuarticPowerFree
section
open scoped BigOperators
@[simp] theorem firstSlab_apply (i : ℕ) (x : ℕ × ℕ) : firstSlab i x = (i,x) := rfl
@[simp] theorem secondSlab_apply (u j : ℕ) (x : ℕ × ℕ) : secondSlab u j x = (u+x.1,j,x.2) := rfl
@[simp] theorem thirdSlab_apply (u v k : ℕ) (x : ℕ × ℕ) : thirdSlab u v k x = (u+x.1,v+x.2,k) := rfl
end
open MvPolynomial
open scoped BigOperators
noncomputable def weightedLift {σ R : Type*} [CommSemiring R] (w : σ → ℕ) :
    MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) * Polynomial.X ^ w i)
theorem weightedLift_monomial {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (m : σ →₀ ℕ) (r : R) :
    weightedLift w (monomial m r) =
      Polynomial.C (monomial m r) * Polynomial.X ^ (Finsupp.weight w m) := by
  classical
  simp only [weightedLift, eval₂Hom_monomial, RingHom.comp_apply]
  simp only [Finsupp.prod, mul_pow, ← map_pow, Finset.prod_mul_distrib,
    ← map_prod]
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  · rw [monomial_eq, Finsupp.prod]
  · simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, mul_comm]
theorem weightedLift_coeff {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (p : MvPolynomial σ R) (t : ℕ) :
    (weightedLift w p).coeff t = weightedHomogeneousComponent w t p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [weightedLift_monomial, Polynomial.coeff_C_mul_X_pow]
    ext s
    by_cases hs : m = s
    · subst s
      split_ifs <;> simp_all [coeff_weightedHomogeneousComponent, coeff_monomial, eq_comm]
    · split_ifs <;> simp_all [coeff_weightedHomogeneousComponent, coeff_monomial]
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
theorem weightedLift_eval_one {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (p : MvPolynomial σ R) : (weightedLift w p).eval 1 = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => simp [weightedLift_monomial]
  | add p q hp hq => simp [map_add, hp, hq]
theorem weightedLift_injective {σ R : Type*} [CommSemiring R] (w : σ → ℕ) :
    Function.Injective (weightedLift (R := R) w) := by
  intro p q h
  simpa only [weightedLift_eval_one] using congrArg (Polynomial.eval 1) h
theorem weightedLift_natDegree {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (p : MvPolynomial σ R) :
    (weightedLift w p).natDegree = weightedTotalDegree w p := by
  classical
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    rw [weightedLift_coeff]
    exact weightedHomogeneousComponent_eq_zero t p ht
  · unfold weightedTotalDegree
    apply Finset.sup_le
    intro m hm
    have hc : (weightedLift w p).coeff (Finsupp.weight w m) ≠ 0 := by
      rw [weightedLift_coeff]
      intro he
      have h := congrArg (fun polynomial => polynomial.coeff m) he
      simp [coeff_weightedHomogeneousComponent, mem_support_iff.mp hm] at h
    exact Polynomial.le_natDegree_of_ne_zero hc
theorem weightedTotalDegree_mul_exact {σ R : Type*} [CommSemiring R] [IsDomain R]
    (w : σ → ℕ) (p q : MvPolynomial σ R) (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedTotalDegree w (p * q) = weightedTotalDegree w p + weightedTotalDegree w q := by
  rw [← weightedLift_natDegree, map_mul, Polynomial.natDegree_mul]
  · rw [weightedLift_natDegree, weightedLift_natDegree]
  · intro h
    apply hp
    apply weightedLift_injective w
    simpa using h
  · intro h
    apply hq
    apply weightedLift_injective w
    simpa using h
noncomputable def weightedSpace {σ K : Type*} [CommSemiring K] (w : σ → ℕ) (T : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  restrictSupport K {m | Finsupp.weight w m ≤ T}
theorem mem_weightedSpace {σ K : Type*} [CommSemiring K] (w : σ → ℕ)
    (T : ℕ) (p : MvPolynomial σ K) :
    p ∈ weightedSpace w T ↔ weightedTotalDegree w p ≤ T := by
  classical
  simp only [weightedSpace, mem_restrictSupport_iff, weightedTotalDegree,
    Finset.sup_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.CurveVariants
noncomputable section
namespace OAI
namespace QuarticPowerFree
open MvPolynomial
open scoped BigOperators Classical
noncomputable def binaryPolynomialEquiv (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
@[simp] theorem binaryPolynomialEquiv_natDegree {K : Type*} [CommSemiring K]
    (q : MvPolynomial (Fin 2) K) : (binaryPolynomialEquiv K q).natDegree = q.degreeOf 0 := by
  rw [binaryPolynomialEquiv,AlgEquiv.trans_apply,Polynomial.coe_mapAlgEquiv,
    Polynomial.natDegree_map_eq_of_injective (uniqueAlgEquiv K (Fin 1)).injective,
    natDegree_finSuccEquiv]
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.SelectedPrimes
noncomputable section
namespace OAI
namespace QuarticPowerFree
section
open Polynomial
open scoped BigOperators Classical
end
open MvPolynomial
open scoped BigOperators Classical
noncomputable def pointEvaluation {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin n → ℤ) (hz : PointOn I z) :
    (MvPolynomial (Fin n) K ⧸ I) →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval (fun j => (z j : K))) (by
    intro p hp
    exact hz p hp)
@[simp] theorem pointEvaluation_X {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin n → ℤ) (hz : PointOn I z) (j : Fin n) :
    pointEvaluation I z hz (Ideal.Quotient.mk I (X j)) = (z j:K) := by
  change MvPolynomial.aeval (fun i => (z i:K)) (X j) = _
  simp
noncomputable def directSurfaceEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (renameEquiv K (Equiv.swap 0 1)).trans (finSuccEquiv K 2)
@[simp] theorem directSurfaceEquiv_X0 {K : Type*} [CommRing K] :
    directSurfaceEquiv K (X 0) = Polynomial.C (X 0) := by
  simp [directSurfaceEquiv,finSuccEquiv_apply]
  rfl
@[simp] theorem directSurfaceEquiv_X1 {K : Type*} [CommRing K] :
    directSurfaceEquiv K (X 1) = Polynomial.X := by
  simp [directSurfaceEquiv,finSuccEquiv_apply]
@[simp] theorem directSurfaceEquiv_X2 {K : Type*} [CommRing K] :
    directSurfaceEquiv K (X 2) = Polynomial.C (X 1) := by
  simp [directSurfaceEquiv,Equiv.swap_apply_of_ne_of_ne,finSuccEquiv_apply]
  rfl
@[simp] theorem directSurfaceEquiv_C {K : Type*} [CommRing K] (c : K) :
    directSurfaceEquiv K (C c) = Polynomial.C (C c) := by
  simp [directSurfaceEquiv,finSuccEquiv_apply]
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.SurfaceCounting
noncomputable section
namespace OAI
namespace QuarticPowerFree
open MvPolynomial
open scoped BigOperators Classical
theorem coordinateHilbert_hypersurface {n : ℕ} {K : Type*} [Field K]
    (F : MvPolynomial (Fin (n+1)) K) (hF : F ≠ 0) :
    coordinateHilbert (Ideal.span {F}) = hypersurfaceHilbertPolynomial n F.totalDegree := by
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually (Ideal.span {F}),
    Filter.eventually_ge_atTop F.totalDegree] with T he hT
  exact he.symm.trans (hypersurface_hilbert_polynomial F hF T hT)
theorem affineDimension_hypersurface {n : ℕ} {K : Type*} [Field K]
    (F : MvPolynomial (Fin (n+1)) K) (hF : F ≠ 0) (hdeg : 0 < F.totalDegree) :
    affineDimension (Ideal.span {F}) = n := by
  rw [affineDimension,coordinateHilbert_hypersurface F hF]
  apply le_antisymm (hypersurfaceHilbertPolynomial_degree n F.totalDegree)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [hypersurfaceHilbertPolynomial_coeff]
  exact div_ne_zero (by exact_mod_cast hdeg.ne') (by exact_mod_cast Nat.factorial_ne_zero n)
theorem affineDegree_hypersurface {n : ℕ} {K : Type*} [Field K]
    (F : MvPolynomial (Fin (n+1)) K) (hF : F ≠ 0) (hdeg : 0 < F.totalDegree) :
    affineDegree (Ideal.span {F}) = F.totalDegree := by
  rw [affineDegree,affineDimension_hypersurface F hF hdeg,
    coordinateHilbert_hypersurface F hF,hypersurfaceHilbertPolynomial_coeff]
  field_simp
theorem affineDimension_lt_of_lt {n h : ℕ} {K : Type*} [Field K]
    (I J : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hIJ : I < J) (hd : affineDimension I = h+1) :
    affineDimension J ≤ h := by
  obtain ⟨p,hpJ,hpI⟩ := SetLike.exists_of_lt hIJ
  have hcut : I ⊔ Ideal.span {p} ≤ J := sup_le hIJ.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ))
  have hdeg := (proper_cut_hilbert_polynomial I p hpI (coordinateHilbert I)
    (coordinateHilbert (I ⊔ Ideal.span {p}))
    ((coordinateHilbert_eventually I).mono (fun _ ht => ht.symm))
    ((coordinateHilbert_eventually _).mono (fun _ ht => ht.symm)) h hd.le).1
  have hnon : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ (coordinateHilbert J).eval (T:ℚ) := by
    filter_upwards [coordinateHilbert_eventually J] with T he
    rw [← he]; positivity
  have hle : ∀ᶠ T : ℕ in Filter.atTop,
      (coordinateHilbert J).eval (T:ℚ) ≤ (coordinateHilbert (I ⊔ Ideal.span {p})).eval (T:ℚ) := by
    filter_upwards [coordinateHilbert_eventually J,coordinateHilbert_eventually (I ⊔ Ideal.span {p})]
      with T hJ hI
    rw [← hJ,← hI]
    exact_mod_cast quotient_hilbert_le _ J hcut T
  exact (natDegree_le_of_eventually_nat_eval_bounds _ _ hnon hle).trans hdeg
theorem prime_same_dimension_eq {n h : ℕ} {K : Type*} [Field K]
    (I J : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hIJ : I ≤ J) (hdI : affineDimension I = h+1) (hdJ : affineDimension J = h+1) :
    I = J := by
  by_contra hne
  have h := affineDimension_lt_of_lt I J (lt_of_le_of_ne hIJ hne) hdI
  omega
end QuarticPowerFree
end OAI
end

-- DistinctDistances.TrackA.ADepthAux
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem affine_point_degree_one {n : ℕ} (x : Point n) :
    OAI.QuarticPowerFree.affineDegree (MvPolynomial.vanishingIdeal ℂ {x}) = 1 := by
  classical
  let I : Ideal (Poly n) := MvPolynomial.vanishingIdeal ℂ {x}
  let ev : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hI : I = RingHom.ker ev.toRingHom := by
    ext p
    change p ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n)) ↔
      p ∈ RingHom.ker ev.toRingHom
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hev : Function.Surjective ev := by
    intro c
    exact ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly n ⧸ RingHom.ker ev.toRingHom) ≃ₐ[ℂ] ℂ :=
    Ideal.quotientKerAlgEquivOfSurjective hev
  have hquot : Module.finrank ℂ (Poly n ⧸ I) = 1 := by
    rw [hI]
    simpa using e.toLinearEquiv.finrank_eq
  have hspace (T : ℕ) :
      (OAI.QuarticPowerFree.totalSpace T).map
        (Ideal.Quotient.mkₐ ℂ I).toLinearMap = ⊤ := by
    apply top_unique
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Submodule.mem_map.mpr ⟨MvPolynomial.C (ev p), ?_, ?_⟩
    · exact OAI.QuarticPowerFree.mem_totalSpace.mpr (by simp)
    · change Ideal.Quotient.mk I (MvPolynomial.C (ev p)) =
        Ideal.Quotient.mk I p
      apply Ideal.Quotient.eq.mpr
      change MvPolynomial.C (ev p) - p ∈
        MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp [ev]
  have hfinrank (T : ℕ) :
      Module.finrank ℂ
        ((OAI.QuarticPowerFree.totalSpace T).map
          (Ideal.Quotient.mkₐ ℂ I).toLinearMap) = 1 := by
    rw [hspace T]
    simpa using hquot
  have hpoly : OAI.QuarticPowerFree.coordinateHilbert I = Polynomial.C 1 :=
    OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq _ _ (by
      filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually I] with T hT
      calc
        (OAI.QuarticPowerFree.coordinateHilbert I).eval (T : ℚ) =
        (Module.finrank ℂ
              ((OAI.QuarticPowerFree.totalSpace T).map
                (Ideal.Quotient.mkₐ ℂ I).toLinearMap) : ℚ) := hT.symm
        _ = 1 := by exact_mod_cast hfinrank T
        _ = (Polynomial.C 1).eval (T : ℚ) := by simp)
  rw [OAI.QuarticPowerFree.affineDegree, OAI.QuarticPowerFree.affineDimension, hpoly]
  simp
theorem zeroDim_irreducible_data {n : ℕ} (W : AffineVariety n)
    (hW : W.IsIrreducible) (hdim : W.dimension = 0) :
    ∃ x : Point n, W.points = {x} ∧ W.degree = 1 := by
  classical
  letI : W.ideal.IsPrime := hW
  have hmax : W.ideal.IsMaximal :=
    OAI.QuarticPowerFree.zeroDim_isMaximal W.ideal hdim
  obtain ⟨x, hIdeal⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
  refine ⟨x, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      apply Set.mem_singleton_iff.mpr
      funext i
      have hXi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ W.ideal := by
        rw [hIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp
      have hz := hy (MvPolynomial.X i - MvPolynomial.C (x i)) hXi
      exact sub_eq_zero.mp (by simpa using hz)
    · intro hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      rw [hyx]
      intro p hp
      rw [hIdeal] at hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp hp
  · change OAI.QuarticPowerFree.affineDegree W.ideal = 1
    rw [hIdeal]
    exact affine_point_degree_one x
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Bridges.AffineLines
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators
noncomputable section
theorem totalDegree_aeval_le_of_linear {n m : ℕ} (gs : Fin n → Poly m)
    (hgs : ∀ i, (gs i).totalDegree ≤ 1) (f : Poly n) :
    (MvPolynomial.aeval gs f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  change (MvPolynomial.C (f.coeff s) * ∏ i ∈ s.support, gs i ^ s i).totalDegree ≤ _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i ∈ s.support, (gs i ^ s i).totalDegree) ≤ ∑ i ∈ s.support, s i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (MvPolynomial.totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left (s i) (hgs i)).trans_eq (Nat.mul_one _))
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
def linePullback {n : ℕ} (a v : Point n) : Poly n →ₐ[ℂ] Poly 1 :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    MvPolynomial.C (v i) * MvPolynomial.X 0)
def lineSection {n : ℕ} (a v : Point n) (j : Fin n) : Poly 1 →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (fun _ => MvPolynomial.C ((v j)⁻¹) *
    (MvPolynomial.X j - MvPolynomial.C (a j)))
theorem linePullback_degree_le {n : ℕ} (a v : Point n) (f : Poly n) :
    (linePullback a v f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_aeval_le_of_linear
  intro i
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl]
theorem lineSection_degree_le {n : ℕ} (a v : Point n) (j : Fin n) (f : Poly 1) :
    (lineSection a v j f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_aeval_le_of_linear
  intro i
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C,
    max_eq_left (Nat.zero_le 1), le_refl]
theorem linePullback_comp_section {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (linePullback a v).comp (lineSection a v j) = AlgHom.id ℂ (Poly 1) := by
  ext i : 1
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change linePullback a v (lineSection a v j (MvPolynomial.X 0)) = MvPolynomial.X 0
  simp only [lineSection, MvPolynomial.aeval_X, linePullback, map_mul, map_sub,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [add_sub_cancel_left, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hj]
  simp only [map_one, one_mul]
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.ComplexLineModel
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
def complexLine {n : ℕ} (a v : Point n) : AffineVariety n where
  ideal := RingHom.ker (linePullback a v).toRingHom
  isRadical := (RingHom.ker_isPrime (linePullback a v).toRingHom).isRadical
theorem complexLine_irreducible {n : ℕ} (a v : Point n) :
    (complexLine a v).IsIrreducible :=
  RingHom.ker_isPrime (linePullback a v).toRingHom
theorem linePullback_section {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0)
    (f : Poly 1) : linePullback a v (lineSection a v j f) = f :=
  DFunLike.congr_fun (linePullback_comp_section a v j hj) f
theorem complexLine_hilbert {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0)
    (D : ℕ) : (complexLine a v).hilbert D = D + 1 := by
  let V := complexLine a v
  let H := MvPolynomial.restrictTotalDegree (Fin n) ℂ D
  let ev : H →ₗ[ℂ] Poly 1 := (linePullback a v).toLinearMap.comp H.subtype
  let q : H →ₗ[ℂ] (Poly n ⧸ V.ideal) :=
    (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap.comp H.subtype
  have hqrange : LinearMap.range q = V.restrictionSpace D := by
    ext z
    change (∃ f : H, q f = z) ↔ ∃ f,
      f ∈ OAI.QuarticPowerFree.totalSpace D ∧
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap f = z
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨f.val, OAI.QuarticPowerFree.mem_totalSpace.mpr ?_, rfl⟩
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (OAI.QuarticPowerFree.mem_totalSpace.mp hf)⟩, rfl⟩
  have herange : LinearMap.range ev = OAI.QuarticPowerFree.totalSpace D := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      apply OAI.QuarticPowerFree.mem_totalSpace.mpr
      exact (linePullback_degree_le a v g.val).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp g.property)
    · intro hf
      let g : H := ⟨lineSection a v j f,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          ((lineSection_degree_le a v j f).trans
            (OAI.QuarticPowerFree.mem_totalSpace.mp hf))⟩
      exact ⟨g, linePullback_section a v j hj f⟩
  have hker : LinearMap.ker q = LinearMap.ker ev := by
    ext f
    change (Ideal.Quotient.mk V.ideal f.val = 0) ↔ linePullback a v f.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hq := q.finrank_range_add_finrank_ker
  have he := ev.finrank_range_add_finrank_ker
  rw [hker] at hq
  have hrank : Module.finrank ℂ (LinearMap.range q) =
      Module.finrank ℂ (LinearMap.range ev) := Nat.add_right_cancel (hq.trans he.symm)
  change Module.finrank ℂ (V.restrictionSpace D) = D + 1
  rw [← hqrange, hrank, herange]
  simpa only [Nat.choose_one_right] using
    OAI.QuarticPowerFree.totalSpace_finrank (n := 1) (K := ℂ) D
theorem complexLine_hilbertPolynomial {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (complexLine a v).hilbertPolynomial = Polynomial.X + 1 := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [(complexLine a v).hilbert_eventually] with D hD
  rw [← hD, complexLine_hilbert a v j hj D]
  simp
theorem complexLine_dimension {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (complexLine a v).dimension = 1 := by
  change (complexLine a v).hilbertPolynomial.natDegree = 1
  rw [complexLine_hilbertPolynomial a v j hj]
  simp
theorem complexLine_degree {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (complexLine a v).degree = 1 := by
  change ((complexLine a v).dimension.factorial : ℚ) *
    (complexLine a v).hilbertPolynomial.coeff (complexLine a v).dimension = 1
  rw [complexLine_dimension a v j hj, complexLine_hilbertPolynomial a v j hj]
  simp [Polynomial.coeff_one]
theorem eval_linePullback {n : ℕ} (a v : Point n) (t : ℂ) (f : Poly n) :
    MvPolynomial.aeval (fun _ : Fin 1 => t) (linePullback a v f) =
      MvPolynomial.aeval (a + t • v) f := by
  rw [linePullback, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : Point n => MvPolynomial.aeval g f)
  funext i
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]
theorem complexLine_points {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (complexLine a v).points = {z | ∃ t : ℂ, z = a + t • v} := by
  classical
  apply le_antisymm
  · intro z hz
    let t := (v j)⁻¹ * (z j - a j)
    refine ⟨t, ?_⟩
    funext i
    let f : Poly n := MvPolynomial.X i - MvPolynomial.C (a i) -
      MvPolynomial.C (v i) * lineSection a v j (MvPolynomial.X 0)
    have hf : f ∈ (complexLine a v).ideal := by
      change linePullback a v f = 0
      dsimp only [f]
      rw [map_sub, map_sub, map_mul, linePullback_section a v j hj]
      simp only [linePullback, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      ring
    have hi : z i - a i - v i * t = 0 := by
      simpa [f, lineSection, t] using hz f hf
    calc
      z i = a i + v i * t := by linear_combination hi
      _ = (a + t • v) i := by simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro z ⟨t, rfl⟩ f hf
    change linePullback a v f = 0 at hf
    have hzero := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => t)) hf
    simpa only [eval_linePullback, map_zero] using hzero
theorem complexLine_points_infinite {n : ℕ} (a v : Point n) (j : Fin n) (hj : v j ≠ 0) :
    (complexLine a v).points.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℂ => a + t • v)
  · intro t s he
    have hcoord := congrArg (fun z : Point n => z j) he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    exact mul_right_cancel₀ hj (add_left_cancel hcoord)
  · intro t
    rw [complexLine_points a v j hj]
    exact ⟨t, rfl⟩
end
end DistinctDistances.Bridges
end

-- OAI.NumberTheory.PiExponent.Polynomials.PowerCoverSubstitution
noncomputable section
namespace OAI
namespace PiExponent.PowerCover
noncomputable section
variable {σ k : Type*} [Fintype σ] [CommSemiring k]
def scaleHom (w : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun := scale w
  map_zero' := scale_zero w
  map_add' := scale_add w
@[simp] theorem scaleHom_apply (w : σ → ℕ) (a : σ →₀ ℕ) :
    scaleHom w a = scale w a := rfl
@[simp] theorem scale_single (w : σ → ℕ) (i : σ) (n : ℕ) :
    scale w (Finsupp.single i n) = Finsupp.single i (w i * n) := by
  classical
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [h]
def powerSubstitution (w : σ → ℕ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i ^ w i)
omit [Fintype σ] in
@[simp] theorem powerSubstitution_X (w : σ → ℕ) (i : σ) :
    powerSubstitution (k := k) w (MvPolynomial.X i) = MvPolynomial.X i ^ w i := by
  simp [powerSubstitution]
theorem powerSubstitution_eq_mapDomainAlgHom (w : σ → ℕ) :
    powerSubstitution (k := k) w = AddMonoidAlgebra.mapDomainAlgHom k k (scaleHom w) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [powerSubstitution_X, MvPolynomial.X_pow_eq_monomial]
  change MvPolynomial.monomial (Finsupp.single i (w i)) (1 : k) =
    AddMonoidAlgebra.mapDomain (scaleHom w) (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  simp [MvPolynomial.single_eq_monomial]
@[simp] theorem powerSubstitution_monomial (w : σ → ℕ) (a : σ →₀ ℕ) (c : k) :
    powerSubstitution w (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (scale w a) c := by
  rw [powerSubstitution_eq_mapDomainAlgHom]
  change AddMonoidAlgebra.mapDomain (scaleHom w) (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
end
end PiExponent.PowerCover
end OAI
end

-- OAI.NumberTheory.PowerFree.PairProjections
noncomputable section
namespace OAI
namespace QuarticPowerFree
open MvPolynomial
open scoped BigOperators
theorem weightedSpace_mul_mem {σ K : Type*} [Field K]
    (w : σ → ℕ) {p q : MvPolynomial σ K} {A B : ℕ}
    (hp : p ∈ weightedSpace w A) (hq : q ∈ weightedSpace w B) :
    p*q ∈ weightedSpace w (A+B) := by
  rw [mem_weightedSpace] at hp hq ⊢
  by_cases hp0 : p = 0
  · simp [hp0,weightedTotalDegree_zero]
  by_cases hq0 : q = 0
  · simp [hq0,weightedTotalDegree_zero]
  rw [weightedTotalDegree_mul_exact w p q hp0 hq0]
  exact Nat.add_le_add hp hq
theorem weightedSpace_one {σ K : Type*} [Field K] (w : σ → ℕ) :
    (1 : MvPolynomial σ K) ∈ weightedSpace w 0 := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (support_one.subset hm)
  simp [hm0]
theorem weightedSpace_pow_mem {σ K : Type*} [Field K]
    (w : σ → ℕ) {p : MvPolynomial σ K} {A : ℕ}
    (hp : p ∈ weightedSpace w A) (e : ℕ) : p^e ∈ weightedSpace w (A*e) := by
  induction e with
  | zero => simpa using weightedSpace_one w
  | succ e ih => simpa only [pow_succ,Nat.mul_succ] using weightedSpace_mul_mem w ih hp
theorem weightedSpace_prod_mem {σ ι K : Type*} [Field K]
    (w : σ → ℕ) (s : Finset ι) (p : ι → MvPolynomial σ K) (A : ι → ℕ)
    (hp : ∀ i ∈ s, p i ∈ weightedSpace w (A i)) :
    ∏ i ∈ s, p i ∈ weightedSpace w (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSpace_one w
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact weightedSpace_mul_mem w (hp i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
theorem weightedSpace_mono {σ K : Type*} [CommSemiring K]
    (w : σ → ℕ) {A B : ℕ} (h : A ≤ B) :
    weightedSpace (K := K) w A ≤ weightedSpace w B := by
  intro p hp m hm
  exact (hp hm).trans h
theorem weightedSpace_aeval {σ τ K : Type*} [Fintype σ] [Field K]
    (w : σ → ℕ) (v : τ → ℕ) (z : σ → MvPolynomial τ K)
    (hz : ∀ i, z i ∈ weightedSpace v (w i))
    (p : MvPolynomial σ K) (T : ℕ) (hp : p ∈ weightedSpace w T) :
    MvPolynomial.aeval z p ∈ weightedSpace v T := by
  classical
  rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rw [←Algebra.smul_def]
  apply Submodule.smul_mem
  apply weightedSpace_mono v (hp hm)
  have hh := weightedSpace_prod_mem v Finset.univ (fun i => z i ^ m i)
    (fun i => w i * m i) (fun i _ => weightedSpace_pow_mem v (hz i) (m i))
  have he : Finsupp.weight w m = ∑ i, w i * m i := by
    rw [Finsupp.weight_eq_sum]
    simp only [nsmul_eq_mul,Nat.cast_id,mul_comm]
  rwa [he]
theorem totalSpace_aeval {σ τ K : Type*} [Fintype σ] [Field K]
    (z : σ → MvPolynomial τ K) (D : ℕ) (hz : ∀ i, (z i).totalDegree ≤ D)
    (p : MvPolynomial σ K) (T : ℕ) (hp : p ∈ totalSpace T) :
    MvPolynomial.aeval z p ∈ totalSpace (D*T) := by
  have hz' (i) : z i ∈ weightedSpace (fun _ => 1) D := by
    rw [mem_weightedSpace]
    change weightedTotalDegree 1 (z i) ≤ D
    rw [weightedTotalDegree_one]
    exact hz i
  have hp' : p ∈ weightedSpace (fun _ => D) (D*T) := by
    intro m hm
    calc Finsupp.weight (fun _ => D) m = D * m.sum (fun _ e => e) := by
          rw [Finsupp.weight_eq_sum,Finsupp.sum_fintype _ _ (by simp),Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
      _ ≤ D*T := Nat.mul_le_mul_left D ((le_totalDegree hm).trans (mem_totalSpace.mp hp))
  have hh := weightedSpace_aeval (fun _ => D) (fun _ => 1) z hz' p (D*T) hp'
  rw [mem_weightedSpace] at hh
  change weightedTotalDegree 1 (MvPolynomial.aeval z p) ≤ D*T at hh
  rwa [weightedTotalDegree_one,←mem_totalSpace] at hh
end QuarticPowerFree
end OAI
end

-- OAI.NumberTheory.PowerFree.ProjectionDegrees
noncomputable section
namespace OAI
namespace QuarticPowerFree
section
open MvPolynomial
open scoped BigOperators
theorem polynomial_projection_hilbert_le {n m : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (J : Ideal (MvPolynomial (Fin m) K)) (z : Fin m → MvPolynomial (Fin n) K)
    (D : ℕ) (hz : ∀ i, (z i).totalDegree ≤ D)
    (hker : ∀ p, Ideal.Quotient.mk I (MvPolynomial.aeval z p) = 0 ↔ p ∈ J) (T : ℕ) :
    Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap) ≤
      Module.finrank K ((totalSpace (D*T)).map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  classical
  let := totalSpace_finite (n := n) (K := K) (D*T)
  let f₀ := (Ideal.Quotient.mkₐ K I).comp (MvPolynomial.aeval z)
  let f := Ideal.Quotient.liftₐ J f₀ (fun p hp => (hker p).mpr hp)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker p).mp hy)
  let g := (f.toLinearMap.domRestrict
    ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap)).codRestrict
      ((totalSpace (D*T)).map (Ideal.Quotient.mkₐ K I).toLinearMap) (by
        rintro ⟨y,p,hp,rfl⟩
        exact ⟨MvPolynomial.aeval z p,totalSpace_aeval z D hz p T hp,rfl⟩)
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro y z he
  exact Subtype.ext (hf (congrArg Subtype.val he))
theorem polynomial_projection_equation_degree_bound {n h : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (P : Polynomial ℚ)
    (hP : P.natDegree ≤ h)
    (hT : ∀ᶠ T : ℕ in Filter.atTop,
      (Module.finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K I).toLinearMap) : ℚ) =
        P.eval (T : ℚ)) (z : Fin (h+1) → MvPolynomial (Fin n) K)
    (D : ℕ) (hD : 0 < D) (hz : ∀ i, (z i).totalDegree ≤ D)
    (q : MvPolynomial (Fin (h+1)) K) (hq : q ≠ 0)
    (hker : ∀ p, Ideal.Quotient.mk I (MvPolynomial.aeval z p) = 0 ↔ q ∣ p) :
    (q.totalDegree : ℚ) ≤ (h.factorial : ℚ) * P.coeff h * (D:ℚ)^h := by
  let Q := P.comp (Polynomial.C (D:ℚ)*Polynomial.X)
  have hQT : ∀ᶠ T : ℕ in Filter.atTop,
      (Module.finrank K ((totalSpace (D*T)).map (Ideal.Quotient.mkₐ K I).toLinearMap) : ℚ) =
        Q.eval (T:ℚ) := by
    obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.mp hT
    apply Filter.eventually_atTop.mpr
    refine ⟨T₀,fun T hTT => ?_⟩
    have hT' : T₀ ≤ D*T := hTT.trans (by simpa using Nat.mul_le_mul_right T hD)
    simpa [Q,Polynomial.eval_comp] using hT₀ (D*T) hT'
  have hQ : Q.natDegree ≤ h := by
    have hh := Polynomial.natDegree_comp_le (p := P) (q := Polynomial.C (D:ℚ)*Polynomial.X)
    have hND : (Polynomial.C (D:ℚ)*Polynomial.X).natDegree ≤ 1 := by
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    exact (hh.trans ((Nat.mul_le_mul_left _ hND).trans_eq (Nat.mul_one _))).trans hP
  have hh : ∀ᶠ T : ℕ in Filter.atTop,
      (hypersurfaceHilbertPolynomial h q.totalDegree).eval (T:ℚ) ≤ Q.eval (T:ℚ) := by
    filter_upwards [hQT,Filter.eventually_ge_atTop q.totalDegree] with T hT hqT
    rw [←hT,←hypersurface_hilbert_polynomial q hq T hqT]
    exact_mod_cast polynomial_projection_hilbert_le I (Ideal.span {q}) z D hz
      (fun p => (hker p).trans Ideal.mem_span_singleton.symm) T
  have hc := coeff_le_of_eventually_nat_eval_le
    (hypersurfaceHilbertPolynomial h q.totalDegree) Q h
    (hypersurfaceHilbertPolynomial_degree _ _) hQ hh
  rw [hypersurfaceHilbertPolynomial_coeff,Polynomial.comp_C_mul_X_coeff] at hc
  have hf : (0:ℚ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  exact (div_le_iff₀ hf).mp hc |>.trans_eq (by ring)
end
end QuarticPowerFree
end OAI
end
