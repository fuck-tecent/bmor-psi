import Mathlib

open Polynomial

theorem Conjectures.Cuts.Refute00cd613da3ecc8e66da57ba4 : ¬ ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
    (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
      (Classical.decPred _) Finset.univ).image (monicPoly d);
  let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
    Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
      @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d));
  (∀ (mu lam : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))) →
    (∀ F : Polynomial K, F ≠ 0 →
      lam F = ∑ d ∈ Finset.range (F.natDegree / 2 + 1),
        ∑ c : Fin d → K,
          @ite ℤ ((monicPoly d c) ^ 2 ∣ F) (Classical.propDecidable _) (mu (F / (monicPoly d c) ^ 2)) 0) ∧
    (∀ L : ℕ,
      (∑ d₁ ∈ Finset.range (L + 1), ∑ d₂ ∈ Finset.range (L + 1),
        ∑ c₁ : Fin d₁ → K, ∑ c₂ : Fin d₂ → K,
          (q : ℝ) ^ (-(2 * (EuclideanDomain.lcm (monicPoly d₁ c₁) (monicPoly d₂ c₂)).natDegree : ℤ)))
        ≤ (1 - (q : ℝ)⁻¹) ^ (-3 : ℤ))) ∧
  (∀ (A B h π G α₀ x : Polynomial K),
    A.Monic → B.Monic →
    let g : Polynomial K := EuclideanDomain.gcd A B;
    let A₁ : Polynomial K := A / g;
    let B₁ : Polynomial K := B / g;
    let s : Polynomial K := A₁ * B₁;
    g ^ 2 ∣ h →
    let h₁ : Polynomial K := h / g ^ 2;
    let α₁ : Polynomial K := (A₁ ^ 2 * α₀ + h₁) / B₁ ^ 2;
    B₁ ^ 2 ∣ (A₁ ^ 2 * α₀ + h₁) →
    let F₀ : Polynomial K := B₁ ^ 2 * G + α₀;
    let F₁ : Polynomial K := A₁ ^ 2 * G + α₁;
    let U : Polynomial K := Polynomial.derivative (π * G);
    let C₀ : Polynomial K := Polynomial.derivative (B₁ * π * F₀);
    let C₁ : Polynomial K := Polynomial.derivative (A₁ * π * F₁);
    let R₀ : Polynomial K := A₁ ^ 3 * C₀;
    let R₁ : Polynomial K := B₁ ^ 3 * C₁;
    (R₀ = s ^ 3 * U + Polynomial.derivative (A₁ ^ 3 * B₁ * π * α₀)) ∧
    (R₁ = s ^ 3 * U + Polynomial.derivative (B₁ ^ 3 * A₁ * π * α₁)) ∧
    (R₁ - R₀ = Polynomial.derivative (π * s * h₁)) ∧
    (∀ (Qstar π₀ Δπ : Polynomial K),
      π - π₀ = (s * Qstar) ^ 3 * Δπ →
      Polynomial.derivative (A₁ ^ 3 * B₁ * π * α₀) -
          Polynomial.derivative (A₁ ^ 3 * B₁ * π₀ * α₀) =
        (s * Qstar) ^ 3 * Polynomial.derivative (A₁ ^ 3 * B₁ * Δπ * α₀)) ∧
    (let G' : Polynomial K := G + π ^ 2 * x ^ 3;
     let F₀' : Polynomial K := B₁ ^ 2 * G' + α₀;
     let F₁' : Polynomial K := A₁ ^ 2 * G' + α₁;
     F₀' = F₀ + B₁ ^ 2 * π ^ 2 * x ^ 3 ∧
     F₁' = F₁ + A₁ ^ 2 * π ^ 2 * x ^ 3 ∧
     Polynomial.derivative (π * G') = U ∧
     Polynomial.derivative (B₁ * π * F₀') = C₀ ∧
     Polynomial.derivative (A₁ * π * F₁') = C₁)) ∧
  (∀ (L π F : Polynomial K),
    L.Monic → π.Monic → Squarefree π → F.Monic →
    (∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ L * π → ¬(p ^ 2 ∣ F)) →
    let radLP : Polynomial K := ∏ p ∈ primesDiv (L * π), p;
    let g_i : Polynomial K := EuclideanDomain.gcd F radLP;
    let J_i : Polynomial K := F / g_i;
    let C_i : Polynomial K := Polynomial.derivative (L * π * F);
    J_i.Monic ∧ IsCoprime J_i (L * π) ∧
    Polynomial.resultant J_i C_i =
      Polynomial.resultant J_i (L * π * g_i) * Polynomial.resultant J_i (Polynomial.derivative J_i) ∧
    IsUnit (Polynomial.resultant J_i (L * π * g_i)))
)) := by
  classical
  intro h
  -- The Euclidean gcd need not be monic.  Here the last nonzero remainder is -1.
  have hF : (X - C (-1 : ZMod 3)).Monic := monic_X_sub_C _
  have hsq : Squarefree (X - C (-1 : ZMod 3)) :=
    (irreducible_X_sub_C _).squarefree
  have m := ((h (ZMod 3)).2.2 X 1 (X - C (-1)) monic_X monic_one squarefree_one hF
    (fun p _ hp _ hd => hp.not_isUnit (hsq p (by rwa [← sq])))).1
  let K := ZMod 3
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
    (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
      (Classical.decPred _) Finset.univ).image (monicPoly d);
  let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
    Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
      @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d));
  change ((X - C (-1 : K)) / EuclideanDomain.gcd (X - C (-1 : K))
    (∏ p ∈ primesDiv (X * 1), p)).Monic at m
  have hX : primesDiv X = {X} := by
    ext p
    simp only [primesDiv, natDegree_X, Finset.mem_biUnion, Finset.mem_filter,
      irrOfDeg, Finset.mem_image, Finset.mem_singleton, Finset.mem_range]
    constructor
    · rintro ⟨d, hd, ⟨c, ⟨_, hi⟩, rfl⟩, hdiv⟩
      apply eq_of_monic_of_associated _ monic_X (hi.associated_of_dvd irreducible_X hdiv)
      interval_cases d
      · simp [monicPoly, poly]
      · simpa [monicPoly, poly, Fin.sum_univ_one] using monic_X_add_C (c 0)
    · rintro rfl
      refine ⟨1, by decide, ⟨fun _ => 0, ⟨Finset.mem_univ _, ?_⟩, ?_⟩, dvd_refl _⟩
      · simpa [monicPoly, poly] using (irreducible_X : Irreducible (X : Polynomial K))
      · simp [monicPoly, poly]
  have hg : EuclideanDomain.gcd (X - C (-1 : K)) X = -1 := by
    rw [EuclideanDomain.gcd_val, mod_X_sub_C_eq_C_eval, eval_X, map_neg, map_one]
    exact EuclideanDomain.gcd_eq_left.mpr isUnit_neg_one.dvd
  have hd : (X - C (-1 : K)) / (-1) = -(X - C (-1 : K)) := by
    apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ isUnit_neg_one.ne_zero
      isUnit_neg_one.dvd).mpr
    simp
  rw [mul_one, hX, Finset.prod_singleton, hg, hd, Monic.def, leadingCoeff_neg,
    Monic.def.mp hF] at m
  exact (by decide : (-1 : ZMod 3) ≠ 1) m
