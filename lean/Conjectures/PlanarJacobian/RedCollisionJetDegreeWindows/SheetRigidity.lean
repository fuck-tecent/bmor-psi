import Mathlib
import Conjectures.PlanarJacobian.LineBezout


noncomputable section

namespace Conjectures.PlanarJacobian.RedCollisionJetDegreeWindowsAux

open MvPolynomial

abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

private lemma sum_two (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  classical
  simp [Finsupp.sum_of_support_subset d (Finset.subset_univ d.support)]


private lemma poly_eval₂_sum {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : S) (s : Finset ι) (p : ι → Polynomial R) :
    Polynomial.eval₂ φ x (∑ i ∈ s, p i) = ∑ i ∈ s, Polynomial.eval₂ φ x (p i) :=
  map_sum (Polynomial.eval₂RingHom φ x) p s

private lemma poly_eval₂_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : S) (s : Finset ι) (p : ι → Polynomial R) :
    Polynomial.eval₂ φ x (∏ i ∈ s, p i) = ∏ i ∈ s, Polynomial.eval₂ φ x (p i) :=
  map_prod (Polynomial.eval₂RingHom φ x) p s

private lemma clear_denom_poly_monic (g : Polynomial ℚ) (hg : g.Monic) (_hdeg : 1 ≤ g.natDegree) :
    ∃ (N : ℕ) (f : Polynomial ℤ), 0 < N ∧ f.Monic ∧ f.natDegree = g.natDegree ∧
      ∀ {L : Type*} [Field L] [Algebra ℚ L] (α : L),
        Polynomial.aeval α g = 0 →
        Polynomial.eval₂ (Int.castRingHom L) ((N : L) * α) f = 0 := by
  classical
  let d := g.natDegree
  let N : ℕ := ∏ i ∈ Finset.range d, (g.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (g.coeff i).pos
  let f : Polynomial ℤ :=
    Polynomial.X ^ d +
      ∑ i ∈ Finset.range d,
        Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
          Polynomial.X ^ i
  have htail_deg : (∑ i ∈ Finset.range d,
      Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
        Polynomial.X ^ i).degree < (Polynomial.X ^ d : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi => ?_
    have hilt : i < d := Finset.mem_range.mp hi
    calc (Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
            Polynomial.X ^ i).degree
        ≤ (Polynomial.C (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num)).degree +
            (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl
      _ < (d : WithBot ℕ) := by rw [zero_add]; exact_mod_cast hilt
  have hf_mon : f.Monic := (Polynomial.monic_X_pow d).add_of_left htail_deg
  have hf_deg : f.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt htail_deg, Polynomial.natDegree_X_pow]
  refine ⟨N, f, hN_pos, hf_mon, hf_deg, fun {L} _ _ α hα => ?_⟩
  have hterm : ∀ i ∈ Finset.range d,
      (Int.castRingHom L) (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) *
        ((N : L) * α) ^ i =
      (N : L) ^ d * (algebraMap ℚ L (g.coeff i) * α ^ i) := by
    intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    have hdvd1 : (g.coeff i).den ∣ N := Finset.dvd_prod_of_mem _ hi
    have hdvd : (g.coeff i).den ∣ N ^ (d - i) :=
      dvd_trans hdvd1 (dvd_pow_self N (by omega))
    have hden_ne : ((g.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.coeff i).den_nz
    have hq : (((((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) : ℤ) : ℚ) =
        (N : ℚ) ^ (d - i) * g.coeff i := by
      simp only [Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, Nat.cast_pow, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
    have hcast : (Int.castRingHom L) (((N ^ (d - i) / (g.coeff i).den : ℕ) : ℤ) * (g.coeff i).num) =
        algebraMap ℚ L ((N : ℚ) ^ (d - i) * g.coeff i) := by
      rw [← hq, Int.coe_castRingHom]
      exact (map_intCast (algebraMap ℚ L) _).symm
    rw [hcast, map_mul, map_pow, map_natCast, mul_pow]
    have hpow : (N : L) ^ (d - i) * (N : L) ^ i = (N : L) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hilt)]
    calc (N : L) ^ (d - i) * algebraMap ℚ L (g.coeff i) * ((N : L) ^ i * α ^ i)
        = ((N : L) ^ (d - i) * (N : L) ^ i) * (algebraMap ℚ L (g.coeff i) * α ^ i) := by ring
      _ = (N : L) ^ d * (algebraMap ℚ L (g.coeff i) * α ^ i) := by rw [hpow]
  have hev : Polynomial.eval₂ (Int.castRingHom L) ((N : L) * α) f =
      (N : L) ^ d * Polynomial.aeval α g := by
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
    rw [poly_eval₂_sum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow]
    have hg_sum : Polynomial.aeval α g =
        α ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ L (g.coeff i) * α ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [d, Algebra.smul_def]
      congr 1
      have hlc : g.coeff g.natDegree = 1 := hg.leadingCoeff
      rw [hlc, map_one, one_mul]
    rw [hg_sum]; ring
  rw [hev, hα, mul_zero]

private lemma clear_denom_poly_rat {ι : Type*} [Fintype ι] (p : ι → Polynomial ℚ) :
    ∃ (M₀ : ℕ) (h : ι → Polynomial ℤ), 0 < M₀ ∧
      ∀ u : ι, (h u).map (Int.castRingHom ℚ) = Polynomial.C (M₀ : ℚ) * p u := by
  classical
  let M₀ : ℕ := ∏ u : ι, ∏ i ∈ Finset.range ((p u).natDegree + 1), ((p u).coeff i).den
  have hM₀_pos : 0 < M₀ :=
    Finset.prod_pos fun u _ => Finset.prod_pos fun i _ => ((p u).coeff i).pos
  let h : ι → Polynomial ℤ := fun u =>
    ∑ i ∈ Finset.range ((p u).natDegree + 1),
      Polynomial.C (((M₀ / ((p u).coeff i).den : ℕ) : ℤ) * ((p u).coeff i).num) *
        Polynomial.X ^ i
  refine ⟨M₀, h, hM₀_pos, fun u => ?_⟩
  simp only [h, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  conv_rhs => rw [(p u).as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hdvd1 : ((p u).coeff i).den ∣ ∏ j ∈ Finset.range ((p u).natDegree + 1), ((p u).coeff j).den :=
    Finset.dvd_prod_of_mem _ hi
  have hdvd : ((p u).coeff i).den ∣ M₀ :=
    dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))
  have hden_ne : (((p u).coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((p u).coeff i).den_nz
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden_ne, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]

private lemma homog_eval_eq {σ : Type*} {K : Type*} [CommRing K]
    (M₀ : ℕ) (h : σ → Polynomial ℤ) (P : MvPolynomial σ ℤ)
    (θ invM₀ : K) (hinv : (M₀ : K) * invM₀ = 1) :
    (M₀ : K) ^ P.totalDegree * eval₂Hom (Int.castRingHom K)
      (fun u => invM₀ * Polynomial.eval₂ (Int.castRingHom K) θ (h u)) P =
    Polynomial.eval₂ (Int.castRingHom K) θ
      (∑ m ∈ P.support,
        Polynomial.C (P.coeff m * (M₀ : ℤ) ^ (P.totalDegree - m.sum fun _ n => n)) *
          ∏ u ∈ m.support, h u ^ m u) := by
  classical
  set k := P.totalDegree
  conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [poly_eval₂_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg_le : (m.sum fun _ n => n) ≤ k := le_totalDegree hm
  rw [eval₂Hom_monomial, Finsupp.prod, map_mul, map_pow, poly_eval₂_prod]
  simp only [Polynomial.eval₂_pow, Int.coe_castRingHom, Int.cast_natCast]
  have hprod_mul : ∏ u ∈ m.support, (invM₀ * Polynomial.eval₂ (Int.castRingHom K) θ (h u)) ^ m u =
      invM₀ ^ (m.sum fun _ n => n) *
        ∏ u ∈ m.support, (Polynomial.eval₂ (Int.castRingHom K) θ (h u)) ^ m u := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_mul]
  have hM_split : (M₀ : K) ^ k = (M₀ : K) ^ (k - m.sum fun _ n => n) * (M₀ : K) ^ (m.sum fun _ n => n) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg_le]
  have hcancel : (M₀ : K) ^ (m.sum fun _ n => n) * invM₀ ^ (m.sum fun _ n => n) = 1 := by
    rw [← mul_pow, hinv, one_pow]
  calc (M₀ : K) ^ k * ((P.coeff m : K) * (invM₀ ^ (m.sum fun _ n => n) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u))
      = (P.coeff m : K) * (M₀ : K) ^ (k - m.sum fun _ n => n) *
          ((M₀ : K) ^ (m.sum fun _ n => n) * invM₀ ^ (m.sum fun _ n => n)) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u := by
            rw [hM_split]; ring
    _ = (P.coeff m : K) * (M₀ : K) ^ (k - m.sum fun _ n => n) *
          ∏ u ∈ m.support, Polynomial.eval₂ (Int.castRingHom K) θ (h u) ^ m u := by
            rw [hcancel, mul_one]


private lemma schur_exists_prime_root (f : Polynomial ℤ) (hf_mon : f.Monic)
    (hdeg : 1 ≤ f.natDegree) (N₁ : ℕ) :
    ∃ q : ℕ, N₁ < q ∧ q.Prime ∧ ∃ n : ℤ, (q : ℤ) ∣ f.eval n := by
  by_cases hc0 : f.coeff 0 = 0
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N₁ + 1)
    exact ⟨q, by omega, hq_prime, 0, by rw [← Polynomial.coeff_zero_eq_eval_zero, hc0]; exact dvd_zero _⟩
  · let c : ℤ := f.coeff 0
    let P : ℕ := (max N₁ c.natAbs).factorial
    have hP_pos : 0 < P := Nat.factorial_pos _
    let B : ℕ := 2 + c.natAbs + ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
    let s : ℤ := if 0 < c then 1 else -1
    have hcs : c * s = (c.natAbs : ℤ) := by
      dsimp only [s]
      split_ifs with h
      · rw [mul_one]; exact (Int.natAbs_of_nonneg (le_of_lt h)).symm
      · push Not at h
        have hlt : c < 0 := lt_of_le_of_ne h hc0
        rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
    let T : ℤ := c * (P : ℤ) * (B : ℤ) * s
    have hT_eq : T = (c.natAbs : ℤ) * (P : ℤ) * (B : ℤ) := by
      dsimp only [T]; linear_combination (P : ℤ) * (B : ℤ) * hcs
    have hc_abs_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
    have hT_ge_B : (B : ℤ) ≤ T := by
      rw [hT_eq]
      have h1 : (1 : ℤ) ≤ (c.natAbs : ℤ) * (P : ℤ) := by
        have : 1 ≤ c.natAbs * P := Nat.mul_pos hc_abs_pos hP_pos
        exact_mod_cast this
      nlinarith
    have hT_ge1 : (1 : ℤ) ≤ T := by
      have : (2 : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
      omega
    -- Show f.eval T ≥ 2 + c.natAbs
    have hev_ge : (2 : ℤ) + (c.natAbs : ℤ) ≤ f.eval T := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      have hlc : f.coeff f.natDegree = 1 := hf_mon.leadingCoeff
      rw [hlc, one_mul]
      have htail : -(∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ)) *
          T ^ (f.natDegree - 1) ≤ ∑ i ∈ Finset.range f.natDegree, f.coeff i * T ^ i := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro i hi
        have hilt : i < f.natDegree := Finset.mem_range.mp hi
        have hTi_le : T ^ i ≤ T ^ (f.natDegree - 1) :=
          pow_le_pow_right₀ hT_ge1 (by omega)
        have hTi_nn : 0 ≤ T ^ i := pow_nonneg (by omega) i
        have hc_ge : -((f.coeff i).natAbs : ℤ) ≤ f.coeff i := by
          rw [Int.natCast_natAbs]; exact neg_abs_le (f.coeff i)
        have h1 : -(((f.coeff i).natAbs : ℤ) * T ^ i) ≤ f.coeff i * T ^ i := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right hc_ge hTi_nn
        have h2 : -(((f.coeff i).natAbs : ℤ) * T ^ (f.natDegree - 1)) ≤
            -(((f.coeff i).natAbs : ℤ) * T ^ i) := by
          have := mul_le_mul_of_nonneg_left hTi_le (Nat.cast_nonneg (f.coeff i).natAbs)
          linarith
        exact le_trans h2 h1
      have hpow_split : T ^ f.natDegree = T * T ^ (f.natDegree - 1) := by
        conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ']
      have hTpow_ge1 : (1 : ℤ) ≤ T ^ (f.natDegree - 1) := one_le_pow₀ hT_ge1
      have hdiff : (2 : ℤ) + (c.natAbs : ℤ) ≤
          T - ∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ) := by
        have hsub : (∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ)) + (2 + (c.natAbs : ℤ)) = (B : ℤ) := by
          dsimp only [B]; push_cast; ring
        omega
      have hmain : ((2 : ℤ) + (c.natAbs : ℤ)) * T ^ (f.natDegree - 1) ≤
          T ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, f.coeff i * T ^ i := by
        rw [hpow_split]
        have := mul_le_mul_of_nonneg_right hdiff (by omega : (0 : ℤ) ≤ T ^ (f.natDegree - 1))
        linarith
      have hgt_c : (2 : ℤ) + (c.natAbs : ℤ) ≤ ((2 : ℤ) + (c.natAbs : ℤ)) * T ^ (f.natDegree - 1) := by
        nlinarith
      linarith
    -- Factor f.eval T = c * (1 + P * M)
    let M : ℤ := ∑ i ∈ Finset.range f.natDegree,
      f.coeff (i + 1) * ((B : ℤ) * s) * T ^ i
    have hfac : f.eval T = c * (1 + (P : ℤ) * M) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, M, Finset.mul_sum]
      rw [add_comm]
      have hterm : ∀ i ∈ Finset.range f.natDegree,
          f.coeff (i + 1) * T ^ (i + 1) =
          c * ((P : ℤ) * (f.coeff (i + 1) * ((B : ℤ) * s) * T ^ i)) := by
        intro i _
        rw [pow_succ']
        dsimp only [T]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [c]; ring
    have hm_ge2 : 2 ≤ (1 + (P : ℤ) * M).natAbs := by
      have habs : (f.eval T).natAbs = c.natAbs * (1 + (P : ℤ) * M).natAbs := by
        rw [hfac, Int.natAbs_mul]
      have hgt : c.natAbs < (f.eval T).natAbs := by omega
      rw [habs] at hgt
      by_contra hle
      have hcases : (1 + (P : ℤ) * M).natAbs ≤ 1 := by omega
      have := Nat.mul_le_mul_left c.natAbs hcases
      omega
    let q : ℕ := (1 + (P : ℤ) * M).natAbs.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_abs : q ∣ (1 + (P : ℤ) * M).natAbs := Nat.minFac_dvd _
    have hq_dvd_z : (q : ℤ) ∣ 1 + (P : ℤ) * M := Int.ofNat_dvd_left.mpr hq_dvd_abs
    have hq_gt : N₁ < q := by
      by_contra hle; push Not at hle
      have hq_dvd_P : q ∣ P := Nat.dvd_factorial hq_prime.pos (le_trans hle (le_max_left _ _))
      have hq_dvd_Pz : (q : ℤ) ∣ (P : ℤ) * M := dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hq_dvd_P) M
      have hq_dvd_1 : (q : ℤ) ∣ 1 := by
        have := dvd_sub hq_dvd_z hq_dvd_Pz
        simpa using this
      have hq1 : q ∣ 1 := Int.ofNat_dvd.mp hq_dvd_1
      exact hq_prime.not_dvd_one hq1
    refine ⟨q, hq_gt, hq_prime, T, ?_⟩
    rw [hfac]
    exact dvd_mul_of_dvd_right hq_dvd_z c

private lemma prime_spec_aux {ι : Type} [Fintype ι]
    (E : Set (MvPolynomial ι ℤ))
    (L : Type) [Field L] [Algebra ℚ L] [Algebra.FiniteType ℚ L]
    (φ : MvPolynomial ι ℚ →+* L) (hφ : ∀ P ∈ E, φ (map (Int.castRingHom ℚ) P) = 0) :
    ∃ (M₀ : ℕ) (f : Polynomial ℤ), 0 < M₀ ∧ f.Monic ∧ 1 ≤ f.natDegree ∧
      ∀ (K : Type) [Field K] (θ : K),
        (M₀ : K) ≠ 0 →
        Polynomial.eval₂ (Int.castRingHom K) θ f = 0 →
        ∃ ψ : MvPolynomial ι ℤ →+* K, ∀ P ∈ E, ψ P = 0 := by
  classical
  have _ : CharZero L := charZero_of_injective_ringHom (algebraMap ℚ L).injective
  have _ : Module.Finite ℚ L := finite_of_finite_type_of_isJacobsonRing ℚ L
  have _ : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  have _ : Algebra.IsSeparable ℚ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element ℚ L
  let g := minpoly ℚ α
  have hα_int : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hg_mon : g.Monic := minpoly.monic hα_int
  have hg_deg_pos : 1 ≤ g.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hα_int)
  obtain ⟨N, f, hN_pos, hf_mon, hf_deg, hf_root⟩ := clear_denom_poly_monic g hg_mon hg_deg_pos
  let β : L := (N : L) * α
  have hβ_root : Polynomial.eval₂ (Int.castRingHom L) β f = 0 :=
    hf_root α (minpoly.aeval ℚ α)
  have hβ_int : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hβ_top : IntermediateField.adjoin ℚ ({β} : Set L) = ⊤ := by
    rw [← hα_top]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hN_mem : (N : L) ∈ IntermediateField.adjoin ℚ ({α} : Set L) := by
        rw [show (N : L) = algebraMap ℚ L (N : ℚ) by simp]
        exact IntermediateField.algebraMap_mem _ _
      exact mul_mem hN_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hN_ne : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hα_eq : α = (algebraMap ℚ L (N : ℚ)⁻¹) * β := by
        simp [β, ← mul_assoc, inv_mul_cancel₀ hN_ne]
      rw [hα_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self ℚ β)
  have hminβ_deg : (minpoly ℚ β).natDegree = f.natDegree := by
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = g.natDegree :=
      IntermediateField.adjoin.finrank hα_int
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set L)) = (minpoly ℚ β).natDegree :=
      IntermediateField.adjoin.finrank hβ_int
    rw [hα_top] at h1
    rw [hβ_top] at h2
    omega
  have hrem_zero : ∀ r : Polynomial ℤ,
      r.natDegree < f.natDegree →
      Polynomial.eval₂ (Int.castRingHom L) β r = 0 → r = 0 := by
    intro r hr_lt hr_ev
    by_contra hr0
    have hmap_ne : r.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      exact hr0 (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have haeval : Polynomial.aeval β (r.map (Int.castRingHom ℚ)) = 0 := by
      have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hr_ev
    have hdvd : minpoly ℚ β ∣ r.map (Int.castRingHom ℚ) := minpoly.dvd ℚ β haeval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hmap_ne
    have hdeg_map : (r.map (Int.castRingHom ℚ)).natDegree = r.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective r
    omega
  have hex_p : ∀ u : ι, ∃ p : Polynomial ℚ, Polynomial.aeval β p = φ (X u) := by
    intro u
    have hmem : φ (X u) ∈ (IntermediateField.adjoin ℚ ({β} : Set L)).toSubalgebra := by
      rw [hβ_top]; trivial
    rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose p_u hp_u using hex_p
  obtain ⟨M₀, h_u, hM₀_pos, hh_u⟩ := clear_denom_poly_rat p_u
  have hh_eval : ∀ u : ι,
      Polynomial.eval₂ (Int.castRingHom L) β (h_u u) = (M₀ : L) * φ (X u) := by
    intro u
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
      RingHom.ext_int _ _
    have h1 : Polynomial.aeval β ((h_u u).map (Int.castRingHom ℚ)) =
        Polynomial.eval₂ (Int.castRingHom L) β (h_u u) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    rw [← h1, hh_u u, map_mul, Polynomial.aeval_C, hp_u u]
    simp
  refine ⟨M₀, f, hM₀_pos, hf_mon, by omega, fun K _ θ hM₀_ne hf_θ => ?_⟩
  let cK : ι → K := fun u => (M₀ : K)⁻¹ * Polynomial.eval₂ (Int.castRingHom K) θ (h_u u)
  refine ⟨eval₂Hom (Int.castRingHom K) cK, fun P hP => ?_⟩
  let k := P.totalDegree
  let Q : Polynomial ℤ :=
    ∑ m ∈ P.support,
      Polynomial.C (P.coeff m * (M₀ : ℤ) ^ (k - m.sum fun _ n => n)) *
        ∏ u ∈ m.support, h_u u ^ m u
  have hQL : Polynomial.eval₂ (Int.castRingHom L) β Q = 0 := by
    have hM₀L_ne : (M₀ : L) ≠ 0 := Nat.cast_ne_zero.mpr hM₀_pos.ne'
    have h1 := homog_eval_eq M₀ h_u P β (M₀ : L)⁻¹ (mul_inv_cancel₀ hM₀L_ne)
    rw [← h1]
    have hcL : (fun u : ι => (M₀ : L)⁻¹ * Polynomial.eval₂ (Int.castRingHom L) β (h_u u)) =
        fun u => φ (X u) := by
      funext u; rw [hh_eval u, ← mul_assoc, inv_mul_cancel₀ hM₀L_ne, one_mul]
    rw [hcL]
    have hev_mk : eval₂Hom (Int.castRingHom L) (fun u => φ (X u)) P =
        φ (map (Int.castRingHom ℚ) P) := by
      rw [← RingHom.comp_apply φ (map (Int.castRingHom ℚ))]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · intro u; simp
    rw [hev_mk, hφ P hP, mul_zero]
  have hf_dvd_Q : f ∣ Q := by
    have hdiv := Polynomial.modByMonic_add_div Q f
    have hrem_ev : Polynomial.eval₂ (Int.castRingHom L) β (Q %ₘ f) = 0 := by
      have h := congrArg (Polynomial.eval₂ (Int.castRingHom L) β) hdiv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hβ_root, zero_mul, add_zero, hQL] at h
      exact h
    have hrem0 : Q %ₘ f = 0 := by
      by_cases h0 : Q %ₘ f = 0
      · exact h0
      · have hdeg_lt := Polynomial.degree_modByMonic_lt Q hf_mon
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf_mon.ne_zero] at hdeg_lt
        exact hrem_zero (Q %ₘ f) (by exact_mod_cast hdeg_lt) hrem_ev
    rw [hrem0, zero_add] at hdiv
    exact ⟨Q /ₘ f, hdiv.symm⟩
  obtain ⟨W, hQW⟩ := hf_dvd_Q
  have hQK : Polynomial.eval₂ (Int.castRingHom K) θ Q = 0 := by
    rw [hQW, Polynomial.eval₂_mul, hf_θ, zero_mul]
  have hK := homog_eval_eq M₀ h_u P θ (M₀ : K)⁻¹ (mul_inv_cancel₀ hM₀_ne)
  rw [hQK] at hK
  have hpow_ne : (M₀ : K) ^ k ≠ 0 := pow_ne_zero k hM₀_ne
  exact (mul_eq_zero.mp hK).resolve_left hpow_ne

theorem exists_prime_specialization {ι : Type} [Fintype ι]
    (E : Set (MvPolynomial ι ℤ))
    (hC : ∃ φ : MvPolynomial ι ℤ →+* ℂ, ∀ P ∈ E, φ P = 0) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∃ ψ : MvPolynomial ι ℤ →+* ZMod q, ∀ P ∈ E, ψ P = 0 := by
  classical
  let I : Ideal (MvPolynomial ι ℚ) := Ideal.span (map (Int.castRingHom ℚ) '' E)
  have hnot1 : (1 : MvPolynomial ι ℚ) ∉ I := by
    obtain ⟨φ, hφ⟩ := hC
    let φℚ : MvPolynomial ι ℚ →+* ℂ := eval₂Hom (algebraMap ℚ ℂ) (fun u => φ (X u))
    have hle : I ≤ RingHom.ker φℚ := by
      rw [Ideal.span_le]
      rintro _ ⟨P, hP, rfl⟩
      change φℚ (map (Int.castRingHom ℚ) P) = 0
      have hcomp : φℚ.comp (map (Int.castRingHom ℚ)) = φ := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp [φℚ]
        · intro u; simp [φℚ]
      rw [← RingHom.comp_apply, hcomp]
      exact hφ P hP
    intro h1
    have h0 : φℚ 1 = 0 := hle h1
    rw [map_one] at h0
    exact one_ne_zero h0
  obtain ⟨M, hM_max, hIM⟩ :=
    Ideal.exists_le_maximal I (fun htop => hnot1 (htop ▸ Submodule.mem_top))
  let _ : M.IsMaximal := hM_max
  let _ : Field (MvPolynomial ι ℚ ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType ℚ (MvPolynomial ι ℚ ⧸ M) :=
    Algebra.FiniteType.of_surjective
      ({ Ideal.Quotient.mk M with
         commutes' := fun q => by
           have h : (Ideal.Quotient.mk M).comp (algebraMap ℚ (MvPolynomial ι ℚ)) =
               algebraMap ℚ (MvPolynomial ι ℚ ⧸ M) := Subsingleton.elim _ _
           exact RingHom.congr_fun h q } :
        MvPolynomial ι ℚ →ₐ[ℚ] (MvPolynomial ι ℚ ⧸ M))
      (fun y => Ideal.Quotient.mk_surjective y)
  obtain ⟨M₀, f, hM₀_pos, hf_mon, hf_deg, hlift⟩ :=
    prime_spec_aux E (MvPolynomial ι ℚ ⧸ M) (Ideal.Quotient.mk M)
      (fun P hP => Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span ⟨P, hP, rfl⟩)))
  obtain ⟨q, hq_gt, hq_prime, n, hdvd⟩ := schur_exists_prime_root f hf_mon hf_deg (max B M₀)
  let _ : Fact q.Prime := ⟨hq_prime⟩
  have hBq : B < q := lt_of_le_of_lt (le_max_left B M₀) hq_gt
  have hM₀q : M₀ < q := lt_of_le_of_lt (le_max_right B M₀) hq_gt
  have hM₀_ne : (M₀ : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ M₀ := (CharP.cast_eq_zero_iff (ZMod q) q M₀).mp h0
    have hle := Nat.le_of_dvd hM₀_pos hd
    omega
  have hf_root : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) f = 0 := by
    have h1 : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) f =
        ((f.eval n : ℤ) : ZMod q) := by
      rw [← Polynomial.eval_map]; simp
    rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  exact ⟨q, hBq, hq_prime, hlift (ZMod q) (n : ZMod q) hM₀_ne hf_root⟩


theorem gi_chain (F : Fin 2 → Plane ℂ) (P : Plane ℂ) (i : Fin 2) :
    pderiv i (bind₁ F P) = pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private lemma gi_drop {p : Plane ℂ} {i : Fin 2} (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s.degree < p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ p.totalDegree at h
    simp only [map_add, Finsupp.degree_single] at h
    omega
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb

theorem gi_injective (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    Function.Injective (bind₁ F) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  induction p using (measure (fun t : Plane ℂ => t.totalDegree)).wf.induction with
  | h p ih =>
    have hh (i : Fin 2) := gi_chain F p i
    simp only [h, map_zero] at hh
    have kh (i : Fin 2) : bind₁ F (pderiv i p) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hJ.ne_zero
      fin_cases i
      · change (_ - _) * bind₁ F (pderiv 0 p) = 0
        linear_combination pderiv 0 (F 1) * hh 1 - pderiv 1 (F 1) * hh 0
      · change (_ - _) * bind₁ F (pderiv 1 p) = 0
        linear_combination pderiv 1 (F 0) * hh 0 - pderiv 0 (F 0) * hh 1
    have hz (i : Fin 2) : pderiv i p = 0 := by
      by_contra hn
      exact hn (ih _ (gi_drop hn) (kh i))
    have he : p = C (p.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · simp [hs]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
        change s i ≠ 0 at hi
        have h := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
        rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
        change (0 : ℂ) = _ at h
        have ha : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right ha, Ne.symm hs]
    have hc := congrArg (bind₁ F) he
    have hzC : C (p.coeff 0) = (0 : Plane ℂ) := by simpa [h] using hc.symm
    exact he.trans hzC

theorem bind₁_mem_imageField (F : Fin 2 → Plane ℂ) (p : Plane ℂ) :
    algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p) ∈
      IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))) := by
  classical
  let K := IntermediateField.adjoin ℂ
    (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i)))
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [bind₁_C_right]
    change algebraMap ℂ (FractionRing (Plane ℂ)) c ∈ K
    exact IntermediateField.algebraMap_mem K c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right, map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

private lemma isAlgebraic_of_inj (F : Fin 2 → Plane ℂ) (hinj : Function.Injective (bind₁ F))
    (x : Plane ℂ) :
    IsAlgebraic
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) x) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  let D := max 1 (max (F 0).totalDegree (max (F 1).totalDegree x.totalDegree))
  let m := (3 * D + 2) ^ 2
  let N := 3 * m * D
  let T := Fin m × Fin m × Fin m
  let B := Fin (N + 1) × Fin (N + 1)
  let mon : T → A := fun t => F 0 ^ t.1.1 * F 1 ^ t.2.1.1 * x ^ t.2.2.1
  let poly : (T → ℂ) →ₗ[ℂ] A :=
    { toFun := fun w => ∑ t : T, C (w t) * mon t
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← smul_eq_C_mul]
        rfl }
  let evB : A →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun p b => p.coeff (Finsupp.single 0 b.1.1 + Finsupp.single 1 b.2.1)
      map_add' := fun p q => by
        ext b
        exact (MvPolynomial.lcoeff ℂ _).map_add p q
      map_smul' := fun c p => by
        ext b
        exact MvPolynomial.coeff_smul _ c p }
  let Ψ : (T → ℂ) →ₗ[ℂ] (B → ℂ) := evB.comp poly
  have hlt : Module.finrank ℂ (B → ℂ) < Module.finrank ℂ (T → ℂ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      B, T, Fintype.card_prod, Fintype.card_fin]
    have hD1 : 1 ≤ D := le_max_left _ _
    have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
    have hN1 : N + 1 ≤ (3 * D + 1) * m := by dsimp only [N]; nlinarith
    have hsq : (3 * D + 1) ^ 2 < m := by dsimp only [m]; nlinarith
    have h1 : (N + 1) * (N + 1) ≤ ((3 * D + 1) * m) * ((3 * D + 1) * m) :=
      Nat.mul_le_mul hN1 hN1
    have h2 : ((3 * D + 1) * m) * ((3 * D + 1) * m) = (3 * D + 1) ^ 2 * (m * m) := by ring
    have h3 : (3 * D + 1) ^ 2 * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right hsq (by nlinarith)
    omega
  have hnotinj : ¬ Function.Injective Ψ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    omega
  have hexw : ∃ w : T → ℂ, w ≠ 0 ∧ Ψ w = 0 := by
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨w₁, w₂, heq, hne⟩ := hnotinj
    exact ⟨w₁ - w₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨w, hw_ne, hΨw⟩ := hexw
  have hdeg_poly : (poly w).totalDegree ≤ N := by
    apply totalDegree_finsetSum_le
    intro t _
    calc (C (w t) * mon t).totalDegree
        ≤ (C (w t)).totalDegree + (mon t).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ((F 0 ^ t.1.1 * F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree) := by
          rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
      _ ≤ (F 0 ^ t.1.1).totalDegree + (F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree := by
          rw [zero_add]; exact Nat.add_le_add_right (totalDegree_mul _ _) _
      _ ≤ t.1.1 * (F 0).totalDegree + t.2.1.1 * (F 1).totalDegree + t.2.2.1 * x.totalDegree := by
          exact Nat.add_le_add (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _))
            (totalDegree_pow _ _)
      _ ≤ m * D + m * D + m * D := by
          have h0 : (F 0).totalDegree ≤ D :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h1 : (F 1).totalDegree ≤ D :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have h2 : x.totalDegree ≤ D :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul t.1.2.le h0) (Nat.mul_le_mul t.2.1.2.le h1))
            (Nat.mul_le_mul t.2.2.2.le h2)
      _ = N := by dsimp only [N]; ring
  have hpoly0 : poly w = 0 := by
    ext s
    rw [show (0 : A).coeff s = 0 by simp]
    by_cases hs : s 0 ≤ N ∧ s 1 ≤ N
    · have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hs_eq]
      have h := congrFun hΨw (⟨s 0, Nat.lt_succ_of_le hs.1⟩, ⟨s 1, Nat.lt_succ_of_le hs.2⟩)
      exact h
    · by_contra hne
      have hle := le_totalDegree (mem_support_iff.mpr hne)
      rw [sum_two] at hle
      omega
  let P : Fin m → A := fun c =>
    ∑ a : Fin m, ∑ b : Fin m, C (w (a, b, c)) * X 0 ^ a.1 * X 1 ^ b.1
  have hsumP : ∑ c : Fin m, bind₁ F (P c) * x ^ c.1 = 0 := by
    rw [← hpoly0]
    dsimp only [poly, mon, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type]
    have hswap : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) =
        ∑ c : Fin m, ∑ b : Fin m, C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [P, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hmon_eq : ∀ (r : ℂ) (a b : ℕ),
      C r * X (0 : Fin 2) ^ a * X (1 : Fin 2) ^ b =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b) r := by
    intro r a b
    rw [C_mul_X_pow_eq_monomial, ← one_mul (X (1 : Fin 2) ^ b), ← C_1,
      C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hex_c0 : ∃ c₀ : Fin m, P c₀ ≠ 0 := by
    have ⟨t₀, ht₀⟩ : ∃ t₀ : T, w t₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    refine ⟨t₀.2.2, fun h0 => ht₀ ?_⟩
    have hcoeff := congrArg (fun p : A => p.coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1)) h0
    rw [show (0 : A).coeff _ = 0 by simp] at hcoeff
    have hval : (P t₀.2.2).coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1) = w t₀ := by
      dsimp only [P]
      rw [coeff_sum, Finset.sum_eq_single t₀.1]
      · rw [coeff_sum, Finset.sum_eq_single t₀.2.1]
        · rw [hmon_eq, coeff_monomial]
          simp
        · intro b _ hb
          rw [hmon_eq, coeff_monomial, ite_eq_right]
          intro heq
          exfalso
          apply hb
          apply Fin.ext
          have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
          simpa using h1
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro b _
        rw [hmon_eq, coeff_monomial, ite_eq_right]
        intro heq
        exfalso
        apply ha
        apply Fin.ext
        have h0' := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        simpa using h0'
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hval.symm.trans hcoeff
  obtain ⟨c₀, hc₀⟩ := hex_c0
  let Q : Polynomial K :=
    ∑ c : Fin m, Polynomial.C (⟨algebraMap A L (bind₁ F (P c)), bind₁_mem_imageField F (P c)⟩ : K) *
      Polynomial.X ^ c.1
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff c₀.1) hQ0
    rw [Polynomial.coeff_zero] at hcoeff
    have hval : Q.coeff c₀.1 = ⟨algebraMap A L (bind₁ F (P c₀)), bind₁_mem_imageField F (P c₀)⟩ := by
      change Polynomial.lcoeff K c₀.1 Q = _
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single c₀]
      · simp [Polynomial.lcoeff_apply]
      · intro c _ hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right]
        intro h
        exact absurd (Fin.ext h.symm) hc
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at hcoeff
    have hval0 : algebraMap A L (bind₁ F (P c₀)) = 0 := congrArg Subtype.val hcoeff
    have hbind0 : bind₁ F (P c₀) = 0 := IsFractionRing.injective A L (by simpa using hval0)
    exact hc₀ (hinj (by simpa using hbind0))
  · dsimp only [Q]
    rw [map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    change ∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1 = 0
    have h1 : (∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1) =
        algebraMap A L (∑ c : Fin m, bind₁ F (P c) * x ^ c.1) := by
      simp only [map_sum, map_mul, map_pow]
    rw [h1, hsumP, map_zero]

theorem finiteDimensional_imageField (F : Fin 2 → Plane ℂ)
    (hinj : Function.Injective (bind₁ F)) :
    FiniteDimensional
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (FractionRing (Plane ℂ)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have h1 : IsIntegral K (algebraMap A L (X 0)) := (isAlgebraic_of_inj F hinj (X 0)).isIntegral
  have h2 : IsIntegral K (algebraMap A L (X 1)) := (isAlgebraic_of_inj F hinj (X 1)).isIntegral
  let K' : IntermediateField K L :=
    IntermediateField.adjoin K ({algebraMap A L (X 0), algebraMap A L (X 1)} : Set L)
  have hfin' : FiniteDimensional K K' :=
    IntermediateField.finiteDimensional_adjoin_pair h1 h2
  have htop : K' = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ r : A, algebraMap A L r ∈ K' := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have h : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
        rw [h]
        exact IntermediateField.algebraMap_mem K' _
      | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X r i hr =>
        rw [map_mul]
        refine mul_mem hr (IntermediateField.subset_adjoin K _ ?_)
        fin_cases i <;> simp
    exact div_mem (hmemA p) (hmemA q)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv



def compPow {R : Type*} [CommRing R] (S : Fin 2 → Plane R) : ℕ → Fin 2 → Plane R
  | 0 => X
  | n + 1 => fun i => bind₁ (compPow S n) (S i)

lemma map_compPow {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (T : Fin 2 → Plane R) (n : ℕ) (i : Fin 2) :
    map ψ (compPow T n i) = compPow (fun j => map ψ (T j)) n i := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    simp only [compPow, map_bind₁]
    exact congrArg (fun f => bind₁ f (map ψ (T i))) (funext fun j => ih j)

lemma compPow_add {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (m n : ℕ) (i : Fin 2) :
    compPow T (m + n) i = bind₁ (compPow T m) (compPow T n i) := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    rw [Nat.add_succ]
    change bind₁ (compPow T (m + n)) (T i) = bind₁ (compPow T m) (bind₁ (compPow T n) (T i))
    rw [bind₁_bind₁]
    exact congrArg (fun f => bind₁ f (T i)) (funext fun j => ih j)

lemma compPow_mul {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (m n : ℕ) :
    compPow (compPow T m) n = compPow T (m * n) := by
  induction n with
  | zero => simp [compPow]
  | succ n ih =>
    funext i
    rw [Nat.mul_succ]
    change bind₁ (compPow (compPow T m) n) (compPow T m i) = compPow T (m * n + m) i
    rw [ih, compPow_add]

lemma eval_compPow {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (n : ℕ) (x : Fin 2 → R) :
    (fun i => eval x (compPow T n i)) = (fun y i => eval y (T i))^[n] x := by
  induction n with
  | zero => funext i; simp [compPow]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext i
    change aeval x (bind₁ (compPow T n) (T i)) = _
    rw [aeval_bind₁]
    have heq : (fun j => aeval x (compPow T n j)) = (fun y j => eval y (T j))^[n] x := ih
    rw [heq]
    rfl

lemma bind₁_compPow_fix (T F : Fin 2 → Plane ℂ) (hTF : ∀ i, bind₁ T (F i) = F i)
    (n : ℕ) (i : Fin 2) : bind₁ (compPow T n) (F i) = F i := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    have h1 : bind₁ (compPow T (n + 1)) (F i) = bind₁ (compPow T n) (bind₁ T (F i)) := by
      rw [bind₁_bind₁]; rfl
    rw [h1, hTF i, ih i]

/-! ### 2. Serre's finite-field fixed-point theorem for prime-order plane automorphisms -/

private abbrev ExpIdx (D : ℕ) :=
  {e : Fin (D + 1) × Fin (D + 1) // e.1.val + e.2.val ≤ D}

private def expOf {D : ℕ} (e : ExpIdx D) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.val.1.val + Finsupp.single 1 e.val.2.val

private lemma expOf_zero {D : ℕ} (e : ExpIdx D) : expOf e 0 = e.val.1.val := by
  simp [expOf, show (0 : Fin 2) ≠ 1 by decide]

private lemma expOf_one {D : ℕ} (e : ExpIdx D) : expOf e 1 = e.val.2.val := by
  simp [expOf, show (1 : Fin 2) ≠ 0 by decide]

private lemma expOf_injective (D : ℕ) : Function.Injective (@expOf D) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simpa only [expOf_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · apply Fin.ext
    simpa only [expOf_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

private lemma finite_prime_order_has_fixed_point (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (g : (Fin 2 → ZMod q) → (Fin 2 → ZMod q))
    (hgp : ∀ x, g^[p] x = x) : ∃ x, g x = x := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hiter_mul : ∀ (k : ℕ) (x : Fin 2 → ZMod q), g^[p * k] x = x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hgp, ih]
  have hiter_mod : ∀ (n : ℕ) (x : Fin 2 → ZMod q), g^[n % p] x = g^[n] x := by
    intro n x
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [Function.iterate_add_apply, hiter_mul]
  let _ : MulAction (Multiplicative (ZMod p)) (Fin 2 → ZMod q) :=
    { smul := fun k x => g^[(Multiplicative.toAdd k).val] x
      one_smul := fun x => by
        change g^[(0 : ZMod p).val] x = x
        simp
      mul_smul := fun a b x => by
        change g^[(Multiplicative.toAdd a + Multiplicative.toAdd b).val] x =
          g^[(Multiplicative.toAdd a).val] (g^[(Multiplicative.toAdd b).val] x)
        rw [ZMod.val_add, hiter_mod, Function.iterate_add_apply] }
  have hpg : IsPGroup p (Multiplicative (ZMod p)) := by
    intro k
    refine ⟨1, ?_⟩
    rw [pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd k) = Multiplicative.ofAdd (0 : ZMod p)
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hndvd : ¬ p ∣ Nat.card (Fin 2 → ZMod q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    intro hdvd
    have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvdq
    omega
  obtain ⟨x, hx⟩ := hpg.nonempty_fixed_point_of_prime_not_dvd_card (Fin 2 → ZMod q) hndvd
  have h1 := hx (Multiplicative.ofAdd (1 : ZMod p))
  change g^[(1 : ZMod p).val] x = x at h1
  have hval1 : (1 : ZMod p).val = 1 := by
    simp [ZMod.val_one]
  rw [hval1, Function.iterate_one] at h1
  exact ⟨x, h1⟩

theorem serre_prime_order_fixed_point (S : Fin 2 → Plane ℂ) (p : ℕ) (hp : p.Prime)
    (hSp : compPow S p = X) : ∃ a : Fin 2 → ℂ, ∀ i, eval a (S i) = a i := by
  classical
  by_contra hnofix
  have hnozero : ∀ x : Fin 2 → ℂ, ¬ (eval x (S 0 - X 0) = 0 ∧ eval x (S 1 - X 1) = 0) := by
    intro x ⟨h0, h1⟩
    apply hnofix
    refine ⟨x, fun i => ?_⟩
    fin_cases i
    · exact sub_eq_zero.mp (by simpa using h0)
    · exact sub_eq_zero.mp (by simpa using h1)
  obtain ⟨U, V, hUV⟩ := (LineBezoutProof.bezout_iff (S 0 - X 0) (S 1 - X 1)).mpr hnozero
  let D : ℕ := max 1 (max (S 0).totalDegree (max (S 1).totalDegree (max U.totalDegree V.totalDegree)))
  let Idx := Fin 4 × ExpIdx D
  let Rℤ := MvPolynomial Idx ℤ
  let univP : Fin 4 → Plane Rℤ := fun k =>
    ∑ e : ExpIdx D, monomial (expOf e) (X (k, e) : Rℤ)
  let Su : Fin 2 → Plane Rℤ := fun i => univP ⟨i.val, by omega⟩
  let Uu : Plane Rℤ := univP 2
  let Vu : Plane Rℤ := univP 3
  let target : Fin 4 → Plane ℂ := ![S 0, S 1, U, V]
  have hdeg_target : ∀ k : Fin 4, (target k).totalDegree ≤ D := by
    intro k
    fin_cases k
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
  let evalC : Rℤ →+* ℂ :=
    eval₂Hom (Int.castRingHom ℂ) (fun u => (target u.1).coeff (expOf u.2))
  have hmap_univ : ∀ k : Fin 4, map evalC (univP k) = target k := by
    intro k
    ext s
    rw [map_sum, coeff_sum]
    by_cases hs : s 0 + s 1 ≤ D
    · let e₀ : ExpIdx D := ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs⟩
      have he₀ : expOf e₀ = s := by
        ext i; fin_cases i
        · exact expOf_zero e₀
        · exact expOf_one e₀
      rw [Finset.sum_eq_single e₀]
      · rw [map_monomial, coeff_monomial]
        simp only [he₀, ↓reduceIte]
        change eval₂ (Int.castRingHom ℂ) _ (X (k, e₀)) = (target k).coeff s
        rw [eval₂_X, he₀]
      · intro e _ hne
        rw [map_monomial, coeff_monomial, ite_eq_right]
        intro h; exact absurd (expOf_injective D (h.trans he₀.symm)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        have hsum : s.sum (fun _ n => n) = s 0 + s 1 := by
          simp [Finsupp.sum_of_support_subset s (Finset.subset_univ s.support)]
        have htd := hdeg_target k
        omega
      · intro e _
        rw [map_monomial, coeff_monomial, ite_eq_right]
        intro heq
        apply hs
        rw [← heq, expOf_zero, expOf_one]
        exact e.2
  have hmap_Su : ∀ i : Fin 2, map evalC (Su i) = S i := by
    intro i; fin_cases i
    · exact hmap_univ 0
    · exact hmap_univ 1
  let eqP : Fin 2 → Plane Rℤ := fun i => compPow Su p i - X i
  let eqB : Plane Rℤ := Uu * (Su 0 - X 0) + Vu * (Su 1 - X 1) - 1
  let E : Set Rℤ :=
    {P | (∃ (i : Fin 2) (s : Fin 2 →₀ ℕ), P = (eqP i).coeff s) ∨
      (∃ s : Fin 2 →₀ ℕ, P = eqB.coeff s)}
  have hC : ∃ φ : Rℤ →+* ℂ, ∀ P ∈ E, φ P = 0 := by
    refine ⟨evalC, fun P hP => ?_⟩
    rcases hP with ⟨i, s, rfl⟩ | ⟨s, rfl⟩
    · rw [← coeff_map]
      have h0 : map evalC (eqP i) = 0 := by
        dsimp only [eqP]
        rw [map_sub, map_compPow, map_X]
        have hfun : (fun j => map evalC (Su j)) = S := funext hmap_Su
        rw [hfun, hSp]
        exact sub_self _
      rw [h0]; simp
    · rw [← coeff_map]
      have h0 : map evalC eqB = 0 := by
        dsimp only [eqB, Uu, Vu]
        rw [map_sub, map_add, map_mul, map_mul, map_sub, map_sub, map_X, map_X, map_one,
          hmap_univ 2, hmap_univ 3, hmap_Su 0, hmap_Su 1]
        change U * (S 0 - X 0) + V * (S 1 - X 1) - 1 = 0
        rw [hUV, sub_self]
      rw [h0]; simp
  obtain ⟨q, hpq, hq_prime, ψ, hψ⟩ := exists_prime_specialization E hC p
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let Sbar : Fin 2 → Plane (ZMod q) := fun i => map ψ (Su i)
  let Ubar : Plane (ZMod q) := map ψ Uu
  let Vbar : Plane (ZMod q) := map ψ Vu
  have hSbar_p : compPow Sbar p = X := by
    funext i
    apply sub_eq_zero.mp
    ext s
    rw [show (0 : Plane (ZMod q)).coeff s = 0 by simp]
    have hmap : compPow Sbar p i - X i = map ψ (eqP i) := by
      dsimp only [eqP, Sbar]
      rw [map_sub, map_compPow, map_X]
    rw [hmap, coeff_map]
    exact hψ _ (Or.inl ⟨i, s, rfl⟩)
  have hUVbar : Ubar * (Sbar 0 - X 0) + Vbar * (Sbar 1 - X 1) = 1 := by
    apply sub_eq_zero.mp
    ext s
    rw [show (0 : Plane (ZMod q)).coeff s = 0 by simp]
    have hmap : Ubar * (Sbar 0 - X 0) + Vbar * (Sbar 1 - X 1) - 1 = map ψ eqB := by
      dsimp only [eqB, Ubar, Vbar, Sbar]
      rw [map_sub, map_add, map_mul, map_mul, map_sub, map_sub, map_X, map_X, map_one]
    rw [hmap, coeff_map]
    exact hψ _ (Or.inr ⟨s, rfl⟩)
  let g : (Fin 2 → ZMod q) → (Fin 2 → ZMod q) := fun x i => eval x (Sbar i)
  have hgp : ∀ x, g^[p] x = x := by
    intro x
    rw [← eval_compPow, hSbar_p]
    funext i; simp
  obtain ⟨x, hx⟩ := finite_prime_order_has_fixed_point p q hp hq_prime hpq g hgp
  have h01 := congrArg (eval x) hUVbar
  have h0 : eval x (Sbar 0 - X 0) = 0 := by
    rw [map_sub, eval_X, show eval x (Sbar 0) = g x 0 from rfl, hx, sub_self]
  have h1 : eval x (Sbar 1 - X 1) = 0 := by
    rw [map_sub, eval_X, show eval x (Sbar 1) = g x 1 from rfl, hx, sub_self]
  rw [map_add, map_mul, map_mul, h0, h1, mul_zero, mul_zero, add_zero, map_one] at h01
  exact zero_ne_one h01

/-! ### 3. Formal jet rigidity at a fixed point -/

abbrev Iℂ := idealOfVars (Fin 2) ℂ

lemma maps_I (B : Fin 2 → Plane ℂ) (hb : ∀ i, B i ∈ Iℂ) :
    Iℂ ≤ Iℂ.comap (bind₁ B).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change bind₁ B (X i) ∈ Iℂ
  simpa using hb i

lemma bind_diff {B₁ B₂ : Fin 2 → Plane ℂ} {n : ℕ}
    (hd : ∀ i, B₁ i - B₂ i ∈ Iℂ ^ n) (P : Plane ℂ) :
    bind₁ B₁ P - bind₁ B₂ P ∈ Iℂ ^ n := by
  let J := Iℂ ^ n
  apply (Ideal.Quotient.eq (I := J)).mp
  let π := Ideal.Quotient.mkₐ ℂ J
  have hh : π.comp (bind₁ B₁) = π.comp (bind₁ B₂) := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (bind₁ B₁ (X i)) = π (bind₁ B₂ (X i))
    rw [bind₁_X_right, bind₁_X_right]
    exact (Ideal.Quotient.eq (I := J)).mpr (hd i)
  exact DFunLike.congr_fun hh P

lemma quadratic_diff {B₁ B₂ : Fin 2 → Plane ℂ} {n : ℕ}
    (h1 : ∀ i, B₁ i ∈ Iℂ) (h2 : ∀ i, B₂ i ∈ Iℂ) (hd : ∀ i, B₁ i - B₂ i ∈ Iℂ ^ n)
    {P : Plane ℂ} (hp : P ∈ Iℂ ^ 2) :
    bind₁ B₁ P - bind₁ B₂ P ∈ Iℂ ^ (n + 1) := by
  rw [pow_two] at hp
  rw [pow_succ]
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro p hP q hQ
    rw [map_mul, map_mul, show bind₁ B₁ p * bind₁ B₁ q - bind₁ B₂ p * bind₁ B₂ q =
      (bind₁ B₁ p - bind₁ B₂ p) * bind₁ B₁ q + (bind₁ B₁ q - bind₁ B₂ q) * bind₁ B₂ p by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (bind_diff hd p) (maps_I B₁ h1 hQ))
      (Ideal.mul_mem_mul (bind_diff hd q) (maps_I B₂ h2 hP))
  · intro p q ep eq
    simp only [map_add]
    rw [show bind₁ B₁ p + bind₁ B₁ q - (bind₁ B₂ p + bind₁ B₂ q) =
      (bind₁ B₁ p - bind₁ B₂ p) + (bind₁ B₁ q - bind₁ B₂ q) by ring]
    exact Ideal.add_mem _ ep eq

lemma normal_mem (P : Plane ℂ) (h₀ : constantCoeff P = 0)
    (h₁ : ∀ j, constantCoeff (pderiv j P) = 0) : P ∈ Iℂ ^ 2 := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
  have h (j) : P.coeff (Finsupp.single j 1) = 0 := by
    have hz := h₁ j
    change (pderiv j P).coeff 0 = 0 at hz
    simpa [coeff_pderiv] using hz
  have cases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
    by_cases h0 : e 0 = 0
    · by_cases h1 : e 1 = 0
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right
        have h1' : e 1 = 1 := by omega
        ext i; fin_cases i <;> simp [h0, h1']
    · right; left
      have h0' : e 0 = 1 := by omega
      have h1' : e 1 = 0 := by omega
      ext i; fin_cases i <;> simp [h0', h1']
  rcases cases with rfl | rfl | rfl
  · exact h₀
  · exact h 0
  · exact h 1

lemma negligible {P : Plane ℂ} {n : ℕ} (hp : P ∈ Iℂ ^ n) (hd : P.totalDegree < n) :
    P = 0 := by
  ext e
  rw [show (0 : Plane ℂ).coeff e = 0 by simp]
  by_contra hz
  have ge := (mem_pow_idealOfVars_iff ..).mp hp e (MvPolynomial.mem_support_iff.mpr hz)
  have le : e.degree ≤ P.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr hz)
  omega

private lemma finite_order_tangent_id_eq_X (S : Fin 2 → Plane ℂ) (p : ℕ) (hp : 0 < p)
    (hSp : compPow S p = X) (hS2 : ∀ i, S i - X i ∈ Iℂ ^ 2) : S = X := by
  have hXmem : ∀ i : Fin 2, (X i : Plane ℂ) ∈ Iℂ := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hSmem : ∀ i : Fin 2, S i ∈ Iℂ := fun i => by
    have h1 : S i - X i ∈ Iℂ := Ideal.pow_le_self (by decide : 2 ≠ 0) (hS2 i)
    simpa using Ideal.add_mem Iℂ h1 (hXmem i)
  have hpow_mem : ∀ (k : ℕ), 2 ≤ k → ∀ i : Fin 2, S i - X i ∈ Iℂ ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k < 2
      · have hk1 : k + 1 = 2 := by omega
        rw [hk1]; exact hS2
      · have hih : ∀ i : Fin 2, S i - X i ∈ Iℂ ^ k := ih (by omega)
        let R : Fin 2 → Plane ℂ := fun i => S i - X i
        have hiter : ∀ m : ℕ, ∀ i : Fin 2,
            compPow S m i ∈ Iℂ ∧ compPow S m i - (X i + (m : ℂ) • R i) ∈ Iℂ ^ (k + 1) := by
          intro m
          induction m with
          | zero =>
            intro i
            simp [compPow, hXmem i]
          | succ m ihm =>
            intro i
            have hBm : ∀ j, compPow S m j ∈ Iℂ := fun j => (ihm j).1
            have hBm_X : ∀ j, compPow S m j - X j ∈ Iℂ ^ k := by
              intro j
              have h1 : compPow S m j - (X j + (m : ℂ) • R j) ∈ Iℂ ^ k :=
                Ideal.pow_le_pow_right (Nat.le_succ k) (ihm j).2
              have h2 : (m : ℂ) • R j ∈ Iℂ ^ k := by
                rw [smul_eq_C_mul]
                exact Ideal.mul_mem_left _ _ (hih j)
              have h3 := Ideal.add_mem (Iℂ ^ k) h1 h2
              convert h3 using 1; ring
            have hR_diff : bind₁ (compPow S m) (R i) - R i ∈ Iℂ ^ (k + 1) := by
              have h := quadratic_diff hBm hXmem hBm_X (hS2 i)
              simpa only [R, bind₁_X_left, AlgHom.id_apply] using h
            have hstep : compPow S (m + 1) i = compPow S m i + bind₁ (compPow S m) (R i) := by
              change bind₁ (compPow S m) (S i) = _
              have hSi : S i = X i + R i := by dsimp only [R]; ring
              rw [hSi, map_add, bind₁_X_right]
            refine ⟨?_, ?_⟩
            · rw [hstep]
              exact Ideal.add_mem Iℂ (hBm i) (maps_I (compPow S m) hBm
                (Ideal.pow_le_self (by decide : 2 ≠ 0) (hS2 i)))
            · rw [hstep]
              have hsum := Ideal.add_mem (Iℂ ^ (k + 1)) (ihm i).2 hR_diff
              convert hsum using 1
              rw [Nat.cast_succ, add_smul, one_smul]
              ring
        intro i
        have hp_mem := (hiter p i).2
        rw [hSp] at hp_mem
        have hneg : -((p : ℂ) • R i) ∈ Iℂ ^ (k + 1) := by
          convert hp_mem using 1; ring
        have hp_smul : (p : ℂ) • R i ∈ Iℂ ^ (k + 1) := by
          simpa using (Iℂ ^ (k + 1)).neg_mem hneg
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        have hinv := Ideal.mul_mem_left (Iℂ ^ (k + 1)) (C (p : ℂ)⁻¹) hp_smul
        rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp_ne, map_one, one_mul] at hinv
        exact hinv
  funext i
  apply sub_eq_zero.mp
  let k := max 2 ((S i - X i).totalDegree + 1)
  exact negligible (hpow_mem k (le_max_left _ _) i) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))

theorem fixed_point_rigidity (F S : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hFS : ∀ i, bind₁ S (F i) = F i) (p : ℕ) (hp : 0 < p) (hSp : compPow S p = X)
    (a : Fin 2 → ℂ) (ha : ∀ i, eval a (S i) = a i) : S = X := by
  let τp : Fin 2 → Plane ℂ := fun i => C (a i) + X i
  let τm : Fin 2 → Plane ℂ := fun i => X i - C (a i)
  have hτpm : ∀ i, bind₁ τp (τm i) = X i := fun i => by simp [τp, τm]
  have hτmp : ∀ i, bind₁ τm (τp i) = X i := fun i => by simp [τp, τm]
  let Ft : Fin 2 → Plane ℂ := fun i => bind₁ τp (F i)
  let St : Fin 2 → Plane ℂ := fun i => bind₁ τp (S i) - C (a i)
  have hSt_bind : ∀ P : Plane ℂ, bind₁ St (bind₁ τp P) = bind₁ τp (bind₁ S P) := by
    intro P
    rw [bind₁_bind₁, bind₁_bind₁]
    exact congrArg (fun f => bind₁ f P) (funext fun i => by simp [τp, St])
  have hFtSt : ∀ i, bind₁ St (Ft i) = Ft i := fun i => by
    dsimp only [Ft]
    rw [hSt_bind, hFS i]
  have hSt_compPow : ∀ n i, compPow St n i = bind₁ τp (compPow S n i) - C (a i) := by
    intro n
    induction n with
    | zero => intro i; simp [compPow, τp]
    | succ n ih =>
      intro i
      change bind₁ (compPow St n) (St i) = bind₁ τp (bind₁ (compPow S n) (S i)) - C (a i)
      dsimp only [St]
      rw [map_sub, bind₁_C_right, bind₁_bind₁, bind₁_bind₁]
      exact congrArg (fun P => P - C (a i))
        (congrArg (fun f => bind₁ f (S i)) (funext fun j => by
          dsimp only [τp]
          rw [map_add, bind₁_C_right, bind₁_X_right, ih j, add_sub_cancel]))
  have hSt_p : compPow St p = X := by
    funext i
    rw [hSt_compPow p i, hSp]
    simp [τp]
  have hSt0 : ∀ i, constantCoeff (St i) = 0 := by
    intro i
    dsimp only [St]
    rw [map_sub, constantCoeff_C]
    have hev : constantCoeff (bind₁ τp (S i)) = eval a (S i) := by
      rw [← eval_zero]
      change aeval (0 : Fin 2 → ℂ) (bind₁ τp (S i)) = aeval a (S i)
      rw [aeval_bind₁]
      congr 2; funext j; simp [τp]
    rw [hev, ha i, sub_self]
  have hτp_pd : ∀ i j : Fin 2, pderiv j (τp i) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [τp, pderiv_X]
  have hJ_Ft : IsUnit (pderiv 0 (Ft 0) * pderiv 1 (Ft 1) - pderiv 1 (Ft 0) * pderiv 0 (Ft 1)) := by
    have hpd : ∀ i j : Fin 2, pderiv j (Ft i) = bind₁ τp (pderiv j (F i)) := by
      intro i j
      dsimp only [Ft]
      rw [gi_chain]
      fin_cases j <;> simp [hτp_pd]
    simpa only [hpd, ← map_mul, ← map_sub] using hJ.map (bind₁ τp)
  have hdet0 : constantCoeff (pderiv 0 (Ft 0)) * constantCoeff (pderiv 1 (Ft 1)) -
      constantCoeff (pderiv 1 (Ft 0)) * constantCoeff (pderiv 0 (Ft 1)) ≠ 0 := by
    simpa only [map_sub, map_mul] using (hJ_Ft.map constantCoeff).ne_zero
  have hSt_lin : ∀ i j : Fin 2, constantCoeff (pderiv j (St i)) = if i = j then 1 else 0 := by
    have hcc : ∀ i j : Fin 2,
        constantCoeff (pderiv j (St 0)) * constantCoeff (pderiv 0 (Ft i)) +
          constantCoeff (pderiv j (St 1)) * constantCoeff (pderiv 1 (Ft i)) =
          constantCoeff (pderiv j (Ft i)) := by
      intro i j
      have h := congrArg (fun P => constantCoeff (pderiv j P)) (hFtSt i)
      rw [gi_chain] at h
      have hbind0 : ∀ P : Plane ℂ, constantCoeff (bind₁ St P) = constantCoeff P := by
        intro P
        rw [← eval_zero]
        change aeval (0 : Fin 2 → ℂ) (bind₁ St P) = aeval (0 : Fin 2 → ℂ) P
        rw [aeval_bind₁]
        congr 2; funext k
        change eval (0 : Fin 2 → ℂ) (St k) = 0
        rw [eval_zero, hSt0 k]
      simpa only [map_add, map_mul, hbind0] using h
    let d := constantCoeff (pderiv 0 (Ft 0)) * constantCoeff (pderiv 1 (Ft 1)) -
      constantCoeff (pderiv 1 (Ft 0)) * constantCoeff (pderiv 0 (Ft 1))
    intro i j
    fin_cases i <;> fin_cases j
    · have h0 := hcc 0 0; have h1 := hcc 1 0
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change (constantCoeff (pderiv 0 (St 0)) - 1) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 1 (Ft 1)) * h0 - constantCoeff (pderiv 1 (Ft 0)) * h1
    · have h0 := hcc 0 1; have h1 := hcc 1 1
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change constantCoeff (pderiv 1 (St 0)) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 1 (Ft 1)) * h0 - constantCoeff (pderiv 1 (Ft 0)) * h1
    · have h0 := hcc 0 0; have h1 := hcc 1 0
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change constantCoeff (pderiv 0 (St 1)) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 0 (Ft 0)) * h1 - constantCoeff (pderiv 0 (Ft 1)) * h0
    · have h0 := hcc 0 1; have h1 := hcc 1 1
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change (constantCoeff (pderiv 1 (St 1)) - 1) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 0 (Ft 0)) * h1 - constantCoeff (pderiv 0 (Ft 1)) * h0
  have hSt2 : ∀ i, St i - X i ∈ Iℂ ^ 2 := by
    intro i
    apply normal_mem
    · simp [hSt0 i]
    · intro j
      rw [map_sub, pderiv_X, map_sub, hSt_lin i j]
      fin_cases i <;> fin_cases j <;> simp
  have hSt_eq : St = X := finite_order_tangent_id_eq_X St p hp hSt_p hSt2
  funext i
  have hi : bind₁ τp (S i) = C (a i) + X i := by
    have h := congrFun hSt_eq i
    dsimp only [St] at h
    exact sub_eq_iff_eq_add'.mp h
  have hback := congrArg (bind₁ τm) hi
  rw [bind₁_bind₁] at hback
  have hcomp : (fun j => bind₁ τm (τp j)) = X := funext hτmp
  rw [hcomp, bind₁_X_left] at hback
  simpa [τm] using hback

/-! ### 4. Finite-order reduction and sheet-switch rigidity -/

theorem sheet_switch_eq_id (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (T : Fin 2 → Plane ℂ) (hTF : ∀ i, bind₁ T (F i) = F i) : T = X := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have hinjF : Function.Injective (bind₁ F) := gi_injective F hJ
  have _ : FiniteDimensional K L := finiteDimensional_imageField F hinjF
  -- Show IsUnit (J T), hence bind₁ T is injective
  have hJT : IsUnit (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) := by
    obtain ⟨c, hc_unit, hJF_eq⟩ := (isUnit_iff_eq_C_of_isReduced).mp hJ
    have hch : pderiv 0 (bind₁ T (F 0)) * pderiv 1 (bind₁ T (F 1)) -
        pderiv 1 (bind₁ T (F 0)) * pderiv 0 (bind₁ T (F 1)) =
        (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) *
          bind₁ T (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) := by
      simp only [gi_chain, map_sub, map_mul]
      ring
    rw [hTF 0, hTF 1, hJF_eq, bind₁_C_right] at hch
    have h1 : (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) = 1 := by
      apply mul_right_cancel₀ (show (C c : A) ≠ 0 from (hc_unit.map C).ne_zero)
      rw [one_mul, ← hch]
    rw [h1]; exact isUnit_one
  have hinjT : Function.Injective (bind₁ T) := gi_injective T hJT
  have hlift_inj : Function.Injective ((algebraMap A L).comp (bind₁ T).toRingHom) :=
    (IsFractionRing.injective A L).comp hinjT
  let τ : L →+* L := IsFractionRing.lift hlift_inj
  have hτ_alg : ∀ p : A, τ (algebraMap A L p) = algebraMap A L (bind₁ T p) := fun p =>
    IsLocalization.lift_eq _ p
  have hτ_fixK : ∀ z : K, τ z.1 = z.1 := by
    let Fix : IntermediateField ℂ L :=
      { carrier := {z : L | τ z = z}
        mul_mem' := fun {x y} hx hy => by
          change τ (x * y) = x * y; rw [map_mul, hx, hy], add_mem' := fun {x y} hx hy => by
          change τ (x + y) = x + y; rw [map_add, hx, hy]
        algebraMap_mem' := fun c => by
          change τ (algebraMap A L (C c)) = algebraMap A L (C c)
          rw [hτ_alg, bind₁_C_right]
        inv_mem' := fun {x} hx => by
          change τ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
    have hK_le : K ≤ Fix := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change τ (algebraMap A L (F i)) = algebraMap A L (F i)
      rw [hτ_alg, hTF i]
    exact fun z => hK_le z.2
  let σ_hom : L →ₐ[K] L :=
    { τ with commutes' := fun z => hτ_fixK z }
  have hσ_bij : Function.Bijective σ_hom :=
    ⟨σ_hom.toRingHom.injective,
      (LinearMap.injective_iff_surjective (f := σ_hom.toLinearMap)).mp σ_hom.toRingHom.injective⟩
  let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective σ_hom hσ_bij
  have hσ_apply : ∀ z : L, σ z = τ z := fun _ => rfl
  have hσ_pow : ∀ (n : ℕ) (i : Fin 2),
      (σ ^ n) (algebraMap A L (X i)) = algebraMap A L (compPow T n i) := by
    intro n
    induction n with
    | zero => intro i; simp [compPow]
    | succ n ih =>
      intro i
      rw [pow_succ, AlgEquiv.mul_apply, hσ_apply]
      have hcomp_alg : ∀ p : A, (σ ^ n) (algebraMap A L p) = algebraMap A L (bind₁ (compPow T n) p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          have hc : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
          rw [hc, AlgEquiv.commutes, bind₁_C_right]
          rfl
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p j hp => simp only [map_mul, bind₁_X_right, hp, ih j]
      rw [hτ_alg, bind₁_X_right, hcomp_alg]
      rfl
  by_contra hne
  let _ : Fintype (L ≃ₐ[K] L) := AlgEquiv.fintype K L
  have hfin_ord : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  let m : ℕ := orderOf σ
  have hm_pos : 0 < m := hfin_ord.orderOf_pos
  have hσ_m : σ ^ m = 1 := pow_orderOf_eq_one σ
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    apply hne
    funext i
    have hi : algebraMap A L (T i) = algebraMap A L (X i) := by
      have h := congrArg (fun e : L ≃ₐ[K] L => e (algebraMap A L (X i))) h1
      rw [AlgEquiv.one_apply, hσ_apply, hτ_alg, bind₁_X_right] at h
      exact h
    exact IsFractionRing.injective A L hi
  have hm_ge2 : 2 ≤ m := by
    have hm1 : m ≠ 1 := fun h1 => hσ_ne1 (by simpa [h1] using hσ_m)
    omega
  let p : ℕ := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  let k : ℕ := m / p
  have hkp : k * p = m := Nat.div_mul_cancel hpm
  have hk_pos : 0 < k := by
    have hle : p ≤ m := Nat.le_of_dvd hm_pos hpm
    exact Nat.div_pos hle hp.pos
  have hk_lt : k < m := Nat.div_lt_self hm_pos hp.one_lt
  let S : Fin 2 → Plane ℂ := compPow T k
  have hSF : ∀ i, bind₁ S (F i) = F i := bind₁_compPow_fix T F hTF k
  have hSp : compPow S p = X := by
    rw [show S = compPow T k from rfl, compPow_mul, hkp]
    funext i
    apply IsFractionRing.injective A L
    rw [← hσ_pow m i, hσ_m, AlgEquiv.one_apply]
  obtain ⟨a, ha⟩ := serre_prime_order_fixed_point S p hp hSp
  have hSX : S = X := fixed_point_rigidity F S hJ hSF p hp.pos hSp a ha
  have hσk_eq1 : σ ^ k = 1 := by
    ext z
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [map_div₀, AlgEquiv.one_apply]
    have hfixA : ∀ q : A, (σ ^ k) (algebraMap A L q) = algebraMap A L q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
        rw [hc, AlgEquiv.commutes]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | mul_X p₁ j h₁ =>
        rw [map_mul, map_mul, h₁, hσ_pow k j, show compPow T k j = S j from rfl, hSX]
    rw [hfixA u, hfixA v]
  have hle : m ≤ k := orderOf_le_of_pow_eq_one hk_pos hσk_eq1
  omega

end Conjectures.PlanarJacobian.RedCollisionJetDegreeWindowsAux
