import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Elementary Macaulay Unmixedness and Euler-Characteristic Prime Filtration

This module provides two clean commutative-algebra engines for Nesterenko's D-lemma:
1. `isSMulRegular_of_monic_domain_quot`: elementary Macaulay unmixedness for `⟨F, G⟩` in
   `K[x₀, x₁, x₂]_𝔪` (when `F` is monic irreducible in `x₂` over `K[x₀, x₁]`, `G ∉ ⟨F⟩`, and
   `⟨F, G, Q⟩` is `𝔪`-primary), proved via the free `K[x₀, x₁]`-module structure of `K[x₀, x₁][x₂]/⟨F⟩`.
2. `exists_linear_shear_monic`: over an infinite field `K`, any non-constant `F ∈ K[x₀, x₁, x₂]`
   becomes a unit multiple of a monic polynomial in `x₂` after a `K`-algebra shear
   `x₀ ↦ x₀ + a x₂, x₁ ↦ x₁ + b x₂, x₂ ↦ x₂`.
3. `length_quot_smul_le_sum_minPrimes`: Euler-characteristic additivity along a prime filtration
   `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime`.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial

section ElementaryUnmixedness

/-- Two nonzero univariate polynomials `p₁(x₁)` and `p₂(x₀)` in distinct variables are coprime in
`MvPolynomial (Fin 2) K` over a field `K`: if `p₂(x₀) * u₁ = p₁(x₁) * u₂`, then `p₁(x₁) ∣ u₁`. -/
lemma dvd_of_mul_eq_in_fin2 {K : Type*} [Field K]
    {p₁ p₂ : Polynomial K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    {u₁ u₂ : MvPolynomial (Fin 2) K}
    (heq : Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p₂ * u₁ =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p₁ * u₂) :
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p₁ ∣ u₁ := by
  classical
  -- Isomorphism `MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K)` sending `X 0 ↦ C X`, `X 1 ↦ X`
  let fwd : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let bwd : Polynomial (Polynomial K) →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
      (MvPolynomial.X (1 : Fin 2)) (fun _ => Commute.all _ _)
  have hbf : ∀ f : MvPolynomial (Fin 2) K, bwd (fwd f) = f := by
    have hcomp : bwd.comp fwd = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [fwd, bwd]
    exact fun f => AlgHom.congr_fun hcomp f
  have hfwd_p2 : ∀ p : Polynomial K,
      fwd (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p) = Polynomial.C p := fun p => by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes]
      simp [fwd, Polynomial.algebraMap_eq]
  have hfwd_p1 : ∀ p : Polynomial K,
      fwd (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p) = p.map Polynomial.C := fun p => by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp [fwd, Polynomial.algebraMap_eq]
  -- Normalize `p₁` to a monic polynomial `pM := (C (leadingCoeff p₁)⁻¹) * p₁` over `K`
  set c : K := p₁.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₁
  let pM : Polynomial (Polynomial K) := (Polynomial.C c⁻¹ * p₁).map Polynomial.C
  have hpM_mon : pM.Monic := by
    have h1 : (Polynomial.C c⁻¹ * p₁).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hc]
    exact h1.map Polynomial.C
  have hpM_eq : pM = Polynomial.C (Polynomial.C c⁻¹) * p₁.map Polynomial.C := by
    dsimp only [pM]; rw [Polynomial.map_mul, Polynomial.map_C]
  -- Divide `fwd u₁` by monic `pM` in `Polynomial (Polynomial K)`!
  set q := fwd u₁ /ₘ pM
  set r := fwd u₁ %ₘ pM
  have hdiv : r + pM * q = fwd u₁ := Polynomial.modByMonic_add_div (fwd u₁) pM
  have hr_deg : r.degree < pM.degree := Polynomial.degree_modByMonic_lt (fwd u₁) hpM_mon
  have heq_fwd := congr_arg fwd heq
  rw [map_mul, map_mul, hfwd_p2 p₂, hfwd_p1 p₁] at heq_fwd
  have hCp2_r : Polynomial.C p₂ * r = pM * (Polynomial.C (Polynomial.C c) * fwd u₂ - Polynomial.C p₂ * q) := by
    have hp1_from_pM : p₁.map Polynomial.C = Polynomial.C (Polynomial.C c) * pM := by
      rw [hpM_eq, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, one_mul]
    calc Polynomial.C p₂ * r
        = Polynomial.C p₂ * fwd u₁ - Polynomial.C p₂ * (pM * q) := by rw [← hdiv]; ring
      _ = p₁.map Polynomial.C * fwd u₂ - Polynomial.C p₂ * (pM * q) := by rw [heq_fwd]
      _ = Polynomial.C (Polynomial.C c) * pM * fwd u₂ - Polynomial.C p₂ * (pM * q) := by rw [hp1_from_pM]
      _ = pM * (Polynomial.C (Polynomial.C c) * fwd u₂ - Polynomial.C p₂ * q) := by ring
  have hr0 : r = 0 := by
    by_contra hne
    have hLHS_ne : Polynomial.C p₂ * r ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hp₂) hne
    have hfac_ne : Polynomial.C (Polynomial.C c) * fwd u₂ - Polynomial.C p₂ * q ≠ 0 := fun h0 =>
      hLHS_ne (by rw [hCp2_r, h0, mul_zero])
    have hdeg_L : (Polynomial.C p₂ * r).degree = r.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C hp₂, zero_add]
    have hdeg_R : pM.degree ≤ (pM * (Polynomial.C (Polynomial.C c) * fwd u₂ - Polynomial.C p₂ * q)).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ (Polynomial.C (Polynomial.C c) * fwd u₂ - Polynomial.C p₂ * q).degree :=
        Polynomial.zero_le_degree_iff.mpr hfac_ne
      simpa using add_le_add le_rfl h0
    rw [← hCp2_r, hdeg_L] at hdeg_R
    exact not_lt_of_ge hdeg_R hr_deg
  rw [hr0, zero_add, hpM_eq] at hdiv
  refine ⟨bwd (Polynomial.C (Polynomial.C c⁻¹) * q), ?_⟩
  rw [← hbf u₁, ← hdiv, map_mul, map_mul, map_mul, ← hfwd_p1 p₁, hbf]
  ring

/-- Elementary Macaulay unmixedness: in `B = R[X] / ⟨F⟩` where `R = MvPolynomial (Fin 2) K` and `F`
is monic irreducible over `R`, if `G ≠ 0` and `Q` satisfies that both `p₁(x₁)^N` and `p₂(x₀)^N` lie
in `⟨G, Q⟩` after localizing at a prime `𝔪` of `B`, then `Q` is a non-zero-divisor on `B_𝔪 ⧸ ⟨G⟩`! -/
lemma isSMulRegular_of_monic_domain_quot {K : Type*} [Field K]
    {F : Polynomial (MvPolynomial (Fin 2) K)} (hF_mon : F.Monic) (hF_irr : Irreducible F)
    (hF_deg : 1 ≤ F.natDegree)
    (𝔪 : Ideal (AdjoinRoot F)) [𝔪.IsPrime]
    {G Q : AdjoinRoot F} (hG : G ≠ 0)
    {p₁ p₂ : Polynomial K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hprim1 : ∃ (N : ℕ) (s : 𝔪.primeCompl) (a d : AdjoinRoot F),
      s.1 * AdjoinRoot.of F (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p₁) ^ N = a * G + d * Q)
    (hprim2 : ∃ (N : ℕ) (s : 𝔪.primeCompl) (a d : AdjoinRoot F),
      s.1 * AdjoinRoot.of F (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p₂) ^ N = a * G + d * Q) :
    let B𝔪 := Localization.AtPrime 𝔪
    Function.Injective (fun z : B𝔪 ⧸ Ideal.span {algebraMap (AdjoinRoot F) B𝔪 G} =>
      algebraMap (AdjoinRoot F) B𝔪 Q • z) := by
  classical
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  have hspan_prime : (Ideal.span ({F} : Set (Polynomial (MvPolynomial (Fin 2) K)))).IsPrime :=
    (Ideal.span_singleton_prime hF_irr.ne_zero).mpr hF_prime
  have : IsDomain (AdjoinRoot F) := Ideal.Quotient.isDomain (Ideal.span {F})
  let B := AdjoinRoot F
  let B𝔪 := Localization.AtPrime 𝔪
  let R := MvPolynomial (Fin 2) K
  let pb : PowerBasis R B := AdjoinRoot.powerBasis' hF_mon
  have hof_inj : Function.Injective (AdjoinRoot.of F) := by
    intro r₁ r₂ hr
    have h0 : AdjoinRoot.of F (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
    have hdvd : F ∣ Polynomial.C (r₁ - r₂) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    by_contra hne
    have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : F.natDegree ≤ (Polynomial.C (r₁ - r₂)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hsub)
    rw [Polynomial.natDegree_C] at hdeg_le
    omega
  obtain ⟨N₁, s₁, a₁, d₁, hs₁⟩ := hprim1
  obtain ⟨N₂, s₂, a₂, d₂, hs₂⟩ := hprim2
  set P₁ : R := Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (p₁ ^ N₁)
  set P₂ : R := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p₂ ^ N₂)
  have hP1_eq : AdjoinRoot.of F P₁ = AdjoinRoot.of F (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p₁) ^ N₁ := by
    dsimp only [P₁]; rw [map_pow, map_pow]
  have hP2_eq : AdjoinRoot.of F P₂ = AdjoinRoot.of F (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p₂) ^ N₂ := by
    dsimp only [P₂]; rw [map_pow, map_pow]
  have hP1_ne : AdjoinRoot.of F P₁ ≠ 0 := fun h0 => by
    have hR0 : P₁ = 0 := hof_inj (h0.trans (map_zero _).symm)
    have hp1N : p₁ ^ N₁ ≠ 0 := pow_ne_zero N₁ hp₁
    have hinj : Function.Injective (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) : Polynomial K →ₐ[K] R) := by
      have hcomp : (MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X : Polynomial K))).comp
          (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) = AlgHom.id K (Polynomial K) := by
        apply Polynomial.algHom_ext; simp
      intro f g hfg
      have hf := AlgHom.congr_fun hcomp f
      have hg := AlgHom.congr_fun hcomp g
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hf hg
      rw [← hf, ← hg, hfg]
    exact hp1N (hinj (hR0.trans (map_zero _).symm))
  -- Prove injectivity via kernel = ⊥
  dsimp only
  intro z₁ z₂ hqz
  dsimp only at hqz
  have hdiff : algebraMap B B𝔪 Q • (z₁ - z₂) = 0 := by
    rw [smul_sub, hqz, sub_self]
  suffices h0 : z₁ - z₂ = 0 from sub_eq_zero.mp h0
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z₁ - z₂)
  rw [← hx] at hdiff ⊢
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl x
  dsimp only at hbt; subst hbt
  -- From `Q * (b / t) ∈ G B𝔪`, clear denominators in `B \ 𝔪`!
  change Ideal.Quotient.mk _ (algebraMap B B𝔪 Q * IsLocalization.mk' B𝔪 b t) = 0 at hdiff
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
  rcases hdiff with ⟨y, hy⟩
  obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y
  dsimp only at hcu; subst hcu
  have hB_inj : Function.Injective (algebraMap B B𝔪) :=
    IsLocalization.injective B𝔪 (Ideal.primeCompl_le_nonZeroDivisors 𝔪)
  have hclear : u.1 * Q * b = t.1 * G * c := by
    apply hB_inj
    have h1 : algebraMap B B𝔪 (u.1 * Q * b) =
        algebraMap B B𝔪 u.1 * algebraMap B B𝔪 t.1 * (algebraMap B B𝔪 Q * IsLocalization.mk' B𝔪 b t) := by
      rw [map_mul, map_mul]
      calc algebraMap B B𝔪 u.1 * algebraMap B B𝔪 Q * algebraMap B B𝔪 b
          = algebraMap B B𝔪 u.1 * algebraMap B B𝔪 Q * (algebraMap B B𝔪 t.1 * IsLocalization.mk' B𝔪 b t) := by
              rw [IsLocalization.mk'_spec' B𝔪 b t]
        _ = algebraMap B B𝔪 u.1 * algebraMap B B𝔪 t.1 * (algebraMap B B𝔪 Q * IsLocalization.mk' B𝔪 b t) := by ring
    rw [h1, hy, map_mul, map_mul]
    calc algebraMap B B𝔪 u.1 * algebraMap B B𝔪 t.1 * (algebraMap B B𝔪 G * IsLocalization.mk' B𝔪 c u)
        = algebraMap B B𝔪 t.1 * algebraMap B B𝔪 G * (algebraMap B B𝔪 u.1 * IsLocalization.mk' B𝔪 c u) := by ring
      _ = algebraMap B B𝔪 t.1 * algebraMap B B𝔪 G * algebraMap B B𝔪 c := by rw [IsLocalization.mk'_spec' B𝔪 c u]
  -- Set `b' := s₁ * s₂ * u * b`; then `P₁ • b' = G * u₁` and `P₂ • b' = G * u₂` in `B`!
  let b' : B := s₁.1 * s₂.1 * u.1 * b
  let u₁ : B := s₂.1 * u.1 * a₁ * b + s₂.1 * d₁ * t.1 * c
  let u₂ : B := s₁.1 * u.1 * a₂ * b + s₁.1 * d₂ * t.1 * c
  have hP1b' : AdjoinRoot.of F P₁ * b' = G * u₁ := by
    calc AdjoinRoot.of F P₁ * b'
        = (s₁.1 * AdjoinRoot.of F P₁) * (s₂.1 * u.1 * b) := by dsimp only [b']; ring
      _ = (a₁ * G + d₁ * Q) * (s₂.1 * u.1 * b) := by rw [hP1_eq, hs₁]
      _ = G * (s₂.1 * u.1 * a₁ * b) + s₂.1 * d₁ * (u.1 * Q * b) := by ring
      _ = G * (s₂.1 * u.1 * a₁ * b) + s₂.1 * d₁ * (t.1 * G * c) := by rw [hclear]
      _ = G * u₁ := by dsimp only [u₁]; ring
  have hP2b' : AdjoinRoot.of F P₂ * b' = G * u₂ := by
    calc AdjoinRoot.of F P₂ * b'
        = (s₂.1 * AdjoinRoot.of F P₂) * (s₁.1 * u.1 * b) := by dsimp only [b']; ring
      _ = (a₂ * G + d₂ * Q) * (s₁.1 * u.1 * b) := by rw [hP2_eq, hs₂]
      _ = G * (s₁.1 * u.1 * a₂ * b) + s₁.1 * d₂ * (u.1 * Q * b) := by ring
      _ = G * (s₁.1 * u.1 * a₂ * b) + s₁.1 * d₂ * (t.1 * G * c) := by rw [hclear]
      _ = G * u₂ := by dsimp only [u₂]; ring
  -- Since `B` is a domain and `G ≠ 0`, `P₂ • u₁ = P₁ • u₂` in the FREE `R`-module `B`!
  have hP2u1 : P₂ • u₁ = P₁ • u₂ := by
    have hGeq : G * (P₂ • u₁ - P₁ • u₂) = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change G * (AdjoinRoot.of F P₂ * u₁ - AdjoinRoot.of F P₁ * u₂) = 0
      calc G * (AdjoinRoot.of F P₂ * u₁ - AdjoinRoot.of F P₁ * u₂)
          = AdjoinRoot.of F P₂ * (G * u₁) - AdjoinRoot.of F P₁ * (G * u₂) := by ring
        _ = AdjoinRoot.of F P₂ * (AdjoinRoot.of F P₁ * b') - AdjoinRoot.of F P₁ * (AdjoinRoot.of F P₂ * b') := by
              rw [hP1b', hP2b']
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hGeq).resolve_left hG)
  -- Coordinatewise in the `R`-basis `pb.basis`: `P₁ ∣ (pb.basis.repr u₁ i)` for every `i`!
  have hdvd_coord : ∀ i : Fin pb.dim, P₁ ∣ pb.basis.repr u₁ i := fun i => by
    have hi := congr_arg (fun z : B => pb.basis.repr z i) hP2u1
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    exact dvd_of_mul_eq_in_fin2 (pow_ne_zero N₁ hp₁) (pow_ne_zero N₂ hp₂) hi
  let w : B := ∑ i : Fin pb.dim, Classical.choose (hdvd_coord i) • pb.basis i
  have hu1_eq : u₁ = AdjoinRoot.of F P₁ * w := by
    have h1 : P₁ • w = u₁ := by
      dsimp only [w]
      rw [Finset.smul_sum]
      conv_rhs => rw [← pb.basis.sum_repr u₁]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← Classical.choose_spec (hdvd_coord i)]
    have hmul : AdjoinRoot.of F P₁ * w = P₁ • w := (Algebra.smul_def P₁ w).symm
    exact h1.symm.trans hmul.symm
  have hb'_eq : b' = G * w := by
    apply mul_left_cancel₀ hP1_ne
    rw [hP1b', hu1_eq]; ring
  -- Therefore `b / t = G * (w / (s₁ * s₂ * u * t))` in `B𝔪`, i.e., `[b / t] = 0` in `B𝔪 ⧸ ⟨G⟩`!
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨IsLocalization.mk' B𝔪 w (s₁ * s₂ * u * t), ?_⟩
  have hden : algebraMap B B𝔪 (s₁ * s₂ * u * t).1 * IsLocalization.mk' B𝔪 b t =
      algebraMap B B𝔪 (s₁ * s₂ * u * t).1 * (algebraMap B B𝔪 G * IsLocalization.mk' B𝔪 w (s₁ * s₂ * u * t)) := by
    rw [mul_left_comm (algebraMap B B𝔪 _), IsLocalization.mk'_spec' B𝔪 w (s₁ * s₂ * u * t),
      ← map_mul, ← hb'_eq]
    dsimp only [b']
    simp only [Submonoid.coe_mul, map_mul]
    calc algebraMap B B𝔪 s₁.1 * algebraMap B B𝔪 s₂.1 * algebraMap B B𝔪 u.1 * algebraMap B B𝔪 t.1 *
          IsLocalization.mk' B𝔪 b t
        = algebraMap B B𝔪 s₁.1 * algebraMap B B𝔪 s₂.1 * algebraMap B B𝔪 u.1 *
            (algebraMap B B𝔪 t.1 * IsLocalization.mk' B𝔪 b t) := by ring
      _ = algebraMap B B𝔪 s₁.1 * algebraMap B B𝔪 s₂.1 * algebraMap B B𝔪 u.1 * algebraMap B B𝔪 b := by
            rw [IsLocalization.mk'_spec' B𝔪 b t]
  obtain ⟨v, hv⟩ := IsLocalization.map_units B𝔪 (s₁ * s₂ * u * t)
  have hcancel := congr_arg ((v⁻¹ : B𝔪ˣ).1 * ·) hden
  rw [← mul_assoc, ← mul_assoc, ← hv, Units.inv_mul, one_mul, one_mul] at hcancel
  exact hcancel

/-- The `K`-algebra equivalence `MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K)`
viewing `X 2` as the outer polynomial variable and `X 0, X 1` as coefficients. -/
noncomputable def mvFin3ToPoly2 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X (0 : Fin 2)),
      Polynomial.C (MvPolynomial.X (1 : Fin 2)), Polynomial.X])
    (Polynomial.eval₂AlgHom
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)])
      (MvPolynomial.X (2 : Fin 3)) (fun _ => Commute.all _ _))
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext <;> simp
      · simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)

/-- The shear `K`-algebra automorphism `x₀ ↦ x₀ + a x₂, x₁ ↦ x₁ + b x₂, x₂ ↦ x₂` on
`MvPolynomial (Fin 3) K`. -/
noncomputable def shearFin3 {K : Type*} [CommRing K] (a b : K) :
    MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3) + MvPolynomial.C a * MvPolynomial.X 2,
      MvPolynomial.X (1 : Fin 3) + MvPolynomial.C b * MvPolynomial.X 2, MvPolynomial.X 2])
    (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3) - MvPolynomial.C a * MvPolynomial.X 2,
      MvPolynomial.X (1 : Fin 3) - MvPolynomial.C b * MvPolynomial.X 2, MvPolynomial.X 2])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)

/-- Over an infinite field `K`, any nonzero `g ∈ MvPolynomial (Fin 2) K` has an evaluation point
`(a, b) ∈ K × K` with `g(a, b) ≠ 0`. -/
private lemma exists_eval_fin2_ne_zero {K : Type*} [Field K] [Infinite K]
    {g : MvPolynomial (Fin 2) K} (hg : g ≠ 0) :
    ∃ a b : K, MvPolynomial.eval ![a, b] g ≠ 0 := by
  classical
  -- View `g` as a univariate polynomial in `X 1` over `Polynomial K` (in `X 0`)
  let fwd : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let bwd : Polynomial (Polynomial K) →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
      (MvPolynomial.X (1 : Fin 2)) (fun _ => Commute.all _ _)
  have hbf : ∀ f : MvPolynomial (Fin 2) K, bwd (fwd f) = f := by
    have hc : bwd.comp fwd = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fwd, bwd]
    exact fun f => AlgHom.congr_fun hc f
  have hfg_ne : fwd g ≠ 0 := fun h0 => hg (by rw [← hbf g, h0, map_zero])
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (fwd g).coeff k ≠ 0 := by
    by_contra h; push Not at h
    exact hfg_ne (Polynomial.leadingCoeff_eq_zero.mp (h (fwd g).natDegree))
  -- Pick `a : K` with `((fwd g).coeff k).eval a ≠ 0`
  have hex_a : ∃ a : K, ((fwd g).coeff k).eval a ≠ 0 := by
    by_contra hall; push Not at hall
    have hinf : Set.Infinite {a : K | ((fwd g).coeff k).eval a = 0} := by
      have : {a : K | ((fwd g).coeff k).eval a = 0} = Set.univ := Set.eq_univ_of_forall hall
      rw [this]; exact Set.infinite_univ
    exact hinf ((Polynomial.roots ((fwd g).coeff k)).toFinset.finite_toSet.subset fun a ha => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hk, Polynomial.IsRoot.def]
      exact ha)
  obtain ⟨a, ha⟩ := hex_a
  let p_b : Polynomial K := (fwd g).map (Polynomial.evalRingHom a)
  have hpb_ne : p_b ≠ 0 := fun h0 => ha (by
    have := congr_arg (fun q : Polynomial K => q.coeff k) h0
    simpa [p_b] using this)
  have hex_b : ∃ b : K, p_b.eval b ≠ 0 := by
    by_contra hall; push Not at hall
    have hinf : Set.Infinite {b : K | p_b.eval b = 0} := by
      have : {b : K | p_b.eval b = 0} = Set.univ := Set.eq_univ_of_forall hall
      rw [this]; exact Set.infinite_univ
    exact hinf (p_b.roots.toFinset.finite_toSet.subset fun b hb => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpb_ne, Polynomial.IsRoot.def]
      exact hb)
  obtain ⟨b, hb⟩ := hex_b
  refine ⟨a, b, ?_⟩
  -- Check `MvPolynomial.eval ![a, b] g = p_b.eval b`
  have hev : MvPolynomial.eval ![a, b] g = p_b.eval b := by
    change (MvPolynomial.aeval ![a, b]) g =
      ((Polynomial.aeval b).comp (Polynomial.mapAlgHom (Polynomial.aeval a))).comp fwd g
    refine AlgHom.congr_fun ?_ g
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [fwd]
  rwa [hev]

/-- Over an infinite field `K`, any non-constant `F ∈ MvPolynomial (Fin 3) K` (`1 ≤ F.totalDegree`)
becomes a scalar multiple of a monic polynomial in `x₂` of degree `F.totalDegree` after a linear
shear `shearFin3 a b`. -/
lemma exists_linear_shear_monic {K : Type*} [Field K] [Infinite K]
    {F : MvPolynomial (Fin 3) K} (hF_deg : 1 ≤ F.totalDegree) :
    ∃ (a b c : K), c ≠ 0 ∧
      (mvFin3ToPoly2 K (MvPolynomial.C c * shearFin3 a b F)).Monic ∧
      (mvFin3ToPoly2 K (MvPolynomial.C c * shearFin3 a b F)).natDegree = F.totalDegree := by
  classical
  set d := F.totalDegree with hd_def
  have hF0 : F ≠ 0 := fun h0 => by rw [hd_def, h0, MvPolynomial.totalDegree_zero] at hF_deg; omega
  set Ftop := MvPolynomial.homogeneousComponent d F
  have hFtop_hom : Ftop.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
  have hdeg_eq : ∀ u : Fin 3 →₀ ℕ, Finsupp.degree u = u 0 + u 1 + u 2 := fun u => by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_three]
  -- Find a monomial `e₀ ∈ F.support` achieving `totalDegree = d`
  have hex_e0 : ∃ e₀ ∈ F.support, e₀ 0 + e₀ 1 + e₀ 2 = d := by
    obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image F.support (fun s => s.sum fun _ k => k)
      (MvPolynomial.support_nonempty.mpr hF0)
    have hsup : F.support.sup (fun s => s.sum fun _ k => k) = e₀.sum fun _ k => k :=
      le_antisymm (Finset.sup_le fun s hs => hmax s hs) (Finset.le_sup (f := fun s => s.sum fun _ k => k) he₀)
    refine ⟨e₀, he₀, ?_⟩
    have h1 : d = F.support.sup (fun s => s.sum fun _ k => k) := hd_def
    rw [h1, hsup, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  obtain ⟨e₀, he₀_supp, he₀_deg⟩ := hex_e0
  have hFtop_ne : Ftop ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : MvPolynomial (Fin 3) K => p.coeff e₀) h0
    rw [MvPolynomial.coeff_homogeneousComponent,
      ite_eq_left (by rw [hdeg_eq]; exact he₀_deg),
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp he₀_supp hc
  -- Dehomogenize `Ftop` at `x₂ = 1` to get a nonzero polynomial `g ∈ MvPolynomial (Fin 2) K`
  let g : MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), 1] Ftop
  have hg_ne : g ≠ 0 := by
    intro h0
    let u₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e₀ 0, e₀ 1]
    have hc := congr_arg (fun p : MvPolynomial (Fin 2) K => p.coeff u₀) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hsum : g.coeff u₀ = F.coeff e₀ := by
      change (MvPolynomial.lcoeff K u₀) (MvPolynomial.aeval _ Ftop) = _
      rw [Ftop.as_sum, map_sum, map_sum]
      have hterm : ∀ u ∈ Ftop.support,
          (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), (1 : MvPolynomial (Fin 2) K)]
            (MvPolynomial.monomial u (Ftop.coeff u))).coeff u₀ =
          if u = e₀ then F.coeff e₀ else 0 := fun u hu => by
        have hud : u 0 + u 1 + u 2 = d := by
          have hw := hFtop_hom (MvPolynomial.mem_support_iff.mp hu)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
          simpa [Fin.sum_univ_three] using hw
        let u' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![u 0, u 1]
        have hmon : MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), (1 : MvPolynomial (Fin 2) K)]
            (MvPolynomial.monomial u (Ftop.coeff u)) = MvPolynomial.monomial u' (Ftop.coeff u) := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp), map_prod,
            Fin.prod_univ_three]
          simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
            Fin.prod_univ_two]
          simp [u']
        rw [hmon, MvPolynomial.coeff_monomial]
        have hiff : u' = u₀ ↔ u = e₀ := by
          constructor
          · intro h
            have h0' : u 0 = e₀ 0 := by simpa [u', u₀] using DFunLike.congr_fun h 0
            have h1' : u 1 = e₀ 1 := by simpa [u', u₀] using DFunLike.congr_fun h 1
            ext i; fin_cases i
            · simp [h0']
            · simp [h1']
            · simp; omega
          · rintro rfl; rfl
        by_cases h : u = e₀
        · subst h
          rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl, MvPolynomial.coeff_homogeneousComponent,
            ite_eq_left (by rw [hdeg_eq]; exact he₀_deg)]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      have he₀_in : e₀ ∈ Ftop.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left (by rw [hdeg_eq]; exact he₀_deg)]
        exact MvPolynomial.mem_support_iff.mp he₀_supp
      simp_rw [MvPolynomial.lcoeff_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ftop.support e₀, ite_eq_left he₀_in]
    rw [hsum] at hc
    exact MvPolynomial.mem_support_iff.mp he₀_supp hc
  obtain ⟨a, b, hab⟩ := exists_eval_fin2_ne_zero hg_ne
  set val : K := MvPolynomial.eval ![a, b] g
  -- Compute degree and leading coeff of `Q := mvFin3ToPoly2 K (shearFin3 a b F)`
  set Q : Polynomial (MvPolynomial (Fin 2) K) := mvFin3ToPoly2 K (shearFin3 a b F)
  have hmon_deg_coeff : ∀ (u : Fin 3 →₀ ℕ) (r : K),
      let P : Polynomial (MvPolynomial (Fin 2) K) := mvFin3ToPoly2 K (shearFin3 a b (MvPolynomial.monomial u r))
      P.degree ≤ ((u 0 + u 1 + u 2 : ℕ) : WithBot ℕ) ∧
      P.coeff (u 0 + u 1 + u 2) = MvPolynomial.C (r * a ^ u 0 * b ^ u 1) := by
    intro u r P
    have hP_eq : P = Polynomial.C (MvPolynomial.C r) *
        (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C a) * Polynomial.X) ^ u 0 *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C b) * Polynomial.X) ^ u 1 *
        Polynomial.X ^ u 2 := by
      have hC : ∀ c : K, mvFin3ToPoly2 K (shearFin3 a b (MvPolynomial.C c)) = Polynomial.C (MvPolynomial.C c) := fun c => by
        change mvFin3ToPoly2 K (shearFin3 a b (algebraMap K _ c)) = _
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
        rfl
      have hx0 : mvFin3ToPoly2 K (shearFin3 a b (MvPolynomial.X 0)) =
          Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C a) * Polynomial.X := by
        simp [shearFin3, mvFin3ToPoly2, MvPolynomial.algebraMap_eq]
      have hx1 : mvFin3ToPoly2 K (shearFin3 a b (MvPolynomial.X 1)) =
          Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C b) * Polynomial.X := by
        simp [shearFin3, mvFin3ToPoly2, MvPolynomial.algebraMap_eq]
      have hx2 : mvFin3ToPoly2 K (shearFin3 a b (MvPolynomial.X 2)) = Polynomial.X := by
        simp [shearFin3, mvFin3ToPoly2]
      dsimp only [P]
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, hC r,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        map_prod, map_prod, Fin.prod_univ_three, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow,
        hx0, hx1, hx2]
      ring
    have hlin : ∀ (α : MvPolynomial (Fin 2) K) (c₀ : K) (m : ℕ),
        ((Polynomial.C α + Polynomial.C (MvPolynomial.C c₀) * Polynomial.X) ^ m).degree ≤ (m : WithBot ℕ) ∧
        ((Polynomial.C α + Polynomial.C (MvPolynomial.C c₀) * Polynomial.X) ^ m).coeff m =
          MvPolynomial.C (c₀ ^ m) := fun α c₀ m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have hd1 : (Polynomial.C α + Polynomial.C (MvPolynomial.C c₀) * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
          (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by simp))
            ((Polynomial.degree_C_mul_X_le _).trans (by simp)))
        refine ⟨(Polynomial.degree_mul_le _ _).trans (add_le_add ih.1 hd1), ?_⟩
        rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih.2,
          Polynomial.coeff_eq_zero_of_degree_lt (ih.1.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))),
          zero_mul, zero_add, pow_succ, map_mul]
    have h0 := hlin (MvPolynomial.X 0) a (u 0)
    have h1 := hlin (MvPolynomial.X 1) b (u 1)
    rw [hP_eq]
    have hdeg_le : P.degree ≤ ((u 0 + u 1 + u 2 : ℕ) : WithBot ℕ) := by
      rw [hP_eq]
      calc (Polynomial.C (MvPolynomial.C r) * _ * _ * Polynomial.X ^ u 2).degree
          ≤ (Polynomial.C (MvPolynomial.C r) * _ * _).degree + (Polynomial.X ^ u 2 : Polynomial (MvPolynomial (Fin 2) K)).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ (Polynomial.C (MvPolynomial.C r) * _).degree + _ + (u 2 : WithBot ℕ) :=
              (add_le_add (Polynomial.degree_mul_le _ _) (by rw [Polynomial.degree_X_pow]))
        _ ≤ (Polynomial.C (MvPolynomial.C r)).degree + _ + (u 1 : WithBot ℕ) + (u 2 : WithBot ℕ) :=
              (add_le_add (add_le_add (Polynomial.degree_mul_le _ _) h1.1) le_rfl)
        _ ≤ 0 + (u 0 : WithBot ℕ) + (u 1 : WithBot ℕ) + (u 2 : WithBot ℕ) :=
              (add_le_add (add_le_add (add_le_add Polynomial.degree_C_le h0.1) le_rfl) le_rfl)
        _ = ((u 0 + u 1 + u 2 : ℕ) : WithBot ℕ) := by norm_cast; simp
    refine ⟨hP_eq ▸ hdeg_le, ?_⟩
    rw [Polynomial.coeff_mul_X_pow]
    have hmul_coeff : ∀ (A B : Polynomial (MvPolynomial (Fin 2) K)) (m n : ℕ),
        A.degree ≤ m → B.degree ≤ n → (A * B).coeff (m + n) = A.coeff m * B.coeff n := by
      intro A B m n hA hB
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = m + n := Finset.mem_antidiagonal.mp hij
        by_cases hi : m < i
        · rw [Polynomial.coeff_eq_zero_of_degree_lt (hA.trans_lt (WithBot.coe_lt_coe.mpr hi)), zero_mul]
        · have hj : n < j := by
            have : i ≠ m := fun h => hne (Prod.ext h (by omega))
            omega
          rw [Polynomial.coeff_eq_zero_of_degree_lt (hB.trans_lt (WithBot.coe_lt_coe.mpr hj)), mul_zero]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
    rw [hmul_coeff _ _ (u 0) (u 1)
      ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le h0.1)) h1.1,
      Polynomial.coeff_C_mul, h0.2, h1.2, ← map_mul, ← map_mul]
  have hQ_deg : Q.degree ≤ (d : WithBot ℕ) := by
    dsimp only [Q]
    rw [F.as_sum, map_sum, map_sum]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun u hu => ?_)
    have hle : u 0 + u 1 + u 2 ≤ d := by
      have h1 : u.sum (fun _ k => k) ≤ d := Finset.le_sup (f := fun s => s.sum fun _ k => k) hu
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    exact (hmon_deg_coeff u (F.coeff u)).1.trans (WithBot.coe_le_coe.mpr hle)
  have hQ_coeff_d : Q.coeff d = MvPolynomial.C val := by
    change (Polynomial.lcoeff _ d) (mvFin3ToPoly2 K (shearFin3 a b F)) = _
    rw [F.as_sum, map_sum, map_sum, map_sum]
    have hval_sum : val = ∑ u ∈ F.support, if u 0 + u 1 + u 2 = d then F.coeff u * a ^ u 0 * b ^ u 1 else 0 := by
      dsimp only [val, g]
      rw [Ftop.as_sum, map_sum, map_sum]
      have hsub : Ftop.support ⊆ F.support := fun u hu => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hu
        split_ifs at hu
        · exact MvPolynomial.mem_support_iff.mpr hu
        · exact (hu rfl).elim
      rw [← Finset.sum_subset hsub (fun u hu hnot => by
        rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hnot
        by_cases hd : u 0 + u 1 + u 2 = d
        · rw [ite_eq_left (by rw [hdeg_eq]; exact hd)] at hnot
          exact absurd hnot (MvPolynomial.mem_support_iff.mp hu)
        · simp [hd])]
      refine Finset.sum_congr rfl fun u hu => ?_
      by_cases hd : u 0 + u 1 + u 2 = d
      · rw [ite_eq_left hd, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left (by rw [hdeg_eq]; exact hd), MvPolynomial.monomial_eq,
          map_mul, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
          map_prod, map_prod, Fin.prod_univ_three]
        simp [mul_assoc]
      · rw [ite_eq_right hd, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_right (by rw [hdeg_eq]; exact hd),
          map_zero, map_zero, map_zero]
    rw [hval_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Polynomial.lcoeff_apply]
    have hle : u 0 + u 1 + u 2 ≤ d := by
      have h1 : u.sum (fun _ k => k) ≤ d := Finset.le_sup (f := fun s => s.sum fun _ k => k) hu
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    by_cases hd : u 0 + u 1 + u 2 = d
    · rw [ite_eq_left hd, ← hd]; exact (hmon_deg_coeff u (F.coeff u)).2
    · rw [ite_eq_right hd, map_zero]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((hmon_deg_coeff u (F.coeff u)).1.trans_lt (WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hd)))
  have hscaled : mvFin3ToPoly2 K (MvPolynomial.C val⁻¹ * shearFin3 a b F) =
      Polynomial.C (MvPolynomial.C val⁻¹) * Q := by
    rw [map_mul]
    simp [mvFin3ToPoly2, MvPolynomial.algebraMap_eq, Q]
  have hQ_natDeg : (Polynomial.C (MvPolynomial.C val⁻¹) * Q).natDegree = d := by
    have hdeg_le : (Polynomial.C (MvPolynomial.C val⁻¹) * Q).degree ≤ (d : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le hQ_deg)
    have hcd : (Polynomial.C (MvPolynomial.C val⁻¹) * Q).coeff d = 1 := by
      rw [Polynomial.coeff_C_mul, hQ_coeff_d, ← map_mul, inv_mul_cancel₀ hab, map_one]
    have hdeg_ge : (d : WithBot ℕ) ≤ (Polynomial.C (MvPolynomial.C val⁻¹) * Q).degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hcd]; exact one_ne_zero)
    exact Polynomial.natDegree_eq_of_degree_eq_some (le_antisymm hdeg_le hdeg_ge)
  refine ⟨a, b, val⁻¹, inv_ne_zero hab, ?_, ?_⟩
  · rw [hscaled, Polynomial.Monic, Polynomial.leadingCoeff, hQ_natDeg, Polynomial.coeff_C_mul,
      hQ_coeff_d, ← map_mul, inv_mul_cancel₀ hab, map_one]
  · rw [hscaled]; exact hQ_natDeg

end ElementaryUnmixedness

end Nesterenko1996.ZeroEst
