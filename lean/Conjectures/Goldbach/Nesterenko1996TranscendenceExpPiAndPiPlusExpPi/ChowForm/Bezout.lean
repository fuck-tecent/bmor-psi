import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Factorization

/-!
# Chow Form Factorization & Bézout Bounds

Over any char-0 PID `R₀`:
1. `isWeightedHomogeneous_of_mul`: factors of a nonzero weighted-homogeneous polynomial over an
   integral domain are weighted-homogeneous with additive degrees.
2. `chowForm_associated_iff_eq`: two admissible primes of the same dimension have associated Chow
   forms if and only if the primes are equal.
3. `resultant_factorization`: UFD factorization of `resultant h𝔭 hdim hQ_hom` (for `dim(𝔭) = m'+1`
   and `Q ∉ 𝔭`) into `C a * H_lead * ∏ k, (chowForm h𝔮_k hdim_k) ^ e_k` with pairwise distinct
   primes `𝔮_k` (`𝔭 ≤ 𝔮_k`, `Q ∈ 𝔮_k`, `e_k ≥ 1`), `H_lead` independent of `u_{j,0}`, and exact
   row-degree Bézout `∑ k, e_k * chowDeg 𝔮_k ≤ chowDeg 𝔭 * D`.
4. `resultant_factorization_zDeg`: when `R₀ = Polynomial K`, the exact `z`-degree Bézout bound
   `a.natDegree + polyZDeg H_lead + ∑ k, e_k * polyZDeg (chowForm 𝔮_k) ≤ D * polyZDeg (chowForm 𝔭) + chowDeg 𝔭 * polyZDeg Q`.
5. `resultant_dim0_eq_C`: at dimension `m = 0`, `resultant h𝔭 hdim hQ_hom = MvPolynomial.C a` with
   `a ≠ 0` (and for `R₀ = Polynomial K`, `a.natDegree ≤ D * polyZDeg (chowForm 𝔭) + chowDeg 𝔭 * polyZDeg Q`).
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section WeightedHomogeneousFactors

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀]

/-- If `F * G` is nonzero and weighted-homogeneous of degree `d` for weights `w`, then `F` and `G`
are weighted-homogeneous of degrees `d₁, d₂` with `d₁ + d₂ = d`. -/
lemma isWeightedHomogeneous_of_mul {σ : Type*} {w : σ → ℕ} {d : ℕ}
    {F G : MvPolynomial σ R₀} (hFG0 : F * G ≠ 0)
    (hFG : (F * G).IsWeightedHomogeneous w d) :
    ∃ d₁ d₂ : ℕ, F.IsWeightedHomogeneous w d₁ ∧ G.IsWeightedHomogeneous w d₂ ∧ d₁ + d₂ = d := by
  classical
  have hF0 : F ≠ 0 := fun h => hFG0 (by rw [h, zero_mul])
  have hG0 : G ≠ 0 := fun h => hFG0 (by rw [h, mul_zero])
  obtain ⟨eFmin, heFmin, hFmin⟩ := Finset.exists_min_image F.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hF0)
  obtain ⟨eFmax, heFmax, hFmax⟩ := Finset.exists_max_image F.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hF0)
  obtain ⟨eGmin, heGmin, hGmin⟩ := Finset.exists_min_image G.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hG0)
  obtain ⟨eGmax, heGmax, hGmax⟩ := Finset.exists_max_image G.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hG0)
  set dFmin := Finsupp.weight w eFmin
  set dFmax := Finsupp.weight w eFmax
  set dGmin := Finsupp.weight w eGmin
  set dGmax := Finsupp.weight w eGmax
  have hF_le : dFmin ≤ dFmax := hFmin eFmax heFmax
  have hG_le : dGmin ≤ dGmax := hGmin eGmax heGmax
  -- Extract min-weight and max-weight homogeneous components
  let slice : MvPolynomial σ R₀ → ℕ → MvPolynomial σ R₀ := fun P k =>
    ∑ e ∈ P.support.filter (fun e => Finsupp.weight w e = k), MvPolynomial.monomial e (P.coeff e)
  have hslice_coeff : ∀ (P : MvPolynomial σ R₀) (k : ℕ) (e : σ →₀ ℕ),
      (slice P k).coeff e = if Finsupp.weight w e = k then P.coeff e else 0 := by
    intro P k e
    change (MvPolynomial.lcoeff R₀ e) (slice P k) = _
    dsimp only [slice]
    rw [map_sum]
    by_cases hmem : e ∈ P.support.filter (fun u => Finsupp.weight w u = k)
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun h => (h rfl).elim,
          ite_eq_left_iff.mpr fun h => (h (Finset.mem_filter.mp hmem).2).elim]
      · intro u _ hne
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h => (hne h).elim]
      · intro hnot; exact (hnot hmem).elim
    · rw [Finset.sum_eq_zero]
      · split_ifs with hk
        · by_contra hne
          exact hmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (fun h => hne h.symm), hk⟩)
        · rfl
      · intro u hu
        have hne : u ≠ e := fun h => hmem (h ▸ hu)
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h => (hne h).elim]
  have hslice_ne : ∀ (P : MvPolynomial σ R₀) (e₀ : σ →₀ ℕ),
      e₀ ∈ P.support → slice P (Finsupp.weight w e₀) ≠ 0 := by
    intro P e₀ he₀ h0
    have hc := congr_arg (fun q : MvPolynomial σ R₀ => q.coeff e₀) h0
    rw [hslice_coeff, ite_eq_left_iff.mpr fun h => (h rfl).elim,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact Finsupp.mem_support_iff.mp he₀ hc
  -- Min product is nonzero, so `dFmin + dGmin = d`!
  have hmin_eq : dFmin + dGmin = d := by
    have hne : slice F dFmin * slice G dGmin ≠ 0 :=
      mul_ne_zero (hslice_ne F eFmin heFmin) (hslice_ne G eGmin heGmin)
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
    have hcu : (slice F dFmin * slice G dGmin).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
    rw [MvPolynomial.coeff_mul] at hcu
    obtain ⟨ab, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcu
    rw [hslice_coeff, hslice_coeff] at hab_ne
    have hwa : Finsupp.weight w ab.1 = dFmin := by
      by_contra h; simp [h] at hab_ne
    have hwb : Finsupp.weight w ab.2 = dGmin := by
      by_contra h; simp [h] at hab_ne
    have hwu : Finsupp.weight w u = dFmin + dGmin := by
      rw [← Finset.mem_antidiagonal.mp hab, map_add, hwa, hwb]
    have hFG_u : (F * G).coeff u = (slice F dFmin * slice G dGmin).coeff u := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hslice_coeff, hslice_coeff]
      by_cases hx : xy.1 ∈ F.support
      · by_cases hy : xy.2 ∈ G.support
        · have hle1 : dFmin ≤ Finsupp.weight w xy.1 := hFmin xy.1 hx
          have hle2 : dGmin ≤ Finsupp.weight w xy.2 := hGmin xy.2 hy
          have hsum : Finsupp.weight w xy.1 + Finsupp.weight w xy.2 = dFmin + dGmin := by
            rw [← map_add, Finset.mem_antidiagonal.mp hxy, hwu]
          have hx_eq : Finsupp.weight w xy.1 = dFmin := by omega
          have hy_eq : Finsupp.weight w xy.2 = dGmin := by omega
          simp [hx_eq, hy_eq]
        · have h0 : G.coeff xy.2 = 0 := Finsupp.notMem_support_iff.mp hy
          simp [h0]
      · have h0 : F.coeff xy.1 = 0 := Finsupp.notMem_support_iff.mp hx
        simp [h0]
    have hFG_u_ne : (F * G).coeff u ≠ 0 := by
      rw [hFG_u]; exact Finsupp.mem_support_iff.mp hu
    exact hwu.symm.trans (hFG hFG_u_ne)
  -- Max product is nonzero, so `dFmax + dGmax = d`!
  have hmax_eq : dFmax + dGmax = d := by
    have hne : slice F dFmax * slice G dGmax ≠ 0 :=
      mul_ne_zero (hslice_ne F eFmax heFmax) (hslice_ne G eGmax heGmax)
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
    have hcu : (slice F dFmax * slice G dGmax).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
    rw [MvPolynomial.coeff_mul] at hcu
    obtain ⟨ab, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcu
    rw [hslice_coeff, hslice_coeff] at hab_ne
    have hwa : Finsupp.weight w ab.1 = dFmax := by
      by_contra h; simp [h] at hab_ne
    have hwb : Finsupp.weight w ab.2 = dGmax := by
      by_contra h; simp [h] at hab_ne
    have hwu : Finsupp.weight w u = dFmax + dGmax := by
      rw [← Finset.mem_antidiagonal.mp hab, map_add, hwa, hwb]
    have hFG_u : (F * G).coeff u = (slice F dFmax * slice G dGmax).coeff u := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hslice_coeff, hslice_coeff]
      by_cases hx : xy.1 ∈ F.support
      · by_cases hy : xy.2 ∈ G.support
        · have hle1 : Finsupp.weight w xy.1 ≤ dFmax := hFmax xy.1 hx
          have hle2 : Finsupp.weight w xy.2 ≤ dGmax := hGmax xy.2 hy
          have hsum : Finsupp.weight w xy.1 + Finsupp.weight w xy.2 = dFmax + dGmax := by
            rw [← map_add, Finset.mem_antidiagonal.mp hxy, hwu]
          have hx_eq : Finsupp.weight w xy.1 = dFmax := by omega
          have hy_eq : Finsupp.weight w xy.2 = dGmax := by omega
          simp [hx_eq, hy_eq]
        · have h0 : G.coeff xy.2 = 0 := Finsupp.notMem_support_iff.mp hy
          simp [h0]
      · have h0 : F.coeff xy.1 = 0 := Finsupp.notMem_support_iff.mp hx
        simp [h0]
    have hFG_u_ne : (F * G).coeff u ≠ 0 := by
      rw [hFG_u]; exact Finsupp.mem_support_iff.mp hu
    exact hwu.symm.trans (hFG hFG_u_ne)
  refine ⟨dFmin, dGmin, ?_, ?_, hmin_eq⟩
  · intro e he
    have hmem : e ∈ F.support := Finsupp.mem_support_iff.mpr he
    have h1 := hFmin e hmem
    have h2 := hFmax e hmem
    omega
  · intro e he
    have hmem : e ∈ G.support := Finsupp.mem_support_iff.mpr he
    have h1 := hGmin e hmem
    have h2 := hGmax e hmem
    omega

omit [IsDomain R₀] in
/-- Uniqueness of weighted degree for a nonzero weighted-homogeneous polynomial. -/
lemma isWeightedHomogeneous_unique {σ : Type*} {w : σ → ℕ} {d₁ d₂ : ℕ}
    {F : MvPolynomial σ R₀} (hF0 : F ≠ 0)
    (h1 : F.IsWeightedHomogeneous w d₁) (h2 : F.IsWeightedHomogeneous w d₂) : d₁ = d₂ := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF0
  exact (h1 (Finsupp.mem_support_iff.mp he)).symm.trans (h2 (Finsupp.mem_support_iff.mp he))

end WeightedHomogeneousFactors

section ChowFormUniqueness

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

/-- Over any field `K`, a linear form `∑ r : Fin 4, X r * C (β r)` with `β 0 = 1` is irreducible
in `MvPolynomial (Fin 4) K`. -/
private lemma linearForm4_irreducible {K : Type*} [Field K] {β : Fin 4 → K} (hβ0 : β 0 = 1) :
    Irreducible (∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (β r)) := by
  let L : MvPolynomial (Fin 4) K := ∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (β r)
  have htoP : toPolyX0 K L =
      Polynomial.X + Polynomial.C (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (β i.succ)) := by
    dsimp only [L]
    rw [map_sum, Fin.sum_univ_succ, map_mul, toPolyX0_X0, toPolyX0_C, hβ0, map_one,
      map_one, mul_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, toPolyX0_X_succ, toPolyX0_C, ← map_mul]
  have hp_irr : Irreducible (toPolyX0 K L) := by
    rw [htoP]
    set c := ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (β i.succ)
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_add_C] at hdeg
      omega
    · have ha0 : a ≠ 0 := fun h0 => (Polynomial.monic_X_add_C c).ne_zero (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => (Polynomial.monic_X_add_C c).ne_zero (by rw [hab, h0, mul_zero])
      have hdeg : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Polynomial.natDegree_X_add_C]
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, (Polynomial.monic_X_add_C c).leadingCoeff]
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        have hcoeff0 : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha]
        rw [hcoeff0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨_, hlc⟩)
      · right
        have hb : b.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hcoeff0 : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb]
        rw [hcoeff0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hlc⟩)
  let evBack : Polynomial (MvPolynomial (Fin 3) K) →+* MvPolynomial (Fin 4) K :=
    Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) K)))
      (MvPolynomial.X 0)
  have hback : ∀ f : MvPolynomial (Fin 4) K, evBack (toPolyX0 K f) = f := by
    intro f
    have hcomp : evBack.comp (toPolyX0 K).toRingHom = RingHom.id (MvPolynomial (Fin 4) K) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
          toPolyX0_C]
        dsimp only [evBack]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
      · intro r
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
        refine Fin.cases ?_ (fun i => ?_) r
        · rw [toPolyX0_X0]
          dsimp only [evBack]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        · rw [toPolyX0_X_succ]
          dsimp only [evBack]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun hcomp f
  refine ⟨fun hu => hp_irr.not_isUnit (hu.map (toPolyX0 K)), fun a b hab => ?_⟩
  have hmap := congr_arg (toPolyX0 K) hab
  rw [map_mul] at hmap
  rcases hp_irr.isUnit_or_isUnit hmap with ha | hb
  · left
    obtain ⟨v, hv⟩ := ha.exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨evBack v, ?_⟩
    have h1 := congr_arg evBack hv
    rw [map_mul, hback, map_one] at h1
    exact h1
  · right
    obtain ⟨v, hv⟩ := hb.exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨evBack v, ?_⟩
    have h1 := congr_arg evBack hv
    rw [map_mul, hback, map_one] at h1
    exact h1

/-- Over any field `K`, if two monic-in-`X 0` linear forms divide each other, their coefficient
vectors are equal. -/
private lemma linearForm4_eq_of_dvd {K : Type*} [Field K] {β₁ β₂ : Fin 4 → K}
    (h1 : β₁ 0 = 1) (h2 : β₂ 0 = 1)
    (hdvd : (∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (β₁ r)) ∣
      (∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (β₂ r))) :
    β₁ = β₂ := by
  have htoP : ∀ (β : Fin 4 → K), β 0 = 1 →
      toPolyX0 K (∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (β r)) =
        Polynomial.X + Polynomial.C (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (β i.succ)) := by
    intro β hβ0
    rw [map_sum, Fin.sum_univ_succ, map_mul, toPolyX0_X0, toPolyX0_C, hβ0, map_one,
      map_one, mul_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, toPolyX0_X_succ, toPolyX0_C, ← map_mul]
  obtain ⟨w, hw⟩ := hdvd
  have hmap := congr_arg (toPolyX0 K) hw
  rw [map_mul, htoP β₁ h1, htoP β₂ h2] at hmap
  have hne1 : (Polynomial.X + Polynomial.C (∑ i : Fin 3,
      MvPolynomial.X i * MvPolynomial.C (β₁ i.succ))) ≠ 0 :=
    (Polynomial.monic_X_add_C _).ne_zero
  have hne_w : toPolyX0 K w ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmap
    exact (Polynomial.monic_X_add_C _).ne_zero hmap
  have hw_deg : (toPolyX0 K w).natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_mul hne1 hne_w,
      Polynomial.natDegree_X_add_C] at hdeg
    omega
  have hw_lc : (toPolyX0 K w).leadingCoeff = 1 := by
    have hlc := congr_arg Polynomial.leadingCoeff hmap
    rw [(Polynomial.monic_X_add_C _).leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_add_C _).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hw_eq1 : toPolyX0 K w = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg]
    have hc0 : (toPolyX0 K w).coeff 0 = 1 := by rw [← hw_deg]; exact hw_lc
    rw [hc0, map_one]
  rw [hw_eq1, mul_one] at hmap
  have hconst := congr_arg (fun p => p.coeff 0) hmap
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_add] at hconst
  ext r
  refine Fin.cases (h1.trans h2.symm) (fun i => ?_) r
  have hci := congr_arg (fun f : MvPolynomial (Fin 3) K => f.coeff (Finsupp.single i 1)) hconst
  have hsum_coeff : ∀ β : Fin 4 → K,
      (∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.C (β j.succ)).coeff (Finsupp.single i 1) =
        β i.succ := by
    intro β
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one]
    · intro j _ hne
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right_iff.mpr fun h => (hne (Finsupp.single_left_injective one_ne_zero h)).elim,
        mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hsum_coeff, hsum_coeff] at hci
  exact hci.symm

/-- Two admissible primes of the same dimension have associated Chow forms iff they are equal. -/
theorem chowForm_associated_iff_eq {𝔮₁ 𝔮₂ : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔮₁ : AdmissiblePrime 𝔮₁) (h𝔮₂ : AdmissiblePrime 𝔮₂)
    {m : ℕ} (hdim₁ : HasDim h𝔮₁ m) (hdim₂ : HasDim h𝔮₂ m) :
    Associated (chowForm h𝔮₁ hdim₁) (chowForm h𝔮₂ hdim₂) ↔ 𝔮₁ = 𝔮₂ := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    have : IsDomain (CoordRing 𝔮₁) := coordRing_isDomain h𝔮₁
    have : IsDomain (CoordRing 𝔮₂) := coordRing_isDomain h𝔮₂
    let _ : Algebra (E1 R₀ m) (L1 𝔮₁ m) := (embE1 h𝔮₁ hdim₁).toAlgebra
    let _ : Algebra (E1 R₀ m) (L1 𝔮₂ m) := (embE1 h𝔮₂ hdim₂).toAlgebra
    have : FiniteDimensional (E1 R₀ m) (L1 𝔮₁ m) := L1_finiteDimensional h𝔮₁ hdim₁
    have : FiniteDimensional (E1 R₀ m) (L1 𝔮₂ m) := L1_finiteDimensional h𝔮₂ hdim₂
    have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔮₁ m) := L1_isSeparable h𝔮₁ hdim₁
    have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔮₂ m) := L1_isSeparable h𝔮₂ hdim₂
    have hev := congr_arg (evalRowsLtOmega R₀ m) hu
    rw [map_mul, chowForm_splits h𝔮₁ hdim₁, chowForm_splits h𝔮₂ hdim₂] at hev
    obtain ⟨a, ha_unit, ha_eq⟩ := mvPoly_eq_C_of_isUnit u.isUnit
    have hev_u : evalRowsLtOmega R₀ m (u : MvPolynomial (Fin (m + 1) × Fin 4) R₀) =
        MvPolynomial.C (algebraMap R₀ (Omega R₀ m) a) := by
      rw [ha_eq, evalRowsLtOmega_C]
    rw [hev_u] at hev
    have hcard₁ : 0 < Fintype.card (L1 𝔮₁ m →ₐ[E1 R₀ m] Omega R₀ m) := by
      rw [AlgHom.card (E1 R₀ m) (L1 𝔮₁ m) (Omega R₀ m)]
      exact Module.finrank_pos
    obtain ⟨σ₀⟩ := Fintype.card_pos_iff.mp hcard₁
    let L₁ : MvPolynomial (Fin 4) (Omega R₀ m) :=
      ∑ r : Fin 4, MvPolynomial.X r * MvPolynomial.C (betaPoint h𝔮₁ hdim₁ σ₀ r)
    have hL₁_dvd_split₂ : L₁ ∣ splitProd h𝔮₂ hdim₂ := by
      have hL₁_dvd_split₁ : L₁ ∣ splitProd h𝔮₁ hdim₁ := by
        rw [splitProd]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ₀)
      have hc₂_ne : algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮₂ hdim₂) ≠ 0 := by
        intro h0
        rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at h0
        have h1 : algebraMap (R1 R₀ m) (E1 R₀ m) (chowLead h𝔮₂ hdim₂) = 0 :=
          (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (h0.trans (map_zero _).symm)
        exact chowLead_ne_zero h𝔮₂ hdim₂
          (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (h1.trans (map_zero _).symm))
      have hunit_c₂ : IsUnit (MvPolynomial.C
          (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮₂ hdim₂)) :
          MvPolynomial (Fin 4) (Omega R₀ m)) :=
        (isUnit_iff_ne_zero.mpr hc₂_ne).map MvPolynomial.C
      have hdvd_rhs : L₁ ∣ MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮₂ hdim₂)) *
          splitProd h𝔮₂ hdim₂ := by
        rw [← hev]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hL₁_dvd_split₁ _) _
      exact hunit_c₂.dvd_mul_left.mp hdvd_rhs
    have hL₁_irr : Irreducible L₁ := linearForm4_irreducible rfl
    have hL₁_prime : Prime L₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL₁_irr
    have hprime_prod : ∀ (s : Finset (L1 𝔮₂ m →ₐ[E1 R₀ m] Omega R₀ m))
        (f : (L1 𝔮₂ m →ₐ[E1 R₀ m] Omega R₀ m) → MvPolynomial (Fin 4) (Omega R₀ m)),
        L₁ ∣ ∏ τ ∈ s, f τ → ∃ τ ∈ s, L₁ ∣ f τ := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        intro h; rw [Finset.prod_empty] at h
        exact (hL₁_prime.not_isUnit (isUnit_of_dvd_one h)).elim
      | @insert a s has ih =>
        intro h; rw [Finset.prod_insert has] at h
        rcases hL₁_prime.dvd_or_dvd h with ha | hs
        · exact ⟨a, Finset.mem_insert_self a s, ha⟩
        · obtain ⟨τ, hτ, hd⟩ := ih hs
          exact ⟨τ, Finset.mem_insert_of_mem hτ, hd⟩
    obtain ⟨τ₀, _, hL₁_dvd_τ₀⟩ := hprime_prod Finset.univ _ hL₁_dvd_split₂
    have hbeta_eq : betaPoint h𝔮₁ hdim₁ σ₀ = betaPoint h𝔮₂ hdim₂ τ₀ :=
      linearForm4_eq_of_dvd rfl rfl hL₁_dvd_τ₀
    -- Now `H ∈ 𝔮₁ ↔ H ∈ 𝔮₂` for every homogeneous `H`, hence `𝔮₁ = 𝔮₂`!
    ext H
    constructor
    · intro hH
      rw [← MvPolynomial.sum_homogeneousComponent H]
      refine 𝔮₂.sum_mem fun d _ => ?_
      have hHd : (H.homogeneousComponent d).IsHomogeneous d :=
        MvPolynomial.homogeneousComponent_isHomogeneous d H
      have h1 := (eval₂_betaPoint_eq_zero_iff h𝔮₁ hdim₁ σ₀ hHd).mpr (h𝔮₁.isHomog H hH d)
      rw [hbeta_eq] at h1
      exact (eval₂_betaPoint_eq_zero_iff h𝔮₂ hdim₂ τ₀ hHd).mp h1
    · intro hH
      rw [← MvPolynomial.sum_homogeneousComponent H]
      refine 𝔮₁.sum_mem fun d _ => ?_
      have hHd : (H.homogeneousComponent d).IsHomogeneous d :=
        MvPolynomial.homogeneousComponent_isHomogeneous d H
      have h2 := (eval₂_betaPoint_eq_zero_iff h𝔮₂ hdim₂ τ₀ hHd).mpr (h𝔮₂.isHomog H hH d)
      rw [← hbeta_eq] at h2
      exact (eval₂_betaPoint_eq_zero_iff h𝔮₁ hdim₁ σ₀ hHd).mp h2
  · intro heq
    subst heq
    exact chowForm_unique h𝔮₁ hdim₁ (chowForm_irreducible h𝔮₂ hdim₂)
      ((phiChow_eq_zero_iff_dvd h𝔮₂ hdim₂ _).mpr dvd_rfl)

end ChowFormUniqueness

section ResultantFactorization

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

private lemma hasDim_cast {R₀ : Type u} [CommRing R₀] [IsDomain R₀]
    {𝔮₁ 𝔮₂ : Ideal (MvPolynomial (Fin 4) R₀)} (heq : 𝔮₁ = 𝔮₂)
    {h₁ : AdmissiblePrime 𝔮₁} {h₂ : AdmissiblePrime 𝔮₂} {m : ℕ}
    (hd : HasDim h₁ m) : HasDim h₂ m := by
  subst heq
  exact hd

private lemma chowForm_congr {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀]
    {𝔮₁ 𝔮₂ : Ideal (MvPolynomial (Fin 4) R₀)} (heq : 𝔮₁ = 𝔮₂)
    (h₁ : AdmissiblePrime 𝔮₁) (h₂ : AdmissiblePrime 𝔮₂)
    {m : ℕ} (hd₁ : HasDim h₁ m) (hd₂ : HasDim h₂ m) :
    chowForm h₁ hd₁ = chowForm h₂ hd₂ := by
  subst heq
  rfl

/-- Full UFD factorization & row-degree Bézout theorem for `resultant h𝔭 hdim hQ_hom`! -/
theorem resultant_factorization {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    ∃ (a : R₀) (H_lead : R1 R₀ (m' + 1)) (n : ℕ)
      (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) R₀))
      (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
      (hdim_q : ∀ k, HasDim (h𝔮 k) m')
      (e : Fin n → ℕ),
      a ≠ 0 ∧ H_lead ≠ 0 ∧
      (∀ j : Fin (m' + 1), ∀ u ∈ H_lead.support, u (j, 0) = 0) ∧
      Function.Injective 𝔮 ∧
      (∀ k, 𝔭 ≤ 𝔮 k ∧ Q ∈ 𝔮 k ∧ 1 ≤ e k) ∧
      resultant h𝔭 hdim hQ_hom =
        MvPolynomial.C a * H_lead * ∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k) ∧
      ∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ chowDeg h𝔭 hdim * D := by
  classical
  set R := resultant h𝔭 hdim hQ_hom
  have hR0 : R ≠ 0 := resultant_ne_zero h𝔭 hdim hQ_hom hQ
  -- Factor any nonzero divisor `M ∣ R` by well-founded irreducible induction in the UFD `R1 R₀ (m' + 1)`!
  have hfactor : ∀ (M : R1 R₀ (m' + 1)), M ≠ 0 → M ∣ R →
      ∃ (a : R₀) (H_lead : R1 R₀ (m' + 1)) (n : ℕ)
        (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) R₀))
        (h𝔮 : ∀ i, AdmissiblePrime (𝔮 i))
        (hdim_q : ∀ i, HasDim (h𝔮 i) m')
        (e : Fin n → ℕ),
        a ≠ 0 ∧ H_lead ≠ 0 ∧
        (∀ j : Fin (m' + 1), ∀ u ∈ H_lead.support, u (j, 0) = 0) ∧
        Function.Injective 𝔮 ∧
        (∀ i, 𝔭 ≤ 𝔮 i ∧ Q ∈ 𝔮 i ∧ 1 ≤ e i) ∧
        M = MvPolynomial.C a * H_lead * ∏ i : Fin n, (chowForm (h𝔮 i) (hdim_q i)) ^ (e i) := by
    intro M
    refine WfDvdMonoid.induction_on_irreducible M (fun h0 _ => (h0 rfl).elim) (fun u hu _ _ => ?_)
      (fun M' G hM'0 hGirr ih _ hMdvd => ?_)
    · obtain ⟨a, ha_u, ha_eq⟩ := mvPoly_eq_C_of_isUnit hu
      refine ⟨a, 1, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0,
        ha_u.ne_zero, one_ne_zero, ?_, fun i => i.elim0, fun i => i.elim0, ?_⟩
      · intro j u' hu'
        rw [MvPolynomial.support_one] at hu'
        rw [Finset.mem_singleton.mp hu']
        rfl
      · simp [ha_eq]
    · have hM'dvd : M' ∣ R := dvd_trans ⟨G, mul_comm G M'⟩ hMdvd
      have hG_dvd_R : G ∣ R := dvd_trans ⟨M', rfl⟩ hMdvd
      obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hM'_eq⟩ :=
        ih hM'0 hM'dvd
      rcases irreducible_dvd_resultant_cases h𝔭 hdim hQ_hom hQ hGirr hG_dvd_R with
        ⟨c, hGc⟩ | hGlead | ⟨𝔮₀, h𝔮₀, hdim_q₀, hle₀, hQ₀, hassoc₀⟩
      · -- Case 1: `G = C c`
        have hc0 : c ≠ 0 := fun h0 => hGirr.ne_zero (by rw [hGc, h0, map_zero])
        refine ⟨c * a, H_lead, n, 𝔮, h𝔮, hdim_q, e, mul_ne_zero hc0 ha0, hH0, hHindep,
          hq_inj, hq_prop, ?_⟩
        rw [hGc, hM'_eq, map_mul]
        ring
      · -- Case 2: `G ∣ chowLead h𝔭 hdim`
        have hG_indep : ∀ j : Fin (m' + 1), ∀ u ∈ G.support, u (j, 0) = 0 :=
          fun j => indep_u0_of_dvd_chowLead h𝔭 hdim hGlead j
        have hGH_indep : ∀ j : Fin (m' + 1), ∀ u ∈ (G * H_lead).support, u (j, 0) = 0 := by
          intro j u hu
          have hcu : (G * H_lead).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
          rw [MvPolynomial.coeff_mul] at hcu
          obtain ⟨ab, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcu
          have ha_mem : ab.1 ∈ G.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hab_ne)
          have hb_mem : ab.2 ∈ H_lead.support := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hab_ne)
          rw [← Finset.mem_antidiagonal.mp hab, Finsupp.add_apply, hG_indep j ab.1 ha_mem,
            hHindep j ab.2 hb_mem]
        refine ⟨a, G * H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, mul_ne_zero hGirr.ne_zero hH0,
          hGH_indep, hq_inj, hq_prop, ?_⟩
        rw [hM'_eq]
        ring
      · -- Case 3: `Associated (chowForm h𝔮₀ hdim_q₀) G`, so `G = C c * chowForm h𝔮₀ hdim_q₀`!
        obtain ⟨uG, huG⟩ := hassoc₀
        obtain ⟨c, hc_u, hc_eq⟩ := mvPoly_eq_C_of_isUnit uG.isUnit
        have hG_eq : G = MvPolynomial.C c * chowForm h𝔮₀ hdim_q₀ := by
          rw [← huG, hc_eq, mul_comm]
        by_cases hex : ∃ i₀ : Fin n, 𝔮 i₀ = 𝔮₀
        · obtain ⟨i₀, hi₀⟩ := hex
          have hassoc_i₀ : Associated (chowForm (h𝔮 i₀) (hdim_q i₀)) (chowForm h𝔮₀ hdim_q₀) :=
            (chowForm_associated_iff_eq (h𝔮 i₀) h𝔮₀ (hdim_q i₀) hdim_q₀).mpr hi₀
          obtain ⟨u₁, hu₁⟩ := hassoc_i₀
          obtain ⟨c₁, hc₁_u, hc₁_eq⟩ := mvPoly_eq_C_of_isUnit u₁.isUnit
          have hF₀_eq : chowForm h𝔮₀ hdim_q₀ = MvPolynomial.C c₁ * chowForm (h𝔮 i₀) (hdim_q i₀) := by
            rw [← hu₁, hc₁_eq, mul_comm]
          let e' : Fin n → ℕ := fun i => if i = i₀ then e i + 1 else e i
          refine ⟨c * c₁ * a, H_lead, n, 𝔮, h𝔮, hdim_q, e',
            mul_ne_zero (mul_ne_zero hc_u.ne_zero hc₁_u.ne_zero) ha0, hH0, hHindep, hq_inj, ?_, ?_⟩
          · intro i
            refine ⟨(hq_prop i).1, (hq_prop i).2.1, ?_⟩
            dsimp only [e']
            split_ifs
            · omega
            · exact (hq_prop i).2.2
          · have hprod_eq : ∏ i : Fin n, (chowForm (h𝔮 i) (hdim_q i)) ^ (e' i) =
                chowForm (h𝔮 i₀) (hdim_q i₀) * ∏ i : Fin n, (chowForm (h𝔮 i) (hdim_q i)) ^ (e i) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ (fun i => (chowForm (h𝔮 i) (hdim_q i)) ^ (e i))
                  (Finset.mem_univ i₀)]
              have herase : ∏ i ∈ Finset.univ.erase i₀, (chowForm (h𝔮 i) (hdim_q i)) ^ (e' i) =
                  ∏ i ∈ Finset.univ.erase i₀, (chowForm (h𝔮 i) (hdim_q i)) ^ (e i) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                simp [e', hne]
              rw [herase]
              dsimp only [e']
              rw [ite_eq_left_iff.mpr fun h => (h rfl).elim, pow_succ]
              ring
            rw [hprod_eq, hG_eq, hF₀_eq, hM'_eq, map_mul, map_mul]
            ring
        · -- New distinct prime `𝔮₀` appended at `Fin.last n`!
          let 𝔮' : Fin (n + 1) → Ideal (MvPolynomial (Fin 4) R₀) :=
            fun i => Fin.lastCases 𝔮₀ 𝔮 i
          have h𝔮' : ∀ i : Fin (n + 1), AdmissiblePrime (𝔮' i) := fun i =>
            Fin.lastCases (by simpa [𝔮'] using h𝔮₀) (fun j => by simpa [𝔮'] using h𝔮 j) i
          have hdim_q' : ∀ i : Fin (n + 1), HasDim (h𝔮' i) m' := fun i =>
            Fin.lastCases
              (hasDim_cast (𝔮₁ := 𝔮₀) (𝔮₂ := 𝔮' (Fin.last n)) (by simp [𝔮']) hdim_q₀)
              (fun j => hasDim_cast (𝔮₁ := 𝔮 j) (𝔮₂ := 𝔮' j.castSucc) (by simp [𝔮']) (hdim_q j)) i
          let e' : Fin (n + 1) → ℕ := fun i => Fin.lastCases 1 e i
          refine ⟨c * a, H_lead, n + 1, 𝔮', h𝔮', hdim_q', e',
            mul_ne_zero hc_u.ne_zero ha0, hH0, hHindep, ?_, ?_, ?_⟩
          · intro i₁ i₂
            refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
            · refine Fin.lastCases (fun _ => rfl) (fun j₂ h' => ?_) i₂
              simp only [𝔮', Fin.lastCases_last, Fin.lastCases_castSucc] at h'
              exact (hex ⟨j₂, h'.symm⟩).elim
            · refine Fin.lastCases (fun h' => ?_) (fun j₂ h' => ?_) i₂
              · simp only [𝔮', Fin.lastCases_last, Fin.lastCases_castSucc] at h'
                exact (hex ⟨j₁, h'⟩).elim
              · simp only [𝔮', Fin.lastCases_castSucc] at h'
                exact congr_arg Fin.castSucc (hq_inj h')
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [𝔮', e', Fin.lastCases_last]
              exact ⟨hle₀, hQ₀, le_rfl⟩
            · simp only [𝔮', e', Fin.lastCases_castSucc]
              exact hq_prop j
          · rw [Fin.prod_univ_castSucc]
            have hlast : (chowForm (h𝔮' (Fin.last n)) (hdim_q' (Fin.last n))) ^ (e' (Fin.last n)) =
                chowForm h𝔮₀ hdim_q₀ := by
              rw [show e' (Fin.last n) = 1 from by simp [e'], pow_one]
              exact chowForm_congr (𝔮₁ := 𝔮' (Fin.last n)) (𝔮₂ := 𝔮₀) (by simp [𝔮']) _ _ _ _
            have hinit : ∏ j : Fin n, (chowForm (h𝔮' j.castSucc) (hdim_q' j.castSucc)) ^ (e' j.castSucc) =
                ∏ j : Fin n, (chowForm (h𝔮 j) (hdim_q j)) ^ (e j) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [show e' j.castSucc = e j from by simp [e'],
                chowForm_congr (𝔮₁ := 𝔮' j.castSucc) (𝔮₂ := 𝔮 j) (by simp [𝔮']) _ _ _ _]
            rw [hlast, hinit, hG_eq, hM'_eq, map_mul]
            ring
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq⟩ :=
    hfactor R hR0 dvd_rfl
  -- Prove the row-degree Bézout bound using row `j₀ := ⟨0, Nat.succ_pos m'⟩`!
  have hbezout : ∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ chowDeg h𝔭 hdim * D := by
    let j₀ : Fin (m' + 1) := ⟨0, Nat.succ_pos m'⟩
    have hR_hom : R.IsWeightedHomogeneous (rowWeightLt j₀) (chowDeg h𝔭 hdim * D) :=
      resultant_isWeightedHomogeneous h𝔭 hdim hQ_hom j₀
    have hprod_hom : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsWeightedHomogeneous
        (rowWeightLt j₀) (∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k)) := by
      have haux : ∀ s : Finset (Fin n),
          (∏ k ∈ s, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsWeightedHomogeneous
            (rowWeightLt j₀) (∑ k ∈ s, e k * chowDeg (h𝔮 k) (hdim_q k)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isWeightedHomogeneous_one R₀ (rowWeightLt j₀)
        | @insert k s hks ih =>
          rw [Finset.prod_insert hks, Finset.sum_insert hks]
          have hk : ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsWeightedHomogeneous
              (rowWeightLt j₀) (e k * chowDeg (h𝔮 k) (hdim_q k)) := by
            have hF : (chowForm (h𝔮 k) (hdim_q k)).IsWeightedHomogeneous
                (rowWeightLt j₀) (chowDeg (h𝔮 k) (hdim_q k)) :=
              chowForm_isWeightedHomogeneous (h𝔮 k) (hdim_q k) j₀
            simpa [smul_eq_mul] using hF.pow (e k)
          exact hk.mul ih
      exact haux Finset.univ
    have hprod_ne : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k))
    rw [hR_eq] at hR_hom hR0
    obtain ⟨d₁, d₂, _, hd₂, hsum⟩ := isWeightedHomogeneous_of_mul hR0 hR_hom
    have hd₂_eq : d₂ = ∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) :=
      isWeightedHomogeneous_unique hprod_ne hd₂ hprod_hom
    omega
  exact ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbezout⟩

/-- Dimension-0 specialization: for an admissible prime `𝔭` of dimension `0` and homogeneous `Q ∉ 𝔭`,
`resultant h𝔭 hdim hQ_hom = MvPolynomial.C a` for a nonzero `a : R₀`. -/
theorem resultant_dim0_eq_C {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    ∃ a : R₀, a ≠ 0 ∧ resultant h𝔭 hdim hQ_hom = MvPolynomial.C a := by
  set R := resultant h𝔭 hdim hQ_hom
  have hR0 : R ≠ 0 := resultant_ne_zero h𝔭 hdim hQ_hom hQ
  have hReq : R = MvPolynomial.C (R.coeff 0) := by
    ext e
    have he0 : e = 0 := by ext p; exact Fin.elim0 p.1
    subst he0
    simp
  refine ⟨R.coeff 0, fun hc => hR0 (by rw [hReq, hc, map_zero]), hReq⟩

end ResultantFactorization

section ZDegreeBezout

variable {K : Type u} [Field K] [CharZero K]

/-- Combined UFD factorization + row-degree Bézout + `z`-degree Bézout over `R₀ = Polynomial K`! -/
theorem resultant_factorization_zDeg {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial K))}
    (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {D : ℕ} {Q : MvPolynomial (Fin 4) (Polynomial K)} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    ∃ (a : Polynomial K) (H_lead : R1 (Polynomial K) (m' + 1)) (n : ℕ)
      (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) (Polynomial K)))
      (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
      (hdim_q : ∀ k, HasDim (h𝔮 k) m')
      (e : Fin n → ℕ),
      a ≠ 0 ∧ H_lead ≠ 0 ∧
      (∀ j : Fin (m' + 1), ∀ u ∈ H_lead.support, u (j, 0) = 0) ∧
      Function.Injective 𝔮 ∧
      (∀ k, 𝔭 ≤ 𝔮 k ∧ Q ∈ 𝔮 k ∧ 1 ≤ e k) ∧
      resultant h𝔭 hdim hQ_hom =
        MvPolynomial.C a * H_lead * ∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k) ∧
      ∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ chowDeg h𝔭 hdim * D ∧
      a.natDegree + polyZDeg H_lead + ∑ k : Fin n, e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)) ≤
        D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q := by
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbez⟩ :=
    resultant_factorization h𝔭 hdim hQ_hom hQ
  have hz_bound : a.natDegree + polyZDeg H_lead +
      ∑ k : Fin n, e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)) ≤
      D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q := by
    have hres_z := resultant_zDeg_le h𝔭 hdim hQ_hom
    have hCa_ne : (MvPolynomial.C a : R1 (Polynomial K) (m' + 1)) ≠ 0 :=
      fun h0 => ha0 (MvPolynomial.C_eq_zero.mp h0)
    have hprod_ne : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k))
    have hpow_z : ∀ k : Fin n,
        polyZDeg ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) = e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)) := by
      intro k
      induction (e k) with
      | zero =>
        rw [pow_zero, zero_mul, show (1 : R1 (Polynomial K) (m' + 1)) = MvPolynomial.C 1 from (map_one _).symm,
          polyZDeg_C, Polynomial.natDegree_one]
      | succ r ih =>
        rw [pow_succ, polyZDeg_mul (pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k)))
          (chowForm_ne_zero (h𝔮 k) (hdim_q k)), ih]
        ring
    have hLHS : polyZDeg (resultant h𝔭 hdim hQ_hom) =
        a.natDegree + polyZDeg H_lead + ∑ k : Fin n, e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)) := by
      rw [hR_eq, polyZDeg_mul (mul_ne_zero hCa_ne hH0) hprod_ne, polyZDeg_mul hCa_ne hH0,
        polyZDeg_C, polyZDeg_prod Finset.univ (fun k => (chowForm (h𝔮 k) (hdim_q k)) ^ (e k))
          (fun k _ => pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k)))]
      simp_rw [hpow_z]
    omega
  exact ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbez, hz_bound⟩

/-- Dimension-0 `z`-degree bound over `R₀ = Polynomial K`. -/
theorem resultant_dim0_zDeg {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial K))}
    (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {D : ℕ} {Q : MvPolynomial (Fin 4) (Polynomial K)} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    ∃ a : Polynomial K, a ≠ 0 ∧ resultant h𝔭 hdim hQ_hom = MvPolynomial.C a ∧
      a.natDegree ≤ D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q := by
  obtain ⟨a, ha0, hReq⟩ := resultant_dim0_eq_C h𝔭 hdim hQ_hom hQ
  have hz := resultant_zDeg_le h𝔭 hdim hQ_hom
  rw [hReq, polyZDeg_C] at hz
  exact ⟨a, ha0, hReq, hz⟩

end ZDegreeBezout

end Nesterenko1996.ChowForm
