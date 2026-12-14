import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Dim0Length

/-!
# Nesterenko's 1996 Zero Estimate (D-Lemma) for `z, P(q), Q(q), R(q)`

This module assembles the Chow-form order descent, Chow-form generator non-invariance,
local D-length multiplicity bounds, and Macaulay unmixedness triple-intersection bounds
into Nesterenko's 1996 zero estimate (D-lemma):

For every nonzero homogeneous `A ∈ ℂ[z][X₀, X₁, X₂, X₃]` of homogeneous degree `L₁ ≥ 1`
and `z`-degree `polyZDeg A ≤ L₀`:
- `((evalPQR4 A).order.toNat) ^ 2 ≤ 610 ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 7`,
- and when `1 ≤ L₀`, `((evalPQR4 A).order.toNat) ^ 2 ≤ 1220 ^ 2 * L₀ ^ 2 * L₁ ^ 7`.
-/

namespace Nesterenko1996

open MvPolynomial Nesterenko1996.ChowForm Nesterenko1996.ZeroEst

section DLemmaHelpers

/-- Order + Bézout descent exposing `u_{j, 0}`-independence of `H_lead`. -/
private lemma chowOrd_descent_indep
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1)) (hm : m' + 1 ≤ 2)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {dG : ℕ} (hdG : dG ≤ D) {G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hG_hom : G.IsHomogeneous dG) (hG_mem : G ∈ 𝔭) (hG_ne : G ≠ 0)
    (hord_le : (evalPQR4 G).order ≤ (evalPQR4 Q).order) :
    ∃ (a : Polynomial ℂ) (H_lead : R1 (Polynomial ℂ) (m' + 1)) (n : ℕ)
      (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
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
        D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q ∧
      chowOrd h𝔭 hdim ≤ a.natDegree + polyZDeg H_lead +
        ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbez, hzdeg⟩ :=
    resultant_factorization_zDeg h𝔭 hdim hQ_hom hQ
  have hord := resultant_order_ge h𝔭 hdim hm hD hQ_hom hQ hdG hG_hom hG_mem hG_ne hord_le
  have hCa_ev : evalSkew (m' + 1) (MvPolynomial.C a) = MvPolynomial.C (polyZToPS a) :=
    MvPolynomial.eval₂Hom_C _ _ a
  have hCa_ne : evalSkew (m' + 1) (MvPolynomial.C a) ≠ 0 := by
    rw [hCa_ev]
    intro h0
    exact ha0 (polyZToPS_injective ((MvPolynomial.C_eq_zero.mp h0).trans (map_zero _).symm))
  have hH_ev := evalSkew_indep_u0_ord_le hH0 hHindep
  have hq_ev_ne : ∀ k : Fin n, evalSkew (m' + 1) ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 := fun k => by
    rw [map_pow]
    exact pow_ne_zero _ (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))
  have hprod_ev_ne : evalSkew (m' + 1) (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      rw [map_pow]; exact pow_ne_zero _ (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))
  have hord_R : psPolyOrd (evalSkew (m' + 1) (resultant h𝔭 hdim hQ_hom)) =
      (polyZToPS a).order.toNat + psPolyOrd (evalSkew (m' + 1) H_lead) +
        ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
    rw [hR_eq, map_mul, map_mul, psPolyOrd_mul (mul_ne_zero hCa_ne hH_ev.1) hprod_ev_ne,
      psPolyOrd_mul hCa_ne hH_ev.1, hCa_ev, psPolyOrd_C, map_prod,
      psPolyOrd_prod Finset.univ (fun k => evalSkew (m' + 1) ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)))
        (fun k _ => hq_ev_ne k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_pow, psPolyOrd_pow (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))]
    rfl
  have ha_ord : (polyZToPS a).order.toNat ≤ a.natDegree := polyZToPS_order_le_natDegree ha0
  have hchow_le : chowOrd h𝔭 hdim ≤ a.natDegree + polyZDeg H_lead +
      ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
    have := hH_ev.2
    omega
  exact ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbez, hzdeg, hchow_le⟩

/-- In a local ring `A`, any ideal `J ≤ maximalIdeal A` with finite-length quotient `A ⧸ J`
has radical equal to `maximalIdeal A`. -/
private lemma radical_eq_maximalIdeal_of_length_ne_top {A : Type*} [CommRing A] [IsLocalRing A]
    {J : Ideal A} (hJ_le : J ≤ IsLocalRing.maximalIdeal A)
    (hlen : Module.length A (A ⧸ J) ≠ ⊤) :
    J.radical = IsLocalRing.maximalIdeal A := by
  rw [Ideal.radical_eq_sInf]
  apply le_antisymm (sInf_le (by exact ⟨hJ_le, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩))
  refine le_sInf fun P ⟨hJP, hPp⟩ => ?_
  have hP_max : P.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
    have hlen_P : Module.length A (A ⧸ P) ≤ Module.length A (A ⧸ J) :=
      Module.length_le_of_surjective (Submodule.factor hJP) (Submodule.factor_surjective hJP)
    have hne_top_P : Module.length A (A ⧸ P) ≠ ⊤ := ne_top_of_le_ne_top hlen hlen_P
    set k := (Module.length A (A ⧸ P)).toNat
    have hk_eq : Module.length A (A ⧸ P) = (k : ENat) := (ENat.natCast_toNat hne_top_P).symm
    refine ⟨exists_pair_ne (A ⧸ P), mul_comm, fun {x} hx => ?_⟩
    by_contra hnot_unit
    push Not at hnot_unit
    -- Strict ascending chain of length `k + 1` in `Submodule A (A ⧸ P)`: `i ↦ span {x ^ (k + 1 - i)}`!
    let ch : LTSeries (Submodule A (A ⧸ P)) :=
      { length := k + 1
        toFun := fun i => Submodule.restrictScalars A (Ideal.span ({x ^ (k + 1 - i.1)} : Set (A ⧸ P)))
        step := fun i => by
          change Submodule.restrictScalars A (Ideal.span {x ^ (k + 1 - i.1)}) <
            Submodule.restrictScalars A (Ideal.span {x ^ (k + 1 - (i.1 + 1))})
          refine lt_of_le_of_ne (fun y hy => ?_) (fun heq => ?_)
          · change y ∈ Ideal.span ({x ^ (k + 1 - i.1)} : Set (A ⧸ P)) at hy
            change y ∈ Ideal.span ({x ^ (k + 1 - (i.1 + 1))} : Set (A ⧸ P))
            rw [Ideal.mem_span_singleton] at hy ⊢
            rcases hy with ⟨q, rfl⟩
            have hsub : k + 1 - i.1 = (k + 1 - (i.1 + 1)) + 1 := by omega
            exact ⟨x * q, by rw [hsub, pow_succ, mul_assoc]⟩
          · have hmem : x ^ (k + 1 - (i.1 + 1)) ∈ Ideal.span ({x ^ (k + 1 - i.1)} : Set (A ⧸ P)) := by
              have h1 : x ^ (k + 1 - (i.1 + 1)) ∈ Submodule.restrictScalars A
                  (Ideal.span ({x ^ (k + 1 - (i.1 + 1))} : Set (A ⧸ P))) := Ideal.subset_span rfl
              rw [← heq] at h1; exact h1
            rw [Ideal.mem_span_singleton] at hmem
            rcases hmem with ⟨y, hy⟩
            have hsub : k + 1 - i.1 = (k + 1 - (i.1 + 1)) + 1 := by omega
            rw [hsub, pow_succ] at hy
            have hmul : x ^ (k + 1 - (i.1 + 1)) * (x * y - 1) = 0 := by
              rw [mul_sub, mul_one, ← mul_assoc, ← hy, sub_self]
            exact hnot_unit y (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hx))) }
    have hle_dim : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Submodule A (A ⧸ P)) :=
      le_iSup (fun s : LTSeries (Submodule A (A ⧸ P)) => (s.length : WithBot ℕ∞)) ch
    rw [← Module.coe_length, hk_eq] at hle_dim
    have hnat : k + 1 ≤ k := by exact_mod_cast hle_dim
    omega
  exact le_of_eq (IsLocalRing.eq_maximalIdeal hP_max).symm

/-- For `𝔭 = Ideal.span {F}` of dim `2`, `𝔮 ≥ 𝔭` of dim `1`, and homogeneous `Q₂ ∈ 𝔮 \ 𝔭`,
the ideal `map (affPrime 𝔭 ⊔ ⟨dehomog Q₂⟩)` in `A_𝔮` has radical `maximalIdeal A_𝔮`. -/
private lemma radical_pair_eq_maximalIdeal_dim1
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) (hdim_p : HasDim h𝔭 2)
    (h𝔮 : AdmissiblePrime 𝔮) (hdim_q : HasDim h𝔮 1) (hpq : 𝔭 ≤ 𝔮)
    {dF D₂ : ℕ} {F Q₂ : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hF_hom : F.IsHomogeneous dF) (h𝔭_eq : 𝔭 = Ideal.span {F})
    (hQ₂_hom : Q₂.IsHomogeneous D₂) (hQ₂_not_p : Q₂ ∉ 𝔭) (hQ₂_q : Q₂ ∈ 𝔮) :
    have : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
    let A := Localization.AtPrime (affPrime 𝔮)
    (Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) A)
      (Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂})).radical =
      IsLocalRing.maximalIdeal A := by
  classical
  have : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
  let R := MvPolynomial (Fin 3) (Polynomial ℂ)
  let A := Localization.AtPrime (affPrime 𝔮)
  let I : Ideal A := Ideal.map (algebraMap R A)
    (Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂})
  dsimp only
  rw [Ideal.radical_eq_sInf]
  apply le_antisymm
  · refine sInf_le ⟨?_, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.map_mono (Ideal.span_le.mpr ?_)
    rintro _ (rfl | rfl)
    · exact Ideal.mem_map_of_mem _ (hpq (by rw [h𝔭_eq]; exact Ideal.subset_span rfl))
    · exact Ideal.mem_map_of_mem _ hQ₂_q
  · refine le_sInf fun P ⟨hIP, hPp⟩ => ?_
    let P_R : Ideal R := Ideal.comap (algebraMap R A) P
    have hPR_prime : P_R.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
    have hPR_le : P_R ≤ affPrime 𝔮 := fun r hr => by
      by_contra hnot
      have hu : IsUnit (algebraMap R A r) :=
        IsLocalization.map_units (M := (affPrime 𝔮).primeCompl) A ⟨r, hnot⟩
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hr hu)
    let 𝔓 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)) := homogLift P_R
    have h𝔓 : AdmissiblePrime 𝔓 := homogLift_admissible h𝔮 hPR_prime hPR_le
    have h𝔓_aff : affPrime 𝔓 = P_R := affPrime_homogLift P_R
    have h𝔓_le_q : 𝔓 ≤ 𝔮 := homogLift_le h𝔮 hPR_le
    have hF_in : F ∈ 𝔓 := (mem_affPrime_iff_of_isHomogeneous h𝔓 hF_hom).mp
      (h𝔓_aff.symm ▸ hIP (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))))
    have hQ2_in : Q₂ ∈ 𝔓 := (mem_affPrime_iff_of_isHomogeneous h𝔓 hQ₂_hom).mp
      (h𝔓_aff.symm ▸ hIP (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    have hp_le : 𝔭 ≤ 𝔓 := by rw [h𝔭_eq, Ideal.span_singleton_le_iff_mem]; exact hF_in
    obtain ⟨k, _, hdim_P⟩ := exists_hasDim h𝔓
    have hk_lt : k < 2 := hasDim_lt_of_lt h𝔭 h𝔓 hp_le hQ₂_hom hQ2_in hQ₂_not_p hdim_p hdim_P
    have hP_eq_q : 𝔓 = 𝔮 := by
      apply le_antisymm h𝔓_le_q
      intro H hH
      rw [← MvPolynomial.sum_homogeneousComponent H]
      refine 𝔓.sum_mem fun d _ => ?_
      by_contra hnot
      have hlt : 1 < k := hasDim_lt_of_lt h𝔓 h𝔮 h𝔓_le_q
        (MvPolynomial.homogeneousComponent_isHomogeneous d H) (h𝔮.isHomog H hH d) hnot hdim_P hdim_q
      omega
    have hPR_eq : P_R = affPrime 𝔮 := by rw [← h𝔓_aff, hP_eq_q]
    have h1 : Ideal.map (algebraMap R A) (affPrime 𝔮) = Ideal.map (algebraMap R A) P_R :=
      congr_arg (Ideal.map (algebraMap R A)) hPR_eq.symm
    have hmap_le : IsLocalRing.maximalIdeal A ≤ P := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, h1]
      exact Ideal.map_comap_le
    exact hmap_le

/-- Helper: `a ^ 2 < b ^ 2 → a ≤ b` in `ℕ` without invoking `nlinarith`. -/
private lemma le_of_sq_lt_sq {a b : ℕ} (h : a ^ 2 < b ^ 2) : a ≤ b := by
  by_contra hgt
  have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Helper: `a ^ 2 ≤ b ^ 2 → a ≤ b` in `ℕ` without invoking `nlinarith`. -/
private lemma le_of_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hgt
  have hlt : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

end DLemmaHelpers

section IrreducibleZeroEstimate

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Nesterenko's D-lemma for an irreducible homogeneous polynomial `F ∈ ℂ[z][X₀, X₁, X₂, X₃]`
of homogeneous degree `d₂ ≥ 1` not divisible by `X₀`. -/
theorem irred_zero_estimate
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF_irr : Irreducible F)
    {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hF_hom : F.IsHomogeneous d₂)
    (hX0 : ¬ (MvPolynomial.X 0 ∣ F)) :
    (evalPQR4 F).order.toNat ≤
      123 * (polyZDeg F + 1) * (Nat.sqrt (8 * d₂ ^ 3) + 1) * d₂ ^ 2 := by
  classical
  set t₂ := polyZDeg F
  set S := Nat.sqrt (8 * d₂ ^ 3) + 1
  have hS_pos : 3 ≤ S := by
    have h4 : 2 * 2 ≤ 8 * d₂ ^ 3 := by
      have : 1 ≤ d₂ ^ 3 := one_le_pow₀ hd₂
      omega
    have h2 : 2 ≤ Nat.sqrt (8 * d₂ ^ 3) := Nat.le_sqrt.mpr h4
    omega
  have hS_sq_gt : 8 * d₂ ^ 3 < S ^ 2 := by
    dsimp only [S]; rw [sq]; exact Nat.lt_succ_sqrt (8 * d₂ ^ 3)
  have h4d2_le_2S : 4 * d₂ ≤ 2 * S := by
    by_cases h1 : d₂ = 1
    · subst h1; omega
    · have h2 : 2 ≤ d₂ := by omega
      have hsq : (4 * d₂) ^ 2 ≤ 8 * d₂ ^ 3 := by
        have h16 : 16 * d₂ ^ 2 ≤ 8 * d₂ ^ 2 * d₂ := by nlinarith
        nlinarith
      have hlt : (4 * d₂) ^ 2 < S ^ 2 := lt_of_le_of_lt hsq hS_sq_gt
      have hle := le_of_sq_lt_sq hlt
      omega
  set 𝔭 := Ideal.span ({F} : Set (MvPolynomial (Fin 4) (Polynomial ℂ)))
  let h𝔭 : AdmissiblePrime 𝔭 := admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0
  let hdim_p : HasDim h𝔭 2 := hasDim_two_span_irreducible hF_irr hd₂ hF_hom hX0
  obtain ⟨hd_p_le, ht_p_le, hord_F⟩ := hypersurface_chow_bridge hF_irr hd₂ hF_hom hX0
  let deltaPoly : MvPolynomial (Fin 4) (Polynomial ℂ) :=
    MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2
  -- Case 0: `Dtilde F ∈ 𝔭`, so `𝔭` is `Dtilde`-invariant and contains `deltaPoly`!
  by_cases hDF_mem : Dtilde F ∈ 𝔭
  · have hinv : ∀ H ∈ 𝔭, Dtilde H ∈ 𝔭 := fun H hH => by
      obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp hH
      rw [Dtilde.leibniz, smul_eq_mul, smul_eq_mul]
      exact 𝔭.add_mem (𝔭.mul_mem_left F (𝔭.mul_mem_left G (Ideal.subset_span rfl) |> fun _ => by
        exact Ideal.subset_span rfl) |> fun _ => by
        exact 𝔭.mul_mem_right (Dtilde G) (Ideal.subset_span rfl))
        (𝔭.mul_mem_left G hDF_mem)
    have h𝔭_ne : 𝔭 ≠ ⊥ := fun hbot => hF_irr.ne_zero (by
      have h1 : F ∈ (⊥ : Ideal _) := hbot ▸ Ideal.subset_span rfl
      exact Ideal.mem_bot.mp h1)
    have hΔ : deltaPoly ∈ 𝔭 :=
      Dtilde_invariant_homog_prime_contains_delta 𝔭 h𝔭.isPrime h𝔭.isHomog h𝔭_ne hinv
        h𝔭.X0_not_mem h𝔭.comap_C
    have hchow_le := chowOrd_le_of_mem_delta h𝔭 hdim_p (by omega) hΔ
    have hd2_le_sq : d₂ ≤ d₂ ^ 2 := by nlinarith
    have h1 : (evalPQR4 F).order.toNat ≤ 4 * t₂ + d₂ := by omega
    have h2 : 4 * t₂ + d₂ ≤ 4 * (t₂ + 1) * d₂ ^ 2 := by nlinarith
    have h3 : 4 * (t₂ + 1) * d₂ ^ 2 ≤ 123 * (t₂ + 1) * S * d₂ ^ 2 := by nlinarith
    exact h1.trans (h2.trans h3)
  -- Case 1: `Q₂ := Dtilde F ∉ 𝔭`! Descend from `m = 2` to `m = 1`!
  set Q₂ := Dtilde F
  have hQ₂_hom : Q₂.IsHomogeneous (d₂ + 1) := Dtilde_isHomogeneous hF_hom
  have hQ₂_z : polyZDeg Q₂ ≤ t₂ := polyZDeg_Dtilde_le F
  have hord_FQ2 : (evalPQR4 F).order ≤ (evalPQR4 Q₂).order := by
    simpa [Q₂] using evalPQR4_order_le_Dtilde_iterate F 1
  obtain ⟨a, H_lead, n₁, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq,
      hbez1, hzdeg1, hchow1⟩ :=
    chowOrd_descent_indep h𝔭 hdim_p (by omega) (by omega) hQ₂_hom hDF_mem (by omega) hF_hom
      (Ideal.subset_span rfl) hF_irr.ne_zero hord_FQ2
  have hsum_d1 : ∑ j : Fin n₁, e j * chowDeg (h𝔮 j) (hdim_q j) ≤ 2 * d₂ ^ 2 := by
    have h1 : chowDeg h𝔭 hdim_p * (d₂ + 1) ≤ d₂ * (d₂ + 1) := Nat.mul_le_mul_right _ hd_p_le
    have h2 : d₂ * (d₂ + 1) ≤ 2 * d₂ ^ 2 := by nlinarith
    exact hbez1.trans (h1.trans h2)
  have hsum_t1 : a.natDegree + polyZDeg H_lead +
      ∑ j : Fin n₁, e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤ 3 * t₂ * d₂ := by
    have h1 : (d₂ + 1) * polyZDeg (chowForm h𝔭 hdim_p) ≤ (d₂ + 1) * t₂ :=
      Nat.mul_le_mul_left _ ht_p_le
    have h2 : chowDeg h𝔭 hdim_p * polyZDeg Q₂ ≤ d₂ * t₂ :=
      Nat.mul_le_mul hd_p_le hQ₂_z
    have h3 : (d₂ + 1) * t₂ + d₂ * t₂ ≤ 3 * t₂ * d₂ := by nlinarith
    exact hzdeg1.trans (by omega)
  have hfact1 := chowForm_dvd_and_exp_of_factorization ha0 hH0 hHindep h𝔮 hdim_q hq_inj e
  -- For every `j : Fin n₁` with `Δ̃ ∉ 𝔮 j`, construct `(Q₁, G₁)` avoiding `𝔮 j` with `deg Q₁ ≤ 4 d₂`, `polyZDeg Q₁ ≤ 3 t₂`!
  have hex_Q1 : ∀ j : Fin n₁, deltaPoly ∉ 𝔮 j →
      ∃ (D₁ dG₁ : ℕ) (Q₁ G₁ : MvPolynomial (Fin 4) (Polynomial ℂ)),
        1 ≤ D₁ ∧ D₁ ≤ 4 * d₂ ∧ dG₁ ≤ D₁ ∧
        Q₁.IsHomogeneous D₁ ∧ G₁.IsHomogeneous dG₁ ∧
        polyZDeg Q₁ ≤ 3 * t₂ ∧ Q₁ ∉ 𝔮 j ∧ G₁ ∈ 𝔮 j ∧ G₁ ≠ 0 ∧
        (evalPQR4 G₁).order ≤ (evalPQR4 Q₁).order := by
    intro j hΔj
    have hej_pos : 1 ≤ e j := (hq_prop j).2.2
    have hdj_term : e j * chowDeg (h𝔮 j) (hdim_q j) ≤ 2 * d₂ ^ 2 :=
      (Finset.single_le_sum (f := fun k => e k * chowDeg (h𝔮 k) (hdim_q k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum_d1
    have htj_term : e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤ 3 * t₂ * d₂ := by
      have h1 := Finset.single_le_sum (f := fun k => e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hqj_ne : 𝔮 j ≠ ⊥ := fun hbot => hF_irr.ne_zero (by
      have h1 : F ∈ (⊥ : Ideal _) := hbot ▸ (hq_prop j).1 (Ideal.subset_span rfl)
      exact Ideal.mem_bot.mp h1)
    by_cases hsmall : e j ^ 2 ≤ 2 * d₂ ^ 2
    · -- Case 1: `e j ≤ 2 d₂`, use `dlength_not_mem_prime` on `{F, Q₂}` at `𝔮 j`!
      have hej_le : e j ≤ 2 * d₂ :=
        le_of_sq_le_sq (hsmall.trans (by
          have : (2 * d₂) ^ 2 = 4 * d₂ ^ 2 := by ring
          omega))
      have : (affPrime (𝔮 j)).IsPrime := affPrime_isPrime (h𝔮 j)
      let g2 : Fin 2 → MvPolynomial (Fin 4) (Polynomial ℂ) := ![F, Q₂]
      have hspan2 : Ideal.span ((fun i => dehomogR (Polynomial ℂ) (g2 i)) '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) =
          Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂} := by
        congr 1; ext y
        simp only [Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hrad_j := radical_pair_eq_maximalIdeal_dim1 h𝔭 hdim_p (h𝔮 j) (hdim_q j) (hq_prop j).1
        hF_hom rfl hQ₂_hom hDF_mem (hq_prop j).2.1
      have hlen_j : Module.length (Localization.AtPrime (affPrime (𝔮 j)))
          (Localization.AtPrime (affPrime (𝔮 j)) ⧸
            Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (Localization.AtPrime (affPrime (𝔮 j))))
              (Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂})) ≤ (e j : ENat) := by
        have hpair : affPrime 𝔭 ⊔ Ideal.span {dehomogR (Polynomial ℂ) Q₂} =
            Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂} := by
          rw [affPrime_span_singleton, ← Ideal.span_union, Set.singleton_union]
        rw [← hpair]
        exact length_quot_le_resultant_exp h𝔭 (h𝔮 j) (hq_prop j).1 hdim_p (hdim_q j) hQ₂_hom hDF_mem
          (hR_eq.symm ▸ hfact1.2 j)
      obtain ⟨i, _, r, hr_le, hnot_in⟩ := dlength_not_mem_prime (h𝔮 j) hqj_ne hΔj Finset.univ g2
        (fun i _ => by fin_cases i; exact (hq_prop j).1 (Ideal.subset_span rfl); exact (hq_prop j).2.1)
        (by rw [hspan2]; exact hrad_j) (by rw [hspan2]; exact hlen_j)
      fin_cases i
      · refine ⟨d₂ + r, d₂, (Dtilde^[r]) F, F, by omega, by omega, by omega,
          Dtilde_iterate_isHomogeneous hF_hom r, hF_hom,
          (polyZDeg_Dtilde_iterate_le F r).trans (by omega), hnot_in,
          (hq_prop j).1 (Ideal.subset_span rfl), hF_irr.ne_zero,
          evalPQR4_order_le_Dtilde_iterate F r⟩
      · have hQ₂_ne : Q₂ ≠ 0 := fun h0 => hDF_mem (h0 ▸ 𝔭.zero_mem)
        refine ⟨d₂ + 1 + r, d₂ + 1, (Dtilde^[r]) Q₂, Q₂, by omega, by omega, by omega,
          Dtilde_iterate_isHomogeneous hQ₂_hom r, hQ₂_hom,
          (polyZDeg_Dtilde_iterate_le Q₂ r).trans (by omega), hnot_in,
          (hq_prop j).2.1, hQ₂_ne, evalPQR4_order_le_Dtilde_iterate Q₂ r⟩
    · -- Case 2: `2 * d₂ ^ 2 < e j ^ 2`, so `2 * d₁(j) + 1 ≤ 4 * d₂` and `t₁(j) ≤ 3 * t₂`!
      have hbig : 2 * d₂ ^ 2 < e j ^ 2 := Nat.lt_of_not_ge hsmall
      have hd1_bound : 2 * chowDeg (h𝔮 j) (hdim_q j) + 1 ≤ 4 * d₂ := by
        have hmul_sq : (2 * d₂ ^ 2) * chowDeg (h𝔮 j) (hdim_q j) ^ 2 <
            (2 * d₂ ^ 2) * (2 * d₂ ^ 2) := by
          have h1 : (2 * d₂ ^ 2) * chowDeg (h𝔮 j) (hdim_q j) ^ 2 <
              e j ^ 2 * chowDeg (h𝔮 j) (hdim_q j) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hbig (pow_pos (chowDeg_pos (h𝔮 j) (hdim_q j)) 2)
          have h2 : e j ^ 2 * chowDeg (h𝔮 j) (hdim_q j) ^ 2 = (e j * chowDeg (h𝔮 j) (hdim_q j)) ^ 2 := by ring
          have h3 : (e j * chowDeg (h𝔮 j) (hdim_q j)) ^ 2 ≤ (2 * d₂ ^ 2) ^ 2 :=
            Nat.pow_le_pow_left hdj_term 2
          rw [h2] at h1
          exact (lt_of_lt_of_le h1 h3).trans_eq (by ring)
        have hd1_sq : chowDeg (h𝔮 j) (hdim_q j) ^ 2 < 2 * d₂ ^ 2 :=
          lt_of_mul_lt_mul_left hmul_sq (Nat.zero_le _)
        have hd1_lt : chowDeg (h𝔮 j) (hdim_q j) < 2 * d₂ := by
          by_contra hge
          have hsq : (2 * d₂) ^ 2 ≤ chowDeg (h𝔮 j) (hdim_q j) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h4 : (2 * d₂) ^ 2 = 4 * d₂ ^ 2 := by ring
          omega
        omega
      have ht1_bound : polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤ 3 * t₂ := by
        have hd2_lt_e : d₂ ≤ e j := le_of_sq_lt_sq (by
          have hpos : 0 < d₂ ^ 2 := pow_pos (by omega) 2
          omega)
        have hmul : e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤ e j * (3 * t₂) := by
          calc e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j))
              ≤ 3 * t₂ * d₂ := htj_term
            _ ≤ 3 * t₂ * e j := Nat.mul_le_mul_left _ hd2_lt_e
            _ = e j * (3 * t₂) := mul_comm _ _
        exact Nat.le_of_mul_le_mul_left hmul hej_pos
      have hnotinv : ¬ ∀ H ∈ 𝔮 j, Dtilde H ∈ 𝔮 j := fun hinv =>
        hΔj (Dtilde_invariant_homog_prime_contains_delta (𝔮 j) (h𝔮 j).isPrime (h𝔮 j).isHomog
          hqj_ne hinv (h𝔮 j).X0_not_mem (h𝔮 j).comap_C)
      obtain ⟨G₁, hG₁_mem, hG₁_ne, hG₁_hom, hG₁_z, hDG₁_not⟩ :=
        exists_chowGen_Dtilde_not_mem (h𝔮 j) (hdim_q j) hnotinv
      have hG₁_hom' : G₁.IsHomogeneous (2 * chowDeg (h𝔮 j) (hdim_q j)) := hG₁_hom
      refine ⟨2 * chowDeg (h𝔮 j) (hdim_q j) + 1, 2 * chowDeg (h𝔮 j) (hdim_q j),
        Dtilde G₁, G₁, by omega, hd1_bound, by omega, Dtilde_isHomogeneous hG₁_hom', hG₁_hom',
        (polyZDeg_Dtilde_le G₁).trans (hG₁_z.trans ht1_bound), hDG₁_not, hG₁_mem, hG₁_ne,
        by simpa using evalPQR4_order_le_Dtilde_iterate G₁ 1⟩
  -- Unified bound for ANY dim-0 admissible prime `𝔯` with `𝔭 ≤ 𝔯` and `Q₂ ∈ 𝔯` and `∃ j₀, 𝔮 j₀ ≤ 𝔯`!
  let K₁ := 4 * d₂ + 2 * S + 1
  have hdim0_bound : ∀ (𝔯 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
      (h𝔯 : AdmissiblePrime 𝔯) (hdim_r : HasDim h𝔯 0),
      𝔭 ≤ 𝔯 → Q₂ ∈ 𝔯 → (∃ j₀ : Fin n₁, 𝔮 j₀ ≤ 𝔯) →
      chowOrd h𝔯 hdim_r ≤ K₁ * polyZDeg (chowForm h𝔯 hdim_r) + (3 * t₂ + 1) * chowDeg h𝔯 hdim_r := by
    intro 𝔯 h𝔯 hdim_r hpr hQ₂_r ⟨j₀, hj₀_le⟩
    by_cases hΔr : deltaPoly ∈ 𝔯
    · have h1 := chowOrd_le_of_mem_delta h𝔯 hdim_r (by omega) hΔr
      have h3_le : 3 ≤ K₁ := by dsimp only [K₁]; omega
      exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h3_le)
        (Nat.le_mul_of_pos_left _ (by omega)))
    · by_cases hex_out : ∃ j' : Fin n₁, ∃ hj' : 𝔮 j' ≤ 𝔯,
          let hΔj' : deltaPoly ∉ 𝔮 j' := fun h => hΔr (hj' h)
          let Q₁' := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_Q1 j' hΔj')))
          Q₁' ∉ 𝔯
      · obtain ⟨j', hj'_le, hQ₁'_not⟩ := hex_out
        have hΔj' : deltaPoly ∉ 𝔮 j' := fun h => hΔr (hj'_le h)
        set D₁' := Classical.choose (hex_Q1 j' hΔj')
        set dG₁' := Classical.choose (Classical.choose_spec (hex_Q1 j' hΔj'))
        set Q₁' := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_Q1 j' hΔj')))
        set G₁' := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_Q1 j' hΔj'))))
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_Q1 j' hΔj'))))
        have h1 := chowOrd_dim0_le h𝔯 hdim_r hspec.1 hspec.2.2.2.1 hQ₁'_not hspec.2.2.1
          hspec.2.2.2.2.1 (hj'_le hspec.2.2.2.2.2.2.2.1) hspec.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.2
        have h2 : D₁' ≤ K₁ := by dsimp only [K₁]; have := hspec.2.1; omega
        have h3 : polyZDeg Q₁' ≤ 3 * t₂ + 1 := hspec.2.2.2.2.2.1.trans (Nat.le_succ _)
        exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h2)
          (by rw [mul_comm (chowDeg h𝔯 hdim_r)]; exact Nat.mul_le_mul_right _ h3))
      · -- Every `Q₁' j'` (`𝔮 j' ≤ 𝔯`) lies in `𝔯`: form linear combination `Q_r` avoiding all `𝔮 j' ≤ 𝔯`!
        push Not at hex_out
        let ι_r := { j' : Fin n₁ // 𝔮 j' ≤ 𝔯 }
        let D_fn : ι_r → ℕ := fun x => Classical.choose (hex_Q1 x.1 (fun h => hΔr (x.2 h)))
        let Q_fn : ι_r → MvPolynomial (Fin 4) (Polynomial ℂ) := fun x =>
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_Q1 x.1 (fun h => hΔr (x.2 h)))))
        obtain ⟨Q_r, hQr_hom, hQr_z, hQr_mem, hQr_not⟩ :=
          exists_linear_comb_not_mem_primes 𝔯 (fun x : ι_r => 𝔮 x.1) (fun x => h𝔮 x.1)
            D_fn Q_fn (4 * d₂) (3 * t₂)
            (fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (hex_Q1 x.1 (fun h => hΔr (x.2 h))))))).2.1)
            (fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (hex_Q1 x.1 (fun h => hΔr (x.2 h))))))).2.2.2.1)
            (fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (hex_Q1 x.1 (fun h => hΔr (x.2 h))))))).2.2.2.2.2.1)
            (fun x => Classical.not_not.mp (hex_out x.1 x.2))
            (fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (hex_Q1 x.1 (fun h => hΔr (x.2 h))))))).2.2.2.2.2.2.1)
        have hQr_not' : ∀ j' : Fin n₁, 𝔮 j' ≤ 𝔯 → Q_r ∉ 𝔮 j' := fun j' hj' => hQr_not ⟨j', hj'⟩
        have : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
        obtain ⟨ℓ₀, hℓ₀_eq, hℓ₀_bez⟩ := length_dim0_triple_le h𝔭 hdim_p h𝔯 hdim_r hpr
          hF_irr.ne_zero hF_hom rfl hQ₂_hom hDF_mem hQ₂_r h𝔮 hdim_q ha0 hH0 hHindep hq_inj hq_prop hR_eq
          hQr_hom hQr_mem hQr_not'
        have hℓd_le : ℓ₀ * chowDeg h𝔯 hdim_r ≤ 8 * d₂ ^ 3 :=
          hℓ₀_bez.trans (by calc _ ≤ (2 * d₂ ^ 2) * (4 * d₂) := Nat.mul_le_mul_right _ hsum_d1
            _ = 8 * d₂ ^ 3 := by ring)
        by_cases hle : ℓ₀ ≤ chowDeg h𝔯 hdim_r
        · -- Subcase `ℓ₀ ≤ d₀`, so `ℓ₀ < S`: apply `dlength_not_mem_prime` on `{F, Q₂, Q_r}` at `𝔯`!
          have hℓ_lt_S : ℓ₀ ≤ S :=
            le_of_sq_lt_sq (lt_of_le_of_lt (by rw [sq]; exact (Nat.mul_le_mul_left ℓ₀ hle).trans hℓd_le) hS_sq_gt)
          let g3 : Fin 3 → MvPolynomial (Fin 4) (Polynomial ℂ) := ![F, Q₂, Q_r]
          let A_r := Localization.AtPrime (affPrime 𝔯)
          let I_r : Ideal A_r := Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) A_r)
            (Ideal.span {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂})
          let q_r : A_r := algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) A_r (dehomogR (Polynomial ℂ) Q_r)
          have hJ3_eq : Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) A_r)
              (Ideal.span ((fun i => dehomogR (Polynomial ℂ) (g3 i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)))) =
              I_r ⊔ Ideal.span {q_r} := by
            have hset : (fun i => dehomogR (Polynomial ℂ) (g3 i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
                {dehomogR (Polynomial ℂ) F, dehomogR (Polynomial ℂ) Q₂} ∪ {dehomogR (Polynomial ℂ) Q_r} := by
              ext y
              simp only [Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and, Set.mem_union,
                Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨i, rfl⟩; fin_cases i
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr rfl
              · rintro ((rfl | rfl) | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
            rw [hset, Ideal.span_union, Ideal.map_sup]
            congr 1
            rw [Ideal.map_span, Set.image_singleton]
          have hJ3_le_max : I_r ⊔ Ideal.span {q_r} ≤ IsLocalRing.maximalIdeal A_r := by
            rw [← hJ3_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
            refine Ideal.map_mono (Ideal.span_le.mpr ?_)
            rintro _ ⟨i, _, rfl⟩
            refine Ideal.mem_map_of_mem _ ?_
            fin_cases i
            · exact hpr (Ideal.subset_span rfl)
            · exact hQ₂_r
            · exact hQr_mem
          have hrad_r : (I_r ⊔ Ideal.span {q_r}).radical = IsLocalRing.maximalIdeal A_r :=
            radical_eq_maximalIdeal_of_length_ne_top hJ3_le_max (by rw [hℓ₀_eq]; exact ENat.natCast_ne_top ℓ₀)
          have h𝔯_ne : 𝔯 ≠ ⊥ := fun hbot => hF_irr.ne_zero (by
            have h1 : F ∈ (⊥ : Ideal _) := hbot ▸ hpr (Ideal.subset_span rfl)
            exact Ideal.mem_bot.mp h1)
          obtain ⟨i, _, k, hk_le, hnot_in⟩ := dlength_not_mem_prime h𝔯 h𝔯_ne hΔr Finset.univ g3
            (fun i _ => by fin_cases i; exact hpr (Ideal.subset_span rfl); exact hQ₂_r; exact hQr_mem)
            (by rw [hJ3_eq]; exact hrad_r) (by rw [hJ3_eq, hℓ₀_eq])
          fin_cases i
          · have h1 := chowOrd_dim0_le h𝔯 hdim_r (by omega)
              (Dtilde_iterate_isHomogeneous hF_hom k) hnot_in (by omega) hF_hom
              (hpr (Ideal.subset_span rfl)) hF_irr.ne_zero (evalPQR4_order_le_Dtilde_iterate F k)
            have hD_le : d₂ + k ≤ K₁ := by dsimp only [K₁]; omega
            have hz_le : polyZDeg ((Dtilde^[k]) F) ≤ 3 * t₂ + 1 :=
              (polyZDeg_Dtilde_iterate_le F k).trans (by omega)
            exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hD_le)
              (by rw [mul_comm (chowDeg h𝔯 hdim_r)]; exact Nat.mul_le_mul_right _ hz_le))
          · have hQ₂_ne : Q₂ ≠ 0 := fun h0 => hDF_mem (h0 ▸ 𝔭.zero_mem)
            have h1 := chowOrd_dim0_le h𝔯 hdim_r (by omega)
              (Dtilde_iterate_isHomogeneous hQ₂_hom k) hnot_in (by omega) hQ₂_hom
              hQ₂_r hQ₂_ne (evalPQR4_order_le_Dtilde_iterate Q₂ k)
            have hD_le : d₂ + 1 + k ≤ K₁ := by dsimp only [K₁]; omega
            have hz_le : polyZDeg ((Dtilde^[k]) Q₂) ≤ 3 * t₂ + 1 :=
              (polyZDeg_Dtilde_iterate_le Q₂ k).trans (by omega)
            exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hD_le)
              (by rw [mul_comm (chowDeg h𝔯 hdim_r)]; exact Nat.mul_le_mul_right _ hz_le))
          · have hQr_ne : Q_r ≠ 0 := fun h0 => hQr_not' j₀ hj₀_le (h0 ▸ (𝔮 j₀).zero_mem)
            have h1 := chowOrd_dim0_le h𝔯 hdim_r (by omega)
              (Dtilde_iterate_isHomogeneous hQr_hom k) hnot_in (by omega) hQr_hom
              hQr_mem hQr_ne (evalPQR4_order_le_Dtilde_iterate Q_r k)
            have hD_le : 4 * d₂ + k ≤ K₁ := by dsimp only [K₁]; omega
            have hz_le : polyZDeg ((Dtilde^[k]) Q_r) ≤ 3 * t₂ + 1 :=
              (polyZDeg_Dtilde_iterate_le Q_r k).trans (by omega)
            exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hD_le)
              (by rw [mul_comm (chowDeg h𝔯 hdim_r)]; exact Nat.mul_le_mul_right _ hz_le))
        · -- Subcase `d₀ < ℓ₀`, so `d₀ ≤ S`: apply `exists_chowGen_Dtilde_not_mem` at `m = 0`!
          have hd0_le_S : chowDeg h𝔯 hdim_r ≤ S :=
            le_of_sq_lt_sq (lt_of_le_of_lt
              (by rw [sq]; exact (Nat.mul_le_mul_right _ (by omega : chowDeg h𝔯 hdim_r ≤ ℓ₀)).trans hℓd_le)
              hS_sq_gt)
          have h𝔯_ne : 𝔯 ≠ ⊥ := fun hbot => hF_irr.ne_zero (by
            have h1 : F ∈ (⊥ : Ideal _) := hbot ▸ hpr (Ideal.subset_span rfl)
            exact Ideal.mem_bot.mp h1)
          have hnotinv_r : ¬ ∀ H ∈ 𝔯, Dtilde H ∈ 𝔯 := fun hinv =>
            hΔr (Dtilde_invariant_homog_prime_contains_delta 𝔯 h𝔯.isPrime h𝔯.isHomog
              h𝔯_ne hinv h𝔯.X0_not_mem h𝔯.comap_C)
          obtain ⟨G₀, hG₀_mem, hG₀_ne, hG₀_hom, hG₀_z, hDG₀_not⟩ :=
            exists_chowGen_Dtilde_not_mem h𝔯 hdim_r hnotinv_r
          have hG₀_hom' : G₀.IsHomogeneous (chowDeg h𝔯 hdim_r) := by simpa using hG₀_hom
          have h1 := chowOrd_dim0_le h𝔯 hdim_r (by omega) (Dtilde_isHomogeneous hG₀_hom') hDG₀_not
            (by omega) hG₀_hom' hG₀_mem hG₀_ne (by simpa using evalPQR4_order_le_Dtilde_iterate G₀ 1)
          have hDG₀_z : polyZDeg (Dtilde G₀) ≤ polyZDeg (chowForm h𝔯 hdim_r) :=
            (polyZDeg_Dtilde_le G₀).trans hG₀_z
          have hcomb : (chowDeg h𝔯 hdim_r + 1) * polyZDeg (chowForm h𝔯 hdim_r) +
              chowDeg h𝔯 hdim_r * polyZDeg (Dtilde G₀) ≤
              (2 * chowDeg h𝔯 hdim_r + 1) * polyZDeg (chowForm h𝔯 hdim_r) := by
            have hmul : chowDeg h𝔯 hdim_r * polyZDeg (Dtilde G₀) ≤
                chowDeg h𝔯 hdim_r * polyZDeg (chowForm h𝔯 hdim_r) :=
              Nat.mul_le_mul_left _ hDG₀_z
            nlinarith
          have h2S : 2 * chowDeg h𝔯 hdim_r + 1 ≤ K₁ := by dsimp only [K₁]; omega
          exact (h1.trans hcomb).trans ((Nat.mul_le_mul_right _ h2S).trans (Nat.le_add_right _ _))
  -- Now bound `chowOrd (h𝔮 j) (hdim_q j)` for EVERY `j : Fin n₁`!
  have hdim1_bound : ∀ j : Fin n₁,
      chowOrd (h𝔮 j) (hdim_q j) ≤
        K₁ * (4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) + 3 * t₂ * chowDeg (h𝔮 j) (hdim_q j)) +
        (3 * t₂ + 1) * (4 * d₂ * chowDeg (h𝔮 j) (hdim_q j)) := by
    intro j
    by_cases hΔj : deltaPoly ∈ 𝔮 j
    · have h1 := chowOrd_le_of_mem_delta (h𝔮 j) (hdim_q j) (by omega) hΔj
      have hK1_ge : 1 ≤ K₁ := by dsimp only [K₁]; omega
      have h3_le : 3 ≤ K₁ * (4 * d₂) := by
        have h4 : 4 ≤ 4 * d₂ := by omega
        calc 3 ≤ 1 * 4 := by norm_num
          _ ≤ K₁ * (4 * d₂) := Nat.mul_le_mul hK1_ge h4
      have ht_le : 3 * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤
          K₁ * (4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) + 3 * t₂ * chowDeg (h𝔮 j) (hdim_q j)) := by
        calc 3 * polyZDeg (chowForm (h𝔮 j) (hdim_q j))
            ≤ K₁ * (4 * d₂) * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) := Nat.mul_le_mul_right _ h3_le
          _ = K₁ * (4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j))) := by ring
          _ ≤ K₁ * (4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) + 3 * t₂ * chowDeg (h𝔮 j) (hdim_q j)) :=
                Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hd_le : chowDeg (h𝔮 j) (hdim_q j) ≤ (3 * t₂ + 1) * (4 * d₂ * chowDeg (h𝔮 j) (hdim_q j)) := by
        have hpos : 1 ≤ (3 * t₂ + 1) * (4 * d₂) := Nat.mul_pos (by omega) (by omega)
        calc chowDeg (h𝔮 j) (hdim_q j)
            ≤ (3 * t₂ + 1) * (4 * d₂) * chowDeg (h𝔮 j) (hdim_q j) := Nat.le_mul_of_pos_left _ hpos
          _ = (3 * t₂ + 1) * (4 * d₂ * chowDeg (h𝔮 j) (hdim_q j)) := by ring
      exact h1.trans (Nat.add_le_add ht_le hd_le)
    · obtain ⟨D₁, dG₁, Q₁, G₁, hD1_pos, hD1_le, hdG1_le, hQ1_hom, hG1_hom, hQ1_z,
          hQ1_not, hG1_mem, hG1_ne, hord1⟩ := hex_Q1 j hΔj
      obtain ⟨aj, Hj, n0, 𝔯_j, h𝔯_j, hdim_r_j, cj, _, _, _, hr_prop, _, hbez0, hzdeg0, hchow0⟩ :=
        chowOrd_descent (h𝔮 j) (hdim_q j) (by omega) hD1_pos hQ1_hom hQ1_not hdG1_le
          hG1_hom hG1_mem hG1_ne hord1
      have hK1_ge1 : 1 ≤ K₁ := by dsimp only [K₁]; omega
      have hstep1 : chowOrd (h𝔮 j) (hdim_q j) ≤
          K₁ * (aj.natDegree + polyZDeg Hj + ∑ l : Fin n0, cj l * polyZDeg (chowForm (h𝔯_j l) (hdim_r_j l))) +
          (3 * t₂ + 1) * (∑ l : Fin n0, cj l * chowDeg (h𝔯_j l) (hdim_r_j l)) := by
        have hsum_r : ∑ l : Fin n0, cj l * chowOrd (h𝔯_j l) (hdim_r_j l) ≤
            K₁ * (∑ l : Fin n0, cj l * polyZDeg (chowForm (h𝔯_j l) (hdim_r_j l))) +
            (3 * t₂ + 1) * (∑ l : Fin n0, cj l * chowDeg (h𝔯_j l) (hdim_r_j l)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun l _ => ?_
          have hr_le := hdim0_bound (𝔯_j l) (h𝔯_j l) (hdim_r_j l) ((hq_prop j).1.trans (hr_prop l).1)
            ((hr_prop l).1 (hq_prop j).2.1) ⟨j, (hr_prop l).1⟩
          have hmul := Nat.mul_le_mul_left (cj l) hr_le
          linarith
        have hlead : aj.natDegree + polyZDeg Hj ≤ K₁ * (aj.natDegree + polyZDeg Hj) :=
          Nat.le_mul_of_pos_left _ hK1_ge1
        linarith
      have hbez0' : ∑ l : Fin n0, cj l * chowDeg (h𝔯_j l) (hdim_r_j l) ≤ 4 * d₂ * chowDeg (h𝔮 j) (hdim_q j) := by
        calc _ ≤ chowDeg (h𝔮 j) (hdim_q j) * D₁ := hbez0
          _ ≤ chowDeg (h𝔮 j) (hdim_q j) * (4 * d₂) := Nat.mul_le_mul_left _ hD1_le
          _ = 4 * d₂ * chowDeg (h𝔮 j) (hdim_q j) := by ring
      have hzdeg0' : aj.natDegree + polyZDeg Hj + ∑ l : Fin n0, cj l * polyZDeg (chowForm (h𝔯_j l) (hdim_r_j l)) ≤
          4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) + 3 * t₂ * chowDeg (h𝔮 j) (hdim_q j) := by
        have h1 : D₁ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) ≤ 4 * d₂ * polyZDeg (chowForm (h𝔮 j) (hdim_q j)) :=
          Nat.mul_le_mul_right _ hD1_le
        have h2 : chowDeg (h𝔮 j) (hdim_q j) * polyZDeg Q₁ ≤ 3 * t₂ * chowDeg (h𝔮 j) (hdim_q j) := by
          rw [mul_comm (3 * t₂)]; exact Nat.mul_le_mul_left _ hQ1_z
        omega
      exact hstep1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hzdeg0') (Nat.mul_le_mul_left _ hbez0'))
  -- Sum over `j : Fin n₁` and conclude!
  have hchow_p_le : chowOrd h𝔭 hdim_p ≤ 122 * (t₂ + 1) * S * d₂ ^ 2 := by
    have hsum_j : ∑ j : Fin n₁, e j * chowOrd (h𝔮 j) (hdim_q j) ≤
        4 * d₂ * K₁ * (∑ j : Fin n₁, e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j))) +
        (3 * t₂ * K₁ + (3 * t₂ + 1) * (4 * d₂)) * (∑ j : Fin n₁, e j * chowDeg (h𝔮 j) (hdim_q j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul := Nat.mul_le_mul_left (e j) (hdim1_bound j)
      linarith
    have hK1_le_5S : K₁ ≤ 5 * S := by dsimp only [K₁]; omega
    have h4d2K1_pos : 1 ≤ 4 * d₂ * K₁ := by dsimp only [K₁]; nlinarith
    have hlead1 : a.natDegree + polyZDeg H_lead ≤ 4 * d₂ * K₁ * (a.natDegree + polyZDeg H_lead) :=
      Nat.le_mul_of_pos_left _ h4d2K1_pos
    have hcomb1 : chowOrd h𝔭 hdim_p ≤
        4 * d₂ * K₁ * (a.natDegree + polyZDeg H_lead + ∑ j : Fin n₁, e j * polyZDeg (chowForm (h𝔮 j) (hdim_q j))) +
        (3 * t₂ * K₁ + (3 * t₂ + 1) * (4 * d₂)) * (∑ j : Fin n₁, e j * chowDeg (h𝔮 j) (hdim_q j)) := by
      linarith
    have hcomb2 : chowOrd h𝔭 hdim_p ≤
        4 * d₂ * K₁ * (3 * t₂ * d₂) + (3 * t₂ * K₁ + (3 * t₂ + 1) * (4 * d₂)) * (2 * d₂ ^ 2) :=
      hcomb1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hsum_t1) (Nat.mul_le_mul_left _ hsum_d1))
    have hd2_le_S : d₂ ≤ S := by omega
    have htermA : 4 * d₂ * K₁ * (3 * t₂ * d₂) ≤ 60 * t₂ * S * d₂ ^ 2 := by
      calc 4 * d₂ * K₁ * (3 * t₂ * d₂) = 12 * t₂ * K₁ * d₂ ^ 2 := by ring
        _ ≤ 12 * t₂ * (5 * S) * d₂ ^ 2 := by gcongr
        _ = 60 * t₂ * S * d₂ ^ 2 := by ring
    have htermB : 3 * t₂ * K₁ * (2 * d₂ ^ 2) ≤ 30 * t₂ * S * d₂ ^ 2 := by
      calc 3 * t₂ * K₁ * (2 * d₂ ^ 2) = 6 * t₂ * K₁ * d₂ ^ 2 := by ring
        _ ≤ 6 * t₂ * (5 * S) * d₂ ^ 2 := by gcongr
        _ = 30 * t₂ * S * d₂ ^ 2 := by ring
    have htermC : (3 * t₂ + 1) * (4 * d₂) * (2 * d₂ ^ 2) ≤ 32 * (t₂ + 1) * S * d₂ ^ 2 := by
      calc (3 * t₂ + 1) * (4 * d₂) * (2 * d₂ ^ 2)
          = (24 * t₂ + 8) * d₂ * d₂ ^ 2 := by ring
        _ ≤ (24 * t₂ + 8) * S * d₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd2_le_S)
        _ ≤ (32 * t₂ + 32) * S * d₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = 32 * (t₂ + 1) * S * d₂ ^ 2 := by ring
    have hexpand : (3 * t₂ * K₁ + (3 * t₂ + 1) * (4 * d₂)) * (2 * d₂ ^ 2) =
        3 * t₂ * K₁ * (2 * d₂ ^ 2) + (3 * t₂ + 1) * (4 * d₂) * (2 * d₂ ^ 2) := by ring
    rw [hexpand] at hcomb2
    have hsum_all : 60 * t₂ * S * d₂ ^ 2 + (30 * t₂ * S * d₂ ^ 2 + 32 * (t₂ + 1) * S * d₂ ^ 2) ≤
        122 * (t₂ + 1) * S * d₂ ^ 2 := by
      calc 60 * t₂ * S * d₂ ^ 2 + (30 * t₂ * S * d₂ ^ 2 + 32 * (t₂ + 1) * S * d₂ ^ 2)
          = (122 * t₂ + 32) * S * d₂ ^ 2 := by ring
        _ ≤ (122 * t₂ + 122) * S * d₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = 122 * (t₂ + 1) * S * d₂ ^ 2 := by ring
    exact hcomb2.trans ((Nat.add_le_add htermA (Nat.add_le_add htermB htermC)).trans hsum_all)
  have ht2_le : t₂ ≤ (t₂ + 1) * S * d₂ ^ 2 := by
    have hSd : 1 ≤ S * d₂ ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    calc t₂ ≤ t₂ + 1 := Nat.le_succ t₂
      _ ≤ (t₂ + 1) * (S * d₂ ^ 2) := Nat.le_mul_of_pos_right _ hSd
      _ = (t₂ + 1) * S * d₂ ^ 2 := by ring
  calc (evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim_p + t₂ := hord_F
    _ ≤ 122 * (t₂ + 1) * S * d₂ ^ 2 + (t₂ + 1) * S * d₂ ^ 2 := Nat.add_le_add hchow_p_le ht2_le
    _ = 123 * (t₂ + 1) * S * d₂ ^ 2 := by ring

end IrreducibleZeroEstimate

section GeneralZeroEstimate

/-- For a nonzero homogeneous polynomial `F` of degree `0`, `(evalPQR4 F).order.toNat ≤ polyZDeg F`. -/
private lemma evalPQR4_order_le_of_deg0
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF0 : F ≠ 0) (hF_hom : F.IsHomogeneous 0) :
    (evalPQR4 F).order.toNat ≤ polyZDeg F := by
  have hF_eq : F = MvPolynomial.C (F.coeff 0) := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right_iff.mpr fun h => (he h.symm).elim]
      by_contra hne
      have hw := hF_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have hzero : ∀ i : Fin 4, e i = 0 := fun i => by
        have hle := Finset.single_le_sum (f := fun k : Fin 4 => e k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact he (Finsupp.ext hzero)
  have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hF_eq, h, map_zero])
  rw [hF_eq, evalPQR4, MvPolynomial.eval₂Hom_C, polyZDeg_C]
  exact polyZToPS_order_le_natDegree hc0

/-- **Nesterenko's 1996 Zero Estimate (D-Lemma)**:
For any nonzero homogeneous `A ∈ ℂ[z][X₀, X₁, X₂, X₃]` of homogeneous degree `L₁ ≥ 1`
and `z`-degree `polyZDeg A ≤ L₀`:
`((evalPQR4 A).order.toNat) ^ 2 ≤ 610 ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 7`. -/
theorem nesterenko_zero_estimate
    {A : MvPolynomial (Fin 4) (Polynomial ℂ)} (hA0 : A ≠ 0)
    {L₀ L₁ : ℕ} (hL₁ : 1 ≤ L₁) (hA_hom : A.IsHomogeneous L₁) (hA_z : polyZDeg A ≤ L₀) :
    ((evalPQR4 A).order.toNat) ^ 2 ≤ 610 ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 7 := by
  classical
  set S_A := Nat.sqrt (8 * L₁ ^ 3) + 1
  have hSA_pos : 3 ≤ S_A := by
    have h4 : 2 * 2 ≤ 8 * L₁ ^ 3 := by
      have : 1 ≤ L₁ ^ 3 := one_le_pow₀ hL₁
      omega
    have h2 : 2 ≤ Nat.sqrt (8 * L₁ ^ 3) := Nat.le_sqrt.mpr h4
    omega
  have hSA_sq : S_A ^ 2 ≤ 24 * L₁ ^ 3 := by
    have hsq : Nat.sqrt (8 * L₁ ^ 3) ^ 2 ≤ 8 * L₁ ^ 3 := by
      rw [sq]; exact Nat.sqrt_le (8 * L₁ ^ 3)
    have h2 : 2 ≤ Nat.sqrt (8 * L₁ ^ 3) := by omega
    have hbound : S_A ^ 2 ≤ 3 * Nat.sqrt (8 * L₁ ^ 3) ^ 2 := by dsimp only [S_A]; nlinarith
    omega
  -- Prove linear bound `(evalPQR4 B).order.toNat ≤ 123 * S_A * (polyZDeg B * L₁ ^ 2 + dB * L₁)`
  -- for every nonzero homogeneous `B` of degree `dB ≤ L₁` by irreducible UFD induction!
  have hind : ∀ (B : MvPolynomial (Fin 4) (Polynomial ℂ)), B ≠ 0 →
      ∀ dB : ℕ, dB ≤ L₁ → B.IsHomogeneous dB →
        (evalPQR4 B).order.toNat ≤ 123 * S_A * (polyZDeg B * L₁ ^ 2 + dB * L₁) := by
    intro B
    refine WfDvdMonoid.induction_on_irreducible B (fun h0 => (h0 rfl).elim) (fun u hu _ dB _ _ => ?_)
      (fun H G hH0 hGirr ih _ dB hdB hGH_hom => ?_)
    · -- Unit `u`: `evalPQR4 u` is a unit in `PowerSeries ℂ`, so its order is `0`!
      have hu_ev : IsUnit (evalPQR4 u) := hu.map evalPQR4
      have hc0 : PowerSeries.constantCoeff (evalPQR4 u) ≠ 0 :=
        ((PowerSeries.isUnit_iff_constantCoeff).mp hu_ev).ne_zero
      have hord0 : (evalPQR4 u).order = 0 := by
        apply le_antisymm _ zero_le
        exact PowerSeries.order_le 0 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc0)
      rw [hord0]; simp
    · -- Product `G * H` with `G` irreducible and `H ≠ 0`
      have hGH0 : G * H ≠ 0 := mul_ne_zero hGirr.ne_zero hH0
      obtain ⟨dG, dH, hG_hom, hH_hom, hd_sum⟩ :=
        isWeightedHomogeneous_of_mul (w := fun _ : Fin 4 => (1 : ℕ)) hGH0 hGH_hom
      have hH_ev0 : evalPQR4 H ≠ 0 := evalPQR4_ne_zero_of_isHomogeneous hH_hom hH0
      have hG_ev0 : evalPQR4 G ≠ 0 := evalPQR4_ne_zero_of_isHomogeneous hG_hom hGirr.ne_zero
      have hord_mul : (evalPQR4 (G * H)).order.toNat =
          (evalPQR4 G).order.toNat + (evalPQR4 H).order.toNat := by
        rw [map_mul, PowerSeries.order_mul]
        have hH_nt : (evalPQR4 H).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hH_ev0
        have hG_nt : (evalPQR4 G).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hG_ev0
        rw [← ENat.natCast_toNat hG_nt, ← ENat.natCast_toNat hH_nt, ← Nat.cast_add,
          ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast]
      have hz_mul : polyZDeg (G * H) = polyZDeg G + polyZDeg H := polyZDeg_mul hGirr.ne_zero hH0
      have hIH := ih hH0 dH (by omega) hH_hom
      have hG_bound : (evalPQR4 G).order.toNat ≤ 123 * S_A * (polyZDeg G * L₁ ^ 2 + dG * L₁) := by
        by_cases hdG0 : dG = 0
        · subst hdG0
          have h1 := evalPQR4_order_le_of_deg0 hGirr.ne_zero hG_hom
          have hL1_sq : 1 ≤ L₁ ^ 2 := one_le_pow₀ hL₁
          rw [zero_mul, add_zero]
          calc (evalPQR4 G).order.toNat ≤ polyZDeg G := h1
            _ ≤ polyZDeg G * L₁ ^ 2 := Nat.le_mul_of_pos_right _ hL1_sq
            _ ≤ 123 * S_A * (polyZDeg G * L₁ ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
        · have hdG_pos : 1 ≤ dG := by omega
          by_cases hX0 : MvPolynomial.X 0 ∣ G
          · -- `X 0 ∣ G` and `G` is irreducible ⇒ `G = X 0 * u` for a unit `u` ⇒ `evalPQR4 G` is a unit ⇒ order = 0!
            rcases hX0 with ⟨u, hu⟩
            have hX0_nunit : ¬ IsUnit (MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) := by
              intro hu0
              obtain ⟨c, _, hc⟩ := mvPoly_eq_C_of_isUnit hu0
              have h1 := congr_arg (fun p : MvPolynomial (Fin 4) (Polynomial ℂ) =>
                p.coeff (Finsupp.single (0 : Fin 4) 1)) hc
              have hne0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single (0 : Fin 4) 1 :=
                Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
              rw [MvPolynomial.coeff_X, ite_eq_left rfl, MvPolynomial.coeff_C, ite_eq_right hne0] at h1
              exact one_ne_zero h1
            have hu_unit : IsUnit u := (hGirr.isUnit_or_isUnit hu).resolve_left hX0_nunit
            have hG_ev_unit : IsUnit (evalPQR4 G) := by
              rw [hu, map_mul, show evalPQR4 (MvPolynomial.X 0) = 1 from by simp [evalPQR4, gammaPQR], one_mul]
              exact hu_unit.map evalPQR4
            have hc0 : PowerSeries.constantCoeff (evalPQR4 G) ≠ 0 :=
              ((PowerSeries.isUnit_iff_constantCoeff).mp hG_ev_unit).ne_zero
            have hord0 : (evalPQR4 G).order = 0 :=
              le_antisymm (PowerSeries.order_le 0 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc0))
                zero_le
            rw [hord0]; simp
          · -- Genuine irreducible homogeneous factor `G` of degree `1 ≤ dG ≤ L₁`!
            have h1 := irred_zero_estimate hGirr hdG_pos hG_hom hX0
            have hS_le : Nat.sqrt (8 * dG ^ 3) + 1 ≤ S_A := by
              have hpow : 8 * dG ^ 3 ≤ 8 * L₁ ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)
              exact Nat.add_le_add_right (Nat.sqrt_le_sqrt hpow) 1
            have hdG_sq : dG ^ 2 ≤ L₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hdG_sq2 : dG ^ 2 ≤ dG * L₁ := by nlinarith
            have h2 : (polyZDeg G + 1) * dG ^ 2 ≤ polyZDeg G * L₁ ^ 2 + dG * L₁ := by nlinarith
            calc (evalPQR4 G).order.toNat
                ≤ 123 * (polyZDeg G + 1) * (Nat.sqrt (8 * dG ^ 3) + 1) * dG ^ 2 := h1
              _ = 123 * (Nat.sqrt (8 * dG ^ 3) + 1) * ((polyZDeg G + 1) * dG ^ 2) := by ring
              _ ≤ 123 * S_A * (polyZDeg G * L₁ ^ 2 + dG * L₁) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 123 hS_le) h2
      rw [hord_mul, hz_mul, ← hd_sum]
      linarith
  have hA_lin : (evalPQR4 A).order.toNat ≤ 123 * S_A * ((L₀ + 1) * L₁ ^ 2) := by
    have h1 := hind A hA0 L₁ le_rfl hA_hom
    have h2 : polyZDeg A * L₁ ^ 2 + L₁ * L₁ ≤ (L₀ + 1) * L₁ ^ 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hsq : ((evalPQR4 A).order.toNat) ^ 2 ≤ (123 * S_A * ((L₀ + 1) * L₁ ^ 2)) ^ 2 :=
    Nat.pow_le_pow_left hA_lin 2
  have hexp : (123 * S_A * ((L₀ + 1) * L₁ ^ 2)) ^ 2 = 123 ^ 2 * S_A ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 4 := by ring
  rw [hexp] at hsq
  calc ((evalPQR4 A).order.toNat) ^ 2
      ≤ 123 ^ 2 * S_A ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 4 := hsq
    _ ≤ 123 ^ 2 * (24 * L₁ ^ 3) * (L₀ + 1) ^ 2 * L₁ ^ 4 := by
          gcongr
    _ = (123 ^ 2 * 24) * (L₀ + 1) ^ 2 * L₁ ^ 7 := by ring
    _ ≤ 610 ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 7 := by
          have hconst : 123 ^ 2 * 24 ≤ 610 ^ 2 := by norm_num
          gcongr

/-- Corollary when `1 ≤ L₀`: `((evalPQR4 A).order.toNat) ^ 2 ≤ 1220 ^ 2 * L₀ ^ 2 * L₁ ^ 7`. -/
theorem nesterenko_zero_estimate_pos
    {A : MvPolynomial (Fin 4) (Polynomial ℂ)} (hA0 : A ≠ 0)
    {L₀ L₁ : ℕ} (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁)
    (hA_hom : A.IsHomogeneous L₁) (hA_z : polyZDeg A ≤ L₀) :
    ((evalPQR4 A).order.toNat) ^ 2 ≤ 1220 ^ 2 * L₀ ^ 2 * L₁ ^ 7 := by
  have h1 := nesterenko_zero_estimate hA0 hL₁ hA_hom hA_z
  have h2 : (L₀ + 1) ^ 2 ≤ 4 * L₀ ^ 2 := by nlinarith
  calc ((evalPQR4 A).order.toNat) ^ 2
      ≤ 610 ^ 2 * (L₀ + 1) ^ 2 * L₁ ^ 7 := h1
    _ ≤ 610 ^ 2 * (4 * L₀ ^ 2) * L₁ ^ 7 := by gcongr
    _ = 1220 ^ 2 * L₀ ^ 2 * L₁ ^ 7 := by ring

end GeneralZeroEstimate

end Nesterenko1996
