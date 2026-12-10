import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Points
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Param
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Cov

open MeasureTheory Polynomial
open scoped ENNReal

namespace ArakDeg

namespace PosAux

noncomputable section

/-- generic values for a countable field are almost everywhere -/
theorem ae_gen_countable {E : Type} [Field E] [Countable E] (σ : E →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0 := by
  have : Countable σ.fieldRange := by
    have : Function.Surjective (fun e : E => (⟨σ e, e, rfl⟩ : σ.fieldRange)) := by
      rintro ⟨x, e, rfl⟩; exact ⟨e, rfl⟩
    exact this.countable
  have hc := Algebraic.countable σ.fieldRange ℂ
  rw [ae_iff]
  apply measure_mono_null _ (hc.measure_zero volume)
  intro T hT
  simp only [not_forall] at hT
  obtain ⟨g, hg, hT⟩ := hT
  simp only [not_not] at hT
  refine ⟨g.map σ.rangeRestrictField, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hg
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hT using 1
    rw [Polynomial.eval_map]
    rfl

theorem gen_infinite {E : Type} [Field E] [Countable E] (σ : E →+* ℂ) :
    Set.Infinite {T : ℂ | ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0} := by
  intro hfin
  have h1 := ae_gen_countable σ
  have h2 : ∀ᵐ T : ℂ, T ∉ {T : ℂ | ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)
  obtain ⟨T, hT1, hT2⟩ := (h1.and h2).exists
  exact hT2 hT1

/-- the specialization `L = E(t) → ℂ`, `t ↦ T`, at a generic value -/
def rho {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K)
    (ht : Transcendental E t) (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0) :
    IntermediateField.adjoin E {t} →+* ℂ :=
  (RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T) (fun p hp => by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      have := hT p hp0
      rwa [Polynomial.eval_map] at this)).comp
    (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom

theorem rho_algebraMap {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K)
    (ht : Transcendental E t) (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0)
    (e : E) : rho σ t ht T hT (algebraMap E _ e) = σ e := by
  simp only [rho, RingHom.coe_comp, Function.comp_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.commutes]
  rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E), RatFunc.liftRingHom_algebraMap]
  simp

theorem rho_apply {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K)
    (ht : Transcendental E t) (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0)
    (u : RatFunc E) :
    rho σ t ht T hT (RatFunc.algEquivOfTranscendental t ht u) =
      (u.num.map σ).eval T / (u.denom.map σ).eval T := by
  simp only [rho, RingHom.coe_comp, Function.comp_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.symm_apply_apply]
  conv_lhs => rw [← RatFunc.num_div_denom u]
  rw [RatFunc.liftRingHom_apply_div]
  simp [Polynomial.eval_map]

theorem embed_vanish {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t)
    [FiniteDimensional (IntermediateField.adjoin E {t}) K]
    (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0)
    {n : ℕ} (s : Fin n → K) (c : Fin n → ℂ)
    (hall : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → ∑ j, c j * τ (s j) = 0)
    (k : Fin (Module.finrank (IntermediateField.adjoin E {t}) K)) :
    ∑ j, c j * rho σ t ht T hT
      ((Module.finBasis (IntermediateField.adjoin E {t}) K).repr (s j) k) = 0 := by
  classical
  have : CharZero K := (RingHom.charZero_iff (algebraMap E K).injective).1 inferInstance
  let L := IntermediateField.adjoin E {t}
  let ρ := rho σ t ht T hT
  let _ : Algebra L ℂ := ρ.toAlgebra
  let b := Module.finBasis L K
  let d := Module.finrank L K
  have hcard : Fintype.card (K →ₐ[L] ℂ) = d := AlgHom.card L K ℂ
  let e : Fin d ≃ (K →ₐ[L] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let Mx := Algebra.embeddingsMatrixReindex L ℂ (⇑b) e
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two L ℂ (⇑b) e
  have hdet : Mx.det ≠ 0 := by
    intro h0
    rw [show Algebra.embeddingsMatrixReindex L ℂ (⇑b) e = Mx from rfl, h0, zero_pow two_ne_zero]
      at hdisc
    exact Algebra.discr_not_zero_of_basis L b
      ((injective_iff_map_eq_zero (algebraMap L ℂ)).1 (algebraMap L ℂ).injective _ hdisc)
  let w : Fin d → ℂ := fun k => ∑ j, c j * ρ (b.repr (s j) k)
  have hw : Matrix.mulVec Mx.transpose w = 0 := by
    funext i
    let φ := e i
    have hτ : (φ : K →+* ℂ).comp (algebraMap E K) = σ := by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
      rw [IsScalarTower.algebraMap_apply E L K x, AlgHom.commutes]
      exact rho_algebraMap σ t ht T hT x
    have h1 := hall _ hτ
    have hs : ∀ j, (φ : K →+* ℂ) (s j) = ∑ k, ρ (b.repr (s j) k) * φ (b k) := by
      intro j
      conv_lhs => rw [← b.sum_repr (s j)]
      simp only [AlgHom.coe_toRingHom, map_sum, Algebra.smul_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, AlgHom.commutes]
      rfl
    simp only [hs, Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Mx, w, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_symm, Matrix.of_apply]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hw
  exact congrFun this k

/-- the algebraic core: some embedding over `σ` does not kill the combination -/
theorem exists_embed {E K : Type} [Field E] [CharZero E] [Countable E] [Field K] [Algebra E K]
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t)
    [FiniteDimensional (IntermediateField.adjoin E {t}) K]
    {n : ℕ} (s : Fin n → K) (hs : LinearIndependent E s) (c : Fin n → ℂ) (hc : c ≠ 0) :
    ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ ∑ j, c j * τ (s j) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let L := IntermediateField.adjoin E {t}
  let b := Module.finBasis L K
  let d := Module.finrank L K
  let eqv := RatFunc.algEquivOfTranscendental t ht
  let a : Fin n → Fin d → L := fun j k => b.repr (s j) k
  let u : Fin n → Fin d → RatFunc E := fun j k => eqv.symm (a j k)
  let D : Fin n × Fin d → E[X] := fun p => (u p.1 p.2).denom
  let Q : E[X] := ∏ p, D p
  let A : Fin n → Fin d → E[X] := fun j k => (u j k).num * ∏ p ∈ Finset.univ.erase (j, k), D p
  have hDne : ∀ p, D p ≠ 0 := fun p => RatFunc.denom_ne_zero _
  have hQ : ∀ j k, Q = D (j, k) * ∏ p ∈ Finset.univ.erase (j, k), D p := fun j k =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  have haev : ∀ p : E[X], p ≠ 0 → aeval t p ≠ 0 := fun p hp h => ht ⟨p, hp, h⟩
  have hua : ∀ j k, eqv (u j k) = a j k := fun j k => eqv.apply_symm_apply _
  have hK1 : ∀ j k, ((a j k : L) : K) * aeval t Q = aeval t (A j k) := by
    intro j k
    have h1 : ((a j k : L) : K) = aeval t (u j k).num / aeval t (u j k).denom := by
      rw [← hua, RatFunc.algEquivOfTranscendental_apply]
    rw [h1, hQ j k, map_mul]
    simp only [A, map_mul]
    have := haev _ (hDne (j, k))
    simp only [D] at this
    field_simp
    rfl
  have hK2 : ∀ (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0) j k,
      rho σ t ht T hT (a j k) * (Q.map σ).eval T = ((A j k).map σ).eval T := by
    intro T hT j k
    rw [← hua, rho_apply, hQ j k, Polynomial.map_mul, eval_mul]
    simp only [A, Polynomial.map_mul, eval_mul]
    have := hT _ (hDne (j, k))
    simp only [D] at this
    field_simp
    rfl
  have hK4 : ∀ k, (∑ j, C (c j) * (A j k).map σ) = 0 := by
    intro k
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (gen_infinite σ).mono
    intro T hT
    simp only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C]
    have h0 := embed_vanish σ t ht T hT s c hall k
    calc ∑ j, c j * eval T (map σ (A j k))
        = (∑ j, c j * rho σ t ht T hT (a j k)) * eval T (Q.map σ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hK2 T hT j k]
          ring
      _ = 0 := by rw [show (∑ j, c j * rho σ t ht T hT (a j k)) = 0 from h0, zero_mul]
  let N := Finset.univ.sup fun p : Fin n × Fin d => (A p.1 p.2).natDegree
  let v : Fin n → (Fin d × Fin (N + 1) → E) := fun j km => (A j km.1).coeff km.2
  have hK5 : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hP : ∀ k, ∑ j, g j • A j k = 0 := by
      intro k
      ext m
      simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero]
      by_cases hm : m ≤ N
      · have := congrFun hg (k, ⟨m, Nat.lt_succ_of_le hm⟩)
        simpa [v, Finset.sum_apply] using this
      · push Not at hm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Finset.le_sup
          (f := fun p : Fin n × Fin d => (A p.1 p.2).natDegree) (Finset.mem_univ (j, k))) hm),
          mul_zero]
    have hQ0 : aeval t Q ≠ 0 := haev _ (Finset.prod_ne_zero_iff.2 fun p _ => hDne p)
    have hP2 : ∀ k, ∑ j, g j • ((a j k : L) : K) = 0 := by
      intro k
      have h1 := congrArg (aeval t) (hP k)
      simp only [map_sum, map_smul, ← hK1, map_zero, ← smul_mul_assoc, ← Finset.sum_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hQ0
    have hsum : ∑ j, g j • s j = 0 := by
      have hsj : ∀ j, s j = ∑ k, ((a j k : L) : K) * b k := fun j => by
        conv_lhs => rw [← b.sum_repr (s j)]
        rfl
      simp only [hsj, Finset.smul_sum, ← smul_mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hP2, zero_mul, Finset.sum_const_zero]
    exact Fintype.linearIndependent_iff.1 hs g hsum
  let _ : Algebra E ℂ := σ.toAlgebra
  have : FaithfulSMul E ℂ := (faithfulSMul_iff_algebraMap_injective E ℂ).2 σ.injective
  have hli := (linearIndependent_algebraMap_comp_iff (R := E) (S := ℂ)).2 hK5
  apply hc
  funext j
  refine Fintype.linearIndependent_iff.1 hli c ?_ j
  funext km
  have := congrArg (fun P : Polynomial ℂ => P.coeff km.2) (hK4 km.1)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at this
  rw [Finset.sum_apply, Pi.zero_apply]
  simpa only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, RingHom.algebraMap_toAlgebra, v]
    using this

/-- the analytic step: a positive lower bound on a ball around a good point -/
theorem B_pos_core {E K : Type} [Field E] [CharZero E] [Countable E] [Field K] [Algebra E K]
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t)
    (hfd : FiniteDimensional (IntermediateField.adjoin E {t}) K)
    (hD : ∀ ω : KaehlerDifferential E K, ∃ c : K, ω = c • KaehlerDifferential.D E K t)
    (hlb : ∀ (F : ℂ × ℂ → ℂ), ContDiff ℂ 1 F → ∀ x₀ y₀ : ℂ, F (x₀, y₀) = 0 →
      fderiv ℂ F (x₀, y₀) (0, 1) ≠ 0 →
      ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ g : ℂ → ℂ, g x₀ = y₀ ∧ ContinuousOn g U ∧
        ∀ x ∈ U, F (x, g x) = 0)
    (hpar : ∃ (y : K) (F : ℂ × ℂ → ℂ), ContDiff ℂ 1 F ∧
      (∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
        F (τ t, τ y) = 0 ∧ fderiv ℂ F (τ t, τ y) (0, 1) ≠ 0) ∧
      (∀ T Y : ℂ, (∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0) → F (T, Y) = 0 →
        ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = T ∧ τ y = Y) ∧
      (∀ τ τ' : K →+* ℂ, τ.comp (algebraMap E K) = σ → τ'.comp (algebraMap E K) = σ →
        τ t = τ' t → τ y = τ' y → τ = τ') ∧
      ∀ x v : K, KaehlerDifferential.D E K x = v • KaehlerDifferential.D E K t →
        ∃ (R : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)), IsOpen W ∧ ContDiffOn ℂ 1 R W ∧
          ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
            (τ t, τ y) ∈ W ∧ τ x = R (τ t, τ y) ∧
            fderiv ℂ R (τ t, τ y) (1, 0) - fderiv ℂ R (τ t, τ y) (0, 1) *
              fderiv ℂ F (τ t, τ y) (1, 0) / fderiv ℂ F (τ t, τ y) (0, 1) = τ v)
    {n : ℕ} (s : Fin n → K) (hs : LinearIndependent E s) (c : Fin n → ℂ) (hc : c ≠ 0) (p : ℝ) :
    0 < ∫⁻ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
      ‖∑ j, c j * τ.1 (s j)‖ₑ ^ p := by
  classical
  obtain ⟨τ0, hτ0, hz⟩ := exists_embed σ t ht s hs c hc
  obtain ⟨y, F, hF, hpt, hsurj, -, hR⟩ := hpar
  have hRj : ∀ j, ∃ (R : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)), IsOpen W ∧ ContDiffOn ℂ 1 R W ∧
      ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → (τ t, τ y) ∈ W ∧ τ (s j) = R (τ t, τ y) := by
    intro j
    obtain ⟨v, hv⟩ := hD (KaehlerDifferential.D E K (s j))
    obtain ⟨R, W, hW, hRW, h⟩ := hR (s j) v hv
    exact ⟨R, W, hW, hRW, fun τ hτ => ⟨(h τ hτ).1, (h τ hτ).2.1⟩⟩
  choose R W hW hRW hRτ using hRj
  obtain ⟨U, hU, hT0U, g, hg0, hgc, hgF⟩ :=
    hlb F hF (τ0 t) (τ0 y) (hpt τ0 hτ0).1 (hpt τ0 hτ0).2
  let h : ℂ → ℂ := fun T => ∑ j, c j * R j (T, g T)
  let z0 : ℂ := ∑ j, c j * τ0 (s j)
  have hh0 : h (τ0 t) = z0 := by
    simp only [h, z0, hg0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hRτ j τ0 hτ0).2]
  have hgca : ContinuousAt g (τ0 t) := hgc.continuousAt (hU.mem_nhds hT0U)
  have hcj : ∀ j, ContinuousAt (fun T => c j * R j (T, g T)) (τ0 t) := by
    intro j
    refine continuousAt_const.mul ?_
    have hpair : ContinuousAt (fun T : ℂ => (T, g T)) (τ0 t) := continuousAt_id.prodMk hgca
    have hmem : (τ0 t, g (τ0 t)) ∈ W j := by rw [hg0]; exact (hRτ j τ0 hτ0).1
    exact ContinuousAt.comp (g := R j) (f := fun T : ℂ => (T, g T))
      ((hRW j).continuousOn.continuousAt ((hW j).mem_nhds hmem)) hpair
  have hcont : ContinuousAt h (τ0 t) := by
    unfold ContinuousAt
    exact tendsto_finsetSum _ fun j _ => hcj j
  set r : ℝ := ‖z0‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz
  have hS : U ∩ h ⁻¹' Metric.ball z0 (r / 2) ∈ nhds (τ0 t) := by
    refine Filter.inter_mem (hU.mem_nhds hT0U) ?_
    have hb : Metric.ball z0 (r / 2) ∈ nhds (h (τ0 t)) := by
      rw [hh0]; exact Metric.ball_mem_nhds z0 (half_pos hr0)
    exact hcont.preimage_mem_nhds hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  let κ : ℝ≥0∞ := ENNReal.ofReal (min ((r / 2) ^ p) ((3 * r / 2) ^ p))
  have hκ : 0 < κ := by
    apply ENNReal.ofReal_pos.2
    exact lt_min (Real.rpow_pos_of_pos (half_pos hr0) _)
      (Real.rpow_pos_of_pos (by linarith) _)
  have hbound : ∀ T ∈ Metric.ball (τ0 t) ε, κ ≤ ‖h T‖ₑ ^ p := by
    intro T hT
    obtain ⟨-, hd⟩ := hball hT
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hd
    have h1 : r / 2 < ‖h T‖ := by
      have := norm_sub_norm_le z0 (h T)
      rw [norm_sub_rev] at this
      linarith
    have h2 : ‖h T‖ ≤ 3 * r / 2 := by
      have := norm_le_norm_add_norm_sub' (h T) z0
      linarith
    have hpos : 0 < ‖h T‖ := lt_trans (half_pos hr0) h1
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 0 p with hp | hp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (half_pos hr0).le h1.le hp)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hpos h2 hp)
  have hle : ∫⁻ T : ℂ, (Metric.ball (τ0 t) ε).indicator (fun _ => κ) T ≤
      ∫⁻ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
        ‖∑ j, c j * τ.1 (s j)‖ₑ ^ p := by
    apply lintegral_mono_ae
    filter_upwards [ae_gen_countable σ] with T hT
    by_cases hb : T ∈ Metric.ball (τ0 t) ε
    · rw [Set.indicator_of_mem hb]
      obtain ⟨hTU, -⟩ := hball hb
      obtain ⟨τ, hτ, hτt, hτy⟩ := hsurj T (g T) hT (hgF T hTU)
      have hsum : ∑ j, c j * τ (s j) = h T := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hRτ j τ hτ).2, hτt, hτy]
      refine (hbound T hb).trans ?_
      rw [← hsum]
      exact ENNReal.le_tsum (f := fun τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} =>
        ‖∑ j, c j * τ.1 (s j)‖ₑ ^ p) ⟨τ, hτ, hτt⟩
    · rw [Set.indicator_of_notMem hb]
      exact bot_le
  refine lt_of_lt_of_le ?_ hle
  rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_pos hκ.ne' (Metric.measure_ball_pos volume _ hε).ne'

end

end PosAux

noncomputable section

/-- P3 : positivity of the fibre integral of a nonzero combination -/
theorem B_pos {E K : Type} [Field E] [CharZero E] [Countable E] [Field K] [Algebra E K] (hK : PluriRank.FFHyp E K)
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t)
    {n : ℕ} (s : Fin n → K) (hs : LinearIndependent E s) (c : Fin n → ℂ) (hc : c ≠ 0) (p : ℝ) :
    0 < Igen σ t (lin c s p) :=
  PosAux.B_pos_core σ t ht (coord_of_transcendental hK t ht).1
    (coord_of_transcendental hK t ht).2.2 (fun F hF x₀ y₀ h0 hy => local_branch F hF x₀ y₀ h0 hy)
    (param hK σ t ht) s hs c hc p

end

end ArakDeg
