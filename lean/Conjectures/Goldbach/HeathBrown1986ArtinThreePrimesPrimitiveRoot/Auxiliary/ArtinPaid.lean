import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.ArtinSpectrum
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HBSpectralBox
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LeftExceptional

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/ArtinPaid.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Weighted quadratic estimates for a single Fourier box

Using the conventions of logtrusoul’s Dyadic2kLitHighModulusGhClosure.Part054,
revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
On the left we use the level itself as the exceptional weight. On the right
we divide that weight by the frequency scale, with a lower cutoff of one.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson R15 R15Spec
namespace HBFixedSieve.Spectral

private def fee (F : ℝ) := max 1 ((20 * r6ProjectionCost 1 + F) / priceConstant)

private theorem fee_cover {F L X x u E : ℝ} (h : ℕ) (ξ : ℂ)
    (hF : 0 ≤ F) (hL : 1 ≤ L) (hX : 0 ≤ X) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hux : u ≤ 2*X)
    (hE : E ≤ F * (allowance 0 6 h ξ * (X*(1+x)))) :
    10 * (2^h * r6ProjectionCost L * (((2:ℝ)^(2*h))^2 + x) * u) + E ≤
      bandCost h * (allowance 0 6 h ξ * (fee F * L * X * (1+x))) := by
  let T := (2:ℝ)^(2*h)
  let A := allowance 0 6 h ξ
  let R := T^3 * (A * (L*X*(1+x)))
  have hA : 1 ≤ A := allowance_ge _ _ _ _
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have h₁ : (2:ℝ)^h ≤ T := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : T^2 + x ≤ T^2*(1+x) := by
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (le_mul_of_one_le_left hx (one_le_pow₀ hT))
  have hc := r6_projection_pos (M:=1) le_rfl
  have hc' := r6_projection_pos hL
  have hp := priceConstant_pos
  have hR : 0 ≤ R := by unfold R; positivity
  have ho : 10 * (2^h * r6ProjectionCost L * (T^2+x) * u) ≤ 20 * r6ProjectionCost 1 * R := by
    calc
      _ ≤ 10 * (T * (r6ProjectionCost 1 * L) * (T^2*(1+x)) * (2*X)) := by
        have := r6_projection_linear hL
        gcongr
      _ = 20 * r6ProjectionCost 1 * (T^3 * (L*X*(1+x))) := by ring
      _ ≤ _ := by
        unfold R
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hA)
            (by positivity)) (by positivity)
  have he : E ≤ F * R := by
    refine hE.trans (mul_le_mul_of_nonneg_left ?_ hF)
    unfold R
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hX hL) (by positivity)) (by positivity)
  have hb : 20 * r6ProjectionCost 1 + F ≤ priceConstant * fee F :=
    (div_le_iff₀' hp).mp (le_max_right _ _)
  refine (add_le_add ho he).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hb hR).trans_eq ?_
  unfold R T A bandCost
  ring

private theorem left_coeff (e : ℕ) [NeZero e] (i σ : ℕ) (t : ℤ) (x : ℝ) :
    coeffSq (leftBand (2^i)) (r16Left e σ t i x) ≤ 2*(2:ℝ)^i := by
  have hb (y : ℝ) : ‖r16Band y‖ ≤ 1 := by
    rw [r16Band,r16Ramp,r16Ramp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2-y),
        Real.smoothTransition.le_one (2-2*y)],
      by linarith [Real.smoothTransition.le_one (2-y),
        Real.smoothTransition.nonneg (2-2*y)]⟩
  simpa [leftFreq,r16Left] using
    leftBand_mass (J:=2^i) (by positivity) hb x (r16Residue e σ t) e 0

private theorem right_coeff (T : Finset ℕ) (b : ℕ → ℂ) (V x : ℝ) :
    coeffSq T (twist b V x) = coeffSq T b := by
  simp [coeffSq,twist,Window.norm_spectralPhase]

private theorem left_size (k : ℕ) {e : ℕ} [NeZero e] (i : ℕ) :
    (2:ℝ)^i ≤ (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) * (e:ℝ)^6 * 2^i := by
  have ht : 1 ≤ r3Tau ((2^k)^128) := by
    simpa using r3Tau_bound (X:=(2^k)^128) (n:=1) (by decide) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have ht' : (1:ℝ) ≤ r3Tau ((2^k)^128) := by exact_mod_cast ht
  have he : (1:ℝ) ≤ e := by exact_mod_cast NeZero.pos e
  apply le_mul_of_one_le_left (by positivity)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) ht')) (one_le_pow₀ he)

private theorem left_phase_size (h : ℕ) (ξ : ℂ) :
    (1+|Real.pi*ξ.re|)^6 ≤ (1+Real.pi)^6 * allowance 0 6 h ξ := by
  simp only [allowance,mul_zero,pow_zero,mul_one,← mul_pow,abs_mul,abs_of_pos Real.pi_pos]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Real.pi_pos, norm_nonneg ξ,
    mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ξ) Real.pi_pos.le]

/-- A joint weighted resolution for nonzero level and coprime odd cusp pair.
The same constant covers all frequencies and width parameters in the box. -/
theorem box_budget :
    ∃ (A C : ℝ), 0 ≤ A ∧ 1 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∀ {ρ σ z e i : ℕ} [NeZero e] [NeZero (ρ*(z*σ))]
      {α t : ℤ} {T : Finset ℕ} {b : ℕ → ℂ} {V L : ℝ},
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |t*α|=1 →
      Broad T V → e < ρ*(z*σ) → ρ*(z*σ) ≤ 2^k → i ≤ k →
      1 ≤ L → (2:ℝ)^i ≤ L*((ρ*(z*σ):ℕ):ℝ) → V ≤ L*((ρ*(z*σ):ℕ):ℝ) →
      ∃ P : R7Resolution ρ (z*σ) (t*α) A 1,
        (∀ l, P.a l ≤ 1/4) ∧ R15Spec.Resolved P ∧
        BoxBudget P 0 6 e t i T b V
          (C * L * (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) * (e:ℝ)^6 * 2^i *
            (1+2^i/((ρ*(z*σ):ℕ):ℝ)))
          (C * L * (1+V/((ρ*(z*σ):ℕ):ℝ)) * coeffSq T b) := by
  obtain ⟨A,hA,hres⟩ := weighted_resolution
  obtain ⟨C,hC,hk⟩ := exc_left_bound
  let F := C * (1+Real.pi)^6 + excConst
  have hx := excConst_pos
  have hc := zero_lt_one.trans_le hC
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨A,fee F,hA,le_max_left _ _,?_⟩
  filter_upwards [hk] with k hleft
  intro ρ σ z e i _ _ α t T b V L hr hs hcop hα hT he hp hi hL hJ hV
  obtain ⟨P,ha,hrp,hp'⟩ := hres ρ (z*σ) hr hs hcop (t*α) hα
  refine ⟨P,ha,hrp,?_⟩
  let _ := P.mΩ
  let N := ρ*(z*σ)
  let X := (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) * (e:ℝ)^6 * 2^i
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hX : 0 ≤ X := by unfold X; positivity
  intro ξ h
  have hA' := zero_lt_one.trans_le (allowance_ge 0 6 h ξ)
  constructor
  · let c := r16Left e σ t i (Real.pi*ξ.re)
    have hE : ExceptionalEstimate N (leftBand (2^i)) c N
        (F * (allowance 0 6 h ξ * (X*(1+2^i/(N:ℝ))))) := by
      intro ι _ g ε B a hg hε hb ht
      refine (hleft hg hε hb ht e i σ t (Real.pi*ξ.re) he hp hi).trans ?_
      calc
        _ ≤ C * (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) * (e:ℝ)^6 *
            ((1+Real.pi)^6 * allowance 0 6 h ξ) * 2^i * (1+2^i/(N:ℝ)) := by
          have := left_phase_size h ξ
          gcongr
        _ = (C * (1+Real.pi)^6) * (allowance 0 6 h ξ * (X*(1+2^i/(N:ℝ)))) := by
          unfold X
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hx.le) (by positivity)
    have hu : coeffSq (leftBand (2^i)) c ≤ 2*X :=
      (left_coeff e i σ t _).trans (mul_le_mul_of_nonneg_left
        (left_size (e:=e) k i) (by norm_num))
    have hf := fee_cover h ξ hF hL hX (show 0 ≤ 2^i/(N:ℝ) by positivity)
      (coeffSq_nonneg _ _) hu le_rfl
    refine (hp'.1 h c (broad_left (by positivity)) hL hJ hN hE).mono (hf.trans_eq ?_)
    unfold X N
    simp only [mul_assoc]
  · let c := twist b V (-Real.pi*ξ.im)
    have hv := hT.1
    have hu : coeffSq T c = coeffSq T b := right_coeff _ _ _ _
    have hU := coeffSq_nonneg T b
    have hE : ExceptionalEstimate N T c (max 1 ((N:ℝ)/V))
        (F * (allowance 0 6 h ξ * (coeffSq T b*(1+V/N)))) := by
      intro ι _ g ε B a hg hε hb ht
      have hε' : ε ≠ 0 := by intro h; simp [h] at hε
      refine (exc_general hg hε' hb ht hv hT.pos (fun n hn => (hT.2 n hn).2) c).trans ?_
      rw [hu,mul_assoc,mul_comm (1+V/N)]
      exact mul_le_mul (le_add_of_nonneg_left (by positivity))
        (le_mul_of_one_le_left (by positivity) (allowance_ge _ _ _ _)) (by positivity) hF
    have hu' : coeffSq T c ≤ 2 * coeffSq T b := by linarith
    have hf := fee_cover h ξ hF hL hU (show 0 ≤ V/(N:ℝ) by positivity)
      (coeffSq_nonneg _ _) hu' le_rfl
    refine (hp'.2 h c hT hL hV (by positivity) hE).mono (hf.trans_eq ?_)
    unfold N
    rw [mul_assoc (fee F * L),mul_comm (coeffSq T b),← mul_assoc (fee F * L)]

end HBFixedSieve.Spectral
