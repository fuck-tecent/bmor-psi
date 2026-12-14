import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.QuarticHecke
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.QuarticZeros
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWPrincipal
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.SectorWeights
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModePNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeCancel
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeShift
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MinorScale
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.PrimePowers

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  SWPrincipal (sha256 2724f3bf290da481)
  SiegelWalfisz (sha256 809814ffb56c5f96)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Finset Filter
open scoped Classical
noncomputable section
namespace CMGold.Quartic

variable (K : Type) [Field K] [NumberField K]
private lemma principal_vm_sum (X : ℕ) (d : 𝓞 K) (ξ : Ideal (𝓞 K) → ℂ)
    (hξ : ∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) :
    (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ) =
      ((((∑ I ∈ idealBall K X, vm I) - (X : ℝ)) -
        ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
  have he : (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) =
      ((∑ I ∈ (idealBall K X).filter (fun I => IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hξ I (mem_idealBall.mp hI).1]
    split <;> simp
  rw [he, ← Finset.sum_filter_add_sum_filter_not (idealBall K X)
    (fun I => IsCoprime I (spanI d)) vm, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_add]
  ring

variable (p : ℕ) [hp : Four p] [hK : IsCyclotomicExtension {p} ℚ K]

include hp hK in
theorem cyclo_siegel_walfisz_principal : SWPrincipalEstimate K := by
  intro B hB
  obtain ⟨A, ha, hpit⟩ := cyclo_prime_ideal_theorem K p B hB
  obtain ⟨C, hc, hbad⟩ := not_coprime_error K B hB
  refine ⟨A + C, add_pos ha hc, fun X hX d hd ξ hξ => ?_⟩
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (nrm_eq_zero.not.mpr hd)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  have hmain := (hpit X hX).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hn) (Nat.cast_nonneg X))
    (Real.rpow_pos_of_pos hl B).le)
  rw [principal_vm_sum K X d ξ hξ, Complex.norm_real]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun I _ => vm_nonneg I)]
  refine (add_le_add hmain (hbad X hX d hd)).trans ?_
  exact le_of_eq (by ring)

end CMGold.Quartic
end

open NumberField
open scoped Classical
noncomputable section
namespace CMGold.Quartic

private lemma uniform_vm_bound (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * X := by
  obtain ⟨C, hC, hb⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 2, by positivity, ?_⟩
  intro X hX ξ hξ
  have h1 := (abs_le.1 (hb X hX)).2
  rw [Real.rpow_one] at h1
  have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hdiv : C * (X : ℝ) / Real.log (X : ℝ) ≤ (C / Real.log 2) * (X : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) h₂ hlog
  calc ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖
      ≤ ∑ I ∈ idealBall K X, ‖(vm I : ℂ) * ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ idealBall K X, vm I := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
      exact mul_le_of_le_one_right (vm_nonneg I) (hξ I)
    _ ≤ _ := by linarith only [h1, hdiv]

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private lemma primitive_sum_difference (r : RealRay K) (X : ℕ) :
    ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * r.ξ I) -
      ∑ I ∈ idealBall K X, (vm I : ℂ) * r.primitive.ξ I‖ ≤
    2 * ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI r.d)), vm I := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  by_cases h : IsCoprime I (spanI r.d)
  · simp [h, r.eq_primitive I h]
  rw [ite_eq_left h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vm_nonneg I), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (vm_nonneg I)
  linarith only [r.norm_le_one I, r.primitive.norm_le_one I]

private lemma primitive_line_ready {δ C : ℝ} {M : ℕ} (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (r : RealRay K) (hr : r.Primitive) :
    LineReady δ (C * r.size ^ (M + 1)) r.ξ := by
  have hC0 := zero_lt_one.trans_le hC
  have hpow : r.size ^ M ≤ r.size ^ (M + 1) :=
    pow_le_pow_right₀ r.one_le_size (Nat.le_succ M)
  have hle : r.size ≤ C * r.size ^ (M + 1) := by
    have h : r.size ≤ r.size ^ (M + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ r.one_le_size
        (Nat.succ_le_succ (Nat.zero_le M))
    exact h.trans (le_mul_of_one_le_left (r.size_pos.le.trans h) hC)
  refine ⟨r.size_pow hC, r.norm_le_one, ?_, Or.inr ⟨r, hr, hle, rfl⟩⟩
  intro N hN
  exact (r.dirBound hray N hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) (by positivity))

private lemma mode_reduction {δ C B E D : ℝ} {M X : ℕ}
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (hB : 0 < B) (hE : 0 < E)
    (hbad : ∀ d : 𝓞 K, d ≠ 0 →
      (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
        E * nrm d * X / (Real.log (X : ℝ)) ^ B)
    (hL : C ≤ Real.log (X : ℝ)) (hD : 1 ≤ D) (hD' : D ≤ (Real.log (X : ℝ)) ^ B)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hb : DirBound ξ δ D)
    (hsq : ModeSquare ξ δ D) :
    ∃ T ψ, LineReady (K := K) δ T ψ ∧
      T ≤ (Real.log (X : ℝ)) ^ (1 + B * ((M : ℝ) + 1)) ∧
      ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) -
        ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I‖ ≤
      (2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by
  have hL1 := hC.trans hL
  have hL0 := zero_lt_one.trans_le hL1
  have hD0 := zero_lt_one.trans_le hD
  rcases hsq with hsec | ⟨d, hd, hsize, χ, hχ, hχ₂, heval⟩
  · refine ⟨D, ξ, ⟨hD, hξ, hb, Or.inl hsec⟩, hD'.trans ?_, ?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hL1
      nlinarith only [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) M)]
    · rw [sub_self, norm_zero]
      positivity
  obtain ⟨r, hr, rfl⟩ := RealRay.of_eval hd χ hχ hχ₂ heval
  have hrD : r.size ≤ D := hr.trans_le hsize
  have hrL := r.size_primitive_le.trans (hrD.trans hD')
  refine ⟨_, _, primitive_line_ready hC hray r.primitive r.primitive_isPrimitive, ?_, ?_⟩
  · rw [Real.rpow_add hL0, Real.rpow_one,
      show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_mul_natCast hL0.le]
    exact mul_le_mul hL (pow_le_pow_left₀ r.primitive.size_pos.le hrL _) (pow_nonneg r.primitive.size_pos.le _) hL0.le
  · refine (primitive_sum_difference r X).trans ?_
    refine (mul_le_mul_of_nonneg_left (hbad r.d r.hd) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    calc 2 * (E * nrm r.d * X / (Real.log (X : ℝ)) ^ B)
        = 2 * E * r.size * X / (Real.log (X : ℝ)) ^ B := by unfold RealRay.size; ring
      _ ≤ _ := by gcongr

/-- Uniform Siegel-Walfisz bound for all nonprincipal modes. The parameter D
bounds the sums up to a cutoff for a mode and its square, or the modulus of a
quadratic mode. The dependence on D in the conclusion is linear. -/
theorem cyclo_siegel_walfisz_psi (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) : SWEstimate K δ := by
  intro B hB
  obtain ⟨V, hV, hu⟩ := uniform_vm_bound K p
  obtain ⟨E, hE, hbad⟩ := not_coprime_error K B hB
  obtain ⟨U, hU, hmain⟩ := cyclo_sw_of_riesz K p (LineReady δ)
    (fun _ _ h => h.norm_le) (qLogRiesz_analyticAt K p hδ hδ' hC hray)
    (qLogRiesz_bound K p hδ hδ' hC hray)
    (1 + B * ((M : ℝ) + 1)) B (by positivity) hB
  have hC0 := zero_lt_one.trans_le hC
  let A := max (V * C ^ B) (U + 2 * E)
  refine ⟨A, (show 0 < V * C ^ B by positivity).trans_le (le_max_left _ _), ?_⟩
  intro X hX D hD ξ hξ hb hsq
  have hD0 := zero_lt_one.trans_le hD
  have hL : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X from hX))
  by_cases hsmall : C ≤ Real.log (X : ℝ) ∧ D ≤ (Real.log (X : ℝ)) ^ B
  · obtain ⟨T, ψ, hψ, hT, hdiff⟩ := mode_reduction hC hray hB hE
      (hbad X hX) hsmall.1 hD hsmall.2 ξ hξ hb hsq
    have hψsum := hmain X hX T ψ hψ hψ.one_le hT
    have htri := norm_add_le
      ((∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
      (∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
    rw [sub_add_cancel] at htri
    have hum := hψsum.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU.le hD) (Nat.cast_nonneg X))
      (Real.rpow_pos_of_pos hL B).le)
    refine (htri.trans (add_le_add hdiff hum)).trans ?_
    calc 2 * E * D * X / (Real.log (X : ℝ)) ^ B + U * D * X / (Real.log (X : ℝ)) ^ B
        = (U + 2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by ring
      _ ≤ A * D * X / (Real.log (X : ℝ)) ^ B := by
        have : U + 2 * E ≤ A := le_max_right _ _
        gcongr
  have hsize : (Real.log (X : ℝ)) ^ B ≤ C ^ B * D := by
    rcases not_and_or.mp hsmall with hL' | hD'
    · exact (Real.rpow_le_rpow hL.le (le_of_not_ge hL') hB.le).trans
        (le_mul_of_one_le_right (by positivity) hD)
    · exact (le_of_not_ge hD').trans
        (le_mul_of_one_le_left hD0.le (Real.one_le_rpow hC hB.le))
  refine (hu X hX ξ hξ).trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL B)]
  calc V * (X : ℝ) * (Real.log (X : ℝ)) ^ B
      ≤ V * X * (C ^ B * D) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = V * C ^ B * D * X := by ring
    _ ≤ A * D * X := by
      have : V * C ^ B ≤ A := le_max_left _ _
      gcongr

end CMGold.Quartic
end

end

section

/- The nonprincipal and principal estimates are now available at conductor
four. All lattice and archimedean mode bounds apply unchanged. -/
open NumberField CMGold
open scoped Classical
noncomputable section
namespace GaussianFive

theorem quartic_modes (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] :
    ModeEstimate K (dedekindZeta_residue K)⁻¹ := by
  obtain ⟨δ,C,k,hδ,hδ',hC,hk,hg⟩ := grid_bound K
  obtain ⟨E,hE,hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hs : 0 < δ / 2 := half_pos hδ
  have hw := CMGold.Quartic.cyclo_siegel_walfisz_psi K 4 hs (by linarith) hE hl.ray
  exact mode_pnt K hs hE hk hl hw (CMGold.Quartic.cyclo_siegel_walfisz_principal K 4)

end GaussianFive
end

end

section

/- Uniform Gaussian prime-power equidistribution for polylog-Lipschitz
weights. The smooth weight is evaluated at z/X on the disc |z| ≤ 4X. -/
open NumberField CMGold Filter CMGold.Minor
open scoped Classical
noncomputable section
namespace GaussianFive

private lemma gParameter_bound {C X Y P : ℝ} (D B E T : ℕ) (hC : 1 ≤ C)
    (hY : 1 ≤ Y) (hbig : 2*C ≤ Y) (hE : D+1+(B+1) ≤ E)
    (hp₁ : Y^E ≤ P) (hp₂ : P ≤ Y^(E+1)) :
    C * X^2 * (Y^D * Y / P + P^T / Y^((E+1)*T+(B+1))) ≤ X^2 / Y^B := by
  have hy : 0 < Y := by positivity
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hp₁
  have hf : Y^D * Y / P ≤ 1 / Y^(B+1) := by
    rw [div_le_div_iff₀ hp (by positivity), one_mul, ← pow_succ, ← pow_add]
    exact (pow_le_pow_right₀ hY hE).trans hp₁
  have hs : P^T / Y^((E+1)*T+(B+1)) ≤ 1 / Y^(B+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      pow_add Y ((E+1)*T) (B+1), pow_mul]
    gcongr
  calc
    _ ≤ C * X^2 * (1/Y^(B+1) + 1/Y^(B+1)) := by gcongr
    _ = (2*C) * X^2 / Y^(B+1) := by ring
    _ ≤ Y * X^2 / Y^(B+1) := by gcongr
    _ = _ := by field_simp; ring

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
  [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K] [Fintype (𝓞 K)ˣ]
  (v : InfinitePlace K) (e : GaussianInt ≃+* 𝓞 K)
  (he : ∀ z : GaussianInt, emb (e z) v = (z:ℂ))

include he in
theorem gWeightedSW {κ : ℝ} (hm : ModeEstimate K κ) (A B D : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : GaussianInt, q ≠ 0 →
      ‖(q:ℂ)‖ ≤ (Real.log X)^A → ∀ r : (Residue q)ˣ, ∀ b : ℂ → ℂ,
      SlowWeight b ((Real.log X)^D) →
      ‖gResidueError e κ X q r b‖ ≤ (X:ℝ)^2 / (Real.log X)^B := by
  obtain ⟨T,ht⟩ := gCharacter v hm
  let E := A*2+D+B+2
  obtain ⟨C,hC,hbnd⟩ := ht ((E+1)*T + (B+1))
  filter_upwards [eventually_ge_atTop 2, log_ge 1, log_ge (2*C), scale_large E 1,
      scale_growth (E+1) 2 zero_le_one, scale_small ((E+1)*2+1)] with
      X hX hl hbig hlow hg hs
  intro q hq hnorm r b hb
  let P := scale (E+1) X
  have hP : 1 ≤ P := scale_pos _ hl
  have hPX : P^2 ≤ X := by
    rw [one_mul] at hg
    have h : P^2 ≤ scale ((E+1)*2+1) X := by exact_mod_cast hg
    exact h.trans hs.le
  rw [one_mul] at hlow
  have hd : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  have hn : nrm (e q) ≤ P := by
    rw [← Nat.cast_le (α := ℝ), nrm_eq_norm_sq v, he]
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hl (by unfold E; omega : A*2 ≤ E)).trans hlow
  apply gOrthog_bound e hq r
  intro χ
  rw [gDisc_identity v e he]
  exact (hbnd hX hl hP hPX hd hn χ (one_le_pow₀ hl) hb).trans
    (gParameter_bound D B E T hC hl hbig (by unfold E; omega) hlow (scale_le _ _))

end GaussianFive
end

end

section

/- The origin is retained in the lattice count and treated as an additional
boundary point for the comparison to the punctured disc. -/
namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

lemma sparse_sum_bound {ι : Type} (S T : Finset ι) (f : ι → ℂ) {H : ℝ}
    (hH : 0 ≤ H) (hf : ∀ z ∈ S, ‖f z‖ ≤ H) (hs : ∀ z ∈ S, z ∉ T → f z = 0) :
    ‖∑ z ∈ S, f z‖ ≤ (T.card : ℝ) * H := by
  have he : ∑ z ∈ S ∩ T, f z = ∑ z ∈ S, f z := by
    refine Finset.sum_subset Finset.inter_subset_left (fun z hz h => ?_)
    exact hs z hz (fun h' => h (mem_inter.mpr ⟨hz,h'⟩))
  rw [← he]
  refine (norm_sum_le_of_le _ (n := fun _ => H)
    (fun z hz => hf z (mem_inter.mp hz).1)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card Finset.inter_subset_right)) hH

namespace Window
variable (W : Window)

lemma cells_disc {X : ℕ} (hw : W.Limited X) {z : GaussianInt} (hz : z ∈ W.cells)
    (hz₀ : z ≠ 0) : z ∈ gDisc X :=
  mem_gDisc.mpr ⟨hz₀,(box_norm (W.cells_box hw hz)).trans (by gcongr; norm_num)⟩

lemma smooth_identity {X : ℕ} (hX : 0 < X) (hw : W.Limited X) {Y : ℝ}
    (hY : 0 ≤ Y) (f : GaussianInt → ℂ) :
    (∑ z ∈ gDisc X, f z * W.cutoff X Y ((z:ℂ)/X)) =
    ∑ z ∈ W.cells, f z * (if z = 0 then 0 else W.cutoff X Y ((z:ℂ)/X)) := by
  let S := gDisc X ∩ W.cells
  calc
    _ = ∑ z ∈ S, f z * W.cutoff X Y ((z:ℂ)/X) := by
      refine (Finset.sum_subset Finset.inter_subset_left (fun z hz h => ?_)).symm
      have hn : z ∉ W.cells := fun h' => h (mem_inter.mpr ⟨hz,h'⟩)
      rw [W.cutoff_zero hX hY hn, mul_zero]
    _ = ∑ z ∈ S, f z * (if z = 0 then 0 else W.cutoff X Y ((z:ℂ)/X)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [ite_eq_right (mem_gDisc.mp (mem_inter.mp hz).1).1]
    _ = _ := by
      refine Finset.sum_subset Finset.inter_subset_right (fun z hz h => ?_)
      have hz₀ : z = 0 := by
        by_contra hn
        exact h (mem_inter.mpr ⟨W.cells_disc hw hz hn,hz⟩)
      rw [ite_eq_left hz₀, mul_zero]

lemma desmooth {X : ℕ} (hX : 0 < X) (hw : W.Limited X) {Y : ℝ}
    (hY : 0 < Y) {M : ℕ} (hM : (X:ℝ)/Y ≤ M)
    (f : GaussianInt → ℂ) {H : ℝ} (hH : 0 ≤ H) (hf : ∀ z ∈ W.cells, ‖f z‖ ≤ H) :
    ‖(∑ z ∈ W.cells, f z) - ∑ z ∈ gDisc X, f z * W.cutoff X Y ((z:ℂ)/X)‖ ≤
      ((4 * (2*X+1) * M + 1:ℕ):ℝ) * H := by
  rw [W.smooth_identity hX hw hY.le, ← Finset.sum_sub_distrib]
  refine (sparse_sum_bound W.cells (W.edgeCells M) _ hH ?_ ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (W.edge_card hw M)) hH)
  · intro z hz
    by_cases hn : z = 0
    · rw [ite_eq_left hn, mul_zero, sub_zero]
      exact hf z hz
    · rw [ite_eq_right hn, ← mul_one_sub, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (W.cutoff_diff_one _ _ _)).trans (hf z hz)
  · intro z hz he
    have hn : z ≠ 0 := fun h => he (mem_insert.mpr (Or.inl h))
    have hi : z ∈ (W.inner M).cells := by
      by_contra h
      exact he (mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hz,h⟩)))
    rw [ite_eq_right hn, W.cutoff_one hX hY hM hi, mul_one, sub_self]

end Window
end
end GaussianFive

end

section

/- The prime-power support in the central disc is bounded by counting a
base prime ideal, an exponent and one of the finitely many units. The
exceptional prime above 2 is contained in the fixed box of radius 2. -/
namespace GaussianFive
open NumberField CMGold Filter CMGold.Minor Finset
open scoped Classical
noncomputable section

lemma even_prime_small {z : GaussianInt} (hp : Prime z) (he : ¬ Odd (z.re+z.im)) :
    z ∈ GaussianFive.box 2 := by
  have hram : ram ∣ z := by
    rw [Int.odd_iff] at he
    refine ⟨⟨(z.re+z.im)/2, (z.im-z.re)/2⟩, ?_⟩
    rw [show ram = (⟨1,1⟩:GaussianInt) by decide]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  have hnu : ¬ IsUnit ram := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]
    decide
  obtain ⟨t,ht⟩ := hram
  have hu : IsUnit t := (hp.irreducible.isUnit_or_isUnit ht).resolve_left hnu
  obtain ⟨u,hu⟩ := hu
  have hd : z ∣ ram := by
    refine ⟨(u⁻¹ : GaussianIntˣ), ?_⟩
    rw [ht, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hle : ‖(z:ℂ)‖ ≤ ((2:ℕ):ℝ) :=
    (dvd_norm_le (by decide : ram ≠ 0) hd).trans (by
      have hr : ram ∈ GaussianFive.box 1 := mem_box.mpr (by decide)
      simpa using box_norm hr)
  simpa only [Nat.floor_natCast] using box_of_norm hle

def oddPrimeLog (z : GaussianInt) : ℝ :=
  if Prime z ∧ Odd (z.re+z.im) then Real.log (‖(z:ℂ)‖^2) else 0

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
  [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K] [Fintype (𝓞 K)ˣ]
  (v : InfinitePlace K) (e : GaussianInt ≃+* 𝓞 K)
  (he : ∀ z : GaussianInt, emb (e z) v = (z:ℂ))

def badPowerSet (X : ℕ) : Finset GaussianInt :=
  GaussianFive.box 2 ∪
    (((idealBall K (16*X^2).sqrt ×ˢ Finset.range (Nat.log 2 (16*X^2)+1)) ×ˢ
      (Finset.univ : Finset (𝓞 K)ˣ)).image
        (fun s => e.symm (gen (s.1.1 ^ s.1.2) * (s.2 : 𝓞 K))))

omit [IsPrincipalIdealRing (𝓞 K)] [Fintype (𝓞 K)ˣ] in
include he in
lemma oddPrimeLog_eq_wt {z : GaussianInt} (hp : Prime z) (ho : Odd (z.re+z.im)) :
    oddPrimeLog z = wt (e z) := by
  have hp' : Prime (e z) := (MulEquiv.prime_iff e).mpr hp
  rw [oddPrimeLog, ite_eq_left ⟨hp,ho⟩, ← pwt_eq_wt_of_prime hp', pwt,
    ite_eq_left hp', nrm_eq_norm_sq v, he]

omit [Fintype (𝓞 K)ˣ] in
include he in
lemma wt_disc_bound {X : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) {z : GaussianInt}
    (hz : z ∈ GaussianFive.box X) :
    wt (e z) ≤ (Real.log 16 + 2) * Real.log X := by
  by_cases hz₀ : z = 0
  · have h₀ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    rw [hz₀, map_zero, wt, spanI_eq_zero.mpr rfl, vm_zero]
    positivity
  have hd : z ∈ gDisc X := mem_gDisc.mpr ⟨hz₀, (box_norm hz).trans (by gcongr; norm_num)⟩
  exact gVm_bound hX hl ((gDisc_iff_idealBall v e he X z).mp hd)

include he in
lemma badPower_cover {X : ℕ} {z : GaussianInt} (hz : z ∈ GaussianFive.box X)
    (hne : oddPrimeLog z ≠ wt (e z)) : z ∈ badPowerSet e X := by
  by_cases hp : Prime z
  · exact Finset.mem_union_left _ (even_prime_small hp
      (fun ho => hne (oddPrimeLog_eq_wt v e he hp ho)))
  have hz₀ : z ≠ 0 := by
    intro h
    apply hne
    rw [oddPrimeLog, ite_eq_right (fun hh => hp hh.1), h, map_zero, wt,
      spanI_eq_zero.mpr rfl, vm_zero]
  have hpow : pwt (e z) ≠ wt (e z) := by
    have hp' : ¬ Prime (e z) := mt (MulEquiv.prime_iff e).mp hp
    rw [pwt, ite_eq_right hp']
    rwa [oddPrimeLog, ite_eq_right (fun hh => hp hh.1)] at hne
  have hn : nrm (e z) ≤ 16*X^2 := by
    have hd : z ∈ gDisc X := mem_gDisc.mpr ⟨hz₀,(box_norm hz).trans (by gcongr; norm_num)⟩
    exact (absNorm_spanI _).symm.le.trans (mem_idealBall.mp
      ((gDisc_iff_idealBall v e he X z).mp hd)).2
  obtain ⟨P,k,_,_,hP,hk,hpk⟩ := proper_power_of_pwt_ne_wt hpow hn
  obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp hpk.symm
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((P,k),u), ?_, ?_⟩)
  · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, Finset.mem_univ _⟩
  · exact e.injective ((e.apply_symm_apply _).trans hu.symm)

lemma badPower_card :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ((badPowerSet e X).card:ℝ) ≤ C * X * (Real.log X)^3 := by
  obtain ⟨D,hD,hb⟩ := card_idealBall_le K
  let U := (Fintype.card (𝓞 K)ˣ:ℝ)
  have hU : 0 ≤ U := Nat.cast_nonneg _
  refine ⟨25 + D*4*U, by linarith [show 0 ≤ D*4*U by positivity], ?_⟩
  filter_upwards [eventually_ge_atTop 1, log_ge 1, dyadic_count 2 (C:=16) (by norm_num)]
    with X hx hl hd
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hs : (16*X^2).sqrt = 4*X := by
    rw [show 16*X^2 = (4*X)^2 by ring, sq, Nat.sqrt_eq]
  have hcard := (hb (16*X^2).sqrt).trans_eq (by
    rw [hs,Nat.cast_mul,Nat.cast_ofNat] : D*((16*X^2).sqrt:ℝ) = D*(4*X))
  have hlog := hd (16*X^2) (by push_cast; exact le_rfl)
  unfold badPowerSet
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add, box_card]
  refine (add_le_add_right (Nat.cast_le.mpr Finset.card_image_le) _).trans ?_
  rw [card_product, card_product, card_range, card_univ]
  push_cast
  have h₁ : (25:ℝ) ≤ 25 * X * Real.log X ^ 3 :=
    (le_mul_of_one_le_right (by norm_num) hx').trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  calc
    _ ≤ 25 * X * Real.log X ^ 3 + (D * (4*X) * Real.log X ^ 3) * U := by
      refine add_le_add (by norm_num; exact h₁) ?_
      unfold U
      gcongr
    _ = _ := by unfold U; ring

end
end GaussianFive

end

section

/- The discrepancy is split into the weighted disc estimate, the four
boundary strips and the small support of proper prime powers. -/
namespace GaussianFive
open NumberField CMGold Finset
open scoped Classical
noncomputable section

def rcTerm (f : GaussianInt → ℝ) (κ : ℝ) (q : GaussianInt) (r : (Residue q)ˣ)
    (z : GaussianInt) : ℂ :=
  (if proj q z = r then (f z : ℂ) else 0) - (κ:ℂ) / (unitCount q:ℂ)

lemma rc_norm (f : GaussianInt → ℝ) (κ : ℝ) {q : GaussianInt} (hq : q ≠ 0)
    (r : (Residue q)ˣ) (z : GaussianInt) (hz : 0 ≤ f z) :
    ‖rcTerm f κ q r z‖ ≤ f z + |κ| := by
  let _ : NeZero q := ⟨hq⟩
  have hu : (1:ℝ) ≤ unitCount q := by exact_mod_cast unitCount_pos q
  unfold rcTerm
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split <;> simp [abs_of_nonneg hz, hz]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact div_le_self (abs_nonneg _) hu

lemma rc_prime_eq (X : ℕ) (q : GaussianInt) (r : (Residue q)ˣ) (a b c d : ℤ) :
    (∑ z ∈ (Window.clip X a b c d).cells,
      if proj q z = r then (oddPrimeLog z:ℂ) else 0) = (primeRectLog X q r a b c d : ℂ) := by
  simp only [Window.cells_clip, primeRectLog, primeBox, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hp : Prime z ∧ Odd (z.re+z.im)
  · by_cases hr : proj q z = r <;> by_cases hm : inRect a b c d z <;> simp [oddPrimeLog, hp, hr, hm]
  · simp [oddPrimeLog, hp]

lemma rc_rect_eq (κ : ℝ) (X : ℕ) (q : GaussianInt) (r : (Residue q)ˣ) (a b c d : ℤ) :
    ‖∑ z ∈ (Window.clip X a b c d).cells, rcTerm oddPrimeLog κ q r z‖ =
      |primeRectLog X q r a b c d - κ * rectCount X a b c d / unitCount q| := by
  unfold rcTerm
  rw [Finset.sum_sub_distrib, rc_prime_eq, Finset.sum_const, nsmul_eq_mul,
    ← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, rectCount, Window.cells_clip]
  ring

variable {K : Type} [Field K] [NumberField K] (e : GaussianInt ≃+* 𝓞 K)

lemma rc_disc_eq (κ : ℝ) (X : ℕ) (q : GaussianInt) (r : (Residue q)ˣ) (b : ℂ → ℂ) :
    (∑ z ∈ gDisc X, rcTerm (fun z => wt (e z)) κ q r z * b ((z:ℂ)/X)) =
      gResidueError e κ X q r b := by
  simp only [rcTerm, gResidueError, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter,
    ite_mul, zero_mul, ← Finset.mul_sum]
  ring

variable [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  [IsCyclotomicExtension {4} ℚ K] [Fintype (𝓞 K)ˣ]
  (v : InfinitePlace K)
  (he : ∀ z : GaussianInt, emb (e z) v = (z:ℂ))

include he in
lemma rc_prime_error (κ : ℝ) {X : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X)
    {W : Window} (hw : W.Limited X) (q : GaussianInt) (r : (Residue q)ˣ) :
    ‖(∑ z ∈ W.cells, rcTerm oddPrimeLog κ q r z) -
      ∑ z ∈ W.cells, rcTerm (fun z => wt (e z)) κ q r z‖ ≤
        ((badPowerSet e X).card:ℝ) * ((Real.log 16 + 2) * Real.log X) := by
  have h₀ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  rw [← Finset.sum_sub_distrib]
  refine sparse_sum_bound _ _ _ (by positivity) ?_ ?_
  · intro z hz
    rw [rcTerm, rcTerm, sub_sub_sub_cancel_right]
    by_cases h : proj q z = r
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases hp : Prime z ∧ Odd (z.re+z.im)
      · rw [oddPrimeLog_eq_wt v e he hp.1 hp.2, sub_self, norm_zero]
        positivity
      · rw [oddPrimeLog, ite_eq_right hp, Complex.ofReal_zero, zero_sub, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ wt (e z) from vm_nonneg _)]
        exact wt_disc_bound v e he hX hl (W.cells_box hw hz)
    · rw [ite_eq_right h, ite_eq_right h, sub_zero, norm_zero]
      positivity
  · intro z hz hexc
    have heq : oddPrimeLog z = wt (e z) := by
      by_contra hne
      exact hexc (badPower_cover v e he (W.cells_box hw hz) hne)
    rw [rcTerm, rcTerm, heq, sub_self]

include he in
lemma rc_bound (κ : ℝ) {X : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X)
    {W : Window} (hw : W.Limited X) {q : GaussianInt} (hq : q ≠ 0) (r : (Residue q)ˣ)
    {Y : ℝ} (hY : 0 < Y) {M : ℕ} (hM : (X:ℝ)/Y ≤ M) :
    ‖∑ z ∈ W.cells, rcTerm oddPrimeLog κ q r z‖ ≤
      ((badPowerSet e X).card:ℝ) * ((Real.log 16 + 2) * Real.log X) +
      ((4 * (2*X+1) * M + 1:ℕ):ℝ) * ((Real.log 16 + 2) * Real.log X + |κ|) +
      ‖gResidueError e κ X q r (W.cutoff X Y)‖ := by
  let f := rcTerm (fun z => wt (e z)) κ q r
  have h₀ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hF : ∀ z ∈ W.cells, ‖f z‖ ≤ (Real.log 16 + 2) * Real.log X + |κ| :=
    fun z hz => (rc_norm _ κ hq r z (vm_nonneg _)).trans
      (add_le_add_left (wt_disc_bound v e he hX hl (W.cells_box hw hz)) _)
  have ht := W.desmooth hX hw hY hM f (by positivity) hF
  unfold f at ht
  rw [rc_disc_eq] at ht
  rw [add_assoc]
  refine (norm_le_norm_sub_add _ (∑ z ∈ W.cells, f z)).trans
    (add_le_add (rc_prime_error e v he κ hX hl hw q r) ?_)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left ht _)

end
end GaussianFive

end

section

/- Uniform rectangular Siegel–Walfisz estimate over the Gaussian integers.
Both the prime sum and the lattice count are clipped to the supplied box,
and their difference has an arbitrary fixed logarithmic saving. -/
namespace GaussianFive
open NumberField CMGold Filter CMGold.Minor
open scoped Classical
noncomputable section

private lemma log_small (C : ℝ) (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log (X : ℝ)^D ≤ X := by
  filter_upwards [scale_large D C, scale_small (D+1)] with X h₁ h₂
  exact h₁.trans (Nat.cast_le.mpr h₂.le)

private lemma strip_count {X Y : ℝ} (hx : 1 ≤ X) (hy : 0 < Y) (hxy : Y ≤ X) :
    4 * (2*X+1) * (⌈X/Y⌉₊:ℝ) + 1 ≤ 25 * X^2 / Y := by
  have h : 1 ≤ X/Y := (one_le_div hy).mpr hxy
  have hM : (⌈X/Y⌉₊:ℝ) ≤ 2*(X/Y) := (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith only [h])
  have h₁ : 1 ≤ X*(X/Y) := one_le_mul_of_one_le_of_one_le hx h
  have h₂ : 2*X+1 ≤ 3*X := by linarith
  calc
    _ ≤ 4 * (3*X) * (2*(X/Y)) + X*(X/Y) := by gcongr
    _ = _ := by ring

private lemma rc_absorb {X Y C G R N : ℝ} (B : ℕ)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hc : 0 ≤ C) (hg : 0 ≤ G) (hr : 0 ≤ R)
    (hn : N ≤ C * X * Y^3) (hxy : Y^(B+2) ≤ X)
    (hsmall : C*G * Y^(B+5) ≤ X) (hb : 25*(G+R)+2 ≤ Y) :
    N * (G*Y) + (4*(2*X+1)*(⌈X/Y^(B+2)⌉₊:ℝ)+1) * (G*Y+R) +
      X^2/Y^(B+1) ≤ X^2/Y^B := by
  have h₁ : N * (G*Y) ≤ X^2/Y^(B+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ C*X*Y^3 * (G*Y) * Y^(B+1) := by gcongr
      _ = X * (C*G*Y^(B+5)) := by ring
      _ ≤ _ := by rw [sq]; gcongr
  have h₂ : 4*(2*X+1)*(⌈X/Y^(B+2)⌉₊:ℝ)+1 ≤ 25*X^2/Y^(B+2) :=
    strip_count hx (by positivity) hxy
  have h₃ : G*Y + R ≤ (G+R)*Y := by
    rw [add_mul]
    exact add_le_add_right (le_mul_of_one_le_right hr hy) _
  calc
    _ ≤ X^2/Y^(B+1) + (25*X^2/Y^(B+2))*((G+R)*Y) + X^2/Y^(B+1) := by gcongr
    _ = (25*(G+R)+2) * X^2 / Y^(B+1) := by
      have h : 0 < Y := by positivity
      field_simp
      ring
    _ ≤ Y * X^2 / Y^(B+1) := by gcongr
    _ = _ := by
      have h : 0 < Y := by positivity
      field_simp
      ring

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
  [IsTotallyComplex K] [IsCyclotomicExtension {4} ℚ K] [Fintype (𝓞 K)ˣ]

theorem rectSW_of_modes (v : InfinitePlace K) (e : GaussianInt ≃+* 𝓞 K)
    (he : ∀ z : GaussianInt, emb (e z) v = (z:ℂ)) {κ : ℝ} (hm : ModeEstimate K κ) :
    RectSW κ := by
  intro A B
  let G := Real.log 16 + 2
  have hG : 0 ≤ G := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  obtain ⟨C,hC,hbad⟩ := badPower_card e
  filter_upwards [eventually_ge_atTop 1, log_ge 1, log_ge (25*(G+|κ|)+2),
      log_small 1 (B+2), log_small (C*G) (B+5), hbad,
      gWeightedSW v e he hm A (B+1) (B+2)] with X hx hl hbig hxy hsmall hcard hw
  intro q hq hnorm r a b c d
  let W := Window.clip X a b c d
  have hW : W.Limited X := Window.clip_limited _ _ _ _ _
  let Y := Real.log (X:ℝ)^(B+2)
  have hY : 0 < Y := pow_pos (zero_lt_one.trans_le hl) _
  have hM : (X:ℝ)/Y ≤ (⌈(X:ℝ)/Y⌉₊:ℝ) := Nat.le_ceil _
  have hest := hw q hq hnorm r (W.cutoff X Y) (W.cutoff_slow hx hY.le)
  have hb := (rc_bound e v he κ hx hl hW hq r hY hM).trans
    (add_le_add_right hest _)
  push_cast at hb
  rw [one_mul] at hxy
  rw [← rc_rect_eq]
  exact hb.trans (rc_absorb B (by exact_mod_cast hx) hl (zero_le_one.trans hC) hG
    (abs_nonneg κ) hcard hxy hsmall hbig)

/-- The constant is positive and independent of the modulus, residue class
and integer rectangle. -/
theorem gaussian_rectSW : ∃ κ : ℝ, 0 < κ ∧ RectSW κ := by
  let K := CyclotomicField 4 ℚ
  let : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K (by decide : 2 < 4)
  let v : InfinitePlace K := Classical.arbitrary _
  let : IsPrincipalIdealRing (𝓞 K) := quartic_pid K v
  let : Finite (𝓞 K)ˣ := finite_quartic_units K
  let : Fintype (𝓞 K)ˣ := Fintype.ofFinite _
  obtain ⟨e,he⟩ := quartic_compatible K v
  exact ⟨_,inv_pos.mpr (dedekindZeta_residue_pos K),rectSW_of_modes v e he (quartic_modes K)⟩

end
end GaussianFive

end
