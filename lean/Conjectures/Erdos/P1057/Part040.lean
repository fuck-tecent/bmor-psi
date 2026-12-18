import Conjectures.Erdos.P1057.Part039

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter Asymptotics
section
open Complex Finset MeasureTheory OAI.Ostmann
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_psi_bound_of_riesz {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : ℝ, 2 ≤ y → ‖ordinaryRieszMean y - (y : ℂ) / 2‖ ≤
      C * y ^ θ * Real.log y)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖Chebyshev.psi x - x‖ ≤ (28 * C + 8) * x ^ ((1 + θ) / 2) * Real.log x := by
  have h := centered_twistedPsi_bound_of_smoothed_exponent hθ0 hθ1
    (1 : DirichletCharacter ℂ 1) (by norm_num) hC (fun y hy => by
      simpa [principal_smoothedTwistedPsi (by linarith : 0 < y)] using hbound y hy) hx
  rw [principal_twistedPsi, ← Complex.ofReal_sub, Complex.norm_real] at h
  simpa using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_log_isLittleO_log_error {p : ℝ} (hp : p < 1) (B : ℝ) :
    (fun x : ℝ => x ^ p * Real.log x) =o[Filter.atTop]
      (fun x : ℝ => x * Real.log x ^ (-B)) := by
  have h := (Asymptotics.isBigO_refl
    (fun x : ℝ => x ^ p * Real.log x ^ (-B)) Filter.atTop).mul_isLittleO
      (isLittleO_log_rpow_rpow_atTop (B + 1) (show 0 < 1 - p by linarith))
  apply h.congr'
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [mul_assoc, ← Real.rpow_add (Real.log_pos hx)]
    simp only [neg_add_cancel_left, Real.rpow_one]
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [show x ^ p * Real.log x ^ (-B) * x ^ (1 - p) =
      (x ^ p * x ^ (1 - p)) * Real.log x ^ (-B) by ring,
      ← Real.rpow_add (by linarith : 0 < x)]
    simp only [add_sub_cancel, Real.rpow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_psi_error_of_riesz_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : ℝ, 2 ≤ y → ‖ordinaryRieszMean y - (y : ℂ) / 2‖ ≤
      C * y ^ θ * Real.log y) (B : ℝ) :
    (Chebyshev.psi - id) =o[Filter.atTop]
      (fun x : ℝ => x * Real.log x ^ (-B)) := by
  have hbig : (Chebyshev.psi - id) =O[Filter.atTop]
      (fun x : ℝ => x ^ ((1 + θ) / 2) * Real.log x) := by
    apply Asymptotics.IsBigO.of_bound (28 * C + 8)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hb := ordinary_psi_bound_of_riesz hθ0 hθ1.le hC hbound hx
    change ‖Chebyshev.psi x - x‖ ≤ (28 * C + 8) * ‖x ^ ((1 + θ) / 2) * Real.log x‖
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.log_nonneg (by linarith)))]
    simpa only [mul_assoc] using hb
  exact hbig.trans_isLittleO (power_log_isLittleO_log_error (by linarith) B)
end Bounty
end
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_psi_error_isLittleO (B : ℝ) :
    (Chebyshev.psi - id) =o[atTop]
      (fun x : ℝ => x * (Real.log x)^(-B)) := by
  obtain ⟨C, hC, hbound⟩ := ThirdZetaContour.ordinaryRieszMean_logarithmic_bound
    OrdinaryZetaBounds.logDeriv_bound
  exact ordinary_psi_error_of_riesz_bound (by norm_num) (by norm_num) hC hbound B
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicCellCountScale (L S Y : ℝ) : ℝ :=
  (Real.exp (L ^ (-S)) * Y - Y) / L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def normalizedRoughCellCount (L S Y z : ℝ) : ℝ :=
  ((roughBand Y (Real.exp (L ^ (-S)) * Y) z).card : ℝ) / logarithmicCellCountScale L S Y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def normalizedPrimeCellCount (L S Y : ℝ) : ℝ :=
  ((primeBand Y (Real.exp (L ^ (-S)) * Y)).card : ℝ) / logarithmicCellCountScale L S Y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_count_scale_pos {L S Y : ℝ} (hL : 0 < L) (hY : 0 < Y) :
    0 < logarithmicCellCountScale L S Y := by
  unfold logarithmicCellCountScale
  apply div_pos _ hL
  have hδ : 0 < L ^ (-S) := Real.rpow_pos_of_pos hL _
  have he : 1 < Real.exp (L ^ (-S)) := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hδ
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_count_scale_div (L S Y t : ℝ) :
    logarithmicCellCountScale L S (Y / t) = logarithmicCellCountScale L S Y / t := by
  unfold logarithmicCellCountScale
  simp only [div_eq_mul_inv]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_small_prime_bound {L S Y : ℝ}
    (hY : Real.exp (L ^ (-S)) ≤ Y) {p : ℕ}
    (hp : (p : ℝ) ≤ Real.sqrt (Real.exp (L ^ (-S)) * Y)) : (p : ℝ) ≤ Y := by
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hB : Real.exp (L ^ (-S)) * Y ≤ Y ^ 2 := by nlinarith
  exact hp.trans ((Real.sqrt_le_iff).mpr ⟨hY0.le, hB⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_buchstab_cell_remainder_identity {L S Y z : ℝ}
    (hL : 0 < L) (hY : Real.exp (L ^ (-S)) ≤ Y) (hz : 0 < z) (hzY : z ≤ Y) :
    normalizedRoughCellCount L S Y z - normalizedPrimeCellCount L S Y -
      (∑ p ∈ primeBand z (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
        normalizedRoughCellCount L S (Y / (p : ℝ)) (p : ℝ) / (p : ℝ)) =
      ((strictBuchstabRemainder Y (Real.exp (L ^ (-S)) * Y) z).card : ℝ) /
        logarithmicCellCountScale L S Y := by
  classical
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL hY0
  have hδ : 0 < L ^ (-S) := Real.rpow_pos_of_pos hL _
  have hY1 : 1 ≤ Y := (Real.one_le_exp hδ.le).trans hY
  have hB : 0 ≤ Real.exp (L ^ (-S)) * Y := by positivity
  have hcount : ((roughBand Y (Real.exp (L ^ (-S)) * Y) z).card : ℝ) =
      ((primeBand (max Y z) (Real.exp (L ^ (-S)) * Y)).card : ℝ) +
      (∑ p ∈ primeBand z (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
        ((roughBand (max 1 (Y / (p : ℝ)))
          ((Real.exp (L ^ (-S)) * Y) / (p : ℝ)) (p : ℝ)).card : ℝ)) +
      ((strictBuchstabRemainder Y (Real.exp (L ^ (-S)) * Y) z).card : ℝ) := by
    exact_mod_cast strict_buchstab_count_with_remainder hY1 hB hz.le
  rw [max_eq_left hzY] at hcount
  have hcofactor : ∀ p ∈ primeBand z (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
      ((roughBand (max 1 (Y / (p : ℝ)))
        ((Real.exp (L ^ (-S)) * Y) / (p : ℝ)) (p : ℝ)).card : ℝ) /
          logarithmicCellCountScale L S Y =
        normalizedRoughCellCount L S (Y / (p : ℝ)) (p : ℝ) / (p : ℝ) := by
    intro p hp
    obtain ⟨hpp, _, hpB⟩ := (mem_primeBand_iff hz.le (Real.sqrt_nonneg _) p).mp hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hpY : (p : ℝ) ≤ Y := logarithmic_cell_small_prime_bound hY hpB
    have hquot : 1 ≤ Y / (p : ℝ) := (le_div_iff₀ hp0).mpr (by simpa using hpY)
    rw [max_eq_right hquot, mul_div_assoc]
    unfold normalizedRoughCellCount
    rw [logarithmic_cell_count_scale_div]
    field_simp
  have hnorm := congrArg (fun t : ℝ => t / logarithmicCellCountScale L S Y) hcount
  rw [add_div, add_div, sum_div] at hnorm
  have hsum :
      (∑ p ∈ primeBand z (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
        ((roughBand (max 1 (Y / (p : ℝ)))
          ((Real.exp (L ^ (-S)) * Y) / (p : ℝ)) (p : ℝ)).card : ℝ) /
            logarithmicCellCountScale L S Y) =
      ∑ p ∈ primeBand z (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
        normalizedRoughCellCount L S (Y / (p : ℝ)) (p : ℝ) / (p : ℝ) := sum_congr rfl hcofactor
  rw [hsum] at hnorm
  change ((roughBand Y (Real.exp (L ^ (-S)) * Y) z).card : ℝ) / logarithmicCellCountScale L S Y -
    ((primeBand Y (Real.exp (L ^ (-S)) * Y)).card : ℝ) / logarithmicCellCountScale L S Y - _ = _
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_rough_cell_count_nonneg {L S Y z : ℝ} (hL : 0 < L) (hY : 0 < Y) :
    0 ≤ normalizedRoughCellCount L S Y z :=
  div_nonneg (Nat.cast_nonneg _) (logarithmic_cell_count_scale_pos hL hY).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_normalized_buchstab_cell_error {a γ₀ S : ℝ}
    (ha : 0 < a) (hγ₀ : 0 < γ₀) (hS : 0 ≤ S) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ γ : ℝ, γ₀ ≤ γ → ∀ Y : ℝ, Real.exp (a * L) ≤ Y →
      Real.exp (γ * L) ≤ Y →
      0 ≤ normalizedRoughCellCount L S Y (Real.exp (γ * L)) - normalizedPrimeCellCount L S Y -
        (∑ p ∈ primeBand (Real.exp (γ * L)) (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
          normalizedRoughCellCount L S (Y / (p : ℝ)) (p : ℝ) / (p : ℝ)) ∧
      normalizedRoughCellCount L S Y (Real.exp (γ * L)) - normalizedPrimeCellCount L S Y -
        (∑ p ∈ primeBand (Real.exp (γ * L)) (Real.sqrt (Real.exp (L ^ (-S)) * Y)),
          normalizedRoughCellCount L S (Y / (p : ℝ)) (p : ℝ) / (p : ℝ)) ≤ L ^ (-Bsave) := by
  filter_upwards [eventually_rough_logarithmic_cell_squarefree_count_error hγ₀ hS Bsave,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / a)] with L hbad hL1 hLa
  intro γ hγ Y hY hzY
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have haL : 1 ≤ a * L := by
    have h := (div_le_iff₀ ha).mp hLa
    nlinarith
  have hδ : L ^ (-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hS)
  have hcellY : Real.exp (L ^ (-S)) ≤ Y :=
    (Real.exp_le_exp.mpr (hδ.trans haL)).trans hY
  rw [normalized_buchstab_cell_remainder_identity hL hcellY (Real.exp_pos _) hzY]
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL hY0
  refine ⟨div_nonneg (Nat.cast_nonneg _) hscale.le, ?_⟩
  apply (div_le_iff₀ hscale).mpr
  have hY1 : 1 ≤ Y := (Real.one_le_exp (mul_nonneg ha.le hL.le)).trans hY
  have hrem : ((strictBuchstabRemainder Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).card : ℝ) ≤
      (((roughBand Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).filter
        (fun n => ¬ Squarefree n)).card : ℝ) := by
    exact_mod_cast card_le_card (strict_buchstab_remainder_subset_nonsquarefree hY1)
  have herror := hbad γ hγ Y hY0.le
  rw [rough_band_squarefree_count_error] at herror
  exact hrem.trans herror
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallBigFullEvent (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  FullActiveEdgeEvent n shared B (fun _ => Unit) (fun c _ => Δ d c) (fun c _ => D d c) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigFullTarget (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalSmallBigFullEvent n shared B Δ D d x) :=
  fullActiveEdgeEventTarget n shared B (fun _ => Unit) (fun c _ => Δ d c) (fun c _ => D d c) x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigFullCoefficient
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (r : PhysicalResidues Ps) (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalSmallBigFullEvent n shared B Δ D d x) : ℂ :=
  (fullActiveEdgeEventWeight n shared B (fun _ => Unit) (fun c _ => Δ d c) (fun c _ => D d c)
    (fun _ _ => 1) μ ρ V x e : ℂ) * Ψ d x r e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g p, NeZero (n g p)] in
theorem physical_small_big_full_prefix_eq
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (F : PhysicalSharedLists Ps J →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → PhysicalResidues Ps → ℂ)
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (r : PhysicalResidues Ps) :
    physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
      (fun y => kbig (productActiveMemorySplit shared B y).1) F d x r =
    fullActiveExternalCoefficientAction n shared B (fun _ => Unit)
      (fun c _ => Δ d c) (fun c _ => D d c) (fun _ _ => 1) μ ρ V
      (fun c _ => physicalResidueTranslationEquiv (P := Ps)
        (kbig c * (physicalSharedProduct d : ℕ))) (Ψ d) (F d) x r := by
  rfl
variable [∀ p : PhysicalPrime Ps, NeZero p.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_prefix_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (shared g)ᶜ.card ≤ T)
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hΨ : ∀ d x r e, ‖Ψ d x r e‖ ≤ H)
    (F : PhysicalSharedLists Ps J →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → PhysicalResidues Ps → ℂ)
    (hF : ∀ d r, ProductMemorySymmetric (fun x => F d x r)) :
    physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B Δ D)
        (physicalSmallBigFullTarget n shared B Δ D)
        (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
        (fun y => kbig (productActiveMemorySplit shared B y).1) F) ≤
      H ^ 2 * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  unfold physicalSmallBigConditionEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  simp_rw [physical_small_big_full_prefix_eq]
  exact full_active_aimeBeyond_coefficient_energy_le n shared B (fun _ => Unit)
    (fun c _ => Δ d c) (fun c _ => D d c) (fun _ _ => 1) μ ρ V
    (fun c _ => physicalResidueTranslationEquiv (P := Ps) (kbig c * (physicalSharedProduct d : ℕ)))
    (by intros; exact zero_le_one) (by intro c; simp only [Fintype.sum_unique, le_refl])
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (Ψ d) H hH (hΨ d) (F d) (hF d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_conditioned_full_prefix_energy_le [DecidableEq S]
    {ell : ℕ} (Vs : S → ℝ) (q : ℝ)
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (shared g)ᶜ.card ≤ T)
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hΨ : ∀ d x r e, ‖Ψ d x r e‖ ≤ H)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B Δ D)
        (physicalSmallBigFullTarget n shared B Δ D)
        (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
        (fun y => kbig (productActiveMemorySplit shared B y).1) (physicalSmallBigCondition Vs q F)) ≤
      H ^ 2 * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (physicalSmallBigCondition Vs q F) := by
  exact physical_small_big_full_prefix_energy_le n shared B Δ D μ ρ V kbig
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Ψ H hH hΨ
    (physicalSmallBigCondition Vs q F)
    (fun d r => physical_small_big_condition_memory_symmetric Vs q F hF d r)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_energy_of_prefix_bound
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (q ζ : ℝ) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    {A H K : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hκ : ∀ d, ‖κ d‖ ≤ H)
    (hcondition : ∀ u : PhysicalSmallBigState P J ell X → ℂ,
      physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q u) ≤
        A * physicalSmallBigEnergy V W u)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (hprefix : physicalSmallBigConditionEnergy W
      (physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F)) ≤
        K * physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q F)) :
    physicalSmallBigEnergy V W (physicalSmallBigAction V q ζ aux κ E target a k F) ≤
      A ^ 2 * H ^ 2 * K * physicalSmallBigEnergy V W F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  let Y := PhysicalSharedLists P J × (PhysicalResidues P × X)
  let ν : Y → ℝ := fun y => W y.2.2
  let C : (PhysicalSmallBigState P J ell X → ℂ) → Y → ℂ :=
    fun u y => physicalSmallBigCondition V q u y.1 y.2.2 y.2.1
  let v : Y → ℂ := fun y => κ y.1 * physicalPhase ζ (physicalSharedProduct y.1) *
    physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) y.1 y.2.2 y.2.1
  have hCe (u : PhysicalSmallBigState P J ell X → ℂ) :
      finiteWeightedEnergy ν (C u) =
        physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q u) := by
    simp only [ν, C, Y, finiteWeightedEnergy, Fintype.sum_prod_type, physicalSmallBigConditionEnergy]
  have hv : finiteWeightedEnergy ν v ≤
      (H ^ 2 * K * A) * finiteWeightedEnergy (physicalSmallBigMeasure V W) F := by
    calc
      _ ≤ H ^ 2 * physicalSmallBigConditionEnergy W
          (physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F)) := by
        simp only [ν, v, Y, finiteWeightedEnergy, Fintype.sum_prod_type,
          physicalSmallBigConditionEnergy, mul_sum]
        apply sum_le_sum
        intro d _
        apply sum_le_sum
        intro r _
        apply sum_le_sum
        intro x _
        rw [norm_mul, norm_mul, physical_phase_norm, mul_one, mul_pow]
        have hsq : ‖κ d‖ ^ 2 ≤ H ^ 2 := (sq_le_sq₀ (norm_nonneg _) hH).mpr (hκ d)
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (hW x) (sq_nonneg
            ‖physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r‖))]
      _ ≤ H ^ 2 * (K * physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q F)) :=
        mul_le_mul_of_nonneg_left hprefix (sq_nonneg H)
      _ ≤ H ^ 2 * (K * (A * physicalSmallBigEnergy V W F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcondition F) hK) (sq_nonneg H)
      _ = _ := by rw [physical_small_big_energy_eq]; ring
  have h := finite_conditioned_energy_le (physicalSmallBigMeasure V W) ν
    (physical_small_big_measure_nonneg V hV W hW) (fun y => hW y.2.2)
    C hA (mul_nonneg (mul_nonneg (sq_nonneg H) hK) hA)
    (fun u => by rw [hCe, physical_small_big_energy_eq]; exact hcondition u)
    F (physicalSmallBigAction V q ζ aux κ E target a k F) v hv
    (fun u => by
      simpa only [ν, C, v, Y, Fintype.sum_prod_type] using
        physical_small_big_pairing V hV q ζ W aux κ E target a k u F)
  rw [physical_small_big_energy_eq, physical_small_big_energy_eq] at h
  convert h using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_energy_bound
    {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S X : Type) [Fintype S] [DecidableEq S] [Fintype X]
      (P : S → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (J : ℕ) (V : S → ℝ), (∀ s, v ≤ V s) →
      ∀ (ζ : ℝ) (W : X → ℝ), (∀ x, 0 ≤ W x) →
      ∀ (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
        (κ : PhysicalSharedLists P J → ℂ)
        (E : PhysicalSharedLists P J → X → Type) [∀ d x, Fintype (E d x)]
        (target : ∀ d x, E d x → X)
        (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
        (H K : ℝ), 0 ≤ H → 0 ≤ K → (∀ d, ‖κ d‖ ≤ H) →
      ∀ F : PhysicalSmallBigState P J ell X → ℂ,
      physicalSmallBigConditionEnergy W
        (physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F)) ≤
          K * physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q F) →
      physicalSmallBigEnergy V W (physicalSmallBigAction V q ζ aux κ E target a k F) ≤
        A ^ (2 * Fintype.card S) * H ^ 2 * K * physicalSmallBigEnergy V W F := by
  obtain ⟨A, hA, hcond⟩ := exists_physical_small_big_condition_energy_bound hq0 hq1 hv ell
  refine ⟨A, hA, ?_⟩
  intro S X _ dS _
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  intro P _ J V hV ζ W hW aux κ E _ target a k H K hH hK hκ F hprefix
  have h := physical_small_big_energy_of_prefix_bound V (fun s => hv.trans_le (hV s)) q ζ W hW
    aux κ E target a k (pow_nonneg (zero_le_one.trans hA) _) hH hK hκ
    (hcond S X P J V hV W hW) F hprefix
  simpa only [← pow_mul, Nat.mul_comm (Fintype.card S) 2] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_sparse_permutation_energy_le
    {S X Q : Type*} [Fintype S] [Fintype X] [Fintype Q]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (π : Q → ℝ) (hπ : ∀ a, 0 ≤ π a) (hπmass : ∑ a, π a ≤ 1)
    (σ : Q → PhysicalPermutations S J ell)
    (good : PhysicalSmallBigState P J ell X → Prop)
    (bad : Q → PhysicalSmallBigState P J ell X → Prop)
    (output : Q → PhysicalSmallBigState P J ell X → ℂ)
    (hzero : ∀ a s, ¬ bad a s → output a s = 0)
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hrare : ∀ s, good s →
      (∑ a, if bad a (physicalSmallBigPermutation (σ a) s) then π a else 0) ≤ δ)
    (f : PhysicalSmallBigState P J ell X → ℂ)
    (henergy : ∀ a, physicalSmallBigEnergy V W (output a) ≤
      K * physicalSmallBigEnergy V W f) :
    physicalSmallBigEnergy V W (fun s => ∑ a, (π a : ℂ) *
      (if good s then output a (physicalSmallBigPermutation (σ a) s) else 0)) ≤
      δ * K * physicalSmallBigEnergy V W f := by
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  refine finite_sparse_average_energy_le π hπ hπmass (physicalSmallBigMeasure V W)
    (physical_small_big_measure_nonneg V hV W hW)
    (fun a s => good s ∧ bad a (physicalSmallBigPermutation (σ a) s)) _ ?_ hδ hK ?_ f ?_
  · intro a s h
    by_cases hs : good s
    · rw [if_pos hs]
      exact hzero a _ (fun hb => h ⟨hs, hb⟩)
    · exact if_neg hs
  · intro s
    by_cases hs : good s
    · simpa only [hs, true_and] using hrare s hs
    · simpa only [hs, false_and, ite_false, sum_const_zero] using hδ
  · intro a
    rw [physical_small_big_energy_eq]
    calc
      _ ≤ physicalSmallBigEnergy V W (fun s => output a (physicalSmallBigPermutation (σ a) s)) := by
        rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
        apply sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (physical_small_big_measure_nonneg V hV W hW s)
        dsimp only
        split_ifs
        · exact le_rfl
        · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
            sq_nonneg ‖output a (physicalSmallBigPermutation (σ a) s)‖
      _ = physicalSmallBigEnergy V W (output a) := physical_small_big_permutation_energy V W (σ a) _
      _ ≤ _ := by simpa only [physical_small_big_energy_eq] using henergy a
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigAverage {S X : Type*} [Fintype S] [DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (f : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X) : ℂ :=
  (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
    ∑ σ : PhysicalPermutations S J ell, f (physicalSmallBigPermutation σ s)
section
variable
  {S X : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : DecidableEq S]
  [sharedInstance3 : Fintype X]
  {P : S → Finset ℕ}
  [sharedInstance5 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (V : S → ℝ)
  (W : X → ℝ)
include S X sharedInstance1 sharedInstance2 sharedInstance3 P sharedInstance5 J ell V W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_permutation_pairing
     (σ : PhysicalPermutations S J ell)
    (f g : PhysicalSmallBigState P J ell X → ℂ) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * f s *
      g (physicalSmallBigPermutation σ s)) =
      ∑ s, (physicalSmallBigMeasure V W s : ℂ) *
        f (physicalSmallBigPermutation σ⁻¹ s) * g s := by
  have h := (physicalSmallBigPermutation (P := P) (X := X) σ).sum_comp
    (fun s => (physicalSmallBigMeasure V W s : ℂ) *
      f ((physicalSmallBigPermutation σ).symm s) * g s)
  have hi : (physicalSmallBigPermutation (P := P) (X := X) σ).symm =
      physicalSmallBigPermutation σ⁻¹ := by
    apply Equiv.ext
    intro s
    rfl
  simp only [physical_small_big_permutation_measure, Equiv.symm_apply_apply] at h
  simpa only [hi] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_pairing
    (f g : PhysicalSmallBigState P J ell X → ℂ) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * f s * physicalSmallBigAverage g s) =
      ∑ s, (physicalSmallBigMeasure V W s : ℂ) * physicalSmallBigAverage f s * g s := by
  calc
    _ = (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
        ∑ σ : PhysicalPermutations S J ell, ∑ s,
          (physicalSmallBigMeasure V W s : ℂ) * f s * g (physicalSmallBigPermutation σ s) := by
      simp only [physicalSmallBigAverage, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro s _
      ring
    _ = (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
        ∑ σ : PhysicalPermutations S J ell, ∑ s,
          (physicalSmallBigMeasure V W s : ℂ) * f (physicalSmallBigPermutation σ⁻¹ s) * g s := by
      simp_rw [physical_small_big_permutation_pairing]
    _ = (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
        ∑ σ : PhysicalPermutations S J ell, ∑ s,
          (physicalSmallBigMeasure V W s : ℂ) * f (physicalSmallBigPermutation σ s) * g s := by
      apply congrArg (fun z : ℂ => (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ * z)
      exact Equiv.sum_comp (Equiv.inv (PhysicalPermutations S J ell))
        (fun σ => ∑ s, (physicalSmallBigMeasure V W s : ℂ) *
          f (physicalSmallBigPermutation σ s) * g s)
    _ = _ := by
      simp only [physicalSmallBigAverage, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro σ _
      ring
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_memory_symmetric
    {S G : Type*} [Fintype S] [DecidableEq S] [DecidableEq G]
    {P : S → Finset ℕ} {Pb Z : G → Type*} {J ell B : ℕ} {t : G → ℕ}
    (f : PhysicalSmallBigState P J ell (ProductBoundedOrderedState Pb Z t B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => physicalSmallBigAverage f (s, x)) := by
  intro s x g τ
  unfold physicalSmallBigAverage
  apply congrArg (fun z : ℂ => (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ * z)
  apply sum_congr rfl
  intro σ _
  exact hf (s.1, physicalPermuteLabels σ s.2) x g τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_sandwich_pairing
    {S X : Type*} [Fintype S] [DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ)
    (T R : (PhysicalSmallBigState P J ell X → ℂ) → PhysicalSmallBigState P J ell X → ℂ)
    (f g : PhysicalSmallBigState P J ell X → ℂ)
    (hpair : (∑ s, (physicalSmallBigMeasure V W s : ℂ) * physicalSmallBigAverage f s *
        T (physicalSmallBigAverage g) s) =
      ∑ s, (physicalSmallBigMeasure V W s : ℂ) * R (physicalSmallBigAverage f) s *
        physicalSmallBigAverage g s) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * f s *
      physicalSmallBigAverage (T (physicalSmallBigAverage g)) s) =
      ∑ s, (physicalSmallBigMeasure V W s : ℂ) *
        physicalSmallBigAverage (R (physicalSmallBigAverage f)) s * g s := by
  rw [physical_small_big_average_pairing]
  exact hpair.trans (physical_small_big_average_pairing V W _ g)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_condition_conj
    {S X : Type*} [Fintype S] [DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (d : PhysicalSharedLists P J) (x : X) (r : PhysicalResidues P) :
    physicalSmallBigCondition V q (fun s => (starRingEnd ℂ) (F s)) d x r =
      (starRingEnd ℂ) (physicalSmallBigCondition V q F d x r) := by
  simp only [physicalSmallBigCondition, physicalSmallCondition, map_mul, map_sum,
    Complex.conj_ofReal]
section
variable
  {S X : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : DecidableEq S]
  [sharedInstance3 : Fintype X]
  {P : S → Finset ℕ}
  [sharedInstance5 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (V : S → ℝ)
  (hV : ∀ s, 0 < V s)
include S X sharedInstance1 sharedInstance2 sharedInstance3 P sharedInstance5 J ell V hV
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_bilinear_pairing
     (q ζ : ℝ) (W : X → ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (u F : PhysicalSmallBigState P J ell X → ℂ) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * u s *
      physicalSmallBigAction V q ζ aux κ E target a k F s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) * physicalSmallBigCondition V q u d x r *
        (κ d * physicalPhase ζ (physicalSharedProduct d) *
          physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r) := by
  have h := physical_small_big_pairing V hV q ζ W aux κ E target a k
    (fun s => (starRingEnd ℂ) (u s)) F
  simpa only [physical_small_big_condition_conj, Complex.conj_conj] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_transpose_of_prefix_pairing
     (q : ℝ) (W : X → ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (E R : PhysicalSharedLists P J → X → Type*)
    [∀ d x, Fintype (E d x)] [∀ d x, Fintype (R d x)]
    (target : ∀ d x, E d x → X) (back : ∀ d x, R d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ)
    (b : PhysicalResidues P → ∀ d x, R d x → ℂ) (k l : X → ℤ)
    (u F : PhysicalSmallBigState P J ell X → ℂ)
    (hprefix : ∀ d,
      (∑ r, ∑ x, (W x : ℂ) * physicalSmallBigCondition V q u d x r *
        physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r) =
      ∑ r, ∑ x, (W x : ℂ) *
        physicalSmallBigPrefixAction R back b l (physicalSmallBigCondition V q u) d x r *
          physicalSmallBigCondition V q F d x r) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * u s *
      physicalSmallBigAction V q 0 aux (fun _ => 1) E target a k F s) =
      ∑ s, (physicalSmallBigMeasure V W s : ℂ) *
        physicalSmallBigAction V q 0 aux (fun _ => 1) R back b l u s * F s := by
  have hf := physical_small_big_bilinear_pairing V hV q 0 W aux (fun _ => 1)
    E target a k u F
  have hb := physical_small_big_bilinear_pairing V hV q 0 W aux (fun _ => 1)
    R back b l F u
  have hz (d : PhysicalSharedLists P J) : physicalPhase 0 (physicalSharedProduct d) = 1 := by
    simp [physicalPhase]
  simp only [hz, mul_one, one_mul] at hf hb
  rw [hf]
  calc
    _ = ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        physicalSmallBigPrefixAction R back b l (physicalSmallBigCondition V q u) d x r *
          physicalSmallBigCondition V q F d x r := by
      apply sum_congr rfl
      intro d hd
      exact hprefix d
    _ = _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hb.symm
end
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_conditioning_cost_le (small big : ℕ) {L aSmall aBig A₀ K : ℝ}
    (hL : 0 < L) (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K)
    (hsmall : (small : ℝ) ≤ aSmall * Real.log L)
    (hbig : (big : ℝ) ≤ aBig * Real.log L) :
    A₀ ^ small * Real.sqrt (K ^ big) ≤
      L ^ (aSmall * Real.log (max 1 A₀) + (aBig / 2) * Real.log (max 1 K)) := by
  have hs := repeated_big_group_energy_cost_le small hL hA₀ hsmall
  have hb := Real.sqrt_le_sqrt (repeated_big_group_energy_cost_le big hL hK hbig)
  have he : Real.sqrt (L ^ (aBig * Real.log (max 1 K))) =
      L ^ ((aBig / 2) * Real.log (max 1 K)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [he] at hb
  calc
    _ ≤ L ^ (aSmall * Real.log (max 1 A₀)) *
        L ^ ((aBig / 2) * Real.log (max 1 K)) :=
      mul_le_mul hs hb (Real.sqrt_nonneg _) (Real.rpow_nonneg hL.le _)
    _ = _ := (Real.rpow_add hL _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMixedRareCostExponent (A₀ K : ℝ) : ℝ :=
  (2 / (5 * Real.log 2)) * Real.log (max 1 A₀) +
    ((2 / (5 * Real.log 2)) / 2) * Real.log (max 1 K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_mixed_conditioning_cost_le {s : ℝ} (hs : 0 < s) :
    ∀ᶠ L : ℝ in atTop, ∀ A₀ K : ℝ, 0 ≤ A₀ → 0 ≤ K →
      A₀ ^ (candidateSmallPIndices s L).card *
        Real.sqrt (K ^ (candidateBigPIndices s L).card) ≤
          L ^ candidateMixedRareCostExponent A₀ K := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hs
  filter_upwards [hpool] with L hp
  intro A₀ K hA₀ hK
  have hsmall : (candidateSmallPIndices s L).card ≤ (candidatePIndices s L).card :=
    card_le_card (show candidateSmallPIndices s L ⊆ candidatePIndices s L from subset_union_left)
  have hbig : (candidateBigPIndices s L).card ≤ (candidatePIndices s L).card :=
    card_le_card (show candidateBigPIndices s L ⊆ candidatePIndices s L from subset_union_right)
  apply mixed_conditioning_cost_le _ _ (zero_lt_one.trans_le hp.1) hA₀ hK
  · exact (by exact_mod_cast hsmall : ((candidateSmallPIndices s L).card : ℝ) ≤
      ((candidatePIndices s L).card : ℝ)).trans hp.2.2.2.1
  · exact (by exact_mod_cast hbig : ((candidateBigPIndices s L).card : ℝ) ≤
      ((candidatePIndices s L).card : ℝ)).trans hp.2.2.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_mixed_rare_parameter {s : ℝ} (hs : 0 < s)
    (ell : ℕ) (hell : 0 < ell) (J₀ : ℕ) (A₀ K A E : ℝ)
    (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) :
    ∃ J : ℕ, J₀ ≤ J ∧
      ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ) >
        A + candidateMixedRareCostExponent A₀ K + E + 3 ∧
      ∀ᶠ L : ℝ in atTop,
        let cost := 2 * L ^ A *
          (A₀ ^ (candidateSmallPIndices s L).card * Real.sqrt (K ^ (candidateBigPIndices s L).card)) *
          Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
            (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ))
        cost ≤ (1 / 2 : ℝ) * L ^ (-E) ∧ L ^ (-(E + 1)) + cost ≤ L ^ (-E) := by
  obtain ⟨J, hJ, hgain, hrare⟩ := exists_candidate_rare_transfer_parameter hs ell hell J₀
    (A + candidateMixedRareCostExponent A₀ K) E
  refine ⟨J, hJ, hgain, ?_⟩
  filter_upwards [hrare, eventually_candidate_mixed_conditioning_cost_le hs,
    eventually_ge_atTop (2 : ℝ)] with L hr hc hL
  dsimp only
  have hL0 : 0 < L := by linarith
  have hcost : 2 * L ^ A *
      (A₀ ^ (candidateSmallPIndices s L).card * Real.sqrt (K ^ (candidateBigPIndices s L).card)) *
      Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
        (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ)) ≤
      (1 / 2 : ℝ) * L ^ (-E) := by
    calc
      _ ≤ 2 * L ^ A * L ^ candidateMixedRareCostExponent A₀ K *
          Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
            (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc A₀ K hA₀ hK) (by positivity)) (Real.sqrt_nonneg _)
      _ = 2 * L ^ (A + candidateMixedRareCostExponent A₀ K) *
          Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
            (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ)) := by
        rw [Real.rpow_add hL0]
        ring
      _ ≤ _ := hr
  refine ⟨hcost, ?_⟩
  have hclean := rpow_next_saving_le_half E L hL
  linarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CandidateSmallGroup (scale L : ℝ) := ↥(candidateSmallPIndices scale L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev candidateSmallPool (scale L : ℝ) (g : CandidateSmallGroup scale L) : Finset ℕ :=
  candidatePBand (scale * L) g.val
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigEndpointPhase {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (E : PhysicalSharedLists P J → X → Type*)
    (target : ∀ d x, E d x → X)
    (Ψ : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (sourceGate targetGate : PhysicalSmallBigState P J ell X → ℂ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) : ℂ :=
  (starRingEnd ℂ) (sourceGate s) * Ψ s.1.1 (physicalSharedPrefix s.1.2) s.2 e.2 *
    targetGate (physicalSmallBigTarget E target k s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_phased_endpoint_gates {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (Ψ : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (sourceGate targetGate F : PhysicalSmallBigState P J ell X → ℂ)
    (s : PhysicalSmallBigState P J ell X) :
    physicalSmallBigPhasedAction V q E target a k
      (physicalSmallBigEndpointPhase E target Ψ k sourceGate targetGate) F s =
      (starRingEnd ℂ) (sourceGate s) *
        physicalSmallBigAction V q 0 aux (fun _ => 1) E target
          (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k
          (fun t => targetGate t * F t) s := by
  simp only [physicalSmallBigPhasedAction, physicalSmallBigAction, mul_sum,
    physical_small_big_event_weight_phase, physicalSmallBigEndpointPhase,
    physicalPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_gated_pairing
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (q : ℝ) (W : X → ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (Ψ : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (sourceGate targetGate u F : PhysicalSmallBigState P J ell X → ℂ) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalSmallBigPhasedAction V q E target a k
        (physicalSmallBigEndpointPhase E target Ψ k sourceGate targetGate) F s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition V q (fun s => sourceGate s * u s) d x r) *
        physicalSmallBigPrefixAction E target (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k
          (physicalSmallBigCondition V q (fun s => targetGate s * F s)) d x r := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  calc
    _ = ∑ s, (physicalSmallBigMeasure V W s : ℂ) *
        (starRingEnd ℂ) (sourceGate s * u s) *
        physicalSmallBigAction V q 0 aux (fun _ => 1) E target
          (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k (fun t => targetGate t * F t) s := by
      apply sum_congr rfl
      intro s _
      rw [physical_small_big_phased_endpoint_gates V q aux]
      simp only [map_mul]
      ring
    _ = _ := by
      have h := physical_small_big_pairing V hV q 0 W aux (fun _ => 1) E target
        (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k
        (fun s => sourceGate s * u s) (fun s => targetGate s * F s)
      simp only [physicalPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h
      convert h using 1
      congr 3
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_int_divisible_energy (Q : Finset ℕ) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℤ) (d N : ℕ) (hd : d ∈ Nat.factoredNumbers Q)
    (hdiv : ∀ n ∈ S, d ∣ n.natAbs)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ)) :
    (∑ n ∈ S, ‖invariantTripleEndpoint Q α β γ n.natAbs‖ ^ 2) ≤
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d := by
  classical
  have hinj : Set.InjOn Int.natAbs S := by
    intro a ha b hb hab
    have hab' := congrArg (fun n : ℕ => (n : ℤ)) hab
    simpa only [Int.natAbs_of_nonneg (hS a ha).1,
      Int.natAbs_of_nonneg (hS b hb).1] using hab'
  calc
    _ = ∑ n ∈ S.image Int.natAbs, ‖invariantTripleEndpoint Q α β γ n‖ ^ 2 := by
      rw [sum_image]
      exact fun a ha b hb hab => hinj ha hb hab
    _ ≤ _ := invariant_triple_endpoint_divisible_energy Q α β γ hA hB hC hα hβ hγ
      (S.image Int.natAbs) d N hd
      (by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        exact hdiv n hn)
      (by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have ht : (n.natAbs : ℤ) ≤ N := by
          rw [Int.natAbs_of_nonneg (hS n hn).1]
          exact (hS n hn).2
        exact_mod_cast ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_list_energy {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q)
    (α β γ : ℕ → ℂ) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℤ) (N : ℕ) (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
    {J ell : ℕ} (L : PhysicalMarkLists P J ell) :
    (∑ n ∈ S, if ∀ g s, ((L g s).val : ℤ) ∣ n
      then ‖invariantTripleEndpoint Q α β γ n.natAbs‖ ^ 2 else 0) ≤
      ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
        ∏ g, ∏ s, 1 / ((L g s).val : ℝ) := by
  classical
  rw [← sum_filter]
  have h := invariant_triple_endpoint_int_divisible_energy Q α β γ hA hB hC hα hβ hγ
    (S.filter (fun n => ∀ g s, ((L g s).val : ℤ) ∣ n)) (physicalMarkProduct L) N
    (physical_mark_product_supported hprime Q hQ L)
    (by intro n hn; exact (physical_mark_product_dvd_iff hP hprime L n).mpr (mem_filter.mp hn).2)
    (by intro n hn; exact hS n (mem_filter.mp hn).1)
  rw [div_eq_mul_one_div, physical_mark_product_inverse L] at h
  exact h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigNormalizedMeasure
    {S X : Type*} [Fintype S] [dS : DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (s : PhysicalSmallBigState P J ell X) : ℝ :=
  physicalResidueInitialMass V s.1 * W s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_residue_factor_pos
    {S : Type*} [Fintype S] {P : S → Finset ℕ}
    [∀ p : PhysicalPrime P, NeZero p.2.val] :
    0 < ∏ p : PhysicalPrime P, (1 : ℝ) / p.2.val := by
  apply prod_pos
  intro p _
  exact one_div_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p.2.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_measure_eq
    {S X : Type*} [Fintype S] [dS : DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (s : PhysicalSmallBigState P J ell X) :
    physicalSmallBigNormalizedMeasure V W s =
      (∏ p : PhysicalPrime P, (1 : ℝ) / p.2.val) * physicalSmallBigMeasure V W s := by
  unfold physicalSmallBigNormalizedMeasure physicalSmallBigMeasure
  by_cases h : physicalResidueMarksValid s.1.1 s.1.2
  · rw [if_pos h, physical_residue_initial_mass_of_valid V s.1.1 s.1.2 h]
    ring
  · rw [if_neg h, physical_residue_initial_mass_zero V s.1 h]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_energy_eq
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (F : PhysicalSmallBigState P J ell X → ℂ) :
    finiteWeightedEnergy (physicalSmallBigNormalizedMeasure V W) F =
      (∏ p : PhysicalPrime P, (1 : ℝ) / p.2.val) * physicalSmallBigEnergy V W F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  rw [← physical_small_big_energy_eq]
  simp only [finiteWeightedEnergy, physical_small_big_normalized_measure_eq,
    mul_assoc, mul_sum]
  congr 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_norm_eq
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (F : PhysicalSmallBigState P J ell X → ℂ) :
    cleanActiveNorm (physicalSmallBigNormalizedMeasure V W) F =
      Real.sqrt (∏ p : PhysicalPrime P, (1 : ℝ) / p.2.val) *
        cleanActiveNorm (physicalSmallBigMeasure V W) F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  change Real.sqrt (finiteWeightedEnergy (physicalSmallBigNormalizedMeasure V W) F) = _
  rw [physical_small_big_normalized_energy_eq,
    Real.sqrt_mul (physical_small_residue_factor_pos (P := P)).le,
    physical_small_big_sqrt_energy_eq_norm]
  congr 3
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigGhostAction
    {S G : Type*} [Fintype G] {Ps : S → Finset ℕ}
    {P Z : G → Type*} [∀ g, Fintype (Z g)] {J ell : ℕ}
    (A D C ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ)
    (phase : ∀ s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B),
      CoupledGhostEvent M B s.2 → ℂ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) : ℂ :=
  coupledGhostCutoffOperator A D C ν M B (fun x e => phase (s.1, x) e)
    (fun x => F (s.1, x)) s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_ghost_eq_event_sum
    {S G : Type*} [Fintype G] {Ps : S → Finset ℕ}
    {P Z : G → Type*} [∀ g, Fintype (Z g)] {J ell : ℕ}
    (A D C ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ)
    (phase : ∀ s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B),
      CoupledGhostEvent M B s.2 → ℂ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    physicalSmallBigGhostAction A D C ν M B phase F s =
      ∑ e : CoupledGhostEvent M B s.2,
        (coupledGhostJointEventWeight A D C ν M B s.2 e : ℂ) * phase s e *
          F (s.1, coupledGhostJointEventTarget M B s.2 e) :=
  coupled_ghost_cutoff_eq_joint_event_sum A D C ν M B _ _ s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_ghost_one_memory_symmetric
    {S G : Type*} [Fintype G] [DecidableEq G] {Ps : S → Finset ℕ}
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    [∀ g, DecidableEq (Z g)] {J ell : ℕ}
    (A D C ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalSmallBigGhostAction A D C ν M B (fun _ _ => 1) F (s, x)) := by
  intro s
  exact coupled_ghost_cutoff_one_symmetric A D C ν M B (fun x => F (s, x)) (hF s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_absolute_ghost_energy_le_uniform
    {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ}
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (μ : ∀ g, P g → ℝ)
    (q ρ : ℝ) (V : G → ℝ) (v vmax : ℝ) (M : G → ℕ) (B : ℕ)
    (hμ : ∀ g p, 0 < μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
    (hV : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (hC : ∀ g, q / ρ ^ 2 + ((1 - q) * V g / ρ) / v ≤ 1)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigGhostAction (fun g => physicalGhostRetention (n g) q ρ)
        (fun g z => |physicalGhostTermination (n g) q ρ z|)
        (fun g z => |physicalGhostBirth (n g) q ρ (V g) z|)
        (fun g => unrestrictedResidueWeight (μ g)) M B (fun _ _ => 1) F) ≤
      physicalGhostUniformEnergyBound ρ vmax v ^ Fintype.card G *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  apply physical_small_big_fiber_energy_le Vs hVs _ F _ _
  intro s
  have he : (fun x => physicalSmallBigGhostAction (fun g => physicalGhostRetention (n g) q ρ)
      (fun g z => |physicalGhostTermination (n g) q ρ z|)
      (fun g z => |physicalGhostBirth (n g) q ρ (V g) z|)
      (fun g => unrestrictedResidueWeight (μ g)) M B (fun _ _ => 1) F (s, x)) =
      physicalAbsoluteGhostCutoffProductOperator n μ q ρ V M B univ (fun x => F (s, x)) := by
    exact coupled_ghost_cutoff_one_eq_coordinate_action _ _ _ _ M B (fun x => F (s, x))
  rw [he]
  simpa only [card_univ] using physical_ghost_absolute_cutoff_product_energy_le n μ q ρ V v vmax M B
    hμ hmass hq0 hq1 hρ hV hVmax hv hD hC univ (fun x => F (s, x)) (hF s)
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIEquationTerm (α aH : ℕ → ℂ) (e n : ℕ) (v : ℕ × ℕ) : ℂ :=
  if v.1 * n = 2 * e * v.2 + 1 then α v.1 * aH v.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIInnerSum (M H : Finset ℕ) (α aH : ℕ → ℂ) (e n : ℕ) : ℂ :=
  ∑ v ∈ M ×ˢ H, typeIIEquationTerm α aH e n v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_equation_same_m {e n m h h' : ℕ} (he : 0 < e)
    (hh : m*n=2*e*h+1) (hh' : m*n=2*e*h'+1) : h=h' := by
  have hmul : (2*e)*h=(2*e)*h' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*e) hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_equation_term_same_first {e n : ℕ} (he : 0<e)
    (α aH : ℕ → ℂ) {v w : ℕ × ℕ} (hm : v.1=w.1) (hne : v≠w) :
    typeIIEquationTerm α aH e n v * conj (typeIIEquationTerm α aH e n w) = 0 := by
  unfold typeIIEquationTerm
  split_ifs with hv hw
  · exfalso
    apply hne
    apply Prod.ext hm
    exact typeII_equation_same_m he hv (hm ▸ hw)
  · simp
  · simp
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_finite_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 = ∑ i ∈ S, ∑ j ∈ S, (f i * conj (f j)).re := by
  have h : ((‖∑ i ∈ S, f i‖^2 : ℝ) : ℂ) =
      (∑ i ∈ S, f i) * conj (∑ i ∈ S, f i) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, map_sum, sum_mul, mul_sum, Complex.re_sum] at hr
  exact hr.trans (sum_comm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_inner_norm_sq_split (M H : Finset ℕ) (α aH : ℕ → ℂ)
    {e n : ℕ} (he : 0<e) :
    ‖typeIIInnerSum M H α aH e n‖^2 =
      (∑ v ∈ M ×ˢ H, ‖typeIIEquationTerm α aH e n v‖^2) +
      ∑ v ∈ M ×ˢ H, ∑ w ∈ (M ×ˢ H).filter (fun w => v.1≠w.1),
        (typeIIEquationTerm α aH e n v * conj (typeIIEquationTerm α aH e n w)).re := by
  classical
  unfold typeIIInnerSum
  rw [complex_finite_sum_norm_sq, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have hdiag :
      (∑ w ∈ (M ×ˢ H).filter (fun w => v.1=w.1),
        (typeIIEquationTerm α aH e n v * conj (typeIIEquationTerm α aH e n w)).re) =
      ‖typeIIEquationTerm α aH e n v‖^2 := by
    rw [sum_eq_single v]
    · have h := congrArg Complex.re
        (Complex.normSq_eq_conj_mul_self (z := typeIIEquationTerm α aH e n v))
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm] using h.symm
    · intro w hw hwv
      rw [typeII_equation_term_same_first he α aH (mem_filter.mp hw).2 (Ne.symm hwv)]
      rfl
    · exact fun h => (h (mem_filter.mpr ⟨hv,rfl⟩)).elim
  rw [← hdiag]
  exact (sum_filter_add_sum_filter_not (M ×ˢ H) (fun w => v.1=w.1) _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_complex_cauchy (S : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → ℂ) :
    ‖∑ v ∈ S, a v*b v‖^2 ≤ (∑ v ∈ S, ‖a v‖^2)*(∑ v ∈ S, ‖b v‖^2) := by
  have ht : ‖∑ v ∈ S, a v*b v‖ ≤ ∑ v ∈ S, ‖a v‖*‖b v‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun v => a v*b v)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun v => ‖a v‖) (fun v => ‖b v‖))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cauchy_majorant (E N M H : Finset ℕ) (aE β α aH : ℕ → ℂ)
    (η : ℕ → ℕ → ℝ) (hη : ∀ e∈E, ∀ n∈N, 1≤η e n) :
    ‖∑ e∈E, ∑ n∈N, aE e*β n*typeIIInnerSum M H α aH e n‖^2 ≤
      ((∑ e∈E, ‖aE e‖^2)*(∑ n∈N, ‖β n‖^2))*
        ∑ e∈E, ∑ n∈N, η e n*‖typeIIInnerSum M H α aH e n‖^2 := by
  have h := finite_complex_cauchy (E ×ˢ N) (fun v => aE v.1*β v.2)
    (fun v => typeIIInnerSum M H α aH v.1 v.2)
  simp only [sum_product, norm_mul, mul_pow] at h
  have hfactor : (∑ e∈E, ∑ n∈N, ‖aE e‖^2*‖β n‖^2) =
      (∑ e∈E, ‖aE e‖^2)*(∑ n∈N, ‖β n‖^2) := by
    rw [sum_mul]
    simp only [mul_sum]
  rw [hfactor] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro e he
  apply sum_le_sum
  intro n hn
  exact le_mul_of_one_le_left (sq_nonneg _) (hη e he n hn)
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_exp_range {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 0 < log L) {r jStar : ℕ} (hr : 6 ≤ r)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) {R : ℝ} (hR : 0 ≤ R)
    (hcap : R ≤ smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar)+88*log L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hweight : 0 < candidateAllocationWeight c L r jStar x R take) :
    exp (R-88*log L) ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ exp R := by
  exact smooth_allocation_product_range _ (candidate_allocation_value_pos c L r jStar x)
    _ _ _ _ _ (fun i => by positivity) hR hcap
    (candidate_allocation_room hc hL hlog hr x) hweight
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_size_range {c L E : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 0 < log L) (hE : 0 < E) (hE1 : 1 ≤ E) {r jStar : ℕ} (hr : 6 ≤ r)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (hcap : log E ≤ smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar)+88*log L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hweight : 0 < candidateAllocationWeight c L r jStar x (log E) take) :
    E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E := by
  have hh := candidate_allocation_exp_range hc hL hlog hr x (log_nonneg hE1) hcap take hweight
  rw [exp_sub, exp_log hE] at hh
  have he : exp (88*log L) = L^88 := by
    rw [show (88 : ℝ)*log L = (88 : ℕ)*log L by norm_num, exp_nat_mul, exp_log hL]
  rwa [he] at hh
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_block_gram_bound {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (starts : Finset ℤ) (R b D : ℕ)
    (hR : 2 ≤ R) (hD : 0 < D) (hstep : physicalOperatorStepBound P J ell patterns C k ≤ D)
    (f g : ℤ → ℂ)
    (hf : ∀ n ∈ reachablePositions starts (2 * R * b), n ∉ starts → f n = 0)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n ∈ starts, ‖f n‖ ≤ M) :
    let positions := reachablePositions starts (2 * R * b)
    let A := physicalHilbertOperator V patterns C q ζ k K positions
    let F := physicalEndpointVector P V J ell q positions f
    let H := physicalEndpointVector P V J ell q positions g
    ‖inner ℂ F (A H)‖ ≤
      ((D : ℝ) * M ^ 2) ^ (1 / (2 * (R : ℝ))) *
        (3 * ‖H‖ ^ 2) ^ (1 / 2 : ℝ) * (‖F‖ ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
        ((starts.card : ℝ) * (physicalRootMoment V patterns C q
          (fun j i => if j % 2 = 0 then -ζ i else ζ i)
          (fun j i => if j % 2 = 0 then -k i else k i)
          (fun j i a c aux => if j % 2 = 0 then (starRingEnd ℂ) (K i c a aux)
            else K i a c aux) starts (2 * R - 1) b).re) ^ (1 / (2 * (R : ℝ))) := by
  classical
  dsimp only
  let positions := reachablePositions starts (2 * R * b)
  let A := physicalHilbertOperator V patterns C q ζ k K positions
  let pos := fun x : physicalCutoff P J ell positions => x.val.1
  let u := fun n => finiteFiberVector pos (physicalStateMass V J ell) n
  let kernel := fun x y : physicalCutoff P J ell positions =>
    physicalSymmetricKernel (fun a c => ∑ i ∈ patterns,
      physicalPatternKernel V (C i) q (ζ i) (k i) (K i) a c) x.val y.val
  let f₀ := fun n => f n * (physicalDamping P J ell q n : ℂ)
  let g₀ := fun n => g n * (physicalDamping P J ell q n : ℂ)
  have hfs : ∀ x, pos x ∉ starts → f₀ (pos x) = 0 := by
    intro x hx
    dsimp only [f₀, pos]
    rw [hf x.val.1 ((mem_physical_cutoff P J ell positions x.val).mp x.property) hx, zero_mul]
  have hmax : ∀ n ∈ starts, ‖f₀ n‖ ≤ M := by
    intro n hn
    have hd := physical_damping_unit P J ell hq0 hq1 n
    dsimp only [f₀]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
    simpa only [mul_one] using mul_le_mul (hfM n hn) hd.2 hd.1 hM
  have hk : ∀ x y, (D : ℤ) < |pos x - pos y| → kernel x y = 0 := by
    intro x y hxy
    apply physical_operator_zero_of_far V patterns C q ζ k K x.val y.val
    have hcast : (physicalOperatorStepBound P J ell patterns C k : ℤ) <
        |y.val.1 - x.val.1| := by
      have hs : (physicalOperatorStepBound P J ell patterns C k : ℤ) ≤ D := by
        exact_mod_cast hstep
      exact hs.trans_lt (by simpa only [pos, abs_sub_comm] using hxy)
    rw [← Int.natCast_natAbs] at hcast
    exact_mod_cast hcast
  have hb := finite_position_block_gram_bound pos (physical_state_mass_pos V hV J ell).le
    kernel starts (by exact_mod_cast hD : (0 : ℤ) < D) f₀ g₀ hfs hk hM hmax hR
  have hr := physical_root_moment_re_eq_fiber_gram V hV patterns C q ζ k K starts R b (by omega)
  dsimp only at hr
  have hsum : (starts.card : ℝ) * (physicalRootMoment V patterns C q
      (fun j i => if j % 2 = 0 then -ζ i else ζ i)
      (fun j i => if j % 2 = 0 then -k i else k i)
      (fun j i a c aux => if j % 2 = 0 then (starRingEnd ℂ) (K i c a aux)
        else K i a c aux) starts (2 * R - 1) b).re =
      ∑ n ∈ starts, (inner ℂ (u n) (((A * A.adjoint) ^ R) (u n))).re := by
    by_cases hs : starts.card = 0
    · have he : starts = ∅ := Finset.card_eq_zero.mp hs
      simp only [he, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
    · have hsr : (starts.card : ℝ) ≠ 0 := by exact_mod_cast hs
      have hh := (eq_div_iff hsr).mp hr
      rw [mul_comm] at hh
      exact hh
  change _ ≤ _ * _ * _ * (∑ n ∈ starts,
    (inner ℂ (u n) (((A * A.adjoint) ^ R) (u n))).re) ^ (1 / (2 * (R : ℝ))) at hb
  rw [← hsum] at hb
  simpa only [physicalEndpointVector, physicalHilbertOperator, positions, pos, kernel, f₀, g₀,
    Int.toNat_natCast] using hb
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_congruence_character_indicator {q : ℕ} [NeZero q]
    (m m' : ℕ) (hm' : m'.Coprime q) :
    (if Nat.ModEq q m m' then (1 : ℂ) else 0) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * conj (χ (m' : ZMod q)) := by
  classical
  have hu : IsUnit (m' : ZMod q) := (ZMod.isUnit_iff_coprime m' q).mpr hm'
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (m : ZMod q)
  have hsum : (∑ χ : DirichletCharacter ℂ q,
      χ (m : ZMod q) * conj (χ (m' : ZMod q))) =
      if Nat.ModEq q m m' then (q.totient : ℂ) else 0 := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, χ (m' : ZMod q)⁻¹ * χ (m : ZMod q) := by
        apply sum_congr rfl
        intro χ hχ
        rw [character_conj_apply_unit χ hu, mul_comm]
      _ = _ := by
        rw [hs]
        congr 1
        rw [ZMod.natCast_eq_natCast_iff]
        exact propext Nat.ModEq.comm
  rw [hsum]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  split_ifs <;> simp [hφ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_congruence_character_sum {q : ℕ} [NeZero q]
    {ι : Type*} (S : Finset ι) (m m' : ι → ℕ) (f : ι → ℂ)
    (hm' : ∀ x ∈ S, (m' x).Coprime q) :
    (∑ x ∈ S with Nat.ModEq q (m x) (m' x), f x) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ x ∈ S, f x * χ (m x : ZMod q) * conj (χ (m' x : ZMod q)) := by
  classical
  rw [sum_filter]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  calc
    (if Nat.ModEq q (m x) (m' x) then f x else 0) =
        f x * (if Nat.ModEq q (m x) (m' x) then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    _ = _ := by
      rw [typeII_congruence_character_indicator (m x) (m' x) (hm' x hx)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro χ hχ
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_signed_congruence_iff {k : ℤ} {m m' : ℕ} :
    Int.ModEq (2 * |k|) (m : ℤ) (m' : ℤ) ↔ Nat.ModEq (2 * k.natAbs) m m' := by
  have hq : ((2 * k.natAbs : ℕ) : ℤ) = 2 * |k| := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs]
  rw [← hq, Int.natCast_modEq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_rough_coprime_twice_natAbs {m : ℕ} {k : ℤ} {W : ℝ}
    (hm : 0 < m) (hk : k ≠ 0) (hW : 2 ≤ W)
    (hrough : ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hsmall : (k.natAbs : ℝ) ≤ W) : Nat.Coprime m (2 * k.natAbs) := by
  have htwo : m.Coprime 2 := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hptwo
    have hlarge := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hptwo
    have hp2' : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
    linarith
  exact htwo.mul_right (typeII_rough_coprime_natAbs hm hk hrough hsmall)
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_weighted_finite_fibers_le (T : Finset ℕ) (fibers : ℕ → Finset ℕ)
    (a : ℕ → ℝ) (F : ℕ → ℕ → ℂ) (M : ℝ)
    (ha : ∀ u ∈ T, 0 ≤ a u) (hF : ∀ u ∈ T, ∀ m ∈ fibers u, ‖F u m‖ ≤ M) :
    ‖∑ u ∈ T, (a u : ℂ)*∑ m ∈ fibers u, F u m‖ ≤
      M*(∑ u ∈ T, a u*((fibers u).card : ℝ)) := by
  calc
    _ ≤ ∑ u ∈ T, ‖(a u : ℂ)*∑ m ∈ fibers u, F u m‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ T, a u*(((fibers u).card : ℝ)*M) := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha u hu)]
      apply mul_le_mul_of_nonneg_left _ (ha u hu)
      calc
        _ ≤ ∑ m ∈ fibers u, ‖F u m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ fibers u, M := sum_le_sum (fun m hm => hF u hu m hm)
        _ = _ := by simp
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_candidate_remaining_coefficient_le_divisors {c L : ℝ} {r jStar : ℕ}
    (hcL : 0 ≤ c*L) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ)
    (htwist : ∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot → ‖twist slot p‖ ≤ 1)
    (h : ℕ) (hh : h ≠ 0) :
    ‖candidateRemainingComplexCoefficient c L r jStar take twist h‖ ≤ (h.divisors.card : ℝ) := by
  apply (norm_candidate_remaining_coefficient_le_rough_divisors hcL hr hj take hkeep twist htwist h).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hh⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_separated_coefficients_polynomial_bound
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ,
      ∀ hj : jStar ∈ candidateQIndices c L,
      ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
      ∀ hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false,
      ∀ twist : (candidateQIndices c L) × Fin r → ℕ → ℂ,
      (∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot → ‖twist slot p‖ ≤ 1) →
      (∀ e : ℕ, ‖candidateTakenComplexCoefficient c L r jStar take twist e‖ ≤ L^C) ∧
      (∀ q : ℕ, ‖candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist q‖ ≤ 1) ∧
      (∀ h : ℕ, ‖candidateRemainingComplexCoefficient c L r jStar take twist h‖ ≤
        (((candidateRoughBand c L jStar).filter (fun p => p ∣ h)).card : ℝ)) := by
  obtain ⟨C, hC, hpoly⟩ := exists_candidate_factorial_normalization_polynomial_bound hc r
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpoly, eventually_ge_atTop (0 : ℝ)] with L hpoly hL
  intro jStar hj take hkeep twist htwist
  have hcL : 0 ≤ c*L := mul_nonneg hc.le hL
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact (norm_candidate_taken_coefficient_le_factorial_pow hcL hr hj take hkeep twist htwist e).trans hpoly
  · intro q
    exact norm_candidate_residual_prime_coefficient_le_one hcL hr hj take hkeep twist htwist q
  · intro h
    exact norm_candidate_remaining_coefficient_le_rough_divisors hcL hr hj take hkeep twist htwist h
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForest_low_rank_power_saving {m : ℕ} (F : BirthForestCode m → ℂ)
    (r₀ N : ℕ) {L H G Cv Ca M Ch E : ℝ}
    (hL : 2 ≤ L) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ G + Ca + M)
    (hm : (m : ℝ) ≤ L ^ M) (hHb : H ≤ L ^ Ch)
    (hfixed : Cv + Ch + M + 1 ≤ (N : ℝ) / 2)
    (haffected : 2 * r₀ * (G + Ca + M) ≤ (N : ℝ) / 2)
    (hgain : E + Cv + 1 ≤ G)
    (hF : ∀ code, birthForestRank code < r₀ →
      ‖F code‖ ≤ H * L ^ ((-G + Cv) * N + Cv +
        2 * birthForestRank code * (G + Ca))) :
    ‖∑ code ∈ (univ : Finset (BirthForestCode m)).filter
        (fun code => birthForestRank code < r₀),
      (-1 : ℂ) ^ birthForestRank code * F code‖ ≤ L ^ (-(E * N)) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ L ^ M := Real.one_le_rpow hL1 hM
  have hm1 : (m : ℝ) + 1 ≤ L ^ (M + 1) := by
    calc
      (m : ℝ) + 1 ≤ L ^ M + L ^ M := add_le_add hm hM1
      _ ≤ L ^ M * L := by nlinarith [Real.rpow_pos_of_pos hL0 M]
      _ = L ^ (M + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]
  apply (birthForest_low_rank_power_bound F r₀ hL1 hH hD hm hF).trans
  calc
    _ ≤ L ^ (M + 1) * L ^ Ch *
        L ^ ((-G + Cv) * N + Cv + 2 * r₀ * (G + Ca + M)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hL0 _).le
      exact mul_le_mul hm1 hHb hH (Real.rpow_pos_of_pos hL0 _).le
    _ = L ^ ((-G + Cv) * N + Cv + Ch + M + 1 +
        2 * r₀ * (G + Ca + M)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      ring
    _ ≤ L ^ (-(E * N)) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      have hg := mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      nlinarith
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_forest_encoding_iff {m : ℕ} {α : Type*}
    (performed : Fin m → Prop) (label : Fin m → Option α)
    (hp : ∀ i, performed i → (label i).isSome = true)
    (encode : α → ℤ) (hinj : Function.Injective encode) (code : BirthForestCode m) :
    birthForestCompatible performed (fun i => ((label i).map encode).getD 0) code ↔
      birthForestCompatible performed label code := by
  apply forall_congr'
  intro j
  cases code j with
  | none => rfl
  | some i =>
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    constructor <;> rintro ⟨hi, hj, he⟩
    · exact ⟨hi, hj, (optional_encoded_eq_iff encode hinj _ _ (hp _ hi) (hp _ hj)).mp he⟩
    · exact ⟨hi, hj, (optional_encoded_eq_iff encode hinj _ _ (hp _ hi) (hp _ hj)).mpr he⟩
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_weight_eq_product (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R : ℝ) (take : Fin n → Bool) :
    smoothAllocationWeight n v s active R take =
      ∏ i, smoothSlotTransition (v i) (s i) (allocationPrefixResidual v R take i)
        (active i) (take i) := by
  induction n generalizing R with
  | zero => simp [smoothAllocationWeight,Fintype.prod_empty]
  | succ n ih =>
    rw [smoothAllocationWeight, Fin.prod_univ_succ, allocation_prefix_zero, ih]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [allocation_prefix_succ]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def compactSlotTransition (A v s R : ℝ) (active take : Bool) : ℝ :=
  if active then typeIISmoothCutoff A take ((R-v)/s) else if take then 0 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def compactAllocationWeight (A : ℝ) (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R : ℝ) (take : Fin n → Bool) : ℝ :=
  ∏ i, compactSlotTransition A (v i) (s i) (allocationPrefixResidual v R take i) (active i) (take i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_slot_transition_bounds (A v s R : ℝ) (active take : Bool) :
    0 ≤ compactSlotTransition A v s R active take ∧
      compactSlotTransition A v s R active take ≤ smoothSlotTransition v s R active take := by
  cases active
  · cases take <;> simp [compactSlotTransition, smoothSlotTransition, smoothSlotTakeProbability]
  · have hr := typeII_smooth_rho_bounds A ((R-v)/s)
    have ht := smooth_slot_transition_nonneg v s R true take
    have he : compactSlotTransition A v s R true take =
        typeIISmoothRho A ((R-v)/s)*smoothSlotTransition v s R true take := by
      cases take <;> simp [compactSlotTransition, typeIISmoothCutoff,
        smoothSlotTransition, smoothSlotTakeProbability]
    rw [he]
    refine ⟨mul_nonneg hr.1 ht, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_slot_transition_eq {A v s R : ℝ} (active take : Bool)
    (harg : active = true → (R-v)/s ∈ Set.Icc (-A) A) :
    compactSlotTransition A v s R active take = smoothSlotTransition v s R active take := by
  cases active
  · cases take <;> simp [compactSlotTransition, smoothSlotTransition, smoothSlotTakeProbability]
  · have h := typeII_smooth_cutoff_eq_transition take (harg rfl)
    cases take <;> simpa only [compactSlotTransition, smoothSlotTransition, smoothSlotTakeProbability,
      Bool.false_eq_true, if_false, if_true] using h
section
variable
  (A : ℝ)
  (n : ℕ)
  (v s : Fin n → ℝ)
  (active : Fin n → Bool)
  (R : ℝ)
include A n v s active R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_allocation_weight_bounds  (take : Fin n → Bool) :
    0 ≤ compactAllocationWeight A n v s active R take ∧
      compactAllocationWeight A n v s active R take ≤ smoothAllocationWeight n v s active R take := by
  constructor
  · exact prod_nonneg (fun i _ => (compact_slot_transition_bounds _ _ _ _ _ _).1)
  · rw [smooth_allocation_weight_eq_product]
    exact prod_le_prod₀ (fun i _ => (compact_slot_transition_bounds _ _ _ _ _ _).1)
      (fun i _ => (compact_slot_transition_bounds _ _ _ _ _ _).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_allocation_total_mass_le_one  :
    (∑ take, compactAllocationWeight A n v s active R take) ≤ 1 := by
  rw [← smooth_allocation_total_mass n v s active R]
  exact sum_le_sum (fun take _ => (compact_allocation_weight_bounds A n v s active R take).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_allocation_eq_of_args  (take : Fin n → Bool)
    (harg : ∀ i, active i = true →
      (allocationPrefixResidual v R take i-v i)/s i ∈ Set.Icc (-A) A) :
    compactAllocationWeight A n v s active R take = smoothAllocationWeight n v s active R take := by
  rw [smooth_allocation_weight_eq_product]
  exact prod_congr rfl (fun i _ => compact_slot_transition_eq (active i) (take i) (harg i))
end
end Bounty
end
section
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_schwartz_tsupport_subset (A : ℝ) (p : Fin 4 → ℝ) :
    tsupport (typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3)) ⊆
      tsupport (typeIIThreeLocalizer A) := by
  apply (tsupport_comp_subset (g := fun x : ℝ => (x : ℂ)) (by simp)
    (typeIIPulledCutoff A (p 0) (p 1) (p 2) (p 3))).trans
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_support_radius (A : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : Fin 4 → ℝ,
      tsupport (typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3)) ⊆
        Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := (typeII_three_localizer_hasCompactSupport A).isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro p
  exact (typeII_pulled_schwartz_tsupport_subset A p).trans
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_derivative_polynomial_bound {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (p : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ‖iteratedFDeriv ℝ n (typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3)) x‖ ≤
        C * (1 + ‖p‖) ^ d := by
  have hG : Function.HasTemperateGrowth
      (fun y : (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 3) => (typeIIPulledJoint A y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (typeII_pulled_joint_hasTemperateGrowth A)
  obtain ⟨d, C, hC, hb⟩ := hG.norm_iteratedFDeriv_le_uniform n
  obtain ⟨R, hR0, hR⟩ := typeII_pulled_support_radius A
  refine ⟨d, C * (1 + R) ^ d, mul_nonneg hC (pow_nonneg (by linarith) _), ?_⟩
  intro p x
  by_cases hx : x ∈ Metric.closedBall 0 R
  · have hfun : (fun x : EuclideanSpace ℝ (Fin 3) => (typeIIPulledJoint A (p, x) : ℂ)) =
        (typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3) : EuclideanSpace ℝ (Fin 3) → ℂ) := by
      funext y
      change (typeIIPulledJoint A (p, y) : ℂ) = (typeIIPulledCutoff A (p 0) (p 1) (p 2) (p 3) y : ℂ)
      rw [typeII_pulled_joint_eq hA]
    have hslice := norm_iteratedFDeriv_slice_le hG.1 p x n
    rw [hfun] at hslice
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hbase : 1 + ‖(p, x)‖ ≤ (1 + R) * (1 + ‖p‖) := by
      rw [Prod.norm_def]
      have hm : max ‖p‖ ‖x‖ ≤ ‖p‖ + R := max_le (by linarith) (by linarith [norm_nonneg p])
      nlinarith [norm_nonneg p]
    calc
      _ ≤ C * (1 + ‖(p, x)‖) ^ d := hslice.trans (hb n le_rfl (p, x))
      _ ≤ C * ((1 + R) * (1 + ‖p‖)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) hC
      _ = _ := by rw [mul_pow]; ring
  · have hz : iteratedFDeriv ℝ n (typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3)) x = 0 := by
      apply Function.notMem_support.mp
      intro hs
      exact hx (hR p (support_iteratedFDeriv_subset n hs))
    rw [hz, norm_zero]
    positivity
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIInvariantEndpoint (P M R C : Finset ℕ)
    (A c : ℕ → ℂ) (t σ : ℝ) (v : ℕ) : ℂ :=
  invariantTripleEndpoint P
    (fun m => if m ∈ M then A m * typeIIPhase t m else 0)
    (fun p => if p ∈ R then typeIIPhase (-σ) p else 0)
    (fun r => if r ∈ C then conj (c r) else 0) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_invariant_endpoint_unmask_coefficients
    (P M R C : Finset ℕ) (A c : ℕ → ℂ) (t σ : ℝ)
    (hA : ∀ m, m ∉ M → A m=0) (hc : ∀ r, r ∉ C → c r=0) (v : ℕ) :
    typeIIInvariantEndpoint P M R C A c t σ v =
      invariantTripleEndpoint P (fun m => A m * typeIIPhase t m)
        (fun p => if p ∈ R then typeIIPhase (-σ) p else 0) (fun r => conj (c r)) v := by
  have hfirst : (fun m => if m ∈ M then A m * typeIIPhase t m else 0) =
      (fun m => A m * typeIIPhase t m) := by
    funext m
    by_cases hm : m ∈ M
    · simp only [hm, if_true]
    · simp only [hm, if_false, hA m hm, zero_mul]
  have hlast : (fun r => if r ∈ C then conj (c r) else 0) = (fun r => conj (c r)) := by
    funext r
    by_cases hr : r ∈ C
    · simp only [hr, if_true]
    · simp only [hr, if_false, hc r hr, map_zero]
  unfold typeIIInvariantEndpoint
  rw [hfirst, hlast]
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateResidualPrimeSupport (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card * r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false) : Finset ℕ :=
  orderedSlotProductSupport
    (fun slot : {slot : CandidateRemainingSlot c L r take //
      slot ≠ candidateRemainingRoughSlot c L r jStar hr hj take hkeep} =>
      candidateQSlotChoices c L r jStar slot.val.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_remaining_eq_typeIIRoughConvolution (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card * r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ)
    (hphase : ∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) (n : ℕ) :
    candidateRemainingComplexCoefficient c L r jStar take twist n =
      typeIIRoughConvolution (candidateRoughBand c L jStar)
        (candidateResidualPrimeSupport c L r jStar hr hj take hkeep) σ
        (candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist) n := by
  classical
  rw [candidate_remaining_rough_convolution c L r jStar hr hj take hkeep twist n]
  unfold typeIIRoughConvolution candidateResidualPrimeSupport
  conv_rhs => rw [← sum_attach]
  apply sum_congr
  · ext p
    simp only [mem_univ, mem_attach]
  · intro p _
    rw [hphase p.val p.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_residual_prime_coefficient_eq_zero_of_not_mem
    (c L : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card * r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) {n : ℕ}
    (hn : n ∉ candidateResidualPrimeSupport c L r jStar hr hj take hkeep) :
    candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist n = 0 := by
  unfold candidateResidualPrimeCoefficient
  rw [ordered_slot_complex_weight_support _ _ hn, zero_div]
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_divisor_cross_mass_le (T : Finset ℕ) (N : ℕ)
    (hN : ∀ u ∈ T, 2*u+1 ≤ N) :
    (∑ u ∈ T, (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) ≤
      (N : ℝ) * (1 + log N) ^ 15 := by
  have h := divisor_square_cross_moment T (fun u => u) (fun u => 2*u+1) N N
    (fun _ _ _ _ h => h) (by intro a _ b _ h; dsimp at h; omega)
    (fun u hu => by have := hN u hu; omega) hN
  have hpos : 0 ≤ (N : ℝ) * (1 + log N)^15 := by positivity
  rw [← sq, sq_sqrt hpos] at h
  apply le_trans ?_ h
  apply sum_le_sum
  intro u _
  have hp := Nat.le_mul_self (u.divisors.card * (2*u+1).divisors.card)
  have hp' : (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) ≤
      ((u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) *
        ((u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) := by exact_mod_cast hp
  nlinarith only [hp']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_arithmetic_window_divisor_cross_mass :
    ∀ᶠ L : ℝ in atTop,
      (∑ u ∈ arithmeticProductWindow 1 (exp L),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) ≤ exp L * L^(16 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (33*(2+log 33)^15 : ℝ)] with L hL hK
  have hL0 : 0 < L := by linarith
  have hE : 1 ≤ exp L := one_le_exp hL0.le
  let N : ℕ := ⌊33*exp L⌋₊
  have hN0 : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNle : (N : ℝ) ≤ 33*exp L := Nat.floor_le (by positivity)
  have hlog : 1+log N ≤ (2+log 33)*L := by
    have hh := log_le_log hNpos hNle
    rw [log_mul (by norm_num : (33 : ℝ) ≠ 0) (exp_ne_zero L), log_exp] at hh
    have h33 : 0 ≤ log 33 := log_nonneg (by norm_num)
    nlinarith
  have hmass := shifted_divisor_cross_mass_le (arithmeticProductWindow 1 (exp L)) N
    (by
      intro u hu
      have huhi : (u : ℝ) ≤ 16*exp L := by
        simpa only [one_mul] using ((mem_arithmeticProductWindow_iff one_ne_zero (exp L)).mp hu).2
      apply Nat.le_floor
      push_cast
      linarith)
  calc
    _ ≤ (N : ℝ) * (1+log N)^15 := hmass
    _ ≤ (33*exp L) * ((2+log 33)*L)^15 :=
      mul_le_mul hNle (pow_le_pow_left₀ (by positivity) hlog 15) (by positivity) (by positivity)
    _ = (33*(2+log 33)^15) * exp L * L^15 := by rw [mul_pow]; ring
    _ ≤ L * exp L * L^15 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (exp_pos _).le) (pow_nonneg hL0.le _)
    _ = exp L * L^(16 : ℝ) := by norm_num only [rpow_ofNat]; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_free_complex_product_reindex (P A B : Finset ℕ)
    (hA : ∀ p ∈ A, p ∈ Nat.factoredNumbers P)
    (hB : ∀ n ∈ B, n ≠ 0 ∧ Disjoint n.primeFactors P)
    (W Q F : ℕ → ℂ) :
    (∑ p ∈ A, ∑ n ∈ B, W p * Q n * F (p * n)) =
      ∑ h ∈ (A ×ˢ B).image (fun z => z.1 * z.2),
        W (primePoolPart P h) * Q (primePoolFreePart P h) * F h := by
  classical
  have hinj : Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) (↑(A ×ˢ B) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hxp, hxn⟩ := mem_product.mp hx
    obtain ⟨hyp, hyn⟩ := mem_product.mp hy
    obtain ⟨hp, hn⟩ := supported_free_product_unique (hA _ hxp) (hB _ hxn).1 (hB _ hxn).2
      (hA _ hyp) (hB _ hyn).1 (hB _ hyn).2 hxy
    exact Prod.ext hp hn
  rw [sum_image hinj, sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro n hn
  rw [primePoolPart_mul_of_free (hA _ hp) (hB _ hn).1 (hB _ hn).2,
    primePoolFreePart_mul_of_free (hA _ hp) (hB _ hn).1 (hB _ hn).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRetainedComplexCoefficient (c L q : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card * r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (h : ℕ) : ℂ :=
  (markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
    (fun j => ∑ p ∈ candidatePBand (c * L) j, 1 / (p : ℝ)) (fun _ => 1) (h : ℤ) : ℂ) *
      candidateRemainingComplexCoefficient c L r jStar take twist
        (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c * L))) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_retained_convolution {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ)
      (take : Fin ((candidateQIndices c L).card * r) → Bool)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (S : Finset ℕ),
      (∀ p ∈ S, p ∈ Nat.factoredNumbers
        ((candidatePIndices c L).biUnion (candidatePBand (c * L)))) → ∀ F : ℕ → ℂ,
      (∑ p ∈ S, ∑ n ∈ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
        (candidatePWeight c L q p : ℂ) *
          candidateRemainingComplexCoefficient c L r jStar take twist n * F (p * n)) =
      ∑ h ∈ (S ×ˢ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val)).image
          (fun z => z.1 * z.2), candidateRetainedComplexCoefficient c L q r jStar take twist h * F h := by
  filter_upwards [eventually_candidate_remaining_support_free hc] with L hfree
  intro q r jStar take twist S hS F
  classical
  rw [supported_free_complex_product_reindex _ S _ hS (hfree r jStar take)]
  apply sum_congr rfl
  intro h hh
  obtain ⟨pn, hpn, rfl⟩ := mem_image.mp hh
  obtain ⟨hp, hn⟩ := mem_product.mp hpn
  obtain ⟨hn0, hnfree⟩ := hfree r jStar take pn.2 hn
  have hp0 := Nat.ne_zero_of_mem_factoredNumbers (hS _ hp)
  rw [primePoolPart_mul_of_free (hS _ hp) hn0 hnfree,
    primePoolFreePart_mul_of_free (hS _ hp) hn0 hnfree]
  unfold candidateRetainedComplexCoefficient
  rw [candidate_marked_weight_mul_of_free c L q hn0 hnfree pn.1,
    primePoolFreePart_mul_of_free (hS _ hp) hn0 hnfree,
    candidate_P_weight_eq_marked c L q hp0]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_product_subset_concentration {α : Type*} [DecidableEq α]
    (S : Finset α) (f g : α → ℕ) (N : ℕ)
    (hf : Set.InjOn f S) (hg : Set.InjOn g S)
    (hNf : ∀ x ∈ S, f x ≤ N) (hNg : ∀ x ∈ S, g x ≤ N) :
    (∑ x ∈ S, ((f x).divisors.card : ℝ) * ((g x).divisors.card : ℝ)) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 15) := by
  have hmoment := divisor_square_cross_moment S f g N N hf hg hNf hNg
  rw [Real.mul_self_sqrt (by positivity)] at hmoment
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ))
    (fun x => ((f x).divisors.card : ℝ) * ((g x).divisors.card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmoment) (Real.sqrt_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_divisor_subset_concentration (S : Finset ℕ) (N : ℕ)
    (hN : ∀ u ∈ S, 2 * u + 1 ≤ N) :
    (∑ u ∈ S, (u.divisors.card : ℝ) * ((2 * u + 1).divisors.card : ℝ)) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 15) := by
  apply divisor_product_subset_concentration S (fun u => u) (fun u => 2 * u + 1) N
  · intro a _ b _ hab
    exact hab
  · intro a _ b _ hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega
  · intro u hu
    have := hN u hu
    omega
  · exact hN
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinPhase (v t : ℝ) : ℂ :=
  Complex.exp ((v * Real.log t : ℝ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phase_norm (v t : ℝ) : ‖physicalMellinPhase v t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phase_conj (v t : ℝ) :
    (starRingEnd ℂ) (physicalMellinPhase v t) = physicalMellinPhase (-v) t := by
  unfold physicalMellinPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, Complex.ofReal_neg]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phase_ratio (v n Z : ℝ) (D : ℕ)
    (hn : n ≠ 0) (hZ : Z ≠ 0) (hD : D ≠ 0) :
    physicalMellinPhase v (n / Z) * physicalPhase (-v) D =
      physicalMellinPhase v (n / (Z * D)) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  unfold physicalMellinPhase physicalPhase
  rw [← Complex.exp_add, Real.log_div hn hZ,
    Real.log_div hn (mul_ne_zero hZ hDr), Real.log_mul hZ hDr]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phase_integrable (ρ : ℝ → ℂ) (ν : ℝ → ℝ)
    (hρ : Integrable ρ) (hν : Continuous ν) (t : ℝ) :
    Integrable (fun v => ρ v * physicalMellinPhase (ν v) t) := by
  have hc : Continuous (fun v => physicalMellinPhase (ν v) t) := by
    unfold physicalMellinPhase
    fun_prop
  exact hρ.mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v => (physical_mellin_phase_norm (ν v) t).le))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Events
variable {J K G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → G → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationParameterEventEquiv
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullPermutationMixedEvent n S B A Δ D tag x ≃
      FullPermutationMixedEvent n S B A Δ' D' tag x :=
  match tag with
  | none => Equiv.refl _
  | some (.inl _) => Equiv.refl _
  | some (.inr k) => fullActiveParameterEventEquiv n (S k) B (A k)
      (Δ k) (Δ' k) (D k) (D' k) (hΔ k) (hD k) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_target
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x) :
    fullPermutationMixedEventTarget n S B A Δ' D' tag x
        (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) =
      fullPermutationMixedEventTarget n S B A Δ D tag x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr k =>
      exact full_active_parameter_target n (S k) B (A k)
        (Δ k) (Δ' k) (D k) (D' k) (hΔ k) (hD k) x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_weight [Fintype G] [DecidableEq G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x) :
    fullPermutationMixedEventWeight n S B A Δ' D' ω μ q ρ V tag x
        (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) =
      fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr k =>
      exact full_active_parameter_weight n (S k) B (A k)
        (Δ k) (Δ' k) (D k) (D' k) (hΔ k) (hD k) (ω k) μ ρ V x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationParameterPathEquiv (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FiniteEventPath (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x ≃
    FiniteEventPath (FullPermutationMixedEvent n S B A Δ' D')
      (fullPermutationMixedEventTarget n S B A Δ' D') steps x :=
  finiteEventPathEquiv _ _ _ _ id
    (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD)
    (fun tag x e => (full_permutation_parameter_target n S B A Δ Δ' D D' hΔ hD tag x e).symm)
    steps x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_path_terminal (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x) :
    finiteEventPathTerminal _ (fullPermutationMixedEventTarget n S B A Δ' D') steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) =
      finiteEventPathTerminal _ (fullPermutationMixedEventTarget n S B A Δ D) steps x p :=
  finite_event_path_equiv_terminal _ _ _ _ id _ _ steps x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_path_weight [Fintype G] [DecidableEq G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x) :
    finiteEventPathWeight _ (fullPermutationMixedEventTarget n S B A Δ' D')
        (fullPermutationMixedEventWeight n S B A Δ' D' ω μ q ρ V) steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) =
      finiteEventPathWeight _ (fullPermutationMixedEventTarget n S B A Δ D)
        (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x p :=
  finite_event_path_equiv_weight _ _ _ _ id _ _ _ _
    (full_permutation_parameter_weight n S B A Δ Δ' D D' hΔ hD ω μ q ρ V) steps x p
end Events
end Bounty
end
section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowLogLocalizer (s : ℝ) : ℝ :=
  Real.smoothTransition (s + 1) * Real.smoothTransition (Real.log 16 + 1 - s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowLogCutoff (r s : ℝ) : ℝ :=
  typeIIWindowLogLocalizer s * Real.smoothTransition (r * (Real.exp s - 1)) *
    Real.smoothTransition (r * (16 - Real.exp s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowLogJoint (y : ℝ × ℝ) : ℝ :=
  typeIIWindowLogLocalizer y.2 *
    Real.smoothTransition (y.1 * (typeIITameExp (Real.log 16 + 1) y.2 - 1)) *
    Real.smoothTransition (y.1 * (16 - typeIITameExp (Real.log 16 + 1) y.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_localizer_eq_one {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.log 16)) :
    typeIIWindowLogLocalizer s = 1 := by
  rw [typeIIWindowLogLocalizer, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2]), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_localizer_eq_zero {s : ℝ}
    (hs : s ∉ Set.Icc (-1) (Real.log 16 + 1)) : typeIIWindowLogLocalizer s = 0 := by
  by_cases hlo : s < -1
  · rw [typeIIWindowLogLocalizer, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hhi : Real.log 16 + 1 < s := lt_of_not_ge (fun h => hs ⟨le_of_not_gt hlo, h⟩)
    rw [typeIIWindowLogLocalizer, Real.smoothTransition.zero_of_nonpos (by linarith : Real.log 16+1-s≤0), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_localizer_hasCompactSupport :
    HasCompactSupport typeIIWindowLogLocalizer :=
  HasCompactSupport.intro isCompact_Icc (fun _ hs => typeII_window_log_localizer_eq_zero hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_localizer_contDiff : ContDiff ℝ ∞ typeIIWindowLogLocalizer := by
  unfold typeIIWindowLogLocalizer
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_cutoff_contDiff (r : ℝ) : ContDiff ℝ ∞ (typeIIWindowLogCutoff r) := by
  have hl := typeII_window_log_localizer_contDiff
  unfold typeIIWindowLogCutoff
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_cutoff_hasCompactSupport (r : ℝ) :
    HasCompactSupport (typeIIWindowLogCutoff r) :=
  typeII_window_log_localizer_hasCompactSupport.mul_right.mul_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_cutoff_eq_smooth {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    typeIIWindowLogCutoff δ⁻¹ s = typeIIWindowSmooth δ (Real.exp s) := by
  have heq : typeIIWindowLogCutoff δ⁻¹ s =
      typeIIWindowLogLocalizer s * typeIIWindowSmooth δ (Real.exp s) := by
    simp only [typeIIWindowLogCutoff, typeIIWindowSmooth, div_eq_mul_inv]
    rw [mul_comm δ⁻¹ (Real.exp s - 1), mul_comm δ⁻¹ (16 - Real.exp s)]
    ring
  rw [heq]
  by_cases hz : typeIIWindowSmooth δ (Real.exp s) = 0
  · rw [hz, mul_zero]
  · have hs := typeII_window_smooth_support hδ hz
    have hlo : 0 < s := by simpa using hs.1
    have hhi : s < Real.log 16 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hs.2
    rw [typeII_window_log_localizer_eq_one ⟨hlo.le, hhi.le⟩, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_joint_hasTemperateGrowth :
    Function.HasTemperateGrowth typeIIWindowLogJoint := by
  have hr : Function.HasTemperateGrowth (fun y : ℝ × ℝ => y.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  have hs : Function.HasTemperateGrowth (fun y : ℝ × ℝ => y.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth
  have hl := (typeII_window_log_localizer_hasCompactSupport.hasTemperateGrowth
    typeII_window_log_localizer_contDiff).comp hs
  have he := (typeII_tame_exp_hasTemperateGrowth (Real.log 16 + 1)).comp hs
  have hg := smoothTransition_hasTemperateGrowth
  unfold typeIIWindowLogJoint
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_log_joint_eq (r s : ℝ) :
    typeIIWindowLogJoint (r, s) = typeIIWindowLogCutoff r s := by
  by_cases hz : typeIIWindowLogLocalizer s = 0
  · simp only [typeIIWindowLogJoint, typeIIWindowLogCutoff, hz, zero_mul]
  · have hs : s ∈ Set.Icc (-1) (Real.log 16 + 1) :=
      by_contra (fun h => hz (typeII_window_log_localizer_eq_zero h))
    have hp : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hb : |s| ≤ 2 * (Real.log 16 + 1 + 1) :=
      abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [typeIIWindowLogJoint, typeIIWindowLogCutoff, typeII_tame_exp_eq hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowLogSchwartz (r : ℝ) : SchwartzMap ℝ ℂ :=
  ((typeII_window_log_cutoff_hasCompactSupport r).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (typeII_window_log_cutoff_contDiff r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowFourier (r : ℝ) : SchwartzMap ℝ ℂ := 𝓕 (typeIIWindowLogSchwartz r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_integrable (r : ℝ) : Integrable (typeIIWindowFourier r) :=
  (typeIIWindowFourier r).integrable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_inversion (r s : ℝ) :
    (typeIIWindowLogCutoff r s : ℂ) =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * s : ℝ) : ℂ) * Complex.I) *
        typeIIWindowFourier r ξ := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ => f s)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ)
      (typeIIWindowLogSchwartz r))
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ) * Complex.I) •
    typeIIWindowFourier r ξ) = (typeIIWindowLogCutoff r s : ℂ) at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_square_energy
    (Q P : Finset ℕ) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (hP : ∀ p ∈ P, p ∈ Nat.factoredNumbers Q)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S.filter (fun n => ∃ p ∈ P, p ^ 2 ∣ n),
      ‖invariantTripleEndpoint Q α β γ n‖ ^ 2) ≤
      ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
        ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  classical
  let f := fun n : ℕ => ‖invariantTripleEndpoint Q α β γ n‖ ^ 2
  have hpoint (n : ℕ) : (if ∃ p ∈ P, p ^ 2 ∣ n then f n else 0) ≤
      ∑ p ∈ P, if p ^ 2 ∣ n then f n else 0 := by
    by_cases hn : ∃ p ∈ P, p ^ 2 ∣ n
    · obtain ⟨p, hp, hpn⟩ := hn
      rw [if_pos ⟨p, hp, hpn⟩]
      calc
        f n = (if p ^ 2 ∣ n then f n else 0) := (if_pos hpn).symm
        _ ≤ _ := single_le_sum (s := P)
          (f := fun r => if r ^ 2 ∣ n then f n else 0)
          (fun r _ => by split_ifs <;> positivity) hp
    · rw [if_neg hn]
      exact sum_nonneg (fun p _ => by split_ifs <;> positivity)
  change (∑ n ∈ S.filter (fun n => ∃ p ∈ P, p ^ 2 ∣ n), f n) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ P, if p ^ 2 ∣ n then f n else 0 :=
      sum_le_sum (fun n _ => hpoint n)
    _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ^ 2 ∣ n), f n := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ P, (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 /
        (p : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hsq : p ^ 2 ∈ Nat.factoredNumbers Q := by
        simpa only [pow_two] using Nat.mul_mem_factoredNumbers (hP p hp) (hP p hp)
      simpa only [Nat.cast_pow] using
        invariant_triple_endpoint_divisible_energy Q α β γ hA hB hC hα hβ hγ
          (S.filter (fun n => p ^ 2 ∣ n)) (p ^ 2) N hsq
          (fun n hn => (mem_filter.mp hn).2)
          (fun n hn => hS n (mem_filter.mp hn).1)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro p _; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_square_error_energy
    (Q P : Finset ℕ) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (hP : ∀ p ∈ P, p ∈ Nat.factoredNumbers Q)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, n ≤ N)
    (e : ℕ → ℂ) {H : ℝ}
    (he : ∀ n ∈ S, (∀ p ∈ P, ¬ p ^ 2 ∣ n) → e n = 0)
    (hbound : ∀ n ∈ S, ‖e n‖ ≤ H * ‖invariantTripleEndpoint Q α β γ n‖) :
    (∑ n ∈ S, ‖e n‖ ^ 2) ≤
      H ^ 2 * (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
        ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
  classical
  have heq : (∑ n ∈ S, ‖e n‖ ^ 2) =
      ∑ n ∈ S.filter (fun n => ∃ p ∈ P, p ^ 2 ∣ n), ‖e n‖ ^ 2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs with hp
    · rfl
    · have hz := he n hn (by simpa only [not_exists, not_and] using hp)
      simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [heq]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => ∃ p ∈ P, p ^ 2 ∣ n),
        H ^ 2 * ‖invariantTripleEndpoint Q α β γ n‖ ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hbound n (mem_filter.mp hn).1) 2
    _ = H ^ 2 * ∑ n ∈ S.filter (fun n => ∃ p ∈ P, p ^ 2 ∣ n),
        ‖invariantTripleEndpoint Q α β γ n‖ ^ 2 := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (invariant_triple_endpoint_square_energy Q P α β γ hA hB hC hα hβ hγ hP S N hS)
      (sq_nonneg H)
end Bounty
end
section
open Classical
namespace Bounty
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonPathBornData : FullMixedCommonStepAddress M B steps → Option (FullMixedBornData n) :=
  optionalBirthExtension (fullMixedCommonStepEmbedding S B steps) (fullMixedPathBornData n S B A Δ D steps x p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonPathBirthLabel (a : FullMixedCommonStepAddress M B steps) :
    Option ((g : Fin N) × P g) :=
  (fullMixedCommonPathBornData n S B A Δ D steps x p a).map (fullMixedBornPrime n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_label_extension (a : FullMixedCommonStepAddress M B steps) :
    fullMixedCommonPathBirthLabel n S B A Δ D steps x p a =
      optionalBirthExtension (fullMixedCommonStepEmbedding S B steps)
        (fullMixedPathBirthLabel n S B A Δ D steps x p) a := optional_birth_extension_map _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_data_occurrence (i : Fin steps.length)
    (a : FullMixedCommonLocalAddress M B (steps.get i)) :
    let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x p i
    fullMixedCommonPathBornData n S B A Δ D steps x p ⟨i, a⟩ =
      fullMixedCommonEventBornData n S B A Δ D (steps.get i) e.1 e.2 a := by
  exact optional_birth_extension_sigma (fun i => fullMixedCommonLocalEmbedding S B (steps.get i))
    (fullMixedPathBornData n S B A Δ D steps x p) i a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_label_occurrence (i : Fin steps.length)
    (a : FullMixedCommonLocalAddress M B (steps.get i)) :
    let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x p i
    fullMixedCommonPathBirthLabel n S B A Δ D steps x p ⟨i, a⟩ =
      fullMixedCommonEventBirthLabel n S B A Δ D (steps.get i) e.1 e.2 a := by
  unfold fullMixedCommonPathBirthLabel fullMixedCommonEventBirthLabel
  rw [full_mixed_common_path_data_occurrence]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_distinct_iff :
    (∀ a b z, fullMixedCommonPathBirthLabel n S B A Δ D steps x p a = some z →
      fullMixedCommonPathBirthLabel n S B A Δ D steps x p b = some z → a = b) ↔
    (∀ a b z, fullMixedPathBirthLabel n S B A Δ D steps x p a = some z →
      fullMixedPathBirthLabel n S B A Δ D steps x p b = some z → a = b) := by
  simp only [full_mixed_common_path_label_extension]
  exact optional_birth_extension_distinct_iff _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_all_labels_iff (Q : ((g : Fin N) × P g) → Prop) :
    (∀ a z, fullMixedCommonPathBirthLabel n S B A Δ D steps x p a = some z → Q z) ↔
      (∀ a z, fullMixedPathBirthLabel n S B A Δ D steps x p a = some z → Q z) := by
  simp only [full_mixed_common_path_label_extension]
  exact optional_birth_extension_all_iff _ _ _
end Path
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def factorizationAbsoluteMass (M H : Finset ℕ) (α a : ℕ → ℂ) (z : ℕ) : ℝ :=
  ∑ v ∈ (M ×ˢ H).filter (fun v => v.1*v.2 = z), ‖α v.1 * a v.2‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_absolute_mass_nonneg (M H : Finset ℕ) (α a : ℕ → ℂ) (z : ℕ) :
    0 ≤ factorizationAbsoluteMass M H α a z := sum_nonneg (fun _ _ => norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_absolute_mass_le (M H : Finset ℕ) (α a : ℕ → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ M, ‖α m‖ ≤ A)
    (ha : ∀ h ∈ H, h ≠ 0 → ‖a h‖ ≤ B*(h.divisors.card : ℝ))
    {z : ℕ} (hz : z ≠ 0) :
    factorizationAbsoluteMass M H α a z ≤ A*B*(z.divisors.card : ℝ)^2 := by
  classical
  let S := (M ×ˢ H).filter (fun v => v.1*v.2 = z)
  have hprod (v : ℕ × ℕ) (hv : v ∈ S) : v.1*v.2 = z := (mem_filter.mp hv).2
  have hc : S.card ≤ z.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro v hv
      exact Nat.mem_divisors.mpr ⟨⟨v.2, (hprod v hv).symm⟩, hz⟩
    · intro v hv w hw heq
      apply Prod.ext heq
      have hp : v.1 ≠ 0 := by intro h; apply hz; simpa [h] using (hprod v hv).symm
      have hh : v.1*v.2 = v.1*w.2 := by
        simpa only [heq] using (hprod v hv).trans (hprod w hw).symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hh
  have hs : factorizationAbsoluteMass M H α a z ≤ (S.card : ℝ)*(A*B*(z.divisors.card : ℝ)) := by
    unfold factorizationAbsoluteMass
    calc
      _ ≤ ∑ v ∈ S, A*B*(z.divisors.card : ℝ) := by
        apply sum_le_sum
        intro v hv
        have hvp := mem_product.mp (mem_filter.mp hv).1
        have hvz : v.2 ≠ 0 := by intro h; apply hz; simpa [h] using (hprod v hv).symm
        have hd : v.2 ∣ z := ⟨v.1, by simpa [mul_comm] using (hprod v hv).symm⟩
        have hcard : (v.2.divisors.card : ℝ) ≤ z.divisors.card := by
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hz hd)
        rw [norm_mul]
        calc
          _ ≤ A*(B*(v.2.divisors.card : ℝ)) :=
            mul_le_mul (hα v.1 hvp.1) (ha v.2 hvp.2 hvz) (norm_nonneg _) hA
          _ ≤ A*(B*(z.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hB) hA
          _ = _ := by ring
      _ = _ := by simp
  calc
    _ ≤ (S.card : ℝ)*(A*B*(z.divisors.card : ℝ)) := hs
    _ ≤ (z.divisors.card : ℝ)*(A*B*(z.divisors.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_absolute_cross_moment {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f g : ι → ℕ) (N : ℕ)
    (M H : Finset ℕ) (α a : ℕ → ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ M, ‖α m‖ ≤ A)
    (ha : ∀ h ∈ H, h ≠ 0 → ‖a h‖ ≤ B*(h.divisors.card : ℝ))
    (hf : Set.InjOn f S) (hg : Set.InjOn g S)
    (hf0 : ∀ x ∈ S, f x ≠ 0) (hg0 : ∀ x ∈ S, g x ≠ 0)
    (hfN : ∀ x ∈ S, f x ≤ N) (hgN : ∀ x ∈ S, g x ≤ N) :
    (∑ x ∈ S, factorizationAbsoluteMass M H α a (f x) *
      factorizationAbsoluteMass M H α a (g x)) ≤
      (A*B)^2*(N : ℝ)*(1+log N)^15 := by
  have hmoment := divisor_square_cross_moment S f g N N hf hg hfN hgN
  have hN : 0 ≤ (N : ℝ)*(1+log N)^15 := by
    by_cases h : N = 0
    · simp [h]
    · have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
      positivity
  rw [← pow_two, sq_sqrt hN] at hmoment
  calc
    _ ≤ ∑ x ∈ S, (A*B)^2*((f x).divisors.card : ℝ)^2*((g x).divisors.card : ℝ)^2 := by
      apply sum_le_sum
      intro x hx
      calc
        _ ≤ (A*B*((f x).divisors.card : ℝ)^2)*(A*B*((g x).divisors.card : ℝ)^2) :=
          mul_le_mul (factorization_absolute_mass_le M H α a hA hB hα ha (hf0 x hx))
            (factorization_absolute_mass_le M H α a hA hB hα ha (hg0 x hx))
            (factorization_absolute_mass_nonneg M H α a (g x)) (by positivity)
        _ = _ := by ring
    _ = (A*B)^2 * ∑ x ∈ S, ((f x).divisors.card : ℝ)^2*((g x).divisors.card : ℝ)^2 := by
      rw [mul_sum]; apply sum_congr rfl; intro x hx; ring
    _ ≤ (A*B)^2*((N : ℝ)*(1+log N)^15) := mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)
    _ = _ := by ring
end Bounty
end
section
open Finset MeasureTheory
open scoped NNReal
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_kernel_unit_support (t : ℝ) (ht : 1 < |t|) :
    localMellinKernelSchwartz t = 0 := by
  change (localMellinKernel t : ℂ) = 0
  rw [local_mellin_kernel_support]
  · norm_num
  · apply lt_trans _ ht
    apply (div_lt_one (by positivity : 0 < 16*Real.pi+1)).mpr
    linarith [Real.pi_gt_three]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_local_kernel_error_bound (S : Finset ℕ) (a : ℕ → ℂ)
    {K : ℝ → ℂ} {C : ℝ≥0} (hK : LipschitzWith C K)
    (hsupp : ∀ t, 1 < |t| → K t = 0) (hS : ∀ n ∈ S, 0 < n)
    {Y H : ℝ} (hY : 0 < Y) (hH : 1 ≤ H) (hsmall : H ≤ Y/8) :
    (∫ v in Set.Icc (Y/2) (3*Y),
      ‖∑ n ∈ S, a n * (K (((n:ℝ)-v)/H) - K (v*Real.log ((n:ℝ)/v)/H))‖^2) / H^2 ≤
        (5120*(C:ℝ)^2) * (H/Y)^2 * (∑ n ∈ S, ‖a n‖^2) := by
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hi := finite_local_kernel_error_integral S a hK hsupp hS hY hHp hsmall
  apply (div_le_div_of_nonneg_right hi (sq_nonneg H)).trans
  have heq :
      ((4*H+1)*((C:ℝ)*(16*H/Y))^2*(4*H)*(∑ n ∈ S, ‖a n‖^2)) / H^2 =
        1024*(C:ℝ)^2*H*(4*H+1)/Y^2*(∑ n ∈ S, ‖a n‖^2) := by
    field_simp
    ring
  rw [heq]
  have hm : 0 ≤ ∑ n ∈ S, ‖a n‖^2 := sum_nonneg (fun n _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hm
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hY)).mpr
  nlinarith [mul_nonneg (sq_nonneg (C:ℝ)) (show 0 ≤ H*(H-1) by positivity)]
end Bounty
end
end
