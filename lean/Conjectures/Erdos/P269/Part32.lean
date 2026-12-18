import Conjectures.Erdos.P269.Part31
noncomputable section
/- Inlined local module SpectralPrimeOrbitalForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Reserve orbital separation before the lower spectral height or any source return is chosen. -/
namespace Erdos269Proof

open Filter

noncomputable def sourceForcingOrbitalCap (r : ℕ) (κ a : ℝ) : ℝ :=
  (a / (100 * (κ + 1)) / (100 * (r : ℝ))) / (64 * (κ + 1))

theorem exists_prime_forcing_rank_orbital_numerics {r d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
    (L W : List ℝ → ℝ) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a)
    (hsmall : 100 * (10 * (r : ℝ) + 3) * a < 1) :
    ∃ R : PrimeForcingRankNumerics r d κ a L W, R.ε < sourceForcingOrbitalCap r κ a := by
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hu : 0 < sourceForcingOrbitalCap r κ a := by unfold sourceForcingOrbitalCap; positivity
  obtain ⟨hc₀, hca₀, hcb, ha₀, hgap, ha₂, bands, ε, hε, hOrb, hεc, hεloss, hεa₀, hεa,
    hν, hν₁, hrem, htop, hmargin⟩ := exists_forcing_main_band_scales hr hd hdr ha hκ hu hsmall
  let B := sourceForcingCapacity r bands L W
  obtain ⟨stages, cap, hdepth, hcap, hcapA, hcapC, _, hsum, hsumE, hstage⟩ :=
    exists_forcing_source_prefix_reserve r (r + 1)
      (fun pre => (B pre).stageCost r) (fun pre => (B pre).suffixFactor)
      (fun pre => (B pre).stageCost_one_le r) (fun pre => (B pre).suffixFactor_one_le)
      ha hε hc₀ (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨bands, ε, ⟨hc₀, hca₀, hcb, ha₀, hgap, ha₂, hε, hεc, hεloss, hεa₀, hεa, hν, hν₁, hrem, htop,
    hmargin⟩, stages, hdepth, cap, hcap, hcapA, hcapC, hsum, hsumE, hstage⟩, hOrb⟩

def PrimeForcingSourceOrbitalReady (r : ℕ) (L W : List ℝ → ℝ) (κ a Cp pLimit : ℝ) : Prop :=
  ∀ i : Fin r, ∃ R : PrimeForcingRankNumerics r (i.val + 1) κ a L W,
    R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit ∧ R.ε < sourceForcingOrbitalCap r κ a

theorem PrimeForcingSourceOrbitalReady.at_rank {r d : ℕ} {low high : List ℝ → ℝ}
    {κ a Cp pLimit : ℝ} (ready : PrimeForcingSourceOrbitalReady r low high κ a Cp pLimit)
    (hd : 1 ≤ d) (hdr : d ≤ r) :
    ∃ R : PrimeForcingRankNumerics r d κ a low high,
      R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit ∧ R.ε < sourceForcingOrbitalCap r κ a := by
  let i : Fin r := ⟨d - 1, by omega⟩
  have heq : i.val + 1 = d := by dsimp [i]; omega
  let payload (k : ℕ) : Prop := ∃ R : PrimeForcingRankNumerics r k κ a low high,
    R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit ∧ R.ε < sourceForcingOrbitalCap r κ a
  exact Eq.mp (congrArg payload heq) (ready i)

theorem exists_prime_forcing_source_orbital_ready {r : ℕ} (hr : 1 ≤ r) (L W : List ℝ → ℝ)
    {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hsmall : 100 * (10 * (r : ℝ) + 3) * a < 1) :
    ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧ pLimit ≤ a / 8 ∧
      PrimeForcingSourceOrbitalReady r L W κ a Cp pLimit := by
  let ready (i : Fin r) (Ci pi : ℝ) : Prop :=
    ∃ R : PrimeForcingRankNumerics r (i.val + 1) κ a L W,
      R.profileCost = Ci ∧ R.densityLimit = pi ∧ R.ε < sourceForcingOrbitalCap r κ a
  have hready (i : Fin r) : ∃ Ci pi : ℝ, 0 ≤ Ci ∧ 0 < pi ∧ ready i Ci pi := by
    obtain ⟨R, hOrb⟩ := exists_prime_forcing_rank_orbital_numerics hr (by omega : 1 ≤ i.val + 1)
      (Nat.succ_le_of_lt i.isLt) L W hκ ha hsmall
    exact ⟨R.profileCost, R.densityLimit, R.profileCost_nonneg, R.density_pos, R, rfl, rfl, hOrb⟩
  obtain ⟨Cp, pLimit, hCp, hp, hR⟩ := exists_common_forcing_forecast_cost ready hready
  refine ⟨Cp, min pLimit (a / 8), hCp, lt_min hp (by positivity), min_le_right _ _, ?_⟩
  intro i
  obtain ⟨Ci, pi, _, _, ⟨R, rfl, rfl, hOrb⟩, hCost, hDensity⟩ := hR i
  exact ⟨R, hCost, (min_le_left _ _).trans hDensity, hOrb⟩

theorem prime_spectral_forcing_selection_of_source_orbital_ready {r degree : ℕ} (hr : 1 ≤ r)
    (p : Fin r → ℕ) (ref : Fin r) {cSpeed cLog κ C L aCap : ℝ}
    (hreserve : PrimeSpectralReservation p ref cSpeed degree)
    (hsep : PrimeLogSeparation p cLog κ) (hκ : 0 ≤ κ)
    (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap) (low high : List ℝ → ℝ) :
    ∃ (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r degree C L aCap H τ ℓ
          (fun a Cp pLimit =>
            PrimeLogSeparation p cLog κ ∧ PrimeForcingSourceOrbitalReady r low high κ a Cp pLimit),
        run.budget.p ≤ run.budget.a / 8 ∧
        h ≤ run.budget.lowerHeightCap ∧ h ≤ run.budget.μ ∧ h < τ * run.budget.p ∧
        ∃ᶠ n : ℕ in atTop,
          Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
            (spectralDyadic n) h H τ ℓ run.budget.μ (h * degree + run.budget.μ) cSpeed) := by
  apply prime_spectral_forcing_selection_of_numerical_reservation p ref hreserve hC hL haCap
    (fun _ _ _ a Cp pLimit =>
      PrimeLogSeparation p cLog κ ∧ PrimeForcingSourceOrbitalReady r low high κ a Cp pLimit)
  intro H hH j a ha haCap hsmall
  obtain ⟨Cp,pLimit,hCp,hp,hpA,hready⟩ := exists_prime_forcing_source_orbital_ready hr low high hκ ha hsmall
  exact ⟨Cp,pLimit,hCp,hp,hpA,hsep,hready⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingNumerical. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Common scalar margins for the higher-rank curvature comparison and main terminal arcs. -/
namespace Erdos269Proof

/-- Take the small main aperture before selecting any spectral interval or source forecast. -/
theorem exists_prime_forcing_numerical_cap (r κ : ℕ) {countSaving : ℝ}
    (hκ : 0 < κ) (hcount : 0 < countSaving) :
    ∃ aCap : ℝ, 0 < aCap ∧ 10 * aCap ≤ countSaving ∧
      ((r : ℝ) + 1) * aCap ≤ 1 / (κ : ℝ) := by
  have hκR : 0 < (κ : ℝ) := by exact_mod_cast hκ
  let K := (r : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let A := min (countSaving / 20) ((1 / (κ : ℝ)) / K)
  have hA : 0 < A := lt_min (by positivity) (div_pos (by positivity) hK)
  refine ⟨A, hA, ?_, ?_⟩
  · have h := min_le_left (countSaving / 20) ((1 / (κ : ℝ)) / K)
    change A ≤ countSaving / 20 at h
    linarith
  · have h := (le_div_iff₀ hK).mp (min_le_right (countSaving / 20) ((1 / (κ : ℝ)) / K))
    change A * K ≤ 1 / (κ : ℝ) at h
    simpa only [mul_comm A K] using h

namespace PrimeForcingBudget

variable {r n : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
  (budget : PrimeForcingBudget r n C Cp L aCap pCap H τ ℓ)

theorem ten_a_lt_one : 10 * budget.a < 1 := by
  have hcoeff : (10 : ℝ) ≤ 100 * (10 * (r : ℝ) + 3) := by
    linarith [Nat.cast_nonneg (α := ℝ) r]
  exact (mul_le_mul_of_nonneg_right hcoeff budget.a_pos.le).trans_lt budget.dimension_margin

theorem phase_saving_gt {h : ℝ} (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hτ : 0 < τ) (hC : 10 < C) :
    let g := h * (n : ℝ) + budget.μ
    10 * budget.a < (ℓ - g) / τ := by
  intro g
  have hsep : g + τ * C * budget.a < ℓ := (budget.margins h hh hcap).2.2.2.2.1
  have hprod := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hC budget.a_pos) hτ
  apply (lt_div_iff₀ hτ).mpr
  nlinarith only [hsep, hprod]

theorem suffix_time_phase_loss {θ ω : ℝ} (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
    (hsuffix : θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1))) :
    let loss := ((r : ℝ) - 3) * θ + ω + budget.β
    θ + ω + budget.β < budget.a ∧ loss < budget.a := by
  intro loss
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hR : 0 < (r : ℝ) + 1 := by positivity
  have hmul : ((r : ℝ) + 1) * (θ + ω) ≤ budget.a / 16 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hR)).mp hsuffix
    nlinarith only [h]
  have htime : θ + ω ≤ ((r : ℝ) + 1) * (θ + ω) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (r : ℝ) + 1 by linarith) (add_nonneg hθ hω)
  have hphase : ((r : ℝ) - 3) * θ + ω ≤ ((r : ℝ) + 1) * (θ + ω) := by
    nlinarith only [mul_nonneg hr hω, hθ]
  have happ := budget.aperture_margin
  exact ⟨by linarith [htime.trans hmul], by dsimp [loss]; linarith [hphase.trans hmul]⟩

/-- All strict margins consumed by the higher-rank initial segment comparison. -/
theorem endgame_margins {s : ℕ} (hs : 3 ≤ s)
    {h θ ω countSaving fiberSlack : ℝ} (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hτ : 0 < τ) (hC : 10 < C) (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
    (hsuffix : θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1)))
    (hcount : 10 * aCap ≤ countSaving) (hfiber : fiberSlack ≤ 1) :
    let g := h * (n : ℝ) + budget.μ
    let phaseSaving := (ℓ - g) / τ
    let loss := ((r : ℝ) - 3) * θ + ω + budget.β
    loss < 3 * budget.a ∧ 7 * budget.a + loss < 1 ∧
      7 * budget.a + loss < countSaving ∧ 7 * budget.a + loss < phaseSaving ∧
      7 * budget.a + loss < (s : ℝ) - 1 - fiberSlack := by
  intro g phaseSaving loss
  have hLoss : loss < budget.a := (budget.suffix_time_phase_loss hθ hω hsuffix).2
  have ha := budget.a_pos
  have hten : 7 * budget.a + loss < 10 * budget.a := by linarith
  have hOne : 7 * budget.a + loss < 1 := hten.trans budget.ten_a_lt_one
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨by linarith, hOne, ?_, hten.trans (budget.phase_saving_gt hh hcap hτ hC), ?_⟩
  · exact hten.trans_le ((mul_le_mul_of_nonneg_left budget.a_cap (by norm_num)).trans hcount)
  · linarith

/-- One arc saving dominates the normalized deletion loss in every admissible phase rank. -/
theorem main_terminal_arc_margins {d : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) (κ : ℕ)
    {θ ω boost γ : ℝ} (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hboost : 0 ≤ boost)
    (hsuffix : θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1)))
    (hoffset : boost + γ ≤ budget.a / (8 * ((r : ℝ) + 1)))
    (hγ : 0 ≤ γ) (hp : budget.p ≤ budget.a / 8)
    (hrotation : ((r : ℝ) + 1) * aCap ≤ 1 / (κ : ℝ)) :
    let tightWidth := ((d : ℝ) + 1) * budget.a
    let saving := ((d : ℝ) + 1 / 2) * budget.a
    let offsetLoss := ((r : ℝ) - 2) * (boost + γ)
    budget.p + θ + (budget.a + ω) * (d : ℝ) + budget.β < saving ∧
      saving + offsetLoss < tightWidth - boost ∧ saving + offsetLoss < 1 / (κ : ℝ) := by
  intro tightWidth saving offsetLoss
  have ha := budget.a_pos
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdR : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hR : 0 < (r : ℝ) + 1 := by positivity
  have hβ : budget.β ≤ budget.a / 8 := by
    have hβr := mul_le_mul_of_nonneg_right hrR budget.β_pos.le
    linarith [budget.deletion_margin, budget.ξ_pos]
  have ht₁ : ((r : ℝ) + 1) * (θ + ω) ≤ budget.a / 16 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hR)).mp hsuffix
    nlinarith only [h]
  have ht : θ + (d : ℝ) * ω ≤ budget.a / 16 := by
    apply le_trans _ ht₁
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hθ,
      mul_le_mul_of_nonneg_right hdR hω, hω]
  have hoff₁ : ((r : ℝ) + 1) * (boost + γ) ≤ budget.a / 8 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hR)).mp hoffset
    nlinarith only [h]
  have hoff : offsetLoss + boost ≤ budget.a / 8 := by
    apply le_trans _ hoff₁
    dsimp [offsetLoss]
    linarith
  have hwidth : saving + offsetLoss < tightWidth - boost := by
    dsimp [saving, tightWidth]
    nlinarith only [ha, hoff]
  have hwidthCap : tightWidth ≤ 1 / (κ : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add hdR (le_refl (1 : ℝ))) ha.le
    have h₂ := mul_le_mul_of_nonneg_left budget.a_cap hR.le
    exact h₁.trans (h₂.trans hrotation)
  refine ⟨?_, hwidth, hwidth.trans_le ((sub_le_self _ hboost).trans hwidthCap)⟩
  dsimp [saving]
  nlinarith only [ha, hp, hβ, ht]

end PrimeForcingBudget

theorem forcing_phase_error_scale {X g ℓ τ : ℝ} (hX : 0 < X) (hτ : 0 < τ) :
    X ^ (g - ℓ) = (X ^ τ) ^ (-((ℓ - g) / τ)) := by
  rw [← Real.rpow_mul hX.le]
  congr 1
  field_simp <;> ring

end Erdos269Proof

end

/- Inlined local module ForcingClockOrbitalMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The fixed orbital reserve supplies the phase tests for the realized clock word. -/
namespace Erdos269Proof

open Filter

theorem PrimeForcingRankNumerics.orbital_band_margins {r d : ℕ} {κ a : ℝ}
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ a low high)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hκ : 0 ≤ κ) (ha : 0 < a)
    (hOrb : R.ε < sourceForcingOrbitalCap r κ a) :
    let η := a / (100 * (κ + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    0 < c₀ ∧ c₀ ≤ a ∧ 0 < R.ε ∧ R.ε ≤ c₀ / (64 * (κ + 1)) ∧
      a₀ + R.ε < a ∧ a₀ < 2 * a := by
  intro η c₀ a₀
  obtain ⟨hc₀, ha₀, _, ha₀a, _, _, hε, hεc, _⟩ := R.main
  have hdR : 0 < (d : ℝ) := by exact_mod_cast zero_lt_one.trans_le hd
  have hrd : (d : ℝ) ≤ r := by exact_mod_cast hdr
  have hη : 0 < η := by unfold η; positivity
  have hdiv : c₀ ≤ η / (4 * (d : ℝ)) := by
    unfold c₀
    exact div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
  exact ⟨hc₀, ha₀.le.trans ha₀a, hε, hOrb.le, by dsimp [a₀]; linarith, by linarith⟩

theorem PrimeForcingRankNumerics.stage_orbital_losses {r d : ℕ} {κ a : ℝ}
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ a low high)
    (pre post : List ℝ) {η : ℝ} (hstage : R.stages = pre ++ η :: post) :
    let B := sourceForcingCapacity r R.bands low high
    let cost := fun pre => (B pre).stageCost r
    let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
    0 < η ∧ 0 ≤ suffix ∧
      (6 * (r : ℝ) + 1) * η + suffix < R.ε / 4 ∧ suffix + η / 40 < η := by
  intro B cost suffix
  obtain ⟨hη, hs₀, _, _, hdecay, _, _⟩ :=
    R.stopped_label_exponents (p := 0) le_rfl R.density_pos.le pre post hstage
  have hpre (history widths : List ℝ) (hp : ∀ x ∈ widths, 0 ≤ x) :
      0 ≤ adaptiveScheduleCost cost history widths := by
    induction widths generalizing history with
    | nil => simp [adaptiveScheduleCost]
    | cons x tail ih =>
      exact add_nonneg (mul_nonneg (zero_le_one.trans ((B history).stageCost_one_le r))
        (hp x List.mem_cons_self)) (ih _ (fun y hy => hp y (List.mem_cons_of_mem x hy)))
  have hpositive (x : ℝ) (hx : x ∈ R.stages) : 0 < x := by
    obtain ⟨before, after, h⟩ := List.append_of_mem hx
    exact (R.source.2.2 0 R.density_pos.le before x after h).1
  have hpre₀ := hpre [] pre (fun x hx => (hpositive x (by
    rw [hstage]
    exact List.mem_append.mpr (Or.inl hx))).le)
  have htotal : adaptiveScheduleCost cost [] R.stages < R.ε / 4 := R.source.2.1
  rw [hstage, adaptiveScheduleCost_append, List.nil_append, adaptiveScheduleCost] at htotal
  have hraw : 6 * (r : ℝ) + 1 ≤ cost pre := by
    have h := (B pre).clock_and_guard_cost_le r
    have hrad : 0 ≤ (B pre).radiusCost r := by
      unfold SourceForcingPrefixCapacity.radiusCost
      positivity
    dsimp [cost]
    linarith only [h, hrad, Nat.cast_nonneg (α := ℝ) r]
  refine ⟨hη, hs₀, ?_, by linarith only [hη, hdecay]⟩
  have h := mul_le_mul_of_nonneg_right hraw hη.le
  change _ + adaptiveScheduleCost cost (pre ++ [η]) post < _
  linarith only [h, htotal, hpre₀]

/-- Absorb the multiplier band and the constant number of returns in the half-band power. -/
theorem eventually_forcing_orbital_absorb_polylog {ε loss C exponent : ℝ}
    (hε : 0 < ε) (hloss : loss ≤ ε / 4) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, C * (Real.log Y) ^ exponent * Y ^ loss ≤ Y ^ (ε / 2) := by
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := exponent) hC (show 0 < ε / 4 by positivity),
    eventually_ge_atTop (1 : ℝ)] with Y hLog hY
  have hy : 0 < Y := zero_lt_one.trans_le hY
  calc
    _ ≤ Y ^ (ε / 4) * Y ^ loss := mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hy.le _)
    _ = Y ^ (ε / 4 + loss) := (Real.rpow_add hy _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by linarith)

theorem forcing_main_orbital_chart_error {X τ ℓ g m J Q c a ε boost : ℝ}
    (hX : 1 ≤ X) (hτ : 0 < τ) (ha : 0 < a) (hε : 0 ≤ ε) (hboost : boost ≤ a)
    (hSaving : 10 * a < (ℓ - g) / τ) (hJ : 0 ≤ J) (hQ : 0 ≤ Q)
    (hm : m ≤ (X ^ τ) ^ boost) :
    let Y := X ^ τ
    2 * (m * (2 * Q * J * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2) ≤
      (4 * Q * J / c ^ 2) * Y ^ (-2 * a) := by
  intro Y
  let saving := (ℓ - g) / τ
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hY : 1 ≤ Y := Real.one_le_rpow hX hτ.le
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hXexp : X ^ (g - τ - ℓ) = Y ^ (-1 - saving) := by
    rw [show g - τ - ℓ = -τ + (g - ℓ) by ring, Real.rpow_add hx, forcing_phase_error_scale hx hτ,
      show X ^ (-τ) = Y ^ (-1 : ℝ) by dsimp [Y]; rw [← Real.rpow_mul hx.le, mul_neg_one]]
    exact (Real.rpow_add hy _ _).symm
  have hcombined : Y ^ (1 - ε) * X ^ (g - τ - ℓ) = Y ^ (-ε - saving) := by
    rw [hXexp, ← Real.rpow_add hy]
    congr 1
    ring
  have hC : 0 ≤ 4 * Q * J / c ^ 2 := by positivity
  calc
    _ = (4 * Q * J / c ^ 2) * (m * (Y ^ (1 - ε) * X ^ (g - τ - ℓ))) := by ring
    _ = (4 * Q * J / c ^ 2) * (m * Y ^ (-ε - saving)) := by rw [hcombined]
    _ ≤ (4 * Q * J / c ^ 2) * (Y ^ boost * Y ^ (-ε - saving)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hy.le _)) hC
    _ ≤ _ := by
      rw [← Real.rpow_add hy]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
        (by dsimp [saving]; linarith only [ha, hε, hboost, hSaving])) hC

theorem eventually_forcing_orbital_phase_margins
    {c κ a a₀ c₀ ε boost ω longPower longDecay L Cw Cm Caux Cmodel Clow Cshort shortPower Clong : ℝ}
    (hc : 0 < c) (hκ : 0 ≤ κ) (ha : 0 < a) (hc₀ : 0 < c₀) (hc₀a : c₀ ≤ a)
    (hε : 0 ≤ ε) (hOrb : ε ≤ c₀ / (64 * (κ + 1)))
    (hboost : boost ≤ ε) (hω : ω ≤ ε) (hLongPower : longPower ≤ ε)
    (ha₀ : a₀ + ω < a) (ha₀₂ : a₀ < 2 * a) (hDecay : 0 < longDecay)
    (hL : 0 ≤ L) (hCw : 0 ≤ Cw) (hCm : 0 ≤ Cm) (hCaux : 0 ≤ Caux) (hCmodel : 0 ≤ Cmodel)
    (hClow : 0 < Clow) (hCshort : 0 < Cshort) (hClong : 0 < Clong) :
    ∀ᶠ Y : ℝ in atTop, ∀ A₀ B w low δM δA modelError : ℝ,
      1 ≤ A₀ → A₀ ≤ Cshort * (Real.log Y) ^ shortPower →
      1 ≤ B → B ≤ Clong * Y ^ longPower →
      w ≤ Cw * Y ^ (-a + ω) → Clow * Y ^ (-a₀) ≤ low →
      modelError ≤ Cmodel * Y ^ (-2 * a) →
      δM ≤ Cm * Y ^ (-c₀ + boost) + modelError → δA ≤ Caux * Y ^ (-longDecay) →
      L * (w / 2) + modelError < low ∧
      2 * (L * (w / 2)) + 2 * δM ≤ c * B ^ (-κ) ∧
      2 * (L * (w / 2)) + 2 * (δM + δA) ≤ c * A₀ ^ (-κ) := by
  let v := c₀ / 2
  let u := min v longDecay
  let mainDecay := min (a - ω) (2 * a)
  let longCoeff := L * Cw + 2 * Cm + 2 * Cmodel
  let shortCoeff := longCoeff + 2 * Caux
  have hv : 0 < v := half_pos hc₀
  have hu : 0 < u := lt_min hv hDecay
  have hκpos : 0 < 64 * (κ + 1) := by positivity
  have hκsize := (le_div_iff₀ hκpos).mp hOrb
  have hκmul := mul_nonneg hκ hε
  have hεsmall : ε ≤ c₀ / 64 := by nlinarith only [hκsize, hκmul]
  have hκv : κ * longPower < v := by
    have h := mul_le_mul_of_nonneg_left hLongPower hκ
    dsimp [v]
    nlinarith only [hκsize, hε, hc₀, h]
  have hvm : -c₀ + boost ≤ -v := by dsimp [v]; linarith only [hεsmall, hboost, hc₀]
  have hvw : -a + ω ≤ -v := by dsimp [v]; linarith only [hεsmall, hω, hc₀, hc₀a]
  have hvmodel : -2 * a ≤ -v := by dsimp [v]; linarith only [hc₀a, ha]
  have hmain : a₀ < mainDecay := lt_min (by linarith only [ha₀]) ha₀₂
  have hmainEventually := eventually_forcing_finite_powers_dominate (J := Unit)
    (fun _ => L * Cw / 2 + Cmodel) (fun _ => -mainDecay)
    (goalPower := -a₀) hClow (fun _ => by positivity) (fun _ => neg_lt_neg hmain)
  have hLongCoeff : 0 ≤ longCoeff := by unfold longCoeff; positivity
  have hShortCoeff : 0 ≤ shortCoeff := by unfold shortCoeff; positivity
  have haux := eventually_forcing_auxiliary_phase_margins (a := shortPower)
    hc hκ hCshort hClong hShortCoeff hLongCoeff hu hκv
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmainEventually, haux] with Y hY hmainY hauxY
  intro A₀ B w low δM δA modelError hA₀ hA₀cap hB hBcap hw hlow hmodel hδM hδA
  have hrate {β ζ : ℝ} (h : β ≤ ζ) : Y ^ β ≤ Y ^ ζ :=
    Real.rpow_le_rpow_of_exponent_le hY h
  have hwMain : w ≤ Cw * Y ^ (-mainDecay) :=
    hw.trans (mul_le_mul_of_nonneg_left (hrate (by
      have h := min_le_left (a - ω) (2 * a)
      dsimp [mainDecay]; linarith only [h])) hCw)
  have hmodelMain : modelError ≤ Cmodel * Y ^ (-mainDecay) :=
    hmodel.trans (mul_le_mul_of_nonneg_left (hrate
      (by have h := min_le_right (a - ω) (2 * a); dsimp [mainDecay]; linarith only [h])) hCmodel)
  have hmainSum : L * (w / 2) + modelError ≤ (L * Cw / 2 + Cmodel) * Y ^ (-mainDecay) := by
    nlinarith only [mul_le_mul_of_nonneg_left hwMain hL, hmodelMain]
  have hmainY' : (L * Cw / 2 + Cmodel) * Y ^ (-mainDecay) < Clow * Y ^ (-a₀) := by
    simpa using hmainY
  have hwLong := hw.trans (mul_le_mul_of_nonneg_left (hrate hvw) hCw)
  have hmodelLong := hmodel.trans (mul_le_mul_of_nonneg_left (hrate hvmodel) hCmodel)
  have hMlong : δM ≤ (Cm + Cmodel) * Y ^ (-v) := by
    nlinarith only [hδM, hmodelLong, mul_le_mul_of_nonneg_left (hrate hvm) hCm]
  have hLongSum : 2 * (L * (w / 2)) + 2 * δM ≤ longCoeff * Y ^ (-v) := by
    unfold longCoeff
    nlinarith only [mul_le_mul_of_nonneg_left hwLong hL, hMlong]
  have hLongShort := hLongSum.trans (mul_le_mul_of_nonneg_left (hrate (neg_le_neg (min_le_left v longDecay))) hLongCoeff)
  have hAshort := hδA.trans (mul_le_mul_of_nonneg_left (hrate (neg_le_neg (min_le_right v longDecay))) hCaux)
  have hShortSum : 2 * (L * (w / 2)) + 2 * (δM + δA) ≤ shortCoeff * Y ^ (-u) := by
    unfold shortCoeff
    nlinarith only [hLongShort, hAshort]
  obtain ⟨hshort, hlong⟩ := hauxY A₀ B hA₀ hA₀cap hB hBcap
  exact ⟨(hmainSum.trans_lt hmainY').trans_le hlow, hLongSum.trans hlong, hShortSum.trans hshort⟩

end Erdos269Proof

end

/- Inlined local module SourceStageRankOrbitalRates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Fixed rates for the scaled long clocks, valid at every realized source depth. -/
namespace Erdos269Proof

private theorem positive_half_bound_on_list (L : List ℝ) (h : ∀ x ∈ L, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, δ ≤ x / 2 := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons x tail ih =>
    obtain ⟨δ, hδ, ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := half_pos (h x List.mem_cons_self)
    refine ⟨min (x / 2) δ, lt_min hx hδ, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ht y hm)

theorem PrimeForcingRankNumerics.source_word_rates {r d : ℕ} {κ a : ℝ}
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ a low high)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    let B := sourceForcingCapacity r R.bands low high
    let cost := fun pre => (B pre).stageCost r
    adaptiveScheduleCost cost [] R.stages + p < R.ε / 2 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), R.stages = pre ++ η :: post →
        let s := adaptiveScheduleCost cost (pre ++ [η]) post
        (6 * (r : ℝ) + 1) * η + s + p < R.ε / 2 ∧ s + p - η ≤ -δ := by
  intro B cost
  have htotal : adaptiveScheduleCost cost [] R.stages < R.ε / 4 := R.source.2.1
  have hpε : p < R.ε / 4 := by
    cases h : R.stages with
    | nil =>
      have hlen := R.stages_length
      rw [h] at hlen
      simp at hlen
    | cons η post =>
      have hEq : R.stages = [] ++ η :: post := h
      obtain ⟨hη, hs, _, _, hsmall, _, _⟩ := R.stopped_label_exponents hp₀ hp [] post hEq
      have hc : η ≤ cost [] * η := le_mul_of_one_le_left hη.le ((B []).stageCost_one_le r)
      rw [h, adaptiveScheduleCost] at htotal
      dsimp only [List.nil_append] at hs hsmall htotal
      linarith only [hs, hsmall, hc, htotal, hη]
  refine ⟨by linarith only [hpε, htotal], ?_⟩
  obtain ⟨δ, hδ, hmin⟩ := positive_half_bound_on_list R.stages R.precision_pos
  refine ⟨δ, hδ, fun pre η post hstage => ?_⟩
  let s := adaptiveScheduleCost cost (pre ++ [η]) post
  have hηMem : η ∈ R.stages := by rw [hstage]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨hη, _, _, _, hsmall, _, _⟩ := R.stopped_label_exponents hp₀ hp pre post hstage
  have horbit : (6 * (r : ℝ) + 1) * η + s < R.ε / 4 :=
    (R.stage_orbital_losses pre post hstage).2.2.1
  exact ⟨by linarith only [horbit, hpε], by linarith only [hmin η hηMem, hsmall, hη]⟩

end Erdos269Proof

end

/- Inlined local module SourceStageRadiusSchedule. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Accumulate the radii of the chosen chambers over the reserved precision schedule. -/
namespace Erdos269Proof

open scoped BigOperators

private theorem adaptive_schedule_sum_range (cost : List ℝ → ℝ) (history stages : List ℝ) :
    adaptiveScheduleCost cost history stages =
      ∑ j ∈ Finset.range stages.length, cost (history ++ stages.take j) * stages[j]?.getD 0 := by
  induction stages generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons η tail ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [adaptiveScheduleCost, List.take_zero, List.append_nil, List.getElem?_cons_zero,
      Option.getD_some, List.take_succ_cons, List.getElem?_cons_succ]
    rw [ih]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact add_comm _ _

theorem sourceStage_radii_nonincreasing {radius : ℕ → ℝ} {n i j : ℕ}
    (hstep : ∀ k < n, radius (k + 1) ≤ radius k) (hi : i ≤ j) (hj : j ≤ n) :
    radius j ≤ radius i := by
  have h (k : ℕ) (hk : i + k ≤ n) : radius (i + k) ≤ radius i := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hstep (i + k) (by omega)).trans (ih (by omega))
  have he : i + (j - i) = j := by omega
  exact he ▸ h (j - i) (he.symm ▸ hj)

theorem sourceStage_adaptive_radius_suffix {Y : ℝ} (hY : 0 < Y)
    (cost : List ℝ → ℝ) (stages : List ℝ) (radius : ℕ → ℝ)
    (hpos : ∀ j ≤ stages.length, 0 < radius j)
    (hstep : ∀ j < stages.length, radius j * Y ^ (-(cost (stages.take j) * stages[j]?.getD 0)) ≤
      radius (j + 1))
    (hshrink : ∀ j < stages.length, radius (j + 1) ≤ radius j)
    {i : ℕ} (hi : i ≤ stages.length) :
    let loss := adaptiveScheduleCost cost (stages.take i) (stages.drop i)
    radius i * Y ^ (-loss) ≤ radius stages.length ∧ radius stages.length ≤ radius i := by
  intro loss
  let n := stages.length - i
  let radii (j : ℕ) := radius (min (i + j) stages.length)
  let step (j : ℕ) := if j < n then cost (stages.take (i + j)) * stages[i + j]?.getD 0 else 0
  have hR (j : ℕ) : 0 < radii j := hpos _ (min_le_right _ _)
  have hStep (j : ℕ) : radii j / radii (j + 1) ≤ Y ^ step j := by
    by_cases hj : j < n
    · have hij : i + j < stages.length := by dsimp [n] at hj; omega
      have hNext : i + j + 1 ≤ stages.length := by omega
      simp only [radii, step, ite_eq_left hj, min_eq_left hij.le, min_eq_left hNext, ← Nat.add_assoc]
      apply (div_le_iff₀ (hpos _ (by omega))).mpr
      have hs := mul_le_mul_of_nonneg_right (hstep (i + j) hij)
        (Real.rpow_nonneg hY.le (cost (stages.take (i + j)) * stages[i + j]?.getD 0))
      rw [mul_assoc, ← Real.rpow_add hY, neg_add_cancel, Real.rpow_zero, mul_one, mul_comm] at hs
      exact hs
    · have hij : stages.length ≤ i + j := by dsimp [n] at hj; omega
      have hNext : stages.length ≤ i + (j + 1) := by omega
      simp only [radii, step, ite_eq_right hj, min_eq_right hij, min_eq_right hNext,
        div_self (hpos _ le_rfl).ne', Real.rpow_zero, le_refl]
  have hsum : (∑ j ∈ Finset.range n, step j) = loss := by
    unfold loss
    rw [adaptive_schedule_sum_range, List.length_drop]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [step, ite_eq_left (Finset.mem_range.mp hj), List.take_add, List.getElem?_drop]
  have hbound := sourceChamber_accumulated_radius_loss radii step n hY hR hStep
  have he : i + n = stages.length := by dsimp [n]; omega
  rw [hsum] at hbound
  simp only [radii, Nat.add_zero, he, min_eq_left hi, min_self] at hbound
  have hn := (div_le_iff₀ (hpos _ le_rfl)).mp hbound
  refine ⟨?_, sourceStage_radii_nonincreasing hshrink hi le_rfl⟩
  rw [Real.rpow_neg hY.le, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hY loss)).mpr (by simpa only [mul_comm] using hn)

namespace SourceStageCommonChamber

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {guards : Finset (SourceChamberForm P)} {T W V M K : ℝ}

theorem radius_step (chamber : SourceStageCommonChamber guards T W V M K) {Y loss : ℝ}
    (hY : 0 < Y) (hV : 0 < V) (hK : 0 < K) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hbound : (2048 * V * K) ^ guards.card ≤ Y ^ loss) :
    T * Y ^ (-loss) ≤ chamber.timeRadius ∧ chamber.timeRadius ≤ T ∧
      W * Y ^ (-loss) ≤ chamber.phaseRadius ∧ chamber.phaseRadius ≤ W := by
  have hpos : 0 < (2048 * V * K) ^ guards.card := by positivity
  have hb {z : ℝ} (hz : 0 ≤ z) : z * Y ^ (-loss) ≤ z / (2048 * V * K) ^ guards.card := by
    rw [Real.rpow_neg hY.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hz hpos hbound
  exact ⟨(hb hT).trans chamber.time_bounds.1, chamber.time_bounds.2,
    (hb hW).trans chamber.phase_bounds.1, chamber.phase_bounds.2⟩

end SourceStageCommonChamber
end Erdos269Proof

end

/- Inlined local module SourceStageRadiusLedger. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Radius losses in the realized trace use the same schedule as the label and guard bounds. -/
namespace Erdos269Proof

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a low high)

noncomputable def radiusCost (pre : List ℝ) : ℝ :=
  (sourceForcingCapacity r R.bands low high pre).radiusCost r

noncomputable def radiusLossFrom (i : ℕ) : ℝ :=
  adaptiveScheduleCost R.radiusCost (R.stages.take i) (R.stages.drop i)

theorem stage_precision_pos {η : ℝ} (hη : η ∈ R.stages) : 0 < η := by
  obtain ⟨pre, post, heq⟩ := List.append_of_mem hη
  exact (R.source.2.2 0 R.density_pos.le pre η post heq).1

theorem radiusLossFrom_nonneg (i : ℕ) : 0 ≤ R.radiusLossFrom i := by
  have nonneg (pre post : List ℝ) (hp : ∀ η ∈ post, 0 ≤ η) :
      0 ≤ adaptiveScheduleCost R.radiusCost pre post := by
    induction post generalizing pre with
    | nil => simp [adaptiveScheduleCost]
    | cons η post ih =>
      have hcost : 0 ≤ R.radiusCost pre := by unfold radiusCost SourceForcingPrefixCapacity.radiusCost; positivity
      exact add_nonneg (mul_nonneg hcost (hp η List.mem_cons_self))
        (ih _ (fun η hη => hp η (List.mem_cons_of_mem _ hη)))
  apply nonneg
  intro η hη
  apply (R.stage_precision_pos ?_).le
  simpa only [List.take_append_drop] using (List.mem_append.mpr (Or.inr hη) :
    η ∈ R.stages.take i ++ R.stages.drop i)

theorem radiusLossFrom_two_le (i : ℕ) :
    R.radiusLossFrom i + R.radiusLossFrom i ≤
      adaptiveScheduleCost (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r)
        (R.stages.take i) (R.stages.drop i) := by
  apply forcing_schedule_time_phase_cost_le
  · intro pre
    unfold radiusCost SourceForcingPrefixCapacity.stageCost
    have h : 0 ≤ (sourceForcingCapacity r R.bands low high pre).radiusCost r := by
      unfold SourceForcingPrefixCapacity.radiusCost
      positivity
    linarith only [h, Nat.cast_nonneg (α := ℝ) r]
  · intro η hη
    apply (R.stage_precision_pos ?_).le
    simpa only [List.take_append_drop] using (List.mem_append.mpr (Or.inr hη) :
      η ∈ R.stages.take i ++ R.stages.drop i)

theorem radiusLoss_total :
    let θ := R.radiusLossFrom 0
    0 ≤ θ ∧ θ + θ < a / (16 * ((r : ℝ) + 1)) ∧ θ + θ < R.ε / 4 := by
  have h := R.radiusLossFrom_two_le 0
  simp only [List.take_zero, List.drop_zero] at h
  exact ⟨R.radiusLossFrom_nonneg 0, h.trans_lt R.source.1, h.trans_lt R.source.2.1⟩

theorem radiusLoss_after_stage {i : ℕ} (hi : i < R.stages.length)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    let η := R.stages[i]?.getD 0
    let suffix := R.radiusLossFrom (i + 1)
    0 < η ∧ η ≤ 2 * a ∧ 0 ≤ suffix ∧
      suffix < η / (100 * ((r : ℝ) + 1)) ∧ p < η / (100 * ((r : ℝ) + 1)) := by
  intro η suffix
  let pre := R.stages.take i
  let post := R.stages.drop (i + 1)
  have hη : η = R.stages[i] := by simp [η, List.getElem?_eq_getElem hi]
  have hstages : R.stages = pre ++ η :: post := by
    calc
      _ = pre ++ R.stages.drop i := (List.take_append_drop i R.stages).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hi, hη]
  have hpre : R.stages.take (i + 1) = pre ++ [η] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hη]
  obtain ⟨heta, hetaA, _, _, _⟩ := R.source.2.2 p hp pre η post hstages
  obtain ⟨_, _, hpp, hs, _, _, _⟩ := R.stopped_label_exponents hp₀ hp pre post hstages
  have hcost := R.radiusLossFrom_two_le (i + 1)
  rw [hpre] at hcost
  have hzero := R.radiusLossFrom_nonneg (i + 1)
  refine ⟨heta, hetaA, hzero, ?_, hpp⟩
  exact (le_add_of_nonneg_right hzero).trans_lt (hcost.trans_lt hs)

end PrimeForcingRankNumerics

structure SourceStageRadiusLedger {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high) (Y : ℝ) where
  time : ℕ → ℝ
  phase : ℕ → ℝ
  time_start : time 0 = Y
  phase_start : phase 0 = Y ^ (-a)
  time_pos : ∀ j ≤ R.stages.length, 0 < time j
  phase_pos : ∀ j ≤ R.stages.length, 0 < phase j
  step : ∀ j < R.stages.length,
    let loss := R.radiusCost (R.stages.take j) * R.stages[j]?.getD 0
    time j * Y ^ (-loss) ≤ time (j + 1) ∧ time (j + 1) ≤ time j ∧
      phase j * Y ^ (-loss) ≤ phase (j + 1) ∧ phase (j + 1) ≤ phase j

namespace SourceStageRadiusLedger

variable {r d : ℕ} {κ a Y : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d κ a low high}

theorem of_chambers {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hY : 0 < Y) (time phase : ℕ → ℝ) (htime : time 0 = Y) (hphase : phase 0 = Y ^ (-a))
    (guards : Fin R.stages.length → Finset (SourceChamberForm P)) (V M : Fin R.stages.length → ℝ)
    (chamber : (j : Fin R.stages.length) →
      SourceStageCommonChamber (guards j) (time j) (phase j) (V j) (M j) (Y ^ (R.stages[j.val]?.getD 0)))
    (hV : ∀ j, 0 < V j)
    (hnext : ∀ j, time (j.val + 1) = (chamber j).timeRadius ∧
      phase (j.val + 1) = (chamber j).phaseRadius)
    (hcap : ∀ j, (2048 * V j * Y ^ (R.stages[j.val]?.getD 0)) ^ (guards j).card ≤
      Y ^ (R.radiusCost (R.stages.take j) * R.stages[j.val]?.getD 0)) :
    Nonempty (SourceStageRadiusLedger R Y) := by
  have hpos (i : ℕ) (hi : i ≤ R.stages.length) : 0 < time i ∧ 0 < phase i := by
    cases i with
    | zero => rw [htime, hphase]; exact ⟨hY, Real.rpow_pos_of_pos hY _⟩
    | succ i =>
      let j : Fin R.stages.length := ⟨i, Nat.lt_of_succ_le hi⟩
      exact ⟨(hnext j).1.symm ▸ (chamber j).time_pos, (hnext j).2.symm ▸ (chamber j).phase_pos⟩
  refine ⟨⟨time, phase, htime, hphase, (fun j hj => (hpos j hj).1), (fun j hj => (hpos j hj).2), ?_⟩⟩
  intro j hj loss
  let i : Fin R.stages.length := ⟨j, hj⟩
  have h := (chamber i).radius_step hY (hV i) (Real.rpow_pos_of_pos hY _)
    (hpos j hj.le).1.le (hpos j hj.le).2.le (hcap i)
  rw [← (hnext i).1, ← (hnext i).2] at h
  exact h

variable (ledger : SourceStageRadiusLedger R Y)

theorem suffix (hY : 0 < Y) {i : ℕ} (hi : i ≤ R.stages.length) :
    let suffix := R.radiusLossFrom i
    ledger.time i * Y ^ (-suffix) ≤ ledger.time R.stages.length ∧ ledger.time R.stages.length ≤ ledger.time i ∧
      ledger.phase i * Y ^ (-suffix) ≤ ledger.phase R.stages.length ∧ ledger.phase R.stages.length ≤ ledger.phase i := by
  obtain ⟨ht, htu⟩ := sourceStage_adaptive_radius_suffix hY R.radiusCost R.stages ledger.time
    ledger.time_pos (fun j hj => (ledger.step j hj).1) (fun j hj => (ledger.step j hj).2.1) hi
  obtain ⟨hp, hpu⟩ := sourceStage_adaptive_radius_suffix hY R.radiusCost R.stages ledger.phase
    ledger.phase_pos (fun j hj => (ledger.step j hj).2.2.1) (fun j hj => (ledger.step j hj).2.2.2) hi
  exact ⟨ht, htu, hp, hpu⟩

theorem final_bounds (hY : 1 ≤ Y) :
    let θ := R.radiusLossFrom 0
    let ω := R.radiusLossFrom 0
    let T := ledger.time R.stages.length
    let w := ledger.phase R.stages.length
    0 ≤ θ ∧ 0 ≤ ω ∧ θ + ω < a / (16 * ((r : ℝ) + 1)) ∧ θ + ω < R.ε / 4 ∧
      Y ^ (1 - θ) ≤ T ∧ T ≤ Y ∧ Y ^ (-a - ω) ≤ w ∧ w ≤ Y ^ (-a) := by
  intro θ ω T w
  have hy := zero_lt_one.trans_le hY
  obtain ⟨ht, htu, hp, hpu⟩ := ledger.suffix hy (Nat.zero_le _)
  obtain ⟨hθ, htotal, htime⟩ := R.radiusLoss_total
  rw [ledger.time_start] at ht htu
  rw [ledger.phase_start] at hp hpu
  have ht' : Y ^ (1 - θ) ≤ T := by
    rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
    exact ht
  have hp' : Y ^ (-a - ω) ≤ w := by
    rw [sub_eq_add_neg, Real.rpow_add hy]
    exact hp
  exact ⟨hθ, hθ, htotal, htime, ht', htu, hp', hpu⟩

theorem phase_le_time (hY : 1 ≤ Y) (ha : 0 ≤ a) {i : ℕ} (hi : i ≤ R.stages.length) :
    ledger.phase i ≤ ledger.time i := by
  obtain ⟨_, _, _, _, _, ha₂, _⟩ := R.main
  obtain ⟨hθ, _, htotal, _, ht, _, _, _⟩ := ledger.final_bounds hY
  have hcap : a / (16 * ((r : ℝ) + 1)) ≤ a := by
    apply div_le_self ha
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have htone : 1 ≤ ledger.time R.stages.length :=
    (Real.one_le_rpow hY (by linarith only [ha₂, hθ, htotal.trans_le hcap])).trans ht
  have hpone : ledger.phase i ≤ 1 := by
    have hp := sourceStage_radii_nonincreasing
      (fun j hj => (ledger.step j hj).2.2.2) (Nat.zero_le i) hi
    rw [ledger.phase_start] at hp
    exact hp.trans (Real.rpow_le_one_of_one_le_of_nonpos hY (neg_nonpos.mpr ha))
  exact hpone.trans (htone.trans (ledger.suffix (zero_lt_one.trans_le hY) hi).2.1)

end SourceStageRadiusLedger
end Erdos269Proof

end

/- Inlined local module ForcingClockCommonCuts. -/
section


/-! Bare clock cutoffs can be frozen before the multipliers, guards, and corners are chosen. -/
namespace Erdos269Proof

structure ForcingClockCuts (P : Finset ℕ) (H : ℕ) (A ε : ℝ) where
  left : ℝ
  right : ℝ
  left_range : -A - 1 ≤ left ∧ left < -A
  right_range : A ≤ right ∧ right < A + 1
  left_away : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - left|
  right_away : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - right|

theorem exists_forcing_clock_cuts (P : Finset ℕ) {H : ℕ} {A ε : ℝ}
    (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1)) :
    Nonempty (ForcingClockCuts P H A ε) := by
  obtain ⟨left, hleft₀, hleft₁, hleftAway⟩ :=
    exists_clock_endpoint (clockOffsetRoster P H) bareClockOffset (-A - 1) hsmall
  obtain ⟨right, hright₀, hright₁, hrightAway⟩ :=
    exists_clock_endpoint (clockOffsetRoster P H) bareClockOffset A hsmall
  exact ⟨⟨left, right, ⟨hleft₀, by linarith only [hleft₁]⟩,
    ⟨hright₀, hright₁⟩, hleftAway, hrightAway⟩⟩

noncomputable def ForcingClockPreband.cuts {P : Finset ℕ} {ref : P} {Y B ℓ D c κ : ℝ}
    (setup : ForcingClockPreband P ref Y B ℓ D c κ) :
    ForcingClockCuts P ⌈(B * Real.log Y + 2) / ℓ⌉₊ (B * Real.log Y) ((Real.log Y) ^ (-D)) :=
  Classical.choice (exists_forcing_clock_cuts P setup.roster)

theorem ForcingClockCuts.actual_words {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {c κ ε A middle ℓ : ℝ} {H : ℕ} (cuts : ForcingClockCuts P H A ε)
    (hsep : PrimeLogSeparation (fun q : P => (q : ℕ)) c κ) (hH : 0 < H)
    (hε : 0 ≤ ε) (hmiddle : ε < middle) (hmarg : middle + ε < bareClockGap c κ H)
    (hA : middle ≤ A)
    (hℓ : 0 < ℓ) (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hspan : A + 1 + ε ≤ (H : ℝ) * ℓ)
    (reference : I → ℝ) (center : I → P → ℤ)
    (hc : ∀ i p, (H : ℤ) < center i p)
    (hphase : ∀ i p, |(center i p : ℝ) * Real.log (p : ℕ) - reference i| ≤ ε) :
    ∃ packet : NoncentralClockPacket P reference center H A middle ε,
      packet.leftCut = cuts.left ∧ packet.rightCut = cuts.right := by
  have hleftM : cuts.left ≤ -middle := by linarith only [cuts.left_range.2, hA]
  have hrightM : middle ≤ cuts.right := hA.trans cuts.right_range.1
  have hm : 0 < middle := hε.trans_lt hmiddle
  have horderM : -middle ≤ middle := by linarith only [hm]
  have hgap : 2 * ε < bareClockGap c κ H := by linarith only [hmarg, hmiddle]
  have hcut (a : P × ℤ) (ha : a ∈ clockOffsetRoster P H) :=
    center_cutoffs_avoid_bare_clock hsep hH hε hmiddle hmarg ha
  have hcover (i : I) (a : P × ℤ)
      (ha : clockCopyOffset (center i) (reference i) a ∈ Set.Ico cuts.left cuts.right) :
      a ∈ clockOffsetRoster P H := by
    apply clockCopyOffset_in_roster hℓ hperiod hspan (hphase i)
    have ha₀ := ha.1
    have ha₁ := ha.2
    exact abs_le.mpr ⟨by linarith only [cuts.left_range.1, ha₀],
      by linarith only [cuts.right_range.2, ha₁]⟩
  refine ⟨⟨cuts.left, cuts.right, cuts.left_range, cuts.right_range, cuts.left_away, cuts.right_away,
    hleftM, horderM, hrightM, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i
    have hz : (0 : ℝ) ∉ Set.Ico cuts.left (-middle) :=
      fun ha => (not_lt_of_ge (by linarith only [hm])) ha.2
    refine clockWordAtCutoffs_eq_bare hP hpP hsep hH hε hgap hleftM hz cuts.left_away
      (fun a ha => (hcut a ha).1) (center i) (hc i) (hphase i) ?_
    intro a ha
    exact hcover i a ⟨ha.1, ha.2.trans_le (horderM.trans hrightM)⟩
  · intro i
    apply clockWordAtCutoffs_eq_center hP hpP hsep hH hε hmiddle hmarg (center i) (hc i) (hphase i)
    intro a ha
    exact hcover i a ⟨hleftM.trans ha.1, ha.2.trans_le hrightM⟩
  · intro i
    have hz : (0 : ℝ) ∉ Set.Ico middle cuts.right := fun ha => hm.not_ge ha.1
    refine clockWordAtCutoffs_eq_bare hP hpP hsep hH hε hgap hrightM hz
      (fun a ha => (hcut a ha).2) cuts.right_away (center i) (hc i) (hphase i) ?_
    intro a ha
    exact hcover i a ⟨(hleftM.trans horderM).trans ha.1, ha.2⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeFixedParameters. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Use one integer separation exponent throughout the forcing construction. -/
namespace Erdos269Proof

open scoped BigOperators

theorem exists_prime_clock_exponent {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ cLog cRecip : ℝ, 0 < cLog ∧ 0 < cRecip ∧
      PrimeLogSeparation p cLog (k : ℝ) ∧
      TwoCoordinateSeparation (spectralReciprocals p) cRecip (k : ℝ) ∧
      ∀ i j, i ≠ j → ∃ c : ℝ, RotationFiniteType (Real.log (p i) / Real.log (p j)) k c := by
  obtain ⟨c, d, κ, hc, hd, hκ, hlog, hrec⟩ := exists_primeLogSeparation_with_reciprocals hp hinj
  let k := max 1 ⌈κ⌉₊
  have hcast : κ ≤ (k : ℝ) := (Nat.le_ceil κ).trans (by exact_mod_cast (le_max_right 1 ⌈κ⌉₊))
  have hk : 2 ≤ k := by
    exact_mod_cast (hκ.trans hcast : (2 : ℝ) ≤ k)
  refine ⟨k, hk, c, d, hc, hd, ?_, ?_, fun i j hij => rotationFiniteType_of_primeLogSeparation hp hc hlog hij⟩
  · intro B hB z hz hnonzero
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg hcast)) hc.le).trans
      (hlog B hB z hz hnonzero)
  · intro i j hij a b hab
    have hbase : 1 ≤ 1 + |(a : ℝ)| + |(b : ℝ)| := by
      linarith only [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hcast)) hd.le).trans
      (hrec i j hij a b hab)

theorem exists_prime_clock_period_cap {r : ℕ} {p : Fin r → ℕ} (hp : ∀ i, (p i).Prime) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ i, (mainRowPeriods p i)⁻¹ ≤ Q ∧ mainRowPeriods p i ≤ Q := by
  let w (i : Fin r) := mainRowPeriods p i
  have hw (i : Fin r) : 0 < w i := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  let Q := 1 + ∑ i, (w i + (w i)⁻¹)
  have hnonneg (i : Fin r) : 0 ≤ w i + (w i)⁻¹ := add_nonneg (hw i).le (inv_nonneg.mpr (hw i).le)
  have hsum : 0 ≤ ∑ i, (w i + (w i)⁻¹) := Finset.sum_nonneg fun i _ => hnonneg i
  refine ⟨Q, le_add_of_nonneg_right hsum, fun i => ?_⟩
  have hi : w i + (w i)⁻¹ ≤ ∑ i, (w i + (w i)⁻¹) :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hQi : w i + (w i)⁻¹ ≤ Q := hi.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_add_of_nonneg_left (hw i).le).trans hQi,
    (le_add_of_nonneg_right (inv_nonneg.mpr (hw i).le)).trans hQi⟩

theorem exists_prime_forcing_labels {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ (P : Finset ℕ) (labels : Fin r ≃ P),
      (∀ i, (labels i : ℕ) = p i) ∧ (P : Set ℕ) = Set.range p ∧ P.card = r ∧
      (∀ q ∈ P, q.Prime) ∧
      ∃ order : List P, order.Nodup ∧ ∀ q, q ∈ order := by
  classical
  let P := Finset.univ.image p
  let label (i : Fin r) : P := ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hl : Function.Bijective label := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun q => ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp q.property
    exact ⟨i, Subtype.ext hi⟩
  let labels := Equiv.ofBijective label hl
  have hPSet : (P : Set ℕ) = Set.range p := by
    ext q
    simp [P]
  have hPCard : P.card = r := by
    change (Finset.univ.image p).card = r
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨P, labels, fun _ => rfl, hPSet, hPCard, ?_, List.ofFn labels,
    List.nodup_ofFn_ofInjective labels.injective, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  · intro q
    exact List.mem_ofFn.mpr ⟨labels.symm q, labels.apply_symm_apply q⟩

end Erdos269Proof

end

/- Inlined local module ForcingPrebandSchedule. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The fixed short word funds the prospective multiplier band before source construction. -/
namespace Erdos269Proof

open Filter

theorem primeLogSeparation_reindex {ι J : Type*} [Fintype ι] [Fintype J]
    (e : ι ≃ J) (p : J → ℕ) {c κ : ℝ} (h : PrimeLogSeparation (p ∘ e) c κ) :
    PrimeLogSeparation p c κ := by
  intro H hH z hz hnonzero
  obtain ⟨j, hj⟩ := hnonzero
  have hi : (z ∘ e) (e.symm j) ≠ 0 := by simpa only [Function.comp_apply, Equiv.apply_symm_apply]
  have hs := h H hH (z ∘ e) (fun i => hz (e i)) ⟨e.symm j, hi⟩
  unfold primeLogForm at hs ⊢
  exact hs.trans_eq (congrArg abs (e.sum_comp (fun j => (z j : ℝ) * Real.log (p j))))

theorem exists_eventually_forcing_fixed_preband
    {r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (labels : Fin r ≃ P) (ref : Fin r) {Q c κ : ℝ}
    (hQ : 1 ≤ Q) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hPeriod : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q ∧
      mainRowPeriods (fun j => (labels j : ℕ)) i ≤ Q)
    (hLog : PrimeLogSeparation (fun i => (labels i : ℕ)) c κ) :
    let D := κ + 2
    let power := (P.card : ℝ) * (D + 1)
    let ℓ₀ := Q⁻¹
    0 < ℓ₀ ∧ (∀ q : P, ℓ₀ ≤ Real.log (q : ℕ) ∧ Real.log (q : ℕ) ≤ Q) ∧
    PrimeLogSeparation (fun q : P => (q : ℕ)) c κ ∧
    ∃ CU : ℝ, 0 < CU ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ setup : ForcingClockPreband P (labels ref) Y 2 ℓ₀ D c κ,
        1 ≤ setup.U ∧ (setup.U : ℝ) ≤ CU * (Real.log Y) ^ power := by
  intro D power ℓ₀
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hℓ : 0 < ℓ₀ := inv_pos.mpr hQp
  have hperiod (q : P) : ℓ₀ ≤ Real.log (q : ℕ) ∧ Real.log (q : ℕ) ≤ Q := by
    have hq := hPeriod (labels.symm q)
    change (Real.log ((labels (labels.symm q) : P) : ℕ))⁻¹ ≤ Q ∧ _ at hq
    simp only [Equiv.apply_symm_apply, mainRowPeriods] at hq
    have hq₀ : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast (hP q q.property).one_lt)
    exact ⟨by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hq₀) hq.1, hq.2⟩
  have hsep := primeLogSeparation_reindex labels (fun q : P => (q : ℕ)) hLog
  obtain ⟨CU, hCU, hPreband⟩ := exists_eventually_forcing_clock_preband (labels ref)
    (show (0 : ℝ) < 2 by norm_num) hℓ hc hκ
    (show κ < D by dsimp only [D]; linarith) (show 1 < D by dsimp only [D]; linarith)
    hperiod
  refine ⟨hℓ, hperiod, hsep, CU, hCU, ?_⟩
  filter_upwards [hPreband] with Y hband
  obtain ⟨setup, hs⟩ := hband
  have hU₁ : 1 ≤ setup.U := setup.H_pos.trans_le ((Nat.le_add_right _ _).trans (setup.height (labels ref)))
  exact ⟨setup, hU₁, hs⟩

theorem eventually_forcing_preband_source_caps (F : ℕ) {CU power p : ℝ} (hCU : 0 ≤ CU) (hp : 0 < p) :
    ∀ᶠ Y : ℝ in atTop, ∀ U : ℕ, 1 ≤ U → (U : ℝ) ≤ CU * (Real.log Y) ^ power →
      (U : ℝ) ≤ Y ^ p ∧ (2 * sourceStagePreMuBand F U : ℝ) ≤ Y ^ p := by
  filter_upwards [
    sourceChamber_polylog_roster_absorbed (C := CU) (p := power) hCU hp,
    sourceChamber_polylog_roster_absorbed (C := 4 * ((F : ℝ) + 1) * CU) (p := power) (by positivity) hp]
    with Y hU hM
  intro U hU₁ hs
  refine ⟨hs.trans hU, ?_⟩
  have hUR : (1 : ℝ) ≤ U := by exact_mod_cast hU₁
  have hC : 0 ≤ (F : ℝ) + 1 := by positivity
  calc
    _ = 2 * (((F : ℝ) + 1) * ((U : ℝ) + 1)) := by unfold sourceStagePreMuBand; push_cast; rfl
    _ ≤ (4 * ((F : ℝ) + 1)) * (U : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show (U : ℝ) + 1 ≤ 2 * U by linarith only [hUR]) hC
      nlinarith only [h]
    _ ≤ (4 * ((F : ℝ) + 1) * CU) * (Real.log Y) ^ power := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * ((F : ℝ) + 1) by positivity)
    _ ≤ _ := hM

end Erdos269Proof

end

/- Inlined local module ClockHeightEstimate. -/
section


/-! Two-sided exponential bounds for the running LCM on the logarithmic clock. -/

namespace Erdos269Proof

noncomputable def logClockHeight (P : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ P, (p : ℝ) ^ ⌊t / Real.log p⌋₊

theorem logClockHeight_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    0 < logClockHeight P t := by
  apply Finset.prod_pos
  intro p hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  exact pow_pos hpos _

theorem logClockHeight_at_nat (P : Finset ℕ) (N : ℕ) :
    logClockHeight P (Real.log N) = (clockProduct P N : ℝ) := by
  unfold logClockHeight clockProduct
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_pow, Real.log_div_log, Real.natFloor_logb_natCast]

theorem logClockHeight_log {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    Real.log (logClockHeight P t) = ∑ p ∈ P, (⌊t / Real.log p⌋₊ : ℝ) * Real.log p := by
  unfold logClockHeight
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hP p hp).ne_zero))]
  simp only [Real.log_pow]

theorem logClockHeight_exp_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp ((P.card : ℝ) * t - ∑ p ∈ P, Real.log p) ≤ logClockHeight P t ∧
      logClockHeight P t ≤ Real.exp ((P.card : ℝ) * t) := by
  have hlog (p : ℕ) (hp : p ∈ P) : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (hP p hp).one_lt)
  have hfloor (p : ℕ) (hp : p ∈ P) :
      t - Real.log p ≤ (⌊t / Real.log p⌋₊ : ℝ) * Real.log p ∧
        (⌊t / Real.log p⌋₊ : ℝ) * Real.log p ≤ t := by
    constructor
    · have hs := (div_lt_iff₀ (hlog p hp)).mp (Nat.lt_floor_add_one (t / Real.log p))
      linarith
    · exact (le_div_iff₀ (hlog p hp)).mp (Nat.floor_le (div_nonneg ht (hlog p hp).le))
  have hlower := Finset.sum_le_sum (s := P) (fun p hp => (hfloor p hp).1)
  have hupper := Finset.sum_le_sum (s := P) (fun p hp => (hfloor p hp).2)
  rw [Finset.sum_sub_distrib] at hlower
  simp only [Finset.sum_const, nsmul_eq_mul] at hlower hupper
  rw [← Real.exp_log (logClockHeight_pos hP t), logClockHeight_log hP,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨hlower, hupper⟩

theorem logClockHeight_ratio_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    logClockHeight P t / logClockHeight P (t + u) ≤
      Real.exp (∑ p ∈ P, Real.log p) * Real.exp (-(P.card : ℝ) * u) := by
  have hlower := (logClockHeight_exp_bounds hP (add_nonneg ht hu)).1
  have hupper := (logClockHeight_exp_bounds hP ht).2
  calc
    _ ≤ Real.exp ((P.card : ℝ) * t) / logClockHeight P (t + u) :=
      div_le_div_of_nonneg_right hupper (logClockHeight_pos hP _).le
    _ ≤ Real.exp ((P.card : ℝ) * t) /
          Real.exp ((P.card : ℝ) * (t + u) - ∑ p ∈ P, Real.log p) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hlower
    _ = _ := by rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring

end Erdos269Proof

end

/- Inlined local module InitialSourceCount. -/
section



/-! Initial strict smooth counts as integer source gates on a common finite clip. -/

namespace Erdos269Proof

open scoped Classical

def naturalExponentBox (P : Finset ℕ) (N : ℕ) : Finset (P → ℕ) :=
  Fintype.piFinset (fun _ : P => Finset.range (N + 1))

def integerExponentBox (P : Finset ℕ) (N : ℕ) : Finset (P → ℤ) :=
  (naturalExponentBox P N).image (fun exponent p => (exponent p : ℤ))

noncomputable def initialSourceGate (P : Finset ℕ) (t : ℝ) (z : P → ℤ) : ℤ :=
  (∏ p : P, lowerGate .weak 0 (z p : ℝ)) *
    upperGate .strict t (primeLogRow P (fun p => (z p : ℝ)))

theorem initialSourceGate_natCast (P : Finset ℕ) (t : ℝ) (exponent : P → ℕ) :
    initialSourceGate P t (fun p => (exponent p : ℤ)) =
      predicateBit (primeLogRow P (fun p => (exponent p : ℝ)) < t) := by
  simp [initialSourceGate, lowerGate_eq, upperGate, upperCondition, predicateBit]

theorem logarithmicExponentPoints_eq_box_filter {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) (N : ℕ)
    (hN : ⌈max t 0 / Real.log 2⌉₊ ≤ N) :
    logarithmicExponentPoints P t = (naturalExponentBox P N).filter
      (fun exponent => primeLogRow P (fun p => (exponent p : ℝ)) < t) := by
  ext exponent
  rw [mem_logarithmicExponentPoints hP, Finset.mem_filter]
  constructor
  · intro hlog
    refine ⟨Fintype.mem_piFinset.mpr (fun p => ?_), hlog⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((primeLogRow_coordinate_bound hP exponent hlog p).trans hN))
  · exact fun h => h.2

theorem initial_source_gate_count {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (t : ℝ) (N : ℕ) (hN : ⌈max t 0 / Real.log 2⌉₊ ≤ N) :
    (smoothLogCount P t : ℤ) =
      ∑ z ∈ integerExponentBox P N, initialSourceGate P t z := by
  have hcast : Function.Injective (fun exponent : P → ℕ => fun p => (exponent p : ℤ)) := by
    intro a b hab
    funext p
    have hp : (a p : ℤ) = (b p : ℤ) := congrFun hab p
    exact_mod_cast hp
  rw [integerExponentBox, Finset.sum_image (fun a ha b hb hab => hcast hab)]
  simp_rw [initialSourceGate_natCast]
  rw [sum_predicateBit_eq_card, ← logarithmicExponentPoints_eq_box_filter hP t N hN,
    smoothLogCount_eq_exponent_card hP]

theorem initial_source_count_common_clip {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (T : ℝ) : ∀ t ≤ T,
    (smoothLogCount P t : ℤ) =
      ∑ z ∈ integerExponentBox P ⌈max T 0 / Real.log 2⌉₊, initialSourceGate P t z := by
  intro t ht
  apply initial_source_gate_count hP
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (max_le_max ht le_rfl) (Real.log_pos (by norm_num)).le

theorem integerExponentBox_coordinate_bound {P : Finset ℕ} {N : ℕ} {z : P → ℤ}
    (hz : z ∈ integerExponentBox P N) (p : P) : 0 ≤ z p ∧ z p ≤ N := by
  obtain ⟨exponent, he, rfl⟩ := Finset.mem_image.mp hz
  have hp := Fintype.mem_piFinset.mp he p
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  change 0 ≤ (exponent p : ℤ) ∧ (exponent p : ℤ) ≤ (N : ℤ)
  exact ⟨by positivity, by exact_mod_cast hle⟩

theorem initial_source_clip_height {P : Finset ℕ} {Y : ℝ} (hY : 1 ≤ Y)
    {z : P → ℤ} (hz : z ∈ integerExponentBox P ⌈Y / Real.log 2⌉₊) (p : P) :
    |(z p : ℝ)| ≤ ((Real.log 2)⁻¹ + 1) * Y := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hnonnegative, hbound⟩ := integerExponentBox_coordinate_bound hz p
  have hnonnegativeR : (0 : ℝ) ≤ z p := by exact_mod_cast hnonnegative
  have hboundR : (z p : ℝ) ≤ (⌈Y / Real.log 2⌉₊ : ℕ) := by exact_mod_cast hbound
  rw [abs_of_nonneg hnonnegativeR]
  calc
    (z p : ℝ) ≤ (⌈Y / Real.log 2⌉₊ : ℕ) := hboundR
    _ ≤ Y / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hY) hlog.le)).le
    _ ≤ ((Real.log 2)⁻¹ + 1) * Y := by
      rw [div_eq_mul_inv]
      nlinarith

end Erdos269Proof

end

/- Inlined local module SmoothCountGrowth. -/
section



/-! A polynomial upper bound on the strict smooth count, including initial segment indices. -/

namespace Erdos269Proof

open scoped Classical

theorem smoothLogCount_le_exponent_box {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    smoothLogCount P t ≤ (⌈max t 0 / Real.log 2⌉₊ + 1) ^ P.card := by
  let N := ⌈max t 0 / Real.log 2⌉₊
  rw [smoothLogCount_eq_exponent_card hP, logarithmicExponentPoints_eq_box_filter hP t N le_rfl]
  calc
    _ ≤ (naturalExponentBox P N).card := Finset.card_filter_le _ _
    _ = (N + 1) ^ P.card := by
      simp [naturalExponentBox, Fintype.card_piFinset]

theorem smoothLogCount_polynomial_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {t : ℝ}
    (ht : 0 ≤ t) :
    (smoothLogCount P t : ℝ) ≤ ((Real.log 2)⁻¹ + 2) ^ P.card * (1 + t) ^ P.card := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr hlog).le
  have hcap : (⌈t / Real.log 2⌉₊ : ℝ) + 1 ≤ ((Real.log 2)⁻¹ + 2) * (1 + t) := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg ht hlog.le)
    simp only [div_eq_mul_inv] at hceil ⊢
    nlinarith
  have hbox : (smoothLogCount P t : ℝ) ≤ ((⌈t / Real.log 2⌉₊ : ℝ) + 1) ^ P.card := by
    exact_mod_cast (show smoothLogCount P t ≤ (⌈t / Real.log 2⌉₊ + 1) ^ P.card by
      simpa only [max_eq_left ht] using smoothLogCount_le_exponent_box hP t)
  rw [← mul_pow]
  exact hbox.trans (pow_le_pow_left₀ (by positivity) hcap _)

theorem sequence_index_lt_smoothLogCount {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {n : ℕ} {t : ℝ} (hlog : Real.log (Erdos269.a (P : Set ℕ) n) < t) : n < smoothLogCount P t := by
  let a : ℕ → ℕ := Erdos269.a (P : Set ℕ)
  have hsub : ((Finset.range (n + 1)).image a) ⊆ smoothLogPoints P t := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsmooth := sequence_smooth hp hpP i
    have hpos : (0 : ℝ) < a i := by exact_mod_cast hsmooth.1
    have hmono : (a i : ℝ) ≤ a n := by
      exact_mod_cast (sequence_strictMono hp hpP).monotone hin
    exact mem_smoothLogPoints.mpr ⟨hsmooth, (Real.log_le_log hpos hmono).trans_lt hlog⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sequence_strictMono hp hpP).injective, Finset.card_range] at hcard
  exact lt_of_lt_of_le (Nat.lt_succ_self n) hcard

end Erdos269Proof

end

/- Inlined local module PrefixStateTail. -/
section




/-! Polynomial size of the actual initial segment state via unit logarithmic shells. -/

namespace Erdos269Proof

open scoped Classical

theorem prefixState_eq_tail {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card)
    (n : ℕ) : prefixState (P : Set ℕ) n = n + ∑' k : ℕ,
      (Erdos269.partialLcm (P : Set ℕ) n : ℝ) / Erdos269.partialLcm (P : Set ℕ) (k + n + 1) := by
  let f : ℕ → ℝ := fun j => 1 / Erdos269.partialLcm (P : Set ℕ) (j + 1)
  have hf : Summable f := (summable_nat_add_iff 1).mpr (series_summable hP hcard)
  have hsplit := hf.sum_add_tsum_nat_add n
  change (∑ j ∈ Finset.range n, f j) + (∑' j : ℕ, f (j + n)) = ∑' j : ℕ, f j at hsplit
  have htail : (∑' j : ℕ, f j) - (∑ j ∈ Finset.range n, f j) = ∑' j : ℕ, f (j + n) := by
    rw [← hsplit]
    ring
  unfold prefixState
  rw [series_empty_prefix hP hcard]
  simp only [add_sub_cancel_left]
  change (n : ℝ) + (Erdos269.partialLcm (P : Set ℕ) n : ℝ) *
    ((∑' j : ℕ, f j) - (∑ j ∈ Finset.range n, f j)) = _
  rw [htail, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  simp [f, div_eq_mul_inv]

theorem prefixState_nonnegative {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card)
    (n : ℕ) : 0 ≤ prefixState (P : Set ℕ) n := by
  rw [prefixState_eq_tail hP hcard]
  exact add_nonneg (Nat.cast_nonneg _) (tsum_nonneg (fun k => by positivity))

theorem prefixState_ratio_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {p : ℕ}
    (hpP : p ∈ P) (n k : ℕ) :
    (Erdos269.partialLcm (P : Set ℕ) (n + 1) : ℝ) / Erdos269.partialLcm (P : Set ℕ) (k + (n + 1) + 1) ≤
      Real.exp (∑ q ∈ P, Real.log q) * Real.exp (-(P.card : ℝ) *
        (Real.log (Erdos269.a (P : Set ℕ) (k + (n + 1))) - Real.log (Erdos269.a (P : Set ℕ) n))) := by
  let a : ℕ → ℕ := Erdos269.a (P : Set ℕ)
  let t := Real.log (a n)
  let u := Real.log (a (k + (n + 1)))
  have hpos : (0 : ℝ) < a n := by exact_mod_cast (sequence_smooth (hP p hpP) hpP n).1
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (sequence_smooth (hP p hpP) hpP n).1)
  have hmono : (a n : ℝ) ≤ a (k + (n + 1)) := by
    exact_mod_cast (sequence_strictMono (hP p hpP) hpP).monotone (by omega : n ≤ k + (n + 1))
  have htu : t ≤ u := Real.log_le_log hpos hmono
  have hratio := logClockHeight_ratio_le hP ht (sub_nonneg.mpr htu)
  rw [show t + (u - t) = u by ring] at hratio
  change logClockHeight P (Real.log (a n)) / logClockHeight P (Real.log (a (k + (n + 1)))) ≤ _ at hratio
  rw [logClockHeight_at_nat, logClockHeight_at_nat] at hratio
  rw [partialLcm_at_sequence_eq_clockProduct hP hpP, partialLcm_at_sequence_eq_clockProduct hP hpP]
  exact hratio

end Erdos269Proof

end

/- Inlined local module LogarithmicShellSum. -/
section




/-! A geometric majorant for finite fibers of a summable tail. -/

namespace Erdos269Proof

open scoped Classical

theorem summable_logarithmic_shell_weight (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (fun j : ℕ => (j + 2 : ℝ) ^ d * Real.exp (-r * j)) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hr)
  refine (h.mul_left (Real.exp (r * 2))).congr ?_
  intro j
  push_cast
  rw [← mul_assoc, mul_comm (Real.exp (r * 2)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem tsum_le_by_finite_shells (f : ℕ → ℝ) (hf : Summable f) (shell : ℕ → ℕ)
    (points : ℕ → Finset ℕ) (hpoints : ∀ j k, k ∈ points j ↔ shell k = j)
    (bound : ℕ → ℝ) (hbound : Summable bound)
    (hcount : ∀ j, ∑ k ∈ points j, f k ≤ bound j) :
    (∑' k, f k) ≤ ∑' j, bound j := by
  have hpart (j : ℕ) : (∑' k : shell ⁻¹' {j}, f k) = ∑ k ∈ points j, f k := by
    rw [tsum_subtype]
    calc
      _ = ∑ k ∈ points j, (shell ⁻¹' {j} : Set ℕ).indicator f k := by
        apply tsum_eq_sum
        intro k hk
        apply Set.indicator_of_notMem
        intro hmem
        exact hk ((hpoints j k).mpr hmem)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        have hmem : k ∈ shell ⁻¹' {j} := (hpoints j k).mp hk
        exact Set.indicator_of_mem hmem f
  have hsplit := hf.hasSum.tsum_fiberwise shell
  rw [← hsplit.tsum_eq]
  exact hsplit.summable.tsum_le_tsum (fun j => (hpart j).trans_le (hcount j)) hbound

end Erdos269Proof

end

/- Inlined local module PrefixStateGrowth. -/
section



/-! A uniform polynomial bound for the exact state at every smooth event. -/

namespace Erdos269Proof

open scoped Classical

theorem prefixState_polynomial_growth {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcard : 2 ≤ P.card) : ∃ C > 0, ∀ n : ℕ,
      |prefixState (P : Set ℕ) (n + 1)| ≤
        C * (1 + Real.log (Erdos269.a (P : Set ℕ) n)) ^ P.card := by
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hp := hP p hpP
  let r := P.card
  let A : ℝ := ((Real.log 2)⁻¹ + 2) ^ r
  let B := Real.exp (∑ p ∈ P, Real.log p)
  let g (j : ℕ) := (j + 2 : ℝ) ^ r * Real.exp (-(r : ℝ) * j)
  have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < P.card by omega)
  have hA : 0 < A := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  have hB : 0 < B := Real.exp_pos _
  have hg : Summable g := summable_logarithmic_shell_weight r hR
  have hgtotal : 0 ≤ ∑' j, g j := tsum_nonneg (fun _ => by dsimp [g]; positivity)
  refine ⟨A + 1 + (A * B) * (∑' j, g j), by positivity, ?_⟩
  intro n
  let a : ℕ → ℕ := Erdos269.a (P : Set ℕ)
  let t := Real.log (a n)
  let u (k : ℕ) := Real.log (a (k + (n + 1))) - t
  let f (k : ℕ) := (Erdos269.partialLcm (P : Set ℕ) (n + 1) : ℝ) /
    Erdos269.partialLcm (P : Set ℕ) (k + (n + 1) + 1)
  let shell (k : ℕ) := ⌊u k⌋₊
  let points (j : ℕ) :=
    (Finset.range (smoothLogCount P (t + (j + 1 : ℕ)))).filter (fun k => shell k = j)
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (sequence_smooth hp hpP n).1)
  have hu (k : ℕ) : 0 ≤ u k := by
    apply sub_nonneg.mpr
    have hpos : (0 : ℝ) < a n := by exact_mod_cast (sequence_smooth hp hpP n).1
    apply Real.log_le_log hpos
    exact_mod_cast (sequence_strictMono hp hpP).monotone (by omega : n ≤ k + (n + 1))
  have hf : Summable f := by
    have htail := (summable_nat_add_iff (n + 1 + 1)).mpr (series_summable hP hcard)
    simpa only [f, div_eq_mul_inv, one_mul, Nat.add_assoc] using
      htail.mul_left (Erdos269.partialLcm (P : Set ℕ) (n + 1) : ℝ)
  have hpoints (j k : ℕ) : k ∈ points j ↔ shell k = j := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro hk
      have htime : Real.log (a (k + (n + 1))) < t + (j + 1 : ℕ) := by
        have h := Nat.lt_floor_add_one (u k)
        change u k < (shell k : ℝ) + 1 at h
        rw [hk] at h
        simp only [u, Nat.cast_add, Nat.cast_one] at h ⊢
        linarith
      have hi := sequence_index_lt_smoothLogCount hp hpP htime
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  have hshell (j : ℕ) : (∑ k ∈ points j, f k) ≤ ((A * B) * (1 + t) ^ r) * g j := by
    have hcount : ((points j).card : ℝ) ≤ A * (1 + (t + (j + 1 : ℕ))) ^ r := by
      have hcap : (points j).card ≤ smoothLogCount P (t + (j + 1 : ℕ)) :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have hcapR : ((points j).card : ℝ) ≤ smoothLogCount P (t + (j + 1 : ℕ)) := by
        exact_mod_cast hcap
      exact hcapR.trans (smoothLogCount_polynomial_bound hP (by positivity))
    have hwidth : 1 + (t + ((j + 1 : ℕ) : ℝ)) ≤ (1 + t) * (j + 2 : ℝ) := by
      push_cast
      nlinarith [mul_nonneg ht (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hcount' : ((points j).card : ℝ) ≤ A * ((1 + t) * (j + 2 : ℝ)) ^ r :=
      hcount.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hwidth _) hA.le)
    calc
      _ ≤ ∑ k ∈ points j, B * Real.exp (-(r : ℝ) * j) := by
        apply Finset.sum_le_sum
        intro k hk
        have hlow := Nat.floor_le (hu k)
        change (shell k : ℝ) ≤ u k at hlow
        rw [(hpoints j k).mp hk] at hlow
        exact (prefixState_ratio_bound hP hpP n k).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hR.le))) hB.le)
      _ = ((points j).card : ℝ) * (B * Real.exp (-(r : ℝ) * j)) := by simp
      _ ≤ (A * ((1 + t) * (j + 2 : ℝ)) ^ r) * (B * Real.exp (-(r : ℝ) * j)) :=
        mul_le_mul_of_nonneg_right hcount' (by positivity)
      _ = _ := by dsimp [g]; rw [mul_pow]; ring
  have htail : (∑' k, f k) ≤ ((A * B) * (1 + t) ^ r) * (∑' j, g j) := by
    rw [← tsum_mul_left]
    exact tsum_le_by_finite_shells f hf shell points hpoints _ (hg.mul_left _) hshell
  have hn : (n : ℝ) ≤ A * (1 + t) ^ r := by
    simpa only [a, t, A, r, smoothLogCount_at_sequence hp hpP] using
      smoothLogCount_polynomial_bound hP ht
  have hpower : 1 ≤ (1 + t) ^ r := one_le_pow₀ (by linarith)
  rw [abs_of_nonneg (prefixState_nonnegative hP hcard _), prefixState_eq_tail hP hcard]
  change ((n + 1 : ℕ) : ℝ) + (∑' k, f k) ≤ _
  push_cast
  nlinarith [htail, hn, hpower]

end Erdos269Proof

end

/- Inlined local module ForcingSampleBounds. -/
section




/-! Polynomial bounds and explicit contraction estimates at the two buffers. -/

namespace Erdos269Proof

theorem prefixState_strict_cutoff_growth {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    (hcard : 2 ≤ P.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |prefixState (P : Set ℕ) (smoothLogCount P t)| ≤ C * (1 + t) ^ P.card := by
  obtain ⟨C, hC, hbound⟩ := prefixState_polynomial_growth hP hcard
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hp := hP p hpP
  have hm : Monotone (smoothLogCount P) := by
    intro a b hab
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hns, hlt⟩ := mem_smoothLogPoints.mp hn
    exact mem_smoothLogPoints.mpr ⟨hns, hlt.trans_le hab⟩
  refine ⟨C, hC, fun t ht => ?_⟩
  cases hn : smoothLogCount P t with
  | zero =>
    have hj : (Erdos269.partialLcm (P : Set ℕ) 1 : ℝ) =
        1 * Erdos269.partialLcm (P : Set ℕ) 0 := by
      simp [partialLcm_one hp hpP, partialLcm_zero]
    have hstep := prefixState_clock_update hp hpP 0 (c := 1) one_ne_zero hj
    have hstate : prefixState (P : Set ℕ) 0 = prefixState (P : Set ℕ) 1 := by
      simpa using hstep.symm
    rw [hstate]
    have hrest := hbound 0
    rw [sequence_zero hp hpP] at hrest
    simp only [Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one] at hrest
    exact hrest.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ (by linarith)))
  | succ k =>
    have hlt : Real.log (Erdos269.a (P : Set ℕ) k) < t := by
      by_contra h
      have hle := hm (le_of_not_gt h)
      rw [smoothLogCount_at_sequence hp hpP, hn] at hle
      omega
    have hlog : 0 ≤ Real.log (Erdos269.a (P : Set ℕ) k) :=
      Real.log_nonneg (by exact_mod_cast (sequence_smooth hp hpP k).1)
    exact (hbound k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) hC.le)

theorem forcing_copy_state_bound {P : Finset ℕ} {D : Type*} [Fintype D]
    (sign : D → ℤ) (cutoff : D → ℝ) {C T : ℝ} (hC : 0 ≤ C)
    (hstate : ∀ t : ℝ, 0 ≤ t →
      |prefixState (P : Set ℕ) (smoothLogCount P t)| ≤ C * (1 + t) ^ P.card)
    (htime : ∀ d, cutoff d ∈ Set.Icc (0 : ℝ) T) :
    |forcingCopySum sign (fun d => prefixState (P : Set ℕ) (smoothLogCount P (cutoff d)))| ≤
      ((∑ d, |(sign d : ℝ)|) * C) * (1 + T) ^ P.card := by
  have h := forcing_abs_signed_error sign
    (fun d => prefixState (P : Set ℕ) (smoothLogCount P (cutoff d))) (fun _ => 0)
    (ε := C * (1 + T) ^ P.card) (fun d => by
      simp only [sub_zero]
      exact (hstate _ (htime d).1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [(htime d).1]) (by linarith [(htime d).2]) _) hC))
  simpa [forcingCopySum, mul_assoc] using h

theorem forcing_left_contraction_from_growth {b : ℤ} {A Y product : ℝ} (r : ℕ)
    (hY : 0 < Y) (hmargin : |(b : ℝ)| * (4 * A) < Y)
    (hproduct : Y ^ (r + 1) ≤ |product|) :
    |(b : ℝ)| * (4 * (A * Y ^ r)) < |product| := by
  calc
    _ = (|(b : ℝ)| * (4 * A)) * Y ^ r := by ring
    _ < Y * Y ^ r := mul_lt_mul_of_pos_right hmargin (pow_pos hY _)
    _ ≤ |product| := by simpa [pow_succ, mul_comm] using hproduct

theorem forcing_right_contraction_from_growth {A Y product digitBound : ℝ} (r : ℕ)
    (hY : 0 < Y) (hsmall : A ≤ Y) (hD : 0 ≤ digitBound)
    (hproduct : Y ^ (r + 1) ≤ product) :
    A * Y ^ r ≤ digitBound + product * 1 := by
  have h := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hY.le r)
  rw [← pow_succ'] at h
  linarith [h.trans hproduct]

end Erdos269Proof

end

/- Inlined local module ForcingSampleMultiplier. -/
section




/-! An exact LCM ratio gives exponential growth of a genuine buffer's prime multiplier. -/

namespace Erdos269Proof

open Filter

theorem PrefixClockSteps.lcm_eq_product {P : Set ℕ} {first last : ℕ}
    {events : List (ℝ × ℝ)} (h : PrefixClockSteps P first events last) :
    (Erdos269.partialLcm P last : ℝ) =
      (events.map Prod.fst).prod * Erdos269.partialLcm P first := by
  induction h with
  | nil n => simp
  | ordinary hL _ ih => rw [ih, hL]
  | clock _ _ hL _ ih =>
    rw [ih, hL, List.map_cons, List.prod_cons]
    push_cast
    ring

private theorem exists_smooth_clock_before {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, smoothLogCount P t = k + 1 ∧
      t - Real.log p ≤ Real.log (Erdos269.a (P : Set ℕ) k) ∧
        Real.log (Erdos269.a (P : Set ℕ) k) < t := by
  have hPeriod : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  let q := t / Real.log p
  have hq : 0 < q := div_pos ht hPeriod
  let n := ⌈q⌉₊
  have hceil : q ≤ (n : ℝ) := Nat.le_ceil q
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hceil
    exact (not_lt_of_ge hceil) hq
  let j := n - 1
  have hcast : (j : ℝ) = (n : ℝ) - 1 := by
    dsimp [j]
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  have hwindow : t - Real.log p ≤ (j : ℝ) * Real.log p ∧ (j : ℝ) * Real.log p < t := by
    have hbal : q * Real.log p = t := div_mul_cancel₀ t hPeriod.ne'
    have hupper : (n : ℝ) < q + 1 := Nat.ceil_lt_add_one hq.le
    rw [hcast]
    constructor
    · have hmul := mul_le_mul_of_nonneg_right hceil hPeriod.le
      rw [hbal] at hmul
      linarith
    · have hmul := mul_lt_mul_of_pos_right hupper hPeriod
      rw [add_mul, hbal, one_mul] at hmul
      linarith
  let i := smoothLogCount P ((j : ℝ) * Real.log p)
  have htime : Real.log (Erdos269.a (P : Set ℕ) i) = (j : ℝ) * Real.log p := by
    rw [show Erdos269.a (P : Set ℕ) i = p ^ j from smoothLogCount_at_prime_power hp hpP _,
      Nat.cast_pow, Real.log_pow]
  have hi : i < smoothLogCount P t :=
    (lt_smoothLogCount_iff_log_sequence_lt hp hpP _ _).mpr (by rw [htime]; exact hwindow.2)
  let k := smoothLogCount P t - 1
  have hk : smoothLogCount P t = k + 1 := by dsimp [k]; omega
  have hik : i ≤ k := by omega
  have haMono : (Erdos269.a (P : Set ℕ) i : ℝ) ≤ Erdos269.a (P : Set ℕ) k := by
    exact_mod_cast (sequence_strictMono hp hpP).monotone hik
  have haPos : (0 : ℝ) < Erdos269.a (P : Set ℕ) i := by exact_mod_cast (sequence_smooth hp hpP i).1
  refine ⟨k, hk, hwindow.1.trans (by rw [← htime]; exact Real.log_le_log haPos haMono), ?_⟩
  exact (lt_smoothLogCount_iff_log_sequence_lt hp hpP _ _).mp (by omega)

theorem forcing_strict_cutoff_lcm_bounds {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) {t : ℝ} (ht : 0 < t) :
    Real.exp ((P.card : ℝ) * (t - Real.log p) - ∑ q ∈ P, Real.log q) ≤
      (Erdos269.partialLcm (P : Set ℕ) (smoothLogCount P t) : ℝ) ∧
      (Erdos269.partialLcm (P : Set ℕ) (smoothLogCount P t) : ℝ) ≤
        Real.exp ((P.card : ℝ) * t) := by
  obtain ⟨k, hk, hnear, hprior⟩ := exists_smooth_clock_before (hP p hpP) hpP ht
  let w := Real.log (Erdos269.a (P : Set ℕ) k)
  have hw : 0 ≤ w := Real.log_nonneg (by exact_mod_cast (sequence_smooth (hP p hpP) hpP k).1)
  have hL : (Erdos269.partialLcm (P : Set ℕ) (smoothLogCount P t) : ℝ) = logClockHeight P w := by
    dsimp [w]
    rw [hk, partialLcm_at_sequence_eq_clockProduct hP hpP, logClockHeight_at_nat]
  rw [hL]
  exact ⟨(Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)) _)).trans (logClockHeight_exp_bounds hP hw).1,
    (logClockHeight_exp_bounds hP hw).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hprior.le (Nat.cast_nonneg _)))⟩

theorem forcing_buffer_multiplier_exponential {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {events : List (ℝ × ℝ)} (steps : PrefixClockSteps (P : Set ℕ)
      (smoothLogCount P s) events (smoothLogCount P t)) :
    Real.exp ((P.card : ℝ) * (t - s - Real.log p) - ∑ q ∈ P, Real.log q) ≤
      (events.map Prod.fst).prod := by
  have h₀ := forcing_strict_cutoff_lcm_bounds hP hpP hs
  have h₁ := forcing_strict_cutoff_lcm_bounds hP hpP ht
  have he := steps.lcm_eq_product
  have hLpos : 0 < (Erdos269.partialLcm (P : Set ℕ) (smoothLogCount P s) : ℝ) :=
    (Real.exp_pos _).trans_le h₀.1
  have hp : 0 < (events.map Prod.fst).prod := by
    have hpos := (Real.exp_pos _).trans_le h₁.1
    rw [he] at hpos
    exact pos_of_mul_pos_left hpos hLpos.le
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((P.card : ℝ) * s))
  rw [← Real.exp_add, show (P.card : ℝ) * (t - s - Real.log p) - (∑ q ∈ P, Real.log q) +
    (P.card : ℝ) * s = (P.card : ℝ) * (t - Real.log p) - (∑ q ∈ P, Real.log q) by ring]
  apply h₁.1.trans
  rw [he]
  exact mul_le_mul_of_nonneg_left h₀.2 hp.le

theorem eventually_forcing_buffer_multiplier_power {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) {B D : ℝ} (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) :
    ∀ᶠ Y : ℝ in atTop, ∀ s t : ℝ, 0 < s → 0 < t → B * Real.log Y - D ≤ t - s →
      ∀ events : List (ℝ × ℝ), PrefixClockSteps (P : Set ℕ)
        (smoothLogCount P s) events (smoothLogCount P t) →
        Y ^ (P.card + 1) ≤ (events.map Prod.fst).prod := by
  let K := (P.card : ℝ) * B - ((P.card : ℝ) + 1)
  let C := (P.card : ℝ) * (D + Real.log p) + ∑ q ∈ P, Real.log q
  have hK : 0 < K := sub_pos.mpr hB
  have hbig : ∀ᶠ Y : ℝ in atTop, C / K ≤ Real.log Y :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbig] with Y hY hlog
  intro s t hs ht hgap events steps
  apply le_trans _ (forcing_buffer_multiplier_exponential hP hpP hs ht steps)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hY, Real.exp_le_exp]
  push_cast
  have h₀ := (div_le_iff₀ hK).mp hlog
  dsimp [C, K] at h₀
  have h₁ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)
  linarith

end Erdos269Proof

end

/- Inlined local module ForcingSampleActualContraction. -/
section




/-! Both logarithmic buffers contract the states of the same genuine clock packet. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_actual_buffer_contraction {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hcard : 2 ≤ P.card) {p : ℕ} (hpP : p ∈ P)
    (denominator : ℤ) {B M K W : ℝ} (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B)
    (hK : 0 < K) (hW : 0 ≤ W) :
    ∀ᶠ Y : ℝ in atTop, ∀ {I : Type*} [Fintype I] [Nonempty I]
      {reference : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ},
      ∀ (packet : NoncentralClockPacket P reference center H A middle ε) (weight : I → ℤ),
      (∑ i, |(weight i : ℝ)|) ≤ W → B * Real.log Y ≤ A → middle ≤ M →
      (∀ i, A + 1 < reference i) → (∀ i, reference i + A + 1 ≤ K * Y) →
      |(denominator : ℝ) * (∑ i, (weight i : ℝ) * prefixState (P : Set ℕ) (packet.precentral i))| <
        |((forcingActualLeftWord packet).map Prod.fst).prod| ∧
      |∑ i, (weight i : ℝ) * prefixState (P : Set ℕ) (packet.finish i)| ≤
        ((forcingActualRightWord packet).map Prod.fst).prod := by
  obtain ⟨C, hC, hgrowth⟩ := prefixState_strict_cutoff_growth hP hcard
  let S := W * C * (1 + K) ^ P.card
  filter_upwards [eventually_forcing_buffer_multiplier_power hP hpP (D := M) hB,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (|(denominator : ℝ)| * S),
    eventually_ge_atTop S] with Y hmul hY hleftSmall hrightSmall
  intro I _ _ reference center H A middle ε packet weight hweight hA hm hstart hfinish
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hmnonneg : 0 ≤ middle := by linarith [packet.center_order]
  have hAm : middle ≤ A + 1 := by
    linarith [packet.center_before_right, packet.rightCut_range.2]
  have hA0 : 0 ≤ A + 1 := hmnonneg.trans hAm
  have hstartPos (i : I) : 0 < reference i + packet.leftCut := by
    linarith [hstart i, packet.leftCut_range.1]
  have hprePos (i : I) : 0 < reference i - middle := by linarith [hstart i]
  have hpostPos (i : I) : 0 < reference i + middle := by linarith [hstart i]
  have hfinishPos (i : I) : 0 < reference i + packet.rightCut := by
    linarith [hstart i, packet.center_before_right]
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hleftProd : Y ^ (P.card + 1) ≤ ((forcingActualLeftWord packet).map Prod.fst).prod := by
    have h := hmul (reference i₀ + packet.leftCut) (reference i₀ - middle)
      (hstartPos i₀) (hprePos i₀) (by linarith [packet.leftCut_range.2]) _
      (forcingActualLeftWord_steps hP hpP packet i₀)
    simpa only [List.map_map, Function.comp_def] using h
  have hrightProd : Y ^ (P.card + 1) ≤ ((forcingActualRightWord packet).map Prod.fst).prod := by
    have h := hmul (reference i₀ + middle) (reference i₀ + packet.rightCut)
      (hpostPos i₀) (hfinishPos i₀) (by linarith [packet.rightCut_range.1]) _
      (forcingActualRightWord_steps hP hpP packet i₀)
    simpa only [List.map_map, Function.comp_def] using h
  have hpow : (1 + K * Y) ^ P.card ≤ (1 + K) ^ P.card * Y ^ P.card := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hstate (cutoff : I → ℝ) (hcutoff : ∀ i, cutoff i ∈ Set.Icc (0 : ℝ) (K * Y)) :
      |∑ i, (weight i : ℝ) * prefixState (P : Set ℕ) (smoothLogCount P (cutoff i))| ≤
        S * Y ^ P.card := by
    have h := forcing_copy_state_bound weight cutoff hC.le hgrowth hcutoff
    change |∑ i, (weight i : ℝ) * prefixState (P : Set ℕ) (smoothLogCount P (cutoff i))| ≤ _ at h
    calc
      _ ≤ ((∑ i, |(weight i : ℝ)|) * C) * (1 + K * Y) ^ P.card := h
      _ ≤ (W * C) * ((1 + K) ^ P.card * Y ^ P.card) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hweight hC.le) hpow
          (by positivity) (mul_nonneg hW hC.le)
      _ = _ := by rw [← mul_assoc]
  constructor
  · have hpre := hstate (fun i => reference i - middle)
      (fun i => ⟨(hprePos i).le, by linarith [hfinish i]⟩)
    rw [abs_mul]
    calc
      _ ≤ |(denominator : ℝ)| * (S * Y ^ P.card) := mul_le_mul_of_nonneg_left hpre (abs_nonneg _)
      _ < Y ^ (P.card + 1) := by
        rw [← mul_assoc, pow_succ']
        exact mul_lt_mul_of_pos_right hleftSmall (pow_pos hYpos _)
      _ ≤ _ := hleftProd.trans (le_abs_self _)
  · have hlast := hstate (fun i => reference i + packet.rightCut)
      (fun i => ⟨(hfinishPos i).le, by linarith [hfinish i, packet.rightCut_range.2]⟩)
    calc
      _ ≤ S * Y ^ P.card := hlast
      _ ≤ Y ^ (P.card + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hrightSmall (pow_nonneg hYpos.le _)
      _ ≤ _ := hrightProd

end Erdos269Proof


end

/- Inlined local module ForcingSampleTimePacket. -/
section




/-! The time curvature of the shifted principal count packet. -/

namespace Erdos269Proof

noncomputable def forcingTimePacket {D : Type*} [Fintype D]
    (P : Finset ℕ) (order : ℕ) (shift weight : D → ℝ) (t : ℝ) : ℝ :=
  ∑ d, weight d * forcingPrincipal P order (t + shift d)

theorem forcingTimePacket_hasDerivAt {D : Type*} [Fintype D]
    (P : Finset ℕ) (k : ℕ) (shift weight : D → ℝ) (t : ℝ) :
    HasDerivAt (forcingTimePacket P k shift weight)
      (forcingTimePacket P (k + 1) shift weight t) t := by
  unfold forcingTimePacket
  apply HasDerivAt.fun_sum
  intro d hd
  have h := (forcingPrincipal_hasDerivAt P k (t + shift d)).comp t
    ((hasDerivAt_id t).add_const (shift d))
  simpa only [Function.comp_def, id_eq, mul_one] using h.const_mul (weight d)

theorem forcingTimePacket_deriv {D : Type*} [Fintype D]
    (P : Finset ℕ) (k : ℕ) (shift weight : D → ℝ) :
    deriv (forcingTimePacket P k shift weight) = forcingTimePacket P (k + 1) shift weight := by
  funext t
  exact (forcingTimePacket_hasDerivAt P k shift weight t).deriv

theorem forcingTimePacket_curvature {D : Type*} [Fintype D]
    (P : Finset ℕ) (shift weight : D → ℝ) :
    deriv (deriv (forcingTimePacket P 1 shift weight)) = forcingTimePacket P 3 shift weight := by
  rw [forcingTimePacket_deriv, forcingTimePacket_deriv]

theorem forcingTimePacket_differentiable {D : Type*} [Fintype D]
    (P : Finset ℕ) (k : ℕ) (shift weight : D → ℝ) :
    Differentiable ℝ (forcingTimePacket P k shift weight) :=
  fun t => (forcingTimePacket_hasDerivAt P k shift weight t).differentiableAt

theorem forcingTimePacket_signed_error {D : Type*} [Fintype D]
    (P : Finset ℕ) (sign : D → ℤ) (shift truePhase modelPhase actual : D → ℝ)
    (t : ℝ) {countError phaseError coefficientBound : ℝ}
    (hcount : ∀ d, |actual d - forcingPrincipal P 1 (t + shift d) * truePhase d| ≤ countError)
    (hphase : ∀ d, |truePhase d - modelPhase d| ≤ phaseError)
    (hcoefficient : ∀ d, |forcingPrincipal P 1 (t + shift d)| ≤ coefficientBound) :
    |(∑ d, (sign d : ℝ) * actual d) -
      forcingTimePacket P 1 shift (fun d => (sign d : ℝ) * modelPhase d) t| ≤
      (∑ d, |(sign d : ℝ)|) * (countError + coefficientBound * phaseError) := by
  let model d := forcingPrincipal P 1 (t + shift d) * modelPhase d
  have h (d : D) : |actual d - model d| ≤ countError + coefficientBound * phaseError := by
    let p := forcingPrincipal P 1 (t + shift d)
    have he : actual d - model d = (actual d - p * truePhase d) + p * (truePhase d - modelPhase d) := by
      dsimp [p, model]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add (hcount d)
    rw [abs_mul]
    exact mul_le_mul (hcoefficient d) (hphase d) (abs_nonneg _) ((abs_nonneg p).trans (hcoefficient d))
  have he := forcing_abs_signed_error sign actual model h
  have hexpand :
      (∑ d, (sign d : ℝ) * model d) =
      forcingTimePacket P 1 shift (fun d => (sign d : ℝ) * modelPhase d) t := by
    unfold forcingTimePacket
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [model]
    ring
  rw [hexpand] at he
  exact he

end Erdos269Proof

end

/- Inlined local module ForcingSampleFullPhase. -/
section


/-! The elementary mixed-difference stencil for the unprojected order minimum. -/

namespace Erdos269Proof

noncomputable def forcingCubePhase {I : Type*} [DecidableEq I]
    (δ : ℝ) (S : Finset I) (higher : Bool) : Option I → ℝ
  | none => 0
  | some i => if i ∈ S then (if higher then δ else 0) else (if higher then 0 else -δ)

noncomputable def forcingCubeWeight {I : Type*} [Fintype I] (S : Finset I) : ℝ :=
  (-1) ^ (Fintype.card I - S.card)

theorem forcingSubsetMinimum_of_witness {I : Type*} (phase : I → ℝ)
    (L : Finset I) {i : I} (hi : i ∈ L) (h : ∀ j ∈ L, phase i ≤ phase j) :
    forcingSubsetMinimum phase L = phase i := by
  classical
  have hm := Finset.mem_image_of_mem phase hi
  rw [forcingSubsetMinimum, dite_eq_left ⟨_, hm⟩]
  apply le_antisymm (Finset.min'_le _ _ hm)
  apply Finset.le_min'
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  exact h k hk

private theorem forcingCubeWeight_supersets {I : Type*} [Fintype I] [DecidableEq I] (D : Finset I) :
    (∑ S ∈ (Finset.univ : Finset I).powerset,
      forcingCubeWeight S * (if D ⊆ S then 1 else 0)) =
      if D = Finset.univ then 1 else 0 := by
  let g (i : I) : ℝ := if i ∈ D then 0 else -1
  have hterm (S : Finset I) :
      (∏ i ∈ (Finset.univ \ S), g i) = forcingCubeWeight S * (if D ⊆ S then 1 else 0) := by
    by_cases hsub : D ⊆ S
    · rw [ite_eq_left hsub, mul_one]
      have heq : (∏ i ∈ (Finset.univ \ S), g i) = ∏ _i ∈ (Finset.univ \ S), (-1 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hd : i ∉ D := fun hd => (Finset.mem_sdiff.mp hi).2 (hsub hd)
        simp [g, hd]
      rw [heq, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp [forcingCubeWeight]
    · obtain ⟨i, hD, hS⟩ := Finset.not_subset.mp hsub
      rw [ite_eq_right hsub, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩) (by simp [g, hD])
  have heq : (∏ i : I, (1 + g i)) =
      ∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S * (if D ⊆ S then 1 else 0) := by
    rw [Finset.prod_add]
    simp only [Finset.prod_const_one, one_mul, hterm]
  rw [← heq]
  by_cases hD : D = Finset.univ
  · simp [hD, g]
  · have hsub : ¬ (Finset.univ : Finset I) ⊆ D :=
      fun h => hD (Finset.Subset.antisymm (Finset.subset_univ D) h)
    obtain ⟨i, -, hi⟩ := Finset.not_subset.mp hsub
    rw [ite_eq_right hD]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])

theorem forcingCubeWeight_sum {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S) = 0 := by
  have hempty : (∅ : Finset I) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  simpa [hempty] using forcingCubeWeight_supersets (I := I) ∅

private theorem forcingCubeMinimum_step {I : Type*} [Fintype I] [DecidableEq I]
    {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset I) (L : Finset (Option I)) :
    let D := Finset.univ.filter (fun i => some i ∈ L)
    forcingSubsetMinimum (forcingCubePhase δ S true) L -
      forcingSubsetMinimum (forcingCubePhase δ S false) L =
      if L.Nonempty then (if none ∈ L ∧ D ⊆ S then 0 else δ) else 0 := by
  let D := Finset.univ.filter (fun i => some i ∈ L)
  change _ = if L.Nonempty then (if none ∈ L ∧ D ⊆ S then 0 else δ) else 0
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [forcingSubsetMinimum]
  rw [ite_eq_left hL]
  by_cases hDS : D ⊆ S
  · by_cases hn : none ∈ L
    · rw [ite_eq_left ⟨hn, hDS⟩]
      have hm₁ : forcingSubsetMinimum (forcingCubePhase δ S true) L = 0 := by
        apply forcingSubsetMinimum_of_witness _ _ hn
        intro j hj
        cases j with
        | none => rfl
        | some j => by_cases hb : j ∈ S <;> simp [forcingCubePhase, hb, hδ]
      have hm₂ : forcingSubsetMinimum (forcingCubePhase δ S false) L = 0 := by
        apply forcingSubsetMinimum_of_witness _ _ hn
        intro j hj
        cases j with
        | none => simp [forcingCubePhase]
        | some i =>
          have hi := hDS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩)
          simp [forcingCubePhase, hi]
      rw [hm₁, hm₂, sub_zero]
    · rw [ite_eq_right (fun h => hn h.1)]
      obtain ⟨j, hj⟩ := hL
      have hS (k : I) (hk : some k ∈ L) : k ∈ S :=
        hDS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      cases j with
      | none => exact (hn hj).elim
      | some i =>
        have hhigh : forcingSubsetMinimum (forcingCubePhase δ S true) L = δ := by
          rw [forcingSubsetMinimum_of_witness _ _ hj]
          · simp [forcingCubePhase, hS i hj]
          · intro k hk
            cases k with
            | none => exact (hn hk).elim
            | some k => simp [forcingCubePhase, hS i hj, hS k hk]
        have hlow : forcingSubsetMinimum (forcingCubePhase δ S false) L = 0 := by
          rw [forcingSubsetMinimum_of_witness _ _ hj]
          · simp [forcingCubePhase, hS i hj]
          · intro k hk
            cases k with
            | none => exact (hn hk).elim
            | some k => simp [forcingCubePhase, hS i hj, hS k hk]
        rw [hhigh, hlow, sub_zero]
  · rw [ite_eq_right (fun h => hDS h.2)]
    obtain ⟨i, hi, his⟩ := Finset.not_subset.mp hDS
    have hil : some i ∈ L := (Finset.mem_filter.mp hi).2
    have hhigh : forcingSubsetMinimum (forcingCubePhase δ S true) L = 0 := by
      rw [forcingSubsetMinimum_of_witness _ _ hil]
      · simp [forcingCubePhase, his]
      · intro j hj
        cases j with
        | none => simp [forcingCubePhase, his]
        | some j => by_cases hb : j ∈ S <;> simp [forcingCubePhase, his, hb, hδ]
    have hlow : forcingSubsetMinimum (forcingCubePhase δ S false) L = -δ := by
      rw [forcingSubsetMinimum_of_witness _ _ hil]
      · simp [forcingCubePhase, his]
      · intro j hj
        cases j <;> simp [forcingCubePhase, his] <;> (try split_ifs) <;> linarith
    rw [hhigh, hlow, zero_sub, neg_neg]

theorem forcing_full_phase_stencil {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (prime : Option I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S *
      (forcingWeightedMinimum prime (forcingCubePhase δ S true) Finset.univ -
        forcingWeightedMinimum prime (forcingCubePhase δ S false) Finset.univ)) =
      -δ * ∏ i : Option I, (prime i - 1) := by
  classical
  have hsum (L : Finset (Option I)) :
      (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S *
        (forcingSubsetMinimum (forcingCubePhase δ S true) L -
          forcingSubsetMinimum (forcingCubePhase δ S false) L)) =
        if L = Finset.univ then -δ else 0 := by
    let D := Finset.univ.filter (fun i => some i ∈ L)
    simp only [forcingCubeMinimum_step hδ]
    change (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S *
      (if L.Nonempty then (if none ∈ L ∧ D ⊆ S then 0 else δ) else 0)) = _
    rcases L.eq_empty_or_nonempty with rfl | hL
    · have he : (∅ : Finset (Option I)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
      simp [he]
    simp only [ite_eq_left hL]
    by_cases hn : none ∈ L
    · have hiff : D = Finset.univ ↔ L = Finset.univ := by
        constructor
        · intro hD
          apply Finset.eq_univ_of_forall
          intro x
          cases x with
          | none => exact hn
          | some i =>
            have hi : i ∈ D := hD ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
        · intro h
          simp [D, h]
      simp only [hn, true_and]
      have hr (S : Finset I) :
          forcingCubeWeight S * (if D ⊆ S then 0 else δ) =
            (forcingCubeWeight S - forcingCubeWeight S * (if D ⊆ S then 1 else 0)) * δ := by
        split_ifs <;> ring
      simp_rw [hr]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, forcingCubeWeight_sum,
        forcingCubeWeight_supersets]
      by_cases he : L = Finset.univ <;> simp [he, hiff]
    · have hne : L ≠ Finset.univ := fun h => hn (h ▸ Finset.mem_univ _)
      simp only [ite_eq_right hne, hn, false_and, ite_false]
      rw [← Finset.sum_mul, forcingCubeWeight_sum, zero_mul]
  simp only [forcingWeightedMinimum, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (forcingCubeWeight _) _ _, ← Finset.mul_sum, hsum]
  simp [Finset.sum_ite_eq', mul_comm]

theorem forcing_full_phase_nonzero {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (prime : Option I → ℝ) {δ : ℝ} (hδ : 0 < δ) (hp : ∀ i, 1 < prime i) :
    ∃ S : Finset I, forcingWeightedMinimum prime (forcingCubePhase δ S true) Finset.univ ≠
      forcingWeightedMinimum prime (forcingCubePhase δ S false) Finset.univ := by
  by_contra h
  push Not at h
  have heq := forcing_full_phase_stencil prime hδ.le
  simp only [h, sub_self, mul_zero, Finset.sum_const_zero] at heq
  have hprod := Finset.prod_pos (s := (Finset.univ : Finset (Option I)))
    (fun i _ => sub_pos.mpr (hp i))
  exact (mul_ne_zero (neg_ne_zero.mpr hδ.ne') hprod.ne') heq.symm

theorem forcing_cube_stencil_upper_bound {I : Type*} [Fintype I]
    (value : Finset I → Bool → ℝ) {M : ℝ} (h : ∀ S higher, |value S higher| ≤ M) :
    |∑ S ∈ (Finset.univ : Finset I).powerset,
      forcingCubeWeight S * (value S true - value S false)| ≤
      (2 : ℝ) ^ (Fintype.card I + 1) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (S : Finset I) :
      |forcingCubeWeight S * (value S true - value S false)| ≤ 2 * M := by
    have hw : |forcingCubeWeight S| = 1 := by simp [forcingCubeWeight, abs_pow]
    rw [abs_mul, hw, one_mul]
    exact (abs_sub _ _).trans (by linarith [h S true, h S false])
  calc
    _ ≤ ∑ _S ∈ (Finset.univ : Finset I).powerset, 2 * M :=
      Finset.sum_le_sum (fun S _ => hterm S)
    _ = _ := by simp [Finset.sum_const, pow_succ]; ring

theorem forcing_full_phase_stencil_lower_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (prime : Option I → ℝ) {δ M : ℝ} (hδ : 0 ≤ δ) (hp : ∀ i, 1 ≤ prime i)
    (hM : ∀ S higher, |forcingWeightedMinimum prime (forcingCubePhase δ S higher)
      Finset.univ| ≤ M) :
    δ * (∏ i : Option I, (prime i - 1)) ≤ (2 : ℝ) ^ (Fintype.card I + 1) * M := by
  have h := forcing_cube_stencil_upper_bound _ hM
  rw [forcing_full_phase_stencil prime hδ, abs_mul, abs_neg, abs_of_nonneg hδ,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp i)))] at h
  exact h

end Erdos269Proof

end

/- Inlined local module ForcingSampleShiftedPhase. -/
section


/-! A full-space stencil annihilates a translated order minimum away from its vertex. -/

namespace Erdos269Proof

theorem forcing_cube_sum_independent_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (f : Finset I → ℝ) (h : ∀ S, i ∉ S → f (insert i S) = f S) :
    (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S * f S) = 0 := by
  let outside := (Finset.univ : Finset I).erase i
  have hi : i ∉ outside := Finset.notMem_erase _ _
  have hfull : insert i outside = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  rw [← hfull, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  have hnot : i ∉ S := fun hn => hi (Finset.mem_powerset.mp hS hn)
  have hsize : S.card + 1 ≤ Fintype.card I := by
    simpa [Finset.card_insert_of_notMem hnot] using (Finset.card_le_univ (insert i S))
  have hpow : Fintype.card I - S.card = (Fintype.card I - (insert i S).card) + 1 := by
    rw [Finset.card_insert_of_notMem hnot]
    omega
  rw [h S hnot]
  unfold forcingCubeWeight
  rw [hpow, pow_succ]
  ring

noncomputable def forcingShiftedCubePhase {I : Type*} [DecidableEq I]
    (δ : ℝ) (shift : I → ℝ) (S : Finset I) (higher : Bool) : Option I → ℝ
  | none => 0
  | some i => shift i + forcingCubePhase δ S higher (some i)

private theorem forcing_minimum_witness {I : Type*} (L : Finset I) (phase : I → ℝ)
    (hn : L.Nonempty) :
    ∃ i ∈ L, forcingSubsetMinimum phase L = phase i ∧ ∀ j ∈ L, phase i ≤ phase j := by
  classical
  have himage : (L.image phase).Nonempty := hn.image _
  obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (Finset.min'_mem _ himage)
  rw [forcingSubsetMinimum, dite_eq_left himage, ← hei]
  exact ⟨i, hi, rfl, fun j hj =>
    hei.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem phase hj))⟩

private theorem forcing_minimum_congr {I : Type*} (L : Finset I) (phase phase' : I → ℝ)
    (h : ∀ j ∈ L, phase j = phase' j) :
    forcingSubsetMinimum phase L = forcingSubsetMinimum phase' L := by
  classical
  have heq : L.image phase = L.image phase' := Finset.image_congr h
  unfold forcingSubsetMinimum
  rw [heq]

private theorem forcing_minimum_congr_except_above_reference {I : Type*} [DecidableEq I]
    (L : Finset I) (phase phase' : I → ℝ) (a ref : I) (href : ref ∈ L)
    (hagree : ∀ i ∈ L, i ≠ a → phase i = phase' i) (hrefeq : phase ref = phase' ref)
    (habove : phase ref ≤ phase a) (habove' : phase' ref ≤ phase' a) :
    forcingSubsetMinimum phase L = forcingSubsetMinimum phase' L := by
  obtain ⟨i, hi, hmin, hle⟩ := forcing_minimum_witness L phase ⟨ref, href⟩
  obtain ⟨j, hj, hmin', hle'⟩ := forcing_minimum_witness L phase' ⟨ref, href⟩
  rw [hmin, hmin']
  apply le_antisymm
  · by_cases hj' : j = a
    · calc
        phase i ≤ phase ref := hle _ href
        _ = phase' ref := hrefeq
        _ ≤ phase' j := by simpa [hj'] using habove'
    · exact (hle _ hj).trans_eq (hagree _ hj hj')
  · by_cases hi' : i = a
    · calc
        phase' j ≤ phase' ref := hle' _ href
        _ = phase ref := hrefeq.symm
        _ ≤ phase i := by simpa [hi'] using habove
    · exact (hle' _ hi).trans_eq (hagree _ hi hi').symm

private theorem forcing_shifted_step_no_reference {I : Type*} [DecidableEq I]
    (L : Finset (Option I)) (shift : I → ℝ) (S : Finset I) (δ : ℝ)
    (hn : L.Nonempty) (hnone : none ∉ L) :
    forcingSubsetMinimum (forcingShiftedCubePhase δ shift S true) L -
      forcingSubsetMinimum (forcingShiftedCubePhase δ shift S false) L = δ := by
  let low := forcingShiftedCubePhase δ shift S false
  let high := forcingShiftedCubePhase δ shift S true
  have hadd (x : Option I) (hx : x ∈ L) : high x = low x + δ := by
    cases x with
    | none => exact (hnone hx).elim
    | some i =>
      dsimp [low, high, forcingShiftedCubePhase, forcingCubePhase]
      split_ifs <;> ring
  obtain ⟨i, hi, he, hmin⟩ := forcing_minimum_witness L low hn
  have hh := forcingSubsetMinimum_of_witness high L hi (fun j hj => by
    rw [hadd i hi, hadd j hj]
    linarith [hmin j hj])
  change forcingSubsetMinimum high L - forcingSubsetMinimum low L = _
  rw [hh, he, hadd i hi]
  ring

private theorem forcing_shifted_step_below_reference {I : Type*} [DecidableEq I]
    (L : Finset (Option I)) (shift : I → ℝ) (S : Finset I)
    {a : I} (ha : some a ∈ L) {δ : ℝ} (hδ : 0 ≤ δ) (hdepth : shift a ≤ -δ) :
    forcingSubsetMinimum (forcingShiftedCubePhase δ shift S true) L -
      forcingSubsetMinimum (forcingShiftedCubePhase δ shift S false) L = δ := by
  let low := forcingShiftedCubePhase δ shift S false
  let high := forcingShiftedCubePhase δ shift S true
  have hadd (i : I) : high (some i) = low (some i) + δ := by
    dsimp [low, high, forcingShiftedCubePhase, forcingCubePhase]
    split_ifs <;> ring
  have hdepth' : high (some a) ≤ 0 := by
    dsimp [high, forcingShiftedCubePhase, forcingCubePhase]
    split_ifs <;> linarith
  let movable := L.erase none
  have hma : some a ∈ movable := Finset.mem_erase.mpr ⟨by simp, ha⟩
  obtain ⟨i, hi, -, hmin⟩ := forcing_minimum_witness movable low ⟨_, hma⟩
  have hiL : i ∈ L := (Finset.mem_erase.mp hi).2
  cases i with
  | none => exact ((Finset.mem_erase.mp hi).1 rfl).elim
  | some i =>
    have hlim : low (some i) + δ ≤ 0 := by
      rw [← hadd i]
      exact (by rw [hadd i, hadd a]; linarith [hmin _ hma] : high (some i) ≤ high (some a)).trans
        hdepth'
    have hlow := forcingSubsetMinimum_of_witness low L hiL (fun j hj => by
      cases j with
      | none =>
        change low (some i) ≤ 0
        linarith
      | some j =>
        exact hmin _ (Finset.mem_erase.mpr ⟨by simp, hj⟩))
    have hhigh := forcingSubsetMinimum_of_witness high L hiL (fun j hj => by
      cases j with
      | none => simpa [hadd i, high, forcingShiftedCubePhase] using hlim
      | some j =>
        rw [hadd i, hadd j]
        linarith [hmin _ (Finset.mem_erase.mpr ⟨by simp, hj⟩)])
    change forcingSubsetMinimum high L - forcingSubsetMinimum low L = _
    rw [hhigh, hlow, hadd i]
    ring

private theorem forcing_shifted_minimum_step_cancel {I : Type*} [Fintype I] [DecidableEq I]
    (shift : I → ℝ) (L : Finset (Option I)) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : I) (ha : δ ≤ shift a ∨ shift a ≤ -δ) :
    (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S *
      (forcingSubsetMinimum (forcingShiftedCubePhase δ shift S true) L -
        forcingSubsetMinimum (forcingShiftedCubePhase δ shift S false) L)) = 0 := by
  have hweight : (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S) = 0 := by
    letI : Nonempty I := ⟨a⟩
    exact forcingCubeWeight_sum (I := I)
  by_cases hmissing : ∃ i, some i ∉ L
  · obtain ⟨i, hi⟩ := hmissing
    apply forcing_cube_sum_independent_coordinate i
    intro S hS
    have he (higher : Bool) :
        forcingSubsetMinimum (forcingShiftedCubePhase δ shift (insert i S) higher) L =
          forcingSubsetMinimum (forcingShiftedCubePhase δ shift S higher) L := by
      apply forcing_minimum_congr
      intro j hj
      cases j with
      | none => rfl
      | some j =>
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [forcingShiftedCubePhase, forcingCubePhase, hji]
    rw [he true, he false]
  have hfull : ∀ i, some i ∈ L := by simpa using hmissing
  by_cases hnone : none ∈ L
  · rcases ha with hpos | hneg
    · apply forcing_cube_sum_independent_coordinate a
      intro S hS
      have he (higher : Bool) :
          forcingSubsetMinimum (forcingShiftedCubePhase δ shift (insert a S) higher) L =
            forcingSubsetMinimum (forcingShiftedCubePhase δ shift S higher) L := by
        apply forcing_minimum_congr_except_above_reference _ _ _ (some a) none hnone
        · intro j _ hj
          cases j with
          | none => rfl
          | some j =>
            have hji : j ≠ a := fun e => hj (congrArg some e)
            simp [forcingShiftedCubePhase, forcingCubePhase, hji]
        · rfl
        · cases higher <;> simp [forcingShiftedCubePhase, forcingCubePhase] <;> linarith
        · cases higher <;> simp [forcingShiftedCubePhase, forcingCubePhase, hS] <;> linarith
      rw [he true, he false]
    · simp_rw [forcing_shifted_step_below_reference L shift _ (hfull a) hδ hneg,
        ← Finset.sum_mul, hweight, zero_mul]
  · have hn : L.Nonempty := ⟨some a, hfull a⟩
    simp_rw [forcing_shifted_step_no_reference L shift _ _ hn hnone,
      ← Finset.sum_mul, hweight, zero_mul]

theorem forcing_shifted_full_phase_stencil_zero {I : Type*} [Fintype I] [DecidableEq I]
    (prime : Option I → ℝ) (shift : I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : I) (ha : δ ≤ shift a ∨ shift a ≤ -δ) :
    (∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S *
      (forcingWeightedMinimum prime (forcingShiftedCubePhase δ shift S true) Finset.univ -
        forcingWeightedMinimum prime (forcingShiftedCubePhase δ shift S false) Finset.univ)) = 0 := by
  simp only [forcingWeightedMinimum, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (forcingCubeWeight _) _ _, ← Finset.mul_sum,
    forcing_shifted_minimum_step_cancel shift _ hδ a ha, mul_zero, Finset.sum_const_zero]

end Erdos269Proof

end

/- Inlined local module ForcingSamplePhasePacket. -/
section


/-! The full-phase forcing stencil isolates one translated order term in a finite packet. -/

namespace Erdos269Proof

noncomputable def forcingPhaseStencil {I : Type*} [Fintype I]
    (value : Finset I → Bool → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset I).powerset, forcingCubeWeight S * (value S true - value S false)

private theorem forcingPhaseStencil_add {I : Type*} [Fintype I]
    (f g : Finset I → Bool → ℝ) :
    forcingPhaseStencil (fun S t => f S t + g S t) =
      forcingPhaseStencil f + forcingPhaseStencil g := by
  unfold forcingPhaseStencil
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  ring

private theorem forcingPhaseStencil_sum {I D : Type*} [Fintype I] [Fintype D]
    (c : D → ℝ) (f : D → Finset I → Bool → ℝ) :
    forcingPhaseStencil (fun S t => ∑ j, c j * f j S t) =
      ∑ j, c j * forcingPhaseStencil (f j) := by
  unfold forcingPhaseStencil
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro S hS
  ring

theorem forcing_phase_packet_stencil {I D : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D]
    (prime : Option I → ℝ) (centers : D → I → ℝ)
    (coefficient : D → ℝ) (affine : Finset I → Bool → ℝ) (emptyCopy : D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hzero : centers emptyCopy = 0)
    (houtside : ∀ i ≠ emptyCopy, ∃ a, δ ≤ centers i a ∨ centers i a ≤ -δ)
    (haffine : ∃ c : ℝ, ∀ S, affine S true - affine S false = c) :
    forcingPhaseStencil (fun S t =>
      (∑ i, coefficient i * forcingWeightedMinimum prime
        (forcingShiftedCubePhase δ (centers i) S t) Finset.univ) + affine S t) =
      coefficient emptyCopy * (-δ * ∏ j : Option I, (prime j - 1)) := by
  classical
  obtain ⟨c, hc⟩ := haffine
  have hnonlinear : ∀ i, forcingPhaseStencil (fun S t => forcingWeightedMinimum prime
      (forcingShiftedCubePhase δ (centers i) S t) Finset.univ) =
        if i = emptyCopy then -δ * ∏ j : Option I, (prime j - 1) else 0 := by
    intro i
    by_cases hi : i = emptyCopy
    · subst i
      rw [ite_eq_left rfl, hzero]
      have hphase (S : Finset I) (t : Bool) :
          forcingShiftedCubePhase δ (0 : I → ℝ) S t = forcingCubePhase δ S t := by
        funext j
        cases j <;> simp [forcingShiftedCubePhase, forcingCubePhase]
      simp only [hphase, forcingPhaseStencil]
      exact forcing_full_phase_stencil prime hδ
    · obtain ⟨a, ha⟩ := houtside i hi
      rw [ite_eq_right hi]
      exact forcing_shifted_full_phase_stencil_zero prime (centers i) hδ a ha
  have hlinear : forcingPhaseStencil affine = 0 := by
    unfold forcingPhaseStencil
    simp_rw [hc, ← Finset.sum_mul, forcingCubeWeight_sum, zero_mul]
  rw [forcingPhaseStencil_add, forcingPhaseStencil_sum, hlinear, add_zero]
  simp_rw [hnonlinear, mul_ite, mul_zero]
  simp

theorem forcing_phase_packet_quantitative {I D : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D]
    (prime : Option I → ℝ) (centers : D → I → ℝ)
    (coefficient : D → ℝ) (affine : Finset I → Bool → ℝ) (emptyCopy : D)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hp : ∀ j, 1 ≤ prime j) (hzero : centers emptyCopy = 0)
    (houtside : ∀ i ≠ emptyCopy, ∃ a, δ ≤ centers i a ∨ centers i a ≤ -δ)
    (haffine : ∃ c : ℝ, ∀ S, affine S true - affine S false = c)
    (hM : ∀ S t, |(∑ i, coefficient i * forcingWeightedMinimum prime
      (forcingShiftedCubePhase δ (centers i) S t) Finset.univ) + affine S t| ≤ M) :
    |coefficient emptyCopy| * (δ * ∏ j : Option I, (prime j - 1)) ≤
      (2 : ℝ) ^ (Fintype.card I + 1) * M := by
  let value (S : Finset I) (t : Bool) :=
    (∑ i, coefficient i * forcingWeightedMinimum prime
      (forcingShiftedCubePhase δ (centers i) S t) Finset.univ) + affine S t
  have h : |forcingPhaseStencil value| ≤ (2 : ℝ) ^ (Fintype.card I + 1) * M :=
    forcing_cube_stencil_upper_bound value hM
  dsimp only [value] at h
  rw [forcing_phase_packet_stencil prime centers coefficient affine emptyCopy hδ hzero houtside haffine,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg hδ,
    abs_of_nonneg (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hp j)))] at h
  exact h

theorem forcing_phase_packet_large_vertex {I D : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D]
    (prime : Option I → ℝ) (centers : D → I → ℝ)
    (coefficient : D → ℝ) (affine : Finset I → Bool → ℝ) (emptyCopy : D)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hp : ∀ j, 1 ≤ prime j) (hzero : centers emptyCopy = 0)
    (houtside : ∀ i ≠ emptyCopy, ∃ a, δ ≤ centers i a ∨ centers i a ≤ -δ)
    (haffine : ∃ c : ℝ, ∀ S, affine S true - affine S false = c)
    (hlarge : (2 : ℝ) ^ (Fintype.card I + 1) * M <
      |coefficient emptyCopy| * (δ * ∏ j : Option I, (prime j - 1))) :
    ∃ S t, M < |(∑ i, coefficient i * forcingWeightedMinimum prime
      (forcingShiftedCubePhase δ (centers i) S t) Finset.univ) + affine S t| := by
  by_contra h
  push Not at h
  exact (not_lt_of_ge (forcing_phase_packet_quantitative prime centers coefficient affine emptyCopy
    hδ hp hzero houtside haffine h)) hlarge

theorem forcing_sign_persists_on_block {V : Type*} (curvature : ℝ → V → ℝ)
    (times : Set ℝ) (phases : Set V) {t₀ : ℝ} {y₀ : V} {c phaseError timeError : ℝ}
    (hpoint : c + phaseError + timeError ≤ |curvature t₀ y₀|)
    (hphase : ∀ y ∈ phases, |curvature t₀ y - curvature t₀ y₀| ≤ phaseError)
    (htime : ∀ t ∈ times, ∀ y ∈ phases, |curvature t y - curvature t₀ y| ≤ timeError) :
    (∀ t ∈ times, ∀ y ∈ phases, c ≤ curvature t y) ∨
      (∀ t ∈ times, ∀ y ∈ phases, curvature t y ≤ -c) := by
  by_cases hsign : 0 ≤ curvature t₀ y₀
  · rw [abs_of_nonneg hsign] at hpoint
    left
    intro t ht y hy
    linarith [(abs_le.mp (hphase y hy)).1, (abs_le.mp (htime t ht y hy)).1]
  · rw [abs_of_nonpos (le_of_not_ge hsign)] at hpoint
    right
    intro t ht y hy
    linarith [(abs_le.mp (hphase y hy)).2, (abs_le.mp (htime t ht y hy)).2]

end Erdos269Proof

end

/- Inlined local module ForcingSampleProjectedCurvature. -/
section




/-! Curvature and its variations for the signed translated order corrections. -/

namespace Erdos269Proof

open Set

noncomputable def forcingProjectedCurvature {D E : Type*} [Fintype D]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (t : ℝ) (y : E) : ℝ :=
  forcingTimePacket P 3 shift (fun j => (sign j : ℝ) * phase j y) t

theorem forcing_projectedCurvature_deriv {D E : Type*} [Fintype D]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ) (y : E) :
    deriv (deriv (forcingTimePacket P 1 shift (fun j => (sign j : ℝ) * phase j y))) =
      fun t => forcingProjectedCurvature P shift sign phase t y :=
  forcingTimePacket_curvature P shift _

theorem forcing_principal_curvature_scales {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hr : 3 ≤ P.card) {U : ℝ} (hU : 1 ≤ U) :
    ∃ c A₃ A₄ : ℝ, 0 < c ∧ 0 < A₃ ∧ 0 < A₄ ∧
      ∀ {T t u : ℝ}, 2 ≤ T → T / 2 ≤ t → 1 ≤ u → u ≤ U * T →
        c * T ^ (P.card - 3) ≤ forcingPrincipal P 3 t ∧
        |forcingPrincipal P 3 u| ≤ A₃ * T ^ (P.card - 3) ∧
        |forcingPrincipal P 4 u| ≤ A₄ * T ^ (P.card - 3) / T := by
  let A (k : ℕ) := strictSmoothLeading P * (P.card.descFactorial k : ℝ) +
    strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ)
  let c := strictSmoothLeading P * (P.card.descFactorial 3 : ℝ) / 2 ^ (P.card - 3)
  have hA (k : ℕ) : 0 ≤ A k := by
    dsimp [A]
    exact add_nonneg (mul_nonneg (strictSmoothLeading_pos hP).le (Nat.cast_nonneg _))
      (mul_nonneg (forcingSmoothSecond_nonneg hP) (Nat.cast_nonneg _))
  have hc₀ : 0 < (P.card.descFactorial 3 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (strictSmoothLeading_pos hP) hc₀) (pow_pos (by norm_num) _)
  refine ⟨c, (A 3 + 1) * U ^ (P.card - 3), (A 4 + 1) * U ^ (P.card - 4), hc,
    mul_pos (by linarith [hA 3]) (pow_pos (by linarith) _),
    mul_pos (by linarith [hA 4]) (pow_pos (by linarith) _), ?_⟩
  intro T t u hT ht hu hu'
  have hT₀ : 0 < T := by linarith
  have ht₁ : 1 ≤ t := by linarith
  have hlower : c * T ^ (P.card - 3) ≤ forcingPrincipal P 3 t := by
    calc
      _ = (strictSmoothLeading P * (P.card.descFactorial 3 : ℝ)) *
          (T / 2) ^ (P.card - 3) := by dsimp [c]; rw [div_pow]; ring
      _ ≤ (strictSmoothLeading P * (P.card.descFactorial 3 : ℝ)) * t ^ (P.card - 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht _)
          (mul_nonneg (strictSmoothLeading_pos hP).le (Nat.cast_nonneg _))
      _ ≤ _ := (forcingPrincipal_derivative_bounds hP 3 ht₁).1
  have huBounds (k : ℕ) : |forcingPrincipal P k u| ≤
      (A k + 1) * U ^ (P.card - k) * T ^ (P.card - k) := by
    obtain ⟨hlo, hhi⟩ := forcingPrincipal_derivative_bounds hP k hu
    have hnonneg : 0 ≤ forcingPrincipal P k u := by
      apply le_trans _ hlo
      positivity [strictSmoothLeading_pos hP, show 0 ≤ u by linarith]
    rw [abs_of_nonneg hnonneg]
    calc
      _ ≤ A k * u ^ (P.card - k) := hhi
      _ ≤ (A k + 1) * (U * T) ^ (P.card - k) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hu' _)
          (pow_nonneg (by linarith) _) (by linarith [hA k])
      _ = _ := by rw [mul_pow, mul_assoc]
  refine ⟨hlower, huBounds 3, ?_⟩
  by_cases hr₃ : P.card = 3
  · rw [forcingPrincipal_fourth_zero_of_rank_three hr₃, abs_zero]
    positivity [hA 4, show 0 < U by linarith]
  · have hpow : P.card - 3 = P.card - 4 + 1 := by omega
    calc
      _ ≤ (A 4 + 1) * U ^ (P.card - 4) * T ^ (P.card - 4) := huBounds 4
      _ = _ := by rw [hpow, pow_succ]; field_simp

theorem forcing_projectedCurvature_phase_le {D E : Type*} [Fintype D] [PseudoMetricSpace E]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (t : ℝ) (x y : E) {A L : ℝ}
    (hprincipal : ∀ j, |forcingPrincipal P 3 (t + shift j)| ≤ A)
    (hphase : ∀ j, |phase j x - phase j y| ≤ L * dist x y) :
    |forcingProjectedCurvature P shift sign phase t x -
      forcingProjectedCurvature P shift sign phase t y| ≤
        A * ((∑ j, |(sign j : ℝ)|) * L) * dist x y := by
  unfold forcingProjectedCurvature forcingTimePacket
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(sign j : ℝ) * phase j x * forcingPrincipal P 3 (t + shift j) -
        (sign j : ℝ) * phase j y * forcingPrincipal P 3 (t + shift j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(sign j : ℝ)| * (L * dist x y * A) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show (sign j : ℝ) * phase j x * forcingPrincipal P 3 (t + shift j) -
          (sign j : ℝ) * phase j y * forcingPrincipal P 3 (t + shift j) =
          (sign j : ℝ) * ((phase j x - phase j y) * forcingPrincipal P 3 (t + shift j)) by ring,
        abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hphase j) (hprincipal j) (abs_nonneg _)
        ((abs_nonneg _).trans (hphase j))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem forcing_projectedCurvature_time_le {D E : Type*} [Fintype D]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (y : E) {s t : ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hprincipal : ∀ u ∈ uIcc s t, ∀ j, |forcingPrincipal P 4 (u + shift j)| ≤ A)
    (hphase : ∀ j, |phase j y| ≤ B) :
    |forcingProjectedCurvature P shift sign phase t y -
      forcingProjectedCurvature P shift sign phase s y| ≤
        A * ((∑ j, |(sign j : ℝ)|) * B) * |t - s| := by
  let g := forcingTimePacket P 3 shift (fun j => (sign j : ℝ) * phase j y)
  have hd (u : ℝ) : HasDerivAt g
      (forcingTimePacket P 4 shift (fun j => (sign j : ℝ) * phase j y) u) u :=
    forcingTimePacket_hasDerivAt P 3 shift _ u
  have hderiv (u : ℝ) (hu : u ∈ uIcc s t) :
      ‖forcingTimePacket P 4 shift (fun j => (sign j : ℝ) * phase j y) u‖ ≤
        A * ((∑ j, |(sign j : ℝ)|) * B) := by
    rw [Real.norm_eq_abs, forcingTimePacket]
    calc
      _ ≤ ∑ j, |(sign j : ℝ) * phase j y * forcingPrincipal P 4 (u + shift j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(sign j : ℝ)| * (B * A) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hphase j) (hprincipal u hu j) (abs_nonneg _) ((abs_nonneg _).trans (hphase j)))
          (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hderiv (left_mem_uIcc) (right_mem_uIcc)
  simpa only [g, forcingProjectedCurvature, Real.norm_eq_abs] using h

end Erdos269Proof

end

/- Inlined local module ForcingSampleCurvatureBlock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A quantitative sign at the block midpoint gives a common radius on every forcing block. -/

namespace Erdos269Proof

open Set

theorem forcing_full_block_eq_Icc {n : ℕ} (T T₀ : ℝ) (i : Fin n) :
    forcingFullBlock T T₀ i = Icc (T / 2 + (i.val : ℝ) * T₀)
      (T / 2 + ((i.val : ℝ) + 1) * T₀) := by
  ext t
  rw [forcingFullBlock, Metric.mem_closedBall, Real.dist_eq, abs_le, mem_Icc]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩

theorem forcing_full_block_in_window {T T₀ : ℝ} (hT : 0 ≤ T) (hT₀ : 0 < T₀)
    (i : Fin ⌊T / (2 * T₀)⌋₊) :
    forcingFullBlock T T₀ i ⊆ Icc (T / 2) T := by
  intro t ht
  rw [forcing_full_block_eq_Icc] at ht
  have hindex : (i.val : ℝ) + 1 ≤ (⌊T / (2 * T₀)⌋₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr i.isLt
  have hfloor := Nat.floor_le (div_nonneg hT (show 0 ≤ 2 * T₀ by positivity))
  have hcap := (le_div_iff₀ (show 0 < 2 * T₀ by positivity)).mp (hindex.trans hfloor)
  have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hT₀.le
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem forcing_projectedCurvature_sign_blocks {D E : Type*}
    [Fintype D] [PseudoMetricSpace E] [Zero E]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    {T T₀ w b q A₃ A₄ L B : ℝ}
    (hT : 0 ≤ T) (hT₀ : 0 < T₀) (hb : 0 < b) (hbw : b ≤ w) (hq : 0 < q)
    (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hprincipal₃ : ∀ t ∈ Icc (T / 2) T, ∀ j, |forcingPrincipal P 3 (t + shift j)| ≤ A₃)
    (hprincipal₄ : ∀ t ∈ Icc (T / 2) T, ∀ j, |forcingPrincipal P 4 (t + shift j)| ≤ A₄)
    (hphase : ∀ j x y, |phase j x - phase j y| ≤ L * dist x y)
    (hbound : ∀ j y, y ∈ Metric.closedBall 0 (2 * w) → |phase j y| ≤ B)
    (hphaseError : A₃ * ((∑ j, |(sign j : ℝ)|) * L) * b ≤ q)
    (htimeError : A₄ * ((∑ j, |(sign j : ℝ)|) * B) * (T₀ / 2) ≤ q)
    (hpoint : ∀ t ∈ Icc (T / 2) T, ∃ y ∈ Metric.closedBall (0 : E) w,
      3 * q ≤ |forcingProjectedCurvature P shift sign phase t y|) :
    ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → E, ∀ i,
      center i ∈ Metric.closedBall (0 : E) w ∧
      ForcingBlockCurvature (forcingProjectedCurvature P shift sign phase)
        (forcingFullBlock T T₀ i) (center i) b q := by
  let mid (i : Fin ⌊T / (2 * T₀)⌋₊) := T / 2 + ((i.val : ℝ) + 1 / 2) * T₀
  have hmid (i : Fin ⌊T / (2 * T₀)⌋₊) : mid i ∈ Icc (T / 2) T :=
    forcing_full_block_in_window hT hT₀ i (Metric.mem_closedBall_self (by positivity))
  choose center hcenter hcurvature using fun i => hpoint (mid i) (hmid i)
  refine ⟨center, fun i => ⟨hcenter i, ?_⟩⟩
  apply forcing_sign_persists_on_block (t₀ := mid i) (phaseError := q) (timeError := q)
  · linarith [hcurvature i]
  · intro y hy
    have h := forcing_projectedCurvature_phase_le P shift sign phase (mid i) y (center i)
      (hprincipal₃ _ (hmid i)) (fun j => hphase j y (center i))
    exact h.trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (by positivity)).trans hphaseError)
  · intro t ht y hy
    have hyt : y ∈ Metric.closedBall (0 : E) (2 * w) := by
      rw [Metric.mem_closedBall]
      calc
        dist y 0 ≤ dist y (center i) + dist (center i) 0 := dist_triangle _ _ _
        _ ≤ 2 * w := by linarith [Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp (hcenter i)]
    have ht' := forcing_full_block_in_window hT hT₀ i ht
    have hj : uIcc (mid i) t ⊆ Icc (T / 2) T := uIcc_subset_Icc (hmid i) ht'
    have h := forcing_projectedCurvature_time_le P shift sign phase y hA₄
      (fun u hu => hprincipal₄ u (hj hu)) (fun j => hbound j y hyt)
    have htDist : |t - mid i| ≤ T₀ / 2 := by
      simpa only [Real.dist_eq] using (Metric.mem_closedBall.mp ht)
    exact h.trans ((mul_le_mul_of_nonneg_left htDist (by positivity)).trans htimeError)

end Erdos269Proof

end
