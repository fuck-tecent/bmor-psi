import Conjectures.Erdos.P269.Part41
noncomputable section
/- Inlined local module SpectralPrimeConstantOrdering. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Fix the prime, clock and analytic data before selecting the recurring frames. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

noncomputable section

/-- The finite clock word, its common separation exponent, the spectral reservation
and the polylogarithmic preband are fixed independently of the source schedule. -/
structure SpectralPrimeFixedForcing {r : ℕ} (p : Fin r → ℕ) where
  P : Finset ℕ
  labels : Fin r ≃ P
  labelValue : ∀ i, (labels i : ℕ) = p i
  prime : ∀ q ∈ P, q.Prime
  card : P.card = r
  card_ge : 3 ≤ P.card
  ref : Fin r
  order : List P
  order_nodup : order.Nodup
  order_all : ∀ q, q ∈ order
  κ : ℕ
  kappa_ge : 2 ≤ κ
  cLog : ℝ
  cRecip : ℝ
  cSpeed : ℝ
  log_pos : 0 < cLog
  recip_pos : 0 < cRecip
  speed_pos : 0 < cSpeed
  logSep : PrimeLogSeparation (fun i => (labels i : ℕ)) cLog (κ : ℝ)
  logSepOnPrimes : PrimeLogSeparation (fun q : P => (q : ℕ)) cLog (κ : ℝ)
  recipSep : TwoCoordinateSeparation (spectralReciprocals (fun i => (labels i : ℕ))) cRecip (κ : ℝ)
  rotation : ∀ i j : Fin r, i ≠ j →
    ∃ c : ℝ, RotationFiniteType (Real.log (labels i : ℕ) / Real.log (labels j : ℕ)) κ c
  speed_floor : ∀ i, cSpeed ≤ spectralReciprocals (fun i => (labels i : ℕ)) i
  degree : ℕ
  reservation : PrimeSpectralReservation (fun i => (labels i : ℕ)) ref cSpeed degree
  Q : ℝ
  Q_ge : 1 ≤ Q
  periodCaps : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q ∧
    mainRowPeriods (fun j => (labels j : ℕ)) i ≤ Q
  logCaps : ∀ q : P, Q⁻¹ ≤ Real.log (q : ℕ) ∧ Real.log (q : ℕ) ≤ Q
  CU : ℝ
  CU_pos : 0 < CU
  preband : ∀ᶠ Y : ℝ in atTop,
    ∃ setup : ForcingClockPreband P (labels ref) Y 2 Q⁻¹ ((κ : ℝ) + 2) cLog (κ : ℝ),
      1 ≤ setup.U ∧ (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (((κ : ℝ) + 2) + 1))


theorem exists_spectralPrimeFixedForcing {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p)) :
    Nonempty (SpectralPrimeFixedForcing p) := by
  obtain ⟨P, labels, hlabels, _, hcard, hP, order, hn, hall⟩ := exists_prime_forcing_labels hp hinj
  let ref : Fin r := ⟨0, by omega⟩
  let primes : Fin r → ℕ := fun i => (labels i : ℕ)
  have heq : primes = p := funext hlabels
  have hprime : ∀ i, (primes i).Prime := heq.symm ▸ hp
  have hprime_inj : Function.Injective primes := heq.symm ▸ hinj
  have hprime_triple : r = 3 → LinearIndependent ℚ (spectralReciprocals primes) := heq.symm ▸ htriple
  obtain ⟨κ, hκ, cLog, cRecip, hcLog, hcRecip, hlog, hrecip, hrotation⟩ :=
    exists_prime_clock_exponent hprime hprime_inj
  obtain ⟨_, _, cSpeed, degree, _, _, _, hcSpeed, reservation⟩ :=
    prime_spectral_reserved_mesh hr primes hprime hprime_inj hprime_triple ref
  obtain ⟨Q, hQ, hperiod⟩ := exists_prime_clock_period_cap hprime
  have hκ₀ : 0 ≤ (κ : ℝ) := Nat.cast_nonneg _
  obtain ⟨_, hlogCaps, hlogOnPrimes, CU, hCU, hpreband⟩ :=
    exists_eventually_forcing_fixed_preband hP labels ref hQ hcLog hκ₀ hperiod hlog
  exact ⟨{
    P := P
    labels := labels
    labelValue := hlabels
    prime := hP
    card := hcard
    card_ge := hcard.symm ▸ hr
    ref := ref
    order := order
    order_nodup := hn
    order_all := hall
    κ := κ
    kappa_ge := hκ
    cLog := cLog
    cRecip := cRecip
    cSpeed := cSpeed
    log_pos := hcLog
    recip_pos := hcRecip
    speed_pos := hcSpeed
    logSep := hlog
    logSepOnPrimes := hlogOnPrimes
    recipSep := hrecip
    rotation := hrotation
    speed_floor := spectral_reservation_speed_floor reservation
    degree := degree
    reservation := reservation
    Q := Q
    Q_ge := hQ
    periodCaps := hperiod
    logCaps := hlogCaps
    CU := CU
    CU_pos := hCU
    preband := hpreband }⟩

namespace SpectralPrimeFixedForcing

-- Infer the consumer types from their checked originals.


variable {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)

theorem rank_ge (fixed : SpectralPrimeFixedForcing p) : 3 ≤ r := fixed.card ▸ fixed.card_ge

theorem kappa_nonneg : 0 ≤ (S.κ : ℝ) := Nat.cast_nonneg _

theorem Q_nonneg : 0 ≤ S.Q := zero_le_one.trans S.Q_ge

theorem ell_zero_pos : 0 < S.Q⁻¹ := inv_pos.mpr (zero_lt_one.trans_le S.Q_ge)

theorem ref_log_abs_le : |Real.log (S.labels S.ref : ℕ)| ≤ S.Q := by
  have h := S.logCaps (S.labels S.ref)
  rw [abs_of_nonneg (S.ell_zero_pos.le.trans h.1)]
  exact h.2

def orderCost : ℝ :=
  let primes := S.order.map (fun q => (q, (0 : ℤ)))
  let prime (a : S.P × ℤ) : ℝ := (a.1 : ℕ)
  max 0 (primes.toFinset.prod prime + (primes.map prime).prod - 1)

theorem orderCost_nonneg : 0 ≤ S.orderCost := le_max_left _ _

theorem orderCost_bound :
    (let primes := S.order.map (fun q => (q, (0 : ℤ)))
     let prime (a : S.P × ℤ) : ℝ := (a.1 : ℕ)
     primes.toFinset.prod prime + (primes.map prime).prod - 1) ≤ S.orderCost := le_max_right _ _

private def curvature_choice :=
  exists_dyadic_spectralClock_signedBlocks (ι := ℕ)
    S.prime S.card_ge S.labels S.ref S.order S.order_nodup S.order_all
    S.speed_pos S.log_pos S.recip_pos S.kappa_nonneg S.logSep S.recipSep S.speed_floor
    S.orderCost_nonneg S.orderCost_bound

def pairDegree : ℕ := Classical.choose S.curvature_choice

def rosterDegree : ℕ := Classical.choose (Classical.choose_spec S.curvature_choice)

def depth : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec S.curvature_choice))

theorem depth_nonneg : 0 ≤ S.depth :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.curvature_choice))).1

/-- The signed-block consumer at the three curvature constants fixed by this package. -/
def signedBlocks :=
  @And.right _ _ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.curvature_choice)))

private def sample_choice (denominator : ℤ) :=
  exists_dyadic_actual_source_sample_of_signed_corners.{0, 0} S.prime S.card_ge S.labels S.ref
    (S.labels S.ref).property denominator S.order S.order_nodup S.order_all
    (D := (S.κ : ℝ) + 2) S.speed_pos S.speed_floor S.kappa_nonneg S.Q_nonneg S.ell_zero_pos
    S.logCaps S.logSepOnPrimes (fun i => (S.periodCaps i).1) S.CU_pos.le
    S.orderCost_nonneg S.orderCost_bound

def sigma (denominator : ℤ) : ℝ := Classical.choose (S.sample_choice denominator)

theorem sigma_pos (denominator : ℤ) : 0 < S.sigma denominator :=
  (Classical.choose_spec (S.sample_choice denominator)).1

theorem sigma_le_half (denominator : ℤ) : S.sigma denominator ≤ 1 / 2 :=
  (Classical.choose_spec (S.sample_choice denominator)).2.1

/-- The literal sample consumer attached to the cap chosen before the forecast. -/
def actualSample (denominator : ℤ) :=
  @And.right _ _ (Classical.choose_spec (S.sample_choice denominator)).2

def C (_fixed : SpectralPrimeFixedForcing p) : ℝ := max 11 ((r : ℝ) + 1)

theorem ten_lt_C : 10 < S.C := (by norm_num : (10 : ℝ) < 11).trans_le (le_max_left _ _)

theorem rank_le_C : (r : ℝ) + 1 ≤ S.C := le_max_right _ _

def L : ℝ :=
  max ((r : ℝ) + 1) (max S.depth
    (max (1 + (1 + (S.κ : ℝ)) * ((S.pairDegree : ℝ) + 2))
      (1 + (1 + (S.κ : ℝ)) * ((S.rosterDegree + 1 : ℕ) : ℝ))))

theorem rank_le_L : (r : ℝ) + 1 ≤ S.L := le_max_left _ _

theorem depth_le_L : S.depth ≤ S.L := (le_max_left _ _).trans (le_max_right _ _)

theorem pair_le_L : 1 + (1 + (S.κ : ℝ)) * ((S.pairDegree : ℝ) + 2) ≤ S.L :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem roster_le_L : 1 + (1 + (S.κ : ℝ)) * ((S.rosterDegree + 1 : ℕ) : ℝ) ≤ S.L :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

def aCap (denominator : ℤ) : ℝ :=
  min (S.sigma denominator / 10) (1 / (S.κ : ℝ) / ((r : ℝ) + 1))

theorem aCap_pos (denominator : ℤ) : 0 < S.aCap denominator := by
  have hk : 0 < S.κ := lt_of_lt_of_le (by decide : 0 < 2) S.kappa_ge
  have hk' : 0 < (S.κ : ℝ) := by exact_mod_cast hk
  exact lt_min (div_pos (S.sigma_pos denominator) (by norm_num))
    (div_pos (one_div_pos.mpr hk') (by positivity))

theorem aCap_funded (denominator : ℤ) : 10 * S.aCap denominator ≤ S.sigma denominator := by
  have h : S.aCap denominator ≤ S.sigma denominator / 10 := min_le_left _ _
  linarith only [h]

theorem aCap_rotation (denominator : ℤ) :
    ((r : ℝ) + 1) * S.aCap denominator ≤ 1 / (S.κ : ℝ) := by
  have hr : 0 < (r : ℝ) + 1 := by positivity
  have h : S.aCap denominator ≤ 1 / (S.κ : ℝ) / ((r : ℝ) + 1) := min_le_right _ _
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp h

def A : ℝ := 16 * ((r : ℝ) + 1) * S.Q ^ 2

def frequently_main_frames (denominator : ℤ) (low high : List ℝ → ℝ) :=
  frequently_prime_forcing_main_frames S.prime S.labels S.ref
    (by have h := S.rank_ge; omega) S.reservation S.logSep S.kappa_nonneg S.speed_pos
    S.ten_lt_C S.rank_le_C S.rank_le_L (S.aCap_pos denominator) S.Q_ge
    (A := S.A) le_rfl S.periodCaps low high

end SpectralPrimeFixedForcing
end
end Erdos269Proof

end

/- Inlined local module SourceRootForcingMesh. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Preserving the mesh scale in the actual prospective forcing tubes. -/
namespace Erdos269Proof
namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}



theorem root_prospective_forcing_tube (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    {a C : ℝ} (hX : 1 ≤ X)
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) / (X ^ τ) ^ (2 * a) ≤ 1)
    (center : integerColumnSpace frame.columns) {T P : ℝ}
    (hT : (X ^ τ) ^ (1 - 4 * a) ≤ T) (hP : (X ^ τ) ^ (-C * a) ≤ P) (hPT : P ≤ T) :
    ∃ tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed,
      tube.center = center ∧ tube.T = T ∧ tube.P = P ∧
      tube.ε = latticeCoordinateConstantSum r / (X ^ τ) ^ (2 * a) ∧
      tube.nominalPopulation = T * P ^ frame.phaseRank / frame.timePhaseCovolume := by
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hY : 0 < X ^ τ := Real.rpow_pos_of_pos hX₀ _
  have hT₀ : 0 < T := (Real.rpow_pos_of_pos hY _).trans_le hT
  have hP₀ : 0 < P := (Real.rpow_pos_of_pos hY _).trans_le hP
  let N := WithLp 2 (ℝ × frame.time.toLinearMap.ker)
  let e := meshNormalizedCoordinates frame.time frame.speed frame.reference_time_speed hT₀.ne' hP₀.ne'
  have hb' := frame.mainMesh_hasBasis hT₀ hP₀ hPT hX hT hP hheight htime herr
  change ∃ basis : Module.Basis (Fin (Module.finrank ℝ N)) ℝ N,
    Submodule.span ℤ (Set.range basis) = frame.lattice.comap (e.symm.toLinearMap.restrictScalars ℤ) ∧
      ∀ j, ‖basis j‖ ≤ latticeCoordinateConstant (Module.finrank ℝ N) / X ^ (τ * (2 * a)) at hb'
  obtain ⟨basis, hb, hshort⟩ := hb'
  have hdim : Module.finrank ℝ N ≤ r := by
    rw [← e.toLinearEquiv.finrank_eq, frame.ambient_rank]
    exact frame.dimension_le
  let δ := latticeCoordinateConstantSum r / (X ^ τ) ^ (2 * a)
  have hpow : 0 < (X ^ τ) ^ (2 * a) := Real.rpow_pos_of_pos hY _
  have hδ : 0 < δ := div_pos (latticeCoordinateConstantSum_pos r) hpow
  have hshort' (j : Fin (Module.finrank ℝ N)) : ‖basis j‖ ≤ δ := by
    apply (hshort j).trans
    rw [Real.rpow_mul hX₀.le]
    exact div_le_div_of_nonneg_right (latticeCoordinateConstant_le_sum hdim) hpow.le
  have hη : (Module.finrank ℝ N : ℝ) * δ ≤ 1 := by
    apply le_trans _ hsmall
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hδ.le
  obtain ⟨tube, hcenter, ht, hp, hε⟩ := sourceStage_prospective_tube_from_mesh
    frame.lattice frame.time frame.speed frame.reference_time_speed center hT₀ hP₀ hδ basis hb hshort' hη
  refine ⟨tube, hcenter, ht, hp, hε, ?_⟩
  rw [tube.nominal_eq_tube_population, hcenter, ht, hp]
  exact frame.forcing_tube_population center hT₀ hP₀

end PrimeSpectralMeshFrame
end Erdos269Proof

end

/- Inlined local module SourceRootDensityMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The quantitative thin-window margins needed to exclude both possible ordinary kernels. -/

namespace Erdos269Proof

open Filter

theorem eventually_sourceRoot_density_margins (r : ℕ)
    {b β a ε κ c Cmass Cord Ctime Cphase R : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hc : 0 < c)
    (hMass : 0 < Cmass) (hOrd : 0 < Cord) (hTime : 0 < Ctime) (hPhase : 0 < Cphase) (hR : 0 ≤ R)
    (hMargin : (κ + 1) * (β + ε) < a) :
    let K := (2 + (r : ℝ)) ^ r
    ∀ᶠ Y : ℝ in atTop, ∀ occupied O Broad Height δ Gap : ℝ,
      Cmass * Y^b ≤ occupied → 0 ≤ O → O ≤ Cord * Y^(b+β) →
      0 ≤ Broad → Broad ≤ Ctime * Y^ε → 0 ≤ Height → Height ≤ Ctime * Y^ε →
      0 < δ → δ ≤ Cphase * Y^(-a+ε) → 0 ≤ Gap → Gap ≤ Cphase * Y^(-a+ε) →
      0 < occupied ∧ δ ≤ 1 ∧
      (K * O) * ((2 * Broad + 2 * δ) * (4 * R + 4)^r * δ) < occupied ∧
      ∀ B g : ℝ, 0 < B → c / B^κ ≤ g →
        B ≤ (K * O) * (2 * Height) / occupied →
        g ≤ (K * O) * (2 * Gap) / occupied → False := by
  intro K
  let CB := (K * Cord * (2 * Ctime)) / Cmass
  let CG := (K * Cord * (2 * Cphase)) / Cmass
  let CL := K * Cord * ((2 * Ctime + 2) * (4 * R + 4)^r * Cphase)
  have hK : 0 < K := by dsimp [K]; positivity
  have hCB : 0 < CB := by dsimp [CB]; positivity
  have hCG : 0 < CG := by dsimp [CG]; positivity
  have hSlope : β + 2 * ε < a := by
    have hz := mul_nonneg (sub_nonneg.mpr hκ) (add_nonneg hβ hε)
    nlinarith only [hz, hMargin, hβ]
  have hSmall := eventually_const_mul_rpow_lt Cphase (show -a+ε < 0 by linarith only [hSlope, hβ, hε])
  have hLine := eventually_const_mul_rpow_lt (CG / (c / CB^κ))
    (show -a + (κ+1)*(β+ε) < 0 by linarith only [hMargin])
  have hLarge := eventually_const_mul_rpow_lt (CL / Cmass)
    (show b+β+ε+(-a+ε) < b by linarith only [hSlope])
  filter_upwards [hSmall, hLine, hLarge, eventually_ge_atTop (1 : ℝ)] with Y hSmall hLine hLarge hY
  intro occupied O Broad Height δ Gap hn hO hOrdY hB hBY hHeight hHY hδ hδY hGap hGapY
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hn₀ : 0 < occupied := (mul_pos hMass (Real.rpow_pos_of_pos hY₀ b)).trans_le hn
  have hδ₁ : δ ≤ 1 := hδY.trans (by simpa only [Real.rpow_zero] using hSmall.le)
  have hLine' : CG * Y^(-a+(κ+1)*(β+ε)) < c / CB^κ := by
    have hp : 0 < c / CB^κ := div_pos hc (Real.rpow_pos_of_pos hCB _)
    have h := mul_lt_mul_of_pos_right hLine hp
    rwa [mul_right_comm (CG / (c / CB^κ)), div_mul_cancel₀ _ hp.ne', Real.rpow_zero, one_mul] at h
  have hLarge' : CL * Y^(b+β+ε+(-a+ε)) < Cmass * Y^b := by
    have h := mul_lt_mul_of_pos_right hLarge hMass
    rwa [mul_right_comm (CL / Cmass), div_mul_cancel₀ _ hMass.ne', mul_comm (Y^b) Cmass] at h
  have upper {X D exponent : ℝ} (hX : 0 ≤ X) (hD : 0 ≤ D) (hX' : X ≤ D * Y^exponent) :
      (K*O) * (2*X) / occupied ≤ (K*Cord*(2*D)/Cmass) * Y^(β+exponent) := by
    have hnum : (K*O) * (2*X) ≤ (K*Cord*(2*D)) * Y^(b+β+exponent) := calc
      _ ≤ (K*(Cord*Y^(b+β))) * (2*(D*Y^exponent)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hOrdY hK.le)
          (mul_le_mul_of_nonneg_left hX' (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add hY₀ (b+β) exponent]; ring
    have hnum₀ : 0 ≤ (K*Cord*(2*D)) * Y^(b+β+exponent) := by positivity
    calc
      _ ≤ ((K*Cord*(2*D)) * Y^(b+β+exponent)) / occupied := div_le_div_of_nonneg_right hnum hn₀.le
      _ ≤ ((K*Cord*(2*D)) * Y^(b+β+exponent)) / (Cmass * Y^b) :=
        div_le_div_of_nonneg_left hnum₀ (by positivity) hn
      _ = _ := by
        rw [show b+β+exponent = b+(β+exponent) by ring, Real.rpow_add hY₀ b (β+exponent)]
        field_simp [(Real.rpow_pos_of_pos hY₀ b).ne', hMass.ne'] <;> ring
  refine ⟨hn₀, hδ₁, ?_, ?_⟩
  · have hBroad : 2 * Broad + 2 * δ ≤ (2*Ctime+2) * Y^ε := by
      have hOne := Real.one_le_rpow hY hε
      linarith only [hBY, hδ₁, hOne]
    have hcap : (K*O) * ((2*Broad+2*δ) * (4*R+4)^r * δ) ≤
        (K*(Cord*Y^(b+β))) * (((2*Ctime+2)*Y^ε) * (4*R+4)^r * (Cphase*Y^(-a+ε))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hOrdY hK.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBroad (by positivity)) hδ.le
          |>.trans (mul_le_mul_of_nonneg_left hδY (by positivity))) (by positivity) (by positivity)
    have hEq : (K*(Cord*Y^(b+β))) * (((2*Ctime+2)*Y^ε) * (4*R+4)^r * (Cphase*Y^(-a+ε))) =
        CL * Y^(b+β+ε+(-a+ε)) := by
      rw [Real.rpow_add hY₀ (b+β+ε) (-a+ε), Real.rpow_add hY₀ (b+β) ε]
      dsimp [CL]
      ring
    exact (hcap.trans_eq hEq).trans_lt (hLarge'.trans_le hn)
  · intro B g hB₀ hArithmetic hB' hg'
    apply sourceRoot_line_power_contradiction hY₀ hB₀ (zero_le_one.trans hκ) hCB hc
      (hB'.trans (upper hHeight hTime.le hHY)) ?_ hArithmetic hLine'
    simpa only [CG, show β+(-a+ε) = -a+(β+ε) by ring] using hg'.trans (upper hGap hPhase.le hGapY)

end Erdos269Proof

end

/- Inlined local module SourceRootPopulation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Power bounds for the population and projected count at root scale. -/
namespace Erdos269Proof

open Filter

theorem sourceRoot_population_power (d : ℕ) {Y T P cov C_T C_P C_cov a u v w p : ℝ}
    (hY : 0 < Y) (hT₀ : 0 < C_T) (hP₀ : 0 < C_P) (hcov₀ : 0 < cov)
    (hCcov : 0 < C_cov)
    (hT : C_T * Y^(1-u) ≤ T) (hP : C_P * Y^(-a-v) ≤ P)
    (hcov : cov ≤ C_cov * Y^w) :
    (C_T * C_P^d / C_cov) * Y^(1-u-(a+v)*d-w-p) ≤
      (T * P^d / cov) / Y^p := by
  have hT' : 0 ≤ C_T * Y^(1-u) := by positivity
  have hP' : 0 ≤ C_P * Y^(-a-v) := by positivity
  have hp : 0 < Y^p := Real.rpow_pos_of_pos hY _
  have hw : 0 < Y^w := Real.rpow_pos_of_pos hY _
  have hnum : C_T * Y^(1-u) * (C_P * Y^(-a-v))^d ≤ T * P^d :=
    mul_le_mul hT (pow_le_pow_left₀ hP' hP d) (by positivity) (hT'.trans hT)
  have hnonneg : 0 ≤ C_T * Y^(1-u) * (C_P * Y^(-a-v))^d := by positivity
  calc
    _ = (C_T * Y^(1-u) * (C_P * Y^(-a-v))^d / (C_cov * Y^w)) / Y^p := by
      rw [mul_pow, ← Real.rpow_natCast (Y^(-a-v)) d, ← Real.rpow_mul hY.le]
      rw [show 1 - u - (a + v) * (d : ℝ) - w - p = ((1 - u) + (-a-v)*d) + (-w) + (-p) by ring,
        Real.rpow_add hY, Real.rpow_add hY, Real.rpow_add hY, Real.rpow_neg hY.le,
        Real.rpow_neg hY.le]
      field_simp [hp.ne', hw.ne', hCcov.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_left hnonneg hcov₀ hcov).trans
        (div_le_div_of_nonneg_right hnum hcov₀.le)) hp.le

theorem sourceRoot_early_threshold_power {Y ν : ℝ} (hY : 1 ≤ Y) (hν : ν ≤ 1) :
    (mainFundedThreshold Y ν : ℝ) + 1 ≤ 3 * Y^(1-ν) := by
  have hy := Real.one_le_rpow hY (sub_nonneg.mpr hν)
  have hc : (mainFundedThreshold Y ν : ℝ) < Y^(1-ν) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

theorem sourceRoot_ordinary_projection_power (r k : ℕ) {Y ν C ε : ℝ}
    (hY : 1 ≤ Y) (hν : ν ≤ 1) (hC : 0 ≤ C) (hk : (k : ℝ) ≤ C * Y^ε) :
    (k : ℝ)^r * ((mainFundedThreshold Y ν : ℝ) + 1) ≤
      (3 * C^r) * Y^(1-ν + ε*r) := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  calc
    _ ≤ (C * Y^ε)^r * (3 * Y^(1-ν)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _)
        (sourceRoot_early_threshold_power hY hν) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (Y^ε) r, ← Real.rpow_mul hy.le, Real.rpow_add hy]
      ring

theorem eventually_sourceRoot_mesh_margin (s : ℕ) {a p C : ℝ} (ha : 0 < a)
    (hp : p < 2 * a) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ δ : ℝ, 0 ≤ δ → δ ≤ C / Y^(2*a) →
      δ * (2 + (s : ℝ) * δ)^s * Y^p < 1 := by
  let K := (2 + (s : ℝ) * C)^s
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_lt (C*K) (show p - 2*a < 0 by linarith)] with Y hY hSmall
  intro δ hδ hδbound
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hδC : δ ≤ C := hδbound.trans
    (div_le_self hC (Real.one_le_rpow hY (by positivity)))
  have hpow : (2 + (s : ℝ)*δ)^s ≤ K :=
    pow_le_pow_left₀ (by positivity) (by gcongr) s
  calc
    _ ≤ (C / Y^(2*a)) * K * Y^p := mul_le_mul_of_nonneg_right
      (mul_le_mul hδbound hpow (by positivity) (by positivity)) (by positivity)
    _ = (C*K) * Y^(p-2*a) := by
      rw [Real.rpow_sub hy]
      ring
    _ < _ := by simpa only [Real.rpow_zero] using hSmall

end Erdos269Proof

end

/- Inlined local module SourceRootUniformMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Fix the numerical margins before the root dimensions and labels are selected. -/
namespace Erdos269Proof

open Filter

theorem eventually_sourceRoot_all_density_margins (r : ℕ)
    {b β a ε κ c Cmass Cord Ctime Cphase R : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hκ : 1 ≤ κ) (hc : 0 < c)
    (hMass : 0 < Cmass) (hOrd : 0 < Cord) (hTime : 0 < Ctime) (hPhase : 0 < Cphase) (hR : 0 ≤ R)
    (hMargin : (κ + 1) * (β + ε) < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ s ≤ r, let K := (2 + (s : ℝ))^s
      ∀ occupied O Broad Height δ Gap : ℝ,
        Cmass * Y^b ≤ occupied → 0 ≤ O → O ≤ Cord * Y^(b+β) →
        0 ≤ Broad → Broad ≤ Ctime * Y^ε → 0 ≤ Height → Height ≤ Ctime * Y^ε →
        0 < δ → δ ≤ Cphase * Y^(-a+ε) → 0 ≤ Gap → Gap ≤ Cphase * Y^(-a+ε) →
        0 < occupied ∧ δ ≤ 1 ∧
        (K * O) * ((2 * Broad + 2 * δ) * (4 * R + 4)^s * δ) < occupied ∧
        ∀ B g : ℝ, 0 < B → c / B^κ ≤ g →
          B ≤ (K * O) * (2 * Height) / occupied →
          g ≤ (K * O) * (2 * Gap) / occupied → False := by
  have h := eventually_all.mpr (fun s : Fin (r+1) =>
    eventually_sourceRoot_density_margins (s : ℕ)
      (b := b) hβ hε hκ hc hMass hOrd hTime hPhase hR hMargin)
  exact h.mono (fun _ hY s hs => hY ⟨s, Nat.lt_succ_of_le hs⟩)

theorem eventually_sourceRoot_all_mesh_margins (r : ℕ) {a p C : ℝ}
    (ha : 0 < a) (hp : p < 2 * a) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ s ≤ r, ∀ δ : ℝ, 0 ≤ δ → δ ≤ C / Y^(2*a) →
      δ * (2 + (s : ℝ) * δ)^s * Y^p < 1 := by
  have h := eventually_all.mpr (fun s : Fin (r+1) =>
    eventually_sourceRoot_mesh_margin (s : ℕ) ha hp hC)
  exact h.mono (fun _ hY s hs => hY ⟨s, Nat.lt_succ_of_le hs⟩)

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingProspectiveWindow. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Uniform forecasts over every prospective compressed tube on an actual dyadic frame. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_compressed_mesh_window {a C cT cP Pupper : ℝ}
    (ha : 0 < a) (ha' : 4 * a < 1) (hC : 10 < C) (hcT : 0 < cT) (hcP : 0 < cP) :
    ∀ᶠ Y : ℝ in atTop, ∀ {θ ω T P timeLoss phaseLoss T' P' : ℝ},
      cT * Y ^ (1 - θ) ≤ T → cP * Y ^ (-a - ω) ≤ P → P ≤ Pupper →
      θ + timeLoss ≤ 3 * a → a + ω + phaseLoss ≤ 10 * a →
      T * Y ^ (-timeLoss) ≤ T' → P * Y ^ (-phaseLoss) ≤ P' → P' ≤ P →
      Y ^ (1 - 4 * a) ≤ T' / 4 ∧ Y ^ (-C * a) ≤ P' ∧ P' ≤ T' / 4 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_forcing_mesh_window (M := Pupper) ha ha' hC (show 0 < cT / 4 by positivity) hcP]
    with Y hY hwindow
  intro θ ω T P timeLoss phaseLoss T' P' ht hp hpUpper htLoss hpLoss ht' hp' hpp
  have hY₀ := zero_lt_one.trans_le hY
  have htime : cT * Y ^ (1 - 3 * a) ≤ T' := calc
    _ ≤ cT * Y ^ ((1 - θ) + -timeLoss) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hcT.le
    _ = (cT * Y ^ (1 - θ)) * Y ^ (-timeLoss) := by rw [Real.rpow_add hY₀, mul_assoc]
    _ ≤ T * Y ^ (-timeLoss) := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hY₀.le _)
    _ ≤ T' := ht'
  have hphase : cP * Y ^ (-10 * a) ≤ P' := calc
    _ ≤ cP * Y ^ ((-a - ω) + -phaseLoss) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hcP.le
    _ = (cP * Y ^ (-a - ω)) * Y ^ (-phaseLoss) := by rw [Real.rpow_add hY₀, mul_assoc]
    _ ≤ P * Y ^ (-phaseLoss) := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY₀.le _)
    _ ≤ P' := hp'
  exact hwindow _ _ (by calc
    _ = cT * Y ^ (1 - 3 * a) / 4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right htime (by norm_num))
    hphase (hpp.trans hpUpper)

theorem eventually_forcing_forecast_mesh (r : ℕ) {a p : ℝ} (ha : 0 < a) (hp : p < 2 * a) :
    ∀ᶠ Y : ℝ in atTop,
      let ε := latticeCoordinateConstantSum r / Y ^ (2 * a)
      (r : ℝ) * ε ≤ 1 / 2 ∧ ∀ s : ℕ, s ≤ r → ∀ density : ℝ, density ≤ Y ^ p →
        ε * (2 + (s : ℝ) * ε) ^ s * density < 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_forcing_spectral_mesh_small r ha,
    eventually_sourceRoot_all_mesh_margins r ha hp (latticeCoordinateConstantSum_pos r).le]
    with Y hY hsmall hlimit
  let ε := latticeCoordinateConstantSum r / Y ^ (2 * a)
  have hε : 0 < ε := div_pos (latticeCoordinateConstantSum_pos r) (Real.rpow_pos_of_pos hY _)
  have hR : (r : ℝ) * ε ≤ 1 / 2 := by simpa only [ε, mul_div_assoc] using hsmall
  refine ⟨hR, fun s hs density hd => ?_⟩
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_lt (hlimit s hs ε hε.le le_rfl)


theorem PrimeForcingBudget.eventually_dyadic_prospective_family
    {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c cT cP Pupper : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hC : 10 < C) (hcT : 0 < cT) (hcP : 0 < cP) (hp : budget.p < 2 * budget.a) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c),
      let Y := spectralDyadic n ^ τ
      let ε := latticeCoordinateConstantSum r / Y ^ (2 * budget.a)
      frame.timePhaseCovolume ≤ forcingCovolumeCoefficient frame.phaseRank * Y ^ budget.β ∧
      ∀ {θ ω T P timeLoss phaseLoss : ℝ},
        cT * Y ^ (1 - θ) ≤ T → cP * Y ^ (-budget.a - ω) ≤ P → P ≤ Pupper →
        θ + timeLoss ≤ 3 * budget.a → budget.a + ω + phaseLoss ≤ 10 * budget.a →
        let family := sourceStageCompressedTubes frame.lattice frame.time frame.speed
          frame.reference_time_speed Y T P timeLoss phaseLoss ε
        (∀ {T' P' : ℝ}, T * Y ^ (-timeLoss) ≤ T' → T' ≤ T →
          P * Y ^ (-phaseLoss) ≤ P' → P' ≤ P →
          ∃ tube ∈ family, tube.T = T' / 4 ∧ tube.P = P') ∧
        ∀ tube ∈ family,
          ((1 / 2 : ℝ) ^ Module.finrank ℝ (integerColumnSpace frame.columns) * tube.nominalPopulation
            ≤ (tube.bases.card : ℝ) ∧
            (tube.bases.card : ℝ) ≤ (3 / 2 : ℝ) ^ Module.finrank ℝ (integerColumnSpace frame.columns) *
              tube.nominalPopulation) ∧
          ∀ density : ℝ, density ≤ Y ^ budget.p →
            let s := Module.finrank ℝ (WithLp 2 (ℝ × frame.time.toLinearMap.ker))
            tube.ε * (2 + (s : ℝ) * tube.ε) ^ s * density < 1 := by
  have hy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hy.eventually (eventually_forcing_compressed_mesh_window (Pupper := Pupper)
      budget.a_pos budget.time_exponent_margin hC hcT hcP),
    hy.eventually (eventually_forcing_forecast_mesh r budget.a_pos hp),
    budget.eventually_dyadic_mesh (v := v) (ref := ref) (c := c) hτ hh hcap hL] with n hw hs hm
  intro frame
  dsimp only
  let Y := spectralDyadic n ^ τ
  let ε := latticeCoordinateConstantSum r / Y ^ (2 * budget.a)
  have hR : (r : ℝ) * ε ≤ 1 / 2 := hs.1
  have hε : 0 < ε := div_pos (latticeCoordinateConstantSum_pos r)
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by unfold spectralDyadic; positivity) _) _)
  have hX : 1 ≤ spectralDyadic n := by unfold spectralDyadic; exact one_le_pow₀ (by norm_num)
  have hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) / Y ^ (2 * budget.a) ≤ 1 := by
    simpa only [ε, mul_div_assoc] using (hR.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  obtain ⟨_, hheight, htime, herr, _, _⟩ := budget.margins h hh hcap
  refine ⟨(hm frame).covolume_le, ?_⟩
  intro θ ω T P timeLoss phaseLoss hT hP hUpper htl hpl
  refine ⟨?_, ?_⟩
  · intro T' P' hT' hT'' hP' hP''
    obtain ⟨ht, hphase, hphaseTime⟩ := hw hT hP hUpper htl hpl hT' hP' hP''
    obtain ⟨tube, hc, htube, hptube, he, _⟩ := frame.root_prospective_forcing_tube hX hheight.le htime.le
      herr.le hsmall ((3 * (T' / 4)) • frame.speed) ht hphase hphaseTime
    refine ⟨tube, ⟨?_, ?_, ?_, by rwa [hptube], by rwa [hptube], he⟩, htube, hptube⟩
    · rwa [htube]
    · linarith
    · linarith
  · intro tube htube
    have he : tube.ε = ε := htube.2.2.2.2.2
    have hDim : Module.finrank ℝ (integerColumnSpace frame.columns) ≤ r :=
      frame.ambient_rank.le.trans frame.dimension_le
    have hNdim : Module.finrank ℝ (WithLp 2 (ℝ × frame.time.toLinearMap.ker)) ≤ r := by
      rw [← tube.coordinates.toLinearEquiv.finrank_eq]
      exact hDim
    refine ⟨tube.card_bounds_of_small_mesh ?_, ?_⟩
    · rw [he]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hDim) hε.le).trans hR
    · intro density hd
      rw [he]
      exact hs.2 _ hNdim density hd

end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceStartup. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! The complete initial source domain and pre-multiplier label band. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

theorem sourceStage_centered_tube_bases {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (T P : ℝ) :
    ∃ bases : Finset Γ, ∀ x, x ∈ bases ↔ x ∈ sourceStageTubeOuter Γ time direction hdir T P := by
  let outer := sourceChamberPhysicalTube time direction hdir 0 T P
  have hB : Bornology.IsBounded (Metric.closedBall (0 : E) (T * ‖direction‖ + P)) := Metric.isBounded_closedBall
  have hOuter : Bornology.IsBounded outer := by
    refine hB.subset ?_
    intro x hx
    have hp : |time x| ≤ T ∧ ‖sourceChamberPhaseCoordinate time direction hdir x‖ ≤ P := by
      simpa only [outer, sourceChamberPhysicalTube, Set.mem_ofPred_eq, sub_zero] using hx
    have hx' : x = time x • direction + (sourceChamberPhaseCoordinate time direction hdir x : E) := by
      change x = time x • direction + (x - time x • direction)
      abel
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖x‖ ≤ ‖time x • direction‖ + ‖sourceChamberPhaseCoordinate time direction hdir x‖ := by
        conv_lhs => rw [hx']
        exact norm_add_le _ _
      _ ≤ T * ‖direction‖ + P := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)) hp.2
  exact sourceRoot_outer_base_clip Γ outer hOuter

def PrimeForcingRankNumerics.initialTubeFamily {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (Y : ℝ) : Set (SourceStageProspectiveTube Γ time direction hdir) :=
  sourceStageCompressedTubes Γ time direction hdir Y Y (Y ^ (-a)) (R.radiusLossFrom 0)
    (R.radiusLossFrom 0) (latticeCoordinateConstantSum r / Y ^ (2 * a))

structure SpectralPrimeSourceStartup {r d : ℕ} {p : Fin r → ℕ}
    (S : SpectralPrimeFixedForcing p) {a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high)
    (densityExp β : ℝ) (ratioKeyCap : ℕ) (Y : ℝ)
    {X h H τ ℓ μ g : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
      S.ref X h H τ ℓ μ g S.cSpeed) where
  large : 1 ≤ Y
  setup : ForcingClockPreband S.P (S.labels S.ref) Y 2 S.Q⁻¹ ((S.κ : ℝ) + 2) S.cLog (S.κ : ℝ)
  short_pos : 1 ≤ setup.U
  short_polylog : (setup.U : ℝ) ≤ S.CU * (Real.log Y) ^ ((S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1))
  short_power : (setup.U : ℝ) ≤ Y ^ densityExp
  band_power : (2 * sourceStagePreMuBand ratioKeyCap setup.U : ℝ) ≤ Y ^ densityExp
  root_caps_power :
    let C := sourceStageSuffixCaps (R.labelPlan Y large)
    ((C.1 + C.2 : ℤ) : ℝ) ≤ Y ^ adaptiveScheduleCost
      (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r) [] R.stages
  planned_slots : ∀ pre η post, R.stages = pre ++ η :: post →
    2048 ≤ Y ^ η ∧
      (((sourceForcingCapacity r R.bands low high pre).slots r
        (sourceForcingWidthBands (low pre) (high pre) η)) : ℝ) ≤ Y ^ η
  bases : Finset frame.lattice
  bases_exact : ∀ x, x ∈ bases ↔
    x ∈ sourceStageTubeOuter frame.lattice frame.time frame.speed frame.reference_time_speed Y (Y ^ (-a))
  covolume : frame.timePhaseCovolume ≤ forcingCovolumeCoefficient frame.phaseRank * Y ^ β
  prospective_cover : ∀ {T P : ℝ}, Y * Y ^ (-R.radiusLossFrom 0) ≤ T → T ≤ Y →
    Y ^ (-a) * Y ^ (-R.radiusLossFrom 0) ≤ P → P ≤ Y ^ (-a) →
    ∃ tube ∈ R.initialTubeFamily frame.lattice frame.time frame.speed frame.reference_time_speed Y,
      tube.T = T / 4 ∧ tube.P = P
  prospective_mesh :
    ∀ tube ∈ R.initialTubeFamily frame.lattice frame.time frame.speed frame.reference_time_speed Y,
      ((1 / 2 : ℝ) ^ Module.finrank ℝ (integerColumnSpace frame.columns) * tube.nominalPopulation
        ≤ (tube.bases.card : ℝ) ∧
        (tube.bases.card : ℝ) ≤ (3 / 2 : ℝ) ^ Module.finrank ℝ (integerColumnSpace frame.columns) *
          tube.nominalPopulation) ∧
      let s := Module.finrank ℝ (WithLp 2 (ℝ × frame.time.toLinearMap.ker))
      tube.ε * (2 + (s : ℝ) * tube.ε) ^ s * Y ^ densityExp < 1

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
  {a densityExp β Y X h H τ ℓ μ g : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}
  (A : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)

def M : ℕ := sourceStagePreMuBand ratioKeyCap A.setup.U

theorem M_pos : 0 < A.M := by unfold M sourceStagePreMuBand; positivity

def plan : List SourceStageStepBounds := R.labelPlan Y A.large

theorem plan_length : A.plan.length = r + 1 := R.labelPlan_length Y A.large

def caps (i : ℕ) : ℤ × ℤ := sourceStageSuffixCaps (A.plan.drop i)

theorem caps_pos (i : ℕ) : 1 ≤ (A.caps i).1 ∧ 0 ≤ (A.caps i).2 := sourceStage_suffix_caps_pos _

def outer (_A : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame) : Set frame.lattice :=
  sourceStageTubeOuter frame.lattice frame.time frame.speed frame.reference_time_speed Y (Y ^ (-a))

def family (_A : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame) :=
  R.initialTubeFamily frame.lattice frame.time frame.speed frame.reference_time_speed Y

def labels : Finset (ℤ × ℤ) :=
  forcingInitialClassificationLabels A.M A.setup.U (A.caps 0).1 (A.caps 0).2

def domain : SourceStageDomain frame.lattice := fun x h m => x ∈ A.bases ∧ (h,m) ∈ A.labels

theorem tube_bases_subset {tube} (ht : tube ∈ A.family) : tube.bases ⊆ A.bases := by
  intro x hx
  exact (A.bases_exact x).mpr (sourceStageCompressedTubes_bases_subset_outer ht hx)

theorem domain_of_forecast {x : frame.lattice} {h m : ℤ}
    (hf : sourceStageForecastDomain A.outer A.M A.setup.U (A.caps 0).1 (A.caps 0).2 x h m) :
    A.domain x h m :=
  ⟨(A.bases_exact _).mpr hf.1, forcing_initial_classification_of_forecast A.M_pos hf⟩

theorem label_max (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit) :
    (2 * (A.M : ℝ)) * (((A.caps 0).1 : ℝ) + ((A.caps 0).2 : ℝ)) ≤ Y ^ (R.ε / 2) := by
  have hy := zero_lt_one.trans_le A.large
  have hpower := A.root_caps_power
  simp only [Int.cast_add] at hpower
  have hs := (R.source_word_rates hp₀ hp).1
  let cost := adaptiveScheduleCost
    (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r) [] R.stages
  have hcap₀ : 0 ≤ (((A.caps 0).1 : ℝ) + ((A.caps 0).2 : ℝ)) := by
    have hpos := A.caps_pos 0
    exact add_nonneg (by exact_mod_cast zero_le_one.trans hpos.1) (by exact_mod_cast hpos.2)
  calc
    _ ≤ Y ^ densityExp * Y ^ cost :=
      mul_le_mul A.band_power hpower hcap₀ (Real.rpow_nonneg hy.le _)
    _ = Y ^ (cost + densityExp) := by rw [← Real.rpow_add hy, add_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le A.large hs.le

theorem label_bounds (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit)
    {l : ℤ × ℤ} (hl : l ∈ A.labels) :
    |(l.1 : ℝ)| ≤ Y ^ (R.ε / 2) ∧ 0 < l.2 ∧ (l.2 : ℝ) ≤ Y ^ (R.ε / 2) := by
  obtain ⟨hh₀, hh₁, hm₀, hm₁⟩ := (mem_forcingInitialClassificationLabels _ _ _ _ _ _).mp hl
  have hU : A.setup.U ≤ 2 * A.M := by
    have h := sourceStage_preMu_band_reserve ratioKeyCap A.setup.U
    change A.setup.U ≤ 2 * sourceStagePreMuBand ratioKeyCap A.setup.U
    omega
  have hA := (A.caps_pos 0).1
  have hH := (A.caps_pos 0).2
  have hU' : (A.setup.U : ℝ) ≤ 2 * (A.M : ℝ) := by exact_mod_cast hU
  have hA' : (1 : ℝ) ≤ (A.caps 0).1 := by exact_mod_cast hA
  have hH' : (0 : ℝ) ≤ (A.caps 0).2 := by exact_mod_cast hH
  have hM₀ : 0 ≤ 2 * (A.M : ℝ) := by positivity
  have hneg : -(A.setup.U : ℝ) - 2 * (A.M : ℝ) * ((A.caps 0).2 : ℝ) ≤ (l.1 : ℝ) := by
    exact_mod_cast hh₀
  have hhi : (l.1 : ℝ) ≤ A.setup.U := by exact_mod_cast hh₁
  have hscale : (l.2 : ℝ) ≤ 2 * (A.M : ℝ) * ((A.caps 0).1 : ℝ) := by exact_mod_cast hm₁
  have hmax := A.label_max hp₀ hp
  have hunit := mul_le_mul_of_nonneg_left hA' hM₀
  have htail := mul_nonneg hM₀ hH'
  rw [mul_add] at hmax
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hm₀, by linarith⟩

end SpectralPrimeSourceStartup


theorem PrimeForcingBudget.eventually_dyadic_source_startup
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
    {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (ratioKeyCap : ℕ) {h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hp : budget.p ≤ R.densityLimit) :
    ∀ᶠ n : ℕ in atTop,
      ∀ frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
        (spectralDyadic n) h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed,
      Nonempty (SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap (spectralDyadic n ^ τ) frame) := by
  let Y (n : ℕ) := spectralDyadic n ^ τ
  let θ := R.radiusLossFrom 0
  have hy := spectralDyadic_rpow_tendsto hτ
  have hsmall : budget.p < 2 * budget.a := by linarith [R.density_aperture, budget.a_pos]
  have hf := budget.eventually_dyadic_prospective_family (v := spectralReciprocals (fun i => (S.labels i : ℕ)))
    (ref := S.ref) (c := S.cSpeed) (cT := 1) (cP := 1) (Pupper := 1)
    hτ hh hcap S.rank_le_L S.ten_lt_C zero_lt_one zero_lt_one hsmall
  have hband := eventually_forcing_preband_source_caps ratioKeyCap S.CU_pos.le budget.p_pos
    (power := (S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1))
  filter_upwards [hf, hy.eventually S.preband, hy.eventually hband,
    hy.eventually R.eventually_labelPlan_suffix] with n hfamily hshort hM hplan
  intro frame
  have hX : 1 ≤ spectralDyadic n := by unfold spectralDyadic; exact one_le_pow₀ (by norm_num)
  have hY : 1 ≤ Y n := Real.one_le_rpow hX hτ.le
  have hphase : Y n ^ (-budget.a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hY (neg_nonpos.mpr budget.a_pos.le)
  obtain ⟨hθ, hpowers, _⟩ := R.radiusLoss_total
  have hdiv : budget.a / (16 * ((r : ℝ) + 1)) ≤ budget.a :=
    div_le_self budget.a_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have ht : 0 + θ ≤ 3 * budget.a := by linarith [hpowers.trans_le hdiv, budget.a_pos]
  have hw : budget.a + 0 + θ ≤ 10 * budget.a := by linarith [hpowers.trans_le hdiv, budget.a_pos]
  obtain ⟨hcov, hfamily⟩ := hfamily frame
  obtain ⟨hcover, hmesh⟩ := hfamily (θ := 0) (ω := 0) (T := Y n) (P := Y n ^ (-budget.a))
    (timeLoss := θ) (phaseLoss := θ) (by simp [Y]) (by simp [Y]) hphase ht hw
  obtain ⟨setup, hU, hUlog⟩ := hshort
  obtain ⟨hUp, hMp⟩ := hM setup.U hU hUlog
  obtain ⟨hlocal, hall⟩ := hplan hY
  have hroot := hall [] R.stages (by simp)
  obtain ⟨bases, hExact⟩ := sourceStage_centered_tube_bases frame.lattice frame.time frame.speed
    frame.reference_time_speed (Y n) (Y n ^ (-budget.a))
  refine ⟨⟨hY, setup, hU, hUlog, hUp, hMp, ?_, hlocal, bases, hExact, hcov, hcover, ?_⟩⟩
  · simpa only [List.length_nil, List.drop_zero] using hroot
  · intro tube htube
    obtain ⟨hc, hm⟩ := hmesh tube htube
    exact ⟨hc, hm _ le_rfl⟩

end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceInitialRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Start the bounded original classification on the common physical tube and label envelope. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
    {a densityExp β Y X h H τ ℓ μ g : ℝ} {low high : List ℝ → ℝ}
    {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
    {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
      S.ref X h H τ ℓ μ g S.cSpeed}
    (startup : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)

def HasInitialChoices {A c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands) (cap : Finset ℤ) (B : ℤ) (Hmax : ℝ) : Prop :=
  ∃ choices : ∀ i term, G.InitialChoice startup.domain i term,
    ∀ i term, term ∈ G.initialTerms i →
      G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed startup.family
        startup.bases startup.labels (Y ^ densityExp) startup.M startup.setup.U cap i term (choices i term) ∧
      G.InitialChoiceBoxBound i term startup.bases startup.labels (Y ^ densityExp) B Hmax (choices i term)



theorem initial_choices_of_caps
    {A : ℝ} {c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
    (hP : ∀ q ∈ S.P, q.Prime) (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit)
    {B : ℤ} (hB : 0 ≤ B) {Hmax : ℝ} (hH : 0 ≤ Hmax) (hBH : (B : ℝ) ≤ Hmax)
    (hHeight : Y ^ (R.ε / 2) ≤ Hmax)
    (hBase : ∀ x ∈ startup.bases, ∀ j,
      |(SourceRootOwnReal.integerOwn j (integerColumnSpace frame.columns) x : ℝ)| ≤ Hmax)
    (cap : Finset ℤ) (hCap : 0 < cap.card) (hCapHeight : ∀ n ∈ cap, |(n : ℝ)| ≤ Hmax)
    (hBox : ∀ i term, term ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand (i := i) term.2.1) →
      ∀ x ∈ startup.bases, ∀ tag ∈ startup.labels, ∀ z ∈ G.initialTermCrossing i term tag.2
        (SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x + tag.1),
        (∀ k, |z k| ≤ B * tag.2) ∧
        ∀ k, mainSignedOrdinaryLift i z
          (SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x + tag.1) k ∈ cap)
    (hDense : ∀ i term, term ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand (i := i) term.2.1) →
      ∀ tube ∈ startup.family, ∀ tag ∈ startup.labels,
        tube.nominalPopulation / Y ^ densityExp ≤ (G.initialOccupied i term tube.bases tag.1 tag.2).card →
        ∃ D : G.InitialDenseData i term startup.bases startup.labels (Y ^ densityExp),
          MainPrimeOrientedRoster.InitialDenseData.witnessBound G i term D Hmax) :
    startup.HasInitialChoices G cap B Hmax := by
  let Mcap : ℤ := 2 * (startup.M : ℤ) * (startup.caps 0).1
  have hYcap : (Mcap : ℝ) ≤ Y ^ (R.ε / 2) := by
    have h := startup.label_max hp₀ hp
    have hNonneg : (0 : ℝ) ≤ ((startup.caps 0).2 : ℝ) := by exact_mod_cast (startup.caps_pos 0).2
    calc
      (Mcap : ℝ) = (2 * (startup.M : ℝ)) * ((startup.caps 0).1 : ℝ) := by simp [Mcap]
      _ ≤ (2 * (startup.M : ℝ)) * (((startup.caps 0).1 : ℝ) + ((startup.caps 0).2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hNonneg) (by positivity)
      _ ≤ _ := h
  have hLabel (tag : ℤ × ℤ) (ht : tag ∈ startup.labels) :
      |(tag.1 : ℝ)| ≤ Hmax ∧ 0 < tag.2 ∧ tag.2 ≤ Mcap := by
    obtain ⟨hh,hm,_⟩ := startup.label_bounds hp₀ hp ht
    have hAt := (mem_forcingInitialClassificationLabels _ _ _ _ _ _).mp ht
    exact ⟨hh.trans hHeight,hm,hAt.2.2.2⟩
  exact G.exists_bounded_initial_source_choices frame.time frame.speed frame.reference_time_speed startup.family
    startup.bases startup.labels (Y ^ densityExp) startup.M startup.setup.U cap hP
    (by exact_mod_cast startup.M_pos) (by exact_mod_cast zero_lt_one.trans_le startup.short_pos) hB hH hBH
    (hYcap.trans hHeight) hBase hLabel hCap hCapHeight hBox hDense




theorem initial_choices_of_genuine_caps
    {A : ℝ} {c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
    (hP : ∀ q ∈ S.P, q.Prime) (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit)
    {Λ ℓ₀ N : ℝ} (hℓ : 0 < ℓ₀) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hA : 0 ≤ A) (hQ : 0 ≤ S.Q)
    (hπ : ∀ i, ℓ₀ ≤ mainRowPeriods (fun k => (S.labels k : ℕ)) i ∧
      mainRowPeriods (fun k => (S.labels k : ℕ)) i ≤ Λ ∧
      (mainRowPeriods (fun k => (S.labels k : ℕ)) i)⁻¹ ≤ S.Q)
    (hε : 0 ≤ R.ε) (hε₁ : 0 ≤ 1-R.ε)
    (hTop : mainRowBandExponent R.ε R.ε R.bands = 1-R.ε)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1-R.ε))
    {Hmax : ℝ} (hH : 0 ≤ Hmax) (hHeight : Y ^ (R.ε / 2) ≤ Hmax)
    (hBase : ∀ x ∈ startup.bases, ∀ j,
      |(SourceRootOwnReal.integerOwn j (integerColumnSpace frame.columns) x : ℝ)| ≤ Hmax)
    (hOwn : ∀ x ∈ startup.bases, ∀ tag ∈ startup.labels, ∀ i,
      |(((SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x + tag.1) : ℤ) : ℝ)| ≤ N * Y)
    (hDense : ∀ i term, term ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand (i := i) term.2.1) →
      ∀ tube ∈ startup.family, ∀ tag ∈ startup.labels,
        tube.nominalPopulation / Y ^ densityExp ≤ (G.initialOccupied i term tube.bases tag.1 tag.2).card →
        ∃ D : G.InitialDenseData i term startup.bases startup.labels (Y ^ densityExp),
          MainPrimeOrientedRoster.InitialDenseData.witnessBound G i term D Hmax) :
    let C := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands A S.Q Λ ℓ₀ N
    (C+1)*Y ≤ Hmax → startup.HasInitialChoices G (forcingInitialOrdinaryCap C Y) ⌈C*Y⌉ Hmax := by
  intro C hCeil
  have hC : 0 ≤ C := MainPrimeOrientedRoster.initialOrdinaryCoefficient_nonneg r R.bands hA hQ hΛ hℓ hN
  have hB : 0 ≤ ⌈C*Y⌉ := Int.ceil_nonneg (mul_nonneg hC (zero_le_one.trans startup.large))
  have hBH : (⌈C*Y⌉ : ℝ) ≤ Hmax := by
    have h := (Int.ceil_lt_add_one (C*Y)).le
    nlinarith only [h, startup.large, hCeil]
  have hCap : 0 < (forcingInitialOrdinaryCap C Y).card := by
    apply Finset.card_pos.mpr
    exact ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hB,hB⟩⟩
  have hCapHeight : ∀ n ∈ forcingInitialOrdinaryCap C Y, |(n : ℝ)| ≤ Hmax := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact (show |(n : ℝ)| ≤ (⌈C*Y⌉ : ℝ) from abs_le.mpr (by exact_mod_cast h)).trans hBH
  refine startup.initial_choices_of_caps G hP hp₀ hp hB hH hBH hHeight hBase _ hCap hCapHeight ?_ hDense
  intro i term hterm _ x hx tag hTag z hz
  have hT := startup.label_bounds hp₀ hp hTag
  exact G.initialTermCrossing_ordinary_cap hP hℓ hΛ hN hA hQ startup.large hπ hTop hε₁ hHigh
    (by linarith only [hε] : R.ε / 2 ≤ R.ε) i term hterm tag.2
    (SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x + tag.1)
    hT.2.1 hT.2.2 (hOwn x hx tag hTag i) z hz
end SpectralPrimeSourceStartup
end
end Erdos269Proof

end

/- Inlined local module MainFilterInitialDensityMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The cylinder population dominates both ordinary projection obstructions at the initial funded scale. -/
namespace Erdos269Proof

open Filter

theorem PrimeForcingRankNumerics.initial_funded_loss_margin {r d : ℕ} {κ a : ℝ}
    {lo hi : List ℝ → ℝ} (rank : PrimeForcingRankNumerics r d κ a lo hi)
    (hr : 1 ≤ r) (hd : d ≤ r) (hκ : 0 ≤ κ) (ha : 0 < a)
    {p β θ ω : ℝ} (hp : p ≤ rank.densityLimit) (hβ : 0 ≤ β) (hβp : β ≤ p)
    (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hsuffix : θ + ω ≤ rank.ε / 4) :
    let grid := a / (100 * (κ + 1))
    let ordLoss := grid + rank.ε * (r : ℝ) + θ + (d : ℝ) * ω + β + p
    0 ≤ ordLoss ∧ (κ + 1) * (ordLoss + rank.ε) < a := by
  intro grid ordLoss
  let c₀ := grid / (100 * (r : ℝ))
  obtain ⟨_, _, _, _, _, _, hε, hεc₀, _⟩ := rank.main
  have hp₀ : 0 ≤ p := hβ.trans hβp
  have hεc : rank.ε ≤ c₀ := hεc₀.le
  have hpC : p ≤ c₀ := hp.trans rank.density_mode
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdR : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hc₀ : 0 ≤ c₀ := hε.le.trans hεc
  have hgrid : 0 < grid := by dsimp [grid]; positivity
  have hg : (r : ℝ) * c₀ = grid / 100 := by
    dsimp only [c₀]
    field_simp [(zero_lt_one.trans_le hrR).ne']
  have hεr := mul_le_mul_of_nonneg_left hεc (Nat.cast_nonneg (α := ℝ) r)
  have htail : θ + (d : ℝ) * ω ≤ (r : ℝ) * c₀ := calc
    _ ≤ (r : ℝ) * (θ + ω) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hθ hrR) (mul_le_mul_of_nonneg_right hdR hω)
    _ ≤ (r : ℝ) * c₀ := mul_le_mul_of_nonneg_left (by linarith only [hsuffix, hε, hεc])
      (Nat.cast_nonneg _)
  have hcr := le_mul_of_one_le_left hc₀ hrR
  have hsum : ordLoss + rank.ε ≤ 2 * grid := by
    dsimp only [ordLoss]
    linarith only [hεr, htail, hεc, hpC, hβp, hcr, hg, hgrid]
  have hκ₁ : 0 < κ + 1 := by positivity
  have hmul : (κ + 1) * (2 * grid) = a / 50 := by
    dsimp only [grid]
    field_simp [hκ₁.ne']
    ring
  exact ⟨by dsimp only [ordLoss]; positivity,
    (mul_le_mul_of_nonneg_left hsum hκ₁.le).trans_lt (by rw [hmul]; linarith only [ha])⟩

theorem PrimeForcingBudget.eventually_initial_funded_density_margins
    {r heightDegree d : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {κ c : ℝ} {lo hi : List ℝ → ℝ} (rank : PrimeForcingRankNumerics r d κ budget.a lo hi)
    (hr : 1 ≤ r) (hd : d ≤ r) (hκ : 1 ≤ κ) (hc : 0 < c)
    (hp : budget.p ≤ rank.densityLimit)
    {θ ω cT cW R Λ Cfree Crel Cerr : ℝ} (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
    (hsuffix : θ + ω ≤ rank.ε / 4)
    (hcT : 0 < cT) (hcW : 0 < cW) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ)
    (hCfree : 0 ≤ Cfree) (hCrel : 0 ≤ Crel) (hCerr : 0 ≤ Cerr) :
    let grid := budget.a / (100 * (κ + 1))
    let ν := (d : ℝ) * budget.a - grid
    ∀ᶠ Y : ℝ in atTop,
      ∀ {T w cov population loss envelope freeCap timeCap phaseCap relativeCap err : ℝ},
      0 < cov → cov ≤ forcingCovolumeCoefficient d * Y ^ budget.β →
      cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-budget.a - ω) ≤ w →
      population = (T / 4) * w ^ d / cov → 0 < loss → loss ≤ Y ^ budget.p →
      1 ≤ envelope → envelope ≤ Y ^ (rank.ε / 2) →
      0 ≤ freeCap → freeCap ≤ Cfree * Y ^ (rank.ε / 2) →
      0 ≤ timeCap → timeCap ≤ Y →
      0 < phaseCap → phaseCap ≤ Y ^ (-budget.a) →
      0 ≤ relativeCap → relativeCap ≤ Crel * Y ^ (rank.ε / 2) →
      0 ≤ err → err ≤ Cerr * Y ^ (-1 - budget.a) →
      let δ := (r + 1 : ℝ) * (2 * envelope * phaseCap)
      let Broad := 2 * envelope * relativeCap
      let Height := R * Broad + δ
      let Gap := 2 * envelope * timeCap * err + 2 * Λ * δ
      ∃ k : ℕ, 0 < k ∧ 4 * (envelope ^ 2 + 2 * envelope * freeCap + 2) ≤ (k : ℝ) ∧
      δ ≤ 1 ∧ ∀ n : ℕ, n ≤ 2 * r →
        let Pack := (2 + n : ℝ) ^ n
        let O := (k : ℝ) ^ r * (mainFundedThreshold Y ν + 1)
        Pack * O * ((2 * Broad + 2 * δ) * (4 * R + 4) ^ n * δ) < population / loss ∧
        (∀ H g : ℝ, 0 < H → c / H ^ κ ≤ g →
          H ≤ (Pack * O) * (2 * Height) / (population / loss) →
          g ≤ (Pack * O) * (2 * Gap) / (population / loss) → False) := by
  intro grid ν
  let b := 1 - θ - (budget.a + ω) * (d : ℝ) - budget.β - budget.p
  let ordLoss := grid + rank.ε * (r : ℝ) + θ + (d : ℝ) * ω + budget.β + budget.p
  let Cmass := (cT / 4) * cW ^ d / forcingCovolumeCoefficient d
  let Ck := 4 * (1 + 2 * Cfree + 2) + 1
  let Cord := 3 * Ck ^ r
  let Cδ := (r + 1 : ℝ) * 2
  let Ctime := (R + 1) * (2 * Crel) + Cδ
  let Cphase := 2 * Cerr + 2 * Λ * Cδ + Cδ
  obtain ⟨_, _, _, _, _, _, hε, _, _, _, _, _, hν, _⟩ := rank.main
  have hβp : budget.β ≤ budget.p := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hl := le_mul_of_one_le_left budget.β_pos.le hrR
    linarith only [hl, budget.ξ_pos, budget.deletion_margin]
  obtain ⟨hordLoss, hmargin⟩ := rank.initial_funded_loss_margin hr hd (zero_le_one.trans hκ)
    budget.a_pos hp budget.β_pos.le hβp hθ hω hsuffix
  have hCmass : 0 < Cmass := by
    dsimp only [Cmass]
    exact div_pos (mul_pos (by positivity) (pow_pos hcW _)) (forcing_covolume_coefficient_pos d)
  have hCk : 0 < Ck := by dsimp only [Ck]; positivity
  have hCord : 0 < Cord := by dsimp only [Cord]; positivity
  have hCδ : 0 < Cδ := by dsimp only [Cδ]; positivity
  have hCtime : 0 < Ctime := by dsimp only [Ctime]; positivity
  have hCphase : 0 < Cphase := by dsimp only [Cphase]; positivity
  have htests (j : Fin (2 * r + 1)) := eventually_sourceRoot_density_margins j.val
    (b := b) (β := ordLoss) (ε := rank.ε) (a := budget.a)
    hordLoss hε.le hκ hc hCmass hCord hCtime hCphase hR hmargin
  filter_upwards [eventually_ge_atTop (1 : ℝ), Filter.eventually_all.mpr htests] with Y hY htest
  intro T w cov population loss envelope freeCap timeCap phaseCap relativeCap err
    hcov hcovBound hT hw hpopulation hloss hlossBound hEnv hEnvBound hFree hFreeBound hTime hTimeBound
    hPhase hPhaseBound hRel hRelBound hErr hErrBound δ Broad Height Gap
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hEnv₀ : 0 ≤ envelope := zero_le_one.trans hEnv
  have hpop := sourceRoot_population_power d hy (show 0 < cT / 4 by positivity) hcW hcov
    (forcing_covolume_coefficient_pos d) (by linarith only [hT] : cT / 4 * Y ^ (1 - θ) ≤ T / 4)
    hw hcovBound (p := budget.p)
  have hT₀ : 0 ≤ T := (mul_nonneg hcT.le (Real.rpow_nonneg hy.le _)).trans hT
  have hw₀ : 0 ≤ w := (mul_nonneg hcW.le (Real.rpow_nonneg hy.le _)).trans hw
  have hpop₀ : 0 ≤ population := by rw [hpopulation]; positivity
  have hMass : Cmass * Y ^ b ≤ population / loss :=
    (hpop.trans_eq (congrArg (fun z : ℝ => z / Y ^ budget.p) hpopulation.symm)).trans
      (div_le_div_of_nonneg_left hpop₀ hloss hlossBound)
  let dilation := envelope ^ 2 + 2 * envelope * freeCap + 2
  let k := ⌈4 * dilation⌉₊
  have hDilation : 0 < dilation := by dsimp only [dilation]; positivity
  have hkLower : 4 * dilation ≤ (k : ℝ) := Nat.le_ceil _
  have hkPos : 0 < k := by
    have hk : (0 : ℝ) < k := (mul_pos (by norm_num) hDilation).trans_le hkLower
    exact_mod_cast hk
  have hhalf (z : ℝ) : Y ^ (rank.ε / 2) * Y ^ z = Y ^ (rank.ε / 2 + z) :=
    (Real.rpow_add hy _ _).symm
  have hE₂ : Y ^ (rank.ε / 2) * Y ^ (rank.ε / 2) = Y ^ rank.ε := by
    rw [hhalf, show rank.ε / 2 + rank.ε / 2 = rank.ε by ring]
  have hEnv₂ : envelope ^ 2 ≤ Y ^ rank.ε := by
    rw [pow_two, ← hE₂]
    exact mul_le_mul hEnvBound hEnvBound hEnv₀ (by positivity)
  have hEnvFree : envelope * freeCap ≤ Cfree * Y ^ rank.ε := calc
    _ ≤ Y ^ (rank.ε / 2) * (Cfree * Y ^ (rank.ε / 2)) :=
      mul_le_mul hEnvBound hFreeBound hFree (by positivity)
    _ = _ := by rw [mul_left_comm, hE₂]
  have hkY : (k : ℝ) ≤ Ck * Y ^ rank.ε := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 4 * dilation by positivity)).le
    have hOne : 1 ≤ Y ^ rank.ε := Real.one_le_rpow hY hε.le
    change (k : ℝ) ≤ _
    dsimp only [dilation] at h
    dsimp only [Ck]
    nlinarith only [h, hEnv₂, hEnvFree, hOne]
  let O := (k : ℝ) ^ r * (mainFundedThreshold Y ν + 1)
  have hO₀ : 0 ≤ O := by dsimp only [O]; positivity
  have hO : O ≤ Cord * Y ^ (b + ordLoss) := by
    have h := sourceRoot_ordinary_projection_power r k hY hν.le hCk.le hkY
    have he : 1 - ν + rank.ε * (r : ℝ) = b + ordLoss := by dsimp only [ν, b, ordLoss]; ring
    rw [he] at h
    exact h
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδY : δ ≤ Cδ * Y ^ (-budget.a + rank.ε) := calc
    _ ≤ Cδ * (Y ^ (rank.ε / 2) * Y ^ (-budget.a)) := by
      have h := mul_le_mul hEnvBound hPhaseBound hPhase.le (by positivity)
      dsimp only [Cδ, δ]
      convert mul_le_mul_of_nonneg_left h (show 0 ≤ (r + 1 : ℝ) * 2 by positivity) using 1 <;> ring
    _ ≤ _ := by
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hε])) hCδ.le
  have hBroad₀ : 0 ≤ Broad := by dsimp only [Broad]; positivity
  have hBroad : Broad ≤ (2 * Crel) * Y ^ rank.ε := calc
    _ = 2 * (envelope * relativeCap) := by dsimp only [Broad]; ring
    _ ≤ 2 * (Y ^ (rank.ε / 2) * (Crel * Y ^ (rank.ε / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hEnvBound hRelBound hRel (by positivity)) (by norm_num)
    _ = 2 * (Crel * Y ^ rank.ε) := by rw [mul_left_comm (Y ^ _), hE₂]
    _ = _ := (mul_assoc _ _ _).symm
  have hδ' : δ ≤ Cδ * Y ^ rank.ε := hδY.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [budget.a_pos])) hCδ.le)
  have hHI₀ : 0 ≤ Height := by dsimp only [Height]; positivity
  have hHI : Height ≤ Ctime * Y ^ rank.ε := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left hBroad hR) hδ'
    have hc : (R * (2 * Crel) + Cδ) ≤ Ctime := by dsimp only [Ctime]; nlinarith only [hCrel]
    exact hp.trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hy.le _))
  have hBroadY : Broad ≤ Ctime * Y ^ rank.ε := by
    have hc : 2 * Crel ≤ Ctime := by
      have hh := mul_nonneg hR hCrel
      dsimp only [Ctime]
      nlinarith only [hh, hCδ]
    exact hBroad.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hy.le _))
  have hTimeErr : 2 * envelope * timeCap * err ≤ (2 * Cerr) * Y ^ (-budget.a + rank.ε) := calc
    _ ≤ 2 * Y ^ (rank.ε / 2) * Y * (Cerr * Y ^ (-1 - budget.a)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hEnvBound (by norm_num)) hTimeBound
        hTime (by positivity)) hErrBound hErr (by positivity)
    _ = (2 * Cerr) * Y ^ (rank.ε / 2 - budget.a) := by
      have hpow : Y * Y ^ (-1 - budget.a) = Y ^ (-budget.a) := calc
        _ = Y ^ (1 : ℝ) * Y ^ (-1 - budget.a) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hy, show 1 + (-1 - budget.a) = -budget.a by ring]
      rw [show 2 * Y ^ (rank.ε / 2) * Y * (Cerr * Y ^ (-1 - budget.a)) =
        (2 * Cerr) * (Y ^ (rank.ε / 2) * (Y * Y ^ (-1 - budget.a))) by ring, hpow, hhalf,
        show rank.ε / 2 + -budget.a = rank.ε / 2 - budget.a by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hε])) (by positivity)
  have hGap₀ : 0 ≤ Gap := by dsimp only [Gap]; positivity
  have hGapY : Gap ≤ Cphase * Y ^ (-budget.a + rank.ε) := calc
    _ ≤ (2 * Cerr) * Y ^ (-budget.a + rank.ε) + 2 * Λ * (Cδ * Y ^ (-budget.a + rank.ε)) :=
      (add_le_add) hTimeErr (mul_le_mul_of_nonneg_left hδY (by positivity))
    _ = (2 * Cerr + 2 * Λ * Cδ) * Y ^ (-budget.a + rank.ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCδ.le) (Real.rpow_nonneg hy.le _)
  have hδY' : δ ≤ Cphase * Y ^ (-budget.a + rank.ε) := hδY.trans
    (mul_le_mul_of_nonneg_right (by dsimp only [Cphase]; exact le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg hy.le _))
  have hAll (j : Fin (2 * r + 1)) := htest j (population / loss) O Broad Height δ Gap
    hMass hO₀ hO hBroad₀ hBroadY hHI₀ hHI hδ hδY' hGap₀ hGapY
  exact ⟨k, hkPos, hkLower, (hAll ⟨0, by omega⟩).2.1, fun n hn => (hAll ⟨n, by omega⟩).2.2⟩

end Erdos269Proof




end

/- Inlined local module MainFilterInitialDensitySupport. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The initial funded enclosure uses the actual reference time and the phase of each lattice base. -/
namespace Erdos269Proof

open MeasureTheory Set



theorem PrimeSpectralMeshFrame.initial_funded_support_controls {r : ℕ} {p : Fin r → ℕ}
    {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals p) ref X h H τ ℓ μ g c)
    (hc : 0 < c) {Λ a ε T w : ℝ}
    (hX : 1 ≤ X) (hτ : 0 < τ) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε₂ : ε ≤ 2)
    (hSaving : g + τ * a ≤ ℓ)
    (hπ₀ : ∀ i, 0 < mainRowPeriods p i)
    (hπ : ∀ i, mainRowPeriods p i ≤ Λ)
    (hT : T ≤ X ^ τ) (hw : w ≤ (X ^ τ) ^ (-a)) :
    let Y := X ^ τ
    let W := integerColumnSpace frame.columns
    let err := (2 * Λ) * Y ^ (-1 - a)
    let relativeCap := (3 * Λ) * Y ^ (ε / 2)
    let R := ‖WithLp.toLp 2 (spectralReciprocals p)‖ + (r : ℝ) * c
    ‖frame.speed‖ ≤ R ∧
    (∀ i, |mainRowPeriods p i| ≤ Λ) ∧
    (∀ i j, |mainRowPeriods p i * (frame.speed : EuclideanSpace ℝ (Fin r)) i -
      mainRowPeriods p j * (frame.speed : EuclideanSpace ℝ (Fin r)) j| ≤ err) ∧
    ∀ x ∈ sourceStageTubeOuter frame.lattice frame.time frame.speed frame.reference_time_speed T w,
      (|frame.time (x : W)| ≤ T ∧
        ∀ j, |(((x : W) - frame.time (x : W) • frame.speed : W) : EuclideanSpace ℝ (Fin r)) j| ≤ w) ∧
      ∀ (i : Fin r) (s : ℤ), |(s : ℝ)| ≤ Y ^ (ε / 2) →
        |frame.time (x : W) - mainRowPeriods p i * ((SourceRootOwnReal.integerOwn i W x + s : ℤ) : ℝ)| ≤
          relativeCap ∧ |((SourceRootOwnReal.integerOwn i W x + s : ℤ) : ℝ)| ≤ (R + 2) * Y := by
  intro Y W err relativeCap R
  let u := (frame.speed : EuclideanSpace ℝ (Fin r))
  let v := spectralReciprocals p
  let period := mainRowPeriods p
  have hy : 1 ≤ Y := Real.one_le_rpow hX hτ.le
  have hy₀ : 0 < Y := zero_lt_one.trans_le hy
  have hΛ : 0 ≤ Λ := (hπ₀ ref).le.trans (hπ ref)
  have hRaw (j : Fin r) : |u j - v j| ≤ Y ^ (-1 - a) := by
    have ht := frame.speed_close j
    rw [abs_sub_comm] at ht
    refine ht.trans ?_
    change X ^ (g - τ - ℓ) ≤ (X ^ τ) ^ (-1 - a)
    rw [← Real.rpow_mul (zero_le_one.trans hX)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith only [hSaving]
  have hOne (j : Fin r) : period j * v j = 1 := mul_inv_cancel₀ (hπ₀ j).ne'
  have hDiag (j : Fin r) : |period j * u j - 1| ≤ Λ * Y ^ (-1 - a) := by
    rw [show period j * u j - 1 = period j * (u j - v j) by rw [mul_sub, hOne]]
    rw [abs_mul, abs_of_pos (hπ₀ j)]
    exact mul_le_mul (hπ j) (hRaw j) (abs_nonneg _) hΛ
  refine ⟨(frame.uniform_reference_bounds hc).2.1, fun j => by simpa only [abs_of_pos (hπ₀ j)] using hπ j,
    ?_, ?_⟩
  · intro i j
    change |period i * u i - period j * u j| ≤ _
    rw [show period i * u i - period j * u j =
      (period i * u i - 1) - (period j * u j - 1) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hDiag i) (hDiag j)).trans_eq (by dsimp [err]; ring))
  · intro x hx
    let t := frame.time (x : W)
    let z := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x : W)
    have htube := (forcing_physical_tube_iff frame.time frame.speed frame.reference_time_speed
      0 0 T w (x : W)).mp (by simpa only [sourceStageTubeOuter, Set.mem_ofPred_eq, zero_smul, Submodule.coe_zero, add_zero] using hx)
    have ht : |t| ≤ T := by simpa only [sub_zero] using htube.1
    have hz : ‖z‖ ≤ w := by simpa only [sub_zero] using htube.2
    have hcoord (j : Fin r) : |(((z : frame.time.toLinearMap.ker) : W) : EuclideanSpace ℝ (Fin r)) j| ≤ w := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (((z : frame.time.toLinearMap.ker) : W) : EuclideanSpace ℝ (Fin r)) j).trans hz
    refine ⟨⟨ht, hcoord⟩, ?_⟩
    intro i s hs
    let zᵢ := (((z : frame.time.toLinearMap.ker) : W) : EuclideanSpace ℝ (Fin r)) i
    have hdecomp : (x : W) = t • frame.speed + (z : W) := by
      change (x : W) = t • frame.speed + ((x : W) - t • frame.speed)
      abel
    have hown : (SourceRootOwnReal.integerOwn i W x : ℝ) = t * u i + zᵢ := by
      rw [SourceRootOwnReal.integerOwn_cast]
      exact congrArg (fun y : W => (y : EuclideanSpace ℝ (Fin r)) i) hdecomp
    have hsplit : t - period i * (((SourceRootOwnReal.integerOwn i W x + s : ℤ)) : ℝ) =
        -(t * (period i * u i - 1)) - period i * zᵢ - period i * (s : ℝ) := by
      rw [Int.cast_add, hown]
      ring
    have htimes : |t * (period i * u i - 1)| ≤ Λ * Y ^ (-a) := calc
      _ ≤ Y * (Λ * Y ^ (-1 - a)) := by
        rw [abs_mul]
        exact mul_le_mul (ht.trans hT) (hDiag i) (abs_nonneg _) (zero_le_one.trans hy)
      _ = _ := by
        rw [show Y * (Λ * Y ^ (-1 - a)) = Λ * (Y * Y ^ (-1 - a)) by ring]
        have hpow : Y * Y ^ (-1 - a) = Y ^ (-a) := calc
          _ = Y ^ (1 : ℝ) * Y ^ (-1 - a) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hy₀, show 1 + (-1 - a) = -a by ring]
        rw [hpow]
    have hphase : |period i * zᵢ| ≤ Λ * Y ^ (-a) := by
      rw [abs_mul, abs_of_pos (hπ₀ i)]
      exact mul_le_mul (hπ i) ((hcoord i).trans hw) (abs_nonneg _) hΛ
    have hshift : |period i * (s : ℝ)| ≤ Λ * Y ^ (ε / 2) := by
      rw [abs_mul, abs_of_pos (hπ₀ i)]
      exact mul_le_mul (hπ i) hs (abs_nonneg _) hΛ
    have hpower : Y ^ (-a) ≤ Y ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
    constructor
    · change |t - period i * ((SourceRootOwnReal.integerOwn i W x + s : ℤ) : ℝ)| ≤ relativeCap
      rw [hsplit]
      calc
        _ ≤ |-(t * (period i * u i - 1)) - period i * zᵢ| + |period i * (s : ℝ)| := abs_sub _ _
        _ ≤ (|-(t * (period i * u i - 1))| + |period i * zᵢ|) + |period i * (s : ℝ)| :=
          (add_le_add) (abs_sub _ _) le_rfl
        _ ≤ _ := by
          rw [abs_neg]
          have hMono := mul_le_mul_of_nonneg_left hpower hΛ
          dsimp only [relativeCap]
          linarith only [htimes.trans hMono, hphase.trans hMono, hshift]
    · have hu : |u i| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le u i).trans (frame.uniform_reference_bounds hc).2.1
      have hsY : |(s : ℝ)| ≤ Y := hs.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy
          (show ε / 2 ≤ 1 by linarith only [hε₂]))
      have hwY : w ≤ Y := hw.trans ((Real.rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr ha)).trans hy)
      rw [Int.cast_add, hown]
      calc
        _ ≤ |t * u i| + |zᵢ| + |(s : ℝ)| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ Y * R + Y + Y := by
          rw [abs_mul]
          exact add_le_add (add_le_add (mul_le_mul (ht.trans hT) hu (abs_nonneg _) (zero_le_one.trans hy))
            ((hcoord i).trans hwY)) hsY
        _ = _ := by ring

theorem sourceRoot_free_slab_of_height {Y A ε H z : ℝ}
    (hY : 1 ≤ Y) (hA : 0 < A) (hH : 0 ≤ H)
    (hz : |z| ≤ H * Y ^ (1 + ε / 2)) :
    |z| ≤ (H / A * Y ^ (ε / 2)) * (⌈A * Y⌉ : ℤ) := by
  have hy := zero_lt_one.trans_le hY
  calc
    _ ≤ H * Y ^ (1 + ε / 2) := hz
    _ = (H / A * Y ^ (ε / 2)) * (A * Y) := by
      rw [Real.rpow_add hy, Real.rpow_one]
      field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Int.le_ceil _) (by positivity)

end Erdos269Proof




end

/- Inlined local module MainFilterInitialDensitySlab. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Convert linear ordinary-coordinate caps into the exact free-slab and witness bounds. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

theorem mainRowFullBand_eq_none_of_cappedAxis {r bands : ℕ} {i j : Fin r} {A Y γ ε : ℝ}
    (s : MainFundedChart i A Y γ ε bands) (h : sourceRootCappedAxis s j = none) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    mainRowFullBand i s.band j = none := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  by_cases hji : j = i
  · simp [hji, mainRowFullBand]
  · have hu : s.band ⟨j,hji⟩ = none := by
      cases hb : s.band ⟨j,hji⟩ <;> simp_all [sourceRootCappedAxis]
    simp [mainRowFullBand, hji, hu]

theorem sourceRoot_initial_free_slab_from_cap {r bands : ℕ} {i j : Fin r}
    {A Y γ ε H z : ℝ} (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 < A) (hH : 0 ≤ H) (hfree : sourceRootCappedAxis s j = none) (hz : |z| ≤ H * Y) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    |z| ≤ (H / A) * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) := by
  rw [mainRowFullBand_eq_none_of_cappedAxis s hfree]
  change |z| ≤ H / A * (⌈A * Y⌉ : ℤ)
  apply hz.trans
  calc
    _ = (H / A) * (A * Y) := by field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Int.le_ceil _) (div_nonneg hH hA.le)

theorem main_funded_slab_linear_height {r bands : ℕ} {i : Fin r} {A Y γ ε : ℝ}
    (s : MainFundedChart i A Y γ ε bands) (hA : 0 ≤ A) (hY : 1 ≤ Y) (hε : 0 ≤ ε)
    (htop : mainRowBandExponent γ ε bands ≤ 1) (j : Fin r) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) : ℝ) ≤ (A + 1) * Y := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hcap : (⌈A * Y⌉ : ℤ) ≤ (A + 1) * Y := by
    linarith only [(Int.ceil_lt_add_one (A * Y)).le, hY]
  by_cases hij : j = i
  · subst j
    simpa [mainRowFullBand, mainFundedSlabRadius] using hcap
  · let j' : MainComplement (Fin r) i := ⟨j, hij⟩
    have hj : mainRowFullBand i s.band j = s.band j' := by simp only [mainRowFullBand, dite_eq_left hij, j']
    rw [hj]
    cases hv : s.band j' with
    | none => exact hcap
    | some k =>
      have hk : k ≤ bands := ((s.valid j').2 k hv).1
      have hpow : Y ^ mainRowBandExponent γ ε k ≤ Y := by
        apply (Real.rpow_le_rpow_of_exponent_le hY ?_).trans_eq (Real.rpow_one Y)
        refine le_trans ?_ htop
        unfold mainRowBandExponent
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε)
      have hle := mul_le_mul_of_nonneg_left hpow hA
      change (⌈A * Y ^ mainRowBandExponent γ ε k⌉ : ℤ) ≤ (A + 1) * Y
      linarith only [(Int.ceil_lt_add_one (A * Y ^ mainRowBandExponent γ ε k)).le, hle, hY]

theorem sourceRoot_initial_enclosure_height {r bands : ℕ} {i : Fin r} {A Y γ ε : ℝ}
    (s : MainFundedChart i A Y γ ε bands) (hA : 0 ≤ A) (hY : 1 ≤ Y) (hε : 0 ≤ ε)
    (htop : mainRowBandExponent γ ε bands ≤ 1)
    {envelope freeCap timeCap phaseCap R Cfree : ℝ} (hEnv : 0 ≤ envelope)
    (hFree : 0 ≤ freeCap) (hTime : 0 ≤ timeCap) (hPhase : 0 ≤ phaseCap)
    (hR : 0 ≤ R) (hCfree : 0 ≤ Cfree)
    (hEnvY : envelope ≤ Y ^ (ε / 2)) (hFreeY : freeCap ≤ Cfree * Y ^ (ε / 2))
    (hTY : timeCap ≤ Y) (hPY : phaseCap ≤ Y) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let Hmax := ((3 + 2 * Cfree) * (A + 1) + 2 * R + 2) * Y ^ (1 + ε)
    (∀ j, (envelope ^ 2 + 2 * envelope * freeCap + 2) *
      (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) : ℝ) ≤ Hmax) ∧
    2 * envelope * timeCap * R + 2 * envelope * phaseCap ≤ Hmax := by
  intro Hmax
  have hy := zero_lt_one.trans_le hY
  have hE : Y ^ (ε / 2) * Y ^ (ε / 2) = Y ^ ε := by
    rw [← Real.rpow_add hy, show ε / 2 + ε / 2 = ε by ring]
  have hEnv₂ : envelope ^ 2 ≤ Y ^ ε := by
    rw [pow_two, ← hE]
    exact mul_le_mul hEnvY hEnvY hEnv (Real.rpow_nonneg hy.le _)
  have hproduct : envelope * freeCap ≤ Cfree * Y ^ ε := calc
    _ ≤ Y ^ (ε / 2) * (Cfree * Y ^ (ε / 2)) :=
      mul_le_mul hEnvY hFreeY hFree (Real.rpow_nonneg hy.le _)
    _ = _ := by rw [mul_left_comm, hE]
  have hOne := Real.one_le_rpow hY hε
  have hDil : envelope ^ 2 + 2 * envelope * freeCap + 2 ≤ (3 + 2 * Cfree) * Y ^ ε := by
    nlinarith only [hEnv₂, hproduct, hOne]
  have hScaled : Y ^ ε * Y = Y ^ (1 + ε) := by
    rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
  constructor
  · intro j
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    have hslab := main_funded_slab_linear_height s hA hY hε htop j
    have hslab₀ : (0 : ℝ) ≤ mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) := by
      exact_mod_cast main_funded_slab_nonneg hA hy.le (mainRowFullBand i s.band j)
    calc
      _ ≤ (3 + 2 * Cfree) * Y ^ ε * ((A + 1) * Y) :=
        mul_le_mul hDil hslab hslab₀ (by positivity)
      _ = ((3 + 2 * Cfree) * (A + 1)) * Y ^ (1 + ε) := by rw [← hScaled]; ring
      _ ≤ Hmax := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)).trans
          (le_add_of_nonneg_right (by norm_num))) (Real.rpow_nonneg hy.le _)
  · have hg : envelope ≤ Y ^ ε := hEnvY.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))
      hTY hTime (by positivity)
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))
      hPY hPhase (by positivity)
    calc
      _ ≤ 2 * Y ^ ε * Y * R + 2 * Y ^ ε * Y :=
        (add_le_add) (mul_le_mul_of_nonneg_right ht hR) hp
      _ = (2 * R + 2) * Y ^ (1 + ε) := by rw [← hScaled]; ring
      _ ≤ Hmax := mul_le_mul_of_nonneg_right
        (by
          try dsimp only [Hmax]
          have hp : 0 ≤ (3 + 2 * Cfree) * (A + 1) := by positivity
          linarith only [hp])
        (Real.rpow_nonneg hy.le _)

end
end Erdos269Proof




end

/- Inlined local module MainFilterInitialDensityReady. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! Initialize funded dense data on the realized dyadic frame and its haveted tube. -/
namespace Erdos269Proof

open Filter Set MeasureTheory
open scoped Classical

noncomputable section




theorem PrimeForcingBudget.eventually_dyadic_initial_funded_dense
    {r heightDegree d : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (labels : Fin r ≃ P) (ref : Fin r)
    {κ cLog c Q A Λ ℓ₀ : ℝ} {lo hi : List ℝ → ℝ}
    (rank : PrimeForcingRankNumerics r d κ budget.a lo hi)
    (hr : 2 ≤ r) (hd : d ≤ r) (hκ : 1 ≤ κ) (hcLog : 0 < cLog) (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun j => (labels j : ℕ)) cLog κ)
    (hA : 0 < A) (hQ : 0 ≤ Q) (hℓ₀ : 0 < ℓ₀)
    (hperiod : ∀ j, ℓ₀ ≤ mainRowPeriods (fun i => (labels i : ℕ)) j ∧
      mainRowPeriods (fun i => (labels i : ℕ)) j ≤ Λ ∧
      (mainRowPeriods (fun i => (labels i : ℕ)) j)⁻¹ ≤ Q)
    (hp : budget.p ≤ rank.densityLimit)
    {h θ ω cT cW : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hC : 10 < C) (hL : (r : ℝ) + 1 ≤ L)
    (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hsuffix : θ + ω ≤ rank.ε / 4)
    (hcT : 0 < cT) (hcW : 0 < cW) :
    let p := fun j => (labels j : ℕ)
    let R := ‖WithLp.toLp 2 (spectralReciprocals p)‖ + (r : ℝ) * c
    let COrd := MainPrimeOrientedRoster.initialOrdinaryCoefficient r rank.bands A Q Λ ℓ₀ (R + 2)
    let Cfree := (COrd + 1) / A
    let CH := (3 + 2 * Cfree) * (A + 1) + 2 * R + 2
    ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (heightDegree : ℝ) + budget.μ
      let grid := budget.a / (100 * (κ + 1))
      let c₀ := grid / (100 * (r : ℝ))
      let a₀ := budget.a - grid / (4 * (d : ℝ))
      let ν := (d : ℝ) * budget.a - grid
      let b := ((d : ℝ) + 1) * budget.a
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals p) ref X h H τ ℓ budget.μ g c),
        frame.phaseRank = d →
        let W := integerColumnSpace frame.columns
        ∀ (G : MainPrimeOrientedRoster labels ref W A Q Y rank.ε rank.ε c₀ a₀ ν b rank.bands)
          (i : Fin r)
          (term : MainPrimeOrientedRoster.InitialTerm (A := A) (Y := Y)
            (γ := rank.ε) (ε := rank.ε) (bands := rank.bands) i),
        term ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand (i := i) term.2.1) →
        ∀ (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
          (bases : Finset frame.lattice) (tags : Finset (ℤ × ℤ)) {tag : ℤ × ℤ},
        tag ∈ tags → tube.bases ⊆ bases →
        ∀ {T w : ℝ}, 0 ≤ T → T ≤ Y → 0 < w → w ≤ Y ^ (-budget.a) →
        (∀ x ∈ bases, x ∈ sourceStageTubeOuter frame.lattice frame.time frame.speed
          frame.reference_time_speed T w) →
        cT * Y ^ (1 - θ) ≤ 4 * tube.T → cW * Y ^ (-budget.a - ω) ≤ tube.P →
        tube.ε ≤ latticeCoordinateConstantSum r / Y ^ (2 * budget.a) →
        (∀ l ∈ tags, |(l.1 : ℝ)| ≤ Y ^ (rank.ε / 2) ∧ 0 < l.2 ∧ (l.2 : ℝ) ≤ Y ^ (rank.ε / 2)) →
        tube.nominalPopulation / Y ^ budget.p ≤ (G.initialOccupied i term tube.bases tag.1 tag.2).card →
        ∃ data : G.InitialDenseData i term bases tags (Y ^ budget.p),
          MainPrimeOrientedRoster.InitialDenseData.witnessBound G i term data (CH * Y ^ (1 + rank.ε)) := by
  intro p R COrd Cfree CH
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hΛ : 0 ≤ Λ := hℓ₀.le.trans ((hperiod ref).1.trans (hperiod ref).2.1)
  have hCOrd : 0 ≤ COrd := by
    dsimp only [COrd, MainPrimeOrientedRoster.initialOrdinaryCoefficient]
    positivity
  have hCfree : 0 ≤ Cfree := by dsimp [Cfree]; positivity
  have hr₁ : 1 ≤ r := (by decide : 1 ≤ 2).trans hr
  let g := h * (heightDegree : ℝ) + budget.μ
  let grid := budget.a / (100 * (κ + 1))
  let c₀ := grid / (100 * (r : ℝ))
  let a₀ := budget.a - grid / (4 * (d : ℝ))
  obtain ⟨hc₀, hc₀a₀, _, ha₀, _, h2a, hε, hεc₀, _, _, hε2a, _, _, _, htop, _⟩ := rank.main
  have hp₂ : budget.p < 2 * budget.a :=
    (hp.trans rank.density_mode).trans_lt
      ((hc₀a₀.trans_le ha₀).trans (by linarith [budget.a_pos]))
  have hε₁ : rank.ε ≤ 1 := by linarith only [hε2a, h2a]
  have hε₂ : rank.ε ≤ 2 := hε₁.trans (by norm_num)
  have hSaving : g + τ * budget.a ≤ ℓ := by
    have hsep' := (budget.margins h hh hcap).2.2.2.2.1
    change g + τ * C * budget.a < ℓ at hsep'
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 1 ≤ C by linarith only [hC]) hτ.le) budget.a_pos.le
    rw [mul_one] at h₁
    exact (add_le_add (le_refl g) h₁).trans hsep'.le
  have hπ₀ (j : Fin r) : 0 < mainRowPeriods p j := hℓ₀.trans_le (hperiod j).1
  have hPi (j : Fin r) : mainRowPeriods p j ≤ Λ := (hperiod j).2.1
  have hmargins := budget.eventually_initial_funded_density_margins rank hr₁ hd hκ hcLog hp
    hθ hω hsuffix hcT hcW hR hΛ hCfree (show 0 ≤ 3 * Λ by positivity) (show 0 ≤ 2 * Λ by positivity)
  have hMesh := budget.eventually_dyadic_mesh (v := spectralReciprocals p) (ref := ref) (c := c)
    hτ hh hcap hL
  have hmeshSmall (s : Fin (r + 1)) := eventually_sourceRoot_mesh_margin s.val
    budget.a_pos hp₂ (latticeCoordinateConstantSum_pos r).le
  have hy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hy.eventually hmargins, hMesh, hy.eventually (Filter.eventually_all.mpr hmeshSmall)]
    with n hmargin hMesh hSmall
  intro X Y g' grid' c₀' a₀' ν b frame hRank W G i term hterm early tube bases tags tag htag hsub
    T w hT₀ hT hw₀ hw hOuter hTlow hwlow hmeshε hTags hDense
  have hX : 1 ≤ X := by change 1 ≤ (2 : ℝ) ^ n; exact one_le_pow₀ (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hX hτ.le
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let envelope := Y ^ (rank.ε / 2)
  let rel := (3 * Λ) * Y ^ (rank.ε / 2)
  let err := (2 * Λ) * Y ^ (-1 - budget.a)
  have hEnv₁ : 1 ≤ envelope := Real.one_le_rpow hY (by positivity)
  have hEnv₀ : 0 ≤ envelope := zero_le_one.trans hEnv₁
  have hLoss : 0 < Y ^ budget.p := Real.rpow_pos_of_pos hY₀ _
  have hRel : 0 ≤ rel := by dsimp [rel]; positivity
  have hErr : 0 ≤ err := by dsimp [err]; positivity
  obtain ⟨hDir, hPiAbs, hDirErr, hSupport⟩ :=
    frame.initial_funded_support_controls hc hX hτ budget.a_pos.le hε.le hε₂ hSaving hπ₀ hPi hT hw
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × frame.time.toLinearMap.ker)) ≤ r := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × frame.time.toLinearMap.ker)).finrank_eq,
      Module.finrank_prod, Module.finrank_self, add_comm]
    exact frame.phase_rank_succ.le.trans frame.dimension_le
  let jdim : Fin (r + 1) := ⟨_, Nat.lt_succ_of_le hdim⟩
  have hmesh := hSmall jdim tube.ε tube.εpos.le hmeshε
  have hCov : frame.timePhaseCovolume ≤ forcingCovolumeCoefficient d * Y ^ budget.β := by
    simpa only [hRank] using (hMesh frame).covolume_le
  have hPop : tube.nominalPopulation = (4 * tube.T / 4) * tube.P ^ d / frame.timePhaseCovolume := by
    rw [tube.nominal_eq_tube_population, frame.forcing_tube_population tube.center tube.Tpos tube.Ppos, hRank]
    ring
  have hFreeY : Cfree ≤ Cfree * Y ^ (rank.ε / 2) := le_mul_of_one_le_right hCfree hEnv₁
  obtain ⟨k, hk, hkScale, hδ, hGaps⟩ :=
    hmargin frame.forcing_covolume_pos hCov hTlow hwlow hPop hLoss le_rfl hEnv₁ le_rfl
      hCfree hFreeY hT₀ hT hw₀ hw hRel le_rfl hErr le_rfl
  have hwY : w ≤ Y := hw.trans ((Real.rpow_le_one_of_one_le_of_nonpos hY
    (neg_nonpos.mpr budget.a_pos.le)).trans hY)
  obtain ⟨hBodyOrd, hPure⟩ := sourceRoot_initial_enclosure_height term.2.1 hA.le hY hε.le
    (htop.le.trans (show 1 - rank.ε ≤ 1 by linarith only [hε]))
    hEnv₀ hCfree hT₀ hw₀.le hR hCfree le_rfl hFreeY hT hwY
  have hBodyPure : 2 * envelope * T * ‖frame.speed‖ + 2 * envelope * w ≤ CH * Y ^ (1 + rank.ε) :=
    (add_le_add (mul_le_mul_of_nonneg_left hDir (by positivity)) le_rfl).trans hPure
  have hHigh : Y ^ (-c₀') ≤ Y ^ (1 - rank.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by change -c₀ ≤ 1 - rank.ε; linarith only [hεc₀])
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hFree (x : frame.lattice) (hx : x ∈ bases) (l : ℤ × ℤ) (hl : l ∈ tags)
      (z : MainComplement (Fin r) i → ℤ)
      (hz : z ∈ G.initialTermCrossing i term l.2 (SourceRootOwnReal.integerOwn i W x + l.1))
      (j : Fin r) (hfree : sourceRootCappedAxis term.2.1 j = none) :
      |(mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) j : ℝ)| ≤
        Cfree * (mainFundedSlabRadius A Y rank.ε rank.ε (mainRowFullBand i term.2.1.band j) : ℝ) := by
    have hown := ((hSupport x (hOuter x hx)).2 i l.1 (hTags l hl).1).2
    have hCap := (G.initialTermCrossing_ordinary_cap hP hℓ₀ hΛ (by positivity : 0 ≤ R + 2)
      hA.le hQ hY hperiod htop (sub_nonneg.mpr hε₁) hHigh
      (show rank.ε / 2 ≤ rank.ε by linarith only [hε]) i term hterm l.2
      (SourceRootOwnReal.integerOwn i W x + l.1) (hTags l hl).2.1 (hTags l hl).2.2 hown z hz).2 j
    have hcast : |(mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) j : ℝ)| ≤
        (⌈COrd * Y⌉ : ℤ) := by
      exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hCap))
    have hlin : |(mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) j : ℝ)| ≤
        (COrd + 1) * Y := by linarith only [hcast, (Int.ceil_lt_add_one (COrd * Y)).le, hY]
    exact sourceRoot_initial_free_slab_from_cap term.2.1 hA (by positivity) hfree hlin
  exact G.initial_funded_dense_data i term hr hcLog hsep early hA.le hY₀.le frame.time frame.speed
    frame.reference_time_speed tube bases hsub tags htag hEnv₁ hLoss hCfree hT₀ hw₀ hRel hR hΛ hErr
    hDir (fun l hl => (hTags l hl).2) hDense hmesh hk hkScale hPiAbs hDirErr
    (fun x hx => (hSupport x (hOuter x hx)).1)
    (fun x hx l hl => ((hSupport x (hOuter x hx)).2 i l.1 (hTags l hl).1).1)
    hFree hδ hGaps hBodyOrd hBodyPure

end
end Erdos269Proof




end

/- Inlined local module SourceStageForwardExponents. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Root and prior precisions determine the next physical height and the width grid. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

theorem sourceStageChildHeight_mono_nonneg (k q l : ℕ) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    sourceStageChildHeight k q l S ≤ sourceStageChildHeight k q l T := by
  have hT := hS.trans hST
  have hU : sourceStageFitFieldBound k S ≤ sourceStageFitFieldBound k T := by
    unfold sourceStageFitFieldBound
    gcongr
  have hU0 : 0 ≤ sourceStageFitFieldBound k S := by unfold sourceStageFitFieldBound; positivity
  unfold sourceStageChildHeight sourceStageFitBoxBound
  dsimp only
  gcongr

theorem exists_sourceStageChildHeight_power (r : ℕ) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      ∀ k ≤ r, ∀ q ≤ r, ∀ l ≤ r, ∀ (F T : ℝ), 0 ≤ F → 0 ≤ T → T ≤ Y ^ F →
        sourceStageChildHeight k q l T ≤ Y ^ ((d : ℝ) * F + ε) := by
  let I := Fin (r + 1) × Fin (r + 1) × Fin (r + 1)
  let f : I → ℝ → ℝ := fun i => sourceStageChildHeight i.1.val i.2.1.val i.2.2.val
  let bound := fun T : ℝ => (Finset.univ : Finset I).sup' Finset.univ_nonempty (fun i => f i T)
  have hp : PolynomialUpperBound bound :=
    polynomialUpperBound_finite_sup f (fun i => sourceStageChildHeight_polynomial _ _ _)
  obtain ⟨d,hd⟩ := hp.eventually_uniform_power
  refine ⟨d,fun ε hε => ?_⟩
  filter_upwards [hd ε hε] with Y hY
  intro k hk q hq l hl F T hF hT hbound
  let i : I := (⟨k,Nat.lt_succ_of_le hk⟩,⟨q,Nat.lt_succ_of_le hq⟩,⟨l,Nat.lt_succ_of_le hl⟩)
  have hFin : f i (Y ^ F) ≤ bound (Y ^ F) := Finset.le_sup' (fun i => f i (Y ^ F)) (Finset.mem_univ i)
  exact ((sourceStageChildHeight_mono_nonneg k q l hT hbound).trans hFin).trans (by
    simpa only [mul_comm F] using hY F hF)

noncomputable def sourceStageForwardExponent (d : ℕ) (root incoming clock reserve : ℝ)
    (history : List ℝ) : ℝ :=
  history.foldl (fun F η => (d : ℝ) * (incoming * F + clock * max 0 η + reserve) + reserve) root

def sourceStageForwardWidthExponent (F amp rankLoss : ℝ) : ℝ :=
  2 * F + amp + rankLoss

theorem sourceStageForwardExponent_extend (d : ℕ) (root incoming clock reserve : ℝ)
    (history : List ℝ) (η : ℝ) :
    sourceStageForwardExponent d root incoming clock reserve (history ++ [η]) =
      (d : ℝ) * (incoming * sourceStageForwardExponent d root incoming clock reserve history +
        clock * max 0 η + reserve) + reserve := by
  simp [sourceStageForwardExponent, List.foldl_append]

theorem sourceStageForwardExponent_nonneg (d : ℕ) {root incoming clock reserve : ℝ}
    (hroot : 0 ≤ root) (hincoming : 0 ≤ incoming) (hclock : 0 ≤ clock) (hreserve : 0 ≤ reserve)
    (history : List ℝ) : 0 ≤ sourceStageForwardExponent d root incoming clock reserve history := by
  unfold sourceStageForwardExponent
  induction history generalizing root with
  | nil => exact hroot
  | cons η history ih =>
    apply ih
    positivity

theorem exists_sourceStageForwardExponent_step (r : ℕ) :
    ∃ d : ℕ, ∀ {root incoming clock reserve : ℝ}, 0 ≤ root → 0 ≤ incoming → 0 ≤ clock →
      0 < reserve → ∀ᶠ Y : ℝ in atTop,
        ∀ (history : List ℝ) (η T : ℝ), ∀ k ≤ r, ∀ q ≤ r, ∀ l ≤ r,
          0 ≤ T →
          T ≤ Y ^ (incoming * sourceStageForwardExponent d root incoming clock reserve history +
            clock * max 0 η + reserve) →
          sourceStageChildHeight k q l T ≤
            Y ^ (sourceStageForwardExponent d root incoming clock reserve (history ++ [η])) := by
  obtain ⟨d,hd⟩ := exists_sourceStageChildHeight_power r
  refine ⟨d,?_⟩
  intro root incoming clock reserve hroot hincoming hclock hreserve
  filter_upwards [hd reserve hreserve] with Y hY
  intro history η T k hk q hq l hl hT hbound
  have hF := sourceStageForwardExponent_nonneg d hroot hincoming hclock hreserve.le history
  rw [sourceStageForwardExponent_extend]
  exact hY k hk q hq l hl _ T (by positivity) hT hbound

theorem sourceStageNominalWidth_ratio_cap {X : Type*} {k : ℕ} (R : SourceStageRows X k k)
    {Y η F : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η)
    (rung : Fin k → ℕ) (hrow : ∀ i j, |R.row i (Pi.single j 1)| ≤ Y ^ F) :
    let w := fun i => sourceStageWidth Y η (-2 * η) (rung i)
    let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
    let M := ∑ i : Fin k, ∑ j : Fin k, |R.row i (Pi.single j 1)| / w i
    0 ≤ M ∧ (∀ i j, |R.row i (Pi.single j 1)| ≤ w i * M) ∧
      C * ((k : ℝ) * M) ≤ (2 * latticeCoordinateConstantSum k * (k : ℝ)^3) * Y ^ (F + 2 * η) := by
  let w := fun i => sourceStageWidth Y η (-2 * η) (rung i)
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  let M := ∑ i : Fin k, ∑ j : Fin k, |R.row i (Pi.single j 1)| / w i
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hw i : 0 < w i := sourceStageWidth_positive hYp _
  have hp : ∀ i j, 0 ≤ |R.row i (Pi.single j 1)| / w i := fun i j => div_nonneg (abs_nonneg _) (hw i).le
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hp i j))
  show 0 ≤ M ∧ (∀ i j, |R.row i (Pi.single j 1)| ≤ w i * M) ∧
    C * ((k : ℝ) * M) ≤ (2 * latticeCoordinateConstantSum k * (k : ℝ)^3) * Y ^ (F + 2 * η)
  refine ⟨hM, ?_, ?_⟩
  · intro i j
    rw [mul_comm, ← div_le_iff₀ (hw i)]
    have h1 := Finset.single_le_sum (f := fun j : Fin k => |R.row i (Pi.single j 1)| / w i)
      (fun j _ => hp i j) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum
      (f := fun i : Fin k => ∑ j : Fin k, |R.row i (Pi.single j 1)| / w i)
      (fun i _ => Finset.sum_nonneg (fun j _ => hp i j)) (Finset.mem_univ i))
  · have hw0 (i : Fin k) : Y ^ (-2 * η) ≤ w i := by
      unfold w sourceStageWidth
      exact Real.rpow_le_rpow_of_exponent_le hY (le_add_of_nonneg_right (by positivity))
    have hMup : M ≤ (k : ℝ)^2 * Y ^ (F + 2 * η) := by
      have hq (i j : Fin k) : |R.row i (Pi.single j 1)| / w i ≤ Y ^ (F + 2 * η) := by
        calc
          _ ≤ Y ^ F / Y ^ (-2 * η) := div_le_div₀ (Real.rpow_nonneg hYp.le _) (hrow i j)
            (Real.rpow_pos_of_pos hYp _) (hw0 i)
          _ = _ := by rw [← Real.rpow_sub hYp]; ring_nf
      calc
        _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, Y ^ (F + 2 * η) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hq i j))
        _ = _ := by simp; ring
    have hlat := (latticeCoordinateConstantSum_pos k).le
    have hC : C ≤ 2 * latticeCoordinateConstantSum k := by
      unfold C
      exact mul_le_of_le_one_right (by positivity)
        (by simpa only [Real.rpow_zero] using
          (Real.rpow_le_rpow_of_exponent_le hY (show -(η / 2) ≤ 0 by linarith)))
    calc
      _ ≤ (2 * latticeCoordinateConstantSum k) * ((k : ℝ) * ((k : ℝ)^2 * Y ^ (F + 2 * η))) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left hMup (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring




end Erdos269Proof
end

/- Inlined local module SpectralPrimeSourceStartupBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Initial numerical bounds at the same fixed rank and recurring frame. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

def sourceStageRootHistoryExponent (r inputDegree outputDegree : ℕ) (F₀ : ℝ) (history : List ℝ) : ℝ :=
  sourceStageForwardExponent outputDegree F₀ (inputDegree : ℝ)
    (inputDegree * (8 * ((r : ℝ) + 1))) (3 * (inputDegree : ℝ) + 1) history

theorem sourceStageRootHistoryExponent_nil (r inputDegree outputDegree : ℕ) (F₀ : ℝ) :
    sourceStageRootHistoryExponent r inputDegree outputDegree F₀ [] = F₀ := rfl

theorem sourceStageRootHistoryExponent_nonneg (r inputDegree outputDegree : ℕ) {F₀ : ℝ}
    (hF₀ : 0 ≤ F₀) (history : List ℝ) :
    0 ≤ sourceStageRootHistoryExponent r inputDegree outputDegree F₀ history :=
  sourceStageForwardExponent_nonneg _ hF₀ (by positivity) (by positivity) (by positivity) history

def sourceStageRootHistoryHigh (r inputDegree outputDegree : ℕ) (F₀ : ℝ) (history : List ℝ) : ℝ :=
  2 * sourceStageRootHistoryExponent r inputDegree outputDegree F₀ history + 3

-- This specializes the checked recurrence while retaining its exact result type.

def SpectralPrimeFixedForcing.frequently_main_frames_of_source_history
    {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) (denominator : ℤ)
    (F₀ : ℝ) (inputDegree outputDegree : ℕ) :=
  S.frequently_main_frames denominator (fun _ => 0)
    (sourceStageRootHistoryHigh r inputDegree outputDegree F₀)

namespace PrimeForcingBudget

variable {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
  {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
  (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
  {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
  {h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)

include hτ hh hcap in
theorem frequently_dyadic_source_startup (hp : budget.p ≤ R.densityLimit) (ratioKeyCap : ℕ)
    {Q : (n : ℕ) → PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
      (spectralDyadic n) h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed → Prop}
    (hrec : ∃ᶠ n : ℕ in atTop, ∃ frame, Q n frame) :
    ∃ᶠ n : ℕ in atTop, ∃ frame, Q n frame ∧
      Nonempty (SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap (spectralDyadic n ^ τ) frame) := by
  refine (hrec.and_eventually
    (budget.eventually_dyadic_source_startup S R ratioKeyCap hτ hh hcap hp)).mono ?_
  rintro n ⟨⟨frame, hQ⟩, hstartup⟩
  exact ⟨frame, hQ, hstartup frame⟩

-- Keep the original uniform support statement with the actual budget and period cap.

def initial_source_frame_support {n : ℕ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
      (spectralDyadic n) h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed) :=
  frame.initial_funded_support_controls S.speed_pos
    (Λ := S.Q) (a := budget.a) (ε := R.ε)
    (T := spectralDyadic n ^ τ) (w := (spectralDyadic n ^ τ) ^ (-budget.a))
    (by unfold spectralDyadic; exact one_le_pow₀ (by norm_num)) hτ budget.a_pos.le
    (by obtain ⟨_, _, _, _, _, _, hε, _⟩ := R.main; exact hε.le)
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, hε, _⟩ := R.main
        linarith only [hε, budget.ten_a_lt_one])
    (by
      have hs := (lt_div_iff₀ hτ).mp (budget.phase_saving_gt hh hcap hτ S.ten_lt_C)
      have hmul := mul_nonneg hτ.le budget.a_pos.le
      nlinarith only [hs, hmul])
    (fun i => Real.log_pos (by exact_mod_cast (S.prime _ (S.labels i).property).one_lt))
    (fun i => (S.periodCaps i).2) le_rfl le_rfl


include hτ hh hcap in
theorem eventually_dyadic_source_root_caps (hp : budget.p ≤ R.densityLimit) (ratioKeyCap : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let Y := spectralDyadic n ^ τ
    ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
      (spectralDyadic n) h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed)
      (start : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame),
      (∀ x ∈ start.bases, ∀ j, |(SourceRootOwnReal.integerOwn j _ x : ℝ)| ≤ Y ^ (4 : ℝ)) ∧
      (∀ j, |Real.log (S.labels j : ℕ)| ≤ Y ^ (4 : ℝ)) ∧
      (∀ l ∈ start.labels, |(l.1 : ℝ)| ≤ Y ^ (4 : ℝ) ∧ 0 < l.2 ∧ (l.2 : ℝ) ≤ Y ^ (4 : ℝ)) ∧
      MainPrimeOrientedRoster.InitialIndexBound (W := integerColumnSpace frame.columns) (Y ^ budget.p) *
        (4 * (start.M : ℝ) * (start.setup.U : ℝ)) ≤ Y ^ (2 * budget.p) ∧
      ∀ q m : ℝ, 0 ≤ q → q ≤ Y ^ (2 * budget.p) → 0 ≤ m → m ≤ Y ^ (R.ε / 2) →
        MainPrimeOrientedRoster.InitialIndexBound (W := integerColumnSpace frame.columns)
          (Y ^ budget.p) * q * m ≤ Y ^ (4 : ℝ) := by
  let D := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
  let speed := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hBand := eventually_forcing_preband_source_caps ratioKeyCap S.CU_pos.le
    (div_pos budget.p_pos (by norm_num : (0 : ℝ) < 4))
    (power := (S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1))
  have hdy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hdy.eventually hBand,
    hdy.eventually ((tendsto_rpow_atTop (half_pos budget.p_pos)).eventually (eventually_ge_atTop (2 * D))),
    hdy.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).eventually (eventually_ge_atTop (speed + 2))),
    hdy.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).eventually (eventually_ge_atTop S.Q))]
    with n hBand hD hSpeed hLog
  dsimp only
  intro frame start
  let Y := spectralDyadic n ^ τ
  have hy : 0 < Y := zero_lt_one.trans_le start.large
  have hε : R.ε < 2 * budget.a := by obtain ⟨_, _, _, _, _, _, _, _, _, _, hε, _⟩ := R.main; exact hε
  have hpow : R.ε / 2 ≤ (4 : ℝ) := by linarith only [hε, budget.ten_a_lt_one]
  have hdi : Module.finrank ℝ (integerColumnSpace frame.columns) ≤ r :=
    frame.ambient_rank.le.trans frame.dimension_le
  let I := MainPrimeOrientedRoster.InitialIndexBound (W := integerColumnSpace frame.columns) (Y ^ budget.p)
  have hI : I ≤ D * Y ^ budget.p := by
    exact sourceStageIndexCap_le_of_density hdi le_rfl (Real.rpow_nonneg hy.le _)
  have hIp : 0 ≤ I := by dsimp [I, MainPrimeOrientedRoster.InitialIndexBound]; positivity
  obtain ⟨hU, hM⟩ := hBand start.setup.U start.short_pos start.short_polylog
  change 2 * (start.M : ℝ) ≤ Y ^ (budget.p / 4) at hM
  have hD' : D ≤ Y ^ (budget.p / 2) := (le_mul_of_one_le_left hD₀ (by norm_num)).trans hD
  have hQU : 4 * (start.M : ℝ) * (start.setup.U : ℝ) ≤ 2 * Y ^ (budget.p / 2) := by
    calc
      _ = 2 * (2 * (start.M : ℝ) * (start.setup.U : ℝ)) := by ring
      _ ≤ 2 * (Y ^ (budget.p / 4) * Y ^ (budget.p / 4)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hy]; congr 2; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx j
    have hs := (budget.initial_source_frame_support S R hτ hh hcap frame).2.2.2 x
      ((start.bases_exact x).mp hx)
    have hu := (hs.2 j 0 (by simp only [Int.cast_zero, abs_zero]; positivity)).2
    simp only [add_zero] at hu
    refine hu.trans ?_
    calc
      _ ≤ Y ^ (3 : ℝ) * Y := mul_le_mul_of_nonneg_right hSpeed hy.le
      _ = Y ^ (4 : ℝ) := by
        nth_rw 2 [← Real.rpow_one Y]
        rw [← Real.rpow_add hy]
        norm_num
  · intro j
    obtain ⟨hl, hu⟩ := S.logCaps (S.labels j)
    rw [abs_of_nonneg (S.ell_zero_pos.le.trans hl)]
    exact hu.trans hLog
  · intro l hl
    obtain ⟨hh, hm, hm'⟩ := start.label_bounds budget.p_pos.le hp hl
    have he := Real.rpow_le_rpow_of_exponent_le start.large hpow
    exact ⟨hh.trans he, hm, hm'.trans he⟩
  · calc
      I * (4 * (start.M : ℝ) * (start.setup.U : ℝ)) ≤ D * Y ^ budget.p * (2 * Y ^ (budget.p / 2)) := by
        gcongr
      _ = (2 * D) * Y ^ budget.p * Y ^ (budget.p / 2) := by ring
      _ ≤ Y ^ (budget.p / 2) * Y ^ budget.p * Y ^ (budget.p / 2) := by gcongr
      _ = Y ^ (2 * budget.p) := by rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  · intro q m hq₀ hq hm₀ hm
    have hpA := hp.trans R.density_aperture
    calc
      I * q * m ≤ (Y ^ (budget.p / 2) * Y ^ budget.p) * Y ^ (2 * budget.p) * Y ^ (R.ε / 2) := by
        gcongr
        exact hI.trans (mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hy.le _))
      _ = Y ^ (budget.p / 2 + budget.p + 2 * budget.p + R.ε / 2) := by
        rw [← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add hy]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le start.large
        (by linarith only [hpA, hε, budget.ten_a_lt_one])

end PrimeForcingBudget
end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceInitialReady. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Common initial choices on the actual dyadic startup. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section



theorem PrimeForcingBudget.eventually_dyadic_initial_source_choices
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
    {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (hd : d ≤ r) (hp : budget.p ≤ R.densityLimit)
    {h A : ℝ} (hA : 0 < A) (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (ratioKeyCap : ℕ) :
    let speedCap := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
    let ordinaryCap := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands
      A S.Q S.Q S.Q⁻¹ (speedCap + 2)
    ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (S.degree : ℝ) + budget.μ
      let η := budget.a / (100 * ((S.κ : ℝ)+1))
      let c₀ := η / (100 * (r : ℝ))
      let a₀ := budget.a - η / (4 * (d : ℝ))
      let ν := (d : ℝ) * budget.a - η
      let b := ((d : ℝ)+1) * budget.a
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
        S.ref X h H τ ℓ budget.μ g S.cSpeed),
      frame.phaseRank = d →
      ∀ (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame)
        (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
          A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands),
      startup.HasInitialChoices G (forcingInitialOrdinaryCap ordinaryCap Y) ⌈ordinaryCap*Y⌉ (Y ^ (4 : ℝ)) := by
  intro speedCap ordinaryCap
  let θ := R.radiusLossFrom 0
  let CH := (3 + 2 * ((ordinaryCap + 1) / A)) * (A+1) + 2 * speedCap + 2
  have hr : 2 ≤ r := (show 2 ≤ S.P.card from (by decide : 2 ≤ 3).trans S.card_ge).trans_eq S.card
  have hκ : (1 : ℝ) ≤ S.κ := by exact_mod_cast ((by decide : 1 ≤ 2).trans S.kappa_ge)
  have hQ : 0 ≤ S.Q := zero_le_one.trans S.Q_ge
  have hℓ₀ : 0 < S.Q⁻¹ := inv_pos.mpr (zero_lt_one.trans_le S.Q_ge)
  have hπ (i : Fin r) : S.Q⁻¹ ≤ mainRowPeriods (fun i => (S.labels i : ℕ)) i ∧
      mainRowPeriods (fun i => (S.labels i : ℕ)) i ≤ S.Q ∧
      (mainRowPeriods (fun i => (S.labels i : ℕ)) i)⁻¹ ≤ S.Q :=
    ⟨(S.logCaps (S.labels i)).1,(S.periodCaps i).2,(S.periodCaps i).1⟩
  obtain ⟨hθ,_,hθsum⟩ := R.radiusLoss_total
  have hdense := budget.eventually_dyadic_initial_funded_dense S.prime S.labels S.ref R hr hd hκ
    S.log_pos S.speed_pos S.logSep hA hQ hℓ₀ hπ hp hτ hh hcap S.ten_lt_C S.rank_le_L
    hθ hθ hθsum.le (by norm_num : 0 < (1 : ℝ)) (by norm_num : 0 < (1 : ℝ))
  obtain ⟨hc₀,_,_,_,_,ha₂,hε,hεc,_,_,hεa,_,_,_,hTop,_⟩ := R.main
  have hε₁ : R.ε ≤ 1 := by linarith only [hεa,ha₂]
  have hOrdLarge := eventually_const_mul_rpow_lt (ordinaryCap+1)
    (show (1 : ℝ) < 4 by norm_num)
  have hOwnLarge := eventually_const_mul_rpow_lt (speedCap+2)
    (show (1 : ℝ) < 4 by norm_num)
  have hDenseLarge := eventually_const_mul_rpow_lt CH
    (show 1+R.ε < (4 : ℝ) by linarith only [hε₁])
  have hdy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hdense, hdy.eventually hOrdLarge, hdy.eventually hOwnLarge, hdy.eventually hDenseLarge]
    with n hDense hOrdLarge hOwnLarge hDenseLarge
  intro X Y g η c₀ a₀ ν b frame hRank startup G
  have hY := startup.large
  have hy := zero_lt_one.trans_le hY
  have hY₄ : 0 ≤ Y ^ (4 : ℝ) := Real.rpow_nonneg hy.le _
  have hLabelHeight : Y ^ (R.ε / 2) ≤ Y ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hε₁])
  have hOwnBound : (speedCap+2)*Y ≤ Y ^ (4 : ℝ) := by
    simpa only [Real.rpow_one, one_mul] using hOwnLarge.le
  have hCapHeight : (ordinaryCap+1)*Y ≤ Y ^ (4 : ℝ) := by
    simpa only [Real.rpow_one, one_mul] using hOrdLarge.le
  have hWitnessHeight : CH * Y ^ (1+R.ε) ≤ Y ^ (4 : ℝ) := by
    simpa only [one_mul] using hDenseLarge.le
  obtain ⟨_,_,_,hSupport⟩ := budget.initial_source_frame_support S R hτ hh hcap frame
  have hBase (x : frame.lattice) (hx : x ∈ startup.bases) (i : Fin r) :
      |(SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x : ℝ)| ≤ Y ^ (4 : ℝ) := by
    have hs := ((hSupport x ((startup.bases_exact _).mp hx)).2 i 0
      (by simpa only [Int.cast_zero, abs_zero] using (Real.rpow_nonneg hy.le (R.ε/2)))).2
    exact (by simpa only [add_zero] using hs :
      |(SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x : ℝ)| ≤ (speedCap+2)*Y).trans hOwnBound
  have hTop' : mainRowBandExponent R.ε R.ε R.bands = 1-R.ε := hTop
  have hC₀ : 0 < c₀ := hc₀
  have hHigh : Y ^ (-c₀) ≤ Y ^ (1-R.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hC₀,hε₁])
  have hSpeedCap : 0 ≤ speedCap + 2 := by
    dsimp only [speedCap]
    exact add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) S.speed_pos.le)) (by norm_num)
  refine startup.initial_choices_of_genuine_caps G S.prime budget.p_pos.le hp
    hℓ₀ hQ hSpeedCap hA.le hQ hπ hε.le (sub_nonneg.mpr hε₁)
    hTop' hHigh hY₄ hLabelHeight hBase ?_ ?_ hCapHeight
  · intro x hx tag hTag i
    exact ((hSupport x ((startup.bases_exact _).mp hx)).2 i tag.1 (startup.label_bounds budget.p_pos.le hp hTag).1).2
  · intro i term hTerm early tube hTube tag hTag hd
    have hSub := startup.tube_bases_subset hTube
    obtain ⟨_,hTLow,_,hPLow,_,hMesh⟩ := hTube
    have hTime : 1 * Y ^ (1-θ) ≤ 4 * tube.T := by
      rw [one_mul, sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
      exact hTLow
    have hPhase : 1 * Y ^ (-budget.a-θ) ≤ tube.P := by
      rw [one_mul, sub_eq_add_neg, Real.rpow_add hy]
      exact hPLow
    have hMesh' : tube.ε ≤ latticeCoordinateConstantSum r / Y ^ (2 * budget.a) := hMesh.le
    obtain ⟨data,hWitness⟩ := hDense frame hRank G i term hTerm early tube startup.bases startup.labels
      hTag hSub hy.le (le_refl Y)
      (Real.rpow_pos_of_pos hy _) (le_refl (Y ^ (-budget.a)))
      (fun x hx => (startup.bases_exact x).mp hx) hTime hPhase hMesh'
      (fun l hl => startup.label_bounds budget.p_pos.le hp hl) hd
    exact ⟨data, fun z hz j => (hWitness z hz j).trans hWitnessHeight⟩

end
end Erdos269Proof



end

/- Inlined local module SpectralPrimeSourceStartupSuffix. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The next chamber uses a subfamily of the tubes allowed at its parent. -/
namespace Erdos269Proof

open Filter

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a low high)

theorem radiusLossFrom_step {i : ℕ} (hi : i < R.stages.length) :
    R.radiusLossFrom i = R.radiusCost (R.stages.take i) * R.stages[i]?.getD 0 +
      R.radiusLossFrom (i + 1) := by
  unfold radiusLossFrom
  rw [List.drop_eq_getElem_cons hi, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.getD_some, Option.toList_some, adaptiveScheduleCost]

theorem stageTubeFamily_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) (time : E →L[ℝ] ℝ) (direction : E)
    (hdir : time direction = 1) {i : ℕ} (hi : i < R.stages.length)
    {Y T P T' P' mesh : ℝ} (hY : 0 < Y) :
    let step := R.radiusCost (R.stages.take i) * R.stages[i]?.getD 0
    T * Y ^ (-step) ≤ T' → T' ≤ T → P * Y ^ (-step) ≤ P' → P' ≤ P →
    sourceStageCompressedTubes Γ time direction hdir Y T' P' (R.radiusLossFrom (i + 1))
      (R.radiusLossFrom (i + 1)) mesh ⊆
    sourceStageCompressedTubes Γ time direction hdir Y T P (R.radiusLossFrom i)
      (R.radiusLossFrom i) mesh := by
  intro step hT hT' hP hP'
  rw [R.radiusLossFrom_step hi]
  exact sourceStageCompressedTubes_step hY hT hT' hP hP'

theorem eventually_labelPlan_suffix_at :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i ≤ R.stages.length,
      let caps := sourceStageSuffixCaps ((R.labelPlan Y hY).drop i)
      let suffix := adaptiveScheduleCost (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r)
        (R.stages.take i) (R.stages.drop i)
      ((caps.1 + caps.2 : ℤ) : ℝ) ≤ Y ^ suffix := by
  filter_upwards [R.eventually_labelPlan_suffix] with Y hPlan
  intro hY i hi
  have h := (hPlan hY).2 (R.stages.take i) (R.stages.drop i) (List.take_append_drop i R.stages).symm
  simpa only [List.length_take, min_eq_left hi] using h

end PrimeForcingRankNumerics

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
  {a densityExp β Y X h H τ ℓ μ g : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}
  (start : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)

theorem tube_windows {tube} (htube : tube ∈ start.family) :
    let loss := R.radiusLossFrom 0
    Y ^ (1 - loss) ≤ 4 * tube.T ∧ 4 * tube.T ≤ Y ∧
      Y ^ (-a - loss) ≤ tube.P ∧ tube.P ≤ Y ^ (-a) := by
  intro loss
  have hY := zero_lt_one.trans_le start.large
  obtain ⟨_, hT, hT', hP, hP', _⟩ := htube
  refine ⟨?_, hT', ?_, hP'⟩
  · rwa [sub_eq_add_neg, Real.rpow_add hY, Real.rpow_one]
  · rwa [sub_eq_add_neg, Real.rpow_add hY]

end SpectralPrimeSourceStartup
end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceNormalizedInitial. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The original dense and sparse choices give the normalized recursion root before the multiplier. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
  {a pExp β Y X h H τ ℓ μ g : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}

structure NormalizedInitial
    (startup : SpectralPrimeSourceStartup S R pExp β ratioKeyCap Y frame)
    {A c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands) (cap : Finset ℤ) (B : ℤ) (F₀ : ℝ) where
  choices : ∀ i term, G.InitialChoice startup.domain i term
  certified : ∀ i term, term ∈ G.initialTerms i →
    G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed startup.family
      startup.bases startup.labels (Y ^ pExp) startup.M startup.setup.U cap i term (choices i term)
  boxed : ∀ i term, term ∈ G.initialTerms i →
    G.InitialChoiceBoxBound i term startup.bases startup.labels (Y ^ pExp) B (Y ^ (4 : ℝ)) (choices i term)
  root : G.InitialRootProfileIndex startup.domain choices → Submodule ℤ ((frame.lattice × ℤ) × ℤ)
  root_count : Fintype.card (G.InitialRootProfileIndex startup.domain choices) ≤ sourceForcingRootCap r R.bands
  root_finite : ∀ i, Finite (frame.lattice ⧸ sourceRootTerminalBasePeriod (root i))
  root_index : ∀ i, (Nat.card (frame.lattice ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤
    ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r) * Y ^ pExp
  state : SourceStageAnnotatedState (integerColumnSpace frame.columns) frame.time frame.speed
    frame.reference_time_speed Y root (sourceStageRationalArithmetic (integerColumnSpace frame.columns))
  outer_eq : state.state.outer = startup.outer
  guard_true : state.state.guard = fun _ _ => True
  allGuards_true : state.state.allGuards = fun _ _ => True
  time_eq : state.timeRadius = Y
  phase_eq : state.phaseRadius = Y ^ (-a)
  exponent_eq : state.exponent = F₀
  density_eq : state.density = Y ^ pExp
  periodCap_eq : state.periodCap = Y ^ (2 * pExp)
  family_eq : state.family = startup.family
  budget_eq : state.budget = sourceForcingCapacity r R.bands low high []
  saved_empty : state.saved = ∅
  processed_zero : state.processed = 0
  roster_length : ∀ row, (state.state.roster row).length =
    ((G.initialSourceTrainingState startup.domain choices startup.outer).roster row).length
  continued_rank : ∀ row w k (chart : SourceStageRawChart frame.lattice k),
    (w, .continued k chart) ∈ state.state.roster row →
    k ≤ r - Module.finrank ℝ (integerColumnSpace frame.columns) - 1
  no_deferred : ∀ row t, t ∈ state.state.roster row → ¬t.2.IsDeferred
  signed_count : ∀ row x h m, startup.domain x h m →
    recursiveSourceRosterCount ((G.initialSourceTrainingState startup.domain choices startup.outer).roster row) x h m =
      recursiveSourceRosterCount (state.state.roster row) x h m

end SpectralPrimeSourceStartup



theorem PrimeForcingBudget.eventually_dyadic_normalized_initial
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
    {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (hd : d ≤ r) (hp : budget.p ≤ R.densityLimit)
    {h F₀ : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hF₀ : 0 ≤ F₀)
    (hHeight : ∀ᶠ Y : ℝ in atTop, sourceRootInitialFinalHeight r S.κ S.cLog (Y ^ (4 : ℝ)) ≤ Y ^ F₀)
    (ratioKeyCap : ℕ) :
    let speedCap := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
    let ordinaryCap := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands S.A S.Q S.Q S.Q⁻¹ (speedCap + 2)
    ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (S.degree : ℝ) + budget.μ
      let η := budget.a / (100 * ((S.κ : ℝ) + 1))
      let c₀ := η / (100 * (r : ℝ))
      let a₀ := budget.a - η / (4 * (d : ℝ))
      let ν := (d : ℝ) * budget.a - η
      let b := ((d : ℝ) + 1) * budget.a
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
        X h H τ ℓ budget.μ g S.cSpeed),
      frame.phaseRank = d →
      ∀ (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame)
        (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
          S.A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands),
      Nonempty (startup.NormalizedInitial G (forcingInitialOrdinaryCap ordinaryCap Y) ⌈ordinaryCap * Y⌉ F₀) := by
  intro speedCap ordinaryCap
  have hAp : 0 < S.A := by
    have hQ : 0 < S.Q := zero_lt_one.trans_le S.Q_ge
    unfold SpectralPrimeFixedForcing.A
    positivity
  have hspeed : 0 ≤ speedCap := by dsimp [speedCap]; positivity [S.speed_pos]
  have hOrd₀ : 0 ≤ ordinaryCap :=
    MainPrimeOrientedRoster.initialOrdinaryCoefficient_nonneg r R.bands hAp.le S.Q_nonneg S.Q_nonneg
      S.ell_zero_pos (by positivity)
  have hChoices := budget.eventually_dyadic_initial_source_choices S R hd hp hAp hτ hh hcap ratioKeyCap
  have hCaps := budget.eventually_dyadic_source_root_caps S R hτ hh hcap hp ratioKeyCap
  have hArith := eventually_main_initial_arithmetic_magnitude S.labels S.ref S.prime hAp.le S.Q_nonneg
    (fun j => (S.periodCaps j).1) (fun j => (S.periodCaps j).2) R.bands
  have hOrd := eventually_const_mul_rpow_lt (ordinaryCap + 1)
    (show (1 : ℝ) < 4 by norm_num)
  have hy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hChoices, hCaps, hy.eventually hArith, hy.eventually hHeight, hy.eventually hOrd]
    with n hChoices hCaps hArith hHeight hOrd
  intro X Y g η c₀ a₀ ν b frame hRank startup G
  have hY := startup.large
  have hYp := zero_lt_one.trans_le hY
  have hOrdHeight : (ordinaryCap + 1) * Y ≤ Y ^ (4 : ℝ) := by
    simpa only [Real.rpow_one] using hOrd.le
  have hB : |(⌈ordinaryCap * Y⌉ : ℝ)| ≤ Y ^ (4 : ℝ) := by
    have hB₀ := Int.ceil_nonneg (mul_nonneg hOrd₀ hYp.le)
    rw [abs_of_nonneg (by exact_mod_cast hB₀)]
    have h := (Int.ceil_lt_add_one (ordinaryCap * Y)).le
    nlinarith only [h, hOrdHeight, hY]
  obtain ⟨hBase, _, hLabels, hPeriod, hDen⟩ := hCaps frame startup
  obtain ⟨choices, hChoices⟩ := hChoices frame hRank startup G
  have hΓ : 0 < c₀ := R.main.1
  have hε : 0 ≤ R.ε := R.main.2.2.2.2.2.2.1.le
  have hεSmall : R.ε < 2 * budget.a := by obtain ⟨_, _, _, _, _, _, _, _, _, _, hh, _⟩ := R.main; exact hh
  have hε₁ : 0 ≤ 1 - R.ε := by linarith only [hεSmall, budget.ten_a_lt_one]
  have hHigh : Y ^ (-c₀) ≤ Y ^ (1 - R.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hΓ, hε₁])
  have hTop : mainRowBandExponent R.ε R.ε R.bands = 1 - R.ε := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := R.main
    exact h
  let cap := forcingInitialOrdinaryCap ordinaryCap Y
  let B := ⌈ordinaryCap * Y⌉
  let loss := Y ^ budget.p
  have hPeriod' : MainPrimeOrientedRoster.InitialIndexBound (W := integerColumnSpace frame.columns) loss *
      (4 * ((startup.M : ℤ) : ℝ) * ((startup.setup.U : ℤ) : ℝ)) ≤ Y ^ (2 * budget.p) := by
    simpa only [Int.cast_natCast] using hPeriod
  obtain ⟨root, hRootCount, hRootFinite, hRootIndex, state, hOuter, hGuard, hAllGuards, hTime, hPhase,
      hExponent, hDensity, hPeriodEq, hFamily, hBudget, hSaved, hProcessed, hLength, hRankBound, hNoDeferred, hExact⟩ :=
    G.exists_intrinsic_annotatedInitial frame.time frame.speed frame.reference_time_speed
      startup.family startup.bases startup.labels loss startup.M startup.setup.U B cap choices
      (Module.Free.chooseBasis ℤ frame.lattice) hChoices
      (pExp := budget.p) (timeRadius := Y) (phaseRadius := Y ^ (-budget.a)) (exponent := F₀)
      (periodCap := Y ^ (2 * budget.p))
      (Real.rpow_pos_of_pos hYp _) le_rfl hYp (Real.rpow_pos_of_pos hYp _) hF₀ hPeriod'
      (fun x hx => (startup.bases_exact x).mpr hx) S.prime S.log_pos S.logSep
      (Real.one_le_rpow hY (by norm_num)) hHeight
      (by
        intro i term _ data q hq
        have hScale : ∀ tag ∈ startup.labels, (tag.2 : ℝ) ≤ Y ^ (R.ε / 2) :=
          fun tag ht => (startup.label_bounds budget.p_pos.le hp ht).2.2
        exact (MainPrimeOrientedRoster.InitialDenseData.gridDenominator_bound G i term data q hScale).trans
          (hDen q (Y ^ (R.ε / 2)) (Nat.cast_nonneg _) (hq.trans hPeriod') (Real.rpow_nonneg hYp.le _) le_rfl)) hBase
      (fun tag htag => ⟨(hLabels tag htag).1, (hLabels tag htag).2.1.le, (hLabels tag htag).2.2⟩)
      hB (hArith R.ε R.ε c₀ a₀ ν b hε hε₁ hHigh hTop _ G)
  · exact ⟨⟨choices, (fun i term ht => (hChoices i term ht).1), (fun i term ht => (hChoices i term ht).2),
      root, hRootCount, hRootFinite, hRootIndex, state, hOuter, hGuard, hAllGuards,
      hTime, hPhase, hExponent, hDensity, hPeriodEq, hFamily, hBudget, hSaved, hProcessed,
      hLength, hRankBound, hNoDeferred, hExact⟩⟩


end
end Erdos269Proof

end
