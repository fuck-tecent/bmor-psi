import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantAmbientAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrozenInitialSmallAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledInitialWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformFixedPivotHistoryEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledAmplitudeAlphabet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PositiveFourierCutoff

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem eventual_selected_initial_amplitude
    (k : ℕ) (hk : 2 ≤ k) (Bs BD Bz a C atail c δ H : ℝ)
    (hBs : 0 ≤ Bs) (hH : 0 ≤ H) (hatail : 0 < atail) (hc : 0 < c) (hδ : 0 < δ)
    (hgap : 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
      (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1)
    (hklarge : 14 * (64 * tailCellLinearRate a C + 3) ≤ (k : ℝ) ^ 3)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0) :
    ∀ᶠ L : ℝ in atTop, ∀ {A B : Set ℕ} {N hi top : ℕ}
      {Y G cb cd : ℝ} {D Qb Qd : Finset ℕ} {centers : List ℕ},
      0 < Y → Y ≤ Real.exp L →
      SelectedSmallTailCell A B N a C L Y hi D
        ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
        centers (movingCompensationTargets
          (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
          (movingCompensationGaps k BD Bz L)) → centers.length = k →
      ∀ (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)], (∀ p ∈ P, p.Prime) →
      initialRegularPrimeRange L ⊆ P → smoothGiantPrimeRange G ⊆ P →
      0 < smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G →
      smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100) * L →
      (∑ p : P, primeSubsetPrior P Qb p) = 1 →
      (∑ p : P, primeSubsetPrior P Qd p) = 1 →
      (∀ p : P, (p : ℝ) * primeSubsetPrior P Qb p ≤ (L / 320000)⁻¹ ∧
        (p : ℝ) * primeSubsetPrior P Qd p ≤ (L / 320000)⁻¹) →
      let m := spectatorBulkCount k L
      let cells := initialSmallCellList top centers
      let ν := selectedInitialHalfPrior P A B N hi Y G D Qb Qd (m / 2) (m / 2) top centers
      let w := initialHalfCutoffWeight (fun p : P => (p : ℕ)) (m / 2) (m / 2) cells.length cb cd
      let good := fun p : P => (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3
      Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
        ∑ x ∈ balancedTupleSet (m / 2 + (m / 2 + cells.length)) (fun _ p => good p),
          productPrior (Fin.tail ν) x * w x →
      (∀ i (p : P), ν i p ≠ 0 → Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ (p : ℝ)) →
      (∑ p : P, (p : ℝ)⁻¹) ≤ 2 * m →
      ∀ (E : Finset ℤ) (favorable : P → Bool),
      atail * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (E.card : ℝ) →
      (∀ e ∈ E, c ≤ (ψ ((e : ℝ) / Real.exp Y)).re) →
      (∀ e ∈ E, ∀ p : P, (e : ZMod (p : ℕ)) ∈ tailDensityMask A N p) →
      (E.card : ℝ) * δ ≤ ∑ e ∈ E,
        (∑ p : P, (smoothGiantPrior P logCellProfile G p : ℂ) *
          primePhysicalTest (tailDensityMask A N p) true (favorable p)
            (e : ZMod (p : ℕ))).re →
      ∀ T : ℕ → ℝ,
      let Δ := selectedInitialLogCenter G Y cb cd top centers
      let width : ℝ := 2 * (cells.length + 3)
      let V := movingProductNaturalCutoff T (Y + Δ + width) Y ((m : ℝ) / 4) 0
      let F : Fin ((m / 2 + (m / 2 + cells.length)) + 1) →
        (p : P) → ZMod (p : ℕ) → ℂ := primeHalfTests P (fun p => tailDensityMask A N p) favorable
      Real.exp (-(6 * Real.log 2 + 13) * m) ≤
        ‖regularInitialAmplitude P (Fin.append ν ν) (Fin.append F F) ψ (Real.exp Y) V
          (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ)))‖ := by
  classical
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hrate : 0 ≤ Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4) := by
    have := Real.log_nonneg hz
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (uniform_supported_initial_amplitude
    (3 + 2 * k) ((k : ℝ) ^ 4) (4 - 2 * Real.log (1 / 320000)) 2 (Bs - 1)
    atail c δ hz hatail hc hδ hgap ψ H hψ hsupp)
  filter_upwards [(spectatorBulkCount_tendsto k (by omega)).eventually
      (eventually_ge_atTop (M : ℝ)),
    eventual_linear_product_prime_window H (Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4))
      ((k : ℝ) ^ 4) (4 / 10000) hrate (by norm_num),
    eventual_spectator_product_poisson_cutoff k (by omega) H hH,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 / (k : ℝ) ^ 4)]
    with L hm0 hprime hpoisson hL hscale
  intro A B N hi top Y G cb cd D Qb Qd centers hY hYhi htop hcenters hlen
    P _ hP hsmall hgiant hmass hnorm hb hd hpoint m cells ν w good hbalanced
    hlive htotal E favorable hE hcE hendpoint hmean T Δ width V F
  have hscale' : 4 ≤ (k : ℝ) ^ 4 * L := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 4)).mp hscale
  have hmupper : (m : ℝ) ≤ (k : ℝ) ^ 4 * L := spectatorBulkCount_upper k L (by linarith)
  have hmlower : L ≤ (m : ℝ) := by
    have h := spectatorBulkCount_half k L hscale'
    have hk4 : (2 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ k by exact_mod_cast hk) 4
      norm_num at hh
      linarith
    nlinarith only [h, mul_le_mul_of_nonneg_right hk4 (by linarith : 0 ≤ L)]
  have hdata := selected_initial_prior_bounds (a₀ := 1 / 320000) htop hcenters P hP hsmall hgiant hmass hnorm
    hb hd (by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hpoint) (m / 2) (m / 2)
  have hwindow := selected_initial_window_rate k hk hL (tailCellLinearRate_nonneg a C)
    (tailDefectBudget_linear a C L Y hL hY hYhi) hklarge hscale' htop hcenters hlen
  have hnormcost := selected_initial_normalizer_rate k hk L (by linarith) hscale' top centers hlen
  have hlen' : cells.length = 3 + 2 * k := by
    dsimp only [cells]
    rw [initialSmallCellList_length, hlen]
  have heven : m / 2 + m / 2 = m := by
    obtain ⟨t, ht⟩ := spectatorBulkCount_even k L
    dsimp only [m]
    omega
  have heq : m + (3 + 2 * k) = m / 2 + (m / 2 + cells.length) := by omega
  have hh := hM m (by exact_mod_cast hm0)
  rw [heq] at hh
  have hwidth : 0 ≤ width := by dsimp only [width]; positivity
  have hlow : 0 ≤ Δ - width := by
    have hg : 0 ≤ Bs - 1 + 8 * Real.log ((k : ℝ) ^ 4) := by
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hla : Real.log (1 / 320000 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      linarith [Real.log_nonneg hz]
    exact (mul_nonneg hg (Nat.cast_nonneg _)).trans hwindow.1
  have hpoisson' : H * Real.exp (Δ + width) ≤ V := by
    have hw : Y ≤ Y + Δ + width := by linarith
    have hh := hpoisson T (Y + Δ + width) Y hw
    have he : Y + Δ + width - Y = Δ + width := by ring
    simpa only [he] using hh
  apply hh L Y (Real.exp Y) (Δ - width) (Real.exp (Δ + width))
    (by linarith) hmlower hmupper hY hYhi (Real.exp_pos _) (Real.exp_pos _) hwindow.1
    P hP (fun p => tailDensityMask A N p) favorable ν
    (initialHalfNormalizer (m / 2) (m / 2) cells.length (1 / 320000) L (91 / 100))
    hdata.1 (initialHalfNormalizer_nonneg _ _ _ _ _ _ (by norm_num) (by linarith)) hdata.2.2
    hnormcost htotal w E
    (balancedTupleSet (m / 2 + (m / 2 + cells.length)) (fun _ p => good p))
    (initialHalfCutoffWeight_nonneg _ _ _ _ _ _) (initialHalfCutoffWeight_le_one _ _ _ _ _ _)
    hbalanced (by
      intro x hx i
      have hx' : ∀ j, good (x j) := by
        simpa only [balancedTupleSet, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      exact hx' i) hE hcE hendpoint hmean
    (fun i p hp => hprime m hmupper (Δ + width) hwindow.2 p (hlive i p hp)) V
  all_goals
    intro x hx hw
    have hprod := selected_initial_product_window htop hcenters P hP (m / 2) (m / 2)
      (fun _ => primeSubsetPrior P Qb) (fun _ => primeSubsetPrior P Qd) x hx hw
  · exact sampled_product_poisson_cutoff (fun i => (x i : ℕ)) (Real.exp Y) H
      (Real.exp (Δ + width)) V (Real.exp_nonneg _) hH hprod.2 hpoisson'
  · exact hprod.1
  · exact hprod.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem EventuallyPrimeSumset.constructed_initial_amplitude
    (P0 : PublishedProgressionInput) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hBonami : PublishedBonamiBound)
    (Hreal : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (Pexplicit : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT)
    (ψ : 𝓢(ℝ, ℂ)) (H c : ℝ) (hH : 0 ≤ H) (hc : 0 < c)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ (ψ t).re) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧
      (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
      ∀ k : ℕ, 2 ≤ k → ∀ Bs BD Bz : ℝ, 0 ≤ Bs → 0 ≤ BD → 0 ≤ Bz →
      2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
        (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1 →
      14 * (64 * tailCellLinearRate a CM + 3) ≤ (k : ℝ) ^ 3 →
      ∀ cutoff : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ reference : ℕ in atTop,
      let L := Real.log (Real.log (reference : ℝ))
      ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
      ∃ F : Finset ℕ, F ⊆ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A N)
        (tailFourierMass A N) ((1 / 1000000 : ℝ) ^ 2) ∧
      ∃ Y : ℝ, ∃ hi : ℕ, (hi : ℝ) = Real.exp Y ∧
        2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
        Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
        Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
      ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
        Real.exp (-(91 / 100 : ℝ) * L) ≤
          smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
        smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100) * L ∧
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ Qd : Finset ℕ, ∃ cb cd : ℤ, ∃ top : ℕ, ∃ centers : List ℕ,
        Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
          (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
        L / 320000 ≤ ∑ p ∈ Qd, (p : ℝ)⁻¹ ∧
        (∀ p ∈ Qd, cutoff ≤ p ∧
          ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
            residueDensity (tailDensityMask A N p) ≤ 2 / 3) ∧ tailCharacterBias A N p ≤ ε / 2) ∧
        cb ∈ Finset.Icc (0 : ℤ)
          ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ ∧
        cd ∈ Finset.Icc (0 : ℤ)
          ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ ∧
        SelectedSmallTailCell A B N a CM L Y hi D
          ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A B N a CM L Y hi D (w / 4) j)
          centers (movingCompensationTargets
            (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
            (movingCompensationGaps k BD Bz L)) ∧ centers.length = k ∧
        let P := Nat.primesLE (tailCollisionCutoff Y)
        let _ : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(Nat.prime_of_mem_primesLE p.property).ne_zero⟩
        let m := spectatorBulkCount k L
        let cells := initialSmallCellList top centers
        let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
          (Real.exp ((6 / 1000 : ℝ) * L)) \ D
        let ν := selectedInitialHalfPrior P A B N hi Y G D Qb Qd (m / 2) (m / 2) top centers
        let w := initialHalfCutoffWeight (fun p : P => (p : ℕ)) (m / 2) (m / 2) cells.length cb cd
        let Δ := selectedInitialLogCenter G Y cb cd top centers
        let width : ℝ := 2 * (cells.length + 3)
        ∀ T : ℕ → ℝ,
        let V := movingProductNaturalCutoff T (Y + Δ + width) Y ((m : ℝ) / 4) 0
        let Ftest : Fin ((m / 2 + (m / 2 + cells.length)) + 1) →
          (p : P) → ZMod (p : ℕ) → ℂ :=
            primeHalfTests P (fun p => tailDensityMask A N p) (fun p => decide ((p : ℕ) ∈ F))
        Real.exp (-(6 * Real.log 2 + 13) * m) ≤
          ‖regularInitialAmplitude P (Fin.append ν ν) (Fin.append Ftest Ftest) ψ (Real.exp Y) V
            (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ)))‖ ∧
        ∃ sl sr : Fin (m / 2) → P, Function.Injective (Fin.append sl sr) ∧
          (∀ i, (sl i : ℕ) ∈ Qd) ∧ (∀ i, (sr i : ℕ) ∈ Qd) ∧
          Real.exp (-(6 * Real.log 2 + 13) * m) ≤
            ‖initialFrozenAmplitude P (m / 2) (m / 2) cells.length
              (smoothGiantPrior P logCellProfile G) (fun _ => primeSubsetPrior P Qb)
              (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D (cells.get i)))
              (Fin.append Ftest Ftest) ψ (Real.exp Y) V
              (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ))) sl sr‖ := by
  classical
  obtain ⟨N, hN, hgiant⟩ := h.selected_endpoint_giant P0 ls hsize hA hB CM CH hM hMH
    Z hD hR Pexplicit hPNT
  obtain ⟨a, ha, hnongiant⟩ := h.constructed_initial_nongiant_priors hBonami P0 Hreal
    hSiegel sieve hsize hM hA hB N hN
  obtain ⟨atail, hatail, htail⟩ := h.initial_tail_endpoint hsize hA hB N
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have hYlarge : ∀ᶠ L : ℝ in atTop, Y₀ ≤ Real.exp ((4 / 100 : ℝ) * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).eventually
      (eventually_ge_atTop Y₀)
  refine ⟨N, a, ha, hN, ?_⟩
  intro k hk Bs BD Bz hBs hBD hBz hgap hklarge cutoff ε hε
  have hamp := eventual_selected_initial_amplitude k hk Bs BD Bz a CM atail c
    ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) H hBs hH hatail hc (by norm_num)
    hgap hklarge ψ hψ hsupp
  filter_upwards [hgiant k, ht.eventually (hnongiant k hk Bs BD Bz hBs hBD hBz cutoff ε hε),
    ht.eventually hamp, ht.eventually eventual_initial_regular_prime_range,
    ht.eventually (eventual_initial_giant_prime_range k hk),
    ht.eventually (eventual_selected_initial_prime_lower k hk Bs BD Bz hBs hBD hBz),
    ht.eventually htail, ht.eventually hYlarge,
    ht.eventually (eventually_ge_atTop (max 1 CH))]
    with reference hgiant hnongiant hamp hsmall hbig hprimelow htail hYlarge hL
  dsimp only at hgiant ⊢
  let L := Real.log (Real.log (reference : ℝ))
  obtain ⟨lo, hlo, hlohi, F, hF, Y, hi, hhi, hYlo', hYhi', hYlo, hYhi,
    G, hGlo, hGhi, hmass, hnorm, hmean⟩ := hgiant
  refine ⟨lo, hlo, hlohi, F, hF, Y, hi, hhi, hYlo', hYhi', hYlo, hYhi,
    G, hGlo, hGhi, hmass, hnorm, ?_⟩
  intro D hDcard
  let P := Nat.primesLE (tailCollisionCutoff Y)
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hsmallP : initialRegularPrimeRange L ⊆ P := hsmall Y hYlo hYhi
  have hgiantP : smoothGiantPrimeRange G ⊆ P := hbig lo Y G hYlo hYhi hYlo' hGhi
  obtain ⟨Qd, cb, cd, top, centers, hQd, hQmass, hgood, hcb, hcd, htop, hcenters,
    hlen, _htotal, hb, hd, hpoint, hbalanced⟩ :=
    hnongiant Y hYlo hYhi hi hhi lo G hYlo' hYhi' hGlo hGhi D hDcard P hP hsmallP
  refine ⟨Qd, cb, cd, top, centers, hQd, hQmass, hgood, hcb, hcd, htop, hcenters, hlen, ?_⟩
  let : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.property).ne_zero⟩
  let m := spectatorBulkCount k L
  intro T
  have hend := htail Y hYlo hYhi hi hhi
  have hcut := hY₀ Y (hYlarge.trans hYlo)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hCH : CH ≤ L := (le_max_right _ _).trans hL
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hYlo
  have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ k by exact_mod_cast hk) 4
    norm_num at hh
    nlinarith
  have hmlo : L ≤ (m : ℝ) := by
    have hh := spectatorBulkCount_half k L hscale
    have hp : (2 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ k by exact_mod_cast hk) 4
      norm_num at hh
      linarith
    nlinarith only [hh, mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ L)]
  have htotal := hMH.tail_cutoff_mass_linear Y L m hcut.1 hcut.2.1 hYhi hCH hmlo
  have hmean' := ambient_tail_giant_endpoint_lower A N F
    (summandTail A (summandTailCutoff Y) hi) P hP G
    ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) hgiantP
    (by simpa only [positiveSummandTail, Finset.image_nonempty] using hend.2.1) hmean.le
  have hlower := hamp hYpos hYhi htop hcenters hlen P hP hsmallP hgiantP
    ((Real.exp_pos _).trans_le hmass) hnorm hb hd hpoint
    (by simpa only [selectedInitialHalfPrior, Fin.tail_cons, initialHalfCutoffWeight,
      mul_assoc] using hbalanced)
    (hprimelow cb cd hcb hcd hYlo' hYhi' hlo hGlo hGhi hQd htop hcenters P hP (m / 2) (m / 2))
    htotal (positiveSummandTail A (summandTailCutoff Y) hi)
    (fun p => decide ((p : ℕ) ∈ F)) hend.1 (fun e he => hψlower _ (hend.2.2.1 e he))
    hend.2.2.2 hmean' T
  refine ⟨hlower, ?_⟩
  obtain ⟨sl, sr, hinj, hsl, hsr, hfrozen⟩ := exists_distinct_initial_spectators P
    (m / 2) (m / 2) (initialSmallCellList top centers).length
    (smoothGiantPrior P logCellProfile G)
    (fun _ => primeSubsetPrior P
      (primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D))
    (fun _ => primeSubsetPrior P Qd)
    (fun i => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y hi D ((initialSmallCellList top centers).get i)))
    (fun _ => primeSubsetPrior_nonneg P Qd) (fun _ => hd) _ ψ (Real.exp Y) _ _
    (Real.exp (-(6 * Real.log 2 + 13) * m)) (Real.exp_pos _) hlower
  exact ⟨sl, sr, hinj, fun i => primeSubsetPrior_support P Qd (sl i) (hsl i),
    fun i => primeSubsetPrior_support P Qd (sr i) (hsr i), hfrozen⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAnalyticParameters.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

noncomputable def scheduledInitialRate : ℝ := 6 * Real.log 2 + 13

noncomputable def scheduledIterationRate : ℝ := scheduledInitialRate + 1

theorem scheduled_gap_parameters : ∃ Bs BD : ℝ,
    1 ≤ Bs ∧ Bs + 1 ≤ BD ∧
    2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
      (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1 ∧
    (Bs + 1) + 2 * scheduledIterationRate +
      (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1) + 6 ≤
      BD - 1 := by
  let gap := 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
    (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3)
  let Bs := 1 + max 0 gap
  let E := Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1
  let BD := max (Bs + 2) (Bs + 2 * scheduledIterationRate + E + 9)
  have hBs : 1 ≤ Bs := by dsimp only [Bs]; linarith only [le_max_left (0 : ℝ) gap]
  have hBD := le_max_left (Bs + 2) (Bs + 2 * scheduledIterationRate + E + 9)
  have hBDE := le_max_right (Bs + 2) (Bs + 2 * scheduledIterationRate + E + 9)
  refine ⟨Bs, BD, hBs, ?_, ?_, ?_⟩
  · dsimp only [BD]
    linarith only [hBD]
  · dsimp only [Bs]
    change gap ≤ 1 + max 0 gap - 1
    linarith only [le_max_right 0 gap]
  · change Bs + 1 + 2 * scheduledIterationRate + E + 6 ≤ BD - 1
    dsimp only [BD]
    linarith only [hBDE]

theorem eventual_scheduled_depth_reserves (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧
      120 ≤ (k : ℝ) ^ 3 ∧
      14 * (64 * R + 3) ≤ (k : ℝ) ^ 3 ∧
      20480 * R + 720 ≤ (k : ℝ) ^ 4 ∧
      1024 * R + 52 ≤ (k : ℝ) ^ 4 := by
  have h₃ : Tendsto (fun k : ℕ => (k : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h₄ : Tendsto (fun k : ℕ => (k : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    h₃.eventually (eventually_ge_atTop (120 : ℝ)),
    h₃.eventually (eventually_ge_atTop (14 * (64 * R + 3))),
    h₄.eventually (eventually_ge_atTop (20480 * R + 720)),
    h₄.eventually (eventually_ge_atTop (1024 * R + 52))] with k hk h₁ h₂ h₃ h₄
  exact ⟨hk, h₁, h₂, h₃, h₄⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFrequencySeparation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_selected_frequency_separation (k : ℕ) (Bs BD Bz : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (V : ℕ → ℕ) (G : ℝ),
      (∀ n ≤ k, (V n : ℝ) ≤
        Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) n *
          spectatorBulkCount k L)) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ G - 1 →
      ∀ n ≤ k, (V n : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ∧
        (V n : ℝ) < Real.exp (G - 1) := by
  filter_upwards [eventual_selected_frequency_band k Bs BD Bz (39 / 10000) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L hfreq hL
  intro V G hV hG n hn
  have hf := hfreq n hn V (hV n hn)
  refine ⟨hf, hf.trans_le ?_⟩
  apply Real.exp_le_exp.mpr
  apply le_trans _ hG
  apply Real.exp_le_exp.mpr
  nlinarith only [hL]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialUnshiftedCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selected_initial_unshifted_cutoff
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd Bs BD Bz R : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k : ℕ) (hk : 2 ≤ k)
    (hL : 1 ≤ L) (hY : 0 < Y) (hYupper : Y ≤ Real.exp L)
    (hR : 0 ≤ R) (hdef0 : 0 ≤ tailDefectBudget a C Y)
    (hdef : tailDefectBudget a C Y ≤ R * L)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (hcell : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * cs.length : ℕ) ≤ L)
    (hm : 256 ≤ (spectatorBulkCount k L : ℝ))
    (hG : 1 ≤ G) (hcb : 0 ≤ cb)
    (hBs : 0 ≤ Bs) (hBD : 1 ≤ BD) (hBz : 0 ≤ Bz)
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcs : List.Forall₂ (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L))) :
    let m : ℝ := spectatorBulkCount k L
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs +
      2 * ((initialSmallCellList top cs).length + 3)
    let V₀ := movingProductNaturalCutoff T W Y (m / 4) 0
    (V₀ : ℝ) ≤ Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) 0 * m) ∧
    ((transferFrequencyRange V₀).card : ℝ) ≤
      Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) 0 * m) := by
  intro m T W V₀
  have hdata := selected_scheduled_cutoff_data (Dlog := 2 * cd) k hk hL hY hYupper
    hR hdef0 hdef hlarge hscale hcell hcount hm hG hcb
    (by simp) rfl hBs hBD hBz htop hcs
  dsimp only at hdata
  have hzero := hdata.2.2.2 0 (Nat.zero_le k)
  rw [movingProductNaturalCutoff_zero_translate] at hzero
  exact hzero

theorem movingFrequencyRate_uniform_bounds (Bs BD Bz z m : ℝ) (k : ℕ) (V : ℕ → ℕ)
    (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) (hz : 1 ≤ z) (hm : 0 ≤ m)
    (hV : ∀ n ≤ k,
      (V n : ℝ) ≤ Real.exp (movingFrequencyRate Bs BD Bz z n * m) ∧
      ((transferFrequencyRange (V n)).card : ℝ) ≤
        Real.exp (movingFrequencyRate Bs BD Bz z n * m)) :
    ∀ n ≤ k,
      (V n : ℝ) ≤ Real.exp (movingFrequencyRate Bs BD Bz z k * m) ∧
      ((transferFrequencyRange (V n)).card : ℝ) ≤
        Real.exp (movingFrequencyRate Bs BD Bz z k * m) := by
  intro n hn
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (movingFrequencyRate_monotone Bs BD Bz z hBs hBD hBz hz hn) hm)
  exact ⟨(hV n hn).1.trans he, (hV n hn).2.trans he⟩

theorem frozen_spectator_window (P : ℝ) (hP : 0 < P) (Y center width : ℝ) :
    0 < Real.exp Y / P ∧
      Real.exp Y / P * Real.exp (center + width) =
        Real.exp (Y + center + width - Real.log P) := by
  refine ⟨div_pos (Real.exp_pos Y) hP, ?_⟩
  rw [Real.exp_sub, Real.exp_log hP]
  simp only [Real.exp_add, div_eq_mul_inv]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConditionalMain.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem twoInfiniteSummandsImpossible_of_published
    (P0 : PublishedProgressionInput) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hBonami : PublishedBonamiBound)
    (Hreal : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (Pexplicit : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT) : TwoInfiniteSummandsImpossible := by
  intro A B hA hB h
  obtain ⟨c, ψ, hc, _hreal, hψ, hψlower, hsupp⟩ := exists_positive_fourier_cutoff
  obtain ⟨N, a, ha, hN, hconstruct⟩ := h.constructed_initial_amplitude P0 ls hsize hBonami
    Hreal hSiegel sieve hA hB CM CH hM hMH Z hD hR Pexplicit hPNT ψ ((3 : ℝ) ^ 2) c
    (by positivity) hc hψ hsupp hψlower
  obtain ⟨Bs, BD, hBs, hBD, hgapInitial, hgapDiagonal⟩ := scheduled_gap_parameters
  obtain ⟨Dφ, hDφ, hloglip⟩ := logCellProfile_lipschitz
  have hfinal := P0.selected_scheduled_final_contradiction CM hM (𝓕 ψ)
    Bs BD 9 scheduledIterationRate Dφ (by linarith) (by linarith) (by norm_num) hDφ hloglip
  obtain ⟨k, hkFinal, hk, hdepth, hlarge, hkReserve, hkCell⟩ :=
    (hfinal.and (eventual_scheduled_depth_reserves (tailCellLinearRate a CM))).exists
  let Wwin := Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4)
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hWwin : 0 ≤ Wwin := by
    have hh := Real.log_nonneg hz
    dsimp only [Wwin]
    linarith
  obtain ⟨εF, hεF, _hεF1, pF, hpF, hFL⟩ := hkFinal Wwin hWwin hdepth
  obtain ⟨εD, hεD, _hεD1, pD, hpD, hDL⟩ := P0.selected_scheduled_diagonal CM hM (𝓕 ψ)
    k hk Bs BD 9 scheduledIterationRate Wwin Dφ hBs (by linarith) (by norm_num)
    hWwin hDφ hloglip hdepth hgapDiagonal
  let ε := min εD εF
  let p₀ := max pD pF
  have hε : 0 < ε := lt_min hεD hεF
  have hp₀ : 3 ≤ p₀ := hpD.trans (le_max_left _ _)
  have hconstruct := hconstruct k hk Bs BD 9 (by linarith) (by linarith) (by norm_num)
    hgapInitial hlarge p₀ ε hε
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hfalse : ∀ᶠ reference : ℕ in atTop, False := by
    filter_upwards [hconstruct, ht.eventually hDL, ht.eventually hFL,
      ht.eventually eventual_initial_regular_prime_range,
      ht.eventually (eventual_initial_giant_prime_range k hk),
      ht.eventually (eventual_scheduled_iteration_thresholds k hk a CM hkReserve),
      ht.eventually (eventual_initial_protected_target k hk Bs BD 9
        (by linarith) (by linarith) (by norm_num)),
      ht.eventually (eventual_initial_selected_centers_lower k hk Bs BD 9
        (by linarith) (by linarith) (by norm_num)),
      ht.eventually (eventual_selected_tier_budgets k (by omega) a CM BD 9
        (by linarith) (by norm_num)),
      ht.eventually (eventual_selected_initial_energy_window k hk Bs BD 9
        (tailCellLinearRate a CM) hBs (tailCellLinearRate_nonneg a CM) hlarge),
      ht.eventually eventual_scheduled_giant_lower,
      ht.eventually (eventual_tailDefectBudget_nonneg a CM),
      ht.eventually (eventual_selected_frequency_band k Bs BD 9 (39 / 10000) (by norm_num)),
      ht.eventually (eventual_selected_frequency_separation k Bs BD 9),
      ht.eventually (eventually_gt_atTop (2 : ℝ))]
      with reference hconstruct hDL hFL hregular hgiant hiteration hprotected hcenters
        htiers henergy hGlarge hdefNonneg hsmallFreq hfrequencies hL
    let L := Real.log (Real.log (reference : ℝ))
    obtain ⟨lo, hlo, _hloUpper, favorablePrimes, _hfavorable, Y, endpoint, hendpoint,
      hYlo, hYhi, hYlower, hYupper, G, hGlo, hGhi, hGmass, hGnorm, hselected⟩ := hconstruct
    let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
    have hDcard : (D.card : ℝ) ≤ Real.exp L := by
      have hh : (D.card : ℝ) ≤ 2 := by exact_mod_cast scheduledPageDeletions_card P0 L (scheduledComparisonCutoff L)
      have he := Real.add_one_le_exp L
      linarith
    obtain ⟨Qd, cb, cd, top, cs, hQd, _hQdmass, hgood, hcb, hcd, htop, hcs, hlen, hstart⟩ :=
      hselected D hDcard
    let m := spectatorBulkCount k L
    let b := m / 2
    have hsize : spectatorBulkCount k L = b + b := by
      obtain ⟨d, hd⟩ := spectatorBulkCount_even k L
      dsimp only [b, m]
      omega
    have hsize' : spectatorBulkCount k (Real.log (Real.log (reference : ℝ))) = b + b := hsize
    have hY : 0 < Y := (Real.exp_pos _).trans_le hYlower
    have hL1 : 1 ≤ L := by linarith
    have hcb0 : 0 ≤ (cb : ℝ) := (initial_log_center_bounds m _ cb hcb).1
    have hdef := tailDefectBudget_linear a CM L Y hL1 hY hYupper
    have hdef0 : 0 ≤ tailDefectBudget a CM Y := hdefNonneg Y hYlower
    have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ k by exact_mod_cast hk) 4
      norm_num at hh
      nlinarith
    obtain ⟨hm, hcount, herror, hbudget⟩ := hiteration Y hY hYupper top cs hlen
    have hGdata := hGlarge lo G hlo hGlo
    have hlower := hcenters cb cd hcb hcd hYlo hYhi hGlo hGhi htop hcs
    let T := movingCellPivotExponent (fun _ => (G : ℝ)) (selectedCompensationCenter cs)
    let center := selectedInitialLogCenter G Y cb cd top cs
    let width : ℝ := 2 * ((initialSmallCellList top cs).length + 3)
    have hzero := selected_initial_unshifted_cutoff k hk hL1 hY hYupper
      (tailCellLinearRate_nonneg a CM) hdef0 hdef hlarge hscale hkCell hcount hm
      (by linarith only [hGdata.1]) hcb0 (by linarith) (by linarith) (by norm_num) htop hcs
    dsimp only at hzero
    let P := Nat.primesLE (tailCollisionCutoff Y)
    let Q := initialRegularPrimeRange L
    let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) \ D
    let cells := initialSmallCellList top cs
    have hP : ∀ p ∈ P, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
    have hQprime := initialRegularPrimeRange_prime L
    let : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.property).ne_zero⟩
    have hQP : Q ⊆ P := hregular Y hYlower hYupper
    have hgiantP : smoothGiantPrimeRange G ⊆ P := hgiant lo Y G hYlower hYupper hYlo hGhi
    obtain ⟨hbulk, hbulkLower⟩ := selected_bulk_prime_range L (by linarith) D
    have hQdSmall : Qd ⊆ Q := hQd.trans
      (initial_broad_cell_subset L (4 / 10000) (6 / 10000) (by linarith) (by norm_num) D)
    obtain ⟨_hweighted, sl₀, sr₀, hinj₀, hsl₀, hsr₀, hfrozen⟩ := hstart T
    let sl := restrictPrimeSamples sl₀ (fun i => hQdSmall (hsl₀ i))
    let sr := restrictPrimeSamples sr₀ (fun i => hQdSmall (hsr₀ i))
    let e := primeAlphabetEmbedding hQP
    have hslEq : e ∘ sl = sl₀ := restrictPrimeSamples_embedding hQP sl₀ _
    have hsrEq : e ∘ sr = sr₀ := restrictPrimeSamples_embedding hQP sr₀ _
    have hinj : Function.Injective (Fin.append (e ∘ sl) (e ∘ sr)) := by
      rw [hslEq, hsrEq]
      exact hinj₀
    have hsl : ∀ i, ((e ∘ sl) i : ℕ) ∈ Qd := by rw [hslEq]; exact hsl₀
    have hsr : ∀ i, ((e ∘ sr) i : ℕ) ∈ Qd := by rw [hsrEq]; exact hsr₀
    let q : Fin (b + b) → ℕ := fun i => ((Fin.append (e ∘ sl) (e ∘ sr) i : P) : ℕ)
    let : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append (e ∘ sl) (e ∘ sr) i).property⟩
    have hqData : FrozenInitialSpectatorData A N q L ε p₀ D :=
      frozen_initial_spectator_data hA hB N hN hp₀ hQd hgood
        (e ∘ sl) (e ∘ sr) hinj hsl hsr
    let hcq : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hqData.prime i) (hqData.prime j)).mpr
        (fun heq => hij (hqData.injective heq))
    let Dq := initialSpectatorCofactor q hcq
    let fallback : Q := ⟨(selected_regular_alphabet_nonempty htop).choose,
      (selected_regular_alphabet_nonempty htop).choose_spec⟩
    let Dlog := Real.log ((∏ i, q i : ℕ) : ℝ)
    let X := Real.exp Y / (∏ i, q i : ℕ)
    let lower := Real.exp (center - width)
    let upper := Real.exp (center + width)
    let μ := completedCompensationPrior A B N Y endpoint D Q top cs
    let V := movingProductNaturalCutoff T (Y + center + width - Dlog) (Y - Dlog) ((m : ℝ) / 4)
    let g : ∀ i, ZMod (q i) → ℂ := fun i => normalizedResidueFamily (tailDensityMask A N) (q i)
    let leaf := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b b cells.length cb cd sl sr fallback)
      g Dq Finset.univ (𝓕 ψ) X lower upper
    let favorable := fun p => decide (p ∈ favorablePrimes)
    let η := fun n => scheduledCellAmplitude Subtype.val (List.ofFn q) μ (scheduledChildBound V)
      (scheduledPivotCaps G cs) V leaf logCellProfile (fun _ => (G : ℝ))
      (smoothGiantPrimeRange G) (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
      (fun c => primeSubsetPrior Q (selectedTailCellPrimes A B N Y endpoint D c))
      (primeSubsetPrior Q Qb) top cs n (b + b)
      (normalizedResidueFamily (tailDensityMask A N)) (normalizedResidueFamily (tailDensityMask A N)) favorable
    have hVzero : V 0 = movingProductNaturalCutoff T (Y + center + width) Y ((m : ℝ) / 4) 0 :=
      movingProductNaturalCutoff_zero_translate T (Y + center + width) Y ((m : ℝ) / 4) Dlog
    have hVzeroGiant : (V 0 : ℝ) < Real.exp ((G : ℝ) - 1) := by
      rw [hVzero]
      have hv := hsmallFreq 0 (Nat.zero_le _) (fun _ => movingProductNaturalCutoff T
        (Y + center + width) Y ((m : ℝ) / 4) 0) hzero.1
      apply hv.trans_le
      apply Real.exp_le_exp.mpr
      exact (Real.exp_le_exp.mpr (by linarith : (39 / 10000 : ℝ) * L ≤ (49 / 1000 : ℝ) * L)).trans hGdata.2
    have hid := frozen_initial_small_amplitude (cb := (cb : ℝ)) (cd := (cd : ℝ)) htop hcs
      P hP hQP hgiantP Qb hbulk b b sl sr hinj
      (fun i => hsl₀ i) (fun i => hsr₀ i)
      fallback (tailDensityMask A N) favorable ψ
      (completedCompensationSets A B N Y endpoint D top cs) (scheduledChildBound V)
      (scheduledPivotCaps G cs) V hVzeroGiant
    dsimp only at hid
    change _ = η 0 at hid
    have hinit : Real.exp (-scheduledInitialRate * (m : ℝ)) ≤ ‖η 0‖ := by
      rw [← hid]
      have hp := hfrozen
      rw [← hslEq, ← hsrEq] at hp
      simpa only [scheduledInitialRate, hVzero] using hp
    have hηnonzero : η 0 ≠ 0 := by
      intro hh
      have hn := hinit
      rw [hh, norm_zero] at hn
      exact (not_le_of_gt (Real.exp_pos _)) hn
    have hηsource := hηnonzero
    unfold η scheduledCellAmplitude at hηsource
    rw [List.drop_zero] at hηsource
    have hcertificate := initialTemplateAmplitude_spectator_product Subtype.val
      (fun p : Q => (hQprime p p.property).pos) b b cells.length (scheduledSmallLength cs)
      cb cd sl sr fallback q g Dq Finset.univ (𝓕 ψ) X lower upper (List.ofFn q) μ
      (scheduledChildBound V) (scheduledPivotCaps G cs) V logCellProfile (fun _ => (G : ℝ))
      (smoothGiantPrimeRange G) (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
      (scheduledRegularPrior (fun c => primeSubsetPrior Q
        (selectedTailCellPrimes A B N Y endpoint D c)) (primeSubsetPrior Q Qb) top cs 0 (b + b))
      (normalizedResidueFamily (tailDensityMask A N))
      (normalizedResidueFamily (tailDensityMask A N)) favorable
      hηsource
    have hqProduct : (∏ i, q i : ℕ) = ∏ i, ((Fin.append sl sr i : Q) : ℕ) := by
      apply Finset.prod_congr rfl
      intro i _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · dsimp only [q]
        rw [Fin.append_left, Fin.append_left]
        rfl
      · dsimp only [q]
        rw [Fin.append_right, Fin.append_right]
        rfl
    have hDlog : |Dlog - 2 * (cd : ℝ)| ≤ 2 := by
      dsimp only [Dlog]
      rw [hqProduct]
      exact hcertificate.le
    have hcut := selected_scheduled_cutoff_data k hk hL1 hY hYupper
      (tailCellLinearRate_nonneg a CM) hdef0 hdef hlarge hscale hkCell hcount hm
      (by linarith only [hGdata.1]) hcb0 hDlog rfl (by linarith) (by linarith) (by norm_num) htop hcs
    dsimp only at hcut
    have hVmono : Monotone V := hcut.1
    have hVbound := hcut.2.2.2
    have hVuniform := movingFrequencyRate_uniform_bounds (Bs + 1) (BD + 2) 9 ((k : ℝ) ^ 4)
      (m : ℝ) k V (by linarith) (by linarith) (by norm_num) hz (Nat.cast_nonneg _) hVbound
    have hVseparated := hfrequencies V G (fun n hn => (hVbound n hn).1) hGdata.2
    have hproduct : 0 < ((∏ i, q i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => (hqData.prime i).pos)
    have hXwindow := frozen_spectator_window ((∏ i, q i : ℕ) : ℝ) hproduct Y center width
    obtain ⟨_, hΔ, hΔbound, hlu, hWin, _, hV0bound⟩ := henergy hdef htop hcs hlen
    let J := movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD 9 L)
    have hJ := hprotected cb cd hcb hcd lo G Y hYlo hYhi hGlo hGhi
    have hTier := htiers Y J hY hYupper hJ.1
    have hg : g = (fun i => normalizedResidueTransform (tailDensityMask A N (q i))) := by
      funext i
      exact normalizedResidueFamily_eq (tailDensityMask A N) (q i)
    have hDdata := hqData.mono (min_le_left _ _) (le_max_left _ _)
    have hFdata := hqData.mono (min_le_right _ _) (le_max_right _ _)
    have hU (n : ℕ) (hn : n ≤ k) :
        (V n : ℝ) ≤ Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) 9 ((k : ℝ) ^ 4) k * (b + b : ℕ)) ∧
        ((transferFrequencyRange (V n)).card : ℝ) ≤
          Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) 9 ((k : ℝ) ^ 4) k * (b + b : ℕ)) := by
      simpa only [m, hsize] using hVuniform n hn
    have hV0Window : (V 0 : ℝ) ≤ Real.exp (center - width + Real.sqrt (4 * (b + b : ℕ))) := by
      rw [hVzero]
      simpa only [center, width, m, L, hsize'] using hV0bound T
    have hΔbound' : center - width ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) (b + b : ℕ) := by
      simpa only [center, width, hsize'] using hΔbound
    have hWin' : upper - lower ≤ Real.exp (Wwin * (b + b : ℕ)) := by
      simpa only [upper, lower, center, width, Wwin, hsize'] using hWin
    have hdiagonal := hDL A B hA hB N hN b endpoint top a Y G J cb cd (center - width)
      upper X cs hsize hlen hY hYupper hcb0 hkCell hcount hJ.1 hTier.1 hTier.2
      htop hcs hlower hGdata.2 hGnorm q hDdata sl sr fallback Dq
      (scheduledChildBound V) (scheduledPivotCaps G cs) V hVmono
      (fun n hn => (hU n hn).1) (fun n hn => (hU n hn).2) hV0Window hΔ hΔbound' hlu hWin' favorable
    dsimp only at hdiagonal
    have hdiagTransfer : ∀ n < k,
        scheduledCellDiagonal Subtype.val (List.ofFn q) μ (scheduledChildBound V)
          (scheduledPivotCaps G cs) V leaf logCellProfile (fun _ => (G : ℝ))
          (smoothGiantPrimeRange G) (Finset.Ioc ⌊Real.exp ((G : ℝ) - 1)⌋₊ ⌊Real.exp ((G : ℝ) + 1)⌋₊)
          (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
          (fun c => primeSubsetPrior Q (selectedTailCellPrimes A B N Y endpoint D c))
          (primeSubsetPrior Q Qb) top cs n (b + b)
          (normalizedResidueFamily (tailDensityMask A N))
          (normalizedResidueFamily (tailDensityMask A N)) favorable ≤
          Real.exp (-(2 * (scheduledInitialRate + 1) + 3) * (2 : ℝ) ^ n * m) := by
      intro n hn
      simpa only [leaf, hg, μ, cells, lower, upper, m, hsize, scheduledIterationRate,
        Nat.cast_pow, Nat.cast_ofNat] using hdiagonal n hn
    have hmassG : 0 < smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G :=
      (Real.exp_pos _).trans_le hGmass
    have hIter := selected_scheduled_iteration hA hB k hk hQprime (fun _ hp => hp)
      hL1 hY hYupper hkCell hcount hm (by linarith only [hGdata.1]) hcb0 hDlog
      (by linarith) hBD (by norm_num) herror hbudget htop hcs hlower hbulk hbulkLower
      (fun p hp => hN p (hQprime p hp)) b b sl sr fallback q g Dq Finset.univ (𝓕 ψ)
      X lower upper hXwindow.1 logCellProfile logCellProfile_nonneg logCellProfile_zero_outside hmassG
      (List.ofFn q) favorable scheduledInitialRate
      hXwindow.2.le (fun n hn => (hVseparated n hn).1) (fun n hn => (hVseparated n hn).2)
      (by nlinarith only [hGnorm, hL]) hinit hdiagTransfer
    have hFinalAmplitude := hIter k le_rfl
    conv at hFinalAmplitude =>
      lhs
      rw [hsize]
    apply hFL A B hA hB N hN b endpoint top a Y G J cb cd (center - width) upper X cs
      hsize hlen hcb0 hJ.1 hTier.1 hTier.2 htop hcs hlower hGdata.2
      (by nlinarith only [hGnorm, hL]) q hFdata sl sr fallback Dq
      (scheduledChildBound V) (scheduledPivotCaps G cs) V hVmono (hU k le_rfl).1
      (hU k le_rfl).2 hV0Window hΔ hΔbound' hlu hWin' favorable
    simpa only [η, μ, leaf, hg, cells, lower, upper, scheduledIterationRate] using hFinalAmplitude
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf

end Ostmann

end OAI

end
