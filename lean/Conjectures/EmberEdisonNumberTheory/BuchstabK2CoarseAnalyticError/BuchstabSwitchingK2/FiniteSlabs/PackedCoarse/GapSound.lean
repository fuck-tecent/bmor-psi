import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSpec
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Pack ChenRay.Rosser.Packed Finset

private lemma validBinSpecs_prime_g : ∀ {bs : List CoarseBinSpec},
    ValidBinSpecs bs → ∀ b ∈ bs, ∀ p ∈ b.1, p.Prime
  | [], _, _, hb, _, _ => by simp at hb
  | (_, _, _) :: bs, hv, b, hb, p, hp => by
    rcases hv with ⟨hP, _, _, _, hbs⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hP p hp
    · exact validBinSpecs_prime_g hbs b hmem p hp

private lemma binGap_nonneg_of_valid {rest : List CoarseBinSpec}
    (hvalid : ValidBinSpecs rest)
    (hrest3 : ∀ b ∈ rest, ∀ p ∈ b.1, 3 ≤ p) :
    (∀ k, 0 ≤ binGapPlus totientInv rest k) ∧
    (∀ k, (∀ b ∈ rest, b.2.1 ≤ k) → 0 ≤ binGapMinus totientInv rest k) := by
  have hgR : ∀ b ∈ rest, ∀ p ∈ b.1, 0 ≤ totientInv p ∧ totientInv p < 1 := fun b hb p hp =>
    totientInv_prime_bounds (validBinSpecs_prime_g hvalid b hb p hp) (hrest3 b hb p hp)
  exact binRosser_gap_step totientInv_one (fun _ _ h => totientInv_mul h) rest hvalid hgR

private lemma getD_eq_getListIntD : ∀ (l : List ℤ) (k : ℕ), l.getD k 0 = getListIntD l k
  | [], _ => by simp [getListIntD]
  | a :: _, 0 => by simp [getListIntD]
  | _ :: as, k + 1 => by simp only [List.getD_cons_succ, getListIntD]; exact getD_eq_getListIntD as k

private lemma ceilF_real_le (s : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (f k : ℝ) / (2 : ℝ) ^ s ≤ (ceilF s f k : ℝ) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [div_le_iff₀ h2]
  have hnat : f k ≤ ceilF s f k * 2 ^ s := by
    unfold ceilF
    have hp := Nat.two_pow_pos s
    have hdiv := Nat.div_add_mod (f k + (2 ^ s - 1)) (2 ^ s)
    have hmod := Nat.mod_lt (f k + (2 ^ s - 1)) hp
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

private lemma decodeGapSlot_nonneg (W s x k : ℕ) : 0 ≤ decodeGapSlot W s x k := by
  unfold decodeGapSlot
  have hnum : (0 : ℤ) ≤ (slot W x k : ℤ) * SCALE :=
    mul_nonneg (Int.natCast_nonneg _) SCALE_nonneg
  have hden : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos s
  have hle := self_le_ceilDiv_mul ((slot W x k : ℤ) * SCALE) hden
  nlinarith

private lemma decodeGapSlot_ge (W s x k : ℕ) :
    ((slot W x k : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ (decodeGapSlot W s x k : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hden : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos s
  have hcd := le_ceilDiv_real ((slot W x k : ℤ) * SCALE) hden
  unfold decodeGapSlot
  have hcd' := div_le_div_of_nonneg_right hcd hS.le
  have hrew : (((slot W x k : ℤ) * SCALE : ℤ) : ℝ) / (((2 ^ s : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) =
      ((slot W x k : ℕ) : ℝ) / (2 : ℝ) ^ s := by
    push_cast; field_simp [hS.ne', h2.ne']
  exact hrew.symm.le.trans hcd'

theorem runVol_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {Vhead : ℝ} (hVhead_pos : 0 < Vhead)
    (hhead_nn : 0 ≤ g.head.survLo)
    (hhead_surv : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ Vhead)
    (N : ℕ) :
    ∀ (m : ℕ) (vol : ℤ),
      m ≤ g.maxBin → m * g.step ≤ 60000 →
      runVol g m 1 g.head.survLo = some vol →
      0 ≤ vol ∧
      (0 < vol → 0 < g.head.survLo) ∧
      (0 < vol → (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * binSieveVol totientInv (gridBinsSpec g.step m N)) := by
  have hS := SCALE_real_pos
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  have hsplit : ∀ (a j0 : ℕ) (v0 v2 : ℤ),
      runVol g (a + 1) j0 v0 = some v2 →
      ∃ v1 bx, runVol g a j0 v0 = some v1 ∧ g.bins.get (j0 + a) = some bx ∧
        v2 = (v1 * bx.survivalLo) / SCALE := by
    intro a; induction a with
    | zero =>
      intro j0 v0 v2 h
      simp only [runVol, Nat.add_zero] at h ⊢
      cases hget : g.bins.get j0 with
      | none => simp [hget] at h
      | some bx =>
        simp only [hget, Option.some.injEq] at h
        exact ⟨v0, bx, rfl, rfl, h.symm⟩
    | succ a' iha =>
      intro j0 v0 v2 h
      simp only [runVol] at h ⊢
      cases hget : g.bins.get j0 with
      | none => simp [hget] at h
      | some bx =>
        simp only [hget] at h ⊢
        rcases iha (j0 + 1) ((v0 * bx.survivalLo) / SCALE) v2 h with ⟨v1, bx', hr1, hgb, hveq⟩
        exact ⟨v1, bx', hr1, by simpa [Nat.add_assoc, Nat.add_comm 1] using hgb, hveq⟩
  intro m; induction m with
  | zero =>
    intro vol _ _ hrun
    simp only [runVol, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hhead_nn, fun h => h, fun _ => by simpa [gridBinsSpec, binSieveVol] using hhead_surv⟩
  | succ k ih =>
    intro vol hk_le hk60 hrun
    rcases hsplit k 1 g.head.survLo vol hrun with ⟨vol0, bx, hrun0, hget, hvol_eq⟩
    rw [show 1 + k = k + 1 by omega] at hget
    have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hk_le hk60 hget
    have hbx_nn : 0 ≤ bx.survivalLo := hbin.2.2.1
    have hih := ih vol0 (by omega) (by nlinarith) hrun0
    have hv0_nn : 0 ≤ vol0 := hih.1
    have hvol_nn : 0 ≤ vol := by
      rw [hvol_eq]; exact Int.ediv_nonneg (mul_nonneg hv0_nn hbx_nn) SCALE_nonneg
    have hvol_signs : 0 < vol → 0 < vol0 ∧ 0 < bx.survivalLo := by
      intro hvp
      have hmul_pos : 0 < vol0 * bx.survivalLo := by
        have hvR : (0 : ℝ) < (vol : ℝ) := by exact_mod_cast hvp
        rw [hvol_eq] at hvR
        have hed : (((vol0 * bx.survivalLo) / SCALE : ℤ) : ℝ) ≤ ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) := by
          have h1 : ((vol0 * bx.survivalLo) / SCALE) * SCALE ≤ vol0 * bx.survivalLo :=
            Int.ediv_mul_le (vol0 * bx.survivalLo) (by decide : (SCALE : ℤ) ≠ 0)
          exact (le_div_iff₀ hS).mpr (by exact_mod_cast h1)
        have hmR : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hvR hed
        have : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) := (div_pos_iff_of_pos_right hS).mp hmR
        exact_mod_cast this
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨hvol_nn, fun hvp => hih.2.1 (hvol_signs hvp).1, fun hvp => ?_⟩
    obtain ⟨hv0_pos, hbx_pos⟩ := hvol_signs hvp
    have hsurv_le_P : (bx.survivalLo : ℝ) / (SCALE : ℝ) ≤
        ∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p) := by
      have hsub : gridBinPrimes g.step (k + 1) N ⊆
          binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step) :=
        Finset.filter_subset _ _
      have hfull_eq : ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
          (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
          ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
          (1 - totientInv p) :=
        Finset.prod_congr rfl fun p hp => by
          have hpr : p.Prime := by simp only [binPrimes, Finset.mem_filter] at hp; exact hp.2.1
          rw [totientInv_prime hpr]
      have hmono := prod_one_sub_mono hsub (fun p hp => by
        simp only [binPrimes, Finset.mem_filter] at hp
        have hb := totientInv_prime_bounds hp.2.1 hp.2.2
        exact ⟨hb.1, hb.2.le⟩)
      exact (hbin.2.2.2.2.2.2.2.2.1.trans hfull_eq.le).trans hmono
    have hed : (((vol0 * bx.survivalLo) / SCALE : ℤ) : ℝ) / (SCALE : ℝ) ≤
        ((vol0 : ℝ) / (SCALE : ℝ)) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by
      have h1 : ((vol0 * bx.survivalLo) / SCALE) * SCALE ≤ vol0 * bx.survivalLo :=
        Int.ediv_mul_le (vol0 * bx.survivalLo) (by decide : (SCALE : ℤ) ≠ 0)
      have h2 : (((vol0 * bx.survivalLo) / SCALE : ℤ) : ℝ) ≤ ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) :=
        (le_div_iff₀ hS).mpr (by exact_mod_cast h1)
      have h3 := div_le_div_of_nonneg_right h2 hS.le
      have hrew : ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
          ((vol0 : ℝ) / (SCALE : ℝ)) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
      exact h3.trans hrew.le
    have hvol_step : (vol : ℝ) / (SCALE : ℝ) ≤
        (Vhead * binSieveVol totientInv (gridBinsSpec g.step k N)) *
        (∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) := by
      rw [hvol_eq]
      refine hed.trans (mul_le_mul (hih.2.2 hv0_pos) hsurv_le_P
        (div_nonneg (by exact_mod_cast hbx_pos.le) hS.le)
        (mul_nonneg hVhead_pos.le (binSieveVol_pos fun b hb p hp => by
          have hv := gridBinsSpec_valid hstep_ge2 k N
          exact (totientInv_prime_bounds (validBinSpecs_prime_g hv.1 b hb p hp) (hv.2.1 b hb p hp).1).2).le))
    change (vol : ℝ) / (SCALE : ℝ) ≤
      Vhead * ((∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) *
        binSieveVol totientInv (gridBinsSpec g.step k N))
    linarith

def DomG (step s sz N m : ℕ) (yt yf : ℕ → ℕ) : Prop :=
  (∀ k < sz, binGapPlus totientInv (gridBinsSpec step m N) k ≤ (yt k : ℝ) / (2 : ℝ) ^ s) ∧
  (∀ k < sz, (∀ b ∈ gridBinsSpec step m N, b.2.1 ≤ k) →
    binGapMinus totientInv (gridBinsSpec step m N) k ≤ (yf k : ℝ) / (2 : ℝ) ^ s)

theorem outG_sound {sz s cost ma0 : ℕ} {P : Finset ℕ} {rest : List CoarseBinSpec}
    {bp : BinG} {yt yf : ℕ → ℕ}
    (hvalid : ValidBinSpecs ((P, cost, ma0) :: rest))
    (hP3 : ∀ p ∈ P, 3 ≤ p)
    (hrest3 : ∀ b ∈ rest, ∀ p ∈ b.1, 3 ≤ p)
    (hIP : (2 : ℝ) ^ s / (∏ p ∈ P, (1 - totientInv p)) ≤ (bp.IP : ℝ))
    (h1gap : ∀ k < sz, binGapPlus totientInv rest k ≤ (yt k : ℝ) / (2 : ℝ) ^ s)
    (h2gap : ∀ k < sz, (∀ b ∈ rest, b.2.1 ≤ k) →
      binGapMinus totientInv rest k ≤ (yf k : ℝ) / (2 : ℝ) ^ s)
    (hE_le : ∀ r, 1 ≤ r → r ≤ min (ma0 + 2) ((sz - 1) / cost + 1) →
      coarseElemSymm r totientInv P ≤ (bp.E.getD (r - 1) 0 : ℝ) / (2 : ℝ) ^ s) :
    (∀ k < sz, binGapPlus totientInv ((P, cost, ma0) :: rest) k ≤
      (outG sz s 0 cost ma0 bp yt yf k : ℝ) / (2 : ℝ) ^ s) ∧
    (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
      binGapMinus totientInv ((P, cost, ma0) :: rest) k ≤
      (outG sz s 1 cost ma0 bp yt yf k : ℝ) / (2 : ℝ) ^ s) := by
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rcases hvalid with ⟨hP_prime, hcost_pos, hma0_even, hrest_lt, hrest_valid⟩
  have hgP : ∀ p ∈ P, 0 ≤ totientInv p ∧ totientInv p < 1 := fun p hp =>
    totientInv_prime_bounds (hP_prime p hp) (hP3 p hp)
  have hgR : ∀ b ∈ rest, ∀ p ∈ b.1, 0 ≤ totientInv p ∧ totientInv p < 1 := fun b hb p hp =>
    totientInv_prime_bounds (validBinSpecs_prime_g hrest_valid b hb p hp) (hrest3 b hb p hp)
  have hVP_pos : 0 < ∏ p ∈ P, (1 - totientInv p) :=
    Finset.prod_pos fun p hp => sub_pos.mpr (hgP p hp).2
  have hVR_pos : 0 < binSieveVol totientInv rest := binSieveVol_pos fun b hb p hp => (hgR b hb p hp).2
  have hrest_nn := binGap_nonneg_of_valid hrest_valid hrest3
  have hsum_eq : ∀ (side : Bool) (k : ℕ),
      binRosserDivisorSum totientInv side k ((P, cost, ma0) :: rest) =
      ∑ r ∈ Finset.range (maxAccAt side k cost ma0 + 1),
        (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
    intro side k
    conv_lhs => unfold binRosserDivisorSum
    refine Finset.sum_congr rfl fun r _ => ?_
    have hin : (∑ T ∈ P.powersetCard r,
        binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
          (if r % 2 == 1 then !side else side) (k - r * cost) rest) =
        coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
      unfold coarseElemSymm; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTP : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
      have hcop_T : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := fun b' hb' q hq => by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
        exact (Nat.coprime_primes (hP_prime p (hTP hp)) (validBinSpecs_prime_g hrest_valid b' hb' q hq)).mpr hne
      have hg_prod : totientInv (∏ p ∈ T, p) = ∏ p ∈ T, totientInv p := by
        clear hT hcop_T
        induction T using Finset.induction_on with
        | empty => simpa using totientInv_one
        | @insert a s ha ihT =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haP := hP_prime a (hTP (Finset.mem_insert_self a s))
          have hca : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes haP (hP_prime p (hTP (Finset.mem_insert_of_mem hp)))).mpr (fun heq => ha (heq ▸ hp))
          rw [totientInv_mul hca, ihT (fun p hp => hTP (Finset.mem_insert_of_mem hp))]
      rw [binRosserDivisorSum_mult_mul totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid _ _ hcop_T, hg_prod]
    rw [hin]; ring
  have hdiv_step : ∀ (side k : ℕ) (x : ℝ),
      x ≤ (numGS sz s side cost ma0 bp.E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) →
      x / (∏ p ∈ P, (1 - totientInv p)) ≤ (outG sz s side cost ma0 bp yt yf k : ℝ) / (2 : ℝ) ^ s := by
    intro side k x hx
    have hnum_ge : (numGS sz s side cost ma0 bp.E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) ≤
        (ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s := by
      have h1 := ceilF_real_le s (numGS sz s side cost ma0 bp.E yt yf) k
      have h2 := div_le_div_of_nonneg_right h1 h2s.le
      rwa [div_div] at h2
    have hmul_le : x / (∏ p ∈ P, (1 - totientInv p)) ≤
        ((bp.IP * ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have hce_nn : (0 : ℝ) ≤ (ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s := by positivity
      have h1 : x / (∏ p ∈ P, (1 - totientInv p)) ≤
          ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) / (∏ p ∈ P, (1 - totientInv p)) :=
        div_le_div_of_nonneg_right (hx.trans hnum_ge) hVP_pos.le
      have hIP' : (1 : ℝ) / (∏ p ∈ P, (1 - totientInv p)) ≤ (bp.IP : ℝ) / (2 : ℝ) ^ s := by
        rw [le_div_iff₀ h2s]
        simpa [one_div, mul_comm, div_eq_mul_inv] using hIP
      have h2 : ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) *
          (1 / (∏ p ∈ P, (1 - totientInv p))) ≤
          ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) *
          ((bp.IP : ℝ) / (2 : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hIP' hce_nn
      have hrew1 : ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) / (∏ p ∈ P, (1 - totientInv p)) =
          ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) * (1 / (∏ p ∈ P, (1 - totientInv p))) := by
        ring
      have hrew2 : ((ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℝ) / (2 : ℝ) ^ s) * ((bp.IP : ℝ) / (2 : ℝ) ^ s) =
          ((bp.IP * ceilF s (numGS sz s side cost ma0 bp.E yt yf) k : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
        push_cast; ring
      exact h1.trans (hrew1.le.trans (h2.trans hrew2.le))
    have houter := div_le_div_of_nonneg_right
      (ceilF_real_le s (fun j => bp.IP * ceilF s (numGS sz s side cost ma0 bp.E yt yf) j) k) h2s.le
    rw [div_div] at houter
    exact hmul_le.trans houter
  refine ⟨?_, ?_⟩
  ·
    intro k hk
    set M := maxAccAt false k cost ma0
    have hM_even : Even M := maxAccAt_even_false k cost ma0
    have hM_le : M ≤ ma0 := maxAccAt_le_false k cost ma0
    have hM1_lim : M + 1 ≤ min (ma0 + 2) ((sz - 1) / cost + 1) := by
      refine le_min (by omega) ?_
      by_cases hM0 : M = 0
      · rw [hM0]; exact Nat.le_add_left 1 _
      · have hmc := ((le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M)).mp le_rfl).2
        have hmc_ge : (M + 1) * cost ≤ minCapCoarse 0 M cost := by
          unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
          rcases hM_even with ⟨t, ht⟩; have : M + 1 ≤ 2 * ((M - 1) / 2) + 3 := by omega
          nlinarith
        have hle_sz : (M + 1) * cost ≤ sz - 1 := hmc_ge.trans (hmc.trans (by omega))
        have hdiv : M + 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr hle_sz
        omega
    have hid : binGapPlus totientInv ((P, cost, ma0) :: rest) k =
        (((∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) - ∏ p ∈ P, (1 - totientInv p)) +
         ∑ r ∈ Finset.range (M + 1),
           coarseElemSymm r totientInv P *
             (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
              else binGapPlus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) := by
      conv_lhs => unfold binGapPlus
      rw [hsum_eq false k]
      simp only [Bool.not_false]
      change (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then true else false) (k - r * cost) rest -
          (∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) /
          ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) = _
      have hterm_id : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then true else false) (k - r * cost) rest =
          ((-1 : ℝ) ^ r * coarseElemSymm r totientInv P +
            coarseElemSymm r totientInv P *
              (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
               else binGapPlus totientInv rest (k - r * cost))) * binSieveVol totientInv rest := by
        intro r _
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), binGapMinus]
          field_simp [hVR_pos.ne']; ring
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev), binGapPlus]
          field_simp [hVR_pos.ne']; ring
      rw [Finset.sum_congr rfl hterm_id, ← Finset.sum_mul, Finset.sum_add_distrib, ← sub_mul,
        mul_div_mul_right _ _ hVR_pos.ne']
      congr 1; abel
    rw [hid]
    refine hdiv_step 0 k _ ?_
    have hbonf := (bonferroni_elemSymm_bounds M (g := totientInv) (P := P)
      (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).2
    rw [Even.neg_one_pow hM_even, one_mul] at hbonf
    have hM1_bound : coarseElemSymm (M + 1) totientInv P ≤ (bp.E.getD M 0 : ℝ) / (2 : ℝ) ^ s :=
      hE_le (M + 1) (by omega) hM1_lim
    conv_lhs =>
      rhs
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        coarseElemSymm_zero, one_mul, zero_mul, Nat.sub_zero]
    have h0_bound : binGapPlus totientInv rest k ≤ ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have h1 := h1gap k hk
      have hrew : ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = (yt k : ℝ) / (2 : ℝ) ^ s := by
        push_cast; field_simp [h2s.ne']
      rwa [hrew]
    have hsum_le :
        (∑ i ∈ Finset.range M,
          coarseElemSymm (i + 1) totientInv P *
            (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
             else binGapPlus totientInv rest (k - (i + 1) * cost))) +
        coarseElemSymm (M + 1) totientInv P ≤
        ((∑ i ∈ Finset.range bp.E.length, termSG sz s 0 cost ma0 bp.E yt yf i k : ℕ) : ℝ) /
          ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have hsplit_sum :
          (∑ i ∈ Finset.range bp.E.length, termSG sz s 0 cost ma0 bp.E yt yf i k) =
          (∑ i ∈ Finset.range bp.E.length,
            if i < ma0 then
              bp.E.getD i 0 * (if minCapCoarse 0 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 0 i yt yf) k else 0)
            else 0) +
          (∑ i ∈ Finset.range bp.E.length,
            if i % 2 = 0 ∧ i ≤ ma0 then
              bp.E.getD i 0 * 2 ^ s * indSG sz 0 ma0 i cost k
            else 0) := by
        unfold termSG; simp only [↓reduceIte]; rw [Finset.sum_add_distrib]
      rw [hsplit_sum, Nat.cast_add, add_div]
      refine add_le_add ?_ ?_
      · have hpart : (∑ i ∈ Finset.range M,
            coarseElemSymm (i + 1) totientInv P *
              (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
               else binGapPlus totientInv rest (k - (i + 1) * cost))) ≤
            ∑ i ∈ Finset.range M,
              ((if i < ma0 then
                bp.E.getD i 0 * (if minCapCoarse 0 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 0 i yt yf) k else 0)
               else 0 : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiM : i < M := Finset.mem_range.mp hi
          have hcond := (le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ i + 1)).mp (by omega : i + 1 ≤ M)
          have hima : i < ma0 := by omega
          have hsh : (i + 1) * cost ≤ k := by
            have h1 : (i + 1) * cost ≤ minCapCoarse 0 (i + 1) cost := by
              unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
              have : i + 1 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
              nlinarith
            omega
          simp only [hima, hcond.2, ↓reduceIte, shiftF, hsh]
          have he_le := hE_le (i + 1) (by omega) (by omega)
          have he_nn : 0 ≤ coarseElemSymm (i + 1) totientInv P := coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _
          have hgap_le : (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
              else binGapPlus totientInv rest (k - (i + 1) * cost)) ≤
              (srcSG 0 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s := by
            unfold srcSG
            by_cases hodd : (i + 1) % 2 = 1
            · have hi2 : i % 2 = 0 := by omega
              simp only [hodd, hi2, beq_self_eq_true, ↓reduceIte]
              refine h2gap (k - (i + 1) * cost) (by omega) fun b hb => ?_
              have hlt := (hrest_lt b hb).1
              have hmc_ge : (i + 2) * cost ≤ minCapCoarse 0 (i + 1) cost := by
                unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                have : i + 2 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
                nlinarith
              have : (i + 2) * cost = (i + 1) * cost + cost := by ring
              omega
            · have hi2 : i % 2 ≠ 0 := by omega
              simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], hi2, Bool.false_eq_true, ↓reduceIte]
              exact h1gap (k - (i + 1) * cost) (by omega)
          have hgap_nn : 0 ≤ (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
              else binGapPlus totientInv rest (k - (i + 1) * cost)) := by
            by_cases hodd : (i + 1) % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]
              refine hrest_nn.2 (k - (i + 1) * cost) fun b hb => ?_
              have hlt := (hrest_lt b hb).1
              have hmc_ge : (i + 2) * cost ≤ minCapCoarse 0 (i + 1) cost := by
                unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                have : i + 2 ≤ 2 * ((i + 1 - 1) / 2) + 3 := by omega
                nlinarith
              have : (i + 2) * cost = (i + 1) * cost + cost := by ring
              omega
            · simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
              exact hrest_nn.1 _
          have hmul := mul_le_mul he_le hgap_le hgap_nn (he_nn.trans he_le)
          have hrew : ((bp.E.getD i 0 : ℝ) / (2 : ℝ) ^ s) *
              ((srcSG 0 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s) =
              ((bp.E.getD i 0 * srcSG 0 i yt yf (k - (i + 1) * cost) : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
            push_cast; ring
          exact hmul.trans hrew.le
        refine hpart.trans ?_
        rw [Nat.cast_sum, Finset.sum_div]
        by_cases hMlen : M ≤ bp.E.length
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun _ _ _ => by positivity
        · have hzero : ∀ i ∈ Finset.range M, i ∉ Finset.range bp.E.length →
              ((if i < ma0 then
                bp.E.getD i 0 * (if minCapCoarse 0 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 0 i yt yf) k else 0)
               else 0 : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = 0 := by
            intro i _ hnot
            have hge : bp.E.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
            have hgd : bp.E.getD i 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
            rw [hgd]; simp
          rw [← Finset.sum_subset (Finset.range_mono (by omega : bp.E.length ≤ M)) hzero]
      · by_cases hMlen : M < bp.E.length
        · have hmem : M ∈ Finset.range bp.E.length := Finset.mem_range.mpr hMlen
          have hcondM : M % 2 = 0 ∧ M ≤ ma0 := ⟨by rcases hM_even with ⟨t, ht⟩; omega, hM_le⟩
          have hindM : indSG sz 0 ma0 M cost k = 1 := by
            unfold indSG indLoG indHiG
            have hlo : (if M = 0 then 0 else minCapCoarse 0 M cost) ≤ k := by
              by_cases hM0 : M = 0
              · simp [hM0]
              · simp only [hM0, ↓reduceIte]
                exact ((le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M)).mp le_rfl).2
            have hhi : k < (if M = ma0 then sz else min sz ((M + 3) * cost + 1)) := by
              by_cases hMeq : M = ma0
              · simp only [hMeq, ↓reduceIte]; exact hk
              · simp only [hMeq, ↓reduceIte]
                refine lt_min hk ?_
                by_contra hge; push Not at hge
                have hM2_le : M + 2 ≤ ma0 := by
                  rcases hM_even with ⟨t, ht⟩; rcases hma0_even with ⟨u, hu⟩; omega
                have hmc2 : minCapCoarse 0 (M + 2) cost ≤ k := by
                  unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                  rcases hM_even with ⟨t, ht⟩
                  have : 2 * ((M + 2 - 1) / 2) + 3 = M + 3 := by omega
                  rw [this]; exact hge
                have hleM := (le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M + 2)).mpr ⟨hM2_le, hmc2⟩
                omega
            simp only [↓reduceIte, hlo, hhi]
          have hsingle := Finset.single_le_sum (f := fun i =>
            if i % 2 = 0 ∧ i ≤ ma0 then bp.E.getD i 0 * 2 ^ s * indSG sz 0 ma0 i cost k else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simp only [hcondM, and_self, ↓reduceIte, hindM, mul_one] at hsingle
          have hrew : (bp.E.getD M 0 : ℝ) / (2 : ℝ) ^ s =
              ((bp.E.getD M 0 * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
            push_cast; field_simp [h2s.ne']
          exact hM1_bound.trans (hrew.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsingle) (by positivity)))
        · have hge : bp.E.length ≤ M := by omega
          have hgd : bp.E.getD M 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
          rw [hgd, Nat.cast_zero, zero_div] at hM1_bound
          exact hM1_bound.trans (by positivity)
    have hnum_eq : (numGS sz s 0 cost ma0 bp.E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) =
        ((yt k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) +
        ((∑ i ∈ Finset.range bp.E.length, termSG sz s 0 cost ma0 bp.E yt yf i k : ℕ) : ℝ) /
          ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      unfold numGS yselG; simp only [↓reduceIte, Nat.cast_add, add_div]
    linarith
  ·
    intro k hk hk_all
    have hcost_le : cost ≤ k := hk_all (P, cost, ma0) (by simp)
    set M := maxAccAt true k cost ma0
    have hM_odd : Odd M := maxAccAt_odd_true k cost ma0
    have hM_le : M ≤ ma0 + 1 := maxAccAt_le_true k cost ma0
    have hM1_lim : M + 1 ≤ min (ma0 + 2) ((sz - 1) / cost + 1) := by
      refine le_min (by omega) ?_
      by_cases hM1 : M = 1
      · have : 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr (by omega)
        omega
      · have hM1_ge : 1 ≤ M := by rcases hM_odd with ⟨t, ht⟩; omega
        have hmc := ((le_maxAccAt_true_iff hma0_even hcost_le hM1_ge).mp le_rfl).2
        have hmc_ge : (M + 1) * cost ≤ minCapCoarse 1 M cost := by
          unfold minCapCoarse
          simp only [show (1 == 0) = false by decide, beq_false_of_ne hM1, Bool.false_eq_true, ↓reduceIte]
          rcases hM_odd with ⟨t, ht⟩; have : M + 1 ≤ 2 * ((M - 2) / 2) + 4 := by omega
          nlinarith
        have hle_sz : (M + 1) * cost ≤ sz - 1 := hmc_ge.trans (hmc.trans (by omega))
        have hdiv : M + 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr hle_sz
        omega
    have hid : binGapMinus totientInv ((P, cost, ma0) :: rest) k =
        ((∏ p ∈ P, (1 - totientInv p) - ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) +
         ∑ r ∈ Finset.range (M + 1),
           coarseElemSymm r totientInv P *
             (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
              else binGapMinus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) := by
      unfold binGapMinus
      rw [hsum_eq true k]
      simp only [Bool.not_true]
      change ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest -
          ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then false else true) (k - r * cost) rest) /
          ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) = _
      have hterm_id : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then false else true) (k - r * cost) rest =
          ((-1 : ℝ) ^ r * coarseElemSymm r totientInv P -
            coarseElemSymm r totientInv P *
              (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
               else binGapMinus totientInv rest (k - r * cost))) * binSieveVol totientInv rest := by
        intro r _
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), binGapPlus]
          field_simp [hVR_pos.ne']; ring
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev), binGapMinus]
          field_simp [hVR_pos.ne']; ring
      rw [Finset.sum_congr rfl hterm_id, ← Finset.sum_mul, Finset.sum_sub_distrib, ← sub_mul,
        mul_div_mul_right _ _ hVR_pos.ne']
      congr 1; abel
    rw [hid]
    refine hdiv_step 1 k _ ?_
    have hbonf := (bonferroni_elemSymm_bounds M (g := totientInv) (P := P)
      (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).2
    rw [Odd.neg_one_pow hM_odd] at hbonf
    have hM1_bound : coarseElemSymm (M + 1) totientInv P ≤ (bp.E.getD M 0 : ℝ) / (2 : ℝ) ^ s :=
      hE_le (M + 1) (by omega) hM1_lim
    conv_lhs =>
      rhs
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        coarseElemSymm_zero, one_mul, zero_mul, Nat.sub_zero]
    have h0_bound : binGapMinus totientInv rest k ≤ ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have h1 := h2gap k hk (fun b hb => hk_all b (List.mem_cons_of_mem _ hb))
      have hrew : ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = (yf k : ℝ) / (2 : ℝ) ^ s := by
        push_cast; field_simp [h2s.ne']
      rwa [hrew]
    have hsum_le :
        (∑ i ∈ Finset.range M,
          coarseElemSymm (i + 1) totientInv P *
            (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
             else binGapMinus totientInv rest (k - (i + 1) * cost))) +
        coarseElemSymm (M + 1) totientInv P ≤
        ((∑ i ∈ Finset.range bp.E.length, termSG sz s 1 cost ma0 bp.E yt yf i k : ℕ) : ℝ) /
          ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      have hsplit_sum :
          (∑ i ∈ Finset.range bp.E.length, termSG sz s 1 cost ma0 bp.E yt yf i k) =
          (∑ i ∈ Finset.range bp.E.length,
            if i < ma0 + 1 then
              bp.E.getD i 0 * (if minCapCoarse 1 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 1 i yt yf) k else 0)
            else 0) +
          (∑ i ∈ Finset.range bp.E.length,
            if i % 2 = 1 ∧ i ≤ ma0 + 1 then
              bp.E.getD i 0 * 2 ^ s * indSG sz 1 ma0 i cost k
            else 0) := by
        unfold termSG; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; rw [Finset.sum_add_distrib]
      rw [hsplit_sum, Nat.cast_add, add_div]
      refine add_le_add ?_ ?_
      · have hpart : (∑ i ∈ Finset.range M,
            coarseElemSymm (i + 1) totientInv P *
              (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
               else binGapMinus totientInv rest (k - (i + 1) * cost))) ≤
            ∑ i ∈ Finset.range M,
              ((if i < ma0 + 1 then
                bp.E.getD i 0 * (if minCapCoarse 1 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 1 i yt yf) k else 0)
               else 0 : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiM : i < M := Finset.mem_range.mp hi
          have hcond := (le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ i + 1)).mp (by omega : i + 1 ≤ M)
          have hima : i < ma0 + 1 := by omega
          have hsh : (i + 1) * cost ≤ k := by
            have h1 : (i + 1) * cost ≤ minCapCoarse 1 (i + 1) cost := by
              unfold minCapCoarse
              by_cases hi0 : i = 0
              · subst hi0; simp
              · simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                  Bool.false_eq_true, ↓reduceIte]
                have : i + 1 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                nlinarith
            omega
          simp only [hima, hcond.2, ↓reduceIte, shiftF, hsh]
          have he_le := hE_le (i + 1) (by omega) (by omega)
          have he_nn : 0 ≤ coarseElemSymm (i + 1) totientInv P := coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _
          have hgap_le : (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
              else binGapMinus totientInv rest (k - (i + 1) * cost)) ≤
              (srcSG 1 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s := by
            unfold srcSG
            by_cases hodd : (i + 1) % 2 = 1
            · have hi2 : i % 2 = 0 := by omega
              simp only [hodd, hi2, beq_self_eq_true, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
              exact h1gap (k - (i + 1) * cost) (by omega)
            · have hi2 : i % 2 ≠ 0 := by omega
              have hi0 : i ≠ 0 := by omega
              simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], hi2, show (1 : ℕ) ≠ 0 by omega,
                Bool.false_eq_true, ↓reduceIte]
              refine h2gap (k - (i + 1) * cost) (by omega) fun b hb => ?_
              have hlt := (hrest_lt b hb).1
              have hmc_ge : (i + 2) * cost ≤ minCapCoarse 1 (i + 1) cost := by
                unfold minCapCoarse
                simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                  Bool.false_eq_true, ↓reduceIte]
                have : i + 2 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                nlinarith
              have : (i + 2) * cost = (i + 1) * cost + cost := by ring
              omega
          have hgap_nn : 0 ≤ (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
              else binGapMinus totientInv rest (k - (i + 1) * cost)) := by
            by_cases hodd : (i + 1) % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]
              exact hrest_nn.1 _
            · have hi0 : i ≠ 0 := by omega
              simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
              refine hrest_nn.2 (k - (i + 1) * cost) fun b hb => ?_
              have hlt := (hrest_lt b hb).1
              have hmc_ge : (i + 2) * cost ≤ minCapCoarse 1 (i + 1) cost := by
                unfold minCapCoarse
                simp only [show (1 == 0) = false by decide, show (i + 1 == 1) = false by simp [hi0],
                  Bool.false_eq_true, ↓reduceIte]
                have : i + 2 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                nlinarith
              have : (i + 2) * cost = (i + 1) * cost + cost := by ring
              omega
          have hmul := mul_le_mul he_le hgap_le hgap_nn (he_nn.trans he_le)
          have hrew : ((bp.E.getD i 0 : ℝ) / (2 : ℝ) ^ s) *
              ((srcSG 1 i yt yf (k - (i + 1) * cost) : ℝ) / (2 : ℝ) ^ s) =
              ((bp.E.getD i 0 * srcSG 1 i yt yf (k - (i + 1) * cost) : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
            push_cast; ring
          exact hmul.trans hrew.le
        refine hpart.trans ?_
        rw [Nat.cast_sum, Finset.sum_div]
        by_cases hMlen : M ≤ bp.E.length
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun _ _ _ => by positivity
        · have hzero : ∀ i ∈ Finset.range M, i ∉ Finset.range bp.E.length →
              ((if i < ma0 + 1 then
                bp.E.getD i 0 * (if minCapCoarse 1 (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG 1 i yt yf) k else 0)
               else 0 : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) = 0 := by
            intro i _ hnot
            have hge : bp.E.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
            have hgd : bp.E.getD i 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
            rw [hgd]; simp
          rw [← Finset.sum_subset (Finset.range_mono (by omega : bp.E.length ≤ M)) hzero]
      · by_cases hMlen : M < bp.E.length
        · have hmem : M ∈ Finset.range bp.E.length := Finset.mem_range.mpr hMlen
          have hcondM : M % 2 = 1 ∧ M ≤ ma0 + 1 := ⟨by rcases hM_odd with ⟨t, ht⟩; omega, hM_le⟩
          have hindM : indSG sz 1 ma0 M cost k = 1 := by
            unfold indSG indLoG indHiG
            have hMne0 : M ≠ 0 := by rcases hM_odd with ⟨t, ht⟩; omega
            have hlo : (if M = 0 then 0 else minCapCoarse 1 M cost) ≤ k := by
              simp only [hMne0, ↓reduceIte]
              exact ((le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ M)).mp le_rfl).2
            have hhi : k < (if M = ma0 + 1 then sz else min sz ((M + 3) * cost + 1)) := by
              by_cases hMeq : M = ma0 + 1
              · simp only [hMeq, ↓reduceIte]; exact hk
              · simp only [hMeq, ↓reduceIte]
                refine lt_min hk ?_
                by_contra hge; push Not at hge
                have hM2_le : M + 2 ≤ ma0 + 1 := by
                  rcases hM_odd with ⟨t, ht⟩; rcases hma0_even with ⟨u, hu⟩; omega
                have hmc2 : minCapCoarse 1 (M + 2) cost ≤ k := by
                  unfold minCapCoarse
                  simp only [show (1 == 0) = false by decide, show (M + 2 == 1) = false by simp,
                    Bool.false_eq_true, ↓reduceIte]
                  rcases hM_odd with ⟨t, ht⟩
                  have : 2 * ((M + 2 - 2) / 2) + 4 = M + 3 := by omega
                  rw [this]; exact hge
                have hleM := (le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ M + 2)).mpr ⟨hM2_le, hmc2⟩
                omega
            simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hlo, hhi]
          have hsingle := Finset.single_le_sum (f := fun i =>
            if i % 2 = 1 ∧ i ≤ ma0 + 1 then bp.E.getD i 0 * 2 ^ s * indSG sz 1 ma0 i cost k else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simp only [hcondM, and_self, ↓reduceIte, hindM, mul_one] at hsingle
          have hrew : (bp.E.getD M 0 : ℝ) / (2 : ℝ) ^ s =
              ((bp.E.getD M 0 * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
            push_cast; field_simp [h2s.ne']
          exact hM1_bound.trans (hrew.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsingle) (by positivity)))
        · have hge : bp.E.length ≤ M := by omega
          have hgd : bp.E.getD M 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
          rw [hgd, Nat.cast_zero, zero_div] at hM1_bound
          exact hM1_bound.trans (by positivity)
    have hnum_eq : (numGS sz s 1 cost ma0 bp.E yt yf k : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) =
        ((yf k * 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) +
        ((∑ i ∈ Finset.range bp.E.length, termSG sz s 1 cost ma0 bp.E yt yf i k : ℕ) : ℝ) /
          ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      unfold numGS yselG; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.cast_add, add_div]
    linarith

theorem runG_dom
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {W sz s b : ℕ} (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W) (N : ℕ) :
    ∀ (m : ℕ) (B : List BinG) (yt yf : ℕ → ℕ) (Y : ℕ × ℕ),
      m + B.length ≤ g.maxBin → (m + B.length) * g.step ≤ 60000 →
      (∀ k < sz, yt k < 2 ^ b ∧ yf k < 2 ^ b) →
      DomG g.step s sz N m yt yf →
      binsOKG primes g sz s (m + 1) B = true →
      runG W sz s b (m + 1) B (pk W (tab yt sz), pk W (tab yf sz)) = some Y →
      ∃ yt' yf',
        Y = (pk W (tab yt' sz), pk W (tab yf' sz)) ∧
        (∀ k < sz, yt' k < 2 ^ b ∧ yf' k < 2 ^ b) ∧
        DomG g.step s sz N (m + B.length) yt' yf' := by
  have hS := SCALE_real_pos
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m B; induction B generalizing m with
  | nil =>
    intro yt yf Y _ _ hy hdom _ hrun
    simp only [runG, Option.some.injEq] at hrun
    exact ⟨yt, yf, hrun.symm, hy, by simpa using hdom⟩
  | cons bp bs ih =>
    intro yt yf Y hm_le hm60 hy hdom hbins hrun
    simp only [binsOKG, Bool.and_eq_true] at hbins
    obtain ⟨hbp_ok, hbs_ok⟩ := hbins
    simp only [runG] at hrun
    cases hchk : okG W s b bp &&
        fitsB W sz b (stepG W sz s (m + 1) (maxAcc0ForBin (m + 1)) bp (pk W (tab yt sz), pk W (tab yf sz))).1 &&
        fitsB W sz b (stepG W sz s (m + 1) (maxAcc0ForBin (m + 1)) bp (pk W (tab yt sz), pk W (tab yf sz))).2 with
    | false => simp [hchk] at hrun
    | true =>
      simp only [hchk, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hok, hfit1⟩, hfit2⟩ := hchk
      obtain ⟨hstep_eq, hout_lt⟩ := stepG_spec W sz s b (m + 1) (maxAcc0ForBin (m + 1))
        hW hsW hbW bp hok yt yf hy
      rw [hstep_eq] at hfit1 hfit2 hrun
      have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
      have hy' : ∀ k < sz, outG sz s 0 (m + 1) (maxAcc0ForBin (m + 1)) bp yt yf k < 2 ^ b ∧
          outG sz s 1 (m + 1) (maxAcc0ForBin (m + 1)) bp yt yf k < 2 ^ b := by
        intro k hk
        exact ⟨fitsB_spec W sz b hW hbW _ (hout_lt 0) hfit1 k hk,
          fitsB_spec W sz b hW hbW _ (hout_lt 1) hfit2 k hk⟩

      unfold binOKG at hbp_ok
      cases hget : g.bins.get (m + 1) with
      | none => simp [hget] at hbp_ok
      | some bx =>
        simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range, bleInt_eq] at hbp_ok
        obtain ⟨⟨hlen, hall_e⟩, hIP_int⟩ := hbp_ok
        have hm1_le : m + 1 ≤ g.maxBin := by simp [List.length_cons] at hm_le; omega
        have hm1_60 : (m + 1) * g.step ≤ 60000 := by
          have : m + 1 ≤ m + (bp :: bs).length := by simp
          exact (Nat.mul_le_mul_right g.step this).trans hm60
        have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hm1_le hm1_60 hget
        have hgs := gridBinsSpec_valid hstep_ge2 (m + 1) N
        have hP3 : ∀ p ∈ gridBinPrimes g.step (m + 1) N, 3 ≤ p := fun p hp =>
          (hgs.2.1 (gridBinPrimes g.step (m + 1) N, m + 1, maxAcc0ForBin (m + 1)) (by simp [gridBinsSpec]) p hp).1
        have hrest3 : ∀ b' ∈ gridBinsSpec g.step m N, ∀ p ∈ b'.1, 3 ≤ p := fun b' hb' p hp =>
          (hgs.2.1 b' (List.mem_cons_of_mem _ hb') p hp).1
        have hsurv_le_P : (bx.survivalLo : ℝ) / (SCALE : ℝ) ≤
            ∏ p ∈ gridBinPrimes g.step (m + 1) N, (1 - totientInv p) := by
          have hsub : gridBinPrimes g.step (m + 1) N ⊆
              binPrimes (if m + 1 == 1 then gridHeadCutoff g.step else m * g.step) ((m + 1) * g.step) :=
            Finset.filter_subset _ _
          have hfull_eq : ∏ p ∈ binPrimes (if m + 1 == 1 then gridHeadCutoff g.step else m * g.step) ((m + 1) * g.step),
              (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
              ∏ p ∈ binPrimes (if m + 1 == 1 then gridHeadCutoff g.step else m * g.step) ((m + 1) * g.step),
              (1 - totientInv p) :=
            Finset.prod_congr rfl fun p hp => by
              have hpr : p.Prime := by simp only [binPrimes, Finset.mem_filter] at hp; exact hp.2.1
              rw [totientInv_prime hpr]
          have hmono := prod_one_sub_mono hsub (fun p hp => by
            simp only [binPrimes, Finset.mem_filter] at hp
            have hb := totientInv_prime_bounds hp.2.1 hp.2.2
            exact ⟨hb.1, hb.2.le⟩)
          exact (hbin.2.2.2.2.2.2.2.2.1.trans hfull_eq.le).trans hmono
        have hIP_pos : (0 : ℝ) < (bx.survivalLo : ℝ) := by
          have h1 : ((SCALE * ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((bp.IP : ℤ) * bx.survivalLo : ℤ) : ℝ) := by
            exact_mod_cast hIP_int
          push_cast at h1
          have hpos : (0 : ℝ) < (SCALE : ℝ) * (2 : ℝ) ^ s := mul_pos hS h2s
          have hnn : (0 : ℝ) ≤ (bp.IP : ℝ) := Nat.cast_nonneg _
          have hbx_nn : (0 : ℝ) ≤ (bx.survivalLo : ℝ) := by exact_mod_cast hbin.2.2.1
          nlinarith
        have hIP_real : (2 : ℝ) ^ s / (∏ p ∈ gridBinPrimes g.step (m + 1) N, (1 - totientInv p)) ≤ (bp.IP : ℝ) := by
          have hVP_pos : 0 < ∏ p ∈ gridBinPrimes g.step (m + 1) N, (1 - totientInv p) :=
            Finset.prod_pos fun p hp =>
              sub_pos.mpr (totientInv_prime_bounds
                (validBinSpecs_prime_g hgs.1 (gridBinPrimes g.step (m + 1) N, m + 1, maxAcc0ForBin (m + 1))
                  (by simp [gridBinsSpec]) p hp) (hP3 p hp)).2
          rw [div_le_iff₀ hVP_pos]
          have h1 : (SCALE : ℝ) * (2 : ℝ) ^ s ≤ (bp.IP : ℝ) * (bx.survivalLo : ℝ) := by
            have hc : ((SCALE * ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((bp.IP : ℤ) * bx.survivalLo : ℤ) : ℝ) := by
              exact_mod_cast hIP_int
            simpa using hc
          have h2 : (2 : ℝ) ^ s ≤ (bp.IP : ℝ) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by
            have := div_le_div_of_nonneg_right h1 hS.le
            have hrew1 : (SCALE : ℝ) * (2 : ℝ) ^ s / (SCALE : ℝ) = (2 : ℝ) ^ s := by field_simp [hS.ne']
            have hrew2 : (bp.IP : ℝ) * (bx.survivalLo : ℝ) / (SCALE : ℝ) = (bp.IP : ℝ) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by ring
            linarith
          exact h2.trans (mul_le_mul_of_nonneg_left hsurv_le_P (Nat.cast_nonneg _))
        set lim := if Nat.ble (maxAcc0ForBin (m + 1) + 2) ((sz - 1) / (m + 1) + 1)
          then maxAcc0ForBin (m + 1) + 2 else (sz - 1) / (m + 1) + 1
        have hel := hbin.2.2.2.2.2.2.2.2.2.2 lim (gridBinPrimes g.step (m + 1) N) (Finset.filter_subset _ _)
        have hE_le : ∀ r, 1 ≤ r → r ≤ min (maxAcc0ForBin (m + 1) + 2) ((sz - 1) / (m + 1) + 1) →
            coarseElemSymm r totientInv (gridBinPrimes g.step (m + 1) N) ≤
              (bp.E.getD (r - 1) 0 : ℝ) / (2 : ℝ) ^ s := by
          intro r hr1 hrm
          have hr_lim : r ≤ lim := by
            dsimp [lim]; split_ifs with hc
            · exact hrm.trans (min_le_left _ _)
            · exact hrm.trans (min_le_right _ _)
          have he1 := hel.2 r hr_lim
          set cs := (elem10 primes bx lim).drop 1
          have hget_cs : getListIntD cs (r - 1) = getListIntD (elem10 primes bx lim) r := by
            dsimp [cs]; rw [getListIntD_drop, show 1 + (r - 1) = r by omega]
          have hcs_ge : cs.getD (r - 1) 0 = getListIntD cs (r - 1) := getD_eq_getListIntD cs (r - 1)
          by_cases hlt : r - 1 < cs.length
          · have hbe := hall_e (r - 1) hlt
            have hbeR : ((cs.getD (r - 1) 0 : ℤ) : ℝ) * (2 : ℝ) ^ s ≤ (bp.E.getD (r - 1) 0 : ℝ) * (SCALE : ℝ) := by
              have hc : ((cs.getD (r - 1) 0 * ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) ≤
                  (((bp.E.getD (r - 1) 0 : ℤ) * SCALE : ℤ) : ℝ) := by exact_mod_cast hbe
              simpa using hc
            have hdiv : ((cs.getD (r - 1) 0 : ℤ) : ℝ) / (SCALE : ℝ) ≤ (bp.E.getD (r - 1) 0 : ℝ) / (2 : ℝ) ^ s := by
              rw [div_le_div_iff₀ hS h2s]; exact hbeR
            rw [hcs_ge, hget_cs] at hdiv
            exact he1.trans hdiv
          · have hzero : getListIntD cs (r - 1) = 0 := getListIntD_eq_zero_of_ge (by omega)
            rw [hget_cs] at hzero
            rw [hzero, Int.cast_zero, zero_div] at he1
            exact he1.trans (by positivity)
        have hdom' : DomG g.step s sz N (m + 1)
            (outG sz s 0 (m + 1) (maxAcc0ForBin (m + 1)) bp yt yf)
            (outG sz s 1 (m + 1) (maxAcc0ForBin (m + 1)) bp yt yf) :=
          outG_sound hgs.1 hP3 hrest3 hIP_real hdom.1 hdom.2 hE_le
        have hrec := ih (m + 1) _ _ Y
          (by simp [List.length_cons] at hm_le ⊢; omega)
          (by rw [show m + 1 + bs.length = m + (bp :: bs).length by simp; omega]; exact hm60)
          hy' hdom' hbs_ok hrun
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

theorem gapSnapValid_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {W sz s m : ℕ} (hW : 1 ≤ W) (hsW : s ≤ W)
    {Vhead : ℝ} (hVhead_pos : 0 < Vhead)
    (hhead_nn : 0 ≤ g.head.survLo)
    (hhead_surv : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ Vhead)
    (N : ℕ) {vol : ℤ} {Y0 Y1 : ℕ}
    (hm_le : m ≤ g.maxBin) (hm60 : m * g.step ≤ 60000)
    (hsnap : GapSnapValid primes g sz W s m (vol, Y0, Y1)) :
    0 ≤ vol ∧
    (0 < vol → 0 < g.head.survLo) ∧
    (0 < vol →
      (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * binSieveVol totientInv (gridBinsSpec g.step m N)) ∧
    (∀ k, 0 ≤ decodeGapSlot W s Y0 k) ∧
    (∀ k, 0 ≤ decodeGapSlot W s Y1 k) ∧
    (∀ k < sz, binGapPlus totientInv (gridBinsSpec g.step m N) k ≤ (decodeGapSlot W s Y0 k : ℝ) / (SCALE : ℝ)) ∧
    (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
      binGapMinus totientInv (gridBinsSpec g.step m N) k ≤ (decodeGapSlot W s Y1 k : ℝ) / (SCALE : ℝ)) := by
  rcases hsnap with ⟨b, B, hbW, hBlen, hB_ok, hvol_run, hG_run⟩
  have hvol := runVol_sound hGRH hprimes hg hVhead_pos hhead_nn hhead_surv N m vol hm_le hm60 hvol_run
  have hzero_pk : (0, 0) = (pk W (tab (fun _ => 0) sz), pk W (tab (fun _ => 0) sz)) := by
    rw [pk_tab_zero]
  have hdom0 : DomG g.step s sz N 0 (fun _ => 0) (fun _ => 0) :=
    ⟨fun k _ => by simp [gridBinsSpec, binGapPlus, binRosserDivisorSum, binSieveVol, totientInv_one],
     fun k _ _ => by simp [gridBinsSpec, binGapMinus, binRosserDivisorSum, binSieveVol, totientInv_one]⟩
  have hy0 : ∀ k < sz, (0 : ℕ) < 2 ^ b ∧ (0 : ℕ) < 2 ^ b := fun _ _ =>
    ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  rw [hzero_pk] at hG_run
  obtain ⟨yt', yf', hYeq, hy', hdom'⟩ := runG_dom hGRH hprimes hg hW hsW hbW N 0 B (fun _ => 0) (fun _ => 0) (Y0, Y1)
    (by omega) (by simpa [hBlen] using hm60) hy0 hdom0 hB_ok hG_run
  simp only [Nat.zero_add, hBlen] at hdom'
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hY0_eq : Y0 = pk W (tab yt' sz) := congrArg Prod.fst hYeq
  have hY1_eq : Y1 = pk W (tab yf' sz) := congrArg Prod.snd hYeq
  refine ⟨hvol.1, hvol.2.1, hvol.2.2,
    fun k => decodeGapSlot_nonneg W s Y0 k,
    fun k => decodeGapSlot_nonneg W s Y1 k, ?_, ?_⟩
  · intro k hk
    have hsl : slot W Y0 k = yt' k := by
      rw [hY0_eq]; exact pk_tab_slot W yt' sz (fun j hj => lt_of_lt_of_le (hy' j hj).1 hbw) k hk
    have h1 := hdom'.1 k hk
    rw [← hsl] at h1
    exact h1.trans (decodeGapSlot_ge W s Y0 k)
  · intro k hk hall
    have hsl : slot W Y1 k = yf' k := by
      rw [hY1_eq]; exact pk_tab_slot W yf' sz (fun j hj => lt_of_lt_of_le (hy' j hj).2 hbw) k hk
    have h1 := hdom'.2 k hk hall
    rw [← hsl] at h1
    exact h1.trans (decodeGapSlot_ge W s Y1 k)

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse
