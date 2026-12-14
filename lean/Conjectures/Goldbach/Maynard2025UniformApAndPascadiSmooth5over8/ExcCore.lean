import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053

/-!
Shared `Y^(2σ)`-weighted exceptional Maass large sieve core for
`Pascadi2025TriplyWellFactorable5over8` (Layers 3 and 4).

Builds directly on `Dyadic2kLitHighModulusGhClosure`'s `R15Spec` and `R15Gram`
infrastructure (`comm_closure = 1`), using only Selberg's `σ ≤ 1/4`
(in fact valid for all `0 ≤ σ ≤ 1/3`).
-/

noncomputable section

namespace PascadiTwf.Exc

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window

/-- Universal positive constant relating `lowHeight (small / Y) J` to `N / (Y * J)`. -/
def shortScaleConst : ℝ := R15Spec.small * Real.exp (-8) / (8 * Real.pi)

theorem shortScaleConst_pos : 0 < shortScaleConst := by
  have hsm := R15Spec.small_pos
  unfold shortScaleConst
  positivity

/-- Scaled Bessel lower bound for `profile 0 d` with `0 < d ≤ small`:
gaining `(small / d) ^ σ` over `R15Spec.exceptional_low`. -/
theorem exceptional_low_scaled {σ d : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / 3)
    (hd : 0 < d) (hds : d ≤ R15Spec.small) :
    exceptionalMinimum * (R15Spec.small / d) ^ σ ≤
      ‖R15Spec.transform (R15Spec.profile 0 d) (exceptionalK σ)‖ := by
  have hsm := R15Spec.small_pos
  have hL_nn : 0 ≤ exceptionalMinimum * (R15Spec.small / d) ^ σ := by
    have := exceptionalMinimum_pos
    positivity
  refine R15Spec.positive_transform hd hL_nn ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun s => ?_
    have hsq : |σ| ≤ 1 := by rw [abs_of_nonneg hσ]; linarith
    have hp : 0 < d * Real.exp s := by positivity
    exact continuousAt_const.mul
      ((R13Mass.realOrderBesselKDerivative_hasDerivAt hsq 0 hp).continuousAt.comp
        (f := fun x => d * Real.exp x) (by fun_prop))
  intro s hs
  have hx : 0 < d * Real.exp s := by positivity
  have hsm_exp_pos : 0 < R15Spec.small * Real.exp s := by positivity
  have hsm_exp_le : R15Spec.small * Real.exp s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hsm.le).trans R15Spec.small_bound
  have hx' : d * Real.exp s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hds (Real.exp_pos s).le).trans hsm_exp_le
  have hcos : 1 / 2 ≤ Real.cos (Real.pi * σ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [mul_le_mul_of_nonneg_left hσ' Real.pi_pos.le])
  have hsqrt : 1 / 2 ≤ Real.sqrt (Real.cos (Real.pi * σ)) := by
    have h := Real.sq_sqrt (by linarith : 0 ≤ Real.cos (Real.pi * σ))
    nlinarith [Real.sqrt_nonneg (Real.cos (Real.pi * σ))]
  have hk := realOrderBesselK_lower_rpow hσ (by linarith) le_rfl hx hx'
  rw [one_mul] at hk
  have hrpow_ge : (R15Spec.small / d) ^ σ ≤ (d * Real.exp s) ^ (-σ) := by
    have heq : (d * Real.exp s) ^ (-σ) =
        (R15Spec.small * Real.exp s) ^ (-σ) * (R15Spec.small / d) ^ σ := by
      have h1 : d * Real.exp s = (R15Spec.small * Real.exp s) / (R15Spec.small / d) := by
        field_simp [hsm.ne', hd.ne']
      rw [h1, Real.div_rpow hsm_exp_pos.le (by positivity),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ R15Spec.small / d), div_inv_eq_mul]
    rw [heq]
    have h1 : (1 : ℝ) ≤ (R15Spec.small * Real.exp s) ^ (-σ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hsm_exp_pos hsm_exp_le (neg_nonpos.mpr hσ)
    have h2 : (1 : ℝ) * (R15Spec.small / d) ^ σ ≤
        (R15Spec.small * Real.exp s) ^ (-σ) * (R15Spec.small / d) ^ σ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hc : Real.exp (-(Real.exp 1)) / 2 * (R15Spec.small / d) ^ σ ≤
      realOrderBesselKDerivative σ 0 (d * Real.exp s) :=
    (mul_le_mul_of_nonneg_left hrpow_ge (by positivity)).trans hk
  unfold exceptionalK exceptionalMinimum
  refine le_trans (le_of_eq ?_) (mul_le_mul hsqrt hc (by positivity) (Real.sqrt_nonneg _))
  ring

/-- `Y^(2σ)`-weighted exceptional Maass spectral large sieve bounded by the
Poincaré-series `L²` cost at height scale `small / Y`. -/
theorem exceptional_weighted_le_cost {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    (∑ i, Y ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        R15Spec.cost N ε (R15Spec.profile 0 (R15Spec.small / Y)) S (fun n => conj (c n)) := by
  have hYpos : 0 < Y := by linarith
  have hsm := R15Spec.small_pos
  have hd : 0 < R15Spec.small / Y := div_pos hsm hYpos
  have hds : R15Spec.small / Y ≤ R15Spec.small := div_le_self hsm.le hY
  have hdiv : R15Spec.small / (R15Spec.small / Y) = Y := by
    field_simp [hsm.ne', hYpos.ne']
  rw [le_inv_mul_iff₀ (pow_pos exceptionalMinimum_pos 2), Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans
    (R15Spec.maass_packet hf he (R15Spec.profile_smooth 0 hd).continuous
      (mul_pos hd (Real.exp_pos _)) (R15Spec.profile_support 0 hd) hS c)
  intro i _
  have hlow := exceptional_low_scaled (hσ i).1 (hσ i).2 hd hds
  rw [hdiv] at hlow
  have hsq : exceptionalMinimum ^ 2 * Y ^ (2 * σ i) ≤
      ‖R15Spec.transform (R15Spec.profile 0 (R15Spec.small / Y)) (exceptionalK (σ i))‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by have := exceptionalMinimum_pos; positivity) hlow 2
    rw [mul_pow, ← Real.rpow_natCast (Y ^ (σ i)) 2, ← Real.rpow_mul hYpos.le] at hpow
    simpa [mul_comm] using hpow
  rw [norm_mul, mul_pow, mul_comm (‖amplitude B S c i‖ ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- `Y^(2σ)`-weighted exceptional Maass large sieve bounded by `positiveCost`
(removing conjugation on `c` and flipping `ε ↦ -ε`). -/
theorem exceptional_weighted_le_positiveCost {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    (∑ i, Y ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        R15Spec.positiveCost N (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  refine (exceptional_weighted_le_cost hf he hσ hY hS c).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := exceptionalMinimum_pos; positivity)
  have hpos := R15Spec.cost_positive N ε 0 hd hS (fun n => conj (c n))
  rw [R15Spec.positive_conj, neg_zero] at hpos
  exact hpos

/-- Helper: `freqBox S J` implies every `n ∈ S` is positive. -/
theorem freqBox_pos {S : Finset ℕ} {J : ℝ} (hJ : freqBox S J) : ∀ n ∈ S, 0 < n := by
  intro n hn
  have h1 : (0 : ℝ) < (n : ℝ) := lt_trans (by linarith [hJ.1]) (hJ.2 n hn).1
  exact_mod_cast h1

/-- `R15Gram.kernel s q u y x` coincides with `R15Gram.mixedKernel s s q u y x`. -/
theorem kernel_eq_mixedKernel (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) :
    R15Gram.kernel s q u y x = R15Gram.mixedKernel s s q u y x := rfl

/-- `R15.costAt` is always nonnegative. -/
theorem costAt_nonneg (s t : ℍ → ℂ) (a b : ℝ) (q : ℕ) [NeZero q] :
    0 ≤ R15.costAt s t a b q := by
  unfold R15.costAt
  refine Finset.sum_nonneg fun u _ => ?_
  refine integral_nonneg fun y => ?_
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg y)) ?_
  exact integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `R15.off` is always nonnegative. -/
theorem off_nonneg (N : ℕ) [NeZero N] (s t : ℍ → ℂ) (a b : ℝ) :
    0 ≤ R15.off N s t a b := by
  unfold R15.off
  exact Finset.sum_nonneg fun q _ => costAt_nonneg s t a b q.val

/-- Positive-cost Gram expansion for `profile 0 d` on a dyadic `freqBox S J`. -/
theorem positiveCost_profile_le_gram (N : ℕ) [NeZero N] {ε : ℤ} (hε : ε ≠ 0)
    {d J : ℝ} (hd : 0 < d) {S : Finset ℕ} (hJ : freqBox S J) (c : ℕ → ℂ) :
    R15Spec.positiveCost N ε (R15Spec.profile 0 d) S c ≤
      17 * coeffSq S c +
        R15.off N (R15Gram.packet ε (R15Spec.profile 0 d) S c)
                  (R15Gram.packet ε (R15Spec.profile 0 d) S c)
                  (lowHeight d J) (highHeight d J) := by
  have hJpos : 0 < J := by linarith [hJ.1]
  have ha : 0 < lowHeight d J := (R15Gram.heights hd hJpos).1
  have hsc := R15Gram.profile_scaled 0 hd hJ
  have hcont := R15Gram.packet_continuous ε (R15Spec.profile_smooth 0 hd).continuous S c
  have hper := (R15Gram.packet_periodic ε (R15Spec.profile 0 d) S c).periodic
  have hsupp := R15Gram.packet_supported ε hsc c
  have hgram := R15Gram.gram_eq (N := N) ha hcont hper hsupp
  have hdiag := R15Gram.profile_diagonal hε 0 hd hJ c
  unfold R15Spec.positiveCost
  rw [hgram]
  have hoff_eq :
      (∑ q ∈ R15Gram.moduli N (lowHeight d J),
        ∑ u : (ZMod q.val)ˣ,
          ∫ y in Set.Icc (lowHeight d J) (highHeight d J),
            (y ^ 2)⁻¹ * ∫ x, R15Gram.kernel (R15Gram.packet ε (R15Spec.profile 0 d) S c) q.val u y x) =
      R15.off N (R15Gram.packet ε (R15Spec.profile 0 d) S c)
                (R15Gram.packet ε (R15Spec.profile 0 d) S c)
                (lowHeight d J) (highHeight d J) := rfl
  rw [hoff_eq]
  exact add_le_add hdiag le_rfl

/-- Master single-level `Y^(2σ)`-weighted exceptional Maass large sieve inequality
via `R15Gram` diagonal + off-diagonal decomposition. -/
theorem exceptional_weighted_le_gram {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} (hε : ε ≠ 0) {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {Y J : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hJ : freqBox S J) (c : ℕ → ℂ) :
    (∑ i, Y ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        (17 * coeffSq S c +
          R15.off N
            (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
            (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
            (lowHeight (R15Spec.small / Y) J)
            (highHeight (R15Spec.small / Y) J)) := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  refine (exceptional_weighted_le_positiveCost hf he hσ hY (freqBox_pos hJ) c).trans ?_
  exact mul_le_mul_of_nonneg_left
    (positiveCost_profile_le_gram N (neg_ne_zero.mpr hε) hd hJ c)
    (by have := exceptionalMinimum_pos; positivity)

/-- When `1 / a < N`, `R15Gram.moduli N a` is empty so the off-diagonal vanishes identically. -/
theorem moduli_empty_of_lt {N : ℕ} [NeZero N] {a : ℝ} (h : 1 / a < (N : ℝ)) :
    R15Gram.moduli N a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  have hle : (q.val : ℝ) ≤ 1 / a := (R15Gram.mem_moduli q).mp hq
  have hNq : N ≤ q.val := Nat.le_of_dvd q.property.1 q.property.2
  have hNqR : (N : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hNq
  linarith

/-- Single-level Deshouillers–Iwaniec exceptional large sieve in the short range
`4π Y J / (small * exp (-8)) < N`: the off-diagonal vanishes completely! -/
theorem exceptional_short_diagonal {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} (hε : ε ≠ 0) {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {Y J : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hJ : freqBox S J)
    (hshort : 1 / lowHeight (R15Spec.small / Y) J < (N : ℝ)) (c : ℕ → ℂ) :
    (∑ i, Y ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      17 * (exceptionalMinimum ^ 2)⁻¹ * coeffSq S c := by
  have hgram := exceptional_weighted_le_gram hε hf he hσ hY hJ c
  have hempty : R15Gram.moduli N (lowHeight (R15Spec.small / Y) J) = ∅ :=
    moduli_empty_of_lt hshort
  have hoff :
      R15.off N
        (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
        (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
        (lowHeight (R15Spec.small / Y) J)
        (highHeight (R15Spec.small / Y) J) = 0 := by
    unfold R15.off
    rw [hempty, Finset.sum_empty]
  rw [hoff, add_zero] at hgram
  linarith

/-- Single-level Deshouillers–Iwaniec short-range bound with explicit weight
`Y = shortScaleConst * N / J` (whenever `shortScaleConst * N / J ≥ 1`). -/
theorem exceptional_single_level_short {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} (hε : ε ≠ 0) {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {J : ℝ} {S : Finset ℕ} (hJ : freqBox S J)
    (hNJ : 1 ≤ shortScaleConst * (N : ℝ) / J) (c : ℕ → ℂ) :
    (∑ i, (shortScaleConst * (N : ℝ) / J) ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      17 * (exceptionalMinimum ^ 2)⁻¹ * coeffSq S c := by
  have hJpos : 0 < J := by linarith [hJ.1]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsm := R15Spec.small_pos
  set Y : ℝ := shortScaleConst * (N : ℝ) / J
  have hshort : 1 / lowHeight (R15Spec.small / Y) J < (N : ℝ) := by
    have heq : 1 / lowHeight (R15Spec.small / Y) J = (N : ℝ) / 2 := by
      unfold lowHeight
      dsimp only [Y, shortScaleConst]
      field_simp [hsm.ne', hJpos.ne', hNpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
      ring
    rw [heq]
    linarith
  exact exceptional_short_diagonal hε hf he hσ hNJ hJ hshort c

/-- Helper: reindexing `R15.off N s t a b` over natural numbers `q ∈ Icc 1 ⌊1/a⌋₊`
with `N ∣ q`. -/
theorem off_eq_sum_Icc (N : ℕ) [NeZero N] (s t : ℍ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    R15.off N s t a b =
      ∑ q ∈ (Finset.Icc 1 ⌊1 / a⌋₊).filter (fun q => N ∣ q),
        if hq : q ≠ 0 then
          haveI : NeZero q := ⟨hq⟩
          R15.costAt s t a b q
        else 0 := by
  unfold R15.off
  refine Finset.sum_nbij'
    (fun q : R13Mass.EisensteinDenominator N => q.val)
    (fun q : ℕ =>
      if h : 0 < q ∧ N ∣ q then ⟨q, h⟩ else ⟨N, NeZero.pos N, dvd_refl N⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hle : (q.val : ℝ) ≤ 1 / a := (R15Gram.mem_moduli q).mp hq
    exact ⟨⟨q.property.1, Nat.le_floor hle⟩, q.property.2⟩
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have hprop : 0 < q ∧ N ∣ q := ⟨hq.1.1, hq.2⟩
    rw [dite_eq_left hprop, R15Gram.mem_moduli]
    exact (Nat.le_floor_iff (by positivity)).mp hq.1.2
  · intro q _
    rw [dite_eq_left q.property]
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [dite_eq_left ⟨hq.1.1, hq.2⟩]
  · intro q _
    have hne : q.val ≠ 0 := q.property.1.ne'
    rw [dite_eq_left hne]

/-- Swapping a level average `∑ N ∈ L, R15.off N s t a b` into a single sum over
`q ∈ Icc 1 ⌊1/a⌋₊` weighted by the divisor multiplicity `|(L.filter (· ∣ q))|`. -/
theorem sum_levels_off_eq (L : Finset ℕ) (hL : ∀ N ∈ L, 0 < N)
    (s t : ℍ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∑ N ∈ L,
      if hN : N ≠ 0 then
        haveI : NeZero N := ⟨hN⟩
        R15.off N s t a b
      else 0) =
    ∑ q ∈ Finset.Icc 1 ⌊1 / a⌋₊,
      ((L.filter (fun N => N ∣ q)).card : ℝ) *
        (if hq : q ≠ 0 then
          haveI : NeZero q := ⟨hq⟩
          R15.costAt s t a b q
        else 0) := by
  let g (q : ℕ) : ℝ :=
    if hq : q ≠ 0 then
      haveI : NeZero q := ⟨hq⟩
      R15.costAt s t a b q
    else 0
  have hrew :
      (∑ N ∈ L,
        if hN : N ≠ 0 then
          haveI : NeZero N := ⟨hN⟩
          R15.off N s t a b
        else 0) =
      ∑ N ∈ L, ∑ q ∈ Finset.Icc 1 ⌊1 / a⌋₊, if N ∣ q then g q else 0 := by
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := (hL N hN).ne'
    rw [dite_eq_left hN0]
    let : NeZero N := ⟨hN0⟩
    rw [off_eq_sum_Icc N s t ha b, Finset.sum_filter]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Level-averaged `Y^(2σ)`-weighted exceptional Maass large sieve master theorem:
for any finite set of levels `L`, bounds the level-averaged exceptional spectral sum
by diagonal `17 |L| ‖c‖₂²` plus a single divisor-weighted sum over `q ≤ 1/a`. -/
theorem exceptional_level_avg_gram (L : Finset ℕ) (hL : ∀ N ∈ L, 0 < N)
    {ε : ℤ} (hε : ε ≠ 0)
    (ι : ℕ → Type) [∀ N, Fintype (ι N)]
    (f : ∀ N, ι N → ℍ → ℂ) (B : ∀ N, ι N → ℕ → ℂ) (σ : ∀ N, ι N → ℝ)
    (hf : ∀ N ∈ L, maassFamily N (f N))
    (he : ∀ N ∈ L, ∀ i, whittakerTable (f N i) ε (B N i) (exceptionalK (σ N i)))
    (hσ : ∀ N ∈ L, ∀ i, 0 ≤ σ N i ∧ σ N i ≤ 1 / 3)
    {Y J : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hJ : freqBox S J) (c : ℕ → ℂ) :
    (∑ N ∈ L, ∑ i, Y ^ (2 * σ N i) * ‖amplitude (B N) S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        (17 * (L.card : ℝ) * coeffSq S c +
          ∑ q ∈ Finset.Icc 1 ⌊1 / lowHeight (R15Spec.small / Y) J⌋₊,
            ((L.filter (fun N => N ∣ q)).card : ℝ) *
              (if hq : q ≠ 0 then
                haveI : NeZero q := ⟨hq⟩
                R15.costAt
                  (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
                  (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
                  (lowHeight (R15Spec.small / Y) J)
                  (highHeight (R15Spec.small / Y) J) q
              else 0)) := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  have hJpos : 0 < J := by linarith [hJ.1]
  have ha : 0 < lowHeight (R15Spec.small / Y) J := (R15Gram.heights hd hJpos).1
  set pkt := R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c
  set a := lowHeight (R15Spec.small / Y) J
  set b := highHeight (R15Spec.small / Y) J
  have hstep :
      (∑ N ∈ L, ∑ i, Y ^ (2 * σ N i) * ‖amplitude (B N) S c i‖ ^ 2) ≤
      ∑ N ∈ L, (exceptionalMinimum ^ 2)⁻¹ *
        (17 * coeffSq S c +
          if hN : N ≠ 0 then
            haveI : NeZero N := ⟨hN⟩
            R15.off N pkt pkt a b
          else 0) := by
    refine Finset.sum_le_sum fun N hN => ?_
    have hN0 : N ≠ 0 := (hL N hN).ne'
    let : NeZero N := ⟨hN0⟩
    rw [dite_eq_left hN0]
    exact exceptional_weighted_le_gram hε (hf N hN) (he N hN) (hσ N hN) hY hJ c
  refine hstep.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    sum_levels_off_eq L hL pkt pkt ha b]
  ring

end PascadiTwf.Exc
end
