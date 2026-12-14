import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRoughMainHConstancy
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTileZStarSieve
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortBoxDiscrepancy

/-!
# Type II Rough Main-Term Cancellation (`zStarModelWeight` on `a`-side vs `b`-side)

Combines:
- `CubicTileZStarSieve.tile_zstar_sifted_asymptotic` (`aTileWeight` `z_*`-rough Fundamental Lemma),
- `CubicTileZStarSieve.interval_bIdealWeight_zstar_sifted_asymptotic` (`bIntervalWeight` `z_*`-rough
  Fundamental Lemma),
- `CubicRoughMainHConstancy.primeProdSet_roughMainH_constancy` (constancy of `roughMainH`),
- `CubicShortIntervalPrimeSum.primeProdSet_short_band_bound` (boundary `m`-band control),
- `CubicIdealComparisonBridgeTypeI.abs_prod_one_sub_typeIDensity_sub_ideal_le` (uniform Euler-product
  proximity with `1/Y` factor independent of `Y`)

to prove `zStarModel_rough_main_term_diff_bound`: after replacing `convDeg1Weight A0` by
`zStarModelWeight A0 D` on a dyadic slice `(D, 2*D]` (`D in [X^(1/3 + τ), X^(1/2 - τ)]`),
the difference between the `a`-side and `b`-side `z_*`-rough sums over `m in primeProdSet r U_lo P_hi`
is bounded by
`C_Y * (1 / Y) * S_A0 * (N^2 / L^2) + C_N * (S_A0 + 1) * (N^2 * (log L + 1)^2 / L^3)`,
where `C_Y` depends ONLY on `(τ, r)` (independent of `Y`, `N`, `D`, `A0`) and `C_N` depends on `(τ, r, Y)`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Norm-Dependent Model Weight & Algebraic Product Identities -/

/-- Purely norm-dependent real-valued smooth model weight at scale `D`:
    `convDensitySum A0 x / (gamma0 * idealSurvivalProd (zStar D))`. -/
def zStarModelRealWeight (A0 : Finset CubicInt) (D x : ℝ) : ℝ :=
  convDensitySum A0 x / (gamma0 * idealSurvivalProd (zStar D))

/-- Purely norm-dependent smooth model weight evaluated at `d : ℕ`. -/
def zStarModelNormWeight (A0 : Finset CubicInt) (D : ℝ) (d : ℕ) : ℝ :=
  zStarModelRealWeight A0 D (d : ℝ)

/-- Exact identification of `idealMainTermConst Y` with the local survival ratio at `Y`. -/
lemma idealMainTermConst_eq_ratio (Y : ℕ) :
    (coprimeLatticeDensity 1 * (∏ p ∈ primeSet Y, (1 - typeIDensity p))) /
      (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) = idealMainTermConst Y := by
  have h := idealCompScale_mul_three_cube (N := 1) le_rfl Y
  unfold idealCompScale at h
  simp only [Nat.cast_one, one_pow, mul_one] at h
  have h3ne : (3 : ℝ) ≠ 0 := by norm_num
  have hden_ne : (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 :=
    mul_ne_zero gamma0_pos.ne'
      (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
  have hlhs : (coprimeLatticeDensity 1 * ∏ p ∈ primeSet Y, (1 - typeIDensity p)) /
      (gamma0 * 3 * ∏ p ∈ primeSet Y, idealLocalSurvival p) * 3 =
      (coprimeLatticeDensity 1 * ∏ p ∈ primeSet Y, (1 - typeIDensity p)) /
      (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) := by
    field_simp [h3ne, hden_ne]
  linarith

/-- Exact splitting of `idealSurvivalProd z` at `Y < z`. -/
lemma idealSurvivalProd_split {Y z : ℕ} (hYz : Y < z) :
    idealSurvivalProd z =
      (∏ p ∈ primeSet Y, idealLocalSurvival p) *
        (∏ p ∈ (Finset.Ico (Y + 1) z).filter Nat.Prime, (1 - idealTypeIDensity p)) := by
  unfold idealSurvivalProd
  have hpart : (Finset.range z).filter Nat.Prime =
      primeSet Y ∪ (Finset.Ico (Y + 1) z).filter Nat.Prime := by
    ext p
    simp only [primeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨hpz, hpr⟩
      have hp1 := hpr.one_le
      by_cases hpY : p ≤ Y
      · exact Or.inl ⟨⟨hp1, hpY⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hpz⟩, hpr⟩
    · rintro (⟨⟨_, hpY⟩, hpr⟩ | ⟨⟨_, hpz⟩, hpr⟩)
      · exact ⟨by omega, hpr⟩
      · exact ⟨hpz, hpr⟩
  have hdisj : Disjoint (primeSet Y) ((Finset.Ico (Y + 1) z).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold idealTypeIDensity; ring

private lemma prod_le_prod_nonneg (s : Finset ℕ) (f B : ℕ → ℝ)
    (h : ∀ q ∈ s, 0 ≤ f q ∧ f q ≤ B q) : ∏ q ∈ s, f q ≤ ∏ q ∈ s, B q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := iht fun q hq => h q (Finset.mem_insert_of_mem hq)
    have ht_nn : 0 ≤ ∏ q ∈ t, f q := Finset.prod_nonneg fun q hq => (h q (Finset.mem_insert_of_mem hq)).1
    exact mul_le_mul ha'.2 ht' ht_nn (le_trans ha'.1 ha'.2)

/-- General telescopic product difference bound on a `Finset`. -/
lemma abs_prod_sub_prod_le_of_bound (S : Finset ℕ) (f g B : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ B p)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ B p)
    (hdiff : ∀ p ∈ S, |f p - g p| ≤ ε * B p) :
    |(∏ p ∈ S, f p) - (∏ p ∈ S, g p)| ≤ (S.card : ℝ) * ε * ∏ p ∈ S, B p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.prod_insert hp,
      Finset.card_insert_of_notMem hp]
    have hfp := hf p (Finset.mem_insert_self p s)
    have hgp := hg p (Finset.mem_insert_self p s)
    have hdp := hdiff p (Finset.mem_insert_self p s)
    have hfs : ∀ q ∈ s, 0 ≤ f q ∧ f q ≤ B q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hgs : ∀ q ∈ s, 0 ≤ g q ∧ g q ≤ B q := fun q hq => hg q (Finset.mem_insert_of_mem hq)
    have hds : ∀ q ∈ s, |f q - g q| ≤ ε * B q := fun q hq => hdiff q (Finset.mem_insert_of_mem hq)
    have hih := ih hfs hgs hds
    have hprod_f : ∏ q ∈ s, f q ≤ ∏ q ∈ s, B q := prod_le_prod_nonneg s f B hfs
    have hprod_f_nn : 0 ≤ ∏ q ∈ s, f q := Finset.prod_nonneg fun q hq => (hfs q hq).1
    have hBp_nn : 0 ≤ B p := le_trans hfp.1 hfp.2
    have hsplit : f p * (∏ q ∈ s, f q) - g p * (∏ q ∈ s, g q) =
        (f p - g p) * (∏ q ∈ s, f q) + g p * ((∏ q ∈ s, f q) - (∏ q ∈ s, g q)) := by ring
    rw [hsplit]
    have htri := abs_add_le ((f p - g p) * (∏ q ∈ s, f q)) (g p * ((∏ q ∈ s, f q) - (∏ q ∈ s, g q)))
    rw [abs_mul, abs_mul, abs_of_nonneg hprod_f_nn, abs_of_nonneg hgp.1] at htri
    have ht1 : |f p - g p| * (∏ q ∈ s, f q) ≤ (ε * B p) * (∏ q ∈ s, B q) :=
      mul_le_mul hdp hprod_f hprod_f_nn (mul_nonneg hε hBp_nn)
    have ht2 : g p * |(∏ q ∈ s, f q) - (∏ q ∈ s, g q)| ≤ B p * ((s.card : ℝ) * ε * ∏ q ∈ s, B q) :=
      mul_le_mul hgp.2 hih (abs_nonneg _) hBp_nn
    push_cast
    linarith [show ((s.card : ℝ) + 1) * ε * (B p * ∏ q ∈ s, B q) =
      (ε * B p) * (∏ q ∈ s, B q) + B p * ((s.card : ℝ) * ε * ∏ q ∈ s, B q) by ring]

/-- Pointwise comparison between `typeIDensity m` and `idealTypeIDensityMul m` on `primeProdSet`. -/
lemma abs_typeIDensity_sub_ideal_primeProdSet_le {r U_lo P_hi m : ℕ}
    (hU5 : 5 ≤ U_lo) (hm : m ∈ primeProdSet r U_lo P_hi) :
    |typeIDensity m - idealTypeIDensityMul m| ≤
      (r : ℝ) * (6 : ℝ) ^ r / ((U_lo : ℝ) * (m : ℝ)) := by
  have ⟨hm1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hm
  have hUpos : (0 : ℝ) < (U_lo : ℝ) := by exact_mod_cast (show 0 < U_lo by omega)
  have hprod_m : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsqf
  have htd_eq : typeIDensity m = ∏ p ∈ m.primeFactors, typeIDensity p := by
    have := typeIDensity_prod_of_primes (T := m.primeFactors)
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hprod_m] at this; exact this
  rw [htd_eq]
  unfold idealTypeIDensityMul
  have hbd := abs_prod_sub_prod_le_of_bound m.primeFactors typeIDensity idealTypeIDensity
    (fun p => 6 / (p : ℝ)) (ε := 1 / (U_lo : ℝ)) (by positivity)
    (fun p hp => ⟨typeIDensity_nonneg p,
      typeIDensity_le_six_div (Nat.prime_of_mem_primeFactors hp) (by have := (hpf p hp).1; omega)⟩)
    (fun p hp => ⟨idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp), by
      have h4 := idealTypeIDensity_le_four_div (Nat.prime_of_mem_primeFactors hp)
        (by have := (hpf p hp).1; omega)
      have h6 : (4 : ℝ) / (p : ℝ) ≤ 6 / (p : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)
      linarith⟩)
    (fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpU := (hpf p hp).1
      have hsub := abs_typeIDensity_sub_idealTypeIDensity_le hpr (by omega)
      have hinv : 1 / (p : ℝ) ≤ 1 / (U_lo : ℝ) :=
        one_div_le_one_div_of_le hUpos (by exact_mod_cast hpU)
      calc |typeIDensity p - idealTypeIDensity p| ≤ 6 / (p : ℝ) ^ 2 := hsub
        _ = (1 / (p : ℝ)) * (6 / (p : ℝ)) := by ring
        _ ≤ (1 / (U_lo : ℝ)) * (6 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity))
  have hBprod : ∏ p ∈ m.primeFactors, (6 / (p : ℝ)) = (6 : ℝ) ^ r / (m : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, ← Nat.cast_prod, hprod_m]
  rw [hcard, hBprod] at hbd
  calc |∏ p ∈ m.primeFactors, typeIDensity p - ∏ p ∈ m.primeFactors, idealTypeIDensity p|
      ≤ (r : ℝ) * (1 / (U_lo : ℝ)) * ((6 : ℝ) ^ r / (m : ℝ)) := hbd
    _ = (r : ℝ) * (6 : ℝ) ^ r / ((U_lo : ℝ) * (m : ℝ)) := by ring

/-- Elementary harmonic bound `∑_{m=1}^M 1/m ≤ log M + 2`. -/
lemma sum_inv_Icc_le_log_add_two (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ Real.log (M : ℝ) + 2 := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hstep, Finset.sum_insert hnot]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h1_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hrat : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hrat
        rw [Real.log_div hkpos.ne' (by positivity)] at hlog
        have hrew : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
        linarith
      linarith

/-- Summed comparison between `typeIDensity m` and `idealTypeIDensityMul m` on any subset
    `M_sub ⊆ primeProdSet r U_lo P_hi` with all elements `≤ M`. -/
lemma sum_abs_typeIDensity_sub_ideal_le {r U_lo P_hi M : ℕ} (hU5 : 5 ≤ U_lo) (hM : 1 ≤ M)
    {M_sub : Finset ℕ} (hsub : ∀ m ∈ M_sub, m ∈ primeProdSet r U_lo P_hi ∧ m ≤ M) :
    ∑ m ∈ M_sub, |typeIDensity m - idealTypeIDensityMul m| ≤
      (r : ℝ) * (6 : ℝ) ^ r * (Real.log (M : ℝ) + 2) / (U_lo : ℝ) := by
  have hIcc : M_sub ⊆ Finset.Icc 1 M := fun m hm =>
    Finset.mem_Icc.mpr ⟨(mem_primeProdSet_iff.mp (hsub m hm).1).1, (hsub m hm).2⟩
  calc ∑ m ∈ M_sub, |typeIDensity m - idealTypeIDensityMul m|
      ≤ ∑ m ∈ M_sub, ((r : ℝ) * (6 : ℝ) ^ r / (U_lo : ℝ)) * (1 / (m : ℝ)) :=
        Finset.sum_le_sum fun m hm => by
          have h := abs_typeIDensity_sub_ideal_primeProdSet_le hU5 (hsub m hm).1
          linarith [show (r : ℝ) * (6 : ℝ) ^ r / ((U_lo : ℝ) * (m : ℝ)) =
            ((r : ℝ) * (6 : ℝ) ^ r / (U_lo : ℝ)) * (1 / (m : ℝ)) by ring]
    _ = ((r : ℝ) * (6 : ℝ) ^ r / (U_lo : ℝ)) * ∑ m ∈ M_sub, (1 : ℝ) / (m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((r : ℝ) * (6 : ℝ) ^ r / (U_lo : ℝ)) * (Real.log (M : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun _ _ _ => by positivity)
            (sum_inv_Icc_le_log_add_two M hM))
          (by positivity)
    _ = (r : ℝ) * (6 : ℝ) ^ r * (Real.log (M : ℝ) + 2) / (U_lo : ℝ) := by ring

/-! ## Section 2: Exact Tile & Interval Partitions -/

/-- Partition endpoint `floor(i * N / R)` for tiling `[1, N]^2` into `R × R` rectangles. -/
def tileEnd (N R i : ℕ) : ℕ := i * N / R

lemma tileEnd_zero (N R : ℕ) : tileEnd N R 0 = 0 := by simp [tileEnd]

lemma tileEnd_self (N : ℕ) {R : ℕ} (hR : 1 ≤ R) : tileEnd N R R = N := by
  unfold tileEnd; exact Nat.mul_div_cancel_left N (by omega)

lemma tileEnd_mono (N R : ℕ) {i j : ℕ} (hij : i ≤ j) : tileEnd N R i ≤ tileEnd N R j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right N hij)

lemma tileEnd_step_le (N : ℕ) {R : ℕ} (hR : 1 ≤ R) (i : ℕ) :
    tileEnd N R (i + 1) - tileEnd N R i ≤ N / R + 1 := by
  unfold tileEnd
  have h1 : (i + 1) * N = i * N + N := by ring
  rw [h1]
  have h2 := Nat.div_add_mod (i * N) R
  have h3 := Nat.div_add_mod N R
  have h4 := Nat.mod_lt (i * N) (show 0 < R by omega)
  have h5 := Nat.mod_lt N (show 0 < R by omega)
  have h6 : i * N + N < R * (i * N / R + N / R + 2) := by nlinarith
  have h7 : (i * N + N) / R < i * N / R + N / R + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
  exact Nat.sub_le_iff_le_add.mpr (by have := Nat.lt_succ_iff.mp h7; omega)

/-- Exact disjoint partition of `aIdealWeight N Y n` into `R × R` tiles. -/
lemma aIdealWeight_eq_sum_tiles (N Y : ℕ) {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    aIdealWeight N Y n =
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        aTileWeight (tileEnd N R i) (tileEnd N R (i + 1))
          (tileEnd N R j) (tileEnd N R (j + 1)) Y n := by
  unfold aIdealWeight aTileWeight
  have hsum_R : ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        (((siftedCubicTile (tileEnd N R i) (tileEnd N R (i + 1))
          (tileEnd N R j) (tileEnd N R (j + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℝ) =
      ((∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        ((siftedCubicTile (tileEnd N R i) (tileEnd N R (i + 1))
          (tileEnd N R j) (tileEnd N R (j + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℕ) : ℝ) := by
    simp only [Nat.cast_sum]
  rw [hsum_R]
  congr 1
  have hpart : (siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n) =
      (Finset.range R ×ˢ Finset.range R).biUnion (fun ij =>
        (siftedCubicTile (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
          (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)) := by
    have hex_idx : ∀ x : ℕ, 1 ≤ x → x ≤ N →
        ∃ i < R, tileEnd N R i < x ∧ x ≤ tileEnd N R (i + 1) := by
      intro x hx1 hxN
      have hne : ((Finset.range R).filter (fun i => x ≤ tileEnd N R (i + 1))).Nonempty := by
        refine ⟨R - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [show R - 1 + 1 = R by omega, tileEnd_self N hR]; exact hxN
      set i0 := ((Finset.range R).filter (fun i => x ≤ tileEnd N R (i + 1))).min' hne
      have hi0_mem := Finset.min'_mem _ hne
      have hi0_lt : i0 < R := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1
      have hi0_le : x ≤ tileEnd N R (i0 + 1) := (Finset.mem_filter.mp hi0_mem).2
      refine ⟨i0, hi0_lt, ?_, hi0_le⟩
      by_cases h0 : i0 = 0
      · rw [h0, tileEnd_zero]; omega
      · by_contra hle; push Not at hle
        have hmem_prev : i0 - 1 ∈ (Finset.range R).filter (fun i => x ≤ tileEnd N R (i + 1)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rwa [show i0 - 1 + 1 = i0 by omega]
        have := Finset.min'_le _ _ hmem_prev; omega
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      siftedCubicBox, coprimeBox, siftedCubicTile, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hcop_ab⟩, hcop_Y⟩, heq⟩
      obtain ⟨i, hiR, hai1, hai2⟩ := hex_idx p.1 ha1 haN
      obtain ⟨j, hjR, hbj1, hbj2⟩ := hex_idx p.2 hb1 hbN
      exact ⟨(i, j), ⟨hiR, hjR⟩, ⟨⟨⟨⟨⟨by dsimp; omega, hai2⟩, ⟨by dsimp; omega, hbj2⟩⟩, hcop_ab⟩, hcop_Y⟩, heq⟩⟩
    · rintro ⟨⟨i, j⟩, ⟨hiR, hjR⟩, ⟨⟨⟨⟨⟨hai1, hai2⟩, ⟨hbj1, hbj2⟩⟩, hcop_ab⟩, hcop_Y⟩, heq⟩⟩
      have haN : p.1 ≤ N := le_trans hai2 (le_trans (tileEnd_mono N R (by omega)) (le_of_eq (tileEnd_self N hR)))
      have hbN : p.2 ≤ N := le_trans hbj2 (le_trans (tileEnd_mono N R (by omega)) (le_of_eq (tileEnd_self N hR)))
      exact ⟨⟨⟨⟨⟨by omega, haN⟩, ⟨by omega, hbN⟩⟩, hcop_ab⟩, hcop_Y⟩, heq⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range R ×ˢ Finset.range R) : Set (ℕ × ℕ))
      (fun ij => (siftedCubicTile (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
        (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)) := by
    intro ij1 _ ij2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
    have ⟨ha1_lo, ha1_hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h1).1
    have ⟨hb1_lo, hb1_hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h1).2
    have ⟨ha2_lo, ha2_hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h2).1
    have ⟨hb2_lo, hb2_hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h2).2
    have hi_eq : ij1.1 = ij2.1 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have := tileEnd_mono N R (show ij1.1 + 1 ≤ ij2.1 by omega); omega
      · have := tileEnd_mono N R (show ij2.1 + 1 ≤ ij1.1 by omega); omega
    have hj_eq : ij1.2 = ij2.2 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have := tileEnd_mono N R (show ij1.2 + 1 ≤ ij2.2 by omega); omega
      · have := tileEnd_mono N R (show ij2.2 + 1 ≤ ij1.2 by omega); omega
    exact hne (Prod.ext hi_eq hj_eq)
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_product]

/-- Exact sum of tile areas over `R × R` tiles equals `N^2`. -/
lemma sum_tile_areas (N : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
      (((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ) *
       ((tileEnd N R (j + 1) - tileEnd N R j : ℕ) : ℝ)) = (N : ℝ) ^ 2 := by
  have hsum1 : ∑ i ∈ Finset.range R, ((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ) = (N : ℝ) := by
    have hrew : ∀ i ∈ Finset.range R, ((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ) =
        (tileEnd N R (i + 1) : ℝ) - (tileEnd N R i : ℝ) := fun i _ =>
      Nat.cast_sub (tileEnd_mono N R (Nat.le_succ i))
    rw [Finset.sum_congr rfl hrew, Finset.sum_range_sub (fun i => (tileEnd N R i : ℝ)) R,
      tileEnd_self N hR, tileEnd_zero, Nat.cast_zero, sub_zero]
  calc ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        (((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ) *
         ((tileEnd N R (j + 1) - tileEnd N R j : ℕ) : ℝ))
      = ∑ i ∈ Finset.range R, (((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ) *
          ∑ j ∈ Finset.range R, ((tileEnd N R (j + 1) - tileEnd N R j : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i ∈ Finset.range R, ((tileEnd N R (i + 1) - tileEnd N R i : ℕ) : ℝ)) * (N : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum1]
    _ = (N : ℝ) ^ 2 := by rw [hsum1, sq]

/-- Equal interval endpoint `l * (3 * N^3) / R`. -/
def intPt (N R l : ℕ) : ℝ := (l : ℝ) * (3 * (N : ℝ) ^ 3) / (R : ℝ)

/-- Exact partition of `bIdealWeight N Y n` (`1 ≤ n ≤ 3 * N^3`) into `R` equal intervals. -/
lemma bIdealWeight_eq_sum_intervals (N Y : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {n : ℕ} (hn1 : 1 ≤ n) (hnle : n ≤ 3 * N ^ 3) :
    bIdealWeight N Y n =
      ∑ l ∈ Finset.range R, bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y n := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := by
      by_contra hne; have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    rw [hN0] at hnle; norm_num at hnle; omega
  have hXpos : (0 : ℝ) < 3 * (N : ℝ) ^ 3 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_le : (n : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by exact_mod_cast hnle
  have hmono : ∀ i j : ℕ, i ≤ j → intPt N R i ≤ intPt N R j := fun i j hij =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hXpos.le) hRpos.le
  have h0 : intPt N R 0 = 0 := by simp [intPt]
  have hR_eq : intPt N R R = 3 * (N : ℝ) ^ 3 := by unfold intPt; field_simp [hRpos.ne']
  have hex : ∃ l ∈ Finset.range R, intPt N R l < (n : ℝ) ∧ (n : ℝ) ≤ intPt N R (l + 1) := by
    have hne : ((Finset.range R).filter (fun l => (n : ℝ) ≤ intPt N R (l + 1))).Nonempty := by
      refine ⟨R - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      rw [show R - 1 + 1 = R by omega, hR_eq]; exact hn_le
    set l0 := ((Finset.range R).filter (fun l => (n : ℝ) ≤ intPt N R (l + 1))).min' hne
    have hl0 := Finset.min'_mem _ hne
    have hl0R : l0 < R := Finset.mem_range.mp (Finset.mem_filter.mp hl0).1
    have hl0_le : (n : ℝ) ≤ intPt N R (l0 + 1) := (Finset.mem_filter.mp hl0).2
    refine ⟨l0, Finset.mem_range.mpr hl0R, ?_, hl0_le⟩
    by_cases hzero : l0 = 0
    · rw [hzero, h0]; exact hn_pos
    · by_contra hle; push Not at hle
      have hmem_prev : l0 - 1 ∈ (Finset.range R).filter (fun l => (n : ℝ) ≤ intPt N R (l + 1)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [show l0 - 1 + 1 = l0 by omega]
      have := Finset.min'_le _ _ hmem_prev; omega
  obtain ⟨l0, hl0_mem, hl0_lo, hl0_hi⟩ := hex
  rw [Finset.sum_eq_single l0]
  · unfold bIntervalWeight; simp [hl0_lo, hl0_hi]
  · intro l _ hl_ne
    unfold bIntervalWeight
    split_ifs with hc
    · exfalso
      rcases lt_or_gt_of_ne hl_ne with hlt | hgt
      · have := hmono (l + 1) l0 (by omega); linarith
      · have := hmono (l0 + 1) l (by omega); linarith
    · rfl
  · intro hnot; exact absurd hl0_mem hnot

/-- Support range of `aTileWeight`: if `aTileWeight a₁ a₂ b₁ b₂ Y n ≠ 0`, then
    `a₁^3 + 2*b₁^3 < n ≤ a₂^3 + 2*b₂^3`. -/
lemma aTileWeight_support_bounds {a₁ a₂ b₁ b₂ Y n : ℕ}
    (hne : aTileWeight a₁ a₂ b₁ b₂ Y n ≠ 0) :
    ((a₁ : ℝ) ^ 3 + 2 * (b₁ : ℝ) ^ 3) < (n : ℝ) ∧ (n : ℝ) ≤ (a₂ : ℝ) ^ 3 + 2 * (b₂ : ℝ) ^ 3 := by
  unfold aTileWeight at hne
  have hne_s : ((siftedCubicTile a₁ a₂ b₁ b₂ Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.card_empty, Nat.cast_zero] at hne; exact hne rfl
  obtain ⟨p, hp⟩ := hne_s
  have ⟨hs, heq⟩ := Finset.mem_filter.mp hp
  have hprod := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1
  have ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
  have ha1R : (a₁ : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show a₁ < p.1 by omega)
  have ha2R : (p.1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha2
  have hb1R : (b₁ : ℝ) < (p.2 : ℝ) := by exact_mod_cast (show b₁ < p.2 by omega)
  have hb2R : (p.2 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb2
  have hnR : (n : ℝ) = (p.1 : ℝ) ^ 3 + 2 * (p.2 : ℝ) ^ 3 := by exact_mod_cast heq.symm
  have ha1_lt : (a₁ : ℝ) ^ 3 < (p.1 : ℝ) ^ 3 := pow_lt_pow_left₀ ha1R (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
  have hb1_lt : (b₁ : ℝ) ^ 3 < (p.2 : ℝ) ^ 3 := pow_lt_pow_left₀ hb1R (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
  have ha2_le : (p.1 : ℝ) ^ 3 ≤ (a₂ : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha2R 3
  have hb2_le : (p.2 : ℝ) ^ 3 ≤ (b₂ : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb2R 3
  rw [hnR]; constructor <;> linarith

/-! ## Section 3: Unified Corner & Single-Window Smooth-Model Evaluations -/

/-- Unified upper bound for a non-negative weight `w` satisfying a `z_*`-rough sieve asymptotic:
    used for corner boxes, corner intervals, and boundary `m`-bands on BOTH sides. -/
lemma abstract_sifted_zStarModel_le
    {N : ℕ} {τ D S_A0 C_w C_surv : ℝ} {A0 : Finset CubicInt} {S_m : Finset ℕ}
    {w ρ : ℕ → ℝ}
    (hτ0 : 0 < τ) (hD16 : 16 ≤ D) (hL_ge1 : 1 ≤ Real.log (N : ℝ))
    (hlogD_ge : (1 / 3) * Real.log (N : ℝ) ≤ Real.log D)
    (hA0 : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ))
    (hSA0 : S_A0 = ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ))
    (hw_nn : ∀ n, 0 ≤ w n) (hCw_nn : 0 ≤ C_w)
    (hinv_surv : (1 : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) ≤ C_surv * (Real.log (N : ℝ)) ^ 16)
    (hsieve : ∑ m ∈ S_m, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| ≤
      (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (100 : ℝ)) :
    let L : ℝ := Real.log (N : ℝ)
    let M_eff : ℝ := C_w / (gamma0 * idealSurvivalProd (zStar D))
    0 ≤ ∑ m ∈ S_m, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        w (m * d) * zStarModelNormWeight A0 D d ∧
    ∑ m ∈ S_m, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
      w (m * d) * zStarModelNormWeight A0 D d ≤
      (3 * S_A0 / (2 * τ * L)) *
        (M_eff * (∑ m ∈ S_m, ρ m) + C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) := by
  intro L M_eff
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hSA0_nn : 0 ≤ S_A0 := by rw [hSA0]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hsurv_pos : 0 < gamma0 * idealSurvivalProd (zStar D) := mul_pos gamma0_pos (idealSurvivalProd_pos _)
  have hconv_ub : ∀ x : ℝ, D ≤ x →
      0 ≤ convDensitySum A0 x ∧ convDensitySum A0 x ≤ 3 * S_A0 / (2 * τ * L) := by
    intro x hx
    have h := convDensitySum_le_of_ge hτ0 hD16 hx hA0
    rw [← hSA0] at h
    refine ⟨h.1, ?_⟩
    calc convDensitySum A0 x ≤ S_A0 / (2 * τ * Real.log D) := h.2
      _ ≤ S_A0 / (2 * τ * ((1 / 3) * L)) :=
          div_le_div_of_nonneg_left hSA0_nn (by positivity) (by nlinarith)
      _ = 3 * S_A0 / (2 * τ * L) := by field_simp [hτ0.ne', hLpos.ne']
  have hnn : 0 ≤ ∑ m ∈ S_m, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
      w (m * d) * zStarModelNormWeight A0 D d := by
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d hd => ?_
    have hd_lo : D < (d : ℝ) := (Finset.mem_filter.mp hd).2.1
    refine mul_nonneg (hw_nn _) ?_
    unfold zStarModelNormWeight zStarModelRealWeight
    exact div_nonneg (hconv_ub _ hd_lo.le).1 hsurv_pos.le
  refine ⟨hnn, ?_⟩
  have hdrop : ∑ m ∈ S_m, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
      w (m * d) * zStarModelNormWeight A0 D d ≤
      ((3 * S_A0 / (2 * τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
        ∑ m ∈ S_m, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    unfold harmanSiftSum
    rw [Finset.mul_sum]
    have h1 : ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        w (m * d) * zStarModelNormWeight A0 D d ≤
        ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        ((3 * S_A0 / (2 * τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) * w (m * d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_lo : D < (d : ℝ) := (Finset.mem_filter.mp hd).2.1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hconv_ub _ hd_lo.le).2 hsurv_pos.le) (hw_nn _)
    exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ =>
      mul_nonneg (div_nonneg (by positivity) hsurv_pos.le) (hw_nn _))
  have hsift_le : ∑ m ∈ S_m, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) ≤
      C_w * (∑ m ∈ S_m, ρ m) + (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by
    have hpt : ∀ m ∈ S_m, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) ≤
        C_w * ρ m + |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| :=
      fun m _ => by linarith [le_abs_self (harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m)]
    calc ∑ m ∈ S_m, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D)
        ≤ ∑ m ∈ S_m, (C_w * ρ m + |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m|) :=
          Finset.sum_le_sum hpt
      _ = C_w * (∑ m ∈ S_m, ρ m) + ∑ m ∈ S_m, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C_w * (∑ m ∈ S_m, ρ m) + (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by linarith
  have hL84 : L ^ 16 * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) = (N : ℝ) ^ 2 / L ^ (84 : ℝ) := by
    have h16 : L ^ (16 : ℕ) = L ^ (16 : ℝ) := (Real.rpow_natCast L 16).symm
    have h100 : L ^ (100 : ℝ) = L ^ (16 : ℝ) * L ^ (84 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    rw [h16, h100]
    field_simp [(Real.rpow_pos_of_pos hLpos 16).ne', (Real.rpow_pos_of_pos hLpos 84).ne']
  calc ∑ m ∈ S_m, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        w (m * d) * zStarModelNormWeight A0 D d
      ≤ ((3 * S_A0 / (2 * τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
          (C_w * (∑ m ∈ S_m, ρ m) + (N : ℝ) ^ 2 / L ^ (100 : ℝ)) :=
        le_trans hdrop (mul_le_mul_of_nonneg_left hsift_le (div_nonneg (by positivity) hsurv_pos.le))
    _ = (3 * S_A0 / (2 * τ * L)) *
          (M_eff * (∑ m ∈ S_m, ρ m) + (1 / (gamma0 * idealSurvivalProd (zStar D))) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ))) := by
        dsimp only [M_eff]; ring
    _ ≤ (3 * S_A0 / (2 * τ * L)) *
          (M_eff * (∑ m ∈ S_m, ρ m) + (C_surv * L ^ 16) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right hinv_surv (show 0 ≤ (N : ℝ) ^ 2 / L ^ (100 : ℝ) by positivity)
        linarith
    _ = (3 * S_A0 / (2 * τ * L)) *
          (M_eff * (∑ m ∈ S_m, ρ m) + C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) := by
        rw [mul_assoc C_surv, hL84]

set_option maxHeartbeats 1200000 in
/-- **Unified Single-Window Smooth-Model Evaluation** (applies identically to both
    interior tiles `aTileWeight` and interior intervals `bIntervalWeight`). -/
lemma abstract_window_zStarModel_approx
    {N r U_lo P_hi : ℕ} {τ D v_lo v_hi η S_A0 C_w C_surv B_tot E_bd E_ρ : ℝ}
    {A0 : Finset CubicInt} {w ρ : ℕ → ℝ}
    (hτ0 : 0 < τ) (hD16 : 16 ≤ D) (hL_ge1 : 1 ≤ Real.log (N : ℝ))
    (hlogD_ge : (1 / 3) * Real.log (N : ℝ) ≤ Real.log D)
    (hτL_ge : 2 ≤ τ * Real.log (N : ℝ))
    (hA0 : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ))
    (hSA0 : S_A0 = ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ))
    (hvlo_pos : 0 < v_lo) (hv_le : v_lo ≤ v_hi) (hη0 : 0 ≤ η) (hη12 : η ≤ 1 / 2)
    (hvhi_le : v_hi ≤ (1 + η) * v_lo) (hvhi_X : v_hi ≤ ((3 * N ^ 3 : ℕ) : ℝ))
    (hw_nn : ∀ n, 0 ≤ w n)
    (hw_supp : ∀ n, w n ≠ 0 → v_lo < (n : ℝ) ∧ (n : ℝ) ≤ v_hi)
    (hCw_nn : 0 ≤ C_w) (hρ_nn : ∀ m, 0 ≤ ρ m)
    (hCsurv_nn : 0 ≤ C_surv)
    (hinv_surv : (1 : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) ≤ C_surv * (Real.log (N : ℝ)) ^ 16)
    (hsieve : ∀ S_m ⊆ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D),
      ∑ m ∈ S_m, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| ≤
        (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (100 : ℝ))
    (hρ_diff : ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D),
      |ρ m - idealTypeIDensityMul m| ≤ E_ρ)
    (hM_tot : ∑ m ∈ primeProdSet r U_lo P_hi, idealTypeIDensityMul m ≤ B_tot)
    (hsbd : ∀ A : ℝ, 0 < A →
      ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * A),
        idealTypeIDensityMul m ≤ E_bd) :
    let M_set := primeProdSet r U_lo P_hi
    let M_sub := M_set.filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D)
    let L : ℝ := Real.log (N : ℝ)
    let M_eff : ℝ := C_w / (gamma0 * idealSurvivalProd (zStar D))
    |(∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        w (m * d) * zStarModelNormWeight A0 D d) -
      M_eff * roughMainH A0 M_set D v_lo| ≤
      M_eff * (3 * S_A0 / (2 * τ * L)) *
        ((3 * η / (τ * L)) * (B_tot + E_ρ) + 3 * E_bd + 2 * E_ρ) +
      (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
  intro M_set M_sub L M_eff
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hSA0_nn : 0 ≤ S_A0 := by rw [hSA0]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hsurv_pos : 0 < gamma0 * idealSurvivalProd (zStar D) := mul_pos gamma0_pos (idealSurvivalProd_pos _)
  have hMeff_nn : 0 ≤ M_eff := div_nonneg hCw_nn hsurv_pos.le
  have hconv_ub : ∀ x : ℝ, D ≤ x →
      0 ≤ convDensitySum A0 x ∧ convDensitySum A0 x ≤ 3 * S_A0 / (2 * τ * L) := by
    intro x hx
    have h := convDensitySum_le_of_ge hτ0 hD16 hx hA0
    rw [← hSA0] at h
    refine ⟨h.1, ?_⟩
    calc convDensitySum A0 x ≤ S_A0 / (2 * τ * Real.log D) := h.2
      _ ≤ S_A0 / (2 * τ * ((1 / 3) * L)) :=
          div_le_div_of_nonneg_left hSA0_nn (by positivity) (by nlinarith)
      _ = 3 * S_A0 / (2 * τ * L) := by field_simp [hτ0.ne', hLpos.ne']
  have hL85 : ((N : ℝ) ^ 2 / L ^ (84 : ℝ)) / L = (N : ℝ) ^ 2 / L ^ (85 : ℝ) := by
    have h85 : L ^ (85 : ℝ) = L ^ (84 : ℝ) * L := by
      rw [show (85 : ℝ) = 84 + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
    rw [h85, div_div]
  have hstep_L85 : (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) =
      (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
    rw [← hL85]; ring
  -- Partition `M_sub` into disjoint `M_bd1`, `M_int`, `M_bd2` + exterior (zero contribution).
  set M_int := M_sub.filter (fun m : ℕ => v_hi / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ v_lo / D)
  set M_bd1 := M_sub.filter (fun m : ℕ => v_lo / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ v_hi / (2 * D))
  set M_bd2 := M_sub.filter (fun m : ℕ => v_lo / D < (m : ℝ) ∧ (m : ℝ) ≤ v_hi / D)
  have hvhi_le_2vlo : v_hi / (2 * D) ≤ v_lo / D := by
    rw [div_le_div_iff₀ (by positivity) hDpos]
    have h1 : v_hi ≤ 2 * v_lo := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hDpos.le
    linarith
  have hdisj_1i : Disjoint M_bd1 M_int := Finset.disjoint_left.mpr fun m h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; linarith
  have hdisj_i2 : Disjoint M_int M_bd2 := Finset.disjoint_left.mpr fun m h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; linarith
  have hdisj_12 : Disjoint M_bd1 M_bd2 := Finset.disjoint_left.mpr fun m h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; linarith
  set term_m : ℕ → ℝ := fun m =>
    ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
      w (m * d) * zStarModelNormWeight A0 D d
  have hsum_split : ∑ m ∈ M_sub, term_m m =
      (∑ m ∈ M_int, term_m m) + (∑ m ∈ M_bd1 ∪ M_bd2, term_m m) := by
    have hsub_u : M_int ∪ (M_bd1 ∪ M_bd2) ⊆ M_sub :=
      Finset.union_subset (Finset.filter_subset _ _)
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hzero : ∀ m ∈ M_sub, m ∉ M_int ∪ (M_bd1 ∪ M_bd2) → term_m m = 0 := by
      intro m hm hnot
      have hout : (m : ℝ) ≤ v_lo / (2 * D) ∨ v_hi / D < (m : ℝ) := by
        by_contra h; push Not at h
        apply hnot
        by_cases h1 : (m : ℝ) ≤ v_hi / (2 * D)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h.1, h1⟩))
        · push Not at h1
          by_cases h2 : (m : ℝ) ≤ v_lo / D
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩)
          · push Not at h2
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h2, h.2⟩))
      refine Finset.sum_eq_zero fun d hd => ?_
      have ⟨hd_lo, hd_hi⟩ := (Finset.mem_filter.mp hd).2
      have hw0 : w (m * d) = 0 := by
        by_contra hne
        have ⟨hs_lo, hs_hi⟩ := hw_supp (m * d) hne
        push_cast at hs_lo hs_hi
        rcases hout with hlo | hhi
        · have h1 : (m : ℝ) * (d : ℝ) ≤ (v_lo / (2 * D)) * (2 * D) :=
            mul_le_mul hlo hd_hi (Nat.cast_nonneg d) (by positivity)
          rw [div_mul_cancel₀ _ (show 2 * D ≠ 0 by positivity)] at h1; linarith
        · have h1 : (v_hi / D) * D < (m : ℝ) * (d : ℝ) :=
            mul_lt_mul'' hhi hd_lo (div_nonneg (by linarith) hDpos.le) hDpos.le
          rw [div_mul_cancel₀ _ hDpos.ne'] at h1; linarith
      rw [hw0, zero_mul]
    rw [← Finset.sum_subset hsub_u hzero,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_1i.symm, hdisj_i2⟩)]
  -- Helper: bound `∑ m ∈ S, ρ m` from `∑ m ∈ S, idealTypeIDensityMul m + E_ρ` for `S ⊆ M_sub`.
  have hρ_le_id : ∀ S ⊆ M_sub, ∑ m ∈ S, ρ m ≤ (∑ m ∈ S, idealTypeIDensityMul m) + E_ρ := by
    intro S hS
    have hpt : ∀ m ∈ S, ρ m ≤ idealTypeIDensityMul m + |ρ m - idealTypeIDensityMul m| :=
      fun m _ => by linarith [le_abs_self (ρ m - idealTypeIDensityMul m)]
    calc ∑ m ∈ S, ρ m ≤ ∑ m ∈ S, (idealTypeIDensityMul m + |ρ m - idealTypeIDensityMul m|) :=
          Finset.sum_le_sum hpt
      _ = (∑ m ∈ S, idealTypeIDensityMul m) + ∑ m ∈ S, |ρ m - idealTypeIDensityMul m| :=
          Finset.sum_add_distrib
      _ ≤ (∑ m ∈ S, idealTypeIDensityMul m) + E_ρ := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hS (fun m _ _ => abs_nonneg (ρ m - idealTypeIDensityMul m))
          linarith
  have hbd1_id : ∑ m ∈ M_bd1, idealTypeIDensityMul m ≤ E_bd := by
    have hsub1 : M_bd1 ⊆ M_set.filter (fun m : ℕ => v_lo / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * (v_lo / (2 * D))) := by
      intro m hm
      have ⟨hm_sub, h1, h2⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm_sub).1, h1, ?_⟩
      calc (m : ℝ) ≤ v_hi / (2 * D) := h2
        _ ≤ ((1 + η) * v_lo) / (2 * D) := div_le_div_of_nonneg_right hvhi_le (by positivity)
        _ = (1 + η) * (v_lo / (2 * D)) := by ring
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
      Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      (hsbd (v_lo / (2 * D)) (by positivity))
  have hbd2_id : ∑ m ∈ M_bd2, idealTypeIDensityMul m ≤ E_bd := by
    have hsub2 : M_bd2 ⊆ M_set.filter (fun m : ℕ => v_lo / D < (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * (v_lo / D)) := by
      intro m hm
      have ⟨hm_sub, h1, h2⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm_sub).1, h1, ?_⟩
      calc (m : ℝ) ≤ v_hi / D := h2
        _ ≤ ((1 + η) * v_lo) / D := div_le_div_of_nonneg_right hvhi_le hDpos.le
        _ = (1 + η) * (v_lo / D) := by ring
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun m _ _ =>
      Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      (hsbd (v_lo / D) (by positivity))
  -- Piece 3: boundary `M_bd1 ∪ M_bd2` contribution in `T_w`.
  have hbd_bound : 0 ≤ ∑ m ∈ M_bd1 ∪ M_bd2, term_m m ∧
      ∑ m ∈ M_bd1 ∪ M_bd2, term_m m ≤
        M_eff * (3 * S_A0 / (2 * τ * L)) * (2 * E_bd + E_ρ) +
        (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
    have hsub_bd : M_bd1 ∪ M_bd2 ⊆ M_sub :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h := abstract_sifted_zStarModel_le hτ0 hD16 hL_ge1 hlogD_ge hA0 hSA0 hw_nn hCw_nn hinv_surv (hsieve _ hsub_bd)
    refine ⟨h.1, le_trans h.2 ?_⟩
    have hsum_ρ : ∑ m ∈ M_bd1 ∪ M_bd2, ρ m ≤ 2 * E_bd + E_ρ := by
      have h1 := hρ_le_id (M_bd1 ∪ M_bd2) hsub_bd
      have h2 : ∑ m ∈ M_bd1 ∪ M_bd2, idealTypeIDensityMul m =
          (∑ m ∈ M_bd1, idealTypeIDensityMul m) + ∑ m ∈ M_bd2, idealTypeIDensityMul m :=
        Finset.sum_union hdisj_12
      linarith
    have hmul1 : M_eff * (∑ m ∈ M_bd1 ∪ M_bd2, ρ m) ≤ M_eff * (2 * E_bd + E_ρ) :=
      mul_le_mul_of_nonneg_left hsum_ρ hMeff_nn
    calc (3 * S_A0 / (2 * τ * L)) * (M_eff * (∑ m ∈ M_bd1 ∪ M_bd2, ρ m) + C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ)))
        ≤ (3 * S_A0 / (2 * τ * L)) * (M_eff * (2 * E_bd + E_ρ) + C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M_eff * (3 * S_A0 / (2 * τ * L)) * (2 * E_bd + E_ρ) +
            (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) := by ring
      _ = M_eff * (3 * S_A0 / (2 * τ * L)) * (2 * E_bd + E_ρ) +
            (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by rw [hstep_L85]
  -- Piece 1: on `M_int`, freeze `zStarModelNormWeight A0 D d` to `zStarModelRealWeight A0 D (v_lo / m)`.
  set Frozen_int : ℝ := ∑ m ∈ M_int,
    harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) * zStarModelRealWeight A0 D (v_lo / (m : ℝ))
  have hfreeze_int : |(∑ m ∈ M_int, term_m m) - Frozen_int| ≤
      M_eff * (3 * S_A0 / (2 * τ * L)) * ((3 * η / (τ * L)) * (B_tot + E_ρ)) +
      (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
    have hdrop_int : ∀ m ∈ M_int, term_m m =
        ∑ d ∈ harmanSiftSet (3 * N ^ 3 / m) (zStar D), w (m * d) * zStarModelNormWeight A0 D d := by
      intro m hm
      have ⟨hm_sub, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm
      have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      dsimp only [term_m]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hw0 : w (m * d) = 0 := by
        by_contra hne
        have ⟨hs_lo, hs_hi⟩ := hw_supp (m * d) hne
        push_cast at hs_lo hs_hi
        apply hnot; refine Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩
        · have h1 : (m : ℝ) * D ≤ v_lo := (le_div_iff₀ hDpos).mp hm_hi
          nlinarith
        · have h1 : v_hi < (m : ℝ) * (2 * D) := (div_lt_iff₀ (by positivity)).mp hm_lo
          nlinarith
      rw [hw0, zero_mul]
    have hdiff_m : ∀ m ∈ M_int,
        |term_m m - harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) *
          zStarModelRealWeight A0 D (v_lo / (m : ℝ))| ≤
        ((3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
          harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) := by
      intro m hm
      have ⟨hm_sub, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm
      have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [hdrop_int m hm]
      unfold harmanSiftSum
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nn _)]
      by_cases hw0 : w (m * d) = 0
      · rw [hw0, zero_mul, mul_zero]
      · have ⟨hs_lo, hs_hi⟩ := hw_supp (m * d) hw0
        push_cast at hs_lo hs_hi
        have hd1_ge : D ≤ v_lo / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by have := (le_div_iff₀ hDpos).mp hm_hi; linarith)
        have hd1_le_d : v_lo / (m : ℝ) ≤ (d : ℝ) := (div_le_iff₀ hmpos).mpr (by linarith)
        have hd_le_2D : (d : ℝ) ≤ 2 * D := by
          have := (div_lt_iff₀ (by positivity)).mp hm_lo; nlinarith
        have hvlo_m_le : v_lo / (m : ℝ) ≤ 2 * D := le_trans hd1_le_d hd_le_2D
        have hstep_d : (d : ℝ) - v_lo / (m : ℝ) ≤ η * (2 * D) := by
          have h1 : (d : ℝ) ≤ v_hi / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
          have h2 : v_hi / (m : ℝ) - v_lo / (m : ℝ) ≤ η * (v_lo / (m : ℝ)) := by
            rw [← sub_div]; calc (v_hi - v_lo) / (m : ℝ) ≤ (η * v_lo) / (m : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith) hmpos.le
              _ = η * (v_lo / (m : ℝ)) := by ring
          nlinarith
        have hlip := convDensitySum_lipschitz hτ0 hD16 hd1_ge hd1_le_d hd_le_2D hA0
        rw [← hSA0] at hlip
        have hlip_bd : |convDensitySum A0 (d : ℝ) - convDensitySum A0 (v_lo / (m : ℝ))| ≤
            (3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) := by
          have hden_ge : (2 * τ * ((1 / 3) * L)) ^ 2 ≤ (2 * τ * Real.log D) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          calc |convDensitySum A0 (d : ℝ) - convDensitySum A0 (v_lo / (m : ℝ))|
              ≤ S_A0 * (((d : ℝ) - v_lo / (m : ℝ)) / (D * (2 * τ * Real.log D) ^ 2)) := hlip
            _ ≤ S_A0 * ((η * (2 * D)) / (D * (2 * τ * ((1 / 3) * L)) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) hstep_d (by positivity) (mul_le_mul_of_nonneg_left hden_ge hDpos.le))
                  hSA0_nn
            _ = (3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) := by
                field_simp [hDpos.ne', hτ0.ne', hLpos.ne']
        unfold zStarModelNormWeight zStarModelRealWeight
        rw [← sub_div, abs_div, abs_of_pos hsurv_pos, mul_comm (w (m * d))]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlip_bd hsurv_pos.le) (hw_nn _)
    have hsift_int : ∑ m ∈ M_int, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) ≤
        C_w * (B_tot + E_ρ) + (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by
      have hsub_i : M_int ⊆ M_sub := Finset.filter_subset _ _
      have hs := hsieve M_int hsub_i
      have hpt : ∀ m ∈ M_int, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) ≤
          C_w * ρ m + |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| :=
        fun m _ => by linarith [le_abs_self (harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m)]
      have hsum_id : ∑ m ∈ M_int, idealTypeIDensityMul m ≤ B_tot :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Subset.trans hsub_i (Finset.filter_subset _ _))
          fun m _ _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
          hM_tot
      have hsum_ρ : ∑ m ∈ M_int, ρ m ≤ B_tot + E_ρ := by linarith [hρ_le_id M_int hsub_i]
      calc ∑ m ∈ M_int, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D)
          ≤ ∑ m ∈ M_int, (C_w * ρ m + |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m|) :=
            Finset.sum_le_sum hpt
        _ = C_w * (∑ m ∈ M_int, ρ m) + ∑ m ∈ M_int, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ C_w * (B_tot + E_ρ) + (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hsum_ρ hCw_nn]
    have h3η_le1 : 3 * η / (τ * L) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hL84 : L ^ 16 * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) = (N : ℝ) ^ 2 / L ^ (84 : ℝ) := by
      have h16 : L ^ (16 : ℕ) = L ^ (16 : ℝ) := (Real.rpow_natCast L 16).symm
      have h100 : L ^ (100 : ℝ) = L ^ (16 : ℝ) * L ^ (84 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [h16, h100]
      field_simp [(Real.rpow_pos_of_pos hLpos 16).ne', (Real.rpow_pos_of_pos hLpos 84).ne']
    dsimp only [Frozen_int]
    rw [← Finset.sum_sub_distrib]
    calc |∑ m ∈ M_int, (term_m m - harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) *
            zStarModelRealWeight A0 D (v_lo / (m : ℝ)))|
        ≤ ∑ m ∈ M_int, |term_m m - harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) *
            zStarModelRealWeight A0 D (v_lo / (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ M_int, ((3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
            harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) := Finset.sum_le_sum hdiff_m
      _ = ((3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
            ∑ m ∈ M_int, harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((3 * S_A0 / (2 * τ * L)) * (3 * η / (τ * L)) / (gamma0 * idealSurvivalProd (zStar D))) *
            (C_w * (B_tot + E_ρ) + (N : ℝ) ^ 2 / L ^ (100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsift_int (div_nonneg (by positivity) hsurv_pos.le)
      _ = M_eff * (3 * S_A0 / (2 * τ * L)) * ((3 * η / (τ * L)) * (B_tot + E_ρ)) +
            (3 * η / (τ * L)) * ((3 * S_A0 / (2 * τ * L)) * ((1 / (gamma0 * idealSurvivalProd (zStar D))) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)))) := by
          dsimp only [M_eff]; ring
      _ ≤ M_eff * (3 * S_A0 / (2 * τ * L)) * ((3 * η / (τ * L)) * (B_tot + E_ρ)) +
            1 * ((3 * S_A0 / (2 * τ * L)) * ((C_surv * L ^ 16) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)))) := by
          have hA : (1 / (gamma0 * idealSurvivalProd (zStar D))) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) ≤
              (C_surv * L ^ 16) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv_surv (by positivity)
          have hB : (3 * S_A0 / (2 * τ * L)) * ((1 / (gamma0 * idealSurvivalProd (zStar D))) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ))) ≤
              (3 * S_A0 / (2 * τ * L)) * ((C_surv * L ^ 16) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ))) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
          have hC : (3 * η / (τ * L)) * ((3 * S_A0 / (2 * τ * L)) * ((1 / (gamma0 * idealSurvivalProd (zStar D))) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)))) ≤
              1 * ((3 * S_A0 / (2 * τ * L)) * ((C_surv * L ^ 16) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)))) :=
            mul_le_mul h3η_le1 hB (by positivity) (by norm_num)
          linarith
      _ = M_eff * (3 * S_A0 / (2 * τ * L)) * ((3 * η / (τ * L)) * (B_tot + E_ρ)) +
            (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
          rw [one_mul, mul_assoc C_surv, hL84, hstep_L85]
  -- Piece 2: replace `harmanSiftSum` in `Frozen_int` by `C_w * ρ m` using `hsieve M_int`, then replace `ρ m` by `idealTypeIDensityMul m`.
  set Main_int_id : ℝ := M_eff * ∑ m ∈ M_int, idealTypeIDensityMul m * convDensitySum A0 (v_lo / (m : ℝ))
  have hsieve_int : |Frozen_int - Main_int_id| ≤
      M_eff * (3 * S_A0 / (2 * τ * L)) * E_ρ +
      (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
    set Main_int_ρ : ℝ := M_eff * ∑ m ∈ M_int, ρ m * convDensitySum A0 (v_lo / (m : ℝ))
    have hsplit_2 : Frozen_int - Main_int_id = (Frozen_int - Main_int_ρ) + (Main_int_ρ - Main_int_id) := by ring
    rw [hsplit_2]
    have htri := abs_add_le (Frozen_int - Main_int_ρ) (Main_int_ρ - Main_int_id)
    have hpartA : |Frozen_int - Main_int_ρ| ≤
        (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
      have hrew : Main_int_ρ = ∑ m ∈ M_int, (C_w * ρ m) * zStarModelRealWeight A0 D (v_lo / (m : ℝ)) := by
        dsimp only [Main_int_ρ, M_eff, zStarModelRealWeight]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hrew]; dsimp only [Frozen_int]; rw [← Finset.sum_sub_distrib]
      have hL84 : L ^ 16 * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) = (N : ℝ) ^ 2 / L ^ (84 : ℝ) := by
        have h16 : L ^ (16 : ℕ) = L ^ (16 : ℝ) := (Real.rpow_natCast L 16).symm
        have h100 : L ^ (100 : ℝ) = L ^ (16 : ℝ) * L ^ (84 : ℝ) := by
          rw [← Real.rpow_add hLpos]; norm_num
        rw [h16, h100]
        field_simp [(Real.rpow_pos_of_pos hLpos 16).ne', (Real.rpow_pos_of_pos hLpos 84).ne']
      calc |∑ m ∈ M_int, (harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) *
              zStarModelRealWeight A0 D (v_lo / (m : ℝ)) -
              (C_w * ρ m) * zStarModelRealWeight A0 D (v_lo / (m : ℝ)))|
          ≤ ∑ m ∈ M_int, |(harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m) *
              zStarModelRealWeight A0 D (v_lo / (m : ℝ))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
            rw [← sub_mul]
        _ ≤ ∑ m ∈ M_int, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m| *
              ((3 * S_A0 / (2 * τ * L)) * (C_surv * L ^ 16)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have ⟨hm_sub, _, hm_hi⟩ := Finset.mem_filter.mp hm
            have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hd_ge : D ≤ v_lo / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by have := (le_div_iff₀ hDpos).mp hm_hi; linarith)
            have hconv := hconv_ub _ hd_ge
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            unfold zStarModelRealWeight
            rw [abs_of_nonneg (div_nonneg hconv.1 hsurv_pos.le), div_eq_mul_inv, ← one_div]
            exact mul_le_mul hconv.2 hinv_surv (by positivity) (by positivity)
        _ = (∑ m ∈ M_int, |harmanSiftSum (3 * N ^ 3 / m) (fun d => w (m * d)) (zStar D) - C_w * ρ m|) *
              ((3 * S_A0 / (2 * τ * L)) * (C_surv * L ^ 16)) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) * ((3 * S_A0 / (2 * τ * L)) * (C_surv * L ^ 16)) :=
            mul_le_mul_of_nonneg_right (hsieve M_int (Finset.filter_subset _ _)) (by positivity)
        _ = (3 * S_A0 / (2 * τ * L)) * (C_surv * (L ^ 16 * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)))) := by ring
        _ = (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by rw [hL84, hstep_L85]
    have hpartB : |Main_int_ρ - Main_int_id| ≤ M_eff * (3 * S_A0 / (2 * τ * L)) * E_ρ := by
      dsimp only [Main_int_ρ, Main_int_id]
      rw [← mul_sub, abs_mul, abs_of_nonneg hMeff_nn, ← Finset.sum_sub_distrib, mul_assoc M_eff]
      refine mul_le_mul_of_nonneg_left ?_ hMeff_nn
      calc |∑ m ∈ M_int, (ρ m * convDensitySum A0 (v_lo / (m : ℝ)) -
              idealTypeIDensityMul m * convDensitySum A0 (v_lo / (m : ℝ)))|
          ≤ ∑ m ∈ M_int, |(ρ m - idealTypeIDensityMul m) * convDensitySum A0 (v_lo / (m : ℝ))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
            rw [← sub_mul]
        _ ≤ ∑ m ∈ M_int, |ρ m - idealTypeIDensityMul m| * (3 * S_A0 / (2 * τ * L)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have ⟨hm_sub, _, hm_hi⟩ := Finset.mem_filter.mp hm
            have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hd_ge : D ≤ v_lo / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by have := (le_div_iff₀ hDpos).mp hm_hi; linarith)
            have hconv := hconv_ub _ hd_ge
            rw [abs_mul, abs_of_nonneg hconv.1]
            exact mul_le_mul_of_nonneg_left hconv.2 (abs_nonneg _)
        _ = (3 * S_A0 / (2 * τ * L)) * ∑ m ∈ M_int, |ρ m - idealTypeIDensityMul m| := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (3 * S_A0 / (2 * τ * L)) * E_ρ :=
            mul_le_mul_of_nonneg_left
              (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _) hρ_diff)
              (by positivity)
    linarith
  -- Piece 4: compare `Main_int_id` with `M_eff * roughMainH A0 M_set D v_lo` (missing `M_bd1`).
  have hmain_diff : |Main_int_id - M_eff * roughMainH A0 M_set D v_lo| ≤
      M_eff * (3 * S_A0 / (2 * τ * L)) * E_bd := by
    have hfilt_eq : M_set.filter (fun m : ℕ => v_lo / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ v_lo / D) =
        M_int ∪ M_bd1 := by
      ext m; simp only [M_int, M_bd1, M_sub, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hlo, hhi⟩
        have hm_X : (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D :=
          le_trans hhi (div_le_div_of_nonneg_right (le_trans hv_le hvhi_X) hDpos.le)
        by_cases hcmp : (m : ℝ) ≤ v_hi / (2 * D)
        · exact Or.inr ⟨⟨hm, hm_X⟩, hlo, hcmp⟩
        · push Not at hcmp; exact Or.inl ⟨⟨hm, hm_X⟩, hcmp, hhi⟩
      · rintro (⟨⟨hm, _⟩, h1, h2⟩ | ⟨⟨hm, _⟩, h1, h2⟩)
        · have hvlo_le_vhi' : v_lo / (2 * D) ≤ v_hi / (2 * D) := div_le_div_of_nonneg_right hv_le (by positivity)
          exact ⟨hm, lt_of_le_of_lt hvlo_le_vhi' h1, h2⟩
        · exact ⟨hm, h1, le_trans h2 hvhi_le_2vlo⟩
    dsimp only [Main_int_id, roughMainH]
    rw [hfilt_eq, Finset.sum_union hdisj_1i.symm, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub,
      abs_neg, abs_mul, abs_of_nonneg hMeff_nn, mul_assoc M_eff]
    refine mul_le_mul_of_nonneg_left ?_ hMeff_nn
    have hnn_bd1 : 0 ≤ ∑ m ∈ M_bd1, idealTypeIDensityMul m * convDensitySum A0 (v_lo / (m : ℝ)) := by
      refine Finset.sum_nonneg fun m hm => ?_
      have ⟨hm_sub, _, hm_hi⟩ := Finset.mem_filter.mp hm
      have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hd_ge : D ≤ v_lo / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by
        have := (le_div_iff₀ hDpos).mp (le_trans hm_hi hvhi_le_2vlo); linarith)
      exact mul_nonneg (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
        (hconv_ub _ hd_ge).1
    rw [abs_of_nonneg hnn_bd1]
    calc ∑ m ∈ M_bd1, idealTypeIDensityMul m * convDensitySum A0 (v_lo / (m : ℝ))
        ≤ ∑ m ∈ M_bd1, idealTypeIDensityMul m * (3 * S_A0 / (2 * τ * L)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have ⟨hm_sub, _, hm_hi⟩ := Finset.mem_filter.mp hm
          have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hd_ge : D ≤ v_lo / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by
            have := (le_div_iff₀ hDpos).mp (le_trans hm_hi hvhi_le_2vlo); linarith)
          exact mul_le_mul_of_nonneg_left (hconv_ub _ hd_ge).2
            (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      _ = (3 * S_A0 / (2 * τ * L)) * ∑ m ∈ M_bd1, idealTypeIDensityMul m := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (3 * S_A0 / (2 * τ * L)) * E_bd := mul_le_mul_of_nonneg_left hbd1_id (by positivity)
  -- Final triangle inequality across all 4 pieces!
  rw [hsum_split]
  have hrew_all : (∑ m ∈ M_int, term_m m) + (∑ m ∈ M_bd1 ∪ M_bd2, term_m m) -
        M_eff * roughMainH A0 M_set D v_lo =
      ((∑ m ∈ M_int, term_m m) - Frozen_int) + (Frozen_int - Main_int_id) +
        (Main_int_id - M_eff * roughMainH A0 M_set D v_lo) + (∑ m ∈ M_bd1 ∪ M_bd2, term_m m) := by ring
  rw [hrew_all]
  have ht1 := abs_add_le (((∑ m ∈ M_int, term_m m) - Frozen_int) + (Frozen_int - Main_int_id) +
      (Main_int_id - M_eff * roughMainH A0 M_set D v_lo)) (∑ m ∈ M_bd1 ∪ M_bd2, term_m m)
  have ht2 := abs_add_le (((∑ m ∈ M_int, term_m m) - Frozen_int) + (Frozen_int - Main_int_id))
      (Main_int_id - M_eff * roughMainH A0 M_set D v_lo)
  have ht3 := abs_add_le ((∑ m ∈ M_int, term_m m) - Frozen_int) (Frozen_int - Main_int_id)
  rw [abs_of_nonneg hbd_bound.1] at ht1
  linarith [show M_eff * (3 * S_A0 / (2 * τ * L)) *
        ((3 * η / (τ * L)) * (B_tot + E_ρ) + 3 * E_bd + 2 * E_ρ) +
      (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) =
      (M_eff * (3 * S_A0 / (2 * τ * L)) * ((3 * η / (τ * L)) * (B_tot + E_ρ)) +
        (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) +
      (M_eff * (3 * S_A0 / (2 * τ * L)) * E_ρ +
        (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) +
      (M_eff * (3 * S_A0 / (2 * τ * L)) * E_bd) +
      (M_eff * (3 * S_A0 / (2 * τ * L)) * (2 * E_bd + E_ρ) +
        (3 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) by ring]


end

end HeathBrown2001
