import Mathlib
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceLemma5Grid
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceSobolevAndMoment
/-
Source module: Conjectures.Goldbach.KcDeviationProgressionThreshold.TranslatedGrid
Published main commit: 89752ab307bd3451d71108d846c2b5a29343bb46
Original SHA256: b4ce85d2088bf33b30eb6d8ded071dc3fc45f8d4ae57e21478e6ec145d6c33e8
Change: task-private module imports and LF delivery only. Original declarations and attribution are retained.
-/

/-!
# Translated Grid L2 Bound (Lemma 7)

Proves Lemma 7 of Karalis & Cleveland (2026-12-07):
for `3 ≤ N`, `1 ≤ k`, `k ≤ h ≤ N`, and `β : ℝ`,
`∑ j ∈ Finset.range k, ∫ t in -(1/h)..(1/h), ‖D (β + j/k + t)‖^2 ≤ C * N * √(k/h) * (log(3N))^2`,
where `D x = F x - J x` is the discrepancy between the exponential Mangoldt sum and the
major-arc model `arcModel N Q Q (majorProfile N)` with `Q = ⌊√(N/3)⌋`.
-/

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle AddCircle

/-- The major-arc cutoff `Q = ⌊√(N / 3)⌋`. -/
noncomputable def arcQ (N : ℝ) : ℕ := Nat.floor (Real.sqrt (N / 3))

/-- The circle discrepancy `D(x) = F(x) - J(x)` for `Q = ⌊√(N / 3)⌋`. -/
noncomputable def circleDiscrepancy (N : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (mangoldtWeight N) x -
    arcModel N (arcQ N) (arcQ N) (majorProfile N) x

lemma arcQ_ge_one {N : ℝ} (hN : 3 ≤ N) : 1 ≤ arcQ N := by
  unfold arcQ
  rw [Nat.one_le_floor_iff]
  have h1 : (1 : ℝ) ≤ N / 3 := by linarith
  have := Real.sqrt_le_sqrt h1
  simpa using this

lemma arcQ_le_sqrt {N : ℝ} (hN : 3 ≤ N) : (arcQ N : ℝ) ≤ Real.sqrt (N / 3) :=
  Nat.floor_le (Real.sqrt_nonneg _)

lemma sqrt_div_two_le_arcQ {N : ℝ} (hN : 3 ≤ N) : Real.sqrt (N / 3) / 2 ≤ (arcQ N : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (N / 3) := by
    have : (1 : ℝ) ≤ N / 3 := by linarith
    simpa using Real.sqrt_le_sqrt this
  have hlt : Real.sqrt (N / 3) < (arcQ N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge1 : (1 : ℝ) ≤ (arcQ N : ℝ) := by exact_mod_cast arcQ_ge_one hN
  linarith

lemma two_mul_arcQ_sq_lt {N : ℝ} (hN : 3 ≤ N) :
    2 * (arcQ N : ℝ) * (arcQ N : ℝ) < N := by
  have hle := arcQ_le_sqrt hN
  have hsq : (arcQ N : ℝ) * (arcQ N : ℝ) ≤ N / 3 := by
    have h1 := mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ N / 3)] at h1
  linarith

lemma arcQ_le_N {N : ℝ} (hN : 3 ≤ N) : (arcQ N : ℝ) ≤ N := by
  have hle := arcQ_le_sqrt hN
  have h1 : Real.sqrt (N / 3) ≤ N := by
    have hN0 : 0 ≤ N := by linarith
    have hsq : N / 3 ≤ N ^ 2 := by nlinarith
    calc Real.sqrt (N / 3) ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hsq
      _ = N := Real.sqrt_sq hN0
  linarith

/-- Elementary bound `v / φ(v) ≤ 2 * log (3 * N)` for `1 ≤ v ≤ N` and `3 ≤ N`,
via the telescoping product `∏_{k=0}^{ω-1} (k+2)/(k+1) = ω + 1`. -/
lemma totient_ratio_le_two_log {v : ℕ} (hv : 1 ≤ v) {N : ℝ} (hN : 3 ≤ N) (hvN : (v : ℝ) ≤ N) :
    (v : ℝ) / (v.totient : ℝ) ≤ 2 * Real.log (3 * N) := by
  have hv0 : v ≠ 0 := by omega
  have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  -- Step 1: v / φ(v) = ∏ p ∈ v.primeFactors, (p : ℝ) / (p - 1)
  have htot : (v.totient : ℝ) = (v : ℝ) * ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors v)
    push_cast at hq
    exact hq
  -- Rewrite ratio as product of p / (p - 1)
  have hratio : (v : ℝ) / (v.totient : ℝ) =
      ∏ p ∈ v.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv0
    have hprod_ne : (∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hinv : (∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
        ∏ p ∈ v.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [htot, div_mul_eq_div_div, div_self hvR, one_div, hinv]
  -- Step 2: ∏ p ∈ S, p / (p - 1) ≤ S.card + 1 for any finite set S of naturals ≥ 2
  have hprod_le_card : ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
    intro S hS
    -- Sort S in increasing order via Finset.orderEmbOfFin
    let n := S.card
    let e := S.orderEmbOfFin rfl
    have he_ge : ∀ i : Fin n, i.1 + 2 ≤ e i := by
      intro ⟨i, hi⟩
      induction i with
      | zero =>
        exact hS (e ⟨0, hi⟩) (S.orderEmbOfFin_mem rfl ⟨0, hi⟩)
      | succ i ih =>
        have hi' : i < n := Nat.lt_of_succ_lt hi
        have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp [Fin.lt_def])
        have hprev := ih hi'
        dsimp only at hlt hprev ⊢
        omega
    have hprod_eq : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ i : Fin n, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
      rw [← Finset.prod_image (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
        (g := fun i : Fin n => e i) (fun a _ b _ h => e.injective h)]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hrange := S.range_orderEmbOfFin rfl
        have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [hrange]
        exact this
      · rintro ⟨i, rfl⟩
        exact S.orderEmbOfFin_mem rfl i
    rw [hprod_eq]
    have hterm_le : ∀ i : Fin n,
        ((e i : ℝ) / ((e i : ℝ) - 1)) ≤ ((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
      intro i
      have hge : (i.1 + 2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
      have h1 : (0 : ℝ) < (i.1 + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (e i : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ h2 h1]
      push_cast
      nlinarith
    have hle1 : ∏ i : Fin n, ((e i : ℝ) / ((e i : ℝ) - 1)) ≤
        ∏ i : Fin n, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => hterm_le i)
      have hge : (2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast hS (e i) (S.orderEmbOfFin_mem rfl i)
      exact div_nonneg (by linarith) (by linarith)
    have htelescope : ∏ i : Fin n, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by
      rw [Fin.prod_univ_eq_prod_range (fun k => ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) n]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        push_cast
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]
        ring
    linarith
  -- Step 3: 2 ^ v.primeFactors.card ≤ v, hence card ≤ 2 * log v
  have hpow_le : (2 : ℕ) ^ v.primeFactors.card ≤ v := by
    calc (2 : ℕ) ^ v.primeFactors.card
        = ∏ _p ∈ v.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ v.primeFactors, p :=
          Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ v := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd v)
  have hcard_le : (v.primeFactors.card : ℝ) + 1 ≤ 2 * Real.log (3 * N) := by
    have hpowR : (2 : ℝ) ^ v.primeFactors.card ≤ (v : ℝ) := by exact_mod_cast hpow_le
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ v.primeFactors.card) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcard_logv : (v.primeFactors.card : ℝ) ≤ 2 * Real.log (v : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) v.primeFactors.card]
    have hlogv : Real.log (v : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hv) hvN
    have hlog3 : Real.log (3 * N) = Real.log 3 + Real.log N :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog3_ge : (1 : ℝ) ≤ Real.log 3 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    linarith
  rw [hratio]
  exact (hprod_le_card v.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
    hcard_le

/-- Surjectivity of `ZMod.unitsMap` for `v ∣ q`. -/
private lemma zmod_unitsMap_surjective {q v : ℕ} [NeZero q] [NeZero v] (hd : v ∣ q) :
    Function.Surjective (ZMod.unitsMap hd) := by
  intro w
  let c : ℕ := (w : ZMod v).val
  have hc_cop : c.Coprime v := by
    have h := (ZMod.isUnit_iff_coprime c v).mp (by
      simpa [c] using w.isUnit)
    exact h
  let z : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ c), p
  let m : ℕ := c + v * z
  have hm_cop : m.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m q)
    have hpq : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_right m q)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
    by_cases hpc : p ∣ c
    · -- p ∣ c and p ∣ c + v * z => p ∣ v * z
      have hpvz : p ∣ v * z := (Nat.dvd_add_right hpc).mp hpm
      rcases hp.dvd_mul.mp hpvz with hpv | hpz
      · -- p ∣ c and p ∣ v contradicts c.Coprime v
        have h1 : p ∣ Nat.gcd c v := Nat.dvd_gcd hpc hpv
        rw [hc_cop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      · -- p ∣ z means p divides some r ∈ filter (¬ r ∣ c)
        have hdvd_prod : ∀ (s : Finset ℕ), p ∣ ∏ r ∈ s, r → ∃ r ∈ s, p ∣ r := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hp.ne_one
          | @insert r s hr ih =>
            intro h
            rw [Finset.prod_insert hr] at h
            rcases hp.dvd_mul.mp h with h1 | h2
            · exact ⟨r, Finset.mem_insert_self r s, h1⟩
            · obtain ⟨x, hx, hpx⟩ := ih h2
              exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
        obtain ⟨r, hr, hpr⟩ := hdvd_prod _ hpz
        rw [Finset.mem_filter] at hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr.1
        have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr
        exact hr.2 (heq ▸ hpc)
    · -- ¬ p ∣ c => p ∣ z => p ∣ v * z => p ∣ c, contradiction
      have hpz : p ∣ z := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_mem, hpc⟩)
      have hpvz : p ∣ v * z := dvd_mul_of_dvd_right hpz v
      exact hpc ((Nat.dvd_add_left hpvz).mp hpm)
  have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm_cop
  obtain ⟨u, hu⟩ := hm_unit
  refine ⟨u, ?_⟩
  apply Units.ext
  have hcast : ((ZMod.unitsMap hd u : (ZMod v)ˣ) : ZMod v) = ZMod.castHom hd (ZMod v) (u : ZMod q) :=
    rfl
  rw [hcast, hu]
  have hmv : ZMod.castHom hd (ZMod v) (m : ZMod q) = (m : ZMod v) := map_natCast _ m
  rw [hmv]
  dsimp only [m]
  push_cast
  simp [c]

/-- Reducing `ramanujanCoeff q a` to lowest terms `v = q / gcd q a` gives `μ(v) / φ(v)`. -/
lemma ramanujanCoeff_eq_reduced (q a : ℕ) [NeZero q] :
    let g := Nat.gcd q a
    let v := q / g
    ramanujanCoeff q a = ((moebius v : ℤ) : ℂ) / (v.totient : ℂ) := by
  classical
  dsimp only
  set g := Nat.gcd q a
  set v := q / g
  set a' := a / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (NeZero.pos q)
  have hgv : v * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q a)
  have hga : a' * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right q a)
  have hv_dvd : v ∣ q := ⟨g, hgv.symm⟩
  have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd (NeZero.pos q)
  haveI : NeZero v := ⟨hv_pos.ne'⟩
  have ha'_cop : a'.Coprime v := by
    have h := Nat.coprime_div_gcd_div_gcd hg_pos
    exact h.symm
  -- Rewrite ramanujanCoeff q a as average over (ZMod q)ˣ
  have hphase : ∀ u : (ZMod q)ˣ,
      rationalAdditivePhase q a (u : ZMod q) =
      rationalAdditivePhase v a' ((ZMod.unitsMap hv_dvd u : (ZMod v)ˣ) : ZMod v) := by
    intro u
    have hu_val : (u : ZMod q) = (((u : ZMod q).val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val _).symm
    have hmap_val : ((ZMod.unitsMap hv_dvd u : (ZMod v)ˣ) : ZMod v) =
        (((u : ZMod q).val : ℕ) : ZMod v) := by
      change ZMod.castHom hv_dvd (ZMod v) (u : ZMod q) = _
      conv_lhs => rw [hu_val]
      exact map_natCast _ _
    rw [hu_val, hmap_val, rationalAdditivePhase_nat, rationalAdditivePhase_nat]
    congr 1
    have hg_ne : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hv_ne : (v : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hq_eq : (q : ℂ) = (v : ℂ) * (g : ℂ) := by exact_mod_cast hgv.symm
    have ha_eq : (a : ℂ) = (a' : ℂ) * (g : ℂ) := by exact_mod_cast hga.symm
    rw [hq_eq, ha_eq]
    field_simp [hg_ne, hv_ne]
  -- Group the sum over (ZMod q)ˣ by fibers of the surjective homomorphism ZMod.unitsMap hv_dvd
  let f : (ZMod q)ˣ →* (ZMod v)ˣ := ZMod.unitsMap hv_dvd
  have hsurj : Function.Surjective f := zmod_unitsMap_surjective hv_dvd
  have hfiber_card : ∀ w : (ZMod v)ˣ,
      (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w)).card =
      (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = 1)).card := by
    intro w
    obtain ⟨u0, hu0⟩ := hsurj w
    refine Finset.card_bij (fun u _ => u0⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hu0, hu.2, inv_mul_cancel]
    · intro u1 _ u2 _ h
      exact mul_left_cancel h
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨u0 * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      rw [map_mul, hu0, hk.2, mul_one]
  set K := (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = 1)).card
  have hcard_rel : q.totient = v.totient * K := by
    have h1 : Fintype.card (ZMod q)ˣ =
        ∑ w : (ZMod v)ˣ, (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun u : (ZMod q)ˣ => f u) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
    simp_rw [hfiber_card] at h1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient] at h1
    exact h1
  have hK_pos : 0 < K := by
    have hq_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, mul_zero] at hcard_rel
    omega
  have hsum_eq :
      (∑ u : (ZMod q)ˣ, rationalAdditivePhase q a (u : ZMod q)) =
      (K : ℂ) * ∑ w : (ZMod v)ˣ, rationalAdditivePhase v a' (w : ZMod v) := by
    simp_rw [hphase]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : (ZMod q)ˣ => f u)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ w : (ZMod v)ˣ,
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
          rationalAdditivePhase v a' ((ZMod.unitsMap hv_dvd u : (ZMod v)ˣ) : ZMod v) =
        (K : ℂ) * rationalAdditivePhase v a' (w : ZMod v) := by
      intro w
      calc ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
              rationalAdditivePhase v a' ((ZMod.unitsMap hv_dvd u : (ZMod v)ˣ) : ZMod v)
          = ∑ _u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w),
              rationalAdditivePhase v a' (w : ZMod v) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            change rationalAdditivePhase v a' ((f u : (ZMod v)ˣ) : ZMod v) = _; rw [(Finset.mem_filter.mp hu).2]
        _ = ((Finset.univ.filter (fun u : (ZMod q)ˣ => f u = w)).card : ℂ) *
              rationalAdditivePhase v a' (w : ZMod v) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (K : ℂ) * rationalAdditivePhase v a' (w : ZMod v) := by rw [hfiber_card w]
    simp_rw [hfib]
    rw [← Finset.mul_sum]
  -- Now compare ramanujanCoeff q a with ramanujanCoeff v a'
  have hcoeff_eq : ramanujanCoeff q a = ramanujanCoeff v a' := by
    unfold ramanujanCoeff charCoefficient
    have h1 : ∀ (m : ℕ) [NeZero m] (b : ℕ),
        (∑ u : (ZMod m)ˣ, rationalAdditivePhase m b (u : ZMod m) *
          starRingEnd ℂ ((1 : DirichletCharacter ℂ m) (u : ZMod m))) =
        ∑ u : (ZMod m)ˣ, rationalAdditivePhase m b (u : ZMod m) := by
      intro m _ b
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MulChar.one_apply (Units.isUnit u), map_one, mul_one]
    rw [h1 q a, h1 v a', hsum_eq]
    have hq_cast : (q.totient : ℂ) = (v.totient : ℂ) * (K : ℂ) := by exact_mod_cast hcard_rel
    have hK_ne : (K : ℂ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    have hv_ne : (v.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hv_pos).ne'
    rw [hq_cast]
    field_simp [hK_ne, hv_ne]
  rw [hcoeff_eq]
  exact ramanujanCoeff_eq_moebius_div_totient v a' ha'_cop

/-- Measurability of `arcCoordinate i` on `AddCircle 1`. -/
private lemma measurable_arcCoordinate (i : ℕ × ℕ) :
    Measurable (arcCoordinate i) := by
  unfold arcCoordinate
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 : Measurable (fun x : AddCircle (1 : ℝ) => x - (arcCenter i : AddCircle (1 : ℝ))) :=
    measurable_id.sub measurable_const
  have h2 : Measurable (AddCircle.equivIoc (1 : ℝ) (-1 / 2)) :=
    (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable
  exact measurable_subtype_coe.comp (h2.comp h1)

/-- Measurability of `arcModel N (arcQ N) (arcQ N) (majorProfile N)`. -/
lemma measurable_arcModel_majorProfile {N : ℝ} (hN : 0 < N) (P : ℝ) (Q : ℕ) :
    Measurable (arcModel N P Q (majorProfile N)) := by
  unfold arcModel
  refine Finset.measurable_sum _ fun i _ => ?_
  unfold arcTerm
  have hc : Measurable (arcCoordinate i) := measurable_arcCoordinate i
  have hset : MeasurableSet {x : AddCircle (1 : ℝ) | |arcCoordinate i x| ≤ arcWidth N P i.1} :=
    measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
  exact Measurable.ite hset ((majorProfile_continuous hN i.1).measurable.comp hc) measurable_const

/-- Pointwise bound on `majorProfile N q b`: `‖majorProfile N q b‖ ≤ N`. -/
private lemma norm_majorProfile_le_N {N : ℝ} (hN : 0 < N) {q : ℕ} (hq : 1 ≤ q) (b : ℝ) :
    ‖majorProfile N q b‖ ≤ N := by
  unfold majorProfile
  rw [norm_div, norm_div]
  have hμ : ‖((moebius q : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le q
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφn : ‖(q.totient : ℂ)‖ = (q.totient : ℝ) := by simp
  have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I‖ := by
    have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I).re = N⁻¹ := by
      simp [Complex.mul_re]
    calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I).re| := by
          rw [hre, abs_of_pos (inv_pos.mpr hN)]
      _ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  rw [hφn]
  have hnum : ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hden_pos : 0 < ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I‖ :=
    lt_of_lt_of_le (inv_pos.mpr hN) hden
  calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
        ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I‖
      ≤ 1 / N⁻¹ := by
        exact div_le_div₀ zero_le_one hnum (inv_pos.mpr hN) hden
    _ = N := by simp

/-- Pointwise bound on `arcModel N (arcQ N) (arcQ N) (majorProfile N)`. -/
private lemma norm_arcModel_le_N {N : ℝ} (hN : 3 ≤ N) (x : AddCircle (1 : ℝ)) :
    ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ≤ N := by
  have hN0 : 0 < N := by linarith
  have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
  have hsmall := two_mul_arcQ_sq_lt hN
  by_cases h : ∃ i ∈ majorArcIndices (arcQ N), |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1
  · obtain ⟨i, hi, hmem⟩ := h
    rw [arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi hmem]
    have hi1 : 1 ≤ i.1 := by
      have := (Finset.mem_filter.mp hi).1
      exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
    exact norm_majorProfile_le_N hN0 hi1 _
  · push Not at h
    rw [arcModel_eq_zero_of_not_mem (majorProfile N) x h, norm_zero]
    linarith

/-- Any bounded measurable function `G : AddCircle 1 → ℝ` is interval integrable on `[a, b]`
after composing with `t ↦ (α + t : AddCircle 1)`. -/
private lemma intervalIntegrable_of_bounded_measurable {G : AddCircle (1 : ℝ) → ℝ}
    (hGm : Measurable G) {M : ℝ} (hGb : ∀ x, |G x| ≤ M) (α a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => G ((α + t : ℝ) : AddCircle (1 : ℝ))) volume a b := by
  have hm : Measurable (fun t : ℝ => G ((α + t : ℝ) : AddCircle (1 : ℝ))) :=
    hGm.comp ((QuotientAddGroup.continuous_mk).measurable.comp (measurable_const.add measurable_id))
  refine (intervalIntegrable_const (c := M) (μ := volume) (a := a) (b := b)).mono_fun'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  simpa [Real.norm_eq_abs] using hGb _

/-- Multiplicity bound (27): for `1 ≤ k ≤ h` and nonnegative bounded measurable `G : AddCircle 1 → ℝ`,
`∑ j ∈ range k, ∫ t in -(1/h)..(1/h), G (β + j/k + t) ≤ 2 * ∫ x, G x ∂haarAddCircle`. -/
private lemma grid_multiplicity_bound {G : AddCircle (1 : ℝ) → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {M : ℝ} (hGb : ∀ x, G x ≤ M)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hkh : (k : ℝ) ≤ h) (β : ℝ) :
    ∑ j ∈ Finset.range k,
      ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≤
      2 * ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hh0 : 0 < h := lt_of_lt_of_le hk0 hkh
  have hinv_le : 1 / h ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk0 hkh
  have hGb_abs : ∀ x, |G x| ≤ M := fun x => by rw [abs_of_nonneg (hG0 x)]; exact hGb x
  have hint_g (α a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => G ((α + t : ℝ) : AddCircle (1 : ℝ))) volume a b :=
    intervalIntegrable_of_bounded_measurable hGm hGb_abs α a b
  -- Step 1: enlarge [-1/h, 1/h] to [-1/k, 1/k] for each j
  have hstep1 (j : ℕ) :
      ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≤
      ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) (-(1 / h)))
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / h)) (1 / h))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) (1 / h))
      (hint_g (β + (j : ℝ) / (k : ℝ)) (1 / h) (1 / (k : ℝ)))
    have ha : 0 ≤ ∫ t in -(1 / (k : ℝ))..-(1 / h),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hG0 _)
    have hb : 0 ≤ ∫ t in (1 / h)..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg hinv_le (fun _ _ => hG0 _)
    linarith
  -- Step 2: split [-1/k, 1/k] = [-1/k, 0] + [0, 1/k] and sum adjacent intervals
  have hunit (α : ℝ) :
      ∫ y in α..(α + 1), G (y : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hper : Function.Periodic (fun y : ℝ => G (y : AddCircle (1 : ℝ))) 1 := by
      intro y
      change G ((y + 1 : ℝ) : AddCircle (1 : ℝ)) = G (y : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add_period]
    rw [hper.intervalIntegral_add_eq α 0, zero_add,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have h3 := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)) (f := G)
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol]
    simpa [zero_add] using h3
  have hpos_sum :
      ∑ j ∈ Finset.range k,
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hshift (j : ℕ) :
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
        ∫ y in (β + (j : ℝ) / (k : ℝ))..(β + ((j + 1 : ℕ) : ℝ) / (k : ℝ)),
          G (y : AddCircle (1 : ℝ)) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun y : ℝ => G (y : AddCircle (1 : ℝ))) (β + (j : ℝ) / (k : ℝ))
        (a := 0) (b := 1 / (k : ℝ))
      rw [h]
      congr 1
      · ring
      · push_cast; field_simp [hk0.ne']; ring
    simp_rw [hshift]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => β + (j : ℝ) / (k : ℝ))
      (fun j _ => by
        simpa using hint_g 0 (β + (j : ℝ) / (k : ℝ)) (β + ((j + 1 : ℕ) : ℝ) / (k : ℝ)))]
    have h0 : β + ((0 : ℕ) : ℝ) / (k : ℝ) = β := by simp
    have hk1 : β + (k : ℝ) / (k : ℝ) = β + 1 := by field_simp [hk0.ne']
    rw [h0, hk1, hunit β]
  have hneg_sum :
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hshift (j : ℕ) :
        ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
        ∫ y in ((β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))..((β - 1 / (k : ℝ)) + ((j + 1 : ℕ) : ℝ) / (k : ℝ)),
          G (y : AddCircle (1 : ℝ)) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun y : ℝ => G (y : AddCircle (1 : ℝ))) (β + (j : ℝ) / (k : ℝ))
        (a := -(1 / (k : ℝ))) (b := 0)
      rw [h]
      congr 1
      · ring
      · push_cast; field_simp [hk0.ne']; ring
    simp_rw [hshift]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))
      (fun j _ => by
        simpa using hint_g 0 ((β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))
          ((β - 1 / (k : ℝ)) + ((j + 1 : ℕ) : ℝ) / (k : ℝ)))]
    have h0 : (β - 1 / (k : ℝ)) + ((0 : ℕ) : ℝ) / (k : ℝ) = β - 1 / (k : ℝ) := by simp
    have hk1 : (β - 1 / (k : ℝ)) + (k : ℝ) / (k : ℝ) = (β - 1 / (k : ℝ)) + 1 := by
      field_simp [hk0.ne']
    rw [h0, hk1, hunit (β - 1 / (k : ℝ))]
  have hsplit (j : ℕ) :
      ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      (∫ t in -(1 / (k : ℝ))..(0 : ℝ),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) +
      (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) 0)
      (hint_g (β + (j : ℝ) / (k : ℝ)) 0 (1 / (k : ℝ)))
  calc ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))
      ≤ ∑ j ∈ Finset.range k,
          ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
        Finset.sum_le_sum (fun j _ => hstep1 j)
    _ = ∑ j ∈ Finset.range k,
          ((∫ t in -(1 / (k : ℝ))..(0 : ℝ),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) +
           (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)))) := by
        refine Finset.sum_congr rfl fun j _ => hsplit j
    _ = (∑ j ∈ Finset.range k,
          ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) +
        (∑ j ∈ Finset.range k,
          ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) :=
        Finset.sum_add_distrib
    _ = 2 * ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
        rw [hneg_sum, hpos_sum]; ring

/-- Integral over `{x : V < ‖J x‖}` of `‖D x‖^2` bounded via Lemma 5. -/
private lemma large_J_level_set_bound
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N V : ℝ), 3 ≤ N → 0 < V →
      ∫ x : AddCircle (1 : ℝ),
        (if V < ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ then
          ‖circleDiscrepancy N x‖ ^ 2 else 0) ∂haarAddCircle ≤
        C * N ^ 2 * (Real.log (3 * N)) ^ 4 / V ^ 2 := by
  obtain ⟨C5, hC5, hlem5⟩ := lemma5_additive_grid_l2 hGRH
  refine ⟨2 * C5, by positivity, ?_⟩
  intro N V hN hV
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
  have hsmall := two_mul_arcQ_sq_lt hN
  have hQN := arcQ_le_N hN
  set L := Real.log (3 * N)
  have hL0 : 0 < L := by
    have h1 : (1 : ℝ) < 3 * N := by linarith
    exact Real.log_pos h1
  let G : AddCircle (1 : ℝ) → ℝ := fun x =>
    if V < ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ then
      ‖circleDiscrepancy N x‖ ^ 2 else 0
  -- Decompose G as sum over majorArcIndices (arcQ N) of indicator on each arc
  let Gi : ℕ × ℕ → AddCircle (1 : ℝ) → ℝ := fun i x =>
    if |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1 ∧
        V < ‖majorProfile N i.1 (arcCoordinate i x)‖ then
      ‖circleDiscrepancy N x‖ ^ 2 else 0
  have hG_eq : ∀ x : AddCircle (1 : ℝ), G x = ∑ i ∈ majorArcIndices (arcQ N), Gi i x := by
    intro x
    by_cases h : ∃ i ∈ majorArcIndices (arcQ N), |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1
    · obtain ⟨i, hi, hmem⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi]
      · dsimp only [G, Gi]
        rw [arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi hmem]
        simp [hmem]
      · intro j hj hne
        have hnot : ¬ |arcCoordinate j x| ≤ arcWidth N (arcQ N) j.1 := by
          intro h'
          exact hne (unique_arc_of_equal_lifts hN0 hQ0 hsmall hj hi h' hmem
            ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
        dsimp only [Gi]
        simp [hnot]
    · push Not at h
      have hJ0 : arcModel N (arcQ N) (arcQ N) (majorProfile N) x = 0 :=
        arcModel_eq_zero_of_not_mem (majorProfile N) x h
      have hLHS : G x = 0 := by
        dsimp only [G]
        rw [hJ0, norm_zero, ite_eq_right (not_lt.mpr hV.le)]
      have hRHS : ∑ i ∈ majorArcIndices (arcQ N), Gi i x = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        dsimp only [Gi]
        simp [not_le.mpr (h i hi)]
      rw [hLHS, hRHS]
  -- Integrability of each Gi i
  have hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2) := by
    have hF : Measurable (positiveFrequencySeries (mangoldtWeight N)) :=
      (series_continuous (mangoldtWeight_summable hN1)).measurable
    have hJ := measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N)
    exact ((hF.sub hJ).norm).pow_const 2
  have hD_bd : ∃ M : ℝ, ∀ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ≤ M := by
    let MF : ℝ := ∑' n : ℕ, ‖mangoldtWeight N n‖
    refine ⟨(MF + N) ^ 2, fun x => ?_⟩
    have hF : ‖positiveFrequencySeries (mangoldtWeight N) x‖ ≤ MF := by
      unfold positiveFrequencySeries
      have hs : Summable (fun n : ℕ => ‖mangoldtWeight N n * fourier (n : ℤ) x‖) := by
        simpa [norm_mul] using mangoldtWeight_summable hN1
      refine (norm_tsum_le_tsum_norm hs).trans ?_
      refine hs.tsum_le_tsum (fun n => by simp [norm_mul]) (mangoldtWeight_summable hN1)
    have hJ : ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ≤ N := norm_arcModel_le_N hN x
    have hsub : ‖circleDiscrepancy N x‖ ≤ MF + N := (norm_sub_le _ _).trans (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  obtain ⟨MD, hMD⟩ := hD_bd
  have hGi_int : ∀ i ∈ majorArcIndices (arcQ N), Integrable (Gi i) haarAddCircle := by
    intro i _
    have hc := measurable_arcCoordinate i
    have hs1 : MeasurableSet {x : AddCircle (1 : ℝ) | |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1} :=
      measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
    have hs2 : MeasurableSet {x : AddCircle (1 : ℝ) | V < ‖majorProfile N i.1 (arcCoordinate i x)‖} :=
      measurableSet_lt measurable_const
        ((majorProfile_continuous hN0 i.1).norm.measurable.comp hc)
    have hm : Measurable (Gi i) := Measurable.ite (hs1.inter hs2) hD_meas measurable_const
    refine (integrable_const MD).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Gi]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMD x
    · rw [norm_zero]; exact le_trans (sq_nonneg _) (hMD x)
  have hsum_int :
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle =
      ∑ i ∈ majorArcIndices (arcQ N), ∫ x : AddCircle (1 : ℝ), Gi i x ∂haarAddCircle := by
    simp_rw [hG_eq]
    have hgen : ∀ (s : Finset (ℕ × ℕ)), (∀ i ∈ s, Integrable (Gi i) haarAddCircle) →
        ∫ x : AddCircle (1 : ℝ), (∑ i ∈ s, Gi i x) ∂haarAddCircle =
        ∑ i ∈ s, ∫ x : AddCircle (1 : ℝ), Gi i x ∂haarAddCircle := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert i s hi ih =>
        intro hs
        simp_rw [Finset.sum_insert hi]
        have h1 := hs i (Finset.mem_insert_self i s)
        have h2 : Integrable (fun x => ∑ j ∈ s, Gi j x) haarAddCircle := by
          have hint_sub : ∀ (u : Finset (ℕ × ℕ)), (∀ j ∈ u, Integrable (Gi j) haarAddCircle) →
              Integrable (fun x => ∑ j ∈ u, Gi j x) haarAddCircle := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _; simpa using (integrable_zero _ _ haarAddCircle)
            | @insert a t ha iht =>
              intro hu
              simp_rw [Finset.sum_insert ha]
              exact (hu a (Finset.mem_insert_self a t)).add
                (iht (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
          exact hint_sub s (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        rw [MeasureTheory.integral_add h1 h2, ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]
    exact hgen _ hGi_int
  rw [hsum_int, sum_arcIndices]
  -- Bound each v ∈ Icc 1 (arcQ N)
  set Vmax : ℕ := Nat.floor (2 * N * L / V)
  have hterm_zero : ∀ v ∈ Finset.Icc 1 (arcQ N), Vmax < v →
      ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
        ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle = 0 := by
    intro v hv hgt
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hvQ : (v : ℝ) ≤ (arcQ N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
    have hvN : (v : ℝ) ≤ N := le_trans hvQ hQN
    have hv_gt : 2 * N * L / V < (v : ℝ) := by
      have h1 : (Vmax : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one (2 * N * L / V)]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hGi0 : ∀ x : AddCircle (1 : ℝ), Gi (v, a) x = 0 := by
      intro x
      dsimp only [Gi]
      refine ite_eq_right fun h => ?_
      have hJ : ‖majorProfile N v (arcCoordinate (v, a) x)‖ ≤ N / (v.totient : ℝ) := by
        unfold majorProfile
        rw [norm_div, norm_div]
        have hμ := norm_moebius_le v
        have hφ : ‖(v.totient : ℂ)‖ = (v.totient : ℝ) := by simp
        have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv1
        have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate (v, a) x : ℂ) * Complex.I‖ := by
          have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate (v, a) x : ℂ) * Complex.I).re = N⁻¹ := by
            simp [Complex.mul_re]
          calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate (v, a) x : ℂ) * Complex.I).re| := by
                rw [hre, abs_of_pos (inv_pos.mpr hN0)]
            _ ≤ _ := Complex.abs_re_le_norm _
        rw [hφ]
        calc ‖((moebius v : ℤ) : ℂ)‖ / (v.totient : ℝ) /
              ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate (v, a) x : ℂ) * Complex.I‖
            ≤ (1 / (v.totient : ℝ)) / N⁻¹ := by
              exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hμ hφ_pos.le)
                (inv_pos.mpr hN0) hden
          _ = N / (v.totient : ℝ) := by field_simp [hN0.ne', hφ_pos.ne']
      have hrat := totient_ratio_le_two_log hv1 hN hvN
      have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv1
      have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv1
      have hNV : N / (v.totient : ℝ) ≤ 2 * N * L / (v : ℝ) := by
        rw [div_le_div_iff₀ hφ_pos hv_pos]
        have h1 : (v : ℝ) ≤ 2 * L * (v.totient : ℝ) := (div_le_iff₀ hφ_pos).mp hrat
        nlinarith
      have hlt : 2 * N * L / (v : ℝ) < V := by
        rw [div_lt_iff₀ hv_pos]
        have := (div_lt_iff₀ hV).mp hv_gt
        linarith
      linarith [h.2]
    simp [hGi0]
  -- Restrict sum over v to v ∈ (Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax)
  have hrestrict :
      (∑ v ∈ Finset.Icc 1 (arcQ N),
        ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
          ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle) =
      ∑ v ∈ (Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax),
        ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
          ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    exact hterm_zero v hv (hnot hv)
  rw [hrestrict]
  -- For each surviving v, apply Lemma 5 with ξ_v = min 1 (L / (v * V))
  have hv_bound : ∀ v ∈ (Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax),
      (∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
        ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle) ≤
      C5 * N * L ^ 3 / V := by
    intro v hv
    have hvIcc := (Finset.mem_filter.mp hv).1
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvIcc).1
    have hvQ : (v : ℝ) ≤ (arcQ N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hvIcc).2
    have hvN : (v : ℝ) ≤ N := le_trans hvQ hQN
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv1
    haveI : NeZero v := ⟨by omega⟩
    let ξv : ℝ := min 1 (L / ((v : ℝ) * V))
    have hξv_pos : 0 < ξv := lt_min zero_lt_one (by positivity)
    have hξv_le2 : ξv ≤ 2 := le_trans (min_le_left _ _) (by norm_num)
    have hξv_le_frac : ξv ≤ L / ((v : ℝ) * V) := min_le_right _ _
    have ha_bound : ∀ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
        ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle ≤
        ∫ u in -ξv..ξv,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff v a * (wLine N u)⁻¹‖ ^ 2 := by
      intro a ha
      have ha_lt : a < v := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha_cop : a.Coprime v := (Finset.mem_filter.mp ha).2
      have hi : (v, a) ∈ majorArcIndices (arcQ N) := by
        rw [majorArcIndices, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hvIcc, Finset.mem_range.mpr (lt_of_lt_of_le ha_lt (Finset.mem_Icc.mp hvIcc).2)⟩,
          ha_lt, ha_cop⟩
      -- Rewrite integral over AddCircle 1 as integral over u ∈ (-1/2, 1/2] around a/v
      haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hshift : ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle =
          ∫ x : AddCircle (1 : ℝ), Gi (v, a) (x + (arcCenter (v, a) : AddCircle (1 : ℝ))) ∂haarAddCircle := by
        symm
        exact integral_add_right_eq_self (μ := haarAddCircle) (Gi (v, a)) (arcCenter (v, a) : AddCircle (1 : ℝ))
      rw [hshift]
      have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ))]
      have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h12, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      -- On u ∈ (-1/2, 1/2], arcCoordinate (v, a) (u + a/v) = u
      have hcoord : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          arcCoordinate (v, a) ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) = u := by
        intro u hu
        unfold arcCoordinate
        rw [add_sub_cancel_right]
        have hmem : u ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by simpa [h12] using hu
        have := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hmem
        exact congrArg Subtype.val this
      -- Compare integrands: on (-1/2, 1/2], Gi (v, a) (u + a/v) is supported on |u| ≤ min (1/2) ξv
      -- and equals ‖F(u + a/v) - ramanujanCoeff v a * (wLine N u)⁻¹‖^2 there!
      let r : ℝ := min (1 / 2) ξv
      have hr_pos : 0 < r := lt_min (by norm_num) hξv_pos
      have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
      have hr_le_ξv : r ≤ ξv := min_le_right _ _
      -- Bound integrand on (-1/2, 1/2] by indicator of [-r, r] * f_a(u)
      have hsupp : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          Gi (v, a) ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) ≤
          if |u| ≤ r then
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff v a * (wLine N u)⁻¹‖ ^ 2
          else 0 := by
        intro u hu
        have hcu := hcoord u hu
        dsimp only [Gi]
        rw [hcu]
        split_ifs with hcond hcond2
        · -- Both hold: show circleDiscrepancy = F - ramanujanCoeff * wLine⁻¹
          have hJ_eq : arcModel N (arcQ N) (arcQ N) (majorProfile N)
              ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) =
              majorProfile N v u := by
            have h1 := arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall
              ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) hi (by rw [hcu]; exact hcond.1)
            rwa [hcu] at h1
          have hmp_eq : majorProfile N v u = ramanujanCoeff v a * (wLine N u)⁻¹ := by
            rw [ramanujanCoeff_eq_moebius_div_totient v a ha_cop]
            unfold majorProfile wLine
            rw [div_eq_mul_inv]
          have hadd : ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) =
              ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
            rw [arcCenter, QuotientAddGroup.mk_add]
          dsimp only [circleDiscrepancy]
          rw [hJ_eq, hmp_eq, hadd]
        · -- hcond holds, hcond2 fails: derive contradiction (|u| ≤ r must hold!)
          exfalso
          have habs_half : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
          have habs_ξv : |u| ≤ ξv := by
            apply le_min (le_trans habs_half (by norm_num))
            have hJ : ‖majorProfile N v u‖ ≤ 1 / (2 * Real.pi * |u| * (v.totient : ℝ)) := by
              by_cases hu0 : u = 0
              · subst hu0; exfalso; exact hcond2 (by simp [hr_pos.le])
              · unfold majorProfile
                rw [norm_div, norm_div]
                have hμ := norm_moebius_le v
                have hφ : ‖(v.totient : ℂ)‖ = (v.totient : ℝ) := by simp
                have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv1
                have hu_pos : 0 < |u| := abs_pos.mpr hu0
                have hden : 2 * Real.pi * |u| ≤
                    ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
                  have him : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).im =
                      -(2 * Real.pi * u) := by simp [Complex.mul_im]
                  calc 2 * Real.pi * |u| = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).im| := by
                        rw [him, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                    _ ≤ _ := Complex.abs_im_le_norm _
                rw [hφ]
                calc ‖((moebius v : ℤ) : ℂ)‖ / (v.totient : ℝ) /
                      ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
                    ≤ (1 / (v.totient : ℝ)) / (2 * Real.pi * |u|) := by
                      exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hμ hφ_pos.le)
                        (by positivity) hden
                  _ = 1 / (2 * Real.pi * |u| * (v.totient : ℝ)) := by ring
            have hltV : V < 1 / (2 * Real.pi * |u| * (v.totient : ℝ)) := lt_of_lt_of_le hcond.2 hJ
            have hu0 : u ≠ 0 := by
              intro hz; subst hz; exact hcond2 (by simp [hr_pos.le])
            have hu_pos : 0 < |u| := abs_pos.mpr hu0
            have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv1
            have h1 : V * (2 * Real.pi * |u| * (v.totient : ℝ)) < 1 :=
              (lt_div_iff₀ (by positivity)).mp hltV
            have hrat := totient_ratio_le_two_log hv1 hN hvN
            have h2 : (v : ℝ) ≤ 2 * L * (v.totient : ℝ) := (div_le_iff₀ hφ_pos).mp hrat
            have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
            have h3 : |u| * ((v : ℝ) * V) ≤ L := by
              have h4 : |u| * ((v : ℝ) * V) ≤ |u| * ((2 * L * (v.totient : ℝ)) * V) := by
                have : 0 ≤ |u| * V := by positivity
                nlinarith
              have h5 : |u| * (2 * (v.totient : ℝ) * V) ≤ 1 := by
                have : 0 ≤ |u| * (v.totient : ℝ) * V := by positivity
                nlinarith
              nlinarith
            exact (le_div_iff₀ (by positivity)).mpr h3
          exact hcond2 (le_min habs_half habs_ξv)
        · exact sq_nonneg _
        · exact le_rfl
      -- Now integrate hsupp over (-1/2, 1/2] and enlarge [-r, r] to [-ξv, ξv]
      let fa : ℝ → ℝ := fun u =>
        ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ramanujanCoeff v a * (wLine N u)⁻¹‖ ^ 2
      have hfa_cont : Continuous fa := by
        have h1 : Continuous (fun u : ℝ =>
            positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ))) :=
          (series_continuous (mangoldtWeight_summable hN1)).comp
            ((QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const))
        have hw : Continuous (fun u : ℝ => wLine N u) := by
          unfold wLine
          exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        have h2 : Continuous (fun u : ℝ => ramanujanCoeff v a * (wLine N u)⁻¹) :=
          continuous_const.mul (hw.inv₀ (fun u => by
            intro h
            have hre : (wLine N u).re = N⁻¹ := by unfold wLine; simp [Complex.mul_re]
            rw [h, Complex.zero_re] at hre
            exact (inv_pos.mpr hN0).ne' hre.symm))
        exact ((h1.sub h2).norm).pow 2
      have hGi_ii : IntervalIntegrable
          (fun u : ℝ => Gi (v, a) ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))))
          volume (-1 / 2) (1 / 2) := by
        have hshift_eq : (fun u : ℝ => Gi (v, a) ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ)))) =
            (fun u : ℝ => Gi (v, a) ((arcCenter (v, a) + u : ℝ) : AddCircle (1 : ℝ))) := by
          ext u; congr 1; rw [QuotientAddGroup.mk_add, add_comm]
        rw [hshift_eq]
        have hc := measurable_arcCoordinate (v, a)
        have hs1 : MeasurableSet {x : AddCircle (1 : ℝ) | |arcCoordinate (v, a) x| ≤ arcWidth N (arcQ N) v} :=
          measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
        have hs2 : MeasurableSet {x : AddCircle (1 : ℝ) | V < ‖majorProfile N v (arcCoordinate (v, a) x)‖} :=
          measurableSet_lt measurable_const ((majorProfile_continuous hN0 v).norm.measurable.comp hc)
        have hm : Measurable (Gi (v, a)) := Measurable.ite (hs1.inter hs2) hD_meas measurable_const
        refine intervalIntegrable_of_bounded_measurable hm (M := MD) (fun x => ?_) _ _ _
        dsimp only [Gi]
        split_ifs
        · rw [abs_of_nonneg (sq_nonneg _)]; exact hMD x
        · rw [abs_zero]; exact le_trans (sq_nonneg _) (hMD x)
      have hind_ii : IntervalIntegrable (fun u : ℝ => if |u| ≤ r then fa u else 0)
          volume (-1 / 2) (1 / 2) := by
        have hm : Measurable (fun u : ℝ => if |u| ≤ r then fa u else 0) :=
          Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            hfa_cont.measurable measurable_const
        refine (hfa_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)).mono_fun'
          hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
        by_cases h : |u| ≤ r
        · simp only [h, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fa u from sq_nonneg _)]
          exact le_rfl
        · simp only [h, ↓reduceIte, norm_zero]
          exact sq_nonneg _
      have hmono : ∫ u in (-1 / 2 : ℝ)..(1 / 2),
          Gi (v, a) ((u : AddCircle (1 : ℝ)) + (arcCenter (v, a) : AddCircle (1 : ℝ))) ≤
          ∫ u in (-1 / 2 : ℝ)..(1 / 2), (if |u| ≤ r then fa u else 0) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
          intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        refine setIntegral_mono_on (hGi_ii.1) (hind_ii.1) measurableSet_Ioc hsupp
      have hind_eq : ∫ u in (-1 / 2 : ℝ)..(1 / 2), (if |u| ≤ r then fa u else 0) =
          ∫ u in -r..r, fa u := by
        have hmem_nr : -r ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2) :=
          Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
        have hmem_r : r ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2) :=
          Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
        have s1 := intervalIntegral.integral_add_adjacent_intervals
          (hind_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_nr))
          (hind_ii.mono_set (Set.uIcc_subset_uIcc hmem_nr hmem_r))
        have s2 := intervalIntegral.integral_add_adjacent_intervals
          (hind_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_r))
          (hind_ii.mono_set (Set.uIcc_subset_uIcc hmem_r Set.right_mem_uIcc))
        have hleft : ∫ u in (-1 / 2 : ℝ)..(-r), (if |u| ≤ r then fa u else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          exact ite_eq_right (fun h => by linarith [(abs_le.mp h).1, hu.2])
        have hright : ∫ u in r..(1 / 2 : ℝ), (if |u| ≤ r then fa u else 0) = 0 := by
          rw [intervalIntegral.integral_of_le hr_le_half]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          exact ite_eq_right (fun h => by linarith [(abs_le.mp h).2, hu.1])
        have hmid : ∫ u in -r..r, (if |u| ≤ r then fa u else 0) = ∫ u in -r..r, fa u := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : -r ≤ r)] at hu
          exact ite_eq_left (abs_le.mpr hu)
        linarith
      have henlarge : ∫ u in -r..r, fa u ≤ ∫ u in -ξv..ξv, fa u := by
        have s1 := intervalIntegral.integral_add_adjacent_intervals
          (hfa_cont.intervalIntegrable (μ := volume) (-ξv) (-r))
          (hfa_cont.intervalIntegrable (μ := volume) (-r) r)
        have s2 := intervalIntegral.integral_add_adjacent_intervals
          (hfa_cont.intervalIntegrable (μ := volume) (-ξv) r)
          (hfa_cont.intervalIntegrable (μ := volume) r ξv)
        have ha : 0 ≤ ∫ u in -ξv..(-r), fa u :=
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
        have hb : 0 ≤ ∫ u in r..ξv, fa u :=
          intervalIntegral.integral_nonneg hr_le_ξv (fun _ _ => sq_nonneg _)
        linarith
      linarith
    calc ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
            ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle
        ≤ ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
            ∫ u in -ξv..ξv,
              ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
                ramanujanCoeff v a * (wLine N u)⁻¹‖ ^ 2 :=
          Finset.sum_le_sum ha_bound
      _ ≤ ∑ a ∈ Finset.range v,
            ∫ u in -ξv..ξv,
              ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (v : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
                ramanujanCoeff v a * (wLine N u)⁻¹‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a _ _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      _ ≤ C5 * (v : ℝ) * N * ξv * L ^ 2 := hlem5 v N ξv hN hvN hξv_pos hξv_le2
      _ ≤ C5 * (v : ℝ) * N * (L / ((v : ℝ) * V)) * L ^ 2 := by
          have h1 : C5 * (v : ℝ) * N * ξv ≤ C5 * (v : ℝ) * N * (L / ((v : ℝ) * V)) :=
            mul_le_mul_of_nonneg_left hξv_le_frac (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      _ = C5 * N * L ^ 3 / V := by field_simp [hv_pos.ne', hV.ne']
  calc ∑ v ∈ (Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax),
        ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
          ∫ x : AddCircle (1 : ℝ), Gi (v, a) x ∂haarAddCircle
      ≤ ∑ _v ∈ (Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax), (C5 * N * L ^ 3 / V) :=
        Finset.sum_le_sum hv_bound
    _ = (((Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax)).card : ℝ) * (C5 * N * L ^ 3 / V) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Vmax : ℝ) * (C5 * N * L ^ 3 / V) := by
        have hsub : (Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax) ⊆ Finset.Icc 1 Vmax := by
          intro v hv
          rw [Finset.mem_filter, Finset.mem_Icc] at hv
          exact Finset.mem_Icc.mpr ⟨hv.1.1, hv.2⟩
        have hcard : ((Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax)).card ≤ Vmax := by
          calc ((Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax)).card
              ≤ (Finset.Icc 1 Vmax).card := Finset.card_le_card hsub
            _ = Vmax := by simp
        have hcardR : (((Finset.Icc 1 (arcQ N)).filter (fun v => v ≤ Vmax)).card : ℝ) ≤ (Vmax : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ ≤ (2 * N * L / V) * (C5 * N * L ^ 3 / V) := by
        have hfl : (Vmax : ℝ) ≤ 2 * N * L / V := Nat.floor_le (by positivity)
        exact mul_le_mul_of_nonneg_right hfl (by positivity)
    _ = 2 * C5 * N ^ 2 * L ^ 4 / V ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- Lemma 7 (Translated Grid L2 Bound): under GRH, for `3 ≤ N`, `1 ≤ k`, `k ≤ h ≤ N`, and `β : ℝ`,
`∑ j ∈ range k, ∫ t in -(1/h)..(1/h), ‖D (β + j/k + t)‖^2 ≤ C * N * √(k/h) * (log(3N))^2`. -/
theorem translated_grid_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (k : ℕ) (h β : ℝ),
      3 ≤ N → 1 ≤ k → (k : ℝ) ≤ h → h ≤ N →
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C * N * Real.sqrt ((k : ℝ) / h) * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨C5, hC5, hlem5⟩ := lemma5_additive_grid_l2 hGRH
  obtain ⟨CL, hCL, hlevel⟩ := large_J_level_set_bound hGRH
  refine ⟨6 * C5 + 384 + 6 + 2 * CL, by positivity, ?_⟩
  intro N k h β hN hk hkh hhN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hh0 : 0 < h := lt_of_lt_of_le hk0 hkh
  have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
  have hQ1 : (1 : ℝ) ≤ (arcQ N : ℝ) := by exact_mod_cast arcQ_ge_one hN
  have hsmall := two_mul_arcQ_sq_lt hN
  set L := Real.log (3 * N)
  have hL0 : 0 < L := Real.log_pos (by linarith)
  -- Step 1: Dirichlet approximation to k * β with T = ⌊√(h/k)⌋
  let T : ℕ := Nat.floor (Real.sqrt (h / (k : ℝ)))
  have hT1 : 1 ≤ T := by
    dsimp only [T]
    rw [Nat.one_le_floor_iff]
    have h1 : (1 : ℝ) ≤ h / (k : ℝ) := (one_le_div hk0).mpr hkh
    simpa using Real.sqrt_le_sqrt h1
  obtain ⟨r, a0, hr1, hrT, hdir⟩ := dirichlet_approx ((k : ℝ) * β) hT1
  let q : ℕ := r * k
  have hq1 : 1 ≤ q := Nat.mul_pos hr1 hk
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt (h / (k : ℝ)) :=
    le_trans (by exact_mod_cast hrT) (Nat.floor_le (Real.sqrt_nonneg _))
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (h * (k : ℝ)) := by
    have hqR : (q : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
    rw [hqR]
    calc (r : ℝ) * (k : ℝ) ≤ Real.sqrt (h / (k : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hr_le_sqrt hk0.le
      _ = Real.sqrt (h / (k : ℝ)) * Real.sqrt ((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hk0.le]
      _ = Real.sqrt (h / (k : ℝ) * (k : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (h * (k : ℝ)) := by congr 1; field_simp [hk0.ne']
  have hq_le_h : (q : ℝ) ≤ h := by
    calc (q : ℝ) ≤ Real.sqrt (h * (k : ℝ)) := hq_le_sqrt
      _ ≤ Real.sqrt (h ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = h := Real.sqrt_sq hh0.le
  have hqN : (q : ℝ) ≤ N := le_trans hq_le_h hhN
  let θ : ℝ := β - (a0 : ℝ) / (q : ℝ)
  have hqθ : (q : ℝ) * |θ| ≤ Real.sqrt ((k : ℝ) / h) := by
    have heq : (q : ℝ) * |θ| = |(r : ℝ) * ((k : ℝ) * β) - (a0 : ℝ)| := by
      have hqR : (q : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
      rw [← abs_of_pos hq0, ← abs_mul]
      congr 1
      dsimp only [θ]
      field_simp [hq0.ne']
      rw [hqR]; ring
    rw [heq]
    have hTgt : Real.sqrt (h / (k : ℝ)) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : 1 / ((T : ℝ) + 1) ≤ 1 / Real.sqrt (h / (k : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hTgt.le
    have h2 : 1 / Real.sqrt (h / (k : ℝ)) = Real.sqrt ((k : ℝ) / h) := by
      rw [Real.sqrt_div hh0.le, Real.sqrt_div hk0.le, one_div_div]
    linarith
  let ξ : ℝ := |θ| + 1 / h
  have hξ0 : 0 < ξ := by positivity
  have hqξ : (q : ℝ) * ξ ≤ 2 * Real.sqrt ((k : ℝ) / h) := by
    have hqh : (q : ℝ) / h ≤ Real.sqrt ((k : ℝ) / h) := by
      calc (q : ℝ) / h ≤ Real.sqrt (h * (k : ℝ)) / h :=
            div_le_div_of_nonneg_right hq_le_sqrt hh0.le
        _ = Real.sqrt (h * (k : ℝ)) / Real.sqrt (h ^ 2) := by rw [Real.sqrt_sq hh0.le]
        _ = Real.sqrt (h * (k : ℝ) / h ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt ((k : ℝ) / h) := by congr 1; field_simp [hh0.ne']
    have hmul : (q : ℝ) * ξ = (q : ℝ) * |θ| + (q : ℝ) / h := by dsimp only [ξ]; ring
    linarith
  have hsqrt_le1 : Real.sqrt ((k : ℝ) / h) ≤ 1 := by
    have : (k : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hkh
    simpa using Real.sqrt_le_sqrt this
  have hξ2 : ξ ≤ 2 := by
    have h1 : (q : ℝ) * ξ ≤ 2 := by linarith
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    nlinarith
  -- Step 2: Residue classes aj ∈ Finset.range q
  let aj : ℕ → ℕ := fun j => Int.toNat ((a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ))
  have haj_lt : ∀ j : ℕ, aj j < q := by
    intro j
    dsimp only [aj]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have hmod := Int.emod_lt_of_pos (a0 + (j : ℤ) * (r : ℤ)) hqZ
    have hnonneg := Int.emod_nonneg (a0 + (j : ℤ) * (r : ℤ)) hqZ.ne'
    omega
  have haj_inj : ∀ j1 ∈ Finset.range k, ∀ j2 ∈ Finset.range k, aj j1 = aj j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_range] at hj1 hj2
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have h1 := Int.emod_nonneg (a0 + (j1 : ℤ) * (r : ℤ)) hqZ.ne'
    have h2 := Int.emod_nonneg (a0 + (j2 : ℤ) * (r : ℤ)) hqZ.ne'
    have hmod_eq : (a0 + (j1 : ℤ) * (r : ℤ)) % (q : ℤ) = (a0 + (j2 : ℤ) * (r : ℤ)) % (q : ℤ) := by
      dsimp only [aj] at heq
      omega
    have hdvd : (q : ℤ) ∣ ((a0 + (j1 : ℤ) * (r : ℤ)) - (a0 + (j2 : ℤ) * (r : ℤ))) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    have hdvd2 : ((r : ℤ) * (k : ℤ)) ∣ ((j1 : ℤ) - (j2 : ℤ)) * (r : ℤ) := by
      have hq_cast : (q : ℤ) = (r : ℤ) * (k : ℤ) := by exact_mod_cast rfl
      rw [← hq_cast]
      convert hdvd using 1; ring
    have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hdvd3 : (k : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) := by
      obtain ⟨c, hc⟩ := hdvd2
      refine ⟨c, ?_⟩
      apply mul_right_cancel₀ hrZ
      linarith
    obtain ⟨c, hc⟩ := hdvd3
    have hlt : - (k : ℤ) < (j1 : ℤ) - (j2 : ℤ) ∧ (j1 : ℤ) - (j2 : ℤ) < (k : ℤ) := by omega
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    omega
  have hcircle_eq (j : ℕ) (t : ℝ) :
      ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      (((θ + t) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have hnonneg := Int.emod_nonneg (a0 + (j : ℤ) * (r : ℤ)) hqZ.ne'
    have hdiv := Int.mul_ediv_add_emod (a0 + (j : ℤ) * (r : ℤ)) (q : ℤ)
    let m : ℤ := (a0 + (j : ℤ) * (r : ℤ)) / (q : ℤ)
    have haj_cast : ((aj j : ℕ) : ℤ) = (a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hdiff_int : (β + (j : ℝ) / (k : ℝ) + t) = ((θ + t) + (aj j : ℝ) / (q : ℝ)) + (m : ℝ) := by
      have h1 : (a0 : ℝ) + (j : ℝ) * (r : ℝ) = (q : ℝ) * (m : ℝ) + (aj j : ℝ) := by
        have h1' : (a0 + (j : ℤ) * (r : ℤ)) = (q : ℤ) * m + ((aj j : ℕ) : ℤ) := by
          rw [haj_cast]; exact hdiv.symm
        exact_mod_cast h1'
      have hqR : (q : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
      dsimp only [θ]
      field_simp [hq0.ne', hk0.ne']
      rw [hqR] at h1 ⊢
      nlinarith
    rw [hdiff_int]
    have hper : ∀ (x : ℝ) (z : ℤ), ((x + (z : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
      intro x z
      simpa using AddCircle.coe_add_zsmul_period (1 : ℝ) x z
    exact hper _ m
  -- Step 3: Choose balancing threshold V = √(N * L^2 * √(h/k))
  let V : ℝ := Real.sqrt (N * L ^ 2 * Real.sqrt (h / (k : ℝ)))
  have hV0 : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hVsq : V ^ 2 = N * L ^ 2 * Real.sqrt (h / (k : ℝ)) := Real.sq_sqrt (by positivity)
  -- Step 4: Pointwise bound for every j ∈ range k and t ∈ [-1/h, 1/h]
  have hpt : ∀ j ∈ Finset.range k, ∀ t : ℝ,
      ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      3 * ‖positiveFrequencySeries (mangoldtWeight N) (((θ + t) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
        ramanujanCoeff q (aj j) * (wLine N (θ + t))⁻¹‖ ^ 2 +
      192 * N * L ^ 2 +
      3 * V ^ 2 +
      (if V < ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ then
        ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) := by
    intro j _ t
    set x : AddCircle (1 : ℝ) := ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))
    set u : ℝ := θ + t
    by_cases hJbig : V < ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖
    · rw [ite_eq_left hJbig]
      have : 0 ≤ 3 * ‖positiveFrequencySeries (mangoldtWeight N) (((u) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2 + 192 * N * L ^ 2 + 3 * V ^ 2 := by positivity
      linarith
    · rw [ite_eq_right hJbig, add_zero]
      push Not at hJbig
      -- Reduce aj j / q to lowest terms a' / v
      set g := Nat.gcd q (aj j)
      set v := q / g
      set a' := aj j / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (aj j) hq1
      have hgv : v * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q (aj j))
      have hga : a' * g = aj j := Nat.div_mul_cancel (Nat.gcd_dvd_right q (aj j))
      have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos ⟨g, hgv.symm⟩ hq1
      have hv_le_q : v ≤ q := Nat.div_le_self q g
      have hvN : (v : ℝ) ≤ N := le_trans (by exact_mod_cast hv_le_q) hqN
      have ha'_lt : a' < v := by
        have h1 : a' * g < v * g := by rw [hga, hgv]; exact haj_lt j
        exact Nat.lt_of_mul_lt_mul_right h1
      have ha'_cop : a'.Coprime v := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
      have hfrac : (aj j : ℝ) / (q : ℝ) = (a' : ℝ) / (v : ℝ) := by
        have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        have hq_eq : (q : ℝ) = (v : ℝ) * (g : ℝ) := by exact_mod_cast hgv.symm
        have ha_eq : (aj j : ℝ) = (a' : ℝ) * (g : ℝ) := by exact_mod_cast hga.symm
        rw [hq_eq, ha_eq]
        field_simp [hg_ne, hv_ne]
      have hs_eq : ramanujanCoeff q (aj j) * (wLine N u)⁻¹ = majorProfile N v u := by
        have hred := ramanujanCoeff_eq_reduced q (aj j)
        dsimp only at hred
        rw [hred]
        unfold majorProfile wLine
        ring
      by_cases hcase1 : v ≤ arcQ N ∧ |u| ≤ arcWidth N (arcQ N) v
      · -- Case 1: x lies on major arc (v, a') with arcCoordinate = u
        have hi : (v, a') ∈ majorArcIndices (arcQ N) := by
          rw [majorArcIndices, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨Finset.mem_Icc.mpr ⟨hv_pos, hcase1.1⟩,
            Finset.mem_range.mpr (lt_of_lt_of_le ha'_lt hcase1.1)⟩, ha'_lt, ha'_cop⟩
        have hwidth_lt : arcWidth N (arcQ N) v < 1 / 2 := by
          unfold arcWidth
          have h1 : (arcQ N : ℝ) ≤ Real.sqrt (N / 3) := arcQ_le_sqrt hN
          have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
          have hsq : Real.sqrt (N / 3) < N / 2 := by
            have h3 : N / 3 < (N / 2) ^ 2 := by nlinarith
            calc Real.sqrt (N / 3) < Real.sqrt ((N / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h3
              _ = N / 2 := Real.sqrt_sq (by linarith)
          rw [div_lt_iff₀ (by positivity)]
          have h2 : Real.sqrt (N / 3) < (v : ℝ) * N / 2 := by
            have h3 : N / 2 ≤ (v : ℝ) * N / 2 := by nlinarith only [hv1, hN0]
            linarith only [hsq, h3]
          linarith only [h1, h2]
        have hu_mem : u ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
          have habs : |u| < 1 / 2 := lt_of_le_of_lt hcase1.2 hwidth_lt
          have h1 := abs_lt.mp habs
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hcoord : arcCoordinate (v, a') x = u := by
          unfold arcCoordinate
          have hx_eq : x = (u : AddCircle (1 : ℝ)) + (arcCenter (v, a') : AddCircle (1 : ℝ)) := by
            dsimp only [x, u]
            rw [hcircle_eq j t, hfrac, arcCenter, AddCircle.coe_add]
          rw [hx_eq, add_sub_cancel_right]
          haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
          exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hu_mem)
        have hJ_eq : arcModel N (arcQ N) (arcQ N) (majorProfile N) x = majorProfile N v u := by
          have h1 := arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi
            (by rw [hcoord]; exact hcase1.2)
          rwa [hcoord] at h1
        have hD_eq : circleDiscrepancy N x =
            positiveFrequencySeries (mangoldtWeight N) (((u) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q (aj j) * (wLine N u)⁻¹ := by
          dsimp only [circleDiscrepancy, x, u]
          rw [hJ_eq, hs_eq, hcircle_eq j t]
        rw [hD_eq]
        have : 0 ≤ 2 * ‖positiveFrequencySeries (mangoldtWeight N) (((u) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2 + 192 * N * L ^ 2 + 3 * V ^ 2 := by positivity
        linarith
      · -- Case 2: bound ‖majorProfile N v u‖ ≤ 8 * √N * L
        have hrat := totient_ratio_le_two_log hv_pos hN hvN
        have hφ_pos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv_pos
        have hv_posR : (0 : ℝ) < v := by exact_mod_cast hv_pos
        have hQ_ge : Real.sqrt (N / 3) / 2 ≤ (arcQ N : ℝ) := sqrt_div_two_le_arcQ hN
        have hNQ : N / (arcQ N : ℝ) ≤ 4 * Real.sqrt N := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < arcQ N)]
          have h1 : N ≤ 4 * Real.sqrt N * (Real.sqrt (N / 3) / 2) := by
            have hsq : Real.sqrt N * Real.sqrt (N / 3) = N / Real.sqrt 3 := by
              rw [Real.sqrt_div hN0.le, ← mul_div_assoc, Real.mul_self_sqrt hN0.le]
            have h2 : 4 * Real.sqrt N * (Real.sqrt (N / 3) / 2) = 2 * (N / Real.sqrt 3) := by
              linarith [hsq]
            rw [h2]
            have hrt3 : Real.sqrt 3 ≤ 2 := by
              have : (3 : ℝ) ≤ 2 ^ 2 := by norm_num
              calc Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt this
                _ = 2 := Real.sqrt_sq (by norm_num)
            rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            nlinarith
          have h2 : 4 * Real.sqrt N * (Real.sqrt (N / 3) / 2) ≤ 4 * Real.sqrt N * (arcQ N : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_ge (by positivity)
          linarith
        have hs_bd : ‖ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ≤ 8 * Real.sqrt N * L := by
          rw [hs_eq]
          unfold majorProfile
          rw [norm_div, norm_div]
          have hμ := norm_moebius_le v
          have hφn : ‖(v.totient : ℂ)‖ = (v.totient : ℝ) := by simp
          rw [hφn]
          rw [not_and_or] at hcase1
          rcases hcase1 with hv_gt | hu_gt
          · push Not at hv_gt
            have hQ_lt_v : (arcQ N : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt
            have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
              have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re = N⁻¹ := by
                simp [Complex.mul_re]
              calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re| := by
                    rw [hre, abs_of_pos (inv_pos.mpr hN0)]
                _ ≤ _ := Complex.abs_re_le_norm _
            calc ‖((moebius v : ℤ) : ℂ)‖ / (v.totient : ℝ) /
                  ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
                ≤ (1 / (v.totient : ℝ)) / N⁻¹ :=
                  div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hμ hφ_pos.le)
                    (inv_pos.mpr hN0) hden
              _ = (N / (v : ℝ)) * ((v : ℝ) / (v.totient : ℝ)) := by
                  field_simp [hN0.ne', hv_posR.ne', hφ_pos.ne']
              _ ≤ (N / (arcQ N : ℝ)) * (2 * L) := by
                  apply mul_le_mul (div_le_div_of_nonneg_left hN0.le (by positivity) hQ_lt_v.le)
                    hrat (by positivity) (by positivity)
              _ ≤ (4 * Real.sqrt N) * (2 * L) :=
                  mul_le_mul_of_nonneg_right hNQ (by positivity)
              _ = 8 * Real.sqrt N * L := by ring
          · push Not at hu_gt
            unfold arcWidth at hu_gt
            have hu_pos : 0 < |u| := lt_of_le_of_lt (by positivity) hu_gt
            have hden : 2 * Real.pi * |u| ≤
                ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
              have him : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).im =
                  -(2 * Real.pi * u) := by simp [Complex.mul_im]
              calc 2 * Real.pi * |u| = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).im| := by
                    rw [him, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                _ ≤ _ := Complex.abs_im_le_norm _
            have hinv_u : 1 / (2 * Real.pi * |u|) ≤ (v : ℝ) * N / (arcQ N : ℝ) := by
              have h1 : (arcQ N : ℝ) / ((v : ℝ) * N) ≤ 2 * Real.pi * |u| := by
                have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
                nlinarith
              calc 1 / (2 * Real.pi * |u|) ≤ 1 / ((arcQ N : ℝ) / ((v : ℝ) * N)) :=
                    one_div_le_one_div_of_le (by positivity) h1
                _ = (v : ℝ) * N / (arcQ N : ℝ) := by field_simp
            calc ‖((moebius v : ℤ) : ℂ)‖ / (v.totient : ℝ) /
                  ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
                ≤ (1 / (v.totient : ℝ)) / (2 * Real.pi * |u|) :=
                  div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hμ hφ_pos.le)
                    (by positivity) hden
              _ = (1 / (2 * Real.pi * |u|)) / (v.totient : ℝ) := by ring
              _ ≤ ((v : ℝ) * N / (arcQ N : ℝ)) / (v.totient : ℝ) :=
                  div_le_div_of_nonneg_right hinv_u hφ_pos.le
              _ = (N / (arcQ N : ℝ)) * ((v : ℝ) / (v.totient : ℝ)) := by ring
              _ ≤ (4 * Real.sqrt N) * (2 * L) :=
                  mul_le_mul hNQ hrat (by positivity) (by positivity)
              _ = 8 * Real.sqrt N * L := by ring
        -- Now D x = (F x - s) + s - J x => ‖D x‖^2 ≤ 3‖F x - s‖^2 + 3‖s‖^2 + 3‖J x‖^2
        set A := positiveFrequencySeries (mangoldtWeight N) (((u) + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ramanujanCoeff q (aj j) * (wLine N u)⁻¹
        set B := ramanujanCoeff q (aj j) * (wLine N u)⁻¹
        set C := arcModel N (arcQ N) (arcQ N) (majorProfile N) x
        have hD_split : circleDiscrepancy N x = A + B - C := by
          dsimp only [circleDiscrepancy, A, B, C, x, u]
          rw [hcircle_eq j t]; ring
        have htri : ‖circleDiscrepancy N x‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
          rw [hD_split]
          calc ‖A + B - C‖ ≤ ‖A + B‖ + ‖C‖ := norm_sub_le _ _
            _ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by linarith [norm_add_le A B]
        have hsq3 : ‖circleDiscrepancy N x‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 + 3 * ‖B‖ ^ 2 + 3 * ‖C‖ ^ 2 := by
          have h1 : ‖circleDiscrepancy N x‖ ^ 2 ≤ (‖A‖ + ‖B‖ + ‖C‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖A‖ - ‖B‖), sq_nonneg (‖B‖ - ‖C‖), sq_nonneg (‖C‖ - ‖A‖)]
        have hB2 : 3 * ‖B‖ ^ 2 ≤ 192 * N * L ^ 2 := by
          have h1 : ‖B‖ ^ 2 ≤ (8 * Real.sqrt N * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_bd 2
          have h2 : (8 * Real.sqrt N * L) ^ 2 = 64 * N * L ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le]; ring
          linarith
        have hC2 : 3 * ‖C‖ ^ 2 ≤ 3 * V ^ 2 := by
          have h1 : ‖C‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJbig 2
          linarith
        linarith
  -- Step 5: Integrate pointwise bound over t ∈ [-1/h, 1/h] and sum over j ∈ range k
  have hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2) :=
    (((series_continuous (mangoldtWeight_summable hN1)).measurable.sub
      (measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N))).norm).pow_const 2
  have hD_bd : ∃ MD : ℝ, ∀ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ≤ MD := by
    let MF : ℝ := ∑' n : ℕ, ‖mangoldtWeight N n‖
    refine ⟨(MF + N) ^ 2, fun x => ?_⟩
    have hF : ‖positiveFrequencySeries (mangoldtWeight N) x‖ ≤ MF := by
      unfold positiveFrequencySeries
      have hs : Summable (fun n : ℕ => ‖mangoldtWeight N n * fourier (n : ℤ) x‖) := by
        simpa [norm_mul] using mangoldtWeight_summable hN1
      refine (norm_tsum_le_tsum_norm hs).trans ?_
      refine hs.tsum_le_tsum (fun n => by simp [norm_mul]) (mangoldtWeight_summable hN1)
    have hsub : ‖circleDiscrepancy N x‖ ≤ MF + N :=
      (norm_sub_le _ _).trans (by linarith [norm_arcModel_le_N hN x])
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  obtain ⟨MD, hMD⟩ := hD_bd
  let G : AddCircle (1 : ℝ) → ℝ := fun x =>
    if V < ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ then
      ‖circleDiscrepancy N x‖ ^ 2 else 0
  have hG_meas : Measurable G :=
    Measurable.ite
      (measurableSet_lt measurable_const (measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N)).norm)
      hD_meas measurable_const
  have hG0 : ∀ x, 0 ≤ G x := fun x => by dsimp only [G]; split_ifs <;> positivity
  have hGb : ∀ x, G x ≤ MD := fun x => by
    dsimp only [G]; split_ifs
    · exact hMD x
    · exact le_trans (sq_nonneg _) (hMD x)
  have hterm_int : ∀ j ∈ Finset.range k,
      ∫ t in -(1 / h)..(1 / h),
        ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      3 * (∫ u in -ξ..ξ,
        ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2) +
      (2 / h) * (192 * N * L ^ 2 + 3 * V ^ 2) +
      ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) := by
    intro j hj
    have hD_ii : IntervalIntegrable (fun t : ℝ =>
        ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
        volume (-(1 / h)) (1 / h) :=
      intervalIntegrable_of_bounded_measurable hD_meas
        (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact hMD x) _ _ _
    have hG_ii : IntervalIntegrable (fun t : ℝ =>
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) volume (-(1 / h)) (1 / h) :=
      intervalIntegrable_of_bounded_measurable hG_meas
        (fun x => by rw [abs_of_nonneg (hG0 x)]; exact hGb x) _ _ _
    let fa : ℝ → ℝ := fun u =>
      ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
        ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2
    have hfa_cont : Continuous fa := by
      have h1 : Continuous (fun u : ℝ =>
          positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) :=
        (series_continuous (mangoldtWeight_summable hN1)).comp
          ((QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const))
      have hw : Continuous (fun u : ℝ => wLine N u) := by
        unfold wLine
        exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have h2 : Continuous (fun u : ℝ => ramanujanCoeff q (aj j) * (wLine N u)⁻¹) :=
        continuous_const.mul (hw.inv₀ (fun u => by
          intro h
          have hre : (wLine N u).re = N⁻¹ := by unfold wLine; simp [Complex.mul_re]
          rw [h, Complex.zero_re] at hre
          exact (inv_pos.mpr hN0).ne' hre.symm))
      exact ((h1.sub h2).norm).pow 2
    have hfa_shift_ii : IntervalIntegrable (fun t : ℝ => 3 * fa (θ + t)) volume (-(1 / h)) (1 / h) :=
      ((hfa_cont.comp (continuous_const.add continuous_id)).const_mul 3).intervalIntegrable (μ := volume) _ _
    have hRHS_ii : IntervalIntegrable (fun t : ℝ =>
        3 * fa (θ + t) + 192 * N * L ^ 2 + 3 * V ^ 2 +
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) volume (-(1 / h)) (1 / h) :=
      (((hfa_shift_ii.add (intervalIntegrable_const (μ := volume))).add
        (intervalIntegrable_const (μ := volume))).add hG_ii)
    have hmono := intervalIntegral.integral_mono_on
      (by linarith [show (0 : ℝ) < 1 / h by positivity] : -(1 / h) ≤ 1 / h)
      hD_ii hRHS_ii (fun t _ => hpt j hj t)
    rw [intervalIntegral.integral_add
        ((hfa_shift_ii.add (intervalIntegrable_const (μ := volume))).add (intervalIntegrable_const (μ := volume))) hG_ii,
      intervalIntegral.integral_add
        (hfa_shift_ii.add (intervalIntegrable_const (μ := volume))) (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_add hfa_shift_ii (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul] at hmono
    -- Shift u = θ + t and enlarge [θ - 1/h, θ + 1/h] to [-ξ, ξ]
    have hshift : ∫ t in -(1 / h)..(1 / h), fa (θ + t) ≤ ∫ u in -ξ..ξ, fa u := by
      rw [intervalIntegral.integral_comp_add_left fa θ (a := -(1 / h)) (b := 1 / h)]
      have hlo : -ξ ≤ θ + -(1 / h) := by dsimp only [ξ]; linarith [neg_abs_le θ]
      have hhi : θ + 1 / h ≤ ξ := by dsimp only [ξ]; linarith [le_abs_self θ]
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hfa_cont.intervalIntegrable (μ := volume) (-ξ) (θ + -(1 / h)))
        (hfa_cont.intervalIntegrable (μ := volume) (θ + -(1 / h)) (θ + 1 / h))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hfa_cont.intervalIntegrable (μ := volume) (-ξ) (θ + 1 / h))
        (hfa_cont.intervalIntegrable (μ := volume) (θ + 1 / h) ξ)
      have ha : 0 ≤ ∫ u in -ξ..(θ + -(1 / h)), fa u :=
        intervalIntegral.integral_nonneg hlo (fun _ _ => sq_nonneg _)
      have hb : 0 ≤ ∫ u in (θ + 1 / h)..ξ, fa u :=
        intervalIntegral.integral_nonneg hhi (fun _ _ => sq_nonneg _)
      linarith
    have hlen : 1 / h - -(1 / h) = 2 / h := by ring
    rw [hlen] at hmono
    linarith
  -- Sum over j ∈ range k
  have hsum_lem5 :
      ∑ j ∈ Finset.range k,
        ∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2 ≤
      2 * C5 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
    have hinj_sum :
        ∑ j ∈ Finset.range k,
          ∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2 ≤
        ∑ a ∈ Finset.range q,
          ∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun a : ℕ => ∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2) haj_inj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun a _ _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨j, _, rfl⟩ := ha
      exact Finset.mem_range.mpr (haj_lt j)
    have h5 := hlem5 q N ξ hN hqN hξ0 hξ2
    have h5' : C5 * (q : ℝ) * N * ξ * L ^ 2 ≤ 2 * C5 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
      have hfac : 0 ≤ C5 * N * L ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hqξ hfac
      linarith
    linarith
  have hsum_G :
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≤
      2 * CL * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
    have hm := grid_multiplicity_bound hG_meas hG0 hGb hk hkh β
    have hl := hlevel N V hN hV0
    have hval : CL * N ^ 2 * L ^ 4 / V ^ 2 = CL * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
      rw [hVsq]
      have hsqrt_inv : (Real.sqrt (h / (k : ℝ)))⁻¹ = Real.sqrt ((k : ℝ) / h) := by
        rw [Real.sqrt_div hh0.le, Real.sqrt_div hk0.le, inv_div]
      have hLne : L ≠ 0 := hL0.ne'
      have hsne : Real.sqrt (h / (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc CL * N ^ 2 * L ^ 4 / (N * L ^ 2 * Real.sqrt (h / (k : ℝ)))
          = CL * N * L ^ 2 * (Real.sqrt (h / (k : ℝ)))⁻¹ := by field_simp [hN0.ne', hLne, hsne]
        _ = CL * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by rw [hsqrt_inv]; ring
    linarith
  have hsum_const :
      (k : ℝ) * ((2 / h) * (192 * N * L ^ 2 + 3 * V ^ 2)) ≤
      (384 + 6) * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
    have hkh_le : (k : ℝ) / h ≤ Real.sqrt ((k : ℝ) / h) := by
      have hle1 : (k : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hkh
      have hnn : 0 ≤ (k : ℝ) / h := by positivity
      calc (k : ℝ) / h = Real.sqrt ((k : ℝ) / h) * Real.sqrt ((k : ℝ) / h) :=
            (Real.mul_self_sqrt hnn).symm
        _ ≤ Real.sqrt ((k : ℝ) / h) * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le1 (Real.sqrt_nonneg _)
        _ = Real.sqrt ((k : ℝ) / h) := mul_one _
    have h1 : (k : ℝ) * ((2 / h) * (192 * N * L ^ 2)) = 384 * N * ((k : ℝ) / h) * L ^ 2 := by ring
    have h2 : (k : ℝ) * ((2 / h) * (3 * V ^ 2)) = 6 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
      rw [hVsq]
      have hprod : ((k : ℝ) / h) * Real.sqrt (h / (k : ℝ)) = Real.sqrt ((k : ℝ) / h) := by
        rw [Real.sqrt_div hh0.le, Real.sqrt_div hk0.le]
        have hs_k : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := (Real.mul_self_sqrt hk0.le).symm
        have hs_h : h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh0.le).symm
        have hk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
        have hh_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh0).ne'
        conv_lhs => rw [hs_k, hs_h]
        field_simp [hk_ne, hh_ne]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
        ring
      calc (k : ℝ) * ((2 / h) * (3 * (N * L ^ 2 * Real.sqrt (h / (k : ℝ)))))
          = 6 * N * L ^ 2 * (((k : ℝ) / h) * Real.sqrt (h / (k : ℝ))) := by ring
        _ = 6 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by rw [hprod]; ring
    have h3 : 384 * N * ((k : ℝ) / h) * L ^ 2 ≤ 384 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by
      have : 0 ≤ 384 * N * L ^ 2 := by positivity
      nlinarith
    linarith
  calc ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
      ≤ ∑ j ∈ Finset.range k,
          (3 * (∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2) +
          (2 / h) * (192 * N * L ^ 2 + 3 * V ^ 2) +
          ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) :=
        Finset.sum_le_sum hterm_int
    _ = 3 * (∑ j ∈ Finset.range k,
          ∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (aj j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q (aj j) * (wLine N u)⁻¹‖ ^ 2) +
        (k : ℝ) * ((2 / h) * (192 * N * L ^ 2 + 3 * V ^ 2)) +
        ∑ j ∈ Finset.range k,
          ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ 3 * (2 * C5 * N * Real.sqrt ((k : ℝ) / h) * L ^ 2) +
        (384 + 6) * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 +
        2 * CL * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by linarith
    _ = (6 * C5 + 384 + 6 + 2 * CL) * N * Real.sqrt ((k : ℝ) / h) * L ^ 2 := by ring

end KcDeviation
