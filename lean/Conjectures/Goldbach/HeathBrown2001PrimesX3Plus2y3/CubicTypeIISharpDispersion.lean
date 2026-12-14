import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.LargeSieve3DSharp
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBandClosure

/-!
# Module 9B: Sharp Band Dispersion via Dyadic 3D Rational Large Sieve

Replaces the rectangular `Q^6` 3D large sieve inside the short-box Mobius band dispersion
(`CubicTypeIIBandClosure`) with the sharp dyadic 3D rational large sieve (`LargeSieve3DSharp`),
reducing the `D2^4` bottleneck to `h^2 * L^2 + h * D2 * L^2 + D2^2 * L^3` and extending
the Type II bilinear master bound across the full Heath-Brown range `[N^(1+tau), N^(3/2-tau)]`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 1: Dyadic Tail Sums via `large_sieve_3d_rational_dyadic` -/
/-! ## Section 3: Divisor-Free Band Dispersion (Eliminating `tauMax`) -/

/-- Sharp 3D large-sieve factor without `tauMax` for short boxes of radius `h`
    and thresholds `Q0 <= D1 <= D2`. -/
def t2SharpLSFactorNoTau (h Q0 D1 D2 : ℕ) : ℝ :=
  12800000 *
    (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)) +
     ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
     ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
     (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))

lemma t2SharpLSFactorNoTau_nonneg (h Q0 D1 D2 : ℕ) (hQ0 : 1 ≤ Q0) (hD2 : 1 ≤ D2) :
    0 ≤ t2SharpLSFactorNoTau h Q0 D1 D2 := by
  unfold t2SharpLSFactorNoTau
  have hlogQ : 0 ≤ Real.log (Q0 : ℝ) + 5 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
  have hlogD : 0 ≤ Real.log (D2 : ℝ) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2)]
  positivity

/-- Elementary harmonic bound `sum_{g in Icc 1 n} (1 / g) <= log n + 1` for `n >= 1`. -/
private lemma sum_inv_Icc_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ g ∈ Finset.Icc 1 n, (1 : ℝ) / (g : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 : 1 - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        have hpos : 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
        have := Real.one_sub_inv_le_log_of_pos hpos
        simpa [inv_div] using this
      have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    linarith

/-- Pointwise triangle bound on `|bandMobiusWeight D1 D2 q|` as a divisor count in `Ioc D1 D2`. -/
private lemma abs_bandMobiusWeight_le_sum_Ioc (D1 D2 q : ℕ) :
    (|bandMobiusWeight D1 D2 q| : ℝ) ≤
      ∑ _m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℝ) := by
  have h1 : |bandMobiusWeight D1 D2 q| ≤
      ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q),
        |(ArithmeticFunction.moebius (q / m) : ℤ)| := by
    unfold bandMobiusWeight
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q),
        |(ArithmeticFunction.moebius (q / m) : ℤ)|) ≤
      ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℤ) := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hsf : Squarefree (q / m)
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
  have hnat : |bandMobiusWeight D1 D2 q| ≤
      ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℤ) := h1.trans h2
  have hcast : ((|bandMobiusWeight D1 D2 q| : ℤ) : ℝ) ≤
      ((∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hnat
  simpa only [Int.cast_abs, Int.cast_sum, Int.cast_one] using hcast

/-- Elementary `L1` bound on `bandMobiusWeight`: `sum_{q in Ioc D1 D2} |w(q)| / q^2 <= 4 / D1`. -/
lemma sum_bandMobiusWeight_div_sq_le {D1 D2 : ℕ} (hD1 : 1 ≤ D1) :
    (∑ q ∈ Finset.Ioc D1 D2, (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
      4 / (D1 : ℝ) := by
  have hstep1 : (∑ q ∈ Finset.Ioc D1 D2, (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
      ∑ q ∈ Finset.Ioc D1 D2,
        ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℝ) / ((q : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (abs_bandMobiusWeight_le_sum_Ioc D1 D2 q) (sq_nonneg _)
  have hswap : (∑ q ∈ Finset.Ioc D1 D2,
        ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℝ) / ((q : ℝ) ^ 2)) =
      ∑ m ∈ Finset.Ioc D1 D2,
        ((1 : ℝ) / ((m : ℝ) ^ 2)) *
          ∑ k ∈ Finset.Icc 1 (D2 / m), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    have hfilt : (∑ q ∈ Finset.Ioc D1 D2,
          ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => m ∣ q), (1 : ℝ) / ((q : ℝ) ^ 2)) =
        ∑ m ∈ Finset.Ioc D1 D2,
          ∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => m ∣ q), (1 : ℝ) / ((q : ℝ) ^ 2) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hfilt]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm_pos : 0 < m := by omega
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun q _ => q / m) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq_lo := (Finset.mem_Ioc.mp hq'.1).1
      have hq_hi := (Finset.mem_Ioc.mp hq'.1).2
      have hmq := hq'.2
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hq_hi⟩
      rcases hmq with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ hm_pos]
      by_contra hk0; push Not at hk0
      have : k = 0 := by omega
      subst this; omega
    · intro q1 hq1 q2 hq2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hq1).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hq2).2, heq]
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hm_lo := (Finset.mem_Ioc.mp hm).1
      refine ⟨m * k, ?_, Nat.mul_div_cancel_left k hm_pos⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left m hk'.2) (Nat.mul_div_le D2 m)⟩,
        dvd_mul_right m k⟩
    · intro q hq
      have hq_eq : (q : ℝ) = (m : ℝ) * ((q / m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2).symm
      rw [hq_eq]; ring
  have hinner : ∀ m ∈ Finset.Ioc D1 D2,
      ((1 : ℝ) / ((m : ℝ) ^ 2)) * (∑ k ∈ Finset.Icc 1 (D2 / m), (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
        2 * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
    intro m _
    have h2 := sum_inv_sq_Icc_le (M := 1) (N := D2 / m) le_rfl
    simp only [Nat.cast_one, div_one] at h2
    nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) ^ 2) by positivity]
  have hIoc_eq : Finset.Ioc D1 D2 = Finset.Icc (D1 + 1) D2 := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  calc (∑ q ∈ Finset.Ioc D1 D2, (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2))
      ≤ ∑ m ∈ Finset.Ioc D1 D2, 2 * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
        rw [hswap] at hstep1; exact hstep1.trans (Finset.sum_le_sum hinner)
    _ = 2 * ∑ m ∈ Finset.Icc (D1 + 1) D2, (1 : ℝ) / ((m : ℝ) ^ 2) := by
        rw [hIoc_eq, Finset.mul_sum]
    _ ≤ 2 * (2 / (D1 : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_Icc_le hD1) (by norm_num)
    _ = 4 / (D1 : ℝ) := by ring

/-- Key divisor-weighted `L1` bound for `bandMobiusWeight`:
    for every `d >= 1`, `sum_{q in Ioc D1 D2, d | q} |w(q)| / q^2 <= 4 * (log d + 1) / (d * D1)`. -/
lemma sum_bandMobiusWeight_dvd_div_sq_le {D1 D2 d : ℕ} (hD1 : 1 ≤ D1) (hd : 1 ≤ d) :
    (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
        (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
      4 * (Real.log (d : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) := by
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let P := ((Finset.Ioc D1 D2).filter (fun q => d ∣ q)).sigma
    (fun q => (Finset.Ioc D1 D2).filter (fun m => m ∣ q))
  let Q := (Finset.Icc 1 D2).sigma (fun k => (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k))
  let φ : Sigma (fun _ : ℕ => ℕ) → Sigma (fun _ : ℕ => ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
  have hφ_maps : ∀ p ∈ P, φ p ∈ Q := by
    intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hq := Finset.mem_filter.mp hp'.1
    have hm := Finset.mem_filter.mp hp'.2
    have hm_pos : 0 < p.2 := by have := (Finset.mem_Ioc.mp hm.1).1; omega
    have hk_pos : 1 ≤ p.1 / p.2 := by
      rcases hm.2 with ⟨k, hk⟩
      rw [hk, Nat.mul_div_cancel_left _ hm_pos]
      have hq_lo := (Finset.mem_Ioc.mp hq.1).1
      by_contra hk0; push Not at hk0; have : k = 0 := by omega
      subst this; rw [mul_zero] at hk; omega
    have hk_le : p.1 / p.2 ≤ D2 := le_trans (Nat.div_le_self _ _) (Finset.mem_Ioc.mp hq.1).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, Finset.mem_filter.mpr ⟨hm.1, ?_⟩⟩
    rw [Nat.mul_div_cancel' hm.2]
    exact hq.2
  have hφ_inj : Set.InjOn φ P := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).2
    have hfst : p1.1 / p1.2 = p2.1 / p2.2 := congrArg Sigma.fst heq
    have hsnd : p1.2 = p2.2 := by
      have := congrArg Sigma.snd heq
      simpa [φ] using this
    have hp1_eq : p1.1 = p2.1 := by
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hfst, hsnd]
    cases p1; cases p2
    simp only at hp1_eq hsnd
    subst hp1_eq; subst hsnd; rfl
  have hstep1' : (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
        (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.Icc 1 D2,
        ((1 : ℝ) / ((k : ℝ) ^ 2)) *
          ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k), (1 : ℝ) / ((m : ℝ) ^ 2) := by
    have ha : (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
        ∑ p ∈ P, (1 : ℝ) / ((p.1 : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp only
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (abs_bandMobiusWeight_le_sum_Ioc D1 D2 q) (sq_nonneg _)
    have hP_eq : (∑ p ∈ P, (1 : ℝ) / ((p.1 : ℝ) ^ 2)) =
        ∑ r ∈ P.image φ, (1 : ℝ) / (((r.2 : ℝ) * (r.1 : ℝ)) ^ 2) := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hdiv := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have hmul : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
      dsimp only [φ]
      rw [hmul]
    have hsub : P.image φ ⊆ Q := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
      exact hφ_maps p hp
    have hleQ : (∑ r ∈ P.image φ, (1 : ℝ) / (((r.2 : ℝ) * (r.1 : ℝ)) ^ 2)) ≤
        ∑ r ∈ Q, (1 : ℝ) / (((r.2 : ℝ) * (r.1 : ℝ)) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : Sigma (fun _ : ℕ => ℕ) =>
        (1 : ℝ) / (((r.2 : ℝ) * (r.1 : ℝ)) ^ 2)) hsub (fun _ _ _ => by positivity)
    have hsumQ : (∑ r ∈ Q, (1 : ℝ) / (((r.2 : ℝ) * (r.1 : ℝ)) ^ 2)) =
        ∑ k ∈ Finset.Icc 1 D2,
          ((1 : ℝ) / ((k : ℝ) ^ 2)) *
            ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k), (1 : ℝ) / ((m : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith [ha, hP_eq, hleQ, hsumQ]
  -- Step 2: For each `k >= 1`, write `g = gcd(d, k)` and `d' = d / g`; then `d | m * k <-> d' | m`.
  have hper_k : ∀ k ∈ Finset.Icc 1 D2,
      (∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k), (1 : ℝ) / ((m : ℝ) ^ 2)) ≤
        2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    set g : ℕ := Nat.gcd d k
    set d' : ℕ := d / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d k
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right d k
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_d) hg_pos
    have hcop : Nat.Coprime d' (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hiff : ∀ m : ℕ, d ∣ m * k ↔ d' ∣ m := by
      intro m
      constructor
      · intro h
        have h1 : g * d' ∣ m * (g * (k / g)) := by
          rw [Nat.mul_div_cancel' hg_dvd_d, Nat.mul_div_cancel' hg_dvd_k]; exact h
        have h2 : g * d' ∣ g * (m * (k / g)) := by
          simpa [mul_left_comm, mul_assoc] using h1
        have h3 : d' ∣ m * (k / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp h2
        exact hcop.dvd_of_dvd_mul_right h3
      · intro h
        rw [← Nat.mul_div_cancel' hg_dvd_d, ← Nat.mul_div_cancel' hg_dvd_k]
        have : d' * g ∣ (m * (k / g)) * g :=
          mul_dvd_mul (dvd_mul_of_dvd_left h (k / g)) dvd_rfl
        simpa [mul_comm, mul_assoc, mul_left_comm] using this
    have hfilt_eq : (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k) =
        (Finset.Ioc D1 D2).filter (fun m => d' ∣ m) :=
      Finset.filter_congr fun m _ => hiff m
    rw [hfilt_eq]
    have hbij : (∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => d' ∣ m), (1 : ℝ) / ((m : ℝ) ^ 2)) =
        ((1 : ℝ) / ((d' : ℝ) ^ 2)) *
          ∑ t ∈ Finset.Icc (D1 / d' + 1) (D2 / d'), (1 : ℝ) / ((t : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d') ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm_lo := (Finset.mem_Ioc.mp hm'.1).1
        have hm_hi := (Finset.mem_Ioc.mp hm'.1).2
        rw [Finset.mem_Icc]
        refine ⟨?_, Nat.div_le_div_right hm_hi⟩
        have : D1 / d' < m / d' := by
          rcases hm'.2 with ⟨t, rfl⟩
          rw [Nat.mul_div_cancel_left _ hd'_pos]
          by_contra hle; push Not at hle
          have := Nat.mul_le_mul_left d' hle
          have := Nat.mul_div_le D1 d'
          omega
        omega
      · intro m1 h1 m2 h2 heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
      · intro t ht
        have ht' := Finset.mem_Icc.mp ht
        refine ⟨d' * t, ?_, Nat.mul_div_cancel_left t hd'_pos⟩
        rw [Finset.mem_filter, Finset.mem_Ioc]
        have hlo : D1 < d' * t := by
          have h1 : d' * (D1 / d' + 1) ≤ d' * t := Nat.mul_le_mul_left d' ht'.1
          have h2 : D1 < d' * (D1 / d' + 1) := by
            have := Nat.div_add_mod D1 d'; have := Nat.mod_lt D1 hd'_pos; nlinarith
          omega
        exact ⟨⟨hlo, le_trans (Nat.mul_le_mul_left d' ht'.2) (Nat.mul_div_le D2 d')⟩,
          dvd_mul_right d' t⟩
      · intro m hm
        have hm_eq : (m : ℝ) = (d' : ℝ) * ((m / d' : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2).symm
        rw [hm_eq]; ring
    rw [hbij]
    have htail := sum_inv_sq_Icc_le (M := D1 / d' + 1) (N := D2 / d') (Nat.succ_le_succ (Nat.zero_le _))
    have hd'R_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
    have hden_pos : (0 : ℝ) < ((D1 / d' + 1 : ℕ) : ℝ) := by positivity
    have hmul_D1 : (D1 : ℝ) ≤ (d' : ℝ) * ((D1 / d' + 1 : ℕ) : ℝ) := by
      have hnat : D1 ≤ d' * (D1 / d' + 1) := by
        have := Nat.div_add_mod D1 d'; have := Nat.mod_lt D1 hd'_pos; nlinarith
      exact_mod_cast hnat
    have htail2 : 2 / ((D1 / d' + 1 : ℕ) : ℝ) ≤ 2 * (d' : ℝ) / (D1 : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hD1_pos]; linarith
    have hd'g : (d' : ℝ) * (g : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_d
    calc ((1 : ℝ) / ((d' : ℝ) ^ 2)) *
          (∑ t ∈ Finset.Icc (D1 / d' + 1) (D2 / d'), (1 : ℝ) / ((t : ℝ) ^ 2))
        ≤ ((1 : ℝ) / ((d' : ℝ) ^ 2)) * (2 * (d' : ℝ) / (D1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (htail.trans htail2) (by positivity)
      _ = 2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ)) := by
          rw [← hd'g]; field_simp [hd'R_pos.ne', hD1_pos.ne', (show (g : ℝ) ≠ 0 by exact_mod_cast hg_pos.ne')]
  -- Step 3: Group `k in Icc 1 D2` by `g = gcd(d, k) | d`.
  have hstep2 : (∑ k ∈ Finset.Icc 1 D2,
        ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ)))) ≤
      4 * (Real.log (d : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) := by
    have hfib : (∑ k ∈ Finset.Icc 1 D2,
          ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ)))) ≤
        ∑ g ∈ d.divisors,
          ∑ k ∈ (Finset.Icc 1 D2).filter (fun k => g ∣ k),
            ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ))) := by
      have heq_fib : (∑ k ∈ Finset.Icc 1 D2,
            ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ)))) =
          ∑ g ∈ d.divisors,
            ∑ k ∈ (Finset.Icc 1 D2).filter (fun k => Nat.gcd d k = g),
              ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd d k)
          (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d k, by omega⟩)]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      rw [heq_fib]
      refine Finset.sum_le_sum fun g _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : ℕ => ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ))))
        ?_ (fun _ _ _ => by positivity)
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk'.1, hk'.2 ▸ Nat.gcd_dvd_right d k⟩
    have hper_g : ∀ g ∈ d.divisors,
        (∑ k ∈ (Finset.Icc 1 D2).filter (fun k => g ∣ k),
            ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ)))) ≤
          (4 / ((d : ℝ) * (D1 : ℝ))) * ((1 : ℝ) / (g : ℝ)) := by
      intro g hg
      have hg_dvd : g ∣ d := (Nat.mem_divisors.mp hg).1
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      have hbij : (∑ k ∈ (Finset.Icc 1 D2).filter (fun k => g ∣ k),
            ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * (g : ℝ) / ((d : ℝ) * (D1 : ℝ)))) =
          (2 / ((g : ℝ) * (d : ℝ) * (D1 : ℝ))) *
            ∑ t ∈ Finset.Icc 1 (D2 / g), (1 : ℝ) / ((t : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k / g) ?_ ?_ ?_ ?_
        · intro k hk
          have hk' := Finset.mem_filter.mp hk
          rw [Finset.mem_Icc]
          refine ⟨?_, Nat.div_le_div_right (Finset.mem_Icc.mp hk'.1).2⟩
          rcases hk'.2 with ⟨t, ht⟩
          rw [ht, Nat.mul_div_cancel_left _ hg_pos]
          have h1 := (Finset.mem_Icc.mp hk'.1).1
          by_contra ht0; push Not at ht0; have : t = 0 := by omega
          subst this; rw [mul_zero] at ht; omega
        · intro k1 h1 k2 h2 heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
        · intro t ht
          have ht' := Finset.mem_Icc.mp ht
          refine ⟨g * t, ?_, Nat.mul_div_cancel_left t hg_pos⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left g ht'.2) (Nat.mul_div_le D2 g)⟩,
            dvd_mul_right g t⟩
        · intro k hk
          have hk_eq : (k : ℝ) = (g : ℝ) * ((k / g : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2).symm
          rw [hk_eq]
          field_simp [hgR_pos.ne', hd_pos.ne', hD1_pos.ne']
      rw [hbij]
      have h2 := sum_inv_sq_Icc_le (M := 1) (N := D2 / g) le_rfl
      simp only [Nat.cast_one, div_one] at h2
      calc (2 / ((g : ℝ) * (d : ℝ) * (D1 : ℝ))) *
            (∑ t ∈ Finset.Icc 1 (D2 / g), (1 : ℝ) / ((t : ℝ) ^ 2))
          ≤ (2 / ((g : ℝ) * (d : ℝ) * (D1 : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (4 / ((d : ℝ) * (D1 : ℝ))) * ((1 : ℝ) / (g : ℝ)) := by ring
    have hdiv_sub : d.divisors ⊆ Finset.Icc 1 d := by
      intro g hg
      have hg' := Nat.mem_divisors.mp hg
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg'.1 (by omega), Nat.le_of_dvd (by omega) hg'.1⟩
    calc (∑ k ∈ Finset.Icc 1 D2,
            ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ))))
        ≤ ∑ g ∈ d.divisors, (4 / ((d : ℝ) * (D1 : ℝ))) * ((1 : ℝ) / (g : ℝ)) :=
          hfib.trans (Finset.sum_le_sum hper_g)
      _ = (4 / ((d : ℝ) * (D1 : ℝ))) * ∑ g ∈ d.divisors, (1 : ℝ) / (g : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / ((d : ℝ) * (D1 : ℝ))) * ∑ g ∈ Finset.Icc 1 d, (1 : ℝ) / (g : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (f := fun g : ℕ => (1 : ℝ) / (g : ℝ)) hdiv_sub
              (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (4 / ((d : ℝ) * (D1 : ℝ))) * (Real.log (d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one hd) (by positivity)
      _ = 4 * (Real.log (d : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) := by ring
  calc (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.Icc 1 D2,
          ((1 : ℝ) / ((k : ℝ) ^ 2)) *
            ∑ m ∈ (Finset.Ioc D1 D2).filter (fun m => d ∣ m * k), (1 : ℝ) / ((m : ℝ) ^ 2) := hstep1'
    _ ≤ ∑ k ∈ Finset.Icc 1 D2,
          ((1 : ℝ) / ((k : ℝ) ^ 2)) * (2 * ((Nat.gcd d k : ℝ)) / ((d : ℝ) * (D1 : ℝ))) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hper_k k hk) (by positivity)
    _ ≤ 4 * (Real.log (d : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) := hstep2

/-- Sharp dyadic weighted sum `sum_{d in [Q+1, D]} ((log d + 1) / d) * S(d)` using
    `large_sieve_3d_rational_dyadic`. -/
theorem sum_log_inv_prim_tail_sharp_le (C : Finset Vec3Z) (c : Vec3Z → ℂ)
    {x0 y0 z0 : ℤ} {H : ℕ} (hH : 1 ≤ H)
    (hC : ∀ n ∈ C,
      x0 ≤ n.1 ∧ n.1 < x0 + (H : ℤ) ∧
      y0 ≤ n.2.1 ∧ n.2.1 < y0 + (H : ℤ) ∧
      z0 ≤ n.2.2 ∧ n.2.2 < z0 + (H : ℤ))
    {Q D : ℕ} (hQ : 1 ≤ Q) (hQD : Q ≤ D) :
    (∑ d ∈ Finset.Icc (Q + 1) D,
      ((Real.log (d : ℝ) + 1) / (d : ℝ)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 C c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2) ≤
      400000 *
        (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) * (H : ℝ) ^ 3) +
         2 * (H : ℝ) ^ 2 * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
         2 * (H : ℝ) * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) ^ 3 +
         2 * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 4) *
        ∑ n ∈ C, ‖c n‖ ^ 2 := by
  let S : ℕ → ℝ := fun d =>
    ∑ a ∈ primModTriples d,
      ‖trigPoly3 C c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hS_nn : ∀ d, 0 ≤ S d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL2_nn : 0 ≤ ∑ n ∈ C, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  suffices hmain : ∀ D : ℕ, Q ≤ D →
      (∑ d ∈ Finset.Icc (Q + 1) D, ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) ≤
        400000 *
          (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) * (H : ℝ) ^ 3) +
           2 * (H : ℝ) ^ 2 * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
           2 * (H : ℝ) * (D : ℝ) ^ 2 * (Real.log (D : ℝ) + 1) ^ 3 +
           2 * (D : ℝ) ^ 3 * (Real.log (D : ℝ) + 1) ^ 4) *
          ∑ n ∈ C, ‖c n‖ ^ 2 by
    exact hmain D hQD
  intro D0
  induction D0 using Nat.strong_induction_on with
  | ind D ih =>
    intro hQD'
    have hD1 : 1 ≤ D := le_trans hQ hQD'
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    set L : ℝ := Real.log (D : ℝ) + 1
    have hL_ge1 : 1 ≤ L := by
      dsimp only [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD1)]
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    by_cases heq : Q = D
    · subst heq
      have hempty : Finset.Icc (Q + 1) Q = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      have hpos1 : 0 ≤ 4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (Q : ℝ) + 4) / (Q : ℝ) := by
        have : 2 * (Real.log (Q : ℝ) + 4) / (Q : ℝ) ≤ 4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hQ_pos.le
        linarith
      have hfac_nn : 0 ≤ 400000 *
          (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (Q : ℝ) + 4) / (Q : ℝ)) * (H : ℝ) ^ 3) +
           2 * (H : ℝ) ^ 2 * (Q : ℝ) * L ^ 2 +
           2 * (H : ℝ) * (Q : ℝ) ^ 2 * L ^ 3 +
           2 * (Q : ℝ) ^ 3 * L ^ 4) := by positivity
      exact mul_nonneg hfac_nn hL2_nn
    · have htop : (∑ d ∈ Finset.Ioc (D / 2) D, ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) ≤
          400000 *
            ((L / (D : ℝ)) * (H : ℝ) ^ 3 +
             (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
             (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 +
             (D : ℝ) ^ 3 * L ^ 4) *
            ∑ n ∈ C, ‖c n‖ ^ 2 := by
        have hstep1 : (∑ d ∈ Finset.Ioc (D / 2) D, ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) ≤
            (2 * L / (D : ℝ)) * ∑ d ∈ Finset.Ioc (D / 2) D, S d := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_Ioc.mp hd with ⟨hd_lo, hd_hi⟩
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have h2d : (D : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show D ≤ 2 * d by omega)
          have hlog_le : Real.log (d : ℝ) + 1 ≤ L := by
            dsimp only [L]
            linarith [Real.log_le_log hd_pos (show (d : ℝ) ≤ (D : ℝ) by exact_mod_cast hd_hi)]
          have hinv : (Real.log (d : ℝ) + 1) / (d : ℝ) ≤ 2 * L / (D : ℝ) := by
            rw [div_le_div_iff₀ hd_pos hD_pos]
            nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast (show 1 ≤ d by omega))]
          exact mul_le_mul_of_nonneg_right hinv (hS_nn d)
        have hls := large_sieve_3d_rational_dyadic hH hD1 C c x0 y0 z0 hC
        have hmul := mul_le_mul_of_nonneg_left hls (show (0 : ℝ) ≤ 2 * L / (D : ℝ) by positivity)
        have hrew : (2 * L / (D : ℝ)) *
              (200000 * ((H : ℝ) ^ 3 + (H : ℝ) ^ 2 * (D : ℝ) ^ 2 * L +
                (H : ℝ) * (D : ℝ) ^ 3 * L ^ 2 + (D : ℝ) ^ 4 * L ^ 3) * ∑ n ∈ C, ‖c n‖ ^ 2) =
            400000 *
              ((L / (D : ℝ)) * (H : ℝ) ^ 3 + (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
               (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 + (D : ℝ) ^ 3 * L ^ 4) *
              ∑ n ∈ C, ‖c n‖ ^ 2 := by
          field_simp [hD_pos.ne']; ring
        linarith [hstep1.trans hmul]
      by_cases hbase : D / 2 ≤ Q
      · have hsub : Finset.Icc (Q + 1) D ⊆ Finset.Ioc (D / 2) D := by
          intro d hd
          rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        have hle_top := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun d : ℕ => ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) hsub
          (fun d hd _ => mul_nonneg (div_nonneg (by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (d : ℝ) by
              have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (show 1 ≤ d by omega))])
            (Nat.cast_nonneg d)) (hS_nn d))
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ)
            linarith
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        have hD_le_3Q : (D : ℝ) ≤ 3 * (Q : ℝ) := by
          have : D ≤ 3 * Q := by omega
          exact_mod_cast this
        have hlogD_le : Real.log (D : ℝ) ≤ Real.log (Q : ℝ) + 2 := by
          calc Real.log (D : ℝ) ≤ Real.log (3 * (Q : ℝ)) := Real.log_le_log hD_pos hD_le_3Q
            _ = Real.log 3 + Real.log (Q : ℝ) := Real.log_mul (by norm_num) hQ_pos.ne'
            _ ≤ Real.log (Q : ℝ) + 2 := by linarith
        have hinv_le : L / (D : ℝ) ≤
            4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (D : ℝ) + 4) / (D : ℝ) := by
          have hQD_R : (Q : ℝ) ≤ (D : ℝ) := by exact_mod_cast hQD'
          have hnum : (3 * Real.log (D : ℝ) + 9) / (D : ℝ) ≤
              (4 * (Real.log (Q : ℝ) + 5)) / (Q : ℝ) := by
            rw [div_le_div_iff₀ hD_pos hQ_pos]
            nlinarith
          have hadd : L / (D : ℝ) + 2 * (Real.log (D : ℝ) + 4) / (D : ℝ) =
              (3 * Real.log (D : ℝ) + 9) / (D : ℝ) := by dsimp only [L]; ring
          linarith
        have hcoeff :
            (L / (D : ℝ)) * (H : ℝ) ^ 3 + (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
              (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 + (D : ℝ) ^ 3 * L ^ 4 ≤
            (4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) * (H : ℝ) ^ 3 +
              2 * (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
              2 * (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 +
              2 * (D : ℝ) ^ 3 * L ^ 4 := by
          have h1 := mul_le_mul_of_nonneg_right hinv_le (show 0 ≤ (H : ℝ) ^ 3 by positivity)
          have h2 : 0 ≤ (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 := by positivity
          have h3 : 0 ≤ (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 := by positivity
          have h4 : 0 ≤ (D : ℝ) ^ 3 * L ^ 4 := by positivity
          linarith only [h1, h2, h3, h4]
        have hfin := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 400000)) hL2_nn
        exact le_trans (le_trans hle_top htop) hfin
      · have hQ_lt : Q < D / 2 := by omega
        have hD2_lt : D / 2 < D := Nat.div_lt_self (by omega) (by norm_num)
        have hD2_ge1 : 1 ≤ D / 2 := by omega
        have hD2_pos : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by exact_mod_cast hD2_ge1
        have hsplit : Finset.Icc (Q + 1) D = Finset.Icc (Q + 1) (D / 2) ∪ Finset.Ioc (D / 2) D := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc (Q + 1) (D / 2)) (Finset.Ioc (D / 2) D) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hrec := ih (D / 2) hD2_lt (le_of_lt hQ_lt)
        set L2 : ℝ := Real.log ((D / 2 : ℕ) : ℝ) + 1
        have hL2_ge1 : 1 ≤ L2 := by
          dsimp only [L2]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) by exact_mod_cast hD2_ge1)]
        have hD2_le : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (show 2 * (D / 2) ≤ D by omega)
        have hD_le_3D2 : (D : ℝ) ≤ 3 * ((D / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show D ≤ 3 * (D / 2) by omega)
        have hL2_le_L : L2 ≤ L := by
          dsimp only [L2, L]
          linarith [Real.log_le_log hD2_pos (show ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) by linarith)]
        have hlogD_le_D2 : Real.log (D : ℝ) ≤ Real.log ((D / 2 : ℕ) : ℝ) + 2 := by
          have hlog3 : Real.log 3 ≤ 2 := by
            have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
          calc Real.log (D : ℝ) ≤ Real.log (3 * ((D / 2 : ℕ) : ℝ)) := Real.log_le_log hD_pos hD_le_3D2
            _ = Real.log 3 + Real.log ((D / 2 : ℕ) : ℝ) := Real.log_mul (by norm_num) hD2_pos.ne'
            _ ≤ Real.log ((D / 2 : ℕ) : ℝ) + 2 := by linarith
        have htele : L / (D : ℝ) - 2 * (Real.log ((D / 2 : ℕ) : ℝ) + 4) / ((D / 2 : ℕ) : ℝ) ≤
            -(2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) := by
          have h1 : (3 * Real.log (D : ℝ) + 9) / (D : ℝ) ≤
              2 * (Real.log ((D / 2 : ℕ) : ℝ) + 4) / ((D / 2 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hD_pos hD2_pos]
            have hlogD2_nn : 0 ≤ Real.log ((D / 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hD2_ge1)
            nlinarith
          have hadd : L / (D : ℝ) + 2 * (Real.log (D : ℝ) + 4) / (D : ℝ) =
              (3 * Real.log (D : ℝ) + 9) / (D : ℝ) := by dsimp only [L]; ring
          linarith only [h1, hadd]
        have ht1 : 2 * (H : ℝ) ^ 2 * ((D / 2 : ℕ) : ℝ) * L2 ^ 2 + (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 ≤
            2 * (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 := by
          have hLsq : L2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL2_le_L 2
          have h1 : 2 * ((D / 2 : ℕ) : ℝ) * L2 ^ 2 ≤ (D : ℝ) * L ^ 2 :=
            mul_le_mul hD2_le hLsq (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (H : ℝ) ^ 2 by positivity)
          linarith only [h2]
        have ht2 : 2 * (H : ℝ) * ((D / 2 : ℕ) : ℝ) ^ 2 * L2 ^ 3 + (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 ≤
            2 * (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 := by
          have hLcu : L2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL2_le_L 3
          have hDsq : 2 * ((D / 2 : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
          have h1 : 2 * ((D / 2 : ℕ) : ℝ) ^ 2 * L2 ^ 3 ≤ (D : ℝ) ^ 2 * L ^ 3 :=
            mul_le_mul hDsq hLcu (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (H : ℝ) by positivity)
          linarith only [h2]
        have ht3 : 2 * ((D / 2 : ℕ) : ℝ) ^ 3 * L2 ^ 4 + (D : ℝ) ^ 3 * L ^ 4 ≤
            2 * (D : ℝ) ^ 3 * L ^ 4 := by
          have hL4 : L2 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by positivity) hL2_le_L 4
          have hDcu : 2 * ((D / 2 : ℕ) : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := by
            have hpow3 : (2 * ((D / 2 : ℕ) : ℝ)) ^ 3 ≤ (D : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hD2_le 3
            have h8 : 2 * ((D / 2 : ℕ) : ℝ) ^ 3 ≤ (2 * ((D / 2 : ℕ) : ℝ)) ^ 3 := by
              have hnn : 0 ≤ ((D / 2 : ℕ) : ℝ) ^ 3 := by positivity
              linarith only [hnn, show (2 * ((D / 2 : ℕ) : ℝ)) ^ 3 = 8 * ((D / 2 : ℕ) : ℝ) ^ 3 by ring]
            exact h8.trans hpow3
          have h1 : 2 * ((D / 2 : ℕ) : ℝ) ^ 3 * L2 ^ 4 ≤ (D : ℝ) ^ 3 * L ^ 4 :=
            mul_le_mul hDcu hL4 (by positivity) (by positivity)
          linarith only [h1]
        have hH3_mul : (4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) -
              2 * (Real.log ((D / 2 : ℕ) : ℝ) + 4) / ((D / 2 : ℕ) : ℝ)) * (H : ℝ) ^ 3 +
              (L / (D : ℝ)) * (H : ℝ) ^ 3 ≤
            (4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) -
              2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) * (H : ℝ) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_right htele (show 0 ≤ (H : ℝ) ^ 3 by positivity)
          linarith only [h1]
        have hsum_coeff :
            (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log ((D / 2 : ℕ) : ℝ) + 4) / ((D / 2 : ℕ) : ℝ)) * (H : ℝ) ^ 3) +
              2 * (H : ℝ) ^ 2 * ((D / 2 : ℕ) : ℝ) * L2 ^ 2 +
              2 * (H : ℝ) * ((D / 2 : ℕ) : ℝ) ^ 2 * L2 ^ 3 +
              2 * ((D / 2 : ℕ) : ℝ) ^ 3 * L2 ^ 4) +
            ((L / (D : ℝ)) * (H : ℝ) ^ 3 +
              (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
              (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 +
              (D : ℝ) ^ 3 * L ^ 4) ≤
            (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log (D : ℝ) + 4) / (D : ℝ)) * (H : ℝ) ^ 3) +
              2 * (H : ℝ) ^ 2 * (D : ℝ) * L ^ 2 +
              2 * (H : ℝ) * (D : ℝ) ^ 2 * L ^ 3 +
              2 * (D : ℝ) ^ 3 * L ^ 4) := by linarith only [hH3_mul, ht1, ht2, ht3]
        have hfin := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_coeff (by norm_num : (0 : ℝ) ≤ 400000)) hL2_nn
        have hrec' : (∑ d ∈ Finset.Icc (Q + 1) (D / 2), ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) ≤
            400000 *
              (((4 * (Real.log (Q : ℝ) + 5) / (Q : ℝ) - 2 * (Real.log ((D / 2 : ℕ) : ℝ) + 4) / ((D / 2 : ℕ) : ℝ)) * (H : ℝ) ^ 3) +
               2 * (H : ℝ) ^ 2 * ((D / 2 : ℕ) : ℝ) * L2 ^ 2 +
               2 * (H : ℝ) * ((D / 2 : ℕ) : ℝ) ^ 2 * L2 ^ 3 +
               2 * ((D / 2 : ℕ) : ℝ) ^ 3 * L2 ^ 4) *
              ∑ n ∈ C, ‖c n‖ ^ 2 := hrec
        linarith only [hrec', htop, hfin]

/-- Divisor-weighted sharp excess bound over `Ioc D1 D2`:
    `sum_{q in Ioc D1 D2} |bandMobiusWeight D1 D2 q| * q * congClassExcess3 q C f`
    without any pointwise `tauMax` factor! -/
theorem sum_bandMobius_excess_sharp_notau_le (C : Finset Vec3Z) (f : Vec3Z → ℂ)
    {h : ℕ} (v0 : Vec3Z)
    (hC_box : ∀ b ∈ C,
      |(b.1 : ℝ) - (v0.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.1 : ℝ) - (v0.2.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.2 : ℝ) - (v0.2.2 : ℝ)| ≤ (h : ℝ))
    {Q0 D1 D2 : ℕ} (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (hdisc : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta) :
    (∑ q ∈ Finset.Ioc D1 D2,
        (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C f) ≤
      (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 +
      t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C, ‖f b‖ ^ 2 := by
  let shift : Vec3Z → Vec3Z := fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2)
  let unshift : Vec3Z → Vec3Z := fun n => (n.1 + v0.1, n.2.1 + v0.2.1, n.2.2 + v0.2.2)
  let C' : Finset Vec3Z := C.image shift
  let f' : Vec3Z → ℂ := fun n => f (unshift n)
  have hshift_inj : Function.Injective shift := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hab
    simp only [shift, Prod.mk.injEq] at hab
    exact Prod.ext (by linarith [hab.1]) (Prod.ext (by linarith [hab.2.1]) (by linarith [hab.2.2]))
  have hunshift_shift : ∀ b : Vec3Z, unshift (shift b) = b := by
    intro ⟨b1, b2, b3⟩; simp [shift, unshift]
  have hL2_eq : ∑ n ∈ C', ‖f' n‖ ^ 2 = ∑ b ∈ C, ‖f b‖ ^ 2 := by
    dsimp only [C', f']
    rw [Finset.sum_image (fun a _ b _ h => hshift_inj h)]
    exact Finset.sum_congr rfl fun b _ => by rw [hunshift_shift]
  have hC'_box : ∀ n ∈ C',
      (-(h : ℤ)) ≤ n.1 ∧ n.1 < (-(h : ℤ)) + ((2 * h + 1 : ℕ) : ℤ) ∧
      (-(h : ℤ)) ≤ n.2.1 ∧ n.2.1 < (-(h : ℤ)) + ((2 * h + 1 : ℕ) : ℤ) ∧
      (-(h : ℤ)) ≤ n.2.2 ∧ n.2.2 < (-(h : ℤ)) + ((2 * h + 1 : ℕ) : ℤ) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨b, hb, rfl⟩
    have hbb := hC_box b hb
    have hcoord : ∀ x y : ℤ, |(x : ℝ) - (y : ℝ)| ≤ (h : ℝ) →
        (-(h : ℤ)) ≤ x - y ∧ x - y < (-(h : ℤ)) + ((2 * h + 1 : ℕ) : ℤ) := by
      intro x y hxy
      rw [abs_le] at hxy
      have hlo : (-(h : ℤ) : ℝ) ≤ ((x - y : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((x - y : ℤ) : ℝ) ≤ ((h : ℤ) : ℝ) := by push_cast; linarith
      have hloZ : -(h : ℤ) ≤ x - y := by exact_mod_cast hlo
      have hhiZ : x - y ≤ (h : ℤ) := by exact_mod_cast hhi
      omega
    have h1 := hcoord b.1 v0.1 hbb.1
    have h2 := hcoord b.2.1 v0.2.1 hbb.2.1
    have h3 := hcoord b.2.2 v0.2.2 hbb.2.2
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  let S : ℕ → ℝ := fun d =>
    ∑ a ∈ primModTriples d,
      ‖trigPoly3 C' f' ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hS_nn : ∀ d, 0 ≤ S d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hex_shift : ∀ {q : ℕ}, 1 ≤ q → congClassExcess3 q C f = congClassExcess3 q C' f' := by
    intro q hq
    rw [congClassExcess3_eq_sum_divisors hq C f, congClassExcess3_eq_sum_divisors hq C' f']
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    have hnorm : ‖trigPoly3 C f ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ =
        ‖trigPoly3 C' f' ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ := by
      set α1 : ℝ := (a.1 : ℝ) / (d : ℝ)
      set α2 : ℝ := (a.2.1 : ℝ) / (d : ℝ)
      set α3 : ℝ := (a.2.2 : ℝ) / (d : ℝ)
      set ph : ℂ := eChar (α1 * (v0.1 : ℝ) + α2 * (v0.2.1 : ℝ) + α3 * (v0.2.2 : ℝ))
      have hfac : trigPoly3 C f (α1, α2, α3) = ph * trigPoly3 C' f' (α1, α2, α3) := by
        unfold trigPoly3
        dsimp only [C', f']
        rw [Finset.sum_image (fun x _ y _ h => hshift_inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hunshift_shift]
        dsimp only [shift, ph]
        have harg : α1 * (b.1 : ℝ) + α2 * (b.2.1 : ℝ) + α3 * (b.2.2 : ℝ) =
            (α1 * (v0.1 : ℝ) + α2 * (v0.2.1 : ℝ) + α3 * (v0.2.2 : ℝ)) +
            (α1 * ((b.1 - v0.1 : ℤ) : ℝ) + α2 * ((b.2.1 - v0.2.1 : ℤ) : ℝ) +
             α3 * ((b.2.2 - v0.2.2 : ℤ) : ℝ)) := by push_cast; ring
        rw [harg, eChar_add]; ring
      rw [hfac, norm_mul, norm_eChar, one_mul]
    rw [hnorm]
  have hswap : (∑ q ∈ Finset.Ioc D1 D2,
        (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C f) =
      ∑ d ∈ Finset.Icc 2 D2,
        (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d := by
    have h1 : (∑ q ∈ Finset.Ioc D1 D2,
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C f) =
        ∑ q ∈ Finset.Ioc D1 D2,
          ∑ d ∈ (Finset.Icc 2 D2).filter (fun d => d ∣ q),
            ((|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hq_hi : q ≤ D2 := (Finset.mem_Ioc.mp hq).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      rw [hex_shift hq1, congClassExcess3_eq_sum_divisors hq1 C' f']
      have hfilt : q.divisors.filter (fun k => 2 ≤ k) = (Finset.Icc 2 D2).filter (fun d => d ∣ q) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdq, _⟩, hd2⟩
          exact ⟨⟨hd2, le_trans (Nat.le_of_dvd hq1 hdq) hq_hi⟩, hdq⟩
        · rintro ⟨⟨hd2, _⟩, hdq⟩
          exact ⟨⟨hdq, by omega⟩, hd2⟩
      rw [hfilt, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [S]
      field_simp [hq_pos.ne']
    rw [h1]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hswap]
  have hpart1 : Finset.Icc 2 D2 = Finset.Icc 2 Q0 ∪ Finset.Icc (Q0 + 1) D2 := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj1 : Disjoint (Finset.Icc 2 Q0) (Finset.Icc (Q0 + 1) D2) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart1, Finset.sum_union hdisj1]
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  have hD2_ge1 : 1 ≤ D2 := le_trans hD1 hD12
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_ge1
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  set H : ℕ := 2 * h + 1
  have hH1 : 1 ≤ H := by omega
  set L2 : ℝ := Real.log (D2 : ℝ) + 1
  have hL2_ge1 : 1 ≤ L2 := by
    dsimp only [L2]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2_ge1)]
  -- Range A: `2 <= d <= Q0`.
  have hA : (∑ d ∈ Finset.Icc 2 Q0,
        (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d) ≤
      (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 := by
    have hper : ∀ d ∈ Finset.Icc 2 Q0,
        (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d ≤
        (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := by
      intro d hd
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdQ0 : d ≤ Q0 := (Finset.mem_Icc.mp hd).2
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdQ0_R : (d : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hdQ0
      have hlog_dQ : Real.log (d : ℝ) + 1 ≤ Real.log (Q0 : ℝ) + 1 := by
        linarith [Real.log_le_log hd_pos hdQ0_R]
      have hcoeff_d : (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
            (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) ≤
          4 * (Real.log (Q0 : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) :=
        (sum_bandMobiusWeight_dvd_div_sq_le hD1 hd1).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hS_le : S d ≤ ((d : ℝ) ^ 6) * Delta ^ 2 := by
        have hex := congClassExcess3_eq_sum_divisors hd1 C' f'
        have hmem : d ∈ d.divisors.filter (fun k => 2 ≤ k) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hd2⟩
        have hsingle : S d ≤ ∑ r ∈ d.divisors.filter (fun k => 2 ≤ k), S r :=
          Finset.single_le_sum (fun r _ => hS_nn r) hmem
        have h1 : (1 / ((d : ℝ) ^ 3)) * S d ≤ congClassExcess3 d C' f' := by
          rw [hex]; exact mul_le_mul_of_nonneg_left hsingle (by positivity)
        have h2 : congClassExcess3 d C' f' = congClassExcess3 d C f := (hex_shift hd1).symm
        have h2b : congClassExcess3 d C f ≤ congClassDiag3 d C f := by
          unfold congClassExcess3
          have : 0 ≤ (1 / ((d : ℝ) ^ 3)) * ‖∑ n ∈ C, f n‖ ^ 2 := by positivity
          linarith
        have h3 : congClassDiag3 d C f ≤ ((d : ℝ) ^ 3) * Delta ^ 2 :=
          congClassDiag3_le_of_discrepancy hd1 C f hDelta (hdisc d hd)
        have h4 : (1 / ((d : ℝ) ^ 3)) * S d ≤ ((d : ℝ) ^ 3) * Delta ^ 2 := h1.trans (h2 ▸ h2b.trans h3)
        have hd3_pos : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
        have h5 := mul_le_mul_of_nonneg_left h4 hd3_pos.le
        have hrew1 : (d : ℝ) ^ 3 * (1 / (d : ℝ) ^ 3 * S d) = S d := by field_simp [hd3_pos.ne']
        have hrew2 : (d : ℝ) ^ 3 * ((d : ℝ) ^ 3 * Delta ^ 2) = (d : ℝ) ^ 6 * Delta ^ 2 := by ring
        linarith
      have hpow5 : (d : ℝ) ^ 5 ≤ (Q0 : ℝ) ^ 5 := pow_le_pow_left₀ hd_pos.le hdQ0_R 5
      have hlogQ_nn : 0 ≤ Real.log (Q0 : ℝ) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
      calc (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
              (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d
          ≤ (4 * (Real.log (Q0 : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ))) * (((d : ℝ) ^ 6) * Delta ^ 2) :=
            mul_le_mul hcoeff_d hS_le (hS_nn d) (by positivity)
        _ = (4 * (Real.log (Q0 : ℝ) + 1) * ((d : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := by
            field_simp [hd_pos.ne', hD1_pos.ne']
        _ ≤ (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := by gcongr
    have hcard : ((Finset.Icc 2 Q0).card : ℝ) ≤ (Q0 : ℝ) := by
      have : (Finset.Icc 2 Q0).card ≤ Q0 := by simp
      exact_mod_cast this
    have hlogQ_nn : 0 ≤ Real.log (Q0 : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
    calc (∑ d ∈ Finset.Icc 2 Q0,
            (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
              (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d)
        ≤ ∑ _d ∈ Finset.Icc 2 Q0,
            (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 :=
          Finset.sum_le_sum hper
      _ = ((Finset.Icc 2 Q0).card : ℝ) *
            ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q0 : ℝ) * ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 := by ring
  -- Range B: `Q0 + 1 <= d <= D2`.
  have hB : (∑ d ∈ Finset.Icc (Q0 + 1) D2,
        (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
          (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d) ≤
      t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C, ‖f b‖ ^ 2 := by
    have hstep1 : (∑ d ∈ Finset.Icc (Q0 + 1) D2,
          (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => d ∣ q),
            (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) * S d) ≤
        (4 / (D1 : ℝ)) * ∑ d ∈ Finset.Icc (Q0 + 1) D2,
          ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hbd := sum_bandMobiusWeight_dvd_div_sq_le (D2 := D2) hD1 hd1
      have hrew : 4 * (Real.log (d : ℝ) + 1) / ((d : ℝ) * (D1 : ℝ)) =
          (4 / (D1 : ℝ)) * ((Real.log (d : ℝ) + 1) / (d : ℝ)) := by ring
      rw [hrew] at hbd
      have hmul := mul_le_mul_of_nonneg_right hbd (hS_nn d)
      linarith [show (4 / (D1 : ℝ)) * ((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d =
          (4 / (D1 : ℝ)) * (((Real.log (d : ℝ) + 1) / (d : ℝ)) * S d) by ring]
    have hls := sum_log_inv_prim_tail_sharp_le C' f' hH1 hC'_box hQ0 (le_trans hQ0D1 hD12)
    rw [hL2_eq] at hls
    have hmul := mul_le_mul_of_nonneg_left hls (show (0 : ℝ) ≤ 4 / (D1 : ℝ) by positivity)
    have hL2_nn : 0 ≤ ∑ b ∈ C, ‖f b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcoeff : (4 / (D1 : ℝ)) *
          (400000 *
            (((4 * (Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ) - 2 * (Real.log (D2 : ℝ) + 4) / (D2 : ℝ)) * (H : ℝ) ^ 3) +
             2 * (H : ℝ) ^ 2 * (D2 : ℝ) * L2 ^ 2 +
             2 * (H : ℝ) * (D2 : ℝ) ^ 2 * L2 ^ 3 +
             2 * (D2 : ℝ) ^ 3 * L2 ^ 4)) ≤
        t2SharpLSFactorNoTau h Q0 D1 D2 := by
      unfold t2SharpLSFactorNoTau
      have hrew : (4 / (D1 : ℝ)) *
            (400000 *
              (((4 * (Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ) - 2 * (Real.log (D2 : ℝ) + 4) / (D2 : ℝ)) * (H : ℝ) ^ 3) +
               2 * (H : ℝ) ^ 2 * (D2 : ℝ) * L2 ^ 2 +
               2 * (H : ℝ) * (D2 : ℝ) ^ 2 * L2 ^ 3 +
               2 * (D2 : ℝ) ^ 3 * L2 ^ 4)) =
          6400000 * ((H : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ))) -
          3200000 * ((H : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 4) / ((D2 : ℝ) * (D1 : ℝ))) +
          3200000 * ((H : ℝ) ^ 2 * (D2 : ℝ) * L2 ^ 2 / (D1 : ℝ)) +
          3200000 * ((H : ℝ) * (D2 : ℝ) ^ 2 * L2 ^ 3 / (D1 : ℝ)) +
          3200000 * ((D2 : ℝ) ^ 3 * L2 ^ 4 / (D1 : ℝ)) := by
        field_simp [hD1_pos.ne', hQ0_pos.ne', hD2_pos.ne']; ring
      rw [hrew]
      have hlogQ_nn : 0 ≤ Real.log (Q0 : ℝ) + 5 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
      have hlogD_nn : 0 ≤ Real.log (D2 : ℝ) + 4 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2_ge1)]
      have h1 : 0 ≤ (H : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)) := by positivity
      have h2 : 0 ≤ (H : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 4) / ((D2 : ℝ) * (D1 : ℝ)) := by positivity
      have h3 : 0 ≤ (H : ℝ) ^ 2 * (D2 : ℝ) * L2 ^ 2 / (D1 : ℝ) := by positivity
      have h4 : 0 ≤ (H : ℝ) * (D2 : ℝ) ^ 2 * L2 ^ 3 / (D1 : ℝ) := by positivity
      have h5 : 0 ≤ (D2 : ℝ) ^ 3 * L2 ^ 4 / (D1 : ℝ) := by positivity
      dsimp only [H, L2] at h1 h2 h3 h4 h5 ⊢
      linarith only [h1, h2, h3, h4, h5]
    have hfin := mul_le_mul_of_nonneg_right hcoeff hL2_nn
    linarith [hstep1.trans hmul]
  linarith

/-- **Divisor-Free Sharp Short-Box Mobius Band Dispersion Bound**:
    Eliminates `tauMax` completely from `norm_sum_bandMobius_cross3_sharp_le`. -/
theorem norm_sum_bandMobius_cross3_sharp_notau_le
    (C1 C2 : Finset Vec3Z) (f : Vec3Z → ℂ)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    {h : ℕ} (v1 v2 : Vec3Z)
    (hC1_box : ∀ b ∈ C1,
      |(b.1 : ℝ) - (v1.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.1 : ℝ) - (v1.2.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.2 : ℝ) - (v1.2.2 : ℝ)| ≤ (h : ℝ))
    (hC2_box : ∀ b ∈ C2,
      |(b.1 : ℝ) - (v2.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.1 : ℝ) - (v2.2.1 : ℝ)| ≤ (h : ℝ) ∧
      |(b.2.2 : ℝ) - (v2.2.2 : ℝ)| ≤ (h : ℝ))
    {Q0 D1 D2 : ℕ} (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    {Delta1 Delta2 : ℝ} (hDelta1 : 0 ≤ Delta1) (hDelta2 : 0 ≤ Delta2)
    (hdisc1 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C1.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta1)
    (hdisc2 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C2.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta2) :
    ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) *
        ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)‖ ≤
      (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ +
      Real.sqrt ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta1 ^ 2 +
        t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C1, ‖f b‖ ^ 2) *
      Real.sqrt ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta2 ^ 2 +
        t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C2, ‖f b‖ ^ 2) := by
  let Tq : ℕ → ℂ := fun q =>
    ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
      f b1 * starRingEnd ℂ (f b2)
  let Mq : ℕ → ℂ := fun q =>
    ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
      (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)
  have hsplit : (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Tq q) =
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q) +
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hmain : ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ ≤
      (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by
    have hper : ∀ q ∈ Finset.Ioc D1 D2,
        ‖(bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ ≤
          ((|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) *
            (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hnq3 : ‖((q : ℂ) ^ 3)‖ = (q : ℝ) ^ 3 := by
        rw [pow_three, norm_mul, norm_mul, Complex.norm_natCast]; ring
      have hM : ‖Mq q‖ ≤ (1 / ((q : ℝ) ^ 2)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
        dsimp only [Mq]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, hnq3, Complex.norm_conj]
        have htot : (Nat.totient q : ℝ) / ((q : ℝ) ^ 3) ≤ 1 / ((q : ℝ) ^ 2) := by
          have htle : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have := mul_le_mul_of_nonneg_right htot
          (mul_nonneg (norm_nonneg (∑ b1 ∈ C1, f b1)) (norm_nonneg (∑ b2 ∈ C2, f b2)))
        linarith
      rw [norm_mul, Complex.norm_intCast]
      have hmul := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ (|bandMobiusWeight D1 D2 q| : ℝ) by positivity)
      have hrew : (|bandMobiusWeight D1 D2 q| : ℝ) *
            ((1 / ((q : ℝ) ^ 2)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖)) =
          ((|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) *
            (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by ring
      linarith
    calc ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q‖
        ≤ ∑ q ∈ Finset.Ioc D1 D2, ‖(bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Ioc D1 D2,
            ((|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) *
              (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := Finset.sum_le_sum hper
      _ = (∑ q ∈ Finset.Ioc D1 D2, (|bandMobiusWeight D1 D2 q| : ℝ) / ((q : ℝ) ^ 2)) *
            (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 / (D1 : ℝ)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) :=
          mul_le_mul_of_nonneg_right (sum_bandMobiusWeight_div_sq_le hD1) (by positivity)
      _ = (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by ring
  have herr : ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ ≤
      Real.sqrt ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta1 ^ 2 +
        t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C1, ‖f b‖ ^ 2) *
      Real.sqrt ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta2 ^ 2 +
        t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ C2, ‖f b‖ ^ 2) := by
    have hper : ∀ q ∈ Finset.Ioc D1 D2,
        ‖(bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ ≤
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hbase := norm_sum_cross3_dvd_mod_sub_main_le hq1 C1 C2 hC1_prim hC2_prim f
      have htot : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have hex1_nn := congClassExcess3_nonneg hq1 C1 f
      have hex2_nn := congClassExcess3_nonneg hq1 C2 f
      have hw_nn : (0 : ℝ) ≤ (|bandMobiusWeight D1 D2 q| : ℝ) := by positivity
      have hsq_eq : (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) *
            Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) =
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f) := by
        rw [Real.sqrt_mul (mul_nonneg hw_nn (Nat.cast_nonneg q)),
            Real.sqrt_mul (mul_nonneg hw_nn (Nat.cast_nonneg q)),
            Real.sqrt_mul hex1_nn]
        have hsqwq : Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ)) *
            Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ)) =
            (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) :=
          Real.mul_self_sqrt (mul_nonneg hw_nn (Nat.cast_nonneg q))
        calc (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) *
              (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f))
            = (Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ)) *
               Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ))) *
              (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f)) := by rw [hsqwq]
          _ = _ := by ring
      rw [norm_mul, Complex.norm_intCast, ← hsq_eq]
      have h1 := hbase.trans (mul_le_mul_of_nonneg_right htot (Real.sqrt_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left h1 hw_nn
      linarith [show (|bandMobiusWeight D1 D2 q| : ℝ) *
            ((q : ℝ) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) =
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) *
            Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) by ring]
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc D1 D2)
      (fun q => Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f))
      (fun q => Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f))
    have hsq1 : (∑ q ∈ Finset.Ioc D1 D2,
          (Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f)) ^ 2) =
        ∑ q ∈ Finset.Ioc D1 D2,
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f :=
      Finset.sum_congr rfl fun q hq =>
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg q))
          (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C1 f))
    have hsq2 : (∑ q ∈ Finset.Ioc D1 D2,
          (Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f)) ^ 2) =
        ∑ q ∈ Finset.Ioc D1 D2,
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f :=
      Finset.sum_congr rfl fun q hq =>
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg q))
          (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C2 f))
    rw [hsq1, hsq2] at hcs_sq
    have hS1_nn : 0 ≤ ∑ q ∈ Finset.Ioc D1 D2,
        (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f :=
      Finset.sum_nonneg fun q hq => mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg q))
        (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C1 f)
    have hS2_nn : 0 ≤ ∑ q ∈ Finset.Ioc D1 D2,
        (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f :=
      Finset.sum_nonneg fun q hq => mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg q))
        (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C2 f)
    have hcs : (∑ q ∈ Finset.Ioc D1 D2,
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f)) ≤
        Real.sqrt (∑ q ∈ Finset.Ioc D1 D2,
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
        Real.sqrt (∑ q ∈ Finset.Ioc D1 D2,
          (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f) := by
      have hprod_sq : (∑ q ∈ Finset.Ioc D1 D2,
            (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
          (∑ q ∈ Finset.Ioc D1 D2,
            (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f) =
          (Real.sqrt (∑ q ∈ Finset.Ioc D1 D2,
            (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
           Real.sqrt (∑ q ∈ Finset.Ioc D1 D2,
            (|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS1_nn, Real.sq_sqrt hS2_nn]
      rw [hprod_sq] at hcs_sq
      exact le_of_sq_le_sq hcs_sq (by positivity)
    have hB1 := sum_bandMobius_excess_sharp_notau_le C1 f v1 hC1_box hQ0 hD1 hQ0D1 hD12 hDelta1 hdisc1
    have hB2 := sum_bandMobius_excess_sharp_notau_le C2 f v2 hC2_box hQ0 hD1 hQ0D1 hD12 hDelta2 hdisc2
    calc ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖
        ≤ ∑ q ∈ Finset.Ioc D1 D2, ‖(bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Ioc D1 D2,
            Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C1 f) *
            Real.sqrt ((|bandMobiusWeight D1 D2 q| : ℝ) * (q : ℝ) * congClassExcess3 q C2 f) :=
          Finset.sum_le_sum hper
      _ ≤ _ := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hB1) (Real.sqrt_le_sqrt hB2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Tq q‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hmain herr)

end

end HeathBrown2001
