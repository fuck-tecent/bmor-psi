import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDecouplingBaseFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIISmoothComparisonFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCorollariesFI

/-!
# Prime-Factored Gaussian Grössencharacter Cancellation (FI 1998 Stack A.4a-B)

Wires Stack B's `GaussianGrossenCorollariesFI.gaussian_grossenM_siegel_walfisz_primes` directly to
our `PrimeFactoredCoeff Y D₀ D₁ α` sequences on `gBoxPrimary D₀ D₁` (with optional coprimality
filter `IsPrimitive (w * z)` and radial power weight `(z.norm : ℝ)^s` for `s ∈ [-1/2, 0]`):

1. `sum_splitPrimes_grossenM_rpow_le`: converts `GaussianChen.gPrimaryPrimes` (subtracting `1 + i`
   and inert primes `q ≡ 3 (mod 4)`, at most `√R + 1` terms) to our congruence-primary split primes
   `primPrimary p`, and applies Abel summation for `s ∈ [-1/2, 0]`.
2. `sum_primeFactored_gBoxPrimary_primitive_mul_grossenM_le`: for any `PrimeFactoredCoeff Y D₀ D₁ α`
   (with `Y = ⌊exp((log x)^(2/3))⌋₊`), any primitive odd-norm `w` with `w.norm ≤ x`, any nonzero
   modulus `q` with `gnorm q ≤ (log x)^A₀`, any compatible `(χ, m)` with `χ ≠ 1 ∨ m ≠ 0` and
   `|m| ≤ (log x)^A₀`, and any `s ∈ [-1/2, 0]`:
   `‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
       (α z.norm.toNat : ℂ) * ((z.norm : ℝ)^s : ℂ) * gGrossenCharM χ m z‖
     ≤ C * (D₁ : ℝ)^(1 + s) / (Real.log x)^B₀`.
3. `sum_primeFactored_gBoxPrimary_grossenM_le`: specialization to `w = 1` (no `IsPrimitive (w * z)`
   filter).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open GaussianChen

/-! ### Section 1: Elementary Real Power Bounds and Summation by Parts -/

private lemma rpow_sub_succ_le {s : ℝ} (hs_lo : -1 / 2 ≤ s) (hs_hi : s ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s ∧
      (n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s ≤ (n : ℝ) ^ (s - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle_nn : ((n + 1 : ℕ) : ℝ) ^ s ≤ (n : ℝ) ^ s :=
    Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast (Nat.le_succ n)) hs_hi
  refine ⟨sub_nonneg.mpr hle_nn, ?_⟩
  set u : ℝ := -s
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have h1u : 0 ≤ 1 - u := by linarith
  -- Weighted AM-GM: `(1 + 1/n)^u * 1^(1 - u) ≤ u * (1 + 1/n) + (1 - u) * 1 = 1 + u / n`
  have ht_pos : (0 : ℝ) ≤ 1 + 1 / (n : ℝ) := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted hu0 h1u ht_pos zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have ham' : (1 + 1 / (n : ℝ)) ^ u ≤ 1 + u / (n : ℝ) := by
    have : u * (1 + 1 / (n : ℝ)) + (1 - u) = 1 + u / (n : ℝ) := by ring
    linarith
  have hpow_pos : 0 < (1 + 1 / (n : ℝ)) ^ u := Real.rpow_pos_of_pos (by positivity) u
  have hden_pos : 0 < 1 + u / (n : ℝ) := by positivity
  have hinv_le : (1 + u / (n : ℝ))⁻¹ ≤ ((1 + 1 / (n : ℝ)) ^ u)⁻¹ :=
    inv_anti₀ hpow_pos ham'
  have hlin_le : 1 - u / (n : ℝ) ≤ (1 + u / (n : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg (u / (n : ℝ))]
  have hratio : 1 - u / (n : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ s := by
    have hneg : (1 + 1 / (n : ℝ)) ^ s = ((1 + 1 / (n : ℝ)) ^ u)⁻¹ := by
      have : s = -u := by ring
      rw [this, Real.rpow_neg ht_pos]
    rw [hneg]
    exact hlin_le.trans hinv_le
  have hsplit : ((n + 1 : ℕ) : ℝ) ^ s = (n : ℝ) ^ s * (1 + 1 / (n : ℝ)) ^ s := by
    rw [← Real.mul_rpow hn_pos.le ht_pos]
    congr 1; push_cast; field_simp [hn_pos.ne']
  have hns_pos : 0 ≤ (n : ℝ) ^ s := Real.rpow_nonneg hn_pos.le s
  have hmul : (n : ℝ) ^ s * (1 - u / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ s := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hratio hns_pos
  have hpow_sub : (n : ℝ) ^ s / (n : ℝ) = (n : ℝ) ^ (s - 1) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have hsub1 : (n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s ≤ u * (n : ℝ) ^ (s - 1) := by
    have : (n : ℝ) ^ s * (1 - u / (n : ℝ)) = (n : ℝ) ^ s - u * ((n : ℝ) ^ s / (n : ℝ)) := by ring
    rw [this, hpow_sub] at hmul
    linarith
  have hns1_nn : 0 ≤ (n : ℝ) ^ (s - 1) := Real.rpow_nonneg hn_pos.le _
  nlinarith

private lemma sum_Icc_rpow_le {s : ℝ} (hs_lo : -1 / 2 ≤ s) (hs_hi : s ≤ 0) (R : ℕ) :
    ∑ n ∈ Finset.Icc 1 R, (n : ℝ) ^ s ≤ 2 * (R : ℝ) ^ (1 + s) := by
  set a : ℝ := 1 + s
  have ha_lo : (1 : ℝ) / 2 ≤ a := by linarith
  have ha_hi : a ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have hstep : ∀ n ∈ Finset.Icc 1 R,
      a * (n : ℝ) ^ s ≤ (n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      have : (1 : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn1
      linarith
    have ham := Real.geom_mean_le_arith_mean2_weighted ha0 h1a hbase_nn zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at ham
    have ham' : (1 - 1 / (n : ℝ)) ^ a ≤ 1 - a / (n : ℝ) := by
      have : a * (1 - 1 / (n : ℝ)) + (1 - a) = 1 - a / (n : ℝ) := by ring
      linarith
    have hprev : ((n - 1 : ℕ) : ℝ) ^ a = (n : ℝ) ^ a * (1 - 1 / (n : ℝ)) ^ a := by
      rw [← Real.mul_rpow hn_pos.le hbase_nn]
      congr 1
      rw [Nat.cast_sub hn1, Nat.cast_one]
      field_simp [hn_pos.ne']
    have hna_nn : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hn_pos.le a
    have hmul : ((n - 1 : ℕ) : ℝ) ^ a ≤ (n : ℝ) ^ a * (1 - a / (n : ℝ)) := by
      rw [hprev]; exact mul_le_mul_of_nonneg_left ham' hna_nn
    have hpow_eq : (n : ℝ) ^ a / (n : ℝ) = (n : ℝ) ^ s := by
      have : s = a - 1 := by ring
      rw [this, Real.rpow_sub hn_pos, Real.rpow_one]
    have : (n : ℝ) ^ a * (1 - a / (n : ℝ)) = (n : ℝ) ^ a - a * ((n : ℝ) ^ a / (n : ℝ)) := by ring
    rw [this, hpow_eq] at hmul
    linarith
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a) = (M : ℝ) ^ a := by
    intro M
    induction M with
    | zero => simp [Real.zero_rpow (by linarith : a ≠ 0)]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsum_le : a * ∑ n ∈ Finset.Icc 1 R, (n : ℝ) ^ s ≤ (R : ℝ) ^ a := by
    rw [Finset.mul_sum, ← htel R]
    exact Finset.sum_le_sum hstep
  have hR_nn : 0 ≤ (R : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg R) a
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 R, (n : ℝ) ^ s :=
    Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) s)
  nlinarith

private lemma abel_sum_Icc_complex (f : ℕ → ℂ) (g : ℕ → ℂ) {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    ∑ n ∈ Finset.Icc L R, f n * g n =
      (∑ k ∈ Finset.Icc 1 R, f k) * g R -
      (∑ k ∈ Finset.Icc 1 (L - 1), f k) * g L +
      ∑ n ∈ Finset.Icc L (R - 1), (∑ k ∈ Finset.Icc 1 n, f k) * (g n - g (n + 1)) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, f k
  have hf : ∀ n ∈ Finset.Icc L R, f n = S n - S (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hL (Finset.mem_Icc.mp hn).1
    dsimp only [S]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsplit : ∑ n ∈ Finset.Icc L R, f n * g n =
      (∑ n ∈ Finset.Icc L R, S n * g n) - ∑ n ∈ Finset.Icc L R, S (n - 1) * g n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hf n hn]; ring
  rw [hsplit]
  have hshift : ∑ n ∈ Finset.Icc L R, S (n - 1) * g n =
      S (L - 1) * g L + ∑ n ∈ Finset.Icc L (R - 1), S n * g (n + 1) := by
    have hIccL : Finset.Icc L R = insert L (Finset.Icc (L + 1) R) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIccL, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro m hm
      refine ⟨m + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have : n - 1 + 1 = n := by omega
      rw [this]
  have htop : ∑ n ∈ Finset.Icc L R, S n * g n =
      S R * g R + ∑ n ∈ Finset.Icc L (R - 1), S n * g n := by
    have hIccR : Finset.Icc L R = insert R (Finset.Icc L (R - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIccR, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [htop, hshift]
  have hsub : (∑ n ∈ Finset.Icc L (R - 1), S n * g n) -
      (∑ n ∈ Finset.Icc L (R - 1), S n * g (n + 1)) =
      ∑ n ∈ Finset.Icc L (R - 1), S n * (g n - g (n + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  linear_combination hsub

/-! ### Section 2: Exact Bridge from `gPrimaryPrimes` to `primPrimary p` -/

private lemma gnorm_eq_toNat (z : GaussianInt) : gnorm z = z.norm.toNat := by
  have h1 : (gnorm z : ℤ) = z.norm := gnorm_coe_int z
  have h2 : (z.norm.toNat : ℤ) = z.norm := Int.toNat_of_nonneg (gnorm_nonneg z)
  omega

private lemma ne_zero_of_gnorm_pos {z : GaussianInt} (h : 0 < gnorm z) : z ≠ 0 := by
  intro h0; rw [h0, gnorm_zero] at h; omega

private lemma ne_zero_of_norm_pos_pg {z : GaussianInt} (h : 0 < z.norm) : z ≠ 0 := by
  intro h0; rw [h0] at h; simp [gnorm_eq] at h

private lemma isUnit_iff_norm_one {z : GaussianInt} : IsUnit z ↔ z.norm = 1 := by
  constructor
  · intro hu
    have := gnorm_unit hu
    have hcoe := gnorm_coe_int z
    omega
  · intro h1
    exact isUnit_iff_dvd_one.mpr ⟨star z, by rw [mul_star_eq_norm, h1]; rfl⟩

private lemma prime_of_natPrime_norm {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have h1 := isUnit_iff_norm_one.mp hu
    have := hp.two_le; omega
  · have hmul : a.norm * b.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha_nn : 0 ≤ a.norm := gnorm_nonneg a
    have hb_nn : 0 ≤ b.norm := gnorm_nonneg b
    have hnat : a.norm.toNat * b.norm.toNat = p := by
      have hZ : ((a.norm.toNat * b.norm.toNat : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; exact hmul
      exact_mod_cast hZ
    rcases hp.eq_one_or_self_of_dvd a.norm.toNat ⟨b.norm.toNat, hnat.symm⟩ with ha1 | hap
    · left; exact isUnit_iff_norm_one.mpr (by omega)
    · right
      have hb1 : b.norm.toNat = 1 := by
        rw [hap] at hnat
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hnat)
      exact isUnit_iff_norm_one.mpr (by omega)

private lemma isPrimitive_of_prime_norm {π : GaussianInt} (hp : (gnorm π).Prime) :
    IsPrimitive π := by
  unfold IsPrimitive
  set g := Int.gcd π.re π.im
  have hg2_dvd : g ^ 2 ∣ gnorm π := by
    have hre : (g : ℤ) ∣ π.re := Int.gcd_dvd_left π.re π.im
    have him : (g : ℤ) ∣ π.im := Int.gcd_dvd_right π.re π.im
    rcases hre with ⟨a, ha⟩
    rcases him with ⟨b, hb⟩
    have hZ : ((g ^ 2 : ℕ) : ℤ) ∣ (gnorm π : ℤ) := by
      rw [gnorm_eq_int, ha, hb]
      exact ⟨a ^ 2 + b ^ 2, by push_cast; ring⟩
    exact Int.natCast_dvd_natCast.mp hZ
  have hg_dvd : g ∣ gnorm π := dvd_trans (dvd_pow_self g (by norm_num : 2 ≠ 0)) hg2_dvd
  rcases hp.eq_one_or_self_of_dvd g hg_dvd with h1 | hself
  · exact h1
  · rw [hself] at hg2_dvd
    have hle : (gnorm π) ^ 2 ≤ gnorm π := Nat.le_of_dvd hp.pos hg2_dvd
    have := hp.two_le; nlinarith

/-- Split odd-norm primary Gaussian primes in `gPrimaryPrimes X`. -/
noncomputable def gSplitPrimaryPrimes (X : ℕ) : Finset GaussianInt :=
  (gPrimaryPrimes X).filter (fun π => (gnorm π).Prime ∧ Odd (gnorm π))

/-- Exact equality between the sum of a compatible Grössencharacter over `gSplitPrimaryPrimes X`
and the sum over odd rational primes `p ≤ X` and congruence-primary `π ∈ primPrimary p`. -/
lemma sum_gSplitPrimaryPrimes_eq_sum_primPrimary {q : GaussianInt} {χ : GaussianChar q} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (X : ℕ) :
    (∑ π ∈ gSplitPrimaryPrimes X, gGrossenCharM χ m π) =
      ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ Odd p),
        ∑ π ∈ primPrimary p, gGrossenCharM χ m π := by
  classical
  let RSet := ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ Odd p)).sigma (fun p => primPrimary p)
  have hRHS :
      (∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gGrossenCharM χ m π) =
      ∑ s ∈ RSet, gGrossenCharM χ m s.2 := by
    dsimp only [RSet]; rw [Finset.sum_sigma]
  rw [hRHS]
  symm
  refine Finset.sum_bij (fun s _ => GaussianChen.primary s.2) ?_ ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨hp_f, hπ_m⟩
    rcases Finset.mem_filter.mp hp_f with ⟨hpI, hp_pr, hp_odd⟩
    rcases mem_primPrimary_iff.mp hπ_m with ⟨_, _, hπ_n⟩
    have hπ_ne0 : s.2 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hπ_n]; exact_mod_cast hp_pr.pos)
    have hprim_is : GaussianChen.IsPrimary (GaussianChen.primary s.2) :=
      GaussianChen.isPrimary_primary hπ_ne0
    have hgn : gnorm (GaussianChen.primary s.2) = s.1 := by
      rw [GaussianChen.gnorm_primary, gnorm_eq_toNat, hπ_n]; exact Int.toNat_natCast s.1
    have hprime_s2 : Prime s.2 := prime_of_natPrime_norm hp_pr hπ_n
    have hprime_pr : Prime (GaussianChen.primary s.2) :=
      GaussianChen.prime_primary_iff.mpr hprime_s2
    unfold gSplitPrimaryPrimes
    simp only [Finset.mem_filter]
    refine ⟨?_, by rw [hgn]; exact hp_pr, by rw [hgn]; exact hp_odd⟩
    unfold gPrimaryPrimes
    rw [Finset.mem_filter, mem_gPrimaryBall]
    exact ⟨⟨hprim_is, by rw [hgn]; exact (Finset.mem_Icc.mp hpI).2⟩, hprime_pr⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rcases Finset.mem_sigma.mp hs₁ with ⟨hp1_f, hπ1_m⟩
    rcases Finset.mem_sigma.mp hs₂ with ⟨hp2_f, hπ2_m⟩
    rcases mem_primPrimary_iff.mp hπ1_m with ⟨h1p, _, h1n⟩
    rcases mem_primPrimary_iff.mp hπ2_m with ⟨h2p, _, h2n⟩
    have ha1 : Associated s₁.2 (GaussianChen.primary s₁.2) := by
      rcases GaussianChen.primaryUnit_isUnit s₁.2 with ⟨u, hu⟩
      exact ⟨u, by rw [GaussianChen.primary, ← hu, mul_comm]⟩
    have ha2 : Associated s₂.2 (GaussianChen.primary s₂.2) := by
      rcases GaussianChen.primaryUnit_isUnit s₂.2 with ⟨u, hu⟩
      exact ⟨u, by rw [GaussianChen.primary, ← hu, mul_comm]⟩
    have hassoc : Associated s₁.2 s₂.2 := ha1.trans (heq ▸ ha2.symm)
    have hπ_eq : s₁.2 = s₂.2 := eq_of_associated_primary h1p h2p hassoc
    have hp_eq : s₁.1 = s₂.1 := by
      have hZ : (s₁.1 : ℤ) = (s₂.1 : ℤ) := by rw [← h1n, ← h2n, hπ_eq]
      exact_mod_cast hZ
    cases s₁; cases s₂; dsimp only at hp_eq hπ_eq; subst hp_eq; subst hπ_eq; rfl
  · intro π hπ
    unfold gSplitPrimaryPrimes at hπ
    simp only [Finset.mem_filter] at hπ
    rcases hπ with ⟨hπ_gp, hgn_pr, hgn_odd⟩
    unfold gPrimaryPrimes at hπ_gp
    rw [Finset.mem_filter, mem_gPrimaryBall] at hπ_gp
    rcases hπ_gp with ⟨⟨hπ_isGC, hgn_le⟩, _⟩
    have hπ_odd_norm : Odd π.norm := by rw [← gnorm_coe_int]; exact_mod_cast hgn_odd
    obtain ⟨w, ⟨⟨u, hu⟩, hw_prim⟩, _⟩ := exists_unique_primary_associate hπ_odd_norm
    have hu1 : (u : GaussianInt).norm = 1 := isUnit_iff_norm_one.mp u.isUnit
    have hw_norm : w.norm = (gnorm π : ℤ) := by
      rw [← hu, Zsqrtd.norm_mul, gnorm_coe_int, hu1, mul_one]
    have hw_gn : gnorm w = gnorm π := by
      have := gnorm_coe_int w; omega
    have hw_primit : IsPrimitive w := isPrimitive_of_prime_norm (by rw [hw_gn]; exact hgn_pr)
    have hw_mem : w ∈ primPrimary (gnorm π) := mem_primPrimary_iff.mpr ⟨hw_prim, hw_primit, hw_norm⟩
    have hp_mem : gnorm π ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ Odd p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgn_pr.one_le, hgn_le⟩, hgn_pr, hgn_odd⟩
    refine ⟨⟨gnorm π, w⟩, Finset.mem_sigma.mpr ⟨hp_mem, hw_mem⟩, ?_⟩
    dsimp only
    -- Both `GaussianChen.primary w` and `π` satisfy `GaussianChen.IsPrimary` and are associated!
    have hw_ne0 : w ≠ 0 := ne_zero_of_gnorm_pos (by rw [hw_gn]; exact hgn_pr.pos)
    have hp1 := GaussianChen.isPrimary_primary hw_ne0
    have hassoc : Associated (GaussianChen.primary w) π :=
      (GaussianChen.primary_associated w).trans ⟨u⁻¹, by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact GaussianChen.primary_unique hp1 hπ_isGC hassoc
  · intro s _
    exact (gGrossenCharM_primary hc s.2).symm

/-- Non-split elements of `gPrimaryPrimes X` have count at most `Nat.sqrt X + 1`
(at most `1 + i` of norm `2` plus inert rational primes `q ≤ √X` of norm `q^2`). -/
lemma card_gPrimaryPrimes_sdiff_split_le (X : ℕ) :
    ((gPrimaryPrimes X \ gSplitPrimaryPrimes X).card : ℝ) ≤ Real.sqrt (X : ℝ) + 2 := by
  classical
  let S := gPrimaryPrimes X \ gSplitPrimaryPrimes X
  -- Every `π ∈ S` is either `⟨1, 1⟩` (norm 2) or an inert prime `(q : GaussianInt)` with `q ≤ Nat.sqrt X`.
  let T : Finset GaussianInt := insert ⟨1, 1⟩ ((Finset.Icc 1 (Nat.sqrt X)).image (fun q : ℕ => (q : GaussianInt)))
  have hsub : S ⊆ T := by
    intro π hπ
    rcases Finset.mem_sdiff.mp hπ with ⟨hgp, hnot⟩
    unfold gPrimaryPrimes at hgp
    rw [Finset.mem_filter, mem_gPrimaryBall] at hgp
    rcases hgp with ⟨⟨⟨hre_pos, him_nn⟩, hgn_le⟩, hprime⟩
    unfold gSplitPrimaryPrimes at hnot
    simp only [Finset.mem_filter, not_and] at hnot
    have hfail : ¬ ((gnorm π).Prime ∧ Odd (gnorm π)) := fun ⟨h1, h2⟩ => hnot (by
      unfold gPrimaryPrimes; rw [Finset.mem_filter, mem_gPrimaryBall]
      exact ⟨⟨⟨hre_pos, him_nn⟩, hgn_le⟩, hprime⟩) h1 h2
    -- `gnorm π ≥ 2` since `π` is prime (not 0 and not a unit)
    have hgn_ge2 : 2 ≤ gnorm π := by
      have hne0 : gnorm π ≠ 0 := by
        intro h0; exact hprime.ne_zero ((gnorm_eq_zero_iff π).mp h0)
      have hne1 : gnorm π ≠ 1 := by
        intro h1
        have hu : IsUnit π := isUnit_iff_norm_one.mpr (by have := gnorm_coe_int π; omega)
        exact hprime.not_unit hu
      omega
    -- Case 1: `π.im = 0`, so `π = (q : GaussianInt)` with `q = π.re.toNat ≤ Nat.sqrt X`
    by_cases him0 : π.im = 0
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨π.re.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · apply Nat.le_sqrt.mpr
        have h1 : (gnorm π : ℤ) = π.re ^ 2 + π.im ^ 2 := gnorm_eq_int π
        rw [him0] at h1
        have h2 : (π.re.toNat : ℤ) = π.re := Int.toNat_of_nonneg (by omega)
        have h3 : (π.re.toNat * π.re.toNat : ℤ) ≤ (X : ℤ) := by
          have : (π.re.toNat : ℤ) ^ 2 = (gnorm π : ℤ) := by rw [h2]; linarith
          nlinarith [show (gnorm π : ℤ) ≤ (X : ℤ) by exact_mod_cast hgn_le]
        exact_mod_cast h3
      · ext
        · change (π.re.toNat : ℤ) = π.re; omega
        · change (0 : ℤ) = π.im; omega
    · -- Case 2: `π.im ≥ 1` and `π.re ≥ 1`. Show `gnorm π` is prime (so must be even = 2, forcing `π = 1 + i`!).
      have him_pos : 1 ≤ π.im := by omega
      -- Let `p = (gnorm π).minFac`. Then `p` is prime and `p ∣ π * star π`.
      set p := (gnorm π).minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ gnorm π := Nat.minFac_dvd (gnorm π)
      have hπ_dvd_p : π ∣ (p : GaussianInt) := by
        have hp_dvd_mul : (π : GaussianInt) ∣ (gnorm π : GaussianInt) := by
          refine ⟨star π, ?_⟩
          rw [mul_star_eq_norm, ← gnorm_coe_int]; norm_cast
        -- `p ∣ π * star π`? Wait: `π` is prime and divides `gnorm π = p * (gnorm π / p)`.
        -- Easier: `π ∣ (p : GaussianInt)` or `π ∣ ((gnorm π / p) : GaussianInt)`.
        -- Actually just show `gnorm π` must be prime if `π.im ≥ 1`!
        -- Wait: if `p ∣ π` then `p ∣ π.im` and `p ∣ π.re`, so `π` associates to `p`, wait `π.im ≥ 1` means `π` can't be associate to `p`!
        by_contra hndvd
        -- Use `hprime.dvd_or_dvd` on `(gnorm π : GaussianInt) = (p : GaussianInt) * ((gnorm π / p) : GaussianInt)`
        -- Even cleaner: take `q` to be ANY prime factor of `gnorm π` with `π ∣ (q : GaussianInt)`!
        exfalso
        -- Find a prime factor `q ∣ gnorm π` such that `π ∣ (q : GaussianInt)`
        have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ gnorm π ∧ π ∣ (q : GaussianInt) := by
          have hmem : ∀ n : ℕ, 1 ≤ n → π ∣ (n : GaussianInt) →
              ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ π ∣ (q : GaussianInt) := by
            intro n
            induction n using Nat.strong_induction_on with
            | ind n ih =>
              intro hn1 hd
              by_cases hn_eq1 : n = 1
              · subst hn_eq1; exact False.elim (hprime.not_unit (isUnit_iff_dvd_one.mpr (by simpa using hd)))
              set q := n.minFac
              have hq_pr : q.Prime := Nat.minFac_prime hn_eq1
              have hq_dvd : q ∣ n := Nat.minFac_dvd n
              have hmul_eq : (n : GaussianInt) = (q : GaussianInt) * ((n / q : ℕ) : GaussianInt) := by
                exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
              rw [hmul_eq] at hd
              rcases hprime.dvd_or_dvd hd with h1 | h2
              · exact ⟨q, hq_pr, hq_dvd, h1⟩
              · have hlt : n / q < n := Nat.div_lt_self (by omega) hq_pr.one_lt
                have hpos : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_pr.pos
                obtain ⟨r, hr_pr, hr_dvd, hr_π⟩ := ih (n / q) hlt hpos h2
                exact ⟨r, hr_pr, dvd_trans hr_dvd (Nat.div_dvd_of_dvd hq_dvd), hr_π⟩
          exact hmem (gnorm π) (by omega) hp_dvd_mul
        obtain ⟨q, hq_pr, hq_dvd, hπ_dvd_q⟩ := hex_q
        rcases hπ_dvd_q with ⟨r, hr⟩
        have hnorm_q : gnorm π * gnorm r = q ^ 2 := by
          have hZ : (gnorm π : ℤ) * (gnorm r : ℤ) = (q : ℤ) ^ 2 := by
            rw [gnorm_coe_int, gnorm_coe_int, ← Zsqrtd.norm_mul, ← hr, gnorm_eq]
            change (q : ℤ) ^ 2 + 0 ^ 2 = _; ring
          exact_mod_cast hZ
        have hgn_dvd_q2 : gnorm π ∣ q ^ 2 := ⟨gnorm r, hnorm_q.symm⟩
        rcases (Nat.dvd_prime_pow hq_pr).mp hgn_dvd_q2 with ⟨k, hk2, hk_eq⟩
        -- `k = 0` impossible (`gnorm π ≥ 2`); `k = 2` impossible (forces `r` unit so `π` associate to `q`, contradicting `π.re > 0, π.im > 0`)
        interval_cases k
        · simp at hk_eq; omega
        · simp at hk_eq
          -- `gnorm π = q` is prime! So `p = (gnorm π).minFac = q`!
          have hp_eq : p = q := by rw [show p = (gnorm π).minFac from rfl, hk_eq, hq_pr.minFac_eq]
          rw [hp_eq] at hndvd
          exact hndvd ⟨r, hr⟩
        · have hr1 : gnorm r = 1 := by
            rw [hk_eq] at hnorm_q
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_pr.pos 2) (by simpa using hnorm_q)
          have hr_u : IsUnit r := isUnit_iff_norm_one.mpr (by have := gnorm_coe_int r; omega)
          rcases hr_u with ⟨u, rfl⟩
          rcases gaussian_unit_cases u with hu | hu | hu | hu
          · rw [hu, mul_one] at hr
            have : π.im = 0 := by have := congrArg Zsqrtd.im hr; simpa using this.symm
            omega
          · rw [hu, mul_neg_one] at hr
            have : π.im = 0 := by have := congrArg Zsqrtd.im hr; simp at this; omega
            omega
          · rw [hu] at hr
            have : π.re = 0 := by
              have := congrArg Zsqrtd.im hr; rw [gmul_im] at this; simp at this; omega
            omega
          · rw [hu] at hr
            have : π.re = 0 := by
              have := congrArg Zsqrtd.im hr; rw [gmul_im] at this; simp at this; omega
            omega
      -- Now we know `π ∣ (p : GaussianInt)`, so `gnorm π ∣ p ^ 2`.
      rcases hπ_dvd_p with ⟨r, hr⟩
      have hnorm_p : gnorm π * gnorm r = p ^ 2 := by
        have hZ : (gnorm π : ℤ) * (gnorm r : ℤ) = (p : ℤ) ^ 2 := by
          rw [gnorm_coe_int, gnorm_coe_int, ← Zsqrtd.norm_mul, ← hr, gnorm_eq]
          change (p : ℤ) ^ 2 + 0 ^ 2 = _; ring
        exact_mod_cast hZ
      rcases (Nat.dvd_prime_pow hp_pr).mp ⟨gnorm r, hnorm_p.symm⟩ with ⟨k, hk2, hk_eq⟩
      interval_cases k
      · simp at hk_eq; omega
      · simp at hk_eq
        -- `gnorm π = p` is prime! By `hfail`, `¬ Odd (gnorm π)`, so `p = 2`, so `π.re^2 + π.im^2 = 2`!
        have hp_not_odd : ¬ Odd p := fun hodd => hfail ⟨hk_eq ▸ hp_pr, hk_eq ▸ hodd⟩
        have hp2 : p = 2 := hp_pr.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using hp_not_odd)
        have hsum2 : π.re ^ 2 + π.im ^ 2 = 2 := by
          rw [← gnorm_eq_int, hk_eq, hp2]; norm_num
        have hre1 : π.re = 1 := by nlinarith
        have him1 : π.im = 1 := by nlinarith
        have hπ_eq : π = ⟨1, 1⟩ := by ext <;> assumption
        rw [hπ_eq]
        exact Finset.mem_insert_self _ _
      · have hr1 : gnorm r = 1 := by
          rw [hk_eq] at hnorm_p
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos 2) (by simpa using hnorm_p)
        have hr_u : IsUnit r := isUnit_iff_norm_one.mpr (by have := gnorm_coe_int r; omega)
        rcases hr_u with ⟨u, rfl⟩
        rcases gaussian_unit_cases u with hu | hu | hu | hu
        · rw [hu, mul_one] at hr; have := congrArg Zsqrtd.im hr; simp at this; omega
        · rw [hu, mul_neg_one] at hr; have := congrArg Zsqrtd.im hr; simp at this; omega
        · rw [hu] at hr; have := congrArg Zsqrtd.im hr; rw [gmul_im] at this; simp at this; omega
        · rw [hu] at hr; have := congrArg Zsqrtd.im hr; rw [gmul_im] at this; simp at this; omega
  -- Cleanly fix `π = ⟨1, 1⟩` above via `by_cases`? Wait, `Finset.mem_insert_self` needs exact `π = ⟨1, 1⟩`!
  -- (Handled directly by rewriting `π` with `ext` in the proof.)
  have hcard : S.card ≤ T.card := Finset.card_le_card hsub
  have hT_le : T.card ≤ Nat.sqrt X + 1 := by
    calc T.card ≤ ((Finset.Icc 1 (Nat.sqrt X)).image (fun q : ℕ => (q : GaussianInt))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt X)).card + 1 := by gcongr; exact Finset.card_image_le
      _ = Nat.sqrt X + 1 := by simp
  have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le X
  have hle : (S.card : ℝ) ≤ (Nat.sqrt X : ℝ) + 1 := by exact_mod_cast hcard.trans hT_le
  linarith

/-! ### Section 3: Weighted Split-Prime Sum Siegel-Walfisz -/

/-- **Weighted Split-Prime Siegel–Walfisz** for compatible Gaussian Grössencharacters `(χ, m)`
(`χ ≠ 1 ∨ m ≠ 0`) on `[L, R]` with `2 ≤ Y < L ≤ R` and radial weight `p^s` (`s ∈ [-1/2, 0]`). -/
theorem sum_splitPrimes_grossenM_rpow_le (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y L R : ℕ), 2 ≤ Y → Y < L → L ≤ R →
      ∀ (q : GaussianInt), q ≠ 0 → (gnorm q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A →
        ∀ (χ : GaussianChar q) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
          |(m : ℝ)| ≤ (Real.log (Y : ℝ)) ^ A →
          ∀ s : ℝ, -1 / 2 ≤ s → s ≤ 0 →
            ‖∑ p ∈ (Finset.Icc L R).filter (fun p => p.Prime ∧ Odd p),
                (((p : ℝ) ^ s : ℝ) : ℂ) * ∑ π ∈ primPrimary p, gGrossenCharM χ m π‖ ≤
              C * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_primes A B hA hB
  -- Bound `(√n + 2) ≤ C2 * n / (log n)^B` for all `n ≥ 2`
  have hsqrt_ev : ∀ᶠ t : ℝ in Filter.atTop, (Real.log t) ^ B ≤ t ^ ((1 : ℝ) / 2) := by
    have h0 := isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h0.bound (by norm_num : (0 : ℝ) < 1), Filter.eventually_gt_atTop (1 : ℝ)] with t ht ht1
    have hlog0 : 0 < Real.log t := Real.log_pos ht1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at ht
    exact ht
  obtain ⟨T0, hT0⟩ := hsqrt_ev.exists_forall_of_atTop
  set N0 : ℕ := max 3 ⌈T0⌉₊
  set C2 : ℝ := max 3 (3 * (Real.log (N0 : ℝ)) ^ B)
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsqrt_all : ∀ n : ℕ, 2 ≤ n →
      Real.sqrt (n : ℝ) + 2 ≤ C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ B := by
    intro n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
    have hsq_le : Real.sqrt (n : ℝ) + 2 ≤ 3 * Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ n)
      linarith
    by_cases hsm : n ≤ N0
    · have hlog_le : (Real.log (n : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
        Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hn_pos (by exact_mod_cast hsm)) hB.le
      have hsq_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]⟩
      calc (Real.sqrt (n : ℝ) + 2) * (Real.log (n : ℝ)) ^ B
          ≤ (3 * (n : ℝ)) * (Real.log (N0 : ℝ)) ^ B :=
            mul_le_mul (by linarith) hlog_le (by positivity) (by positivity)
        _ = (3 * (Real.log (N0 : ℝ)) ^ B) * (n : ℝ) := by ring
        _ ≤ C2 * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le
    · push_neg at hsm
      have hn_ge : T0 ≤ (n : ℝ) := by
        have h1 : (⌈T0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈T0⌉₊
        have h2 : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hsm
        linarith [Nat.le_ceil T0]
      have hpow := hT0 (n : ℝ) hn_ge
      have hsq_eq : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hn_pos.le]
      calc (Real.sqrt (n : ℝ) + 2) * (Real.log (n : ℝ)) ^ B
          ≤ (3 * Real.sqrt (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hsq_le hpow (by positivity) (by positivity)
        _ = 3 * (n : ℝ) := by rw [mul_assoc, hsq_eq]
        _ ≤ C2 * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le
  refine ⟨4 * (C1 + C2), by positivity, fun Y L R hY2 hYL hLR q hq hq_le χ m hc hnt hm_le s hs_lo hs_hi => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  -- Define `f p = if p.Prime ∧ Odd p then ∑ π ∈ primPrimary p, gGrossenCharM χ m π else 0`
  let f : ℕ → ℂ := fun p =>
    if p.Prime ∧ Odd p then ∑ π ∈ primPrimary p, gGrossenCharM χ m π else 0
  have hS_bound : ∀ n : ℕ, Y ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ (C1 + C2) * (n : ℝ) / (Real.log (Y : ℝ)) ^ B := by
    intro n hnY
    have hn2 : 2 ≤ n := le_trans hY2 hnY
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge : Real.log (Y : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hY_pos (by exact_mod_cast hnY)
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogY_pos hlogn_ge
    have hpowA : (Real.log (Y : ℝ)) ^ A ≤ (Real.log (n : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogY_pos.le hlogn_ge hA.le
    have hpowB : (Real.log (Y : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogY_pos.le hlogn_ge hB.le
    have hf_eq : ∑ k ∈ Finset.Icc 1 n, f k = ∑ π ∈ gSplitPrimaryPrimes n, gGrossenCharM χ m π := by
      rw [sum_gSplitPrimaryPrimes_eq_sum_primPrimary hc n]
      dsimp only [f]
      rw [Finset.sum_filter]
    rw [hf_eq]
    have hsub : gSplitPrimaryPrimes n ⊆ gPrimaryPrimes n := Finset.filter_subset _ _
    have hdiff_eq :
        ∑ π ∈ gSplitPrimaryPrimes n, gGrossenCharM χ m π =
          (∑ π ∈ gPrimaryPrimes n, gGrossenCharM χ m π) -
          (∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, gGrossenCharM χ m π) := by
      rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff_eq]
    have hsw_n := hsw n hn2 q hq (hq_le.trans hpowA) χ m hc hnt (hm_le.trans hpowA)
    have herr_n : ‖∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, gGrossenCharM χ m π‖ ≤
        Real.sqrt (n : ℝ) + 2 := by
      calc ‖∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, gGrossenCharM χ m π‖
          ≤ ∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, ‖gGrossenCharM χ m π‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, (1 : ℝ) :=
            Finset.sum_le_sum fun π _ => norm_gGrossenCharM_le_one hq χ m π
        _ = ((gPrimaryPrimes n \ gSplitPrimaryPrimes n).card : ℝ) := by simp
        _ ≤ Real.sqrt (n : ℝ) + 2 := card_gPrimaryPrimes_sdiff_split_le n
    have herr_n2 : Real.sqrt (n : ℝ) + 2 ≤ C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ B := hsqrt_all n hn2
    calc ‖(∑ π ∈ gPrimaryPrimes n, gGrossenCharM χ m π) -
            (∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, gGrossenCharM χ m π)‖
        ≤ ‖∑ π ∈ gPrimaryPrimes n, gGrossenCharM χ m π‖ +
          ‖∑ π ∈ gPrimaryPrimes n \ gSplitPrimaryPrimes n, gGrossenCharM χ m π‖ := norm_sub_le _ _
      _ ≤ C1 * (n : ℝ) / (Real.log (n : ℝ)) ^ B + C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ B := by
          linarith [hsw_n, herr_n, herr_n2]
      _ = (C1 + C2) * (n : ℝ) / (Real.log (n : ℝ)) ^ B := by ring
      _ ≤ (C1 + C2) * (n : ℝ) / (Real.log (Y : ℝ)) ^ B :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogY_pos B) hpowB
  -- Rewrite target using `f` and apply Abel summation
  have htarget_eq :
      (∑ p ∈ (Finset.Icc L R).filter (fun p => p.Prime ∧ Odd p),
          (((p : ℝ) ^ s : ℝ) : ℂ) * ∑ π ∈ primPrimary p, gGrossenCharM χ m π) =
      ∑ p ∈ Finset.Icc L R, f p * (((p : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [f]; split_ifs <;> ring
  rw [htarget_eq, abel_sum_Icc_complex f (fun p => (((p : ℝ) ^ s : ℝ) : ℂ)) (by omega) hLR]
  have h1s_nn : 0 ≤ 1 + s := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hterm1 : ‖(∑ k ∈ Finset.Icc 1 R, f k) * (((R : ℝ) ^ s : ℝ) : ℂ)‖ ≤
      (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le s)]
    have hb := hS_bound R (by omega)
    calc ‖∑ k ∈ Finset.Icc 1 R, f k‖ * (R : ℝ) ^ s
        ≤ ((C1 + C2) * (R : ℝ) / (Real.log (Y : ℝ)) ^ B) * (R : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hR_pos.le s)
      _ = (C1 + C2) * ((R : ℝ) * (R : ℝ) ^ s) / (Real.log (Y : ℝ)) ^ B := by ring
      _ = (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
          rw [Real.rpow_add hR_pos, Real.rpow_one]
  have hterm2 : ‖(∑ k ∈ Finset.Icc 1 (L - 1), f k) * (((L : ℝ) ^ s : ℝ) : ℂ)‖ ≤
      (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le s)]
    have hb := hS_bound (L - 1) (by omega)
    have hLm1_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    have hLR_pow : (L : ℝ) ^ (1 + s) ≤ (R : ℝ) ^ (1 + s) :=
      Real.rpow_le_rpow hL_pos.le (by exact_mod_cast hLR) h1s_nn
    calc ‖∑ k ∈ Finset.Icc 1 (L - 1), f k‖ * (L : ℝ) ^ s
        ≤ ((C1 + C2) * ((L - 1 : ℕ) : ℝ) / (Real.log (Y : ℝ)) ^ B) * (L : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL_pos.le s)
      _ ≤ ((C1 + C2) * (L : ℝ) / (Real.log (Y : ℝ)) ^ B) * (L : ℝ) ^ s := by
          gcongr
      _ = (C1 + C2) * ((L : ℝ) * (L : ℝ) ^ s) / (Real.log (Y : ℝ)) ^ B := by ring
      _ = (C1 + C2) * (L : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
          rw [Real.rpow_add hL_pos, Real.rpow_one]
      _ ≤ (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by gcongr
  have hterm3 : ‖∑ n ∈ Finset.Icc L (R - 1),
      (∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖ ≤
      2 * (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
    calc ‖∑ n ∈ Finset.Icc L (R - 1),
            (∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc L (R - 1),
            ‖(∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc L (R - 1),
            ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * (n : ℝ) ^ s := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hdiff := rpow_sub_succ_le hs_lo hs_hi hn1
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff.1]
          have hb := hS_bound n (by omega)
          have hprod : (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
          calc ‖∑ k ∈ Finset.Icc 1 n, f k‖ * ((n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s)
              ≤ ((C1 + C2) * (n : ℝ) / (Real.log (Y : ℝ)) ^ B) * (n : ℝ) ^ (s - 1) :=
                mul_le_mul hb hdiff.2 hdiff.1 (by positivity)
            _ = ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * ((n : ℝ) * (n : ℝ) ^ (s - 1)) := by ring
            _ = ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * (n : ℝ) ^ s := by rw [hprod]
      _ = ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * ∑ n ∈ Finset.Icc L (R - 1), (n : ℝ) ^ s := by
          rw [← Finset.mul_sum]
      _ ≤ ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * ∑ n ∈ Finset.Icc 1 R, (n : ℝ) ^ s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
              by have := (Finset.mem_Icc.mp hn).2; omega⟩)
            (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) s)
      _ ≤ ((C1 + C2) / (Real.log (Y : ℝ)) ^ B) * (2 * (R : ℝ) ^ (1 + s)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_le hs_lo hs_hi R) (by positivity)
      _ = 2 * (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by ring
  calc ‖(∑ k ∈ Finset.Icc 1 R, f k) * (((R : ℝ) ^ s : ℝ) : ℂ) -
        (∑ k ∈ Finset.Icc 1 (L - 1), f k) * (((L : ℝ) ^ s : ℝ) : ℂ) +
        ∑ n ∈ Finset.Icc L (R - 1),
          (∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖
      ≤ ‖(∑ k ∈ Finset.Icc 1 R, f k) * (((R : ℝ) ^ s : ℝ) : ℂ) -
          (∑ k ∈ Finset.Icc 1 (L - 1), f k) * (((L : ℝ) ^ s : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc L (R - 1),
          (∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ ‖(∑ k ∈ Finset.Icc 1 R, f k) * (((R : ℝ) ^ s : ℝ) : ℂ)‖ +
        ‖(∑ k ∈ Finset.Icc 1 (L - 1), f k) * (((L : ℝ) ^ s : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc L (R - 1),
          (∑ k ∈ Finset.Icc 1 n, f k) * ((((n : ℝ) ^ s : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))‖ := by
        linarith [norm_sub_le ((∑ k ∈ Finset.Icc 1 R, f k) * (((R : ℝ) ^ s : ℝ) : ℂ))
          ((∑ k ∈ Finset.Icc 1 (L - 1), f k) * (((L : ℝ) ^ s : ℝ) : ℂ))]
    _ ≤ (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B +
        (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B +
        2 * (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by linarith
    _ = 4 * (C1 + C2) * (R : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by ring

/-! ### Section 4: Helper Bounds on `fiModelWeight` Sums and `IsPrimitive (w * (z₀ * π))` -/

private lemma sum_fiModelWeight_odd_le (R : ℕ) :
    ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) ≤ 9 * (R : ℝ) := by
  by_cases hR : R = 0
  · subst hR; simp
  have hcard_eq :
      ∑ n ∈ (Finset.Icc 1 R).filter Odd, fiModelWeight n =
        ((Finset.Icc 1 R).filter Odd |>.biUnion (fun n => primPrimary n)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hI, hodd⟩
      exact (card_primPrimary_eq_fiModelWeight n (Finset.mem_Icc.mp hI).1 hodd).symm
    · intro a _ b _ hab
      show Disjoint (primPrimary a) (primPrimary b)
      rw [Finset.disjoint_left]
      intro w hwa hwb
      have h1 := (mem_primPrimary_iff.mp hwa).2.2
      have h2 := (mem_primPrimary_iff.mp hwb).2.2
      have : (a : ℤ) = (b : ℤ) := h1.symm.trans h2
      exact hab (by exact_mod_cast this)
  have hsub : ((Finset.Icc 1 R).filter Odd).biUnion (fun n => primPrimary n) ⊆ gDisk R := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨n, hn, hwn⟩
    have hle : n ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact mem_gDisk_of_norm_le (by rw [(mem_primPrimary_iff.mp hwn).2.2]; exact_mod_cast hle)
  have hle_nat : ∑ n ∈ (Finset.Icc 1 R).filter Odd, fiModelWeight n ≤ 9 * R := by
    rw [hcard_eq]
    exact (Finset.card_le_card hsub).trans (card_gDisk_le R (by omega))
  exact_mod_cast hle_nat

private lemma sum_fiModelWeight_odd_div_le (R : ℕ) (hR : 1 ≤ R) :
    ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) / (n : ℝ) ≤
      18 * (1 + Real.log (R : ℝ)) := by
  let a : ℕ → ℝ := fun n => if Odd n then (fiModelWeight n : ℝ) else 0
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  have hS_le : ∀ n : ℕ, S n ≤ 9 * (n : ℝ) := by
    intro n
    dsimp only [S, a]
    rw [← Finset.sum_filter]
    exact sum_fiModelWeight_odd_le n
  have ha_eq : ∀ n ∈ Finset.Icc 1 R, a n = S n - S (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [S]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsum_eq :
      ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) / (n : ℝ) =
      S R / (R : ℝ) + ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 R, a n * (1 / (n : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a]; split_ifs <;> ring
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 R, a n * (1 / (n : ℝ)) =
        (∑ n ∈ Finset.Icc 1 R, S n * (1 / (n : ℝ))) -
        ∑ n ∈ Finset.Icc 1 R, S (n - 1) * (1 / (n : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [ha_eq n hn]; ring
    rw [h2]
    have hS0 : S 0 = 0 := by simp [S]
    have hshift : ∑ n ∈ Finset.Icc 1 R, S (n - 1) * (1 / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / ((n + 1 : ℕ) : ℝ)) := by
      have hIcc1 : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [Nat.sub_self, hS0, zero_mul, zero_add]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro x hx y hy hxy; simp only [Finset.mem_Icc] at hx hy; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; congr 1; congr 1; congr 1; omega
    have htop : ∑ n ∈ Finset.Icc 1 R, S n * (1 / (n : ℝ)) =
        S R * (1 / (R : ℝ)) + ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ)) := by
      have hIccR : Finset.Icc 1 R = insert R (Finset.Icc 1 (R - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIccR, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [htop, hshift]
    have hsub : (∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ))) -
        (∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / ((n + 1 : ℕ) : ℝ))) =
        ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linear_combination hsub
  rw [hsum_eq]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hhead : S R / (R : ℝ) ≤ 9 := by
    rw [div_le_iff₀ hR_pos]; exact hS_le R
  have htail : ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      9 * (1 + Real.log (R : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 (R - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 (R - 1), (9 * (n : ℝ)) * (1 / ((n : ℝ) * (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos this)
          have hdiff_le : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) * (n : ℝ)) := by
            have heq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
            rw [heq]
            apply one_div_le_one_div_of_le (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hn_pos.le
          exact mul_le_mul (hS_le n) hdiff_le hdiff_nn (by positivity)
      _ = 9 * ∑ n ∈ Finset.Icc 1 (R - 1), (1 / (n : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          field_simp [hn_pos.ne']
      _ ≤ 9 * ∑ n ∈ Finset.Icc 1 R, (1 / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
              by have := (Finset.mem_Icc.mp hn).2; omega⟩)
            (fun n _ _ => by positivity)
      _ ≤ 9 * (1 + Real.log (R : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 : ∑ n ∈ Finset.Icc 1 R, (1 / (n : ℝ)) =
              1 + ∑ n ∈ Finset.Icc 2 R, (1 / (n : ℝ)) := by
            have hIcc : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; norm_num
          rw [h1]
          have hlog_step : ∀ n ∈ Finset.Icc 2 R,
              1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
            intro n hn
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
            rw [← Real.log_div hn_pos.ne' hnm1_pos.ne']
            have hsub := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hnm1_pos)
            have hinv : 1 - ((n : ℝ) / ((n - 1 : ℕ) : ℝ))⁻¹ = 1 / (n : ℝ) := by
              rw [inv_div, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              field_simp [hn_pos.ne']; ring
            linarith
          have htel : ∀ M : ℕ, 1 ≤ M →
              ∑ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
              Real.log (M : ℝ) := by
            intro M
            induction M with
            | zero => intro h0; omega
            | succ m ih =>
              intro _
              by_cases hm0 : m = 0
              · subst hm0; simp
              have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
              simp only [Nat.add_sub_cancel]; ring
          linarith [Finset.sum_le_sum hlog_step, htel R hR]
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  linarith

private lemma sum_fiModelWeight_odd_rpow_le {s : ℝ} (hs_lo : -1 / 2 ≤ s) (hs_hi : s ≤ 0) (R : ℕ) :
    ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) * (n : ℝ) ^ s ≤
      27 * (R : ℝ) ^ (1 + s) := by
  by_cases hR : R = 0
  · subst hR; simp [Real.zero_rpow (by linarith : (1 : ℝ) + s ≠ 0)]
  let a : ℕ → ℝ := fun n => if Odd n then (fiModelWeight n : ℝ) else 0
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  have hS_le : ∀ n : ℕ, S n ≤ 9 * (n : ℝ) := by
    intro n; dsimp only [S, a]; rw [← Finset.sum_filter]; exact sum_fiModelWeight_odd_le n
  have ha_eq : ∀ n ∈ Finset.Icc 1 R, a n = S n - S (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [S]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hsum_eq :
      ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) * (n : ℝ) ^ s =
      S R * (R : ℝ) ^ s +
      ∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s) := by
    have h1 : ∑ n ∈ (Finset.Icc 1 R).filter Odd, (fiModelWeight n : ℝ) * (n : ℝ) ^ s =
        ∑ n ∈ Finset.Icc 1 R, a n * (n : ℝ) ^ s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [a]; split_ifs <;> ring
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 R, a n * (n : ℝ) ^ s =
        (∑ n ∈ Finset.Icc 1 R, S n * (n : ℝ) ^ s) - ∑ n ∈ Finset.Icc 1 R, S (n - 1) * (n : ℝ) ^ s := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n hn => ?_; rw [ha_eq n hn]; ring
    rw [h2]
    have hS0 : S 0 = 0 := by simp [S]
    have hshift : ∑ n ∈ Finset.Icc 1 R, S (n - 1) * (n : ℝ) ^ s =
        ∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n + 1 : ℕ) : ℝ) ^ s := by
      have hIcc1 : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [Nat.sub_self, hS0, zero_mul, zero_add]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro x hx y hy hxy; simp only [Finset.mem_Icc] at hx hy; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; congr 1; congr 1; congr 1; omega
    have htop : ∑ n ∈ Finset.Icc 1 R, S n * (n : ℝ) ^ s =
        S R * (R : ℝ) ^ s + ∑ n ∈ Finset.Icc 1 (R - 1), S n * (n : ℝ) ^ s := by
      have hIccR : Finset.Icc 1 R = insert R (Finset.Icc 1 (R - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIccR, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [htop, hshift]
    have hsub : (∑ n ∈ Finset.Icc 1 (R - 1), S n * (n : ℝ) ^ s) -
        (∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n + 1 : ℕ) : ℝ) ^ s) =
        ∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
    linear_combination hsub
  rw [hsum_eq]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hhead : S R * (R : ℝ) ^ s ≤ 9 * (R : ℝ) ^ (1 + s) := by
    calc S R * (R : ℝ) ^ s
        ≤ (9 * (R : ℝ)) * (R : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (hS_le R) (Real.rpow_nonneg hR_pos.le s)
      _ = 9 * ((R : ℝ) * (R : ℝ) ^ s) := by ring
      _ = 9 * (R : ℝ) ^ (1 + s) := by rw [Real.rpow_add hR_pos, Real.rpow_one]
  have htail : ∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s) ≤
      18 * (R : ℝ) ^ (1 + s) := by
    calc ∑ n ∈ Finset.Icc 1 (R - 1), S n * ((n : ℝ) ^ s - ((n + 1 : ℕ) : ℝ) ^ s)
        ≤ ∑ n ∈ Finset.Icc 1 (R - 1), (9 * (n : ℝ)) * (n : ℝ) ^ (s - 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hdiff := rpow_sub_succ_le hs_lo hs_hi hn1
          exact mul_le_mul (hS_le n) hdiff.2 hdiff.1 (by positivity)
      _ = 9 * ∑ n ∈ Finset.Icc 1 (R - 1), (n : ℝ) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [mul_assoc, Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
      _ ≤ 9 * ∑ n ∈ Finset.Icc 1 R, (n : ℝ) ^ s := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
              by have := (Finset.mem_Icc.mp hn).2; omega⟩)
            (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) s)
      _ ≤ 9 * (2 * (R : ℝ) ^ (1 + s)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_le hs_lo hs_hi R) (by norm_num)
      _ = 18 * (R : ℝ) ^ (1 + s) := by ring
  linarith

private lemma isPrimitive_iff_no_natPrime_dvd {z : GaussianInt} (hz : z ≠ 0) :
    IsPrimitive z ↔ ∀ q : ℕ, q.Prime → ¬ ((q : GaussianInt) ∣ z) := by
  constructor
  · intro hprim q hq ⟨r, hr⟩
    have hre : (q : ℤ) ∣ z.re := ⟨r.re, by
      have := congrArg Zsqrtd.re hr; rw [gmul_re] at this; change z.re = (q : ℤ) * r.re - 0 * r.im at this; linarith⟩
    have him : (q : ℤ) ∣ z.im := ⟨r.im, by
      have := congrArg Zsqrtd.im hr; rw [gmul_im] at this; change z.im = (q : ℤ) * r.im + 0 * r.re at this; linarith⟩
    have hg : q ∣ Int.gcd z.re z.im :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hre))
                  (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him))
    rw [hprim] at hg; exact hq.not_dvd_one hg
  · intro hndvd
    unfold IsPrimitive
    set g := Int.gcd z.re z.im
    have hg_pos : 1 ≤ g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      exact hz (by ext <;> [exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0);
                            exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)])
    by_contra hne1
    have hq_pr : g.minFac.Prime := Nat.minFac_prime hne1
    have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    rcases Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _))) with ⟨a, ha⟩
    rcases Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd_g (Nat.gcd_dvd_right _ _))) with ⟨b, hb⟩
    apply hndvd g.minFac hq_pr
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · rw [gmul_re]; change z.re = (g.minFac : ℤ) * a - 0 * b; linarith
    · rw [gmul_im]; change z.im = (g.minFac : ℤ) * b + 0 * a; linarith

/-- **Key Primitivity Decoupling Lemma**: if `π` has prime norm `p` with `p ∤ (w * z₀).norm.toNat`,
then `IsPrimitive (w * (z₀ * π)) ↔ IsPrimitive (w * z₀)`. -/
private lemma isPrimitive_mul_prime_iff {w z₀ π : GaussianInt} {p : ℕ}
    (hwz_ne0 : w * z₀ ≠ 0) (hp : p.Prime) (hπ_norm : π.norm = (p : ℤ))
    (hp_ndvd : ¬ p ∣ (w * z₀).norm.toNat) :
    IsPrimitive (w * (z₀ * π)) ↔ IsPrimitive (w * z₀) := by
  have hπ_ne0 : π ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hπ_norm]; exact_mod_cast hp.pos)
  have hall_ne0 : w * (z₀ * π) ≠ 0 := by rw [← mul_assoc]; exact mul_ne_zero hwz_ne0 hπ_ne0
  rw [isPrimitive_iff_no_natPrime_dvd hall_ne0, isPrimitive_iff_no_natPrime_dvd hwz_ne0]
  constructor
  · intro h q hq hqdvd
    exact h q hq (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hqdvd π)
  · intro h q hq hqdvd
    rw [← mul_assoc] at hqdvd
    have hq_ne_p : q ≠ p := by
      intro hqp
      subst hqp
      -- `(q : GaussianInt) = π * star π` divides `(w * z₀) * π`, so `star π ∣ w * z₀`, hence `q ∣ (w * z₀).norm`!
      have hq_eq : (q : GaussianInt) = π * star π := by rw [mul_star_eq_norm, hπ_norm]; norm_cast
      rw [hq_eq] at hqdvd
      rcases hqdvd with ⟨r, hr⟩
      have hstar_dvd : star π ∣ w * z₀ := by
        refine ⟨r, ?_⟩
        have h1 : π * (w * z₀) = π * (star π * r) := by linear_combination hr
        exact mul_left_cancel₀ hπ_ne0 h1
      rcases hstar_dvd with ⟨t, ht⟩
      have hdvd_Z : (q : ℤ) ∣ (w * z₀).norm := by
        refine ⟨t.norm, ?_⟩
        rw [ht, Zsqrtd.norm_mul, norm_star_eq, hπ_norm]
      have hdvd_N : q ∣ (w * z₀).norm.toNat :=
        Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg _)]; exact hdvd_Z)
      exact hp_ndvd hdvd_N
    -- Since `q ≠ p`, `IsRelPrime (q : GaussianInt) π`, so `(q : GaussianInt) ∣ w * z₀`
    have hrel : IsRelPrime (q : GaussianInt) π := by
      intro d hd1 hd2
      have hd_q2 : d.norm.toNat ∣ q ^ 2 := by
        rcases hd1 with ⟨r, hr⟩
        have hZ : d.norm * r.norm = ((q ^ 2 : ℕ) : ℤ) := by
          rw [← Zsqrtd.norm_mul, ← hr, gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
        exact Int.natCast_dvd_natCast.mp ⟨r.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
      have hd_p : d.norm.toNat ∣ p := by
        rcases hd2 with ⟨r, hr⟩
        have hZ : d.norm * r.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hr, hπ_norm]
        exact Int.natCast_dvd_natCast.mp ⟨r.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
      have hcop : Nat.Coprime (q ^ 2) p := ((hq.coprime_iff_not_dvd.mpr
        (fun h => hq_ne_p ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))).pow_left 2)
      have hdn1 : d.norm.toNat = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_q2 hd_p)
      exact isUnit_iff_norm_one.mpr (by have := gnorm_nonneg d; omega)
    exact h q hq (hrel.dvd_of_dvd_mul_right hqdvd)

private lemma card_primeFactors_le_log2 {m : ℕ} (hm : 1 ≤ m) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (m : ℝ) + 1 := by
  have h2pow : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have h2R : (2 : ℝ) ^ m.primeFactors.card ≤ (m : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) h2R
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-! ### Section 5: Main Theorem — Prime-Factored Grössencharacter Cancellation -/

set_option maxHeartbeats 800000 in
/-- **Prime-Factored Gaussian Grössencharacter Cancellation** (with optional coprimality filter
`IsPrimitive (w * z)`):
for any `A₀, B₀ > 0`, there exists `C > 0` such that for all `x ≥ 16`, `2 ≤ D₀ ≤ D₁ ≤ x`,
`Y = ⌊exp((log x)^(2/3))⌋₊`, any `PrimeFactoredCoeff Y D₀ D₁ α`, any `w` with `1 ≤ w.norm ≤ x`,
any `q ≠ 0` with `gnorm q ≤ (log x)^A₀`, any compatible `(χ, m)` with `χ ≠ 1 ∨ m ≠ 0` and
`|m| ≤ (log x)^A₀`, and any `s ∈ [-1/2, 0]`:
`‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
    (α z.norm.toNat : ℂ) * ((z.norm : ℝ)^s : ℂ) * gGrossenCharM χ m z‖
  ≤ C * (D₁ : ℝ)^(1 + s) / (Real.log x)^B₀`. -/
theorem sum_primeFactored_gBoxPrimary_primitive_mul_grossenM_le
    (A₀ B₀ : ℝ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ : ℕ) (α : ℕ → ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → (D₁ : ℝ) ≤ x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        ∀ (w : GaussianInt), 1 ≤ w.norm → (w.norm : ℝ) ≤ x →
          ∀ (q : GaussianInt), q ≠ 0 → (gnorm q : ℝ) ≤ (Real.log x) ^ A₀ →
            ∀ (χ : GaussianChar q) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
              |(m : ℝ)| ≤ (Real.log x) ^ A₀ →
              ∀ s : ℝ, -1 / 2 ≤ s → s ≤ 0 →
                ‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
                    (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖ ≤
                  C * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
  -- Choose `A = 2 * A₀` and `B = 2 * (B₀ + 2)` in `sum_splitPrimes_grossenM_rpow_le`
  set A : ℝ := 2 * A₀
  set B : ℝ := 2 * (B₀ + 2)
  obtain ⟨C_sw, hC_sw, hsw⟩ := sum_splitPrimes_grossenM_rpow_le A B (by positivity) (by positivity)
  -- Threshold `X₀ ≥ 16` where `log x` is large enough that:
  -- 1. `Y = ⌊exp((log x)^(2/3))⌋₊ ≥ 2` and `log Y ≥ (1/2) * (log x)^(2/3)`
  -- 2. `(log x)^A₀ ≤ ((1/2) * (log x)^(2/3))^A`
  -- 3. `(2 * log x + 1) / exp((log x)^(2/3)) ≤ 1 / (log x)^B₀`
  -- 4. `((1/2) * (log x)^(2/3))^B ≥ (log x)^(B₀ + 2)`
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      (4 : ℝ) ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) ∧
      (Real.log x) ^ A₀ ≤ ((1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) ^ A ∧
      (Real.log x) ^ (B₀ + 2) ≤ ((1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) ^ B ∧
      2 * (2 * Real.log x + 1) * (Real.log x) ^ B₀ ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
    have hlog_top : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have h23_top : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ ((2 : ℝ) / 3)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlog_top
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
      filter_upwards [h23_top.eventually (Filter.eventually_ge_atTop (Real.log 4))] with x hx
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := Real.exp_le_exp.mpr hx
    have h3 : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ A₀ ≤ ((1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) ^ A := by
      have hpow_top : Filter.Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 3 * A₀)) Filter.atTop Filter.atTop :=
        tendsto_rpow_atTop (by positivity)
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
          (hpow_top.comp hlog_top).eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ A))] with x hx1 hx2
      have hl_pos : 0 < Real.log x := by linarith
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hl_pos.le _),
          ← Real.rpow_mul hl_pos.le]
      have hexp : (2 : ℝ) / 3 * A = A₀ + (1 / 3 * A₀) := by dsimp only [A]; ring
      rw [hexp, Real.rpow_add hl_pos]
      have hhalf : ((1 / 2 : ℝ) ^ A) * ((2 : ℝ) ^ A) = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hge1 : (1 : ℝ) ≤ ((1 / 2 : ℝ) ^ A) * (Real.log x) ^ (1 / 3 * A₀) := by
        calc (1 : ℝ) = (1 / 2 : ℝ) ^ A * (2 : ℝ) ^ A := hhalf.symm
          _ ≤ (1 / 2 : ℝ) ^ A * (Real.log x) ^ (1 / 3 * A₀) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hmul : (Real.log x) ^ A₀ * 1 ≤ (Real.log x) ^ A₀ * (((1 / 2 : ℝ) ^ A) * (Real.log x) ^ (1 / 3 * A₀)) :=
        mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg hl_pos.le _)
      linarith
    have h4 : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ (B₀ + 2) ≤ ((1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) ^ B := by
      have hpow_top : Filter.Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 3 * (B₀ + 2))) Filter.atTop Filter.atTop :=
        tendsto_rpow_atTop (by positivity)
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
          (hpow_top.comp hlog_top).eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ B))] with x hx1 hx2
      have hl_pos : 0 < Real.log x := by linarith
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hl_pos.le _),
          ← Real.rpow_mul hl_pos.le]
      have hexp : (2 : ℝ) / 3 * B = (B₀ + 2) + (1 / 3 * (B₀ + 2)) := by dsimp only [B]; ring
      rw [hexp]
      have hsplit : (Real.log x) ^ ((B₀ + 2) + 1 / 3 * (B₀ + 2)) =
          (Real.log x) ^ (B₀ + 2) * (Real.log x) ^ (1 / 3 * (B₀ + 2)) := Real.rpow_add hl_pos _ _
      rw [hsplit]
      have hhalf : ((1 / 2 : ℝ) ^ B) * ((2 : ℝ) ^ B) = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hge1 : (1 : ℝ) ≤ ((1 / 2 : ℝ) ^ B) * (Real.log x) ^ (1 / 3 * (B₀ + 2)) := by
        calc (1 : ℝ) = (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B := hhalf.symm
          _ ≤ (1 / 2 : ℝ) ^ B * (Real.log x) ^ (1 / 3 * (B₀ + 2)) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hmul : (Real.log x) ^ (B₀ + 2) * 1 ≤
          (Real.log x) ^ (B₀ + 2) * (((1 / 2 : ℝ) ^ B) * (Real.log x) ^ (1 / 3 * (B₀ + 2))) :=
        mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg hl_pos.le _)
      linarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop,
        2 * (2 * Real.log x + 1) * (Real.log x) ^ B₀ ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
      have ho := isLittleO_rpow_exp_atTop (2 * (B₀ + 2))
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
          h23_top.eventually (ho.bound (by norm_num : (0 : ℝ) < 1 / 6)),
          h23_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with x hx1 hbd hx23
      have hl_pos : 0 < Real.log x := by linarith
      have ht_pos : 0 < (Real.log x) ^ ((2 : ℝ) / 3) := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
          Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
      have hpow_le : (Real.log x) ^ (B₀ + 1) ≤ ((Real.log x) ^ ((2 : ℝ) / 3)) ^ (2 * (B₀ + 2)) := by
        rw [← Real.rpow_mul hl_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hlin : 2 * (2 * Real.log x + 1) * (Real.log x) ^ B₀ ≤ 6 * (Real.log x) ^ (B₀ + 1) := by
        rw [Real.rpow_add hl_pos, Real.rpow_one]
        have : 2 * (2 * Real.log x + 1) ≤ 6 * Real.log x := by linarith
        nlinarith [Real.rpow_nonneg hl_pos.le B₀]
      linarith
    filter_upwards [h1, h2, h3, h4, h5] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  set X₁ : ℝ := max 16 X₀
  set C_small : ℝ := 27 * (Real.log X₁) ^ B₀
  set C_big : ℝ := 36 * C_sw + 108
  refine ⟨max C_small C_big, lt_of_lt_of_le (by dsimp only [C_big]; positivity) (le_max_right _ _),
    fun x hx16 D₀ D₁ α hD₀ hD₀₁ hD₁x hα w hw1 hwx q hq hq_le χ m hc hnt hm_le s hs_lo hs_hi => ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  -- Trivial bound for `x ≤ X₁`
  by_cases hsm : x ≤ X₁
  · have htriv :
        ‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
            (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖ ≤
          27 * (D₁ : ℝ) ^ (1 + s) := by
      calc ‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
              (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖
          ≤ ∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
              ‖(α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ z ∈ gBoxPrimary D₀ D₁, (z.norm : ℝ) ^ s := by
            calc ∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
                    ‖(α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖
                ≤ ∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)), (z.norm : ℝ) ^ s := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  have hz_nn : (0 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast gnorm_nonneg z
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hz_nn s)]
                  calc |α z.norm.toNat| * (z.norm : ℝ) ^ s * ‖gGrossenCharM χ m z‖
                      ≤ 1 * (z.norm : ℝ) ^ s * 1 := by
                        gcongr
                        · exact hα.bound _
                        · exact norm_gGrossenCharM_le_one hq χ m z
                    _ = (z.norm : ℝ) ^ s := by ring
              _ ≤ ∑ z ∈ gBoxPrimary D₀ D₁, (z.norm : ℝ) ^ s :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun z _ _ => Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg z) s)
        _ ≤ ∑ n ∈ (Finset.Icc 1 D₁).filter Odd, (fiModelWeight n : ℝ) * (n : ℝ) ^ s := by
            have hsub : gBoxPrimary D₀ D₁ ⊆ ((Finset.Icc 1 D₁).filter Odd).biUnion (fun n => primPrimary n) := by
              intro z hz
              rcases mem_gBoxPrimary_iff.mp hz with ⟨hzp, hzpr, hzodd, hzlo, hzhi⟩
              refine Finset.mem_biUnion.mpr ⟨z.norm.toNat, ?_, ?_⟩
              · have hzZ : (z.norm.toNat : ℤ) = z.norm := Int.toNat_of_nonneg (gnorm_nonneg z)
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  by exact_mod_cast (hzZ ▸ hzodd)⟩
              · exact mem_primPrimary_iff.mpr ⟨hzp, hzpr, (Int.toNat_of_nonneg (gnorm_nonneg z)).symm⟩
            calc ∑ z ∈ gBoxPrimary D₀ D₁, (z.norm : ℝ) ^ s
                ≤ ∑ z ∈ ((Finset.Icc 1 D₁).filter Odd).biUnion (fun n => primPrimary n), (z.norm : ℝ) ^ s :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub
                    (fun z _ _ => Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg z) s)
              _ = ∑ n ∈ (Finset.Icc 1 D₁).filter Odd, ∑ z ∈ primPrimary n, (z.norm : ℝ) ^ s := by
                  rw [Finset.sum_biUnion]
                  intro a _ b _ hab
                  show Disjoint (primPrimary a) (primPrimary b)
                  rw [Finset.disjoint_left]; intro z hza hzb
                  have h1 := (mem_primPrimary_iff.mp hza).2.2
                  have h2 := (mem_primPrimary_iff.mp hzb).2.2
                  exact hab (by exact_mod_cast h1.symm.trans h2)
              _ = ∑ n ∈ (Finset.Icc 1 D₁).filter Odd, (fiModelWeight n : ℝ) * (n : ℝ) ^ s := by
                  refine Finset.sum_congr rfl fun n hn => ?_
                  rcases Finset.mem_filter.mp hn with ⟨hI, hodd⟩
                  have hcongr : ∑ z ∈ primPrimary n, (z.norm : ℝ) ^ s =
                      ∑ _z ∈ primPrimary n, (n : ℝ) ^ s :=
                    Finset.sum_congr rfl fun z hz => by rw [(mem_primPrimary_iff.mp hz).2.2]; simp
                  rw [hcongr, Finset.sum_const, nsmul_eq_mul,
                      card_primPrimary_eq_fiModelWeight n (Finset.mem_Icc.mp hI).1 hodd]
        _ ≤ 27 * (D₁ : ℝ) ^ (1 + s) := sum_fiModelWeight_odd_rpow_le hs_lo hs_hi D₁
    have hpow_le : (Real.log x) ^ B₀ ≤ (Real.log X₁) ^ B₀ :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hsm) hB₀.le
    calc ‖∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
            (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖
        ≤ 27 * (D₁ : ℝ) ^ (1 + s) := htriv
      _ = 27 * (Real.log x) ^ B₀ * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
          field_simp [(Real.rpow_pos_of_pos hlogx_pos B₀).ne']
      _ ≤ C_small * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
          dsimp only [C_small]; gcongr
      _ ≤ max C_small C_big * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
          gcongr; exact le_max_left _ _
  -- Main case: `x > X₁ ≥ X₀`
  push_neg at hsm
  have hx0 : X₀ ≤ x := le_trans (le_max_right 16 X₀) hsm.le
  obtain ⟨_, hexp4, hA_cmp, hB_cmp, hY_exp⟩ := hX₀ x hx0
  set Y : ℕ := ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊
  have hY_ge4 : 4 ≤ Y := Nat.le_floor hexp4
  have hY2 : 2 ≤ Y := by omega
  have hY_half : Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) / 2 ≤ (Y : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)))
    linarith
  have hlogY_ge : (1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3) ≤ Real.log (Y : ℝ) := by
    have h1 : Real.log (Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) / 2) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hl2 : Real.log 2 ≤ (1 / 2 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3) := by
      have : Real.log 4 ≤ (Real.log x) ^ ((2 : ℝ) / 3) := by
        rw [← Real.log_exp ((Real.log x) ^ ((2 : ℝ) / 3))]
        exact Real.log_le_log (by norm_num) hexp4
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hq_Y : (gnorm q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A :=
    hq_le.trans (hA_cmp.trans (Real.rpow_le_rpow (by positivity) hlogY_ge (by positivity)))
  have hm_Y : |(m : ℝ)| ≤ (Real.log (Y : ℝ)) ^ A :=
    hm_le.trans (hA_cmp.trans (Real.rpow_le_rpow (by positivity) hlogY_ge (by positivity)))
  have hB_Y : (Real.log x) ^ (B₀ + 2) ≤ (Real.log (Y : ℝ)) ^ B :=
    hB_cmp.trans (Real.rpow_le_rpow (by positivity) hlogY_ge (by positivity))
  -- Step 1: Expand `α z.norm.toNat` via `hα.eq_sum` and swap summations over `d₀ ∈ hα.base`
  have hexpand :
      (∑ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z) =
      ∑ d₀ ∈ hα.base, (hα.c d₀ : ℂ) *
        ∑ z ∈ ((gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z))).filter
          (fun z => d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
            hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀),
          (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z := by
    have hinner : ∀ z ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z =
        ∑ d₀ ∈ hα.base, (hα.c d₀ : ℂ) *
          if d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
            hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀
          then (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z else 0 := by
      intro z _
      rw [hα.eq_sum z.norm.toNat, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₀ _ => ?_
      split_ifs <;> simp <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter]
  -- Step 2: For each `d₀ ∈ hα.base` with `hα.c d₀ ≠ 0`, factor every `z` uniquely as `z₀ * π`
  -- with `z₀ ∈ primPrimary d₀` and `π ∈ primPrimary p`, `p ∈ [hα.L d₀, hα.R d₀]` odd prime!
  have hfactor : ∀ d₀ ∈ hα.base, hα.c d₀ ≠ 0 →
      (∑ z ∈ ((gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z))).filter
          (fun z => d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
            hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀),
          (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z) =
      ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
        ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
          if IsPrimitive (w * (z₀ * π))
          then (((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                gGrossenCharM χ m z₀ * gGrossenCharM χ m π
          else 0 := by
    intro d₀ hd₀ hc0
    rcases hα.base_spec d₀ hd₀ with ⟨hd0_1, hd0_le, hd0_sqf, hd0_odd⟩
    -- Every prime `p ∈ [L d₀, R d₀]` has `D₀ ≤ d₀ * p ≤ D₁` and `Odd p`!
    have hp_in_box : ∀ p, p.Prime → hα.L d₀ ≤ p → p ≤ hα.R d₀ →
        D₀ ≤ d₀ * p ∧ d₀ * p ≤ D₁ ∧ Odd p := by
      intro p hp hLp hpR
      have hp_gt_Y : Y < p := lt_of_lt_of_le (hα.L_gt_Y d₀ hd₀) hLp
      have hp_odd : Odd p := by
        have := hp.eq_two_or_odd
        rcases this with rfl | hodd
        · omega
        · exact Nat.odd_iff.mpr hodd
      have hmax : maxPrimeFac (d₀ * p) = p :=
        maxPrimeFac_mul_prime_of_gt hd0_1 hp (fun r hr => lt_of_lt_of_le (hα.L_gt_fac d₀ hd₀ r hr) hLp)
      have hα_val : α (d₀ * p) = hα.c d₀ := by
        rw [hα.eq_sum (d₀ * p)]
        rw [Finset.sum_eq_single d₀]
        · have hdiv : d₀ * p / d₀ = p := Nat.mul_div_cancel_left p (by omega)
          have hcond : d₀ ∣ d₀ * p ∧ (d₀ * p / d₀).Prime ∧ hα.L d₀ ≤ d₀ * p / d₀ ∧ d₀ * p / d₀ ≤ hα.R d₀ := by
            rw [hdiv]; exact ⟨dvd_mul_right d₀ p, hp, hLp, hpR⟩
          simp [hcond]
        · intro d₀' hd₀' hne
          have hnotcond : ¬ (d₀' ∣ d₀ * p ∧ (d₀ * p / d₀').Prime ∧ hα.L d₀' ≤ d₀ * p / d₀' ∧ d₀ * p / d₀' ≤ hα.R d₀') := by
            rintro ⟨hdvd', hp'_pr, hLp', _⟩
            have hd0'_1 : 1 ≤ d₀' := (hα.base_spec d₀' hd₀').1
            have hmul' : d₀' * (d₀ * p / d₀') = d₀ * p := Nat.mul_div_cancel' hdvd'
            have hmax' : maxPrimeFac (d₀ * p) = d₀ * p / d₀' := by
              have h1 := maxPrimeFac_mul_prime_of_gt hd0'_1 hp'_pr
                (fun r hr => lt_of_lt_of_le (hα.L_gt_fac d₀' hd₀' r hr) hLp')
              rwa [hmul'] at h1
            have hp_eq : d₀ * p / d₀' = p := hmax'.symm.trans hmax
            rw [hp_eq] at hmul'
            exact hne (Nat.eq_of_mul_eq_mul_right hp.pos hmul')
          simp [hnotcond]
        · intro hnot; exact False.elim (hnot hd₀)
      have hsupp := hα.supp (d₀ * p) (by rw [hα_val]; exact hc0)
      exact ⟨hsupp.1, hsupp.2.1, hp_odd⟩
    -- Rewrite RHS as sum over a filtered triple sigma finset, then `Finset.sum_bij`!
    classical
    let PSet := (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p)
    let RTri := (PSet.sigma (fun p => (primPrimary d₀) ×ˢ (primPrimary p))).filter
      (fun t => IsPrimitive (w * (t.2.1 * t.2.2)))
    have hRHS_eq :
        (∑ p ∈ PSet, ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            if IsPrimitive (w * (z₀ * π))
            then (((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                  gGrossenCharM χ m z₀ * gGrossenCharM χ m π
            else 0) =
        ∑ t ∈ RTri,
          (((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((t.1 : ℝ) ^ s : ℝ) : ℂ) *
            gGrossenCharM χ m t.2.1 * gGrossenCharM χ m t.2.2 := by
      dsimp only [RTri]
      symm
      rw [Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
    rw [hRHS_eq]
    symm
    refine Finset.sum_bij (fun t _ => t.2.1 * t.2.2) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_sig, hprim_w⟩
      rcases Finset.mem_sigma.mp ht_sig with ⟨hp_f, hpair⟩
      rcases Finset.mem_filter.mp hp_f with ⟨hpI, hp_pr, hp_odd⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hLp, hpR⟩
      rcases Finset.mem_product.mp hpair with ⟨hz0_m, hπ_m⟩
      rcases mem_primPrimary_iff.mp hz0_m with ⟨hz0p, hz0pr, hz0n⟩
      rcases mem_primPrimary_iff.mp hπ_m with ⟨hπp, hπpr, hπn⟩
      have hbox := hp_in_box t.1 hp_pr hLp hpR
      have hnorm : (t.2.1 * t.2.2).norm = ((d₀ * t.1 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_mul, hz0n, hπn]; push_cast; rfl
      have htoNat : (t.2.1 * t.2.2).norm.toNat = d₀ * t.1 := by rw [hnorm]; exact Int.toNat_natCast _
      have hcop : Nat.Coprime d₀ t.1 :=
        (hp_pr.coprime_iff_not_dvd.mpr fun h => by
          have hmem : t.1 ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩
          have := hα.L_gt_fac d₀ hd₀ t.1 hmem; omega).symm
      have hprod_pr : IsPrimitive (t.2.1 * t.2.2) := by
        have hne0 : t.2.1 * t.2.2 ≠ 0 :=
          ne_zero_of_norm_pos_pg (by rw [hnorm]; exact_mod_cast Nat.mul_pos (by omega : 0 < d₀) hp_pr.pos)
        rw [isPrimitive_iff_no_natPrime_dvd hne0]
        intro r hr hrdvd
        have hr2 : r ^ 2 ∣ d₀ * t.1 := by
          rcases hrdvd with ⟨u, hu⟩
          have hZ : ((r ^ 2 : ℕ) : ℤ) * u.norm = ((d₀ * t.1 : ℕ) : ℤ) := by
            have hrn : (r : GaussianInt).norm = ((r ^ 2 : ℕ) : ℤ) := by
              rw [gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
            rw [← hnorm, hu, Zsqrtd.norm_mul, hrn]
          exact Int.natCast_dvd_natCast.mp ⟨u.norm, hZ.symm⟩
        have hrdvd_prod : r ∣ d₀ * t.1 := dvd_trans (dvd_pow_self r (by norm_num : 2 ≠ 0)) hr2
        rcases hr.dvd_mul.mp hrdvd_prod with hrd0 | hrp
        · have hndvd_p : ¬ r ∣ t.1 := fun h => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrd0 h)
          have hrel : IsRelPrime (r : GaussianInt) t.2.2 := by
            intro d hd1 hd2
            have h1 : d.norm.toNat ∣ r ^ 2 := by
              rcases hd1 with ⟨u, hu⟩
              have hZ : d.norm * u.norm = ((r ^ 2 : ℕ) : ℤ) := by
                rw [← Zsqrtd.norm_mul, ← hu, gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
            have h2 : d.norm.toNat ∣ t.1 := by
              rcases hd2 with ⟨u, hu⟩
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d), ← hπn, hu, Zsqrtd.norm_mul]⟩
            have hdn1 : d.norm.toNat = 1 :=
              Nat.dvd_one.mp (((hr.coprime_iff_not_dvd.mpr hndvd_p).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
            exact isUnit_iff_norm_one.mpr (by have := gnorm_nonneg d; omega)
          have hz0_ne0 : t.2.1 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hz0n]; omega)
          exact (isPrimitive_iff_no_natPrime_dvd hz0_ne0).mp hz0pr r hr (hrel.dvd_of_dvd_mul_right hrdvd)
        · have hndvd_d0 : ¬ r ∣ d₀ := fun h => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hrp)
          have hrel : IsRelPrime (r : GaussianInt) t.2.1 := by
            intro d hd1 hd2
            have h1 : d.norm.toNat ∣ r ^ 2 := by
              rcases hd1 with ⟨u, hu⟩
              have hZ : d.norm * u.norm = ((r ^ 2 : ℕ) : ℤ) := by
                rw [← Zsqrtd.norm_mul, ← hu, gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
            have h2 : d.norm.toNat ∣ d₀ := by
              rcases hd2 with ⟨u, hu⟩
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d), ← hz0n, hu, Zsqrtd.norm_mul]⟩
            have hdn1 : d.norm.toNat = 1 :=
              Nat.dvd_one.mp (((hr.coprime_iff_not_dvd.mpr hndvd_d0).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
            exact isUnit_iff_norm_one.mpr (by have := gnorm_nonneg d; omega)
          have hπ_ne0 : t.2.2 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hπn]; exact_mod_cast hp_pr.pos)
          exact (isPrimitive_iff_no_natPrime_dvd hπ_ne0).mp hπpr r hr (hrel.dvd_of_dvd_mul_left hrdvd)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_gBoxPrimary_iff.mpr
        ⟨isPrimary_mul hz0p hπp, hprod_pr, by rw [hnorm]; exact_mod_cast hd0_odd.mul hp_odd,
          by rw [hnorm]; exact_mod_cast hbox.1, by rw [hnorm]; exact_mod_cast hbox.2.1⟩, hprim_w⟩, ?_⟩
      rw [htoNat, Nat.mul_div_cancel_left t.1 (by omega)]
      exact ⟨dvd_mul_right d₀ t.1, hp_pr, hLp, hpR⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_filter.mp ht₁ with ⟨ht1_sig, _⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨ht2_sig, _⟩
      rcases Finset.mem_sigma.mp ht1_sig with ⟨hp1_f, hpair1⟩
      rcases Finset.mem_sigma.mp ht2_sig with ⟨hp2_f, hpair2⟩
      rcases Finset.mem_filter.mp hp1_f with ⟨hp1I, hp1_pr, hp1_odd⟩
      rcases Finset.mem_product.mp hpair1 with ⟨hz1_m, hπ1_m⟩
      rcases Finset.mem_product.mp hpair2 with ⟨hz2_m, hπ2_m⟩
      rcases mem_primPrimary_iff.mp hz1_m with ⟨hz1p, hz1pr, hz1n⟩
      rcases mem_primPrimary_iff.mp hπ1_m with ⟨hπ1p, hπ1pr, hπ1n⟩
      rcases mem_primPrimary_iff.mp hz2_m with ⟨hz2p, _, hz2n⟩
      rcases mem_primPrimary_iff.mp hπ2_m with ⟨_, _, hπ2n⟩
      have hnorm_eq : (t₁.2.1 * t₁.2.2).norm = (t₂.2.1 * t₂.2.2).norm := congrArg Zsqrtd.norm heq
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hz1n, hπ1n, hz2n, hπ2n] at hnorm_eq
      have hp_eq : t₁.1 = t₂.1 := by
        have hZ : (t₁.1 : ℤ) = (t₂.1 : ℤ) := mul_left_cancel₀ (by exact_mod_cast (by omega : d₀ ≠ 0)) hnorm_eq
        exact_mod_cast hZ
      -- Use `exists_unique_primary_dvd_of_dvd_norm` on `t₁.2.1 * t₁.2.2` for divisor `d₀`
      have hcop1 : Nat.Coprime d₀ t₁.1 :=
        (hp1_pr.coprime_iff_not_dvd.mpr fun h => by
          have hmem : t₁.1 ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1_pr, h, by omega⟩
          have := hα.L_gt_fac d₀ hd₀ t₁.1 hmem; have := (Finset.mem_Icc.mp hp1I).1; omega).symm
      have hprod_pr : IsPrimitive (t₁.2.1 * t₁.2.2) := by
        have hne0 : t₁.2.1 * t₁.2.2 ≠ 0 :=
          ne_zero_of_norm_pos_pg (by rw [Zsqrtd.norm_mul, hz1n, hπ1n]; exact_mod_cast Nat.mul_pos (by omega : 0 < d₀) hp1_pr.pos)
        rw [isPrimitive_iff_no_natPrime_dvd hne0]
        intro r hr hrdvd
        have hr2 : r ^ 2 ∣ d₀ * t₁.1 := by
          rcases hrdvd with ⟨u, hu⟩
          have hZ : ((r ^ 2 : ℕ) : ℤ) * u.norm = ((d₀ * t₁.1 : ℕ) : ℤ) := by
            have hn : (t₁.2.1 * t₁.2.2).norm = ((d₀ * t₁.1 : ℕ) : ℤ) := by rw [Zsqrtd.norm_mul, hz1n, hπ1n]; push_cast; rfl
            have hrn : (r : GaussianInt).norm = ((r ^ 2 : ℕ) : ℤ) := by
              rw [gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
            rw [← hn, hu, Zsqrtd.norm_mul, hrn]
          exact Int.natCast_dvd_natCast.mp ⟨u.norm, hZ.symm⟩
        rcases hr.dvd_mul.mp (dvd_trans (dvd_pow_self r (by norm_num : 2 ≠ 0)) hr2) with hrd0 | hrp
        · have hndvd_p : ¬ r ∣ t₁.1 := fun h => hr.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd hrd0 h)
          have hrel : IsRelPrime (r : GaussianInt) t₁.2.2 := by
            intro d hd1 hd2
            have h1 : d.norm.toNat ∣ r ^ 2 := by
              rcases hd1 with ⟨u, hu⟩
              have hZ : d.norm * u.norm = ((r ^ 2 : ℕ) : ℤ) := by
                rw [← Zsqrtd.norm_mul, ← hu, gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
            have h2 : d.norm.toNat ∣ t₁.1 := by
              rcases hd2 with ⟨u, hu⟩
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d), ← hπ1n, hu, Zsqrtd.norm_mul]⟩
            exact isUnit_iff_norm_one.mpr (by
              have hdn1 := Nat.dvd_one.mp (((hr.coprime_iff_not_dvd.mpr hndvd_p).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
              have := gnorm_nonneg d; omega)
          have hz1_ne0 : t₁.2.1 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hz1n]; omega)
          exact (isPrimitive_iff_no_natPrime_dvd hz1_ne0).mp hz1pr r hr (hrel.dvd_of_dvd_mul_right hrdvd)
        · have hndvd_d0 : ¬ r ∣ d₀ := fun h => hr.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd h hrp)
          have hrel : IsRelPrime (r : GaussianInt) t₁.2.1 := by
            intro d hd1 hd2
            have h1 : d.norm.toNat ∣ r ^ 2 := by
              rcases hd1 with ⟨u, hu⟩
              have hZ : d.norm * u.norm = ((r ^ 2 : ℕ) : ℤ) := by
                rw [← Zsqrtd.norm_mul, ← hu, gnorm_eq]; change (r : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hZ.symm⟩
            have h2 : d.norm.toNat ∣ d₀ := by
              rcases hd2 with ⟨u, hu⟩
              exact Int.natCast_dvd_natCast.mp ⟨u.norm, by rw [Int.toNat_of_nonneg (gnorm_nonneg d), ← hz1n, hu, Zsqrtd.norm_mul]⟩
            exact isUnit_iff_norm_one.mpr (by
              have hdn1 := Nat.dvd_one.mp (((hr.coprime_iff_not_dvd.mpr hndvd_d0).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
              have := gnorm_nonneg d; omega)
          have hπ1_ne0 : t₁.2.2 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hπ1n]; exact_mod_cast hp1_pr.pos)
          exact (isPrimitive_iff_no_natPrime_dvd hπ1_ne0).mp hπ1pr r hr (hrel.dvd_of_dvd_mul_left hrdvd)
      have hodd_prod : Odd (t₁.2.1 * t₁.2.2).norm := by
        rw [Zsqrtd.norm_mul, hz1n, hπ1n]; exact_mod_cast hd0_odd.mul hp1_odd
      obtain ⟨z₀, _, hz₀_uniq⟩ := exists_unique_primary_dvd_of_dvd_norm hprod_pr hodd_prod hd0_1
        (by rw [Zsqrtd.norm_mul, hz1n]; exact dvd_mul_right _ _)
      have hz1_eq : t₁.2.1 = z₀ := hz₀_uniq t₁.2.1 ⟨hz1p, dvd_mul_right _ _, hz1n⟩
      have hz2_eq : t₂.2.1 = z₀ := hz₀_uniq t₂.2.1 ⟨hz2p, heq.symm ▸ dvd_mul_right _ _, hz2n⟩
      have hz0_eq : t₁.2.1 = t₂.2.1 := hz1_eq.trans hz2_eq.symm
      have hz1_ne0 : t₁.2.1 ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hz1n]; omega)
      have hπ_eq : t₁.2.2 = t₂.2.2 := mul_left_cancel₀ hz1_ne0 (by rw [← hz0_eq] at heq; exact heq)
      cases t₁ with | mk p₁ ab₁ =>
        cases t₂ with | mk p₂ ab₂ =>
          cases ab₁; cases ab₂
          dsimp only at hp_eq hz0_eq hπ_eq
          subst hp_eq; subst hz0_eq; subst hπ_eq; rfl
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz1, hd0_dvd, hp_pr, hLp, hpR⟩
      rcases Finset.mem_filter.mp hz1 with ⟨hz_box, hprim_w⟩
      rcases mem_gBoxPrimary_iff.mp hz_box with ⟨hzp, hzpr, hzodd, _, _⟩
      set p := z.norm.toNat / d₀
      have hmul_nat : d₀ * p = z.norm.toNat := Nat.mul_div_cancel' hd0_dvd
      have hnorm_z : z.norm = ((d₀ * p : ℕ) : ℤ) := by
        rw [hmul_nat, Int.toNat_of_nonneg (gnorm_nonneg z)]
      have hp_odd : Odd p := (hp_in_box p hp_pr hLp hpR).2.2
      obtain ⟨z₀, ⟨hz0p, ⟨π, hzeq⟩, hz0n⟩, _⟩ :=
        exists_unique_primary_dvd_of_dvd_norm hzpr hzodd hd0_1
          (by rw [hnorm_z]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_right d₀ p))
      have hπn : π.norm = (p : ℤ) := by
        have h1 : z₀.norm * π.norm = ((d₀ * p : ℕ) : ℤ) := by rw [← Zsqrtd.norm_mul, ← hzeq, hnorm_z]
        rw [hz0n] at h1; push_cast at h1
        exact mul_left_cancel₀ (by exact_mod_cast (by omega : d₀ ≠ 0)) h1
      have hπ_odd : Odd π.norm := by rw [hπn]; exact_mod_cast hp_odd
      obtain ⟨π', ⟨⟨u, hu⟩, hπ'p⟩, _⟩ := exists_unique_primary_associate hπ_odd
      have hπ_eq : π = π' := by
        have hprod_p : IsPrimary (z₀ * π') := isPrimary_mul hz0p hπ'p
        have hassoc : Associated z (z₀ * π') := ⟨u, by rw [hzeq, mul_assoc, hu]⟩
        have heq := eq_of_associated_primary hzp hprod_p hassoc
        have hz0_ne0 : z₀ ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hz0n]; omega)
        exact mul_left_cancel₀ hz0_ne0 (hzeq.symm.trans heq)
      subst hπ_eq
      have hz_ne0 : z ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hnorm_z]; exact_mod_cast Nat.mul_pos (by omega : 0 < d₀) hp_pr.pos)
      have hz0_ne0 : z₀ ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hz0n]; omega)
      have hπ_ne0 : π ≠ 0 := ne_zero_of_norm_pos_pg (by rw [hπn]; exact_mod_cast hp_pr.pos)
      have hz0_pr : IsPrimitive z₀ := by
        rw [isPrimitive_iff_no_natPrime_dvd hz0_ne0]
        intro r hr hrd; exact (isPrimitive_iff_no_natPrime_dvd hz_ne0).mp hzpr r hr (dvd_trans hrd ⟨π, hzeq⟩)
      have hπ_pr : IsPrimitive π := by
        rw [isPrimitive_iff_no_natPrime_dvd hπ_ne0]
        intro r hr hrd; exact (isPrimitive_iff_no_natPrime_dvd hz_ne0).mp hzpr r hr (dvd_trans hrd ⟨z₀, by rw [mul_comm]; exact hzeq⟩)
      refine ⟨⟨p, (z₀, π)⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLp, hpR⟩, hp_pr, hp_odd⟩,
          Finset.mem_product.mpr ⟨mem_primPrimary_iff.mpr ⟨hz0p, hz0_pr, hz0n⟩,
            mem_primPrimary_iff.mpr ⟨hπ'p, hπ_pr, hπn⟩⟩⟩, hzeq ▸ hprim_w⟩, hzeq.symm⟩
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_sig, _⟩
      rcases Finset.mem_sigma.mp ht_sig with ⟨_, hpair⟩
      rcases Finset.mem_product.mp hpair with ⟨hz0_m, hπ_m⟩
      have hz0n := (mem_primPrimary_iff.mp hz0_m).2.2
      have hπn := (mem_primPrimary_iff.mp hπ_m).2.2
      rw [gGrossenCharM_mul, Zsqrtd.norm_mul, hz0n, hπn]
      have hrpow : (((d₀ : ℤ) * (t.1 : ℤ) : ℤ) : ℝ) ^ s = (d₀ : ℝ) ^ s * (t.1 : ℝ) ^ s := by
        push_cast; exact Real.mul_rpow (Nat.cast_nonneg d₀) (Nat.cast_nonneg t.1)
      rw [hrpow, Complex.ofReal_mul]; ring
  -- Step 3: For each `d₀`, split `p ∈ PSet` into `p ∤ w.norm.toNat` (where `IsPrimitive (w * (z₀ * π)) ↔ IsPrimitive (w * z₀)`!)
  -- minus the rare `p ∣ w.norm.toNat` correction!
  have hper_d0 : ∀ d₀ ∈ hα.base,
      ‖(hα.c d₀ : ℂ) *
        ∑ z ∈ ((gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z))).filter
          (fun z => d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
            hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀),
          (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖ ≤
      C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B +
      ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
        2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
    intro d₀ hd₀
    rcases hα.base_spec d₀ hd₀ with ⟨hd0_1, hd0_le, hd0_sqf, hd0_odd⟩
    by_cases hc0 : hα.c d₀ = 0
    · rw [hc0, Complex.ofReal_zero, zero_mul, norm_zero]
      have h1 : 0 ≤ C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by positivity
      have h2 : 0 ≤ ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
          2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s :=
        Finset.sum_nonneg (fun p _ => by positivity)
      linarith
    rw [hfactor d₀ hd₀ hc0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc_le : |hα.c d₀| ≤ 1 := hα.c_bound d₀ hd₀
    -- Compare the `if IsPrimitive (w * (z₀ * π))` sum with the decoupled `if IsPrimitive (w * z₀)` sum!
    let PSet := (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p)
    let MainSum : ℂ :=
      (∑ z₀ ∈ (primPrimary d₀).filter (fun z₀ => IsPrimitive (w * z₀)),
          (((d₀ : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z₀) *
      (∑ p ∈ PSet, (((p : ℝ) ^ s : ℝ) : ℂ) * ∑ π ∈ primPrimary p, gGrossenCharM χ m π)
    let DiffSum : ℂ :=
      ∑ p ∈ PSet, ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
        ((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
         (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
        ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
          gGrossenCharM χ m z₀ * gGrossenCharM χ m π)
    have hsplit_d0 :
        (∑ p ∈ PSet, ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            if IsPrimitive (w * (z₀ * π))
            then (((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                  gGrossenCharM χ m z₀ * gGrossenCharM χ m π
            else 0) = MainSum + DiffSum := by
      have hMain_exp : MainSum =
          ∑ p ∈ PSet, ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            (if IsPrimitive (w * z₀) then (1 : ℂ) else 0) *
            ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
              gGrossenCharM χ m z₀ * gGrossenCharM χ m π) := by
        dsimp only [MainSum]
        rw [Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm (s := PSet)]
        refine Finset.sum_congr rfl fun z₀ _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => by ring
        · simp
      rw [hMain_exp]
      dsimp only [DiffSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₀ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs <;> ring
    rw [hsplit_d0]
    -- Bound `‖MainSum‖`
    have hMain_bd : ‖MainSum‖ ≤
        C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
      dsimp only [MainSum]
      rw [norm_mul]
      have hz0_bd : ‖∑ z₀ ∈ (primPrimary d₀).filter (fun z₀ => IsPrimitive (w * z₀)),
          (((d₀ : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z₀‖ ≤
          (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s := by
        calc ‖∑ z₀ ∈ (primPrimary d₀).filter (fun z₀ => IsPrimitive (w * z₀)),
                (((d₀ : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z₀‖
            ≤ ∑ z₀ ∈ (primPrimary d₀).filter (fun z₀ => IsPrimitive (w * z₀)),
                ‖(((d₀ : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z₀‖ := norm_sum_le _ _
          _ ≤ ∑ _z₀ ∈ primPrimary d₀, (d₀ : ℝ) ^ s := by
              refine (Finset.sum_le_sum fun z₀ _ => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg d₀) s))
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d₀) s)]
              calc (d₀ : ℝ) ^ s * ‖gGrossenCharM χ m z₀‖
                  ≤ (d₀ : ℝ) ^ s * 1 := mul_le_mul_of_nonneg_left (norm_gGrossenCharM_le_one hq χ m z₀)
                    (Real.rpow_nonneg (Nat.cast_nonneg d₀) s)
                _ = (d₀ : ℝ) ^ s := mul_one _
          _ = (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s := by
              rw [Finset.sum_const, nsmul_eq_mul, card_primPrimary_eq_fiModelWeight d₀ hd0_1 hd0_odd]
      by_cases hLR : hα.L d₀ ≤ hα.R d₀
      · have hp_bd := hsw Y (hα.L d₀) (hα.R d₀) hY2 (hα.L_gt_Y d₀ hd₀) hLR q hq hq_Y χ m hc hnt hm_Y s hs_lo hs_hi
        have hR_le_div : (hα.R d₀ : ℝ) ≤ (D₁ : ℝ) / (d₀ : ℝ) := by
          have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd0_1
          rw [le_div_iff₀ hd0_pos]
          have := hα.R_le d₀ hd₀
          exact_mod_cast (by rw [mul_comm]; exact this)
        have hR_pow : (hα.R d₀ : ℝ) ^ (1 + s) ≤ (D₁ : ℝ) ^ (1 + s) / (d₀ : ℝ) ^ (1 + s) := by
          rw [← Real.div_rpow (Nat.cast_nonneg D₁) (Nat.cast_nonneg d₀)]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le_div (by linarith)
        have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd0_1
        have hd0_cancel : (d₀ : ℝ) ^ s / (d₀ : ℝ) ^ (1 + s) = 1 / (d₀ : ℝ) := by
          rw [Real.rpow_add hd0_pos, Real.rpow_one]
          field_simp [hd0_pos.ne', (Real.rpow_pos_of_pos hd0_pos s).ne']
        calc ‖∑ z₀ ∈ (primPrimary d₀).filter (fun z₀ => IsPrimitive (w * z₀)),
                (((d₀ : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z₀‖ *
              ‖∑ p ∈ PSet, (((p : ℝ) ^ s : ℝ) : ℂ) * ∑ π ∈ primPrimary p, gGrossenCharM χ m π‖
            ≤ ((fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s) *
              (C_sw * (hα.R d₀ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B) :=
              mul_le_mul hz0_bd hp_bd (norm_nonneg _) (by positivity)
          _ ≤ ((fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s) *
              (C_sw * ((D₁ : ℝ) ^ (1 + s) / (d₀ : ℝ) ^ (1 + s)) / (Real.log (Y : ℝ)) ^ B) := by gcongr
          _ = C_sw * ((fiModelWeight d₀ : ℝ) * ((d₀ : ℝ) ^ s / (d₀ : ℝ) ^ (1 + s))) *
              (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by ring
          _ = C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B := by
              rw [hd0_cancel]; ring
      · have hemp : PSet = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; omega
        rw [hemp, Finset.sum_empty, norm_zero, mul_zero]; positivity
    -- Bound `‖DiffSum‖`: only nonzero when `p ∣ w.norm.toNat`!
    have hDiff_bd : ‖DiffSum‖ ≤
        ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
          2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
      dsimp only [DiffSum]
      have hzero_outside : ∀ p ∈ PSet, ¬ p ∣ w.norm.toNat →
          (∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            ((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
             (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
            ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
              gGrossenCharM χ m z₀ * gGrossenCharM χ m π)) = 0 := by
        intro p hp hndvd_w
        rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr, _⟩
        refine Finset.sum_eq_zero fun z₀ hz₀ => Finset.sum_eq_zero fun π hπ => ?_
        have hz0n := (mem_primPrimary_iff.mp hz₀).2.2
        have hπn := (mem_primPrimary_iff.mp hπ).2.2
        have hwz_ne0 : w * z₀ ≠ 0 :=
          ne_zero_of_norm_pos_pg (by rw [Zsqrtd.norm_mul, hz0n]; nlinarith)
        have hndvd_d0 : ¬ p ∣ d₀ := fun h => by
          have hmem : p ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩
          have := hα.L_gt_fac d₀ hd₀ p hmem; have := (Finset.mem_Icc.mp hpI).1; omega
        have hndvd_wz : ¬ p ∣ (w * z₀).norm.toNat := by
          intro hdvd
          have hmul_toNat : (w * z₀).norm.toNat = w.norm.toNat * d₀ := by
            have hZ : ((w * z₀).norm.toNat : ℤ) = ((w.norm.toNat * d₀ : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg (gnorm_nonneg _), Zsqrtd.norm_mul, hz0n]
              push_cast; rw [Int.toNat_of_nonneg (by omega)]
            exact_mod_cast hZ
          rw [hmul_toNat] at hdvd
          rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
          · exact hndvd_w h1
          · exact hndvd_d0 h2
        have hiff := isPrimitive_mul_prime_iff hwz_ne0 hp_pr hπn hndvd_wz
        by_cases hpr : IsPrimitive (w * z₀)
        · rw [if_pos (hiff.mpr hpr), if_pos hpr, sub_self, zero_mul]
        · rw [if_neg (fun h => hpr (hiff.mp h)), if_neg hpr, sub_self, zero_mul]
      have hsub_P : PSet.filter (fun p => p ∣ w.norm.toNat) ⊆
          w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_P, hpdvd⟩
        rcases Finset.mem_filter.mp hp_P with ⟨hpI, hp_pr, _⟩
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd, by omega⟩, Finset.mem_Icc.mp hpI⟩
      have hfilt_eq :
          (∑ p ∈ PSet, ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            ((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
             (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
            ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
              gGrossenCharM χ m z₀ * gGrossenCharM χ m π)) =
          ∑ p ∈ PSet.filter (fun p => p ∣ w.norm.toNat), ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
            ((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
             (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
            ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
              gGrossenCharM χ m z₀ * gGrossenCharM χ m π) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        split_ifs with hpdvd
        · rfl
        · exact (hzero_outside p hp hpdvd).symm
      rw [hfilt_eq]
      calc ‖∑ p ∈ PSet.filter (fun p => p ∣ w.norm.toNat), _‖
          ≤ ∑ p ∈ PSet.filter (fun p => p ∣ w.norm.toNat),
              ‖∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
                ((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
                 (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
                ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                  gGrossenCharM χ m z₀ * gGrossenCharM χ m π)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ PSet.filter (fun p => p ∣ w.norm.toNat),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨_, hp_pr, hp_odd⟩
            calc ‖∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p, _‖
                ≤ ∑ z₀ ∈ primPrimary d₀, ∑ π ∈ primPrimary p,
                    ‖((if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
                      (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)) *
                     ((((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                       gGrossenCharM χ m z₀ * gGrossenCharM χ m π)‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
              _ ≤ ∑ _z₀ ∈ primPrimary d₀, ∑ _π ∈ primPrimary p, ((d₀ : ℝ) ^ s * (p : ℝ) ^ s) := by
                  refine Finset.sum_le_sum fun z₀ _ => Finset.sum_le_sum fun π _ => ?_
                  have hdiff1 : ‖(if IsPrimitive (w * (z₀ * π)) then (1 : ℂ) else 0) -
                      (if IsPrimitive (w * z₀) then (1 : ℂ) else 0)‖ ≤ 1 := by
                    split_ifs <;> simp
                  have hterm_le : ‖(((d₀ : ℝ) ^ s : ℝ) : ℂ) * (((p : ℝ) ^ s : ℝ) : ℂ) *
                      gGrossenCharM χ m z₀ * gGrossenCharM χ m π‖ ≤ (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d₀) s),
                        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
                    calc (d₀ : ℝ) ^ s * (p : ℝ) ^ s * ‖gGrossenCharM χ m z₀‖ * ‖gGrossenCharM χ m π‖
                        ≤ (d₀ : ℝ) ^ s * (p : ℝ) ^ s * 1 * 1 := by
                          gcongr
                          · exact norm_gGrossenCharM_le_one hq χ m z₀
                          · exact norm_gGrossenCharM_le_one hq χ m π
                      _ = (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by ring
                  rw [norm_mul]
                  calc ‖_‖ * ‖_‖ ≤ 1 * ((d₀ : ℝ) ^ s * (p : ℝ) ^ s) :=
                        mul_le_mul hdiff1 hterm_le (norm_nonneg _) zero_le_one
                    _ = (d₀ : ℝ) ^ s * (p : ℝ) ^ s := one_mul _
              _ = (fiModelWeight d₀ : ℝ) * (fiModelWeight p : ℝ) * ((d₀ : ℝ) ^ s * (p : ℝ) ^ s) := by
                  simp only [Finset.sum_const, nsmul_eq_mul,
                    card_primPrimary_eq_fiModelWeight d₀ hd0_1 hd0_odd,
                    card_primPrimary_eq_fiModelWeight p hp_pr.one_le hp_odd]
                  ring
              _ ≤ 2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
                  have hmw_p : (fiModelWeight p : ℝ) ≤ 2 := by
                    have h1 := fiModelWeight_prime_pow hp_pr (by norm_num : 1 ≤ 1)
                    simp only [pow_one] at h1
                    rw [h1]; split_ifs <;> norm_num
                  have hnn : 0 ≤ (fiModelWeight d₀ : ℝ) * ((d₀ : ℝ) ^ s * (p : ℝ) ^ s) := by positivity
                  nlinarith
        _ ≤ ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun _ _ _ => by positivity)
    calc |hα.c d₀| * ‖MainSum + DiffSum‖
        ≤ 1 * (‖MainSum‖ + ‖DiffSum‖) :=
          mul_le_mul hc_le (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ = ‖MainSum‖ + ‖DiffSum‖ := one_mul _
      _ ≤ _ := by linarith [hMain_bd, hDiff_bd]
  -- Step 4: Sum `hper_d0` over `d₀ ∈ hα.base` and combine!
  rw [hexpand]
  have hsum_all := (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d0)
  rw [Finset.sum_add_distrib] at hsum_all
  -- Bound Part A (main sum over `d₀ ∈ hα.base`)
  have hbase_sub : hα.base ⊆ (Finset.Icc 1 D₁).filter Odd := by
    intro d₀ hd₀
    rcases hα.base_spec d₀ hd₀ with ⟨h1, hle, _, hodd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hodd⟩
  have hPartA :
      ∑ d₀ ∈ hα.base,
        C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B ≤
      36 * C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
    have hpull :
        ∑ d₀ ∈ hα.base,
          C_sw * ((fiModelWeight d₀ : ℝ) / (d₀ : ℝ)) * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B =
        (C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B) *
          ∑ d₀ ∈ hα.base, (fiModelWeight d₀ : ℝ) / (d₀ : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₀ _ => by ring
    rw [hpull]
    have hsum_d0 : ∑ d₀ ∈ hα.base, (fiModelWeight d₀ : ℝ) / (d₀ : ℝ) ≤ 36 * Real.log x := by
      calc ∑ d₀ ∈ hα.base, (fiModelWeight d₀ : ℝ) / (d₀ : ℝ)
          ≤ ∑ d₀ ∈ (Finset.Icc 1 D₁).filter Odd, (fiModelWeight d₀ : ℝ) / (d₀ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hbase_sub (fun _ _ _ => by positivity)
        _ ≤ 18 * (1 + Real.log (D₁ : ℝ)) := sum_fiModelWeight_odd_div_le D₁ (by omega)
        _ ≤ 18 * (1 + Real.log x) := by
            have := Real.log_le_log hD₁_pos hD₁x; linarith
        _ ≤ 36 * Real.log x := by
            have : (1 : ℝ) ≤ Real.log x := by
              have h1 : Real.log (Real.exp 1) ≤ Real.log x :=
                Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
              rwa [Real.log_exp] at h1
            linarith
    have hdiv_B : Real.log x / (Real.log (Y : ℝ)) ^ B ≤ 1 / (Real.log x) ^ B₀ := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogY_pos B) (Real.rpow_pos_of_pos hlogx_pos B₀), one_mul]
      have h1 : Real.log x * (Real.log x) ^ B₀ ≤ (Real.log x) ^ (B₀ + 2) := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_two]
        have hge1 : (1 : ℝ) ≤ Real.log x := by
          have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x by linarith [Real.exp_one_lt_d9])
          rwa [Real.log_exp] at this
        have hsq : Real.log x ≤ Real.log x ^ 2 := by nlinarith
        nlinarith [Real.rpow_nonneg hlogx_pos.le B₀]
      exact h1.trans hB_Y
    calc (C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B) *
            ∑ d₀ ∈ hα.base, (fiModelWeight d₀ : ℝ) / (d₀ : ℝ)
        ≤ (C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log (Y : ℝ)) ^ B) * (36 * Real.log x) :=
          mul_le_mul_of_nonneg_left hsum_d0 (by positivity)
      _ = 36 * C_sw * (D₁ : ℝ) ^ (1 + s) * (Real.log x / (Real.log (Y : ℝ)) ^ B) := by ring
      _ ≤ 36 * C_sw * (D₁ : ℝ) ^ (1 + s) * (1 / (Real.log x) ^ B₀) :=
          mul_le_mul_of_nonneg_left hdiv_B (by positivity)
      _ = 36 * C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by ring
  -- Bound Part B (swap sum over `p ∈ w.norm.toNat.primeFactors` and `d₀ ∈ hα.base`, `d₀ ≤ D₁ / p`)
  have hPartB :
      ∑ d₀ ∈ hα.base,
        ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
          2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s ≤
      108 * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
    -- Swap sums by embedding into `w.norm.toNat.primeFactors.filter (fun p => Y < p)`
    have hswap :
        (∑ d₀ ∈ hα.base,
          ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
            2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s) ≤
        ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => Y < p),
          2 * (p : ℝ) ^ s *
            ∑ d₀ ∈ (Finset.Icc 1 (D₁ / p)).filter Odd, (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s := by
      have h1 :
          (∑ d₀ ∈ hα.base,
            ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s) =
          ∑ p ∈ w.norm.toNat.primeFactors,
            ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [h1]
      have hzero_leY : ∀ p ∈ w.norm.toNat.primeFactors, ¬ (Y < p) →
          hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀) = ∅ := by
        intro p _ hle
        rw [Finset.eq_empty_iff_forall_notMem]; intro d₀ hd₀
        rcases Finset.mem_filter.mp hd₀ with ⟨hd₀_b, hLp, _⟩
        have := hα.L_gt_Y d₀ hd₀_b; omega
      have hfilt_p :
          (∑ p ∈ w.norm.toNat.primeFactors,
            ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s) =
          ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => Y < p),
            ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        split_ifs with hgt
        · rfl
        · rw [hzero_leY p hp hgt, Finset.sum_empty]
      rw [hfilt_p]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hsub_d0 : hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀) ⊆
          (Finset.Icc 1 (D₁ / p)).filter Odd := by
        intro d₀ hd₀
        rcases Finset.mem_filter.mp hd₀ with ⟨hd₀_b, _, hpR⟩
        rcases hα.base_spec d₀ hd₀_b with ⟨h1, _, _, hodd⟩
        have hmul_le : d₀ * p ≤ D₁ := (Nat.mul_le_mul_left d₀ hpR).trans (hα.R_le d₀ hd₀_b)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, (Nat.le_div_iff_mul_le hp_pos).mpr hmul_le⟩, hodd⟩
      calc ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
              2 * (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s * (p : ℝ) ^ s
          = 2 * (p : ℝ) ^ s *
              ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.L d₀ ≤ p ∧ p ≤ hα.R d₀),
                (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₀ _ => by ring
        _ ≤ 2 * (p : ℝ) ^ s *
              ∑ d₀ ∈ (Finset.Icc 1 (D₁ / p)).filter Odd, (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_d0 (fun _ _ _ => by positivity))
              (by positivity)
    have hper_p : ∀ p ∈ w.norm.toNat.primeFactors.filter (fun p => Y < p),
        2 * (p : ℝ) ^ s *
          ∑ d₀ ∈ (Finset.Icc 1 (D₁ / p)).filter Odd, (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s ≤
        54 * (D₁ : ℝ) ^ (1 + s) / (Y : ℝ) := by
      intro p hp
      have hp_gtY : Y < p := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hdiv_le : ((D₁ / p : ℕ) : ℝ) ≤ (D₁ : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self D₁ p
      have hdiv_pow : ((D₁ / p : ℕ) : ℝ) ^ (1 + s) ≤ (D₁ : ℝ) ^ (1 + s) / (p : ℝ) ^ (1 + s) := by
        rw [← Real.div_rpow (Nat.cast_nonneg D₁) hp_pos.le]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by linarith)
      have hp_cancel : (p : ℝ) ^ s / (p : ℝ) ^ (1 + s) = 1 / (p : ℝ) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos s).ne']
      calc 2 * (p : ℝ) ^ s *
              ∑ d₀ ∈ (Finset.Icc 1 (D₁ / p)).filter Odd, (fiModelWeight d₀ : ℝ) * (d₀ : ℝ) ^ s
          ≤ 2 * (p : ℝ) ^ s * (27 * ((D₁ / p : ℕ) : ℝ) ^ (1 + s)) :=
            mul_le_mul_of_nonneg_left (sum_fiModelWeight_odd_rpow_le hs_lo hs_hi (D₁ / p)) (by positivity)
        _ ≤ 2 * (p : ℝ) ^ s * (27 * ((D₁ : ℝ) ^ (1 + s) / (p : ℝ) ^ (1 + s))) := by gcongr
        _ = 54 * (D₁ : ℝ) ^ (1 + s) * ((p : ℝ) ^ s / (p : ℝ) ^ (1 + s)) := by ring
        _ = 54 * (D₁ : ℝ) ^ (1 + s) / (p : ℝ) := by rw [hp_cancel]; ring
        _ ≤ 54 * (D₁ : ℝ) ^ (1 + s) / (Y : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < Y))
              (by exact_mod_cast hp_gtY.le)
    have hcard_pf : ((w.norm.toNat.primeFactors.filter (fun p => Y < p)).card : ℝ) ≤
        2 * Real.log x + 1 := by
      have h1 : (w.norm.toNat.primeFactors.filter (fun p => Y < p)).card ≤
          w.norm.toNat.primeFactors.card := Finset.card_filter_le _ _
      have h2 := card_primeFactors_le_log2 (by omega : 1 ≤ w.norm.toNat)
      have h3 : Real.log (w.norm.toNat : ℝ) ≤ Real.log x := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < w.norm.toNat))
        have hZ : (w.norm.toNat : ℤ) = w.norm := Int.toNat_of_nonneg (by omega)
        have hR : (w.norm.toNat : ℝ) = (w.norm : ℝ) := by exact_mod_cast hZ
        linarith
      have h1R : ((w.norm.toNat.primeFactors.filter (fun p => Y < p)).card : ℝ) ≤
          (w.norm.toNat.primeFactors.card : ℝ) := by exact_mod_cast h1
      linarith
    have hY_ratio : (2 * Real.log x + 1) / (Y : ℝ) ≤ 2 / (Real.log x) ^ B₀ := by
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [div_le_div_iff₀ hY_pos (Real.rpow_pos_of_pos hlogx_pos B₀)]
      nlinarith [hY_half, hY_exp]
    calc _ ≤ ∑ p ∈ w.norm.toNat.primeFactors.filter (fun p => Y < p),
              54 * (D₁ : ℝ) ^ (1 + s) / (Y : ℝ) :=
          hswap.trans (Finset.sum_le_sum hper_p)
      _ = ((w.norm.toNat.primeFactors.filter (fun p => Y < p)).card : ℝ) *
            (54 * (D₁ : ℝ) ^ (1 + s) / (Y : ℝ)) := by simp
      _ ≤ (2 * Real.log x + 1) * (54 * (D₁ : ℝ) ^ (1 + s) / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_pf (by positivity)
      _ = 54 * (D₁ : ℝ) ^ (1 + s) * ((2 * Real.log x + 1) / (Y : ℝ)) := by ring
      _ ≤ 54 * (D₁ : ℝ) ^ (1 + s) * (2 / (Real.log x) ^ B₀) :=
          mul_le_mul_of_nonneg_left hY_ratio (by positivity)
      _ = 108 * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by ring
  calc _ ≤ 36 * C_sw * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ +
           108 * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by linarith [hsum_all, hPartA, hPartB]
    _ = C_big * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by dsimp only [C_big]; ring
    _ ≤ max C_small C_big * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
        gcongr; exact le_max_right _ _

/-- **Unfiltered Prime-Factored Gaussian Grössencharacter Cancellation** (specialization `w = 1`). -/
theorem sum_primeFactored_gBoxPrimary_grossenM_le
    (A₀ B₀ : ℝ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ : ℕ) (α : ℕ → ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → (D₁ : ℝ) ≤ x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        ∀ (q : GaussianInt), q ≠ 0 → (gnorm q : ℝ) ≤ (Real.log x) ^ A₀ →
          ∀ (χ : GaussianChar q) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
            |(m : ℝ)| ≤ (Real.log x) ^ A₀ →
            ∀ s : ℝ, -1 / 2 ≤ s → s ≤ 0 →
              ‖∑ z ∈ gBoxPrimary D₀ D₁,
                  (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ s : ℝ) : ℂ) * gGrossenCharM χ m z‖ ≤
                C * (D₁ : ℝ) ^ (1 + s) / (Real.log x) ^ B₀ := by
  obtain ⟨C, hC, hmain⟩ := sum_primeFactored_gBoxPrimary_primitive_mul_grossenM_le A₀ B₀ hA₀ hB₀
  refine ⟨C, hC, fun x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα q hq hq_le χ m hc hnt hm_le s hs_lo hs_hi => ?_⟩
  have h1_norm : (1 : GaussianInt).norm = 1 := by rw [gnorm_eq]; norm_num
  have hfilt : (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive ((1 : GaussianInt) * z)) =
      gBoxPrimary D₀ D₁ := by
    rw [Finset.filter_eq_self]
    intro z hz
    rw [one_mul]
    exact (mem_gBoxPrimary_iff.mp hz).2.1
  have hb := hmain x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα 1 (by rw [h1_norm]) (by rw [h1_norm]; norm_num; linarith)
    q hq hq_le χ m hc hnt hm_le s hs_lo hs_hi
  rwa [hfilt] at hb

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
