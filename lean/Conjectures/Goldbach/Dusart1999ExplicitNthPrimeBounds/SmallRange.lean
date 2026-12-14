import Mathlib
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.CertRun
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.SieveCert

/-!
# Small Range Certificate (`6 ≤ n ≤ 450`) for Dusart (1999)

Proves both the lower and upper Dusart (1999) bounds for every `6 ≤ n ≤ 450`:
`n * (log n + log (log n) - 1) < Nat.nth Nat.Prime (n - 1) < n * (log n + log (log n))`.
-/

namespace Dusart1999

open Real Finset

def dLogLo (b a : ℕ) : ℕ :=
  if b ≤ a then 0
  else (2 * S * (b - a)) / (a + b)

private def isSmallPrime2 (k : ℕ) : Bool :=
  (k == 2) || (k % 2 == 1 && isSmallPrimeOdd k)

private def smallPrimes : List ℕ :=
  (List.range 3200).filter isSmallPrime2

private def checkSmallGo : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, _, [] => true
  | n, logLo, logHi, llLo, llHi, p :: rest =>
    if n > 450 then true
    else
      let logLo' := if n == 6 then logLo else logLo + dLogLo n (n - 1)
      let logHi' := if n == 6 then logHi else logHi + dLogHi n (n - 1)
      let llLo' := if n == 6 then llLo else llLo + dLogLo logLo' logLo
      let llHi' := if n == 6 then llHi else llHi + dLogHi logHi' logHi
      let okHere :=
        Nat.blt (n * (logHi' + llHi' - S)) (p * S) &&
        Nat.blt (p * S) (n * (logLo' + llLo'))
      okHere && checkSmallGo (n + 1) logLo' logHi' llLo' llHi' rest

private def checkSmallAll : Bool :=
  (450 ≤ smallPrimes.length) &&
  checkSmallGo 6 1791759460 1791759480 583198070 583198100 (smallPrimes.drop 5)

private theorem checkSmallAll_ok : checkSmallAll = true := by
  decide +kernel

/-! ### Midpoint lower bound for log(b / a) -/

private lemma log_div_ge_midpoint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (a + b) ≤ Real.log (b / a) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  let f : ℝ → ℝ := fun t => Real.log (t / a) - 2 * (t - a) / (a + t)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f ((t - a) ^ 2 / (t * (a + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := hpos t ht
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x / a)) (1 / t) t := by
      have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) t := (hasDerivAt_id t).div_const a
      have hl := Real.hasDerivAt_log (div_pos ht0 ha).ne'
      have hc : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((t / a)⁻¹ * (1 / a)) t := by
        simpa [Function.comp_def] using hl.comp t hd
      convert hc using 1
      field_simp [ha.ne', ht0.ne']
    have h2 : HasDerivAt (fun x : ℝ => 2 - 4 * a * (a + x)⁻¹) (4 * a / (a + t) ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ => a + x) 1 t := (hasDerivAt_id t).const_add a
      have hi := hd.inv (by linarith)
      have hm := (hi.const_mul (4 * a)).const_sub 2
      convert hm using 1
      ring
    have hfeq : f =ᶠ[nhds t] (fun x : ℝ => Real.log (x / a) - (2 - 4 * a * (a + x)⁻¹)) := by
      filter_upwards [Ioi_mem_nhds ht0] with x hx
      have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
      dsimp [f]
      field_simp [(show a + x ≠ 0 by linarith)]; ring
    have hd := (h1.sub h2).congr_of_eventuallyEq hfeq
    convert hd using 1
    field_simp [ht0.ne', (show a + t ≠ 0 by linarith)]; ring
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have ht0 : 0 < t := hpos t ht'
        positivity)
  have hf0 : f a = 0 := by
    dsimp [f]; rw [div_self ha.ne', Real.log_one]; ring
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [hf0] at hle
  dsimp [f] at hle
  linarith only [hle]

private lemma dLogLo_sound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (dLogLo b a : ℝ) / (S : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  by_cases heq : a = b
  · subst heq
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [div_self haR, Real.log_one]
    simp [dLogLo]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hnotle : ¬(b ≤ a) := by omega
    unfold dLogLo
    rw [ite_eq_right hnotle]
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hmid := log_div_ge_midpoint haR habR
    have hfloor : ((2 * S * (b - a)) / (a + b)) * (a + b) ≤ 2 * S * (b - a) :=
      Nat.div_mul_le_self _ _
    have hfloorR : (((2 * S * (b - a)) / (a + b) : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) ≤
        2 * (S : ℝ) * ((b : ℝ) - (a : ℝ)) := by
      have h1 : ((2 * S * (b - a) : ℕ) : ℝ) = 2 * (S : ℝ) * ((b : ℝ) - (a : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hab]
      rw [← h1, ← Nat.cast_add]
      exact_mod_cast hfloor
    have hdiv : (((2 * S * (b - a)) / (a + b) : ℕ) : ℝ) / (S : ℝ) ≤
        2 * ((b : ℝ) - (a : ℝ)) / ((a : ℝ) + (b : ℝ)) := by
      rw [div_le_div_iff₀ (by dsimp [S]; norm_num) (by positivity)]
      linarith only [hfloorR]
    exact hdiv.trans hmid

/-! ### Link between smallPrimes and Nat.nth Nat.Prime -/

private lemma isSmallPrimeGo_iff (n : ℕ) (_hn3 : 3 ≤ n) (_hnOdd : n % 2 = 1) :
    ∀ (fuel d : ℕ), 3 ≤ d → d % 2 = 1 → n ≤ d + 2 * fuel →
      (isSmallPrimeGo n fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ n → m % 2 = 1 → ¬m ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd3 hdOdd hle
    simp only [isSmallPrimeGo, true_iff]
    intro m hdm hsq _
    have : d * d ≤ n := le_trans (Nat.mul_le_mul hdm hdm) hsq
    nlinarith only [hd3, hle, this]
  | succ f ih =>
    intro d hd3 hdOdd hle
    unfold isSmallPrimeGo
    split_ifs with hgt hdiv
    · simp only [true_iff]
      intro m hdm hsq _
      have : d * d ≤ n := le_trans (Nat.mul_le_mul hdm hdm) hsq
      omega
    · simp only [false_iff, not_forall, not_not]
      have hmod0 : n % d = 0 := by simpa using hdiv
      exact ⟨d, le_rfl, by omega, hdOdd, Nat.dvd_of_mod_eq_zero hmod0⟩
    · have hmodne : n % d ≠ 0 := by simpa using hdiv
      rw [ih (d + 2) (by omega) (by omega) (by omega)]
      constructor
      · intro h m hdm hsq hmOdd hdvd
        by_cases hmd : m = d
        · subst hmd; exact hmodne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h m (by omega) hsq hmOdd hdvd
      · intro h m hdm hsq hmOdd
        exact h m (by omega) hsq hmOdd

private lemma isSmallPrime2_iff_prime (k : ℕ) : isSmallPrime2 k = true ↔ Nat.Prime k := by
  unfold isSmallPrime2 isSmallPrimeOdd
  by_cases hk2 : k = 2
  · subst hk2; simp [Nat.prime_two]
  · have hbeq : (k == 2) = false := beq_false_of_ne hk2
    rw [hbeq, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
    by_cases hk3 : k < 3
    · rw [ite_eq_left hk3]
      simp only [Bool.false_eq_true, and_false, false_iff]
      intro hp; have := hp.two_le; omega
    · rw [ite_eq_right hk3]
      constructor
      · rintro ⟨hkOdd, hgo⟩
        rw [isSmallPrimeGo_iff k (by omega) hkOdd k 3 le_rfl rfl (by omega)] at hgo
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun d hd2 hdk hdvd => ?_⟩
        by_cases hsq : d * d ≤ k
        · by_cases hev : d % 2 = 0
          · have h2d : 2 ∣ k := dvd_trans (Nat.dvd_of_mod_eq_zero hev) hdvd
            omega
          · exact hgo d (by omega) hsq (by omega) hdvd
        · have hq_dvd : (k / d) ∣ k := Nat.div_dvd_of_dvd hdvd
          have hq_sq : (k / d) * (k / d) ≤ k := by
            have hm := Nat.div_mul_cancel hdvd
            have hlt : k / d < d := by nlinarith only [hsq, hm]
            exact le_trans (Nat.mul_le_mul_left (k / d) hlt.le) (by rw [hm])
          have hq_ge2 : 2 ≤ k / d := by
            have hm := Nat.div_mul_cancel hdvd
            by_contra hlt; have : k / d ≤ 1 := by omega
            nlinarith only [hm, this, hdk]
          by_cases hev : (k / d) % 2 = 0
          · have h2d : 2 ∣ k := dvd_trans (Nat.dvd_of_mod_eq_zero hev) hq_dvd
            omega
          · exact hgo (k / d) (by omega) hq_sq (by omega) hq_dvd
      · intro hp
        have hkOdd : k % 2 = 1 := by
          rcases hp.eq_two_or_odd with h2 | ho <;> [exact absurd h2 hk2; exact ho]
        refine ⟨hkOdd, ?_⟩
        rw [isSmallPrimeGo_iff k (by omega) hkOdd k 3 le_rfl rfl (by omega)]
        intro m hm3 hsq _ hdvd
        rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h2
        · omega
        · subst h2; nlinarith only [hm3, hsq]

private lemma filter_range_primes_getElem_eq_nth (N : ℕ) (i : ℕ)
    (hi : i < ((List.range N).filter isSmallPrime2).length) :
    ((List.range N).filter isSmallPrime2)[i] = Nat.nth Nat.Prime i := by
  set L := (List.range N).filter isSmallPrime2
  have hsort : List.Pairwise (· < ·) L :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hmem_iff : ∀ k, k ∈ L ↔ k < N ∧ Nat.Prime k := by
    intro k; simp [L, isSmallPrime2_iff_prime]
  have hcount : ∀ j (hj : j < L.length),
      Nat.count Nat.Prime L[j] = j := by
    intro j hj
    have hmem : L[j] ∈ L := List.getElem_mem hj
    have hltN : L[j] < N := ((hmem_iff _).mp hmem).1
    rw [Nat.count_eq_card_filter_range]
    have hcard : ((Finset.range L[j]).filter Nat.Prime).card = (Finset.range j).card := by
      symm
      refine Finset.card_bij (fun idx hidx => L[idx]'(lt_trans (Finset.mem_range.mp hidx) hj)) ?_ ?_ ?_
      · intro idx hidx
        have hlt : idx < j := Finset.mem_range.mp hidx
        have hlt_len : idx < L.length := lt_trans hlt hj
        have hlt_val : L[idx] < L[j] :=
          List.pairwise_iff_getElem.mp hsort idx j hlt_len hj hlt
        have hpr : Nat.Prime L[idx] := ((hmem_iff _).mp (List.getElem_mem hlt_len)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_val, hpr⟩
      · intro a ha b hb hab
        have ha' : a < L.length := lt_trans (Finset.mem_range.mp ha) hj
        have hb' : b < L.length := lt_trans (Finset.mem_range.mp hb) hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := List.pairwise_iff_getElem.mp hsort a b ha' hb' hlt; omega
        · have := List.pairwise_iff_getElem.mp hsort b a hb' ha' hgt; omega
      · intro p hp
        have hpf := Finset.mem_filter.mp hp
        have hp_lt : p < L[j] := Finset.mem_range.mp hpf.1
        have hp_mem : p ∈ L := (hmem_iff p).mpr ⟨lt_trans hp_lt hltN, hpf.2⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hp_mem
        have hidx_lt_j : idx < j := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · omega
          · have := List.pairwise_iff_getElem.mp hsort j idx hj hidx_lt hgt; omega
        exact ⟨idx, Finset.mem_range.mpr hidx_lt_j, rfl⟩
    rw [hcard, Finset.card_range]
  have hpr : Nat.Prime L[i] := ((hmem_iff _).mp (List.getElem_mem hi)).2
  have hcnt := hcount i hi
  conv_rhs => rw [← hcnt]
  exact (Nat.nth_count hpr).symm

private lemma smallPrimes_getElem_eq_nth (i : ℕ) (hi : i < smallPrimes.length) :
    smallPrimes[i] = Nat.nth Nat.Prime i :=
  filter_range_primes_getElem_eq_nth 3200 i hi

/-! ### Initial log(6) and log(log 6) certified bounds -/

private lemma exp_le_taylor9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
      u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 300000 := by
  have habs : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
  have hb := Real.exp_bound habs (n := 9) (by norm_num)
  rw [abs_of_nonneg hu0] at hb
  have hub : Real.exp u ≤ (∑ k ∈ Finset.range 9, u ^ k / (k.factorial : ℝ)) +
      u ^ 9 * ((Nat.succ 9 : ℝ) / ((Nat.factorial 9 : ℝ) * 9)) := by
    linarith only [(abs_le.mp hb).2]
  have hsum : (∑ k ∈ Finset.range 9, u ^ k / (k.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
      u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
    norm_num
  have hcoeff : (Nat.succ 9 : ℝ) / ((Nat.factorial 9 : ℝ) * 9) ≤ 1 / 300000 := by
    norm_num [Nat.factorial]
  have hu9 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
  rw [hsum] at hub
  nlinarith only [hub, hcoeff, hu9]

private lemma exp_ge_taylor9 {u : ℝ} (hu0 : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
      u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu0 9
  have hsum : (∑ k ∈ Finset.range 9, u ^ k / (k.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
      u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
    norm_num
  rwa [hsum] at h

private lemma log6_bounds :
    (1791759460 : ℝ) / (S : ℝ) ≤ Real.log (6 : ℝ) ∧
    Real.log (6 : ℝ) ≤ (1791759480 : ℝ) / (S : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    set u : ℝ := (1791759460 : ℝ) / (4 * (S : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u, S]; positivity
    have hu1 : u ≤ 1 := by dsimp [u, S]; norm_num
    have h1 := exp_le_taylor9 hu0 hu1
    have hstep1 : Real.exp u ≤ (156508458 : ℝ) / 100000000 := by
      have hnum : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
          u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 300000 ≤
          (156508458 : ℝ) / 100000000 := by
        dsimp [u, S]; norm_num
      exact h1.trans hnum
    have hpow : Real.exp ((1791759460 : ℝ) / (S : ℝ)) = (Real.exp u) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [u, S]; ring
    rw [hpow]
    have hstep2 : ((156508458 : ℝ) / 100000000) ^ 4 ≤ (6 : ℝ) := by norm_num
    exact (pow_le_pow_left₀ (Real.exp_pos u).le hstep1 4).trans hstep2
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    set u : ℝ := (1791759480 : ℝ) / (4 * (S : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u, S]; positivity
    have h1 := exp_ge_taylor9 hu0
    have hstep1 : (1565084582 : ℝ) / 1000000000 ≤ Real.exp u := by
      have hnum : (1565084582 : ℝ) / 1000000000 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 +
          u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 := by
        dsimp [u, S]; norm_num
      exact hnum.trans h1
    have hpow : Real.exp ((1791759480 : ℝ) / (S : ℝ)) = (Real.exp u) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [u, S]; ring
    rw [hpow]
    have hstep2 : (6 : ℝ) ≤ ((1565084582 : ℝ) / 1000000000) ^ 4 := by norm_num
    exact hstep2.trans (pow_le_pow_left₀ (by norm_num) hstep1 4)

private lemma ll6_bounds :
    (583198070 : ℝ) / (S : ℝ) ≤ Real.log ((1791759460 : ℝ) / (S : ℝ)) ∧
    Real.log ((1791759480 : ℝ) / (S : ℝ)) ≤ (583198100 : ℝ) / (S : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by dsimp [S]; norm_num)]
    set u : ℝ := (583198070 : ℝ) / (S : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, S]; positivity
    have hu1 : u ≤ 1 := by dsimp [u, S]; norm_num
    have h1 := exp_le_taylor9 hu0 hu1
    have hnum : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
        u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 300000 ≤
        (1791759460 : ℝ) / (S : ℝ) := by
      dsimp [u, S]; norm_num
    exact h1.trans hnum
  · rw [Real.log_le_iff_le_exp (by dsimp [S]; norm_num)]
    set u : ℝ := (583198100 : ℝ) / (S : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, S]; positivity
    have h1 := exp_ge_taylor9 hu0
    have hnum : (1791759480 : ℝ) / (S : ℝ) ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 +
        u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 := by
      dsimp [u, S]; norm_num
    exact hnum.trans h1

/-! ### Soundness of checkSmallGo -/

private lemma checkSmallGo_sound :
    ∀ (ps : List ℕ) (n logLo logHi llLo llHi : ℕ),
      6 ≤ n → S ≤ logLo → S ≤ logHi →
      (if n = 6 then (logLo : ℝ) / S ≤ Real.log (6 : ℝ) ∧ Real.log (6 : ℝ) ≤ (logHi : ℝ) / S
       else (logLo : ℝ) / S ≤ Real.log ((n - 1 : ℕ) : ℝ) ∧ Real.log ((n - 1 : ℕ) : ℝ) ≤ (logHi : ℝ) / S) →
      (llLo : ℝ) / S ≤ Real.log ((logLo : ℝ) / S) →
      Real.log ((logHi : ℝ) / S) ≤ (llHi : ℝ) / S →
      checkSmallGo n logLo logHi llLo llHi ps = true →
      ∀ (k : ℕ) (hk : k < ps.length), n + k ≤ 450 →
        ((n + k : ℕ) : ℝ) * (Real.log ((n + k : ℕ) : ℝ) + Real.log (Real.log ((n + k : ℕ) : ℝ)) - 1) <
          (ps[k] : ℝ) ∧
        (ps[k] : ℝ) < ((n + k : ℕ) : ℝ) * (Real.log ((n + k : ℕ) : ℝ) + Real.log (Real.log ((n + k : ℕ) : ℝ))) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ k hk; simp at hk
  | cons p rest ih =>
    intro n logLo logHi llLo llHi hn6 hloS hhiS hlogPrev hllLoPrev hllHiPrev hok k hk hnk450
    have hn450 : n ≤ 450 := by omega
    unfold checkSmallGo at hok
    rw [ite_eq_right (by omega : ¬(n > 450))] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨hchkLo, hchkHi⟩, hrest⟩ := hok
    set logLo' := if (n == 6) = true then logLo else logLo + dLogLo n (n - 1)
    set logHi' := if (n == 6) = true then logHi else logHi + dLogHi n (n - 1)
    set llLo' := if (n == 6) = true then llLo else llLo + dLogLo logLo' logLo
    set llHi' := if (n == 6) = true then llHi else llHi + dLogHi logHi' logHi
    have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
    have hloS' : S ≤ logLo' := by dsimp [logLo']; split_ifs <;> omega
    have hhiS' : S ≤ logHi' := by dsimp [logHi']; split_ifs <;> omega
    have hlogNow : (logLo' : ℝ) / S ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (logHi' : ℝ) / S := by
      by_cases hn_eq : n = 6
      · subst hn_eq
        have hlo_eq : logLo' = logLo := by dsimp [logLo']
        have hhi_eq : logHi' = logHi := by dsimp [logHi']
        rw [hlo_eq, hhi_eq]
        simpa using hlogPrev
      · have hbeq : (n == 6) = false := beq_false_of_ne hn_eq
        have hlo_eq : logLo' = logLo + dLogLo n (n - 1) := by dsimp [logLo']; rw [hbeq]; simp
        have hhi_eq : logHi' = logHi + dLogHi n (n - 1) := by dsimp [logHi']; rw [hbeq]; simp
        rw [ite_eq_right hn_eq] at hlogPrev
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hdLo := dLogLo_sound (n - 1) n (by omega) (by omega)
        have hdHi := dLogHi_sound (n - 1) n (by omega) (by omega)
        rw [Real.log_div hn_pos.ne' hnm1_pos.ne'] at hdLo hdHi
        rw [hlo_eq, hhi_eq]
        constructor
        · rw [Nat.cast_add, add_div]; linarith only [hlogPrev.1, hdLo]
        · rw [Nat.cast_add, add_div]; linarith only [hlogPrev.2, hdHi]
    have hllLoNow : (llLo' : ℝ) / S ≤ Real.log ((logLo' : ℝ) / S) := by
      by_cases hn_eq : n = 6
      · subst hn_eq
        have hlo_eq : logLo' = logLo := by dsimp [logLo']
        have hll_eq : llLo' = llLo := by dsimp [llLo']
        rw [hlo_eq, hll_eq]; exact hllLoPrev
      · have hbeq : (n == 6) = false := beq_false_of_ne hn_eq
        have hll_eq : llLo' = llLo + dLogLo logLo' logLo := by dsimp [llLo']; rw [hbeq]; simp
        have hle : logLo ≤ logLo' := by dsimp [logLo']; rw [hbeq]; simp
        have hd := dLogLo_sound logLo logLo' (by dsimp [S] at hloS; omega) hle
        have h1 : (logLo : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hloS; omega : logLo ≠ 0)
        have h2 : (logLo' : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hloS'; omega : logLo' ≠ 0)
        have hsub : Real.log ((logLo' : ℝ) / S) - Real.log ((logLo : ℝ) / S) =
            Real.log ((logLo' : ℝ) / (logLo : ℝ)) := by
          rw [Real.log_div h2 hSpos.ne', Real.log_div h1 hSpos.ne', Real.log_div h2 h1]; ring
        rw [hll_eq, Nat.cast_add, add_div]; linarith only [hllLoPrev, hd, hsub]
    have hllHiNow : Real.log ((logHi' : ℝ) / S) ≤ (llHi' : ℝ) / S := by
      by_cases hn_eq : n = 6
      · subst hn_eq
        have hhi_eq : logHi' = logHi := by dsimp [logHi']
        have hll_eq : llHi' = llHi := by dsimp [llHi']
        rw [hhi_eq, hll_eq]; exact hllHiPrev
      · have hbeq : (n == 6) = false := beq_false_of_ne hn_eq
        have hll_eq : llHi' = llHi + dLogHi logHi' logHi := by dsimp [llHi']; rw [hbeq]; simp
        have hle : logHi ≤ logHi' := by dsimp [logHi']; rw [hbeq]; simp
        have hd := dLogHi_sound logHi logHi' (by dsimp [S] at hhiS; omega) hle
        have h1 : (logHi : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hhiS; omega : logHi ≠ 0)
        have h2 : (logHi' : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hhiS'; omega : logHi' ≠ 0)
        have hsub : Real.log ((logHi' : ℝ) / S) - Real.log ((logHi : ℝ) / S) =
            Real.log ((logHi' : ℝ) / (logHi : ℝ)) := by
          rw [Real.log_div h2 hSpos.ne', Real.log_div h1 hSpos.ne', Real.log_div h2 h1]; ring
        rw [hll_eq, Nat.cast_add, add_div]; linarith only [hllHiPrev, hd, hsub]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogLo_pos : 0 < (logLo' : ℝ) / S := by
        have : (S : ℝ) ≤ (logLo' : ℝ) := by exact_mod_cast hloS'
        exact div_pos (by linarith only [this, hSpos]) hSpos
      have hll_lo : (llLo' : ℝ) / S ≤ Real.log (Real.log (n : ℝ)) :=
        hllLoNow.trans (Real.log_le_log hlogLo_pos hlogNow.1)
      have hll_hi : Real.log (Real.log (n : ℝ)) ≤ (llHi' : ℝ) / S :=
        (Real.log_le_log hlog_pos hlogNow.2).trans hllHiNow
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      constructor
      · have hchkR : (n : ℝ) * (((logHi' + llHi' - S : ℕ) : ℝ)) < (p : ℝ) * (S : ℝ) := by
          exact_mod_cast hchkLo
        have hsum_ge : S ≤ logHi' + llHi' := by omega
        rw [Nat.cast_sub hsum_ge, Nat.cast_add] at hchkR
        have hdiv : (n : ℝ) * ((logHi' : ℝ) / S + (llHi' : ℝ) / S - 1) < (p : ℝ) := by
          have heq : (n : ℝ) * ((logHi' : ℝ) / S + (llHi' : ℝ) / S - 1) * S =
              (n : ℝ) * ((logHi' : ℝ) + (llHi' : ℝ) - S) := by field_simp [hSpos.ne']
          nlinarith only [hchkR, heq, hSpos]
        nlinarith only [hdiv, hlogNow.2, hll_hi, hn_nn]
      · have hchkR : (p : ℝ) * (S : ℝ) < (n : ℝ) * (((logLo' + llLo' : ℕ) : ℝ)) := by
          exact_mod_cast hchkHi
        rw [Nat.cast_add] at hchkR
        have hdiv : (p : ℝ) < (n : ℝ) * ((logLo' : ℝ) / S + (llLo' : ℝ) / S) := by
          have heq : (n : ℝ) * ((logLo' : ℝ) / S + (llLo' : ℝ) / S) * S =
              (n : ℝ) * ((logLo' : ℝ) + (llLo' : ℝ)) := by field_simp [hSpos.ne']
          nlinarith only [hchkR, heq, hSpos]
        nlinarith only [hdiv, hlogNow.1, hll_lo, hn_nn]
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have hres := ih (n + 1) logLo' logHi' llLo' llHi' (by omega) hloS' hhiS'
        (by rw [ite_eq_right (by omega : ¬(n + 1 = 6))]; simpa using hlogNow)
        hllLoNow hllHiNow hrest k' hk' (by omega)
      have heq : n + 1 + k' = n + (k' + 1) := by omega
      rw [heq] at hres
      simpa using hres

private lemma dusart_both_6_to_450_of_list (L : List ℕ)
    (hlen : 450 ≤ L.length)
    (hget : ∀ i (hi : i < L.length), L[i] = Nat.nth Nat.Prime i)
    (hgo : checkSmallGo 6 1791759460 1791759480 583198070 583198100 (L.drop 5) = true) :
    ∀ n : ℕ, 6 ≤ n → n ≤ 450 →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) ∧
      (Nat.nth Nat.Prime (n - 1) : ℝ) <
        (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  intro n hn6 hn450
  have hk_lt : n - 6 < (L.drop 5).length := by
    rw [List.length_drop]; omega
  have hres := checkSmallGo_sound (L.drop 5) 6 1791759460 1791759480 583198070 583198100
    le_rfl (by dsimp [S]; norm_num) (by dsimp [S]; norm_num)
    (by simp only [↓reduceIte]; exact log6_bounds)
    ll6_bounds.1 ll6_bounds.2 hgo (n - 6) hk_lt (by omega)
  have hadd : 6 + (n - 6) = n := by omega
  rw [hadd] at hres
  have hget' : (L.drop 5)[n - 6]'hk_lt = Nat.nth Nat.Prime (n - 1) := by
    rw [List.getElem_drop, hget (5 + (n - 6)) (by omega)]
    congr 1; omega
  rw [hget'] at hres
  exact hres

theorem dusart_both_6_to_450 :
    ∀ n : ℕ, 6 ≤ n → n ≤ 450 →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) ∧
      (Nat.nth Nat.Prime (n - 1) : ℝ) <
        (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  have hok := checkSmallAll_ok
  unfold checkSmallAll at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact dusart_both_6_to_450_of_list smallPrimes hok.1 smallPrimes_getElem_eq_nth hok.2

end Dusart1999
