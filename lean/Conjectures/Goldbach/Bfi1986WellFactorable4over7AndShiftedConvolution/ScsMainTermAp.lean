import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMainTermCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Single-AP main-term approximation `scsMainAP_asymp` and full Dirichlet-hyperbola
main-term assembly `scs_hyperbola_main_term_approx` (`ScsMainTerm`).

Proves:
For all `ε > 0`, `∃ C_mt > 0` such that for all `2 ≤ x`, `1 ≤ h`, `(h : ℝ) ≤ x^(2/3)`,
with `Q = ⌊√x⌋₊`:
`|(∑ q ∈ Icc 1 Q, (2 * scsMainAP x q h - scsMainAP (q * Q) q h)) - x * (c₃ h log³ x + c₂ h log² x + c₁ h log x + c₀ h)| ≤ C_mt * x^(8/9 + ε)`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators MeasureTheory
open scoped Topology

/-! ### 1. Definitions `scsMainAP`, `scsApA2`, `scsApA1`, `scsApA0`, and Möbius inversion -/

/-- Exact arithmetic-progression main term for `τ₃(n)` in `n ≡ -h (mod q)` up to `Y`. -/
def scsMainAP (Y : ℝ) (q h : ℕ) : ℝ :=
  if q = 0 then 0 else
  (1 / ((Nat.totient (q / Nat.gcd h q) : ℕ) : ℝ)) *
    ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => Nat.gcd n q = Nat.gcd h q), scsTau3 n

def scsApA2 (q h : ℕ) : ℝ := scsTau3A2 * scsApSum q h (fun _ => 1)
def scsApA1 (q h : ℕ) : ℝ :=
  scsTau3A1 * scsApSum q h (fun _ => 1) - 2 * scsTau3A2 * scsApSum q h (fun m => Real.log (m : ℝ))
def scsApA0 (q h : ℕ) : ℝ :=
  scsTau3A2 * scsApSum q h (fun m => (Real.log (m : ℝ)) ^ 2) -
  scsTau3A1 * scsApSum q h (fun m => Real.log (m : ℝ)) +
  scsTau3A0 * scsApSum q h (fun _ => 1)

theorem mul_scsApA_eq_sum_scsBh {h q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * scsApA2 q h = (∑ d ∈ q.divisors, scsBh2 h d) ∧
    (q : ℝ) * scsApA1 q h = (∑ d ∈ q.divisors, scsBh1 h d) ∧
    (q : ℝ) * scsApA0 q h = (∑ d ∈ q.divisors, scsBh0 h d) := by
  obtain ⟨h0, h1, h2⟩ := scsFqT3_eq_sum_scsBhT3 (h := h) hq
  unfold scsFqT3 at h0 h1 h2
  dsimp only at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · unfold scsApA2 scsBh2
    rw [← Finset.mul_sum, ← h0]; ring
  · unfold scsApA1 scsBh1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h0, ← h1]; ring
  · unfold scsApA0 scsBh0
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← h0, ← h1, ← h2]; ring

/-! ### 2. Exact `scsMainAP` expansion via Möbius inversion + `scsTau3_mul_eq_conv` -/

theorem floor_div_nat_eq_div {Y : ℝ} (hY : 0 ≤ Y) {k : ℕ} (hk : 1 ≤ k) :
    ⌊Y / (k : ℝ)⌋₊ = ⌊Y⌋₊ / k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  apply le_antisymm
  · refine (Nat.le_div_iff_mul_le hk).mpr ?_
    refine Nat.le_floor ?_
    have h1 : (⌊Y / (k : ℝ)⌋₊ : ℝ) ≤ Y / (k : ℝ) := Nat.floor_le (by positivity)
    have h2 := (le_div_iff₀ hk_pos).mp h1
    exact_mod_cast h2
  · refine Nat.le_floor ?_
    rw [le_div_iff₀ hk_pos]
    have h1 : (⌊Y⌋₊ / k) * k ≤ ⌊Y⌋₊ := Nat.div_mul_le_self ⌊Y⌋₊ k
    exact (by exact_mod_cast h1 : ((⌊Y⌋₊ / k : ℕ) : ℝ) * (k : ℝ) ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le hY)

/-- Exact identity rewriting `scsMainAP Y q h` as a finite linear combination of `∑_{u ≤ ⌊Y/(g*d*j)⌋} τ₃(u)`! -/
theorem scsMainAP_eq_sum_tau3 {Y : ℝ} (hY : 0 ≤ Y) {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    let g := Nat.gcd h q
    let r := q / g
    scsMainAP Y q h =
      (1 / ((Nat.totient r : ℕ) : ℝ)) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors,
            scsShiftCoeff (g * d) j * ∑ u ∈ Finset.Icc 1 ⌊Y / ((g * d * j : ℕ) : ℝ)⌋₊, scsTau3 u := by
  intro g r
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q hh
  have hg_dvd : g ∣ q := Nat.gcd_dvd_right h q
  have hgr : g * r = q := Nat.mul_div_cancel' hg_dvd
  have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq hg_dvd) hg1
  unfold scsMainAP; rw [if_neg (by omega)]
  congr 1
  -- Step 1: Reindex `n = g * m` (`m ∈ (Icc 1 ⌊Y/g⌋₊).filter (·.Coprime r)`).
  have hstep1 : (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => Nat.gcd n q = g), scsTau3 n) =
      ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime r), scsTau3 (g * m) := by
    refine Finset.sum_bij (fun n _ => n / g) (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_)
      (fun m hm => ?_) (fun n hn => ?_)
    · obtain ⟨hnI, hng⟩ := Finset.mem_filter.mp hn
      have hgn : g ∣ n := hng ▸ Nat.gcd_dvd_left n q
      have hn1 := (Finset.mem_Icc.mp hnI).1
      have hnY := (Finset.mem_Icc.mp hnI).2
      have hcop : (n / g).Coprime r := by
        have := Nat.coprime_div_gcd_div_gcd (m := n) (n := q) (hng.symm ▸ hg1)
        rwa [hng] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hgn) hg1, Nat.div_le_div_right hnY⟩, hcop⟩
    · have h1 : g ∣ n₁ := (Finset.mem_filter.mp hn₁).2 ▸ Nat.gcd_dvd_left n₁ q
      have h2 : g ∣ n₂ := (Finset.mem_filter.mp hn₂).2 ▸ Nat.gcd_dvd_left n₂ q
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm
      have hm1 := (Finset.mem_Icc.mp hmI).1
      have hmY := (Finset.mem_Icc.mp hmI).2
      have hgm_le : g * m ≤ ⌊Y⌋₊ := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp hmY
      have hgcd : Nat.gcd (g * m) q = g := by
        rw [← hgr, Nat.gcd_mul_left, hmcop.gcd_eq_one, mul_one]
      exact ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 hm1, hgm_le⟩, hgcd⟩,
        Nat.mul_div_cancel_left m hg1⟩
    · have hgn : g ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n q
      rw [Nat.mul_div_cancel' hgn]
  -- Step 2: Möbius inversion on `m.Coprime r`!
  have hstep2 : (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime r), scsTau3 (g * m)) =
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ t ∈ Finset.Icc 1 (⌊Y⌋₊ / (g * d)), scsTau3 (g * d * t) := by
    have hmob : ∀ m : ℕ, (if m.Coprime r then (1 : ℝ) else 0) =
        ∑ d ∈ r.divisors, if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := fun m => by
      have h1 : (∑ d ∈ (Nat.gcd m r).divisors, (ArithmeticFunction.moebius d : ℤ)) = if Nat.gcd m r = 1 then 1 else 0 := by
        have hgpos : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_right m hr1
        have h := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m r)) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
        rw [← h]
        have hda : (∑ x ∈ (Nat.gcd m r).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
            ∑ x ∈ (Nat.gcd m r).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := by
            intro h0
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
            rw [h0, mul_zero] at hprod; omega
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
        rw [hda, Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
      have h1R : (∑ d ∈ (Nat.gcd m r).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if m.Coprime r then 1 else 0 := by
        have : ((∑ d ∈ (Nat.gcd m r).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
            ((if Nat.gcd m r = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at this
        by_cases hc : m.Coprime r
        · rw [if_pos hc]; rw [if_pos (Nat.coprime_iff_gcd_eq_one.mp hc)] at this; exact this
        · rw [if_neg hc]; rw [if_neg (mt Nat.coprime_iff_gcd_eq_one.mpr hc)] at this; exact this
      rw [← h1R, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨hd.trans (Nat.gcd_dvd_right m r), by omega⟩, hd.trans (Nat.gcd_dvd_left m r)⟩
      · rintro ⟨⟨hdr, _⟩, hdm⟩
        exact ⟨Nat.dvd_gcd hdm hdr, (Nat.gcd_pos_of_pos_right m hr1).ne'⟩
    calc (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime r), scsTau3 (g * m))
        = ∑ m ∈ Finset.Icc 1 (⌊Y⌋₊ / g), (if m.Coprime r then (1 : ℝ) else 0) * scsTau3 (g * m) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      _ = ∑ m ∈ Finset.Icc 1 (⌊Y⌋₊ / g), ∑ d ∈ r.divisors,
            (if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) * scsTau3 (g * m) := by
          refine Finset.sum_congr rfl fun m _ => by rw [hmob m, Finset.sum_mul]
      _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => d ∣ m), scsTau3 (g * m) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ t ∈ Finset.Icc 1 (⌊Y⌋₊ / (g * d)), scsTau3 (g * d * t) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          congr 1
          refine Finset.sum_bij (fun m _ => m / d) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
            (fun t ht => ?_) (fun m hm => ?_)
          · obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
            have hm1 := (Finset.mem_Icc.mp hmI).1
            have hmY := (Finset.mem_Icc.mp hmI).2
            rw [← Nat.div_div_eq_div_mul]
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd1, Nat.div_le_div_right hmY⟩
          · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, heq]
          · obtain ⟨ht1, htY⟩ := Finset.mem_Icc.mp ht
            rw [← Nat.div_div_eq_div_mul] at htY
            have hdt : d * t ≤ ⌊Y⌋₊ / g := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp htY
            exact ⟨d * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 ht1, hdt⟩, dvd_mul_right d t⟩,
              Nat.mul_div_cancel_left t hd1⟩
          · rw [mul_assoc, Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
  -- Step 3: Apply `scsTau3_mul_eq_conv` to `g * d * t` and reindex `t = j * u`!
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  congr 1
  have hconv : (∑ t ∈ Finset.Icc 1 (⌊Y⌋₊ / (g * d)), scsTau3 (g * d * t)) =
      ∑ t ∈ Finset.Icc 1 (⌊Y⌋₊ / (g * d)),
        ∑ j ∈ (scsRadSq (g * d)).divisors, if j ∣ t then scsShiftCoeff (g * d) j * scsTau3 (t / j) else 0 :=
    Finset.sum_congr rfl fun t ht => scsTau3_mul_eq_conv (Nat.mul_pos hg1 hd1) (Finset.mem_Icc.mp ht).1
  rw [hconv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
  rw [← Finset.sum_filter, ← Finset.mul_sum, floor_div_nat_eq_div hY (Nat.mul_pos (Nat.mul_pos hg1 hd1) hj1)]
  congr 1
  refine Finset.sum_bij (fun t _ => t / j) (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    (fun u hu => ?_) (fun _ _ => rfl)
  · obtain ⟨htI, hjt⟩ := Finset.mem_filter.mp ht
    rw [← Nat.div_div_eq_div_mul]
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp htI).1 hjt) hj1,
      Nat.div_le_div_right (Finset.mem_Icc.mp htI).2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ht₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp ht₂).2, heq]
  · obtain ⟨hu1, huY⟩ := Finset.mem_Icc.mp hu
    rw [← Nat.div_div_eq_div_mul] at huY
    have hju : j * u ≤ ⌊Y⌋₊ / (g * d) := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp huY
    exact ⟨j * u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 hu1, hju⟩, dvd_mul_right j u⟩,
      Nat.mul_div_cancel_left u hj1⟩

/-- Error weight for `scsMainAP_asymp`:
`(1 / φ(r)) * ∑_{d ∣ r} |μ(d)| * ∑_{j ∣ rad(g*d)^2} |scsShiftCoeff (g*d) j| / (g*d*j)^(2/3)`. -/
def scsApErrWeight (q h : ℕ) : ℝ :=
  if q = 0 then 0 else
  let g := Nat.gcd h q
  let r := q / g
  (1 / ((Nat.totient r : ℕ) : ℝ)) *
    ∑ d ∈ r.divisors, |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
      ∑ j ∈ (scsRadSq (g * d)).divisors, |scsShiftCoeff (g * d) j| / ((g * d * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)

/-- Single-AP asymptotic bound for `scsMainAP Y q h` valid for ALL `Y ≥ 1, q ≥ 1, h ≥ 1`! -/
theorem scsMainAP_asymp :
    ∃ C_ap : ℝ, 0 < C_ap ∧ ∀ (Y : ℝ) (q h : ℕ), 1 ≤ Y → 1 ≤ q → 1 ≤ h →
      |scsMainAP Y q h - Y * (scsApA2 q h * (Real.log Y) ^ 2 + scsApA1 q h * Real.log Y + scsApA0 q h)| ≤
        C_ap * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 * scsApErrWeight q h := by
  obtain ⟨C_t3r, hCt3r_pos, hCt3r⟩ := sum_tau3_asymp_real
  refine ⟨C_t3r, hCt3r_pos, fun Y q h hY1 hq hh => ?_⟩
  have hYpos : 0 < Y := by linarith only [hY1]
  have hLY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY1
  set g := Nat.gcd h q; set r := q / g
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q hh
  have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right h q)) hg1
  have hphi_pos : (0 : ℝ) < ((Nat.totient r : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
  -- Rewrite main term as the EXACT same `(d, j)` sum of `Z * (a₂ log² Z + a₁ log Z + a₀)`!
  have hmain_eq : Y * (scsApA2 q h * (Real.log Y) ^ 2 + scsApA1 q h * Real.log Y + scsApA0 q h) =
      (1 / ((Nat.totient r : ℕ) : ℝ)) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors,
            scsShiftCoeff (g * d) j *
              ((Y / ((g * d * j : ℕ) : ℝ)) *
                (scsTau3A2 * (Real.log (Y / ((g * d * j : ℕ) : ℝ))) ^ 2 +
                 scsTau3A1 * Real.log (Y / ((g * d * j : ℕ) : ℝ)) + scsTau3A0)) := by
    unfold scsApA2 scsApA1 scsApA0 scsApSum
    simp only [if_neg (by omega : q ≠ 0)]
    have hlin : ∀ (c₂ c₁ c₀ : ℝ),
        c₂ * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * ((1 : ℝ) / ((g * d * j : ℕ) : ℝ))) +
        c₁ * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (Real.log ((g * d * j : ℕ) : ℝ) / ((g * d * j : ℕ) : ℝ))) +
        c₀ * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * ((Real.log ((g * d * j : ℕ) : ℝ)) ^ 2 / ((g * d * j : ℕ) : ℝ))) =
        (1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j *
            ((c₂ + c₁ * Real.log ((g * d * j : ℕ) : ℝ) + c₀ * (Real.log ((g * d * j : ℕ) : ℝ)) ^ 2) / ((g * d * j : ℕ) : ℝ)) := by
      intro c₂ c₁ c₀
      have h1 : ∀ (c : ℝ) (w : ℕ → ℝ),
          c * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (w (g * d * j) / ((g * d * j : ℕ) : ℝ))) =
          (1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (c * w (g * d * j) / ((g * d * j : ℕ) : ℝ)) := fun c w => by
        rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1 c₂ (fun _ => 1), h1 c₁ (fun n => Real.log (n : ℝ)), h1 c₀ (fun n => (Real.log (n : ℝ)) ^ 2), ← mul_add, ← mul_add]
      congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_add, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcoeff :
        Y * ((scsTau3A2 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (1 / ((g * d * j : ℕ) : ℝ)))) * (Real.log Y) ^ 2 +
          (scsTau3A1 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (1 / ((g * d * j : ℕ) : ℝ))) -
           2 * scsTau3A2 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (Real.log ((g * d * j : ℕ) : ℝ) / ((g * d * j : ℕ) : ℝ)))) * Real.log Y +
          (scsTau3A2 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * ((Real.log ((g * d * j : ℕ) : ℝ)) ^ 2 / ((g * d * j : ℕ) : ℝ))) -
           scsTau3A1 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (Real.log ((g * d * j : ℕ) : ℝ) / ((g * d * j : ℕ) : ℝ))) +
           scsTau3A0 * ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (1 / ((g * d * j : ℕ) : ℝ))))) =
        (Y * (scsTau3A2 * (Real.log Y) ^ 2 + scsTau3A1 * Real.log Y + scsTau3A0)) *
          ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (1 / ((g * d * j : ℕ) : ℝ))) +
        (Y * (-2 * scsTau3A2 * Real.log Y - scsTau3A1)) *
          ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * (Real.log ((g * d * j : ℕ) : ℝ) / ((g * d * j : ℕ) : ℝ))) +
        (Y * scsTau3A2) *
          ((1 / ((Nat.totient r : ℕ) : ℝ)) * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * ((Real.log ((g * d * j : ℕ) : ℝ)) ^ 2 / ((g * d * j : ℕ) : ℝ))) := by ring
    rw [hcoeff, hlin]
    congr 1; refine Finset.sum_congr rfl fun d hd => ?_
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hpos : (0 : ℝ) < ((g * d * j : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hg1 (Nat.pos_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hj)
    rw [Real.log_div hYpos.ne' hpos.ne']; ring
  rw [scsMainAP_eq_sum_tau3 hYpos.le hq hh, hmain_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ((Nat.totient r : ℕ) : ℝ))]
  rw [← Finset.sum_sub_distrib]
  have habs_le :
      |∑ d ∈ r.divisors,
        ((((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j * ∑ n ∈ Finset.Icc 1 ⌊Y / ((g * d * j : ℕ) : ℝ)⌋₊, scsTau3 n) -
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (g * d)).divisors, scsShiftCoeff (g * d) j *
              ((Y / ((g * d * j : ℕ) : ℝ)) *
                (scsTau3A2 * (Real.log (Y / ((g * d * j : ℕ) : ℝ))) ^ 2 +
                 scsTau3A1 * Real.log (Y / ((g * d * j : ℕ) : ℝ)) + scsTau3A0))))| ≤
      C_t3r * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 *
        ∑ d ∈ r.divisors, |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
          ∑ j ∈ (scsRadSq (g * d)).divisors, |scsShiftCoeff (g * d) j| / ((g * d * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ r.divisors, |((ArithmeticFunction.moebius d : ℤ) : ℝ) * _ - ((ArithmeticFunction.moebius d : ℤ) : ℝ) * _|)
        ≤ ∑ d ∈ r.divisors, |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
            ∑ j ∈ (scsRadSq (g * d)).divisors, |scsShiftCoeff (g * d) j| *
              (C_t3r * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 / ((g * d * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)) (abs_nonneg _)
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hgdj1 : (1 : ℝ) ≤ ((g * d * j : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.mul_pos hg1 (Nat.pos_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hj)
          have hZpos : 0 < Y / ((g * d * j : ℕ) : ℝ) := div_pos hYpos (by linarith only [hgdj1])
          have h1 := hCt3r (Y / ((g * d * j : ℕ) : ℝ)) hZpos
          have hlog_le : max (0 : ℝ) (Real.log (Y / ((g * d * j : ℕ) : ℝ))) ≤ Real.log Y :=
            max_le hLY_nn (Real.log_le_log hZpos (div_le_self hYpos.le hgdj1))
          have hsq_le : (1 + max (0 : ℝ) (Real.log (Y / ((g * d * j : ℕ) : ℝ)))) ^ 2 ≤ (1 + Real.log Y) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hlog_le]) 2
          calc _ ≤ C_t3r * (Y / ((g * d * j : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 :=
                h1.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            _ = C_t3r * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 / ((g * d * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
                rw [Real.div_rpow hYpos.le (by linarith only [hgdj1])]; ring
      _ = C_t3r * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2 *
            ∑ d ∈ r.divisors, |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
              ∑ j ∈ (scsRadSq (g * d)).divisors, |scsShiftCoeff (g * d) j| / ((g * d * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [← mul_assoc, mul_comm (C_t3r * Y ^ ((2 : ℝ) / 3) * (1 + Real.log Y) ^ 2), mul_assoc]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  refine (mul_le_mul_of_nonneg_left habs_le (by positivity)).trans_eq ?_
  unfold scsApErrWeight; rw [if_neg (by omega)]; dsimp only; ring

/-- Uniform bound on `scsApErrWeight q h`: for any `δ > 0`, `∃ C > 0`,
`scsApErrWeight q h ≤ C * (gcd h q)^(1/3) * q^(δ - 1)` for all `q ≥ 1, h ≥ 1`! -/
theorem scsApErrWeight_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_ew : ℝ, 0 < C_ew ∧ ∀ q h : ℕ, 1 ≤ q → 1 ≤ h →
      scsApErrWeight q h ≤ C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (δ - 1) := by
  -- First prove exact multiplicativity of `scsApErrWeight q h` in `q`!
  have hmult : ∀ (h q₁ q₂ : ℕ), 1 ≤ h → 1 ≤ q₁ → 1 ≤ q₂ → q₁.Coprime q₂ →
      scsApErrWeight (q₁ * q₂) h = scsApErrWeight q₁ h * scsApErrWeight q₂ h := by
    intro h q₁ q₂ hh hq₁ hq₂ hcop
    set g₁ := Nat.gcd h q₁; set g₂ := Nat.gcd h q₂
    set r₁ := q₁ / g₁; set r₂ := q₂ / g₂
    have hg1 : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right h hq₁
    have hg2 : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right h hq₂
    have hr1 : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd hq₁ (Nat.gcd_dvd_right h q₁)) hg1
    have hr2 : 1 ≤ r₂ := Nat.div_pos (Nat.le_of_dvd hq₂ (Nat.gcd_dvd_right h q₂)) hg2
    have hg_mul : Nat.gcd h (q₁ * q₂) = g₁ * g₂ := Nat.Coprime.gcd_mul h hcop
    have hr_mul : q₁ * q₂ / (g₁ * g₂) = r₁ * r₂ := by
      refine (Nat.div_eq_iff_eq_mul_left (Nat.mul_pos hg1 hg2) (mul_dvd_mul (Nat.gcd_dvd_right h q₁) (Nat.gcd_dvd_right h q₂))).mpr ?_
      calc q₁ * q₂ = (g₁ * r₁) * (g₂ * r₂) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₁), Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₂)]
        _ = r₁ * r₂ * (g₁ * g₂) := by ring
    have hcop_r : r₁.Coprime r₂ :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h q₁))).coprime_dvd_right
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h q₂))
    unfold scsApErrWeight
    rw [if_neg (Nat.mul_pos hq₁ hq₂).ne', if_neg (by omega : q₁ ≠ 0), if_neg (by omega : q₂ ≠ 0), hg_mul]
    dsimp only
    rw [hr_mul, Nat.totient_mul hcop_r,
      divisors_mul_eq_image_product hcop_r,
      Finset.sum_image (fun x hx y hy h' => divisors_mul_injOn hcop_r hx hy h'), Finset.sum_product]
    have hinner :
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          |((ArithmeticFunction.moebius (d₁ * d₂) : ℤ) : ℝ)| *
            ∑ j ∈ (scsRadSq (g₁ * g₂ * (d₁ * d₂))).divisors,
              |scsShiftCoeff (g₁ * g₂ * (d₁ * d₂)) j| / ((g₁ * g₂ * (d₁ * d₂) * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) =
        (∑ d₁ ∈ r₁.divisors, |((ArithmeticFunction.moebius d₁ : ℤ) : ℝ)| *
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, |scsShiftCoeff (g₁ * d₁) j₁| / ((g₁ * d₁ * j₁ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) *
        (∑ d₂ ∈ r₂.divisors, |((ArithmeticFunction.moebius d₂ : ℤ) : ℝ)| *
          ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors, |scsShiftCoeff (g₂ * d₂) j₂| / ((g₂ * d₂ * j₂ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd1_dvd := Nat.dvd_of_mem_divisors hd₁; have hd2_dvd := Nat.dvd_of_mem_divisors hd₂
      have hd1_1 := Nat.pos_of_mem_divisors hd₁; have hd2_1 := Nat.pos_of_mem_divisors hd₂
      have hcop_d : d₁.Coprime d₂ := (hcop_r.coprime_dvd_left hd1_dvd).coprime_dvd_right hd2_dvd
      have hcop_gd : (g₁ * d₁).Coprime (g₂ * d₂) := by
        have h1 : g₁ * d₁ ∣ q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₁)) ▸ mul_dvd_mul_left g₁ hd1_dvd
        have h2 : g₂ * d₂ ∣ q₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₂)) ▸ mul_dvd_mul_left g₂ hd2_dvd
        exact (hcop.coprime_dvd_left h1).coprime_dvd_right h2
      have hmul_gd : g₁ * g₂ * (d₁ * d₂) = (g₁ * d₁) * (g₂ * d₂) := by ring
      rw [hmul_gd, scsRadSq_mul_of_coprime (Nat.mul_pos hg1 hd1_1) (Nat.mul_pos hg2 hd2_1) hcop_gd,
        divisors_mul_eq_image_product (scsRadSq_coprime_of_coprime hcop_gd),
        Finset.sum_image (fun x hx y hy h' => divisors_mul_injOn (scsRadSq_coprime_of_coprime hcop_gd) hx hy h'),
        Finset.sum_product, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d]
      rw [Int.cast_mul, abs_mul]
      have hprod_j :
          (∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            |scsShiftCoeff (g₁ * d₁ * (g₂ * d₂)) (j₁ * j₂)| / ((g₁ * d₁ * (g₂ * d₂) * (j₁ * j₂) : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) =
          (∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, |scsShiftCoeff (g₁ * d₁) j₁| / ((g₁ * d₁ * j₁ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) *
          (∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors, |scsShiftCoeff (g₂ * d₂) j₂| / ((g₂ * d₂ * j₂ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        rw [scsShiftCoeff_mul_of_coprime (Nat.mul_pos hg1 hd1_1) (Nat.mul_pos hg2 hd2_1) hcop_gd
          (Nat.dvd_of_mem_divisors hj₁) (Nat.dvd_of_mem_divisors hj₂), abs_mul,
          show g₁ * d₁ * (g₂ * d₂) * (j₁ * j₂) = (g₁ * d₁ * j₁) * (g₂ * d₂ * j₂) by ring,
          Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        ring
      rw [hprod_j]; ring
    rw [hinner]; push_cast; ring
  -- Bound at a prime power `p^v` (`v ≥ 1`): `((p^v) / (gcd h (p^v))^(1/3)) * scsApErrWeight (p^v) h ≤ 24 * (v + 3)^2`!
  have hpp_bd : ∀ (h p v : ℕ), 1 ≤ h → p.Prime → 1 ≤ v →
      scsApErrWeight (p ^ v) h * ((p ^ v : ℕ) : ℝ) / ((Nat.gcd h (p ^ v) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
        24 * ((v : ℝ) + 3) ^ 2 := by
    intro h p v hh hp hv
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge2]
    set a := h.factorization p
    set m := min a v
    have hgcd : Nat.gcd h (p ^ v) = p ^ m := by
      have hpos := Nat.gcd_pos_of_pos_left (p ^ v) hh
      apply Nat.eq_of_factorization_eq hpos.ne' (pow_pos hp.pos m).ne'
      intro q; rw [Nat.factorization_gcd (by omega) (pow_pos hp.pos v).ne', Finsupp.inf_apply, hp.factorization_pow]
      by_cases hqp : q = p
      · subst hqp; simp only [Finsupp.single_eq_same, hp.factorization_pow]; rfl
      · simp only [Finsupp.single_eq_of_ne hqp, Nat.min_zero]
        have : (p ^ m).factorization q = 0 := by rw [hp.factorization_pow, Finsupp.single_eq_of_ne hqp]
        exact this.symm
    have hinner_e : ∀ e : ℕ,
        (∑ j ∈ (scsRadSq (p ^ e)).divisors, |scsShiftCoeff (p ^ e) j| / ((p ^ e * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ≤
          3 * ((e : ℝ) + 2) ^ 2 / ((p ^ e : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := fun e => by
      rcases e with _ | e'
      · simp only [pow_zero, one_mul, scsRadSq, Nat.primeFactors_one, Finset.prod_empty, Nat.divisors_one,
          Finset.sum_singleton, scsShiftCoeff, one_dvd, ↓reduceIte, Nat.cast_one, Real.one_rpow, div_one, abs_one]
        norm_num
      · have hpf : (p ^ (e' + 1)).primeFactors = {p} := by rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
        have hrad : scsRadSq (p ^ (e' + 1)) = p ^ 2 := by unfold scsRadSq; rw [hpf, Finset.prod_singleton]
        rw [hrad, Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        calc (∑ j ∈ Finset.range 3, |scsShiftCoeff (p ^ (e' + 1)) (p ^ j)| / ((p ^ (e' + 1) * p ^ j : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
            ≤ ∑ _j ∈ Finset.range 3, ((((e' + 1 : ℕ) : ℝ) + 2) ^ 2 / ((p ^ (e' + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj3 := Finset.mem_range.mp hj
              have hsc : scsShiftCoeff (p ^ (e' + 1)) (p ^ j) = scsShiftLocal (e' + 1) j := by
                unfold scsShiftCoeff
                rw [hrad, if_pos (Nat.pow_dvd_pow p (by omega)), hpf, Finset.prod_singleton,
                  hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same]
              rw [hsc]
              have hnum : |scsShiftLocal (e' + 1) j| ≤ (((e' + 1 : ℕ) : ℝ) + 2) ^ 2 := by
                have he_nn : (0 : ℝ) ≤ (e' : ℝ) := Nat.cast_nonneg _
                interval_cases j <;> simp only [scsShiftLocal]
                · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
                · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
                · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
              have hden_pos : (0 : ℝ) < ((p ^ (e' + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos _) _
              have hden : ((p ^ (e' + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p ^ (e' + 1) * p ^ j : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos hp.pos j)) (by norm_num)
              exact div_le_div₀ (by positivity) hnum hden_pos hden
          _ = 3 * (((e' + 1 : ℕ) : ℝ) + 2) ^ 2 / ((p ^ (e' + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    unfold scsApErrWeight; rw [if_neg (pow_pos hp.pos v).ne', hgcd]; dsimp only
    by_cases hva : v ≤ a
    · have hm : m = v := min_eq_right hva
      rw [hm, Nat.div_self (pow_pos hp.pos v), Nat.totient_one, Nat.divisors_one, Finset.sum_singleton,
        ArithmeticFunction.moebius_apply_one]
      simp only [Nat.cast_one, div_one, Int.cast_one, abs_one, one_mul, mul_one]
      have h1 := hinner_e v
      have hpv_pos : (0 : ℝ) < ((p ^ v : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos v
      have hrat : (3 * ((v : ℝ) + 2) ^ 2 / ((p ^ v : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * ((p ^ v : ℕ) : ℝ) /
          ((p ^ v : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = 3 * ((v : ℝ) + 2) ^ 2 := by
        have h13 : ((p ^ v : ℕ) : ℝ) / ((p ^ v : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / ((p ^ v : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
          rw [div_div, ← Real.rpow_add hpv_pos, show ((1 : ℝ) / 3 + (2 : ℝ) / 3) = 1 by norm_num,
            Real.rpow_one, div_self hpv_pos.ne']
        calc (3 * ((v : ℝ) + 2) ^ 2 / ((p ^ v : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * ((p ^ v : ℕ) : ℝ) /
              ((p ^ v : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
            = 3 * ((v : ℝ) + 2) ^ 2 * (((p ^ v : ℕ) : ℝ) / ((p ^ v : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / ((p ^ v : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by ring
          _ = 3 * ((v : ℝ) + 2) ^ 2 := by rw [h13, mul_one]
      calc _ ≤ (3 * ((v : ℝ) + 2) ^ 2 / ((p ^ v : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * ((p ^ v : ℕ) : ℝ) /
              ((p ^ v : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpv_pos.le) (by positivity)
        _ = 3 * ((v : ℝ) + 2) ^ 2 := hrat
        _ ≤ 24 * ((v : ℝ) + 3) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) v]
    · have hav : a < v := by omega
      have hm : m = a := min_eq_left hav.le
      rw [hm]
      have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos a
      have hpva_pos : (0 : ℝ) < ((p ^ (v - a) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos (v - a)
      have hdiv : p ^ v / p ^ a = p ^ (v - a) := by
        rw [← Nat.pow_sub_mul_pow p hav.le, Nat.mul_div_cancel _ (pow_pos hp.pos a)]
      rw [hdiv, Nat.totient_prime_pow hp (by omega : 0 < v - a), Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      set S := ∑ i ∈ Finset.range (v - a + 1),
          |((ArithmeticFunction.moebius (p ^ i) : ℤ) : ℝ)| *
            ∑ j ∈ (scsRadSq (p ^ a * p ^ i)).divisors, |scsShiftCoeff (p ^ a * p ^ i) j| / ((p ^ a * p ^ i * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      have hS_nn : 0 ≤ S :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      have hsum_le : S ≤ 6 * ((v : ℝ) + 3) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
        dsimp only [S]
        have hsplit : Finset.range (v - a + 1) = insert 0 (insert 1 ((Finset.range (v - a + 1)).filter (fun i => 2 ≤ i))) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : (∑ i ∈ (Finset.range (v - a + 1)).filter (fun i => 2 ≤ i),
            |((ArithmeticFunction.moebius (p ^ i) : ℤ) : ℝ)| *
              ∑ j ∈ (scsRadSq (p ^ a * p ^ i)).divisors, |scsShiftCoeff (p ^ a * p ^ i) j| / ((p ^ a * p ^ i * j : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi2 := (Finset.mem_filter.mp hi).2
            have hnsq : ¬ Squarefree (p ^ i) := fun hsf => hp.not_isUnit (hsf p (by rw [← sq]; exact Nat.pow_dvd_pow p hi2))
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        rw [hrest, add_zero]
        simp only [pow_zero, mul_one, pow_one, ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime hp, Int.cast_one, Int.cast_neg, abs_one, abs_neg, one_mul, ← pow_succ]
        have h0 := hinner_e a
        have h1 := hinner_e (a + 1)
        have hpa1 : ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p ^ (a + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ a)) (by norm_num)
        have ha_le : (a : ℝ) + 3 ≤ (v : ℝ) + 3 := by have : a ≤ v := hav.le; exact_mod_cast Nat.add_le_add_right this 3
        have hb0 : 3 * ((a : ℝ) + 2) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
            3 * ((v : ℝ) + 3) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
          gcongr; linarith only [ha_le]
        have hb1 : 3 * (((a + 1 : ℕ) : ℝ) + 2) ^ 2 / ((p ^ (a + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
            3 * ((v : ℝ) + 3) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hpa1
          push_cast; have : (a : ℝ) + 1 + 2 = (a : ℝ) + 3 := by ring
          rw [this]; gcongr
        exact (add_le_add (h0.trans hb0) (h1.trans hb1)).trans_eq (by ring)
      have hphi_ge : ((p ^ (v - a) : ℕ) : ℝ) / 2 ≤ ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hpva : (p : ℝ) ^ (v - a) = (p : ℝ) ^ (v - a - 1) * (p : ℝ) := by rw [← pow_succ]; congr 1; omega
        rw [hpva]
        have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith only [hp_ge2]
        nlinarith only [hpm1, pow_nonneg hp_pos.le (v - a - 1)]
      have hphi_pos : (0 : ℝ) < ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hphi_ge
      have hrat_le : ((p ^ v : ℕ) : ℝ) / ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ) ≤ 2 * ((p ^ a : ℕ) : ℝ) := by
        rw [div_le_iff₀ hphi_pos]
        have hpv_eq : ((p ^ v : ℕ) : ℝ) = ((p ^ a : ℕ) : ℝ) * ((p ^ (v - a) : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hav.le]
        rw [hpv_eq]; nlinarith only [hphi_ge, show (0 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) by positivity]
      have hpa_split : ((p ^ a : ℕ) : ℝ) = ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hpa_pos]; norm_num
      calc (1 / ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ) * S) * ((p ^ v : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
          = (((p ^ v : ℕ) : ℝ) / ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ)) * S / ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by ring
        _ ≤ (2 * ((p ^ a : ℕ) : ℝ)) * (6 * ((v : ℝ) + 3) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) /
              ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
            div_le_div_of_nonneg_right (mul_le_mul hrat_le hsum_le hS_nn (by positivity)) (by positivity)
        _ = 12 * ((v : ℝ) + 3) ^ 2 := by
            have h13 : ((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
              rw [div_div, ← Real.rpow_add hpa_pos, show ((1 : ℝ) / 3 + (2 : ℝ) / 3) = 1 by norm_num,
                Real.rpow_one, div_self hpa_pos.ne']
            calc (2 * ((p ^ a : ℕ) : ℝ)) * (6 * ((v : ℝ) + 3) ^ 2 / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) /
                  ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
                = 12 * ((v : ℝ) + 3) ^ 2 * (((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / ((p ^ a : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by ring
              _ = 12 * ((v : ℝ) + 3) ^ 2 := by rw [h13, mul_one]
        _ ≤ 24 * ((v : ℝ) + 3) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) v]
  -- Now bound `∏_{p ∣ q} (24 * (v_p(q) + 3)^2) ≤ C_ew * q^δ` using the exact same `α = δ log 2 / 4` trick!
  set δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  set α : ℝ := δ₀ * Real.log 2 / 4
  have hα_pos : 0 < α := div_pos (mul_pos hδ₀_pos (Real.log_pos one_lt_two)) (by norm_num)
  have hv3_bd : ∀ (p v : ℕ), p.Prime → 1 ≤ v →
      24 * ((v : ℝ) + 3) ^ 2 ≤ (24 * (4 / α) ^ 2) * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := fun p v hp hv => by
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have h1 : (v : ℝ) + 3 ≤ (4 / α) * Real.exp (α * (v : ℝ)) := by
      have hexp : α * (v : ℝ) ≤ Real.exp (α * (v : ℝ)) := by linarith only [Real.add_one_le_exp (α * (v : ℝ))]
      calc (v : ℝ) + 3 ≤ 4 * (v : ℝ) := by linarith only [hv1]
        _ = (4 / α) * (α * (v : ℝ)) := by field_simp [hα_pos.ne']
        _ ≤ (4 / α) * Real.exp (α * (v : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have h2 : (Real.exp (α * (v : ℝ))) ^ 2 ≤ ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := by
      rw [← Real.exp_nat_mul]
      have hexp_eq : Real.exp ((2 : ℕ) * (α * (v : ℝ))) = ((2 : ℝ) ^ v) ^ (δ₀ / 2) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v), Real.log_pow]
        congr 1; dsimp only [α]; push_cast; ring
      rw [hexp_eq, Nat.cast_pow]
      exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) v) (by positivity)
    calc 24 * ((v : ℝ) + 3) ^ 2 ≤ 24 * ((4 / α) * Real.exp (α * (v : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by norm_num)
      _ = 24 * (4 / α) ^ 2 * (Real.exp (α * (v : ℝ))) ^ 2 := by ring
      _ ≤ 24 * (4 / α) ^ 2 * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  set K : ℝ := 24 * (4 / α) ^ 2 + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith only [show (0 : ℝ) ≤ 24 * (4 / α) ^ 2 by positivity]
  set P₀ : ℕ := max 2 ⌈K ^ (2 / δ₀)⌉₊
  refine ⟨K ^ P₀, by positivity, fun q h hq hh => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Factor `scsApErrWeight q h * q / (gcd h q)^(1/3)` over `q.primeFactors`!
  have hfac : scsApErrWeight q h * (q : ℝ) / ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) =
      ∏ p ∈ q.primeFactors,
        scsApErrWeight (p ^ q.factorization p) h * ((p ^ q.factorization p : ℕ) : ℝ) /
          ((Nat.gcd h (p ^ q.factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    suffices hgen : ∀ (n q : ℕ), q.primeFactors.card = n → 1 ≤ q →
        scsApErrWeight q h * (q : ℝ) / ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) =
        ∏ p ∈ q.primeFactors,
          scsApErrWeight (p ^ q.factorization p) h * ((p ^ q.factorization p : ℕ) : ℝ) /
            ((Nat.gcd h (p ^ q.factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) from
      hgen q.primeFactors.card q rfl hq
    intro n
    induction n with
    | zero =>
      intro q hcard hq1
      have hq_eq : q = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hne
        have := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩⟩; omega
      subst hq_eq
      simp [scsApErrWeight, scsRadSq, scsShiftCoeff]
    | succ n ih =>
      intro q hcard hq1
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < q.primeFactors.card)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      set v := q.factorization p
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp_mem))
      set q' := ordCompl[p] q
      have hq_eq : p ^ v * q' = q := Nat.ordProj_mul_ordCompl_eq_self q p
      have hq'1 : 1 ≤ q' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
      have hcop : (p ^ v).Coprime q' := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left v
      have hpf : q.primeFactors = insert p q'.primeFactors := by
        rw [← hq_eq, Nat.primeFactors_mul (pow_pos hp.pos v).ne' (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]; ext r; simp
      have hp_notin : p ∉ q'.primeFactors := fun h' => Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors h')
      have hcard' : q'.primeFactors.card = n := by rw [hpf, Finset.card_insert_of_notMem hp_notin] at hcard; omega
      rw [← hq_eq, hmult h (p ^ v) q' hh (pow_pos hp.pos v) hq'1 hcop, Nat.Coprime.gcd_mul h hcop,
        Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hrew : (scsApErrWeight (p ^ v) h * scsApErrWeight q' h) * (((p ^ v : ℕ) : ℝ) * (q' : ℝ)) /
          (((Nat.gcd h (p ^ v) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((Nat.gcd h q' : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) =
          (scsApErrWeight (p ^ v) h * ((p ^ v : ℕ) : ℝ) / ((Nat.gcd h (p ^ v) : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) *
          (scsApErrWeight q' h * (q' : ℝ) / ((Nat.gcd h q' : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      rw [hrew, ih q' hcard' hq'1, hq_eq, hpf, Finset.prod_insert hp_notin]
      congr 1; refine Finset.prod_congr rfl fun r hr => ?_
      have hrp : r ≠ p := fun heq => hp_notin (heq ▸ hr)
      have hfr : q.factorization r = q'.factorization r := by
        rw [← hq_eq, Nat.factorization_mul (pow_pos hp.pos v).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
      rw [hfr]
  have hprod_le : (∏ p ∈ q.primeFactors,
      scsApErrWeight (p ^ q.factorization p) h * ((p ^ q.factorization p : ℕ) : ℝ) /
        ((Nat.gcd h (p ^ q.factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ≤ K ^ P₀ * (q : ℝ) ^ δ := by
    have hpt : ∀ p ∈ q.primeFactors,
        scsApErrWeight (p ^ q.factorization p) h * ((p ^ q.factorization p : ℕ) : ℝ) /
          ((Nat.gcd h (p ^ q.factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
          (if p < P₀ then K else 1) * ((p ^ q.factorization p : ℕ) : ℝ) ^ δ₀ := fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      set v := q.factorization p
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
      have h1 := (hpp_bd h p v hh hp_pr hv1).trans (hv3_bd p v hp_pr hv1)
      have hsplit : ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) = ((p ^ v : ℕ) : ℝ) ^ δ₀ := by
        rw [← Real.rpow_add (by exact_mod_cast pow_pos hp_pr.pos v)]; congr 1; ring
      by_cases hlt : p < P₀
      · rw [if_pos hlt]
        have hge1 : (1 : ℝ) ≤ ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := Real.one_le_rpow (by exact_mod_cast pow_pos hp_pr.pos v) (by positivity)
        calc _ ≤ K * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity))
          _ ≤ K * (((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hge1) (by linarith only [hK1])
          _ = K * ((p ^ v : ℕ) : ℝ) ^ δ₀ := by rw [hsplit]
      · rw [if_neg hlt, one_mul]
        have hp_ge : K ^ (2 / δ₀) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans (by omega : P₀ ≤ p))
        have hK_le_p : K ≤ ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := by
          have h1' : K = (K ^ (2 / δ₀)) ^ (δ₀ / 2) := by
            rw [← Real.rpow_mul (by linarith only [hK1])]; field_simp [hδ₀_pos.ne']; norm_num
          rw [h1']
          exact Real.rpow_le_rpow (by positivity) (hp_ge.trans (by exact_mod_cast Nat.le_self_pow (by omega : v ≠ 0) p)) (by positivity)
        calc _ ≤ K * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity))
          _ ≤ ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ v : ℕ) : ℝ) ^ (δ₀ / 2) := mul_le_mul_of_nonneg_right hK_le_p (by positivity)
          _ = ((p ^ v : ℕ) : ℝ) ^ δ₀ := hsplit
    calc _ ≤ ∏ p ∈ q.primeFactors, ((if p < P₀ then K else 1) * ((p ^ q.factorization p : ℕ) : ℝ) ^ δ₀) :=
          real_prod_le_prod _ (fun p _ => by
            refine div_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (by positivity)
            unfold scsApErrWeight; split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => by positivity))) hpt
      _ = (∏ p ∈ q.primeFactors, if p < P₀ then K else 1) *
          (∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) ^ δ₀) := Finset.prod_mul_distrib
      _ ≤ K ^ P₀ * (q : ℝ) ^ δ := by
          have hleft : (∏ p ∈ q.primeFactors, if p < P₀ then K else 1) ≤ K ^ P₀ := by
            rw [← Finset.prod_filter, Finset.prod_const]
            exact pow_le_pow_right₀ hK1 ((Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range P₀))
          have hright : (∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) ^ δ₀) ≤ (q : ℝ) ^ δ := by
            rw [← real_finset_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _), ← Nat.cast_prod]
            have hprod_q : (∏ p ∈ q.primeFactors, p ^ q.factorization p) = q :=
              Nat.prod_factorization_pow_eq_self (by omega : q ≠ 0)
            rw [hprod_q]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (min_le_left δ 1)
          exact mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  rw [← hfac] at hprod_le
  have h1 := (div_le_iff₀ (by exact_mod_cast Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left q hh)) _)).mp hprod_le
  have h2 := (le_div_iff₀ hq_pos).mpr (by linarith only [h1] : scsApErrWeight q h * (q : ℝ) ≤ K ^ P₀ * (q : ℝ) ^ δ * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
  refine h2.trans_eq ?_
  rw [Real.rpow_sub hq_pos, Real.rpow_one]; ring

/-! ### 3. Elementary finite log-sums `∑_{m=1}^N (log m)^k` (`k = 1, 2`) -/

/-- `|∑_{m=1}^N log m - N * (log N - 1)| ≤ 2 * (1 + log N)` for all `N ≥ 1`. -/
theorem sum_log_asymp {N : ℕ} (hN : 1 ≤ N) :
    |(∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)) - (N : ℝ) * (Real.log (N : ℝ) - 1)| ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  -- Elementary integral sandwich: for each `m ≥ 1`, `log m ≤ ∫_m^{m+1} log t dt ≤ log(m+1)`!
  have hint_m : ∀ m : ℕ, 1 ≤ m →
      Real.log (m : ℝ) ≤ ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) - (m : ℝ) * (Real.log (m : ℝ) - 1) ∧
      ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) - (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ Real.log ((m : ℝ) + 1) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlog_ub : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      calc Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    have hlog_lb : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      have h1 : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hm_pos.ne' (by positivity)] at h1
      rw [Real.log_div (by positivity) hm_pos.ne']
      have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
      linarith only [h1, h2]
    rw [Real.log_div (by positivity) hm_pos.ne'] at hlog_ub hlog_lb
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hlog_lb
    have h2 := (le_div_iff₀ hm_pos).mp hlog_ub
    constructor <;> nlinarith only [h1, h2]
  have htel : (∑ m ∈ Finset.Icc 1 N, (((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) - (m : ℝ) * (Real.log (m : ℝ) - 1))) =
      ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - 1) + 1 := by
    have hshift : (∑ m ∈ Finset.Icc 1 N, (((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) - (m : ℝ) * (Real.log (m : ℝ) - 1))) =
        ∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 1) - 1) -
          ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - 1)) := by
      refine Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by have hm1 := (Finset.mem_Icc.mp hm).1; have h1 : m - 1 + 1 = m := (by omega); rw [h1])
    rw [hshift]
    have ht := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - 1)) N
    have hcongr : (∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 1) - 1) -
        ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - 1))) =
        ∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 1) - 1) -
          ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - 1)) :=
      Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [hcongr, ht]; simp
  have hlow : (∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)) ≤ ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - 1) + 1 :=
    (Finset.sum_le_sum fun m hm => (hint_m m (Finset.mem_Icc.mp hm).1).1).trans_eq htel
  have hup : ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - 1) + 1 ≤ (∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)) + Real.log ((N : ℝ) + 1) := by
    have h1 := htel.symm.trans_le (Finset.sum_le_sum fun m hm => (hint_m m (Finset.mem_Icc.mp hm).1).2)
    have hsh : (∑ m ∈ Finset.Icc 1 N, Real.log ((m : ℝ) + 1)) = (∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)) + Real.log ((N : ℝ) + 1) := by
      have hsub : (∑ m ∈ Finset.Icc 1 N, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))) = Real.log ((N : ℝ) + 1) := by
        have hbi : (∑ m ∈ Finset.Icc 1 N, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))) =
            ∑ k ∈ Finset.range N, (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1)) := by
          refine Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h => by have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun m hm => by have hm1 := (Finset.mem_Icc.mp hm).1; have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
                            rw [this, Nat.cast_add, Nat.cast_one, this])
        rw [hbi, Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) N]; simp
      rw [Finset.sum_sub_distrib] at hsub; linarith only [hsub]
    linarith only [h1, hsh]
  have hN_step := hint_m N hN
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log (N : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / (N : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hN1]
    linarith only [this, hdiv]
  rw [abs_le]; constructor <;> linarith only [hlow, hup, hN_step.1, hN_step.2, hlogN1, hLN]

/-- `|∑_{m=1}^N (log m)^2 - N * ((log N)^2 - 2 * log N + 2)| ≤ 6 * (1 + log N)^2` for all `N ≥ 1`. -/
theorem sum_log_sq_asymp {N : ℕ} (hN : 1 ≤ N) :
    |(∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ)) ^ 2) - (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 - 2 * Real.log (N : ℝ) + 2)| ≤
      6 * (1 + Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  let F (t : ℝ) : ℝ := t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F ((Real.log t) ^ 2) t := fun t ht => by
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h1 : HasDerivAt (fun s => (Real.log s) ^ 2 - 2 * Real.log s + 2)
        (2 * Real.log t * t⁻¹ - 2 * t⁻¹) t := by
      have ha : HasDerivAt (fun s => (Real.log s) ^ 2) (2 * (Real.log t) ^ (2 - 1) * t⁻¹) t := hlog.pow 2
      simp only [Nat.reduceSub, pow_one] at ha
      have hb : HasDerivAt (fun s => 2 * Real.log s) (2 * t⁻¹) t := hlog.const_mul 2
      simpa using (ha.sub hb).add_const (2 : ℝ)
    have h2 : HasDerivAt (fun s => s * ((Real.log s) ^ 2 - 2 * Real.log s + 2))
        (1 * ((Real.log t) ^ 2 - 2 * Real.log t + 2) + t * (2 * Real.log t * t⁻¹ - 2 * t⁻¹)) t :=
      (hasDerivAt_id t).mul h1
    refine h2.congr_deriv ?_
    field_simp [ht.ne']; ring
  -- Integral sandwich on `[m, m + 1]`: `(log m)^2 ≤ F(m + 1) - F(m) ≤ (log(m + 1))^2`!
  have hint_m : ∀ m : ℕ, 1 ≤ m →
      (Real.log (m : ℝ)) ^ 2 ≤ F ((m : ℝ) + 1) - F (m : ℝ) ∧
      F ((m : ℝ) + 1) - F (m : ℝ) ≤ (Real.log ((m : ℝ) + 1)) ^ 2 := fun m hm => by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hftc : (∫ t in (m : ℝ)..((m : ℝ) + 1), (Real.log t) ^ 2) = F ((m : ℝ) + 1) - F (m : ℝ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF_deriv t ?_) ?_
      · rw [Set.uIcc_of_le (by linarith)] at ht; linarith only [ht.1, hm1]
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact ((Real.continuousOn_log.mono fun t ht => by linarith only [ht.1, hm1] |> ne_of_gt).pow 2)
    rw [← hftc]
    have hcont : ContinuousOn (fun t => (Real.log t) ^ 2) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
      (Real.continuousOn_log.mono fun t ht => by linarith only [ht.1, hm1] |> ne_of_gt).pow 2
    constructor
    · have h1 := intervalIntegral.integral_mono_on (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable_of_Icc (by linarith))
        (fun t ht => pow_le_pow_left₀ (Real.log_nonneg hm1) (Real.log_le_log (by linarith only [hm1]) ht.1) 2)
      simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at h1
      exact h1
    · have h2 := intervalIntegral.integral_mono_on (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
        (hcont.intervalIntegrable_of_Icc (by linarith)) (intervalIntegrable_const (μ := volume))
        (fun t ht => pow_le_pow_left₀ (Real.log_nonneg (hm1.trans ht.1))
          (Real.log_le_log (by linarith only [ht.1, hm1]) ht.2) 2)
      simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at h2
      exact h2
  have htel : (∑ m ∈ Finset.Icc 1 N, (F ((m : ℝ) + 1) - F (m : ℝ))) = F ((N : ℝ) + 1) - 2 := by
    have hbi : (∑ m ∈ Finset.Icc 1 N, (F ((m : ℝ) + 1) - F (m : ℝ))) =
        ∑ k ∈ Finset.range N, (F (((k + 1 : ℕ) : ℝ) + 1) - F ((k : ℝ) + 1)) := by
      refine Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by have hm1 := (Finset.mem_Icc.mp hm).1; have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
                        rw [this, Nat.cast_add, Nat.cast_one, this])
    rw [hbi, Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) + 1)) N]
    simp [F]
  have hlow : (∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ)) ^ 2) ≤ F ((N : ℝ) + 1) - 2 :=
    (Finset.sum_le_sum fun m hm => (hint_m m (Finset.mem_Icc.mp hm).1).1).trans_eq htel
  have hup : F ((N : ℝ) + 1) - 2 ≤ (∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ)) ^ 2) + (Real.log ((N : ℝ) + 1)) ^ 2 := by
    have h1 := htel.symm.trans_le (Finset.sum_le_sum fun m hm => (hint_m m (Finset.mem_Icc.mp hm).1).2)
    have hsh : (∑ m ∈ Finset.Icc 1 N, (Real.log ((m : ℝ) + 1)) ^ 2) =
        (∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ)) ^ 2) + (Real.log ((N : ℝ) + 1)) ^ 2 := by
      have hsub : (∑ m ∈ Finset.Icc 1 N, ((Real.log ((m : ℝ) + 1)) ^ 2 - (Real.log (m : ℝ)) ^ 2)) = (Real.log ((N : ℝ) + 1)) ^ 2 := by
        have hbi : (∑ m ∈ Finset.Icc 1 N, ((Real.log ((m : ℝ) + 1)) ^ 2 - (Real.log (m : ℝ)) ^ 2)) =
            ∑ k ∈ Finset.range N, ((Real.log (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 - (Real.log ((k : ℝ) + 1)) ^ 2) := by
          refine Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h => by have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun m hm => by have hm1 := (Finset.mem_Icc.mp hm).1; have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
                            rw [this, Nat.cast_add, Nat.cast_one, this])
        rw [hbi, Finset.sum_range_sub (fun k : ℕ => (Real.log ((k : ℝ) + 1)) ^ 2) N]; simp
      rw [Finset.sum_sub_distrib] at hsub; linarith only [hsub]
    linarith only [h1, hsh]
  have hN_step := hint_m N hN
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log (N : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / (N : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hN1]
    linarith only [this, hdiv]
  have hsqN1 : (Real.log ((N : ℝ) + 1)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hN1])) (by linarith only [hlogN1]) 2
  have hsqN : (Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hLN]
  change |(∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ)) ^ 2) - F (N : ℝ)| ≤ 6 * (1 + Real.log (N : ℝ)) ^ 2
  rw [abs_le]; constructor <;> nlinarith only [hlow, hup, hN_step.1, hN_step.2, hsqN1, hsqN, hLN]


end Bfi47Scs
