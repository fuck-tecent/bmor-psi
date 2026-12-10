import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore1

noncomputable section
namespace Bmor10797aCore.Long
open Finset Bmor10797aCore.LogSplit Bmor10797aCore.WheelCert
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def divs (W B x : ℕ) : Finset ℕ := (Icc 1 (x / B)).filter (·.Coprime W)

def mults (W q B x d a : ℕ) : Finset ℕ :=
  (Ioc B (x / d)).filter (fun m => m.Coprime W ∧ (d * m) % q = a % q)

def mainTerm (B x d : ℕ) : ℝ :=
  ((x : ℝ) / d) * (Real.log x - 1) - (B : ℝ) * (Real.log (d * B) - 1)

theorem long_sum_eq (W q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) =
      ∑ d ∈ divs W B x, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ) := by
  classical
  have term_eq (n : ℕ) :
      (long W B n : ℝ) =
        ∑ p ∈ n.divisorsAntidiagonal,
          (if p.1.Coprime W then (ArithmeticFunction.moebius p.1 : ℝ) else 0) *
          (if B < p.2 ∧ p.2.Coprime W then Real.log (p.1 * p.2 : ℕ) else 0) := by
    unfold long D
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply, sum_mul]
    apply sum_congr rfl
    rintro ⟨d, m⟩ hdm
    have hdm' := Nat.mem_divisorsAntidiagonal.mp hdm
    dsimp only
    unfold largeFactors
    rw [sub_apply]
    by_cases hm0 : m = 0
    · exfalso; exact hdm'.2 (by rw [hdm'.1.symm, hm0, mul_zero])
    by_cases hmB : m ≤ B
    · have hnotlt : ¬ B < m := not_lt.mpr hmB
      by_cases hdW : d.Coprime W <;> by_cases hmW : m.Coprime W <;>
        simp [rough, shortFactors, hm0, hdW, hmW, hmB, hnotlt, ← hdm'.1,
          ArithmeticFunction.log_apply, ArithmeticFunction.zeta_apply]
    · have hlt : B < m := not_le.mp hmB
      by_cases hdW : d.Coprime W <;> by_cases hmW : m.Coprime W <;>
        simp [rough, shortFactors, hm0, hdW, hmW, hmB, hlt, ← hdm'.1,
          ArithmeticFunction.log_apply, ArithmeticFunction.zeta_apply]
  simp_rw [term_eq]
  rw [sum_filter]
  have hswap : (∑ n ∈ range (x + 1), if n % q = a % q then
      ∑ p ∈ n.divisorsAntidiagonal,
        (if p.1.Coprime W then (ArithmeticFunction.moebius p.1 : ℝ) else 0) *
        (if B < p.2 ∧ p.2.Coprime W then Real.log (p.1 * p.2 : ℕ) else 0) else 0) =
      ∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d),
        (if (d * m) % q = a % q then
          (if d.Coprime W then (ArithmeticFunction.moebius d : ℝ) else 0) *
          (if m.Coprime W then Real.log (d * m : ℕ) else 0) else 0) := by
    have hpull : (∑ n ∈ range (x + 1), if n % q = a % q then
        ∑ p ∈ n.divisorsAntidiagonal,
          (if p.1.Coprime W then (ArithmeticFunction.moebius p.1 : ℝ) else 0) *
          (if B < p.2 ∧ p.2.Coprime W then Real.log (p.1 * p.2 : ℕ) else 0) else 0) =
        ∑ p ∈ ((range (x + 1)).sigma fun n => n.divisorsAntidiagonal).filter (fun s => B < s.2.2),
          if p.1 % q = a % q then
            (if p.2.1.Coprime W then (ArithmeticFunction.moebius p.2.1 : ℝ) else 0) *
            (if p.2.2.Coprime W then Real.log (p.2.1 * p.2.2 : ℕ) else 0) else 0 := by
      rw [sum_filter, sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n % q = a % q
      · rw [ite_eq_left hn]
        refine sum_congr rfl fun p _ => ?_
        by_cases hb : B < p.2 <;> simp [hn, hb]
      · simp [hn]
    rw [hpull]
    rw [show (∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d),
        if (d * m) % q = a % q then
          (if d.Coprime W then (ArithmeticFunction.moebius d : ℝ) else 0) *
          (if m.Coprime W then Real.log (d * m : ℕ) else 0)
        else 0) =
      ∑ p ∈ (Icc 1 (x / B)).sigma (fun d => Ioc B (x / d)),
        if (p.1 * p.2) % q = a % q then
          (if p.1.Coprime W then (ArithmeticFunction.moebius p.1 : ℝ) else 0) *
          (if p.2.Coprime W then Real.log (p.1 * p.2 : ℕ) else 0)
        else 0 by rw [sum_sigma]]
    refine sum_nbij' (fun ⟨_, p⟩ => ⟨p.1, p.2⟩) (fun ⟨d, m⟩ => ⟨d * m, (d, m)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, ⟨d, m⟩⟩ hs
      simp only [mem_filter, mem_sigma, mem_range, Nat.mem_divisorsAntidiagonal] at hs
      rcases hs with ⟨⟨hn, hdm, hn0⟩, hBm⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hdm, h, zero_mul])
      have hdB : d * B ≤ x := by
        have : d * B ≤ d * m := Nat.mul_le_mul_left d hBm.le
        omega
      have hd_mem : d ∈ Icc 1 (x / B) := mem_Icc.mpr ⟨hdpos, (Nat.le_div_iff_mul_le hB).mpr hdB⟩
      have hm_le : m ≤ x / d := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [Nat.mul_comm, hdm]; omega)
      exact mem_sigma.mpr ⟨hd_mem, mem_Ioc.mpr ⟨hBm, hm_le⟩⟩
    · rintro ⟨d, m⟩ hs
      simp only [mem_sigma, mem_Icc, mem_Ioc] at hs
      rcases hs with ⟨⟨hd1, hdB⟩, ⟨hBm, hm_le⟩⟩
      have hdpos : 0 < d := hd1
      have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le B) hBm
      have hdm : d * m ≤ x := by
        have := (Nat.le_div_iff_mul_le hdpos).mp hm_le
        linarith only [this]
      exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdm),
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero hdpos.ne' hmpos.ne'⟩⟩, hBm⟩
    · rintro ⟨n, ⟨d, m⟩⟩ hs
      simp only [mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hs
      ext <;> simp [hs.1.2.1]
    · rintro ⟨d, m⟩ _
      rfl
    · rintro ⟨n, ⟨d, m⟩⟩ hs
      simp only [mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hs
      simp [hs.1.2.1]
  rw [hswap]
  unfold divs mults
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hdW : d.Coprime W
  · simp_rw [ite_eq_left hdW]
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hmW : m.Coprime W <;> by_cases hmod : (d * m) % q = a % q <;> simp [hmW, hmod]
  · simp_rw [ite_eq_right hdW]
    simp

end Bmor10797aCore.Long
end
noncomputable section
namespace Bmor10797aCore.SharpLong
open Finset Bmor10797aCore.LogSplit Bmor10797aCore.LogShort Bmor10797aCore.WheelCert
open Bmor10797aCore.Density Bmor10797aCore.Long
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def AtEndpoint (q w : ℕ) (ρ b e : ℝ) : Prop :=
  ∀ a < q, a.Coprime q → |(count q w a b : ℝ) - ρ * b| ≤ e

private def CoprimeInv (q d : ℕ) : Prop :=
  ∀ a : Fin q, a.val.Coprime q → ∃ r : Fin q, r.val.Coprime q ∧ (d * r.val) % q = a.val

private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : CoprimeInv q d := by
  have : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  change (d * (u : ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  rw [eu, ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Bmor10797aCore.LogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [mem_filter, mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Bmor10797aCore.LogAbel.count indicator count points
  rw [Finset.sum_boole, sets]

theorem weight {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (hb : 1 ≤ b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 3 * Real.log (u / b) ≤ L + Real.log u) :
    |(∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hmu := Real.log_le_log hb0 hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := Bmor10797aCore.LogAbel.weighted (indicator q w a) hb0 hu lu (ρ := ρ) (E := E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp (ep a ha hc)
  have budget : E * (L + Real.log u + Real.log (u / b)) + E₀ * (L + Real.log b) ≤ D * (L + Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE, mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL, budget],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL, budget]⟩

theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) :
    3 * Real.log (((x : ℝ) / d) / B) ≤ Real.log d + Real.log ((x : ℝ) / d) := by
  have hpow : (x : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := by exact_mod_cast power
  have xr : (0 : ℝ) < x := by exact_mod_cast xp
  have dr : (0 : ℝ) < d := by exact_mod_cast dp
  have br : (0 : ℝ) < B := by exact_mod_cast bp
  have logPow := Real.log_le_log (pow_pos xr 2) hpow
  have ld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow, Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne', Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld, logPow]

theorem row {W q B x d a : ℕ} {ρ E E₀ D : ℝ} (hw : 1 < W) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q W ρ E) (hB : 0 < B)
    (ep : AtEndpoint q W ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) (hd : d ∈ divs W B x) :
    |(∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have bpos : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv (hcW.pow_right 6)
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : (d * m) % q = a ↔ m % q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change (d * m) % q = (d * r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod, Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg bp
  have h := weight (w := W) hw r.isLt hr den ep hE he hD bp bound
    (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := by exact_mod_cast xp
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bpos.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m _
  simp only [Nat.mod_eq_of_lt ha, indicator, congruence m]
  split_ifs with hcond
  · have hm_pos : m ≠ 0 := by
      rintro rfl
      have : W = 1 := by simpa using hcond.1
      omega
    rw [Nat.cast_mul, Real.log_mul dp.ne' (Nat.cast_ne_zero.mpr hm_pos), mul_one]
  · rw [mul_zero]

theorem long_bound {W q B x a : ℕ} {ρ E E₀ D : ℝ} (hw : 1 < W) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q W ρ E) (hB : 0 < B)
    (ep : AtEndpoint q W ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (hx : 1 ≤ x) (power : x ^ 2 ≤ B ^ 3) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) -
        ρ * ∑ d ∈ divs W B x, (ArithmeticFunction.moebius d : ℝ) * mainTerm B x d| ≤
      (((divs W B x).filter (fun d => ArithmeticFunction.moebius d ≠ 0)).card : ℝ) * (D * Real.log x) := by
  rw [long_sum_eq W q B a x hB]
  have hrw : (∑ d ∈ divs W B x, (ArithmeticFunction.moebius d : ℝ) *
      ∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ)) -
      ρ * ∑ d ∈ divs W B x, (ArithmeticFunction.moebius d : ℝ) * mainTerm B x d =
      ∑ d ∈ (divs W B x).filter (fun d => ArithmeticFunction.moebius d ≠ 0),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d) := by
    rw [mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hμ : ArithmeticFunction.moebius d = 0
    · simp [hμ]
    · simp [hμ]; ring
  rw [hrw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  have hd_mem := (mem_filter.mp hd).1
  have habs_mu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
  have hd_row := row hw hq hdiv ha hc den hB ep hE he hD (Nat.zero_lt_one.trans_le hx) power hd_mem
  rw [abs_mul]
  have hrow0 : 0 ≤ |(∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| := abs_nonneg _
  calc |(ArithmeticFunction.moebius d : ℝ)| * |(∑ m ∈ mults W q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d|
      ≤ 1 * (D * Real.log x) := mul_le_mul habs_mu hd_row hrow0 zero_le_one
    _ = D * Real.log x := one_mul _

end Bmor10797aCore.SharpLong
end
noncomputable section
namespace Bmor10797aCore.FastMu
open Bmor10797aCore.LogShort

def muPrimes : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def muStep : List ℕ → ℕ → ℤ → ℤ
  | [], d, sgn => if d = 1 then sgn else -sgn
  | p :: ps, d, sgn =>
      if d % p = 0 then
        if d % (p * p) = 0 then 0 else muStep ps (d / p) (-sgn)
      else muStep ps d sgn

def fastMuWheel (d : ℕ) : ℤ := muStep muPrimes d 1

private theorem muStep_eq :
    ∀ (ps : List ℕ) (d : ℕ) (sgn : ℤ),
      0 < d → d < 9409 →
      (∀ p ∈ ps, p.Prime) → ps.Pairwise (· ≠ ·) →
      (∀ q < 97, q.Prime → q ∉ ps → ¬ q ∣ d) →
      muStep ps d sgn = sgn * (ArithmeticFunction.moebius d : ℤ)
  | [], d, sgn, hd0, hd9, _, _, hno => by
    unfold muStep
    by_cases h1 : d = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have hpr : d.Prime := by
        by_contra hnp
        have hmin := Nat.minFac_prime h1
        have hsq : d.minFac * d.minFac ≤ d := by simpa [sq] using Nat.minFac_sq_le_self hd0 hnp
        have hlt : d.minFac < 97 := by nlinarith
        exact hno d.minFac hlt hmin List.not_mem_nil (Nat.minFac_dvd d)
      rw [ArithmeticFunction.moebius_apply_prime hpr]; ring
  | p :: ps, d, sgn, hd0, hd9, hpr, hnd, hno => by
    unfold muStep
    have hp := hpr p (List.mem_cons_self)
    have hnd' := List.pairwise_cons.mp hnd
    have hps_pr : ∀ r ∈ ps, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem p hr)
    by_cases hdv : d % p = 0
    · have hpd : p ∣ d := Nat.dvd_of_mod_eq_zero hdv
      simp only [hdv, ↓reduceIte]
      by_cases hdv2 : d % (p * p) = 0
      · have hp2d : p * p ∣ d := Nat.dvd_of_mod_eq_zero hdv2
        simp only [hdv2, ↓reduceIte]
        have hnsf : ¬ Squarefree d := fun hsf => hp.ne_one (Nat.isUnit_iff.mp (hsf p hp2d))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]; ring
      · simp only [hdv2, ↓reduceIte]
        have hnp2 : ¬ (p * p) ∣ d := fun h => hdv2 (Nat.mod_eq_zero_of_dvd h)
        let m := d / p
        have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos
        have hm9 : m < 9409 := lt_of_le_of_lt (Nat.div_le_self d p) hd9
        have hm_eq : p * m = d := Nat.mul_div_cancel' hpd
        have hcm : Nat.Coprime p m := by
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          exact hnp2 (hm_eq ▸ mul_dvd_mul_left p hpm)
        have hno' : ∀ q < 97, q.Prime → q ∉ ps → ¬ q ∣ m := by
          intro q hq9 hqp hqps hqm
          by_cases hqp_eq : q = p
          · subst hqp_eq; exact hp.coprime_iff_not_dvd.mp hcm hqm
          · exact hno q hq9 hqp (by simp [hqp_eq, hqps]) (hqm.trans (Nat.div_dvd_of_dvd hpd))
        have hrec := muStep_eq ps m (-sgn) hm0 hm9 hps_pr hnd'.2 hno'
        rw [hrec, ← hm_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcm,
          ArithmeticFunction.moebius_apply_prime hp]
        ring
    · simp only [hdv, ↓reduceIte]
      have hnpd : ¬ p ∣ d := fun h => hdv (Nat.mod_eq_zero_of_dvd h)
      have hno' : ∀ q < 97, q.Prime → q ∉ ps → ¬ q ∣ d := by
        intro q hq9 hqp hqps
        by_cases hqp_eq : q = p
        · subst hqp_eq; exact hnpd
        · exact hno q hq9 hqp (by simp [hqp_eq, hqps])
      exact muStep_eq ps d sgn hd0 hd9 hps_pr hnd'.2 hno'

theorem fastMuWheel_eq {d : ℕ} (hd0 : 0 < d) (hd9 : d < 9409) (hc : d.Coprime wheel) :
    fastMuWheel d = ArithmeticFunction.moebius d := by
  have hpr : ∀ p ∈ muPrimes, p.Prime := by decide +kernel
  have hnd : muPrimes.Pairwise (· ≠ ·) := by decide +kernel
  have hmu_cov : (List.range 97).all (fun q => !decide (37 ≤ q ∧ q.Prime) || decide (q ∈ muPrimes)) = true := by
    decide +kernel
  have hwh_cov : (List.range 37).all (fun q => !decide q.Prime || decide (q ∣ wheel)) = true := by
    decide +kernel
  have hno : ∀ q < 97, q.Prime → q ∉ muPrimes → ¬ q ∣ d := by
    intro q hq9 hqp hnq hqd
    have hq37 : q < 37 := by
      by_contra hge
      have h37 : 37 ≤ q := Nat.le_of_not_lt hge
      have h1 := List.all_eq_true.mp hmu_cov q (List.mem_range.mpr hq9)
      have h2 := (Bool.or_eq_true_iff.mp h1).resolve_left (by simp [h37, hqp])
      exact hnq (of_decide_eq_true h2)
    have hqw : q ∣ wheel := by
      have h1 := List.all_eq_true.mp hwh_cov q (List.mem_range.mpr hq37)
      exact of_decide_eq_true ((Bool.or_eq_true_iff.mp h1).resolve_left (by simp [hqp]))
    exact hqp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hqd hqw))
  simpa [fastMuWheel] using muStep_eq muPrimes d 1 hd0 hd9 hpr hnd hno

end Bmor10797aCore.FastMu
end
noncomputable section
namespace Bmor10797aCore.RegState
open Finset Bmor10797aCore.LogShort Bmor10797aCore.FastMu Bmor10797aCore.Boxes

def F : ℕ := 281474976710656

structure Reg where
  c : ℕ
  m : ℤ
  invLo : ℤ
  invHi : ℤ
  logLo : ℤ
  logHi : ℤ

def Reg.empty : Reg := ⟨0, 0, 0, 0, 0, 0⟩

def Reg.step (_M W d logBinD : ℕ) (r : Reg) : Reg :=
  if d.Coprime W then
    let mu := fastMuWheel d
    if mu = 0 then r
    else if mu = 1 then
      ⟨r.c + 1, r.m + 1,
        r.invLo + (F / d : ℕ), r.invHi + ((F + d - 1) / d : ℕ),
        r.logLo + (if d = 1 then 0 else (logBinD : ℤ)),
        r.logHi + (if d = 1 then 0 else (logBinD : ℤ) + 1)⟩
    else
      ⟨r.c + 1, r.m - 1,
        r.invLo - ((F + d - 1) / d : ℕ), r.invHi - (F / d : ℕ),
        r.logLo - (if d = 1 then 0 else (logBinD : ℤ) + 1),
        r.logHi - (if d = 1 then 0 else (logBinD : ℤ))⟩
  else r

def divsN (W N : ℕ) : Finset ℕ := (Icc 1 N).filter (·.Coprime W)

def Reg.Correct (M W N : ℕ) (r : Reg) : Prop :=
  r.c = ((divsN W N).filter (fun d => ArithmeticFunction.moebius d ≠ 0)).card ∧
  r.m = ∑ d ∈ divsN W N, (ArithmeticFunction.moebius d : ℤ) ∧
  Contains ⟨r.invLo, r.invHi⟩ ((F : ℝ) * ∑ d ∈ divsN W N, (ArithmeticFunction.moebius d : ℝ) / d) ∧
  Contains ⟨r.logLo, r.logHi⟩ ((M : ℝ) * ∑ d ∈ divsN W N, (ArithmeticFunction.moebius d : ℝ) * Real.log d)

theorem Reg.empty_correct (M W : ℕ) : Reg.Correct M W 0 Reg.empty := by
  simp [Reg.Correct, Reg.empty, divsN, Contains]

theorem Reg.step_correct {M W N : ℕ} (hM : 0 < M) (hW : wheel ∣ W) (hN : N + 1 < 9409)
    {r : Reg} (hr : Reg.Correct M W N r) (logBinD : ℕ)
    (hlog : ¬ (N + 1).Coprime W ∨ N + 1 = 1 ∨ logBinD = Bmor10797aCore.Edges.logBin M (N + 1)) :
    Reg.Correct M W (N + 1) (Reg.step M W (N + 1) logBinD r) := by
  let d := N + 1
  have hd0 : 0 < d := Nat.succ_pos N
  have hdivs : divsN W d = (if d.Coprime W then insert d (divsN W N) else divsN W N) := by
    unfold divsN
    by_cases hdw : d.Coprime W
    · rw [ite_eq_left hdw]
      ext k; simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · rintro ⟨⟨hk1, hkd⟩, hkW⟩
        by_cases hkeq : k = d
        · left; exact hkeq
        · right; exact ⟨⟨hk1, by omega⟩, hkW⟩
      · rintro (rfl | ⟨⟨hk1, hkN⟩, hkW⟩)
        · exact ⟨⟨hd0, le_rfl⟩, hdw⟩
        · exact ⟨⟨hk1, by omega⟩, hkW⟩
    · rw [ite_eq_right hdw]
      ext k; simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hk1, hkd⟩, hkW⟩
        refine ⟨⟨hk1, ?_⟩, hkW⟩
        by_contra hgt
        have : k = d := by omega
        exact hdw (this ▸ hkW)
      · rintro ⟨⟨hk1, hkN⟩, hkW⟩; exact ⟨⟨hk1, by omega⟩, hkW⟩
  have hnot : d ∉ divsN W N := by simp only [divsN, mem_filter, mem_Icc, d]; omega
  change Reg.Correct M W d (Reg.step M W d logBinD r)
  unfold Reg.step
  by_cases hdw : d.Coprime W
  · have hdw_wh : d.Coprime wheel := hdw.coprime_dvd_right hW
    have hmu : fastMuWheel d = ArithmeticFunction.moebius d := fastMuWheel_eq hd0 hN hdw_wh
    have hmu_vals : (ArithmeticFunction.moebius d : ℤ) = 0 ∨
        (ArithmeticFunction.moebius d : ℤ) = 1 ∨ (ArithmeticFunction.moebius d : ℤ) = -1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with he | ho
        · right; left; exact he.neg_one_pow
        · right; right; exact ho.neg_one_pow
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; left; rfl
    have inv_bd : ((F / d : ℕ) : ℝ) ≤ (F : ℝ) / d ∧ (F : ℝ) / d ≤ (((F + d - 1) / d : ℕ) : ℝ) := by
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      constructor
      · refine (le_div_iff₀ hdr).mpr ?_
        exact_mod_cast Nat.div_mul_le_self F d
      · refine (div_le_iff₀ hdr).mpr ?_
        have hlt := Nat.lt_div_mul_add hd0 (a := F + d - 1)
        exact_mod_cast (by omega : F ≤ ((F + d - 1) / d) * d)
    have log_bd : Contains ⟨if d = 1 then 0 else (logBinD : ℤ),
        if d = 1 then 0 else (logBinD : ℤ) + 1⟩ ((M : ℝ) * Real.log d) := by
      by_cases hd1 : d = 1
      · simp [hd1, Contains]
      · rcases hlog with hn | h1 | hlb
        · exact False.elim (hn hdw)
        · exact False.elim (hd1 h1)
        · simp only [hd1, ↓reduceIte]
          rw [hlb]
          exact Bmor10797aCore.Boxes.log_ok M hM hd0
    rcases hr with ⟨hc, hm, hinv, hlogR⟩
    unfold Reg.Correct
    simp_rw [hdivs, ite_eq_left hdw]
    rw [hmu]
    rcases hmu_vals with h0 | h1 | hn1
    · simp only [h0, ↓reduceIte]
      have hfil : ((insert d (divsN W N)).filter (fun k => ArithmeticFunction.moebius k ≠ 0)) =
          (divsN W N).filter (fun k => ArithmeticFunction.moebius k ≠ 0) := by
        ext k; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hk, hne⟩
          · exact False.elim (hne h0)
          · exact ⟨hk, hne⟩
        · rintro ⟨hk, hne⟩; exact ⟨Or.inr hk, hne⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc, hfil]
      · rw [sum_insert hnot, h0, zero_add]; exact hm
      · rw [sum_insert hnot, show (ArithmeticFunction.moebius d : ℝ) = 0 by exact_mod_cast h0,
          zero_div, zero_add]; exact hinv
      · rw [sum_insert hnot, show (ArithmeticFunction.moebius d : ℝ) = 0 by exact_mod_cast h0,
          zero_mul, zero_add]; exact hlogR
    · have hne0 : (1 : ℤ) ≠ 0 := by decide
      simp only [h1, hne0, ↓reduceIte]
      have hnot_f : d ∉ (divsN W N).filter (fun k => ArithmeticFunction.moebius k ≠ 0) := by
        simp [divsN, d]
      have hfil : ((insert d (divsN W N)).filter (fun k => ArithmeticFunction.moebius k ≠ 0)) =
          insert d ((divsN W N).filter (fun k => ArithmeticFunction.moebius k ≠ 0)) := by
        ext k; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hk, hne⟩
          · left; rfl
          · right; exact ⟨hk, hne⟩
        · rintro (rfl | ⟨hk, hne⟩)
          · exact ⟨Or.inl rfl, h1 ▸ hne0⟩
          · exact ⟨Or.inr hk, hne⟩
      have hmu_r : (ArithmeticFunction.moebius d : ℝ) = 1 := by exact_mod_cast h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfil, card_insert_of_notMem hnot_f, hc]
      · rw [sum_insert hnot, h1, hm]; ring
      · rw [mul_sum, sum_insert hnot, ← mul_sum, hmu_r, one_div]
        have hd_in : Contains ⟨((F / d : ℕ) : ℤ), (((F + d - 1) / d : ℕ) : ℤ)⟩ ((F : ℝ) * (d : ℝ)⁻¹) := by
          simpa only [Contains, Int.cast_natCast, div_eq_mul_inv] using inv_bd
        have ha := add_ok hinv hd_in
        simpa only [Boxes.add, add_comm] using ha
      · rw [mul_sum, sum_insert hnot, ← mul_sum, hmu_r, one_mul]
        have ha := add_ok hlogR log_bd
        simpa only [Boxes.add, add_comm] using ha
    · have hne0 : (-1 : ℤ) ≠ 0 := by decide
      have hne1 : (-1 : ℤ) ≠ 1 := by decide
      simp only [hn1, hne0, hne1, ↓reduceIte]
      have hnot_f : d ∉ (divsN W N).filter (fun k => ArithmeticFunction.moebius k ≠ 0) := by
        simp [divsN, d]
      have hfil : ((insert d (divsN W N)).filter (fun k => ArithmeticFunction.moebius k ≠ 0)) =
          insert d ((divsN W N).filter (fun k => ArithmeticFunction.moebius k ≠ 0)) := by
        ext k; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hk, hne⟩
          · left; rfl
          · right; exact ⟨hk, hne⟩
        · rintro (rfl | ⟨hk, hne⟩)
          · exact ⟨Or.inl rfl, hn1 ▸ hne0⟩
          · exact ⟨Or.inr hk, hne⟩
      have hmu_r : (ArithmeticFunction.moebius d : ℝ) = -1 := by exact_mod_cast hn1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfil, card_insert_of_notMem hnot_f, hc]
      · rw [sum_insert hnot, hn1, hm]; ring
      · rw [mul_sum, sum_insert hnot, ← mul_sum, hmu_r]
        have hrew : (F : ℝ) * (-1 / (d : ℝ)) + (F : ℝ) * ∑ i ∈ divsN W N, (ArithmeticFunction.moebius i : ℝ) / i =
            ((F : ℝ) * ∑ i ∈ divsN W N, (ArithmeticFunction.moebius i : ℝ) / i) - (F : ℝ) / d := by ring
        rw [hrew]
        have hd_in : Contains ⟨((F / d : ℕ) : ℤ), (((F + d - 1) / d : ℕ) : ℤ)⟩ ((F : ℝ) / d) := by
          simpa only [Contains, Int.cast_natCast] using inv_bd
        have hsub := sub_ok hinv hd_in
        simpa only [sub, Boxes.add, neg, sub_eq_add_neg] using hsub
      · rw [mul_sum, sum_insert hnot, ← mul_sum, hmu_r]
        have hrew : (M : ℝ) * (-1 * Real.log (d : ℝ)) + (M : ℝ) * ∑ i ∈ divsN W N, (ArithmeticFunction.moebius i : ℝ) * Real.log i =
            ((M : ℝ) * ∑ i ∈ divsN W N, (ArithmeticFunction.moebius i : ℝ) * Real.log i) - (M : ℝ) * Real.log d := by ring
        rw [hrew]
        have hsub := sub_ok hlogR log_bd
        simpa only [sub, Boxes.add, neg, sub_eq_add_neg] using hsub
  · simp only [hdw, ↓reduceIte]
    unfold Reg.Correct
    rwa [hdivs, ite_eq_right hdw]

end Bmor10797aCore.RegState
end
noncomputable section
namespace Bmor10797aCore.Center
open Bmor10797aCore.LogShort Bmor10797aCore.Long Bmor10797aCore.RegState Bmor10797aCore.Boxes

def den (M wd : ℕ) : ℕ := 420 * M * F * wd

def centerBox (M B bLog wd q x j : ℕ) (r : Reg) : Box :=
  let t1 := times (420 * (phiWheel : ℤ) * x)
    (posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M)) ⟨r.invLo, r.invHi⟩)
  let t2 := times (-420 * (F : ℤ) * phiWheel * B * r.m)
    (sub ⟨bLog, (bLog : ℤ) + 1⟩ (point M))
  let t3 := times (-420 * (F : ℤ) * phiWheel * B) ⟨r.logLo, r.logHi⟩
  let t4 := reciprocal (-((den M wd : ℤ) * x)) q.totient
  Boxes.add (Boxes.add t1 t2) (Boxes.add t3 t4)

def centerVal (W B wd q x : ℕ) : ℝ :=
  ((phiWheel : ℝ) / wd) * (∑ d ∈ divs W B x, (ArithmeticFunction.moebius d : ℝ) * mainTerm B x d) -
    (x : ℝ) / q.totient

theorem centerBox_sound {M W B bLog wd q x j : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hwd : 0 < wd) (hq : 0 < q) (hx3 : 3 ≤ x)
    {r : Reg} (hr : Reg.Correct M W (x / B) r)
    (hj : Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log x))
    (hb : Contains ⟨bLog, (bLog : ℤ) + 1⟩ ((M : ℝ) * Real.log B)) :
    Contains (centerBox M B bLog wd q x j r) ((den M wd : ℝ) * centerVal W B wd q x) := by
  have hx0 : 0 < x := by omega
  have hlogx : 1 ≤ Real.log x := by
    have hexp : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ x by exact_mod_cast hx3]
    exact (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < x)).mpr hexp
  have hx_nonneg : 0 ≤ (M : ℝ) * Real.log x - (M : ℝ) := by
    have : 0 ≤ (M : ℝ) := by positivity
    nlinarith
  have hc1 := times_ok (420 * (phiWheel : ℤ) * x)
    (mul_ok hx_nonneg (sub_ok hj (point_ok M)) hr.2.2.1)
  have hc2 := times_ok (-420 * (F : ℤ) * phiWheel * B * r.m) (sub_ok hb (point_ok M))
  have hc3 := times_ok (-420 * (F : ℤ) * phiWheel * B) hr.2.2.2
  have hc4 := reciprocal_ok (-((den M wd : ℤ) * x)) (Nat.totient_pos.mpr hq)
  have hsum := add_ok (add_ok hc1 hc2) (add_ok hc3 hc4)
  unfold centerBox
  convert hsum using 1
  unfold centerVal mainTerm den
  have hdivs : divs W B x = divsN W (x / B) := rfl
  rw [hr.2.1, hdivs]
  have hwd_ne : (wd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hwd.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hF_ne : (F : ℝ) ≠ 0 := by unfold F; norm_num
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hphi_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hdiv_sum : (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ) *
      (((x : ℝ) / d) * (Real.log x - 1) - (B : ℝ) * (Real.log (d * B) - 1))) =
      (x : ℝ) * (Real.log x - 1) * (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ) / d) -
      (B : ℝ) * (Real.log B - 1) * (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ)) -
      (B : ℝ) * (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
    have hpt : ∀ d ∈ divsN W (x / B),
        (ArithmeticFunction.moebius d : ℝ) *
          (((x : ℝ) / d) * (Real.log x - 1) - (B : ℝ) * (Real.log (d * B) - 1)) =
        (x : ℝ) * (Real.log x - 1) * ((ArithmeticFunction.moebius d : ℝ) / d) -
        (B : ℝ) * (Real.log B - 1) * (ArithmeticFunction.moebius d : ℝ) -
        (B : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
      intro d hd
      have hdpos : (0 : ℝ) < d := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        exact_mod_cast this
      rw [Real.log_mul hdpos.ne' hB_ne]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hdiv_sum]
  push_cast
  field_simp [hwd_ne, hphi_ne]
  ring

end Bmor10797aCore.Center
end
noncomputable section
namespace Bmor10797aCore.IntegerNode
open Finset Bmor10797aCore.LogShort Bmor10797aCore.WheelCert Bmor10797aCore.Density
open Bmor10797aCore.SharpLong Bmor10797aCore.RegState Bmor10797aCore.Center Bmor10797aCore.Boxes

def bias : ℕ := 2 ^ 77

def nodeCheck (M B bLog wd D q xPrev x xNext j : ℕ) (r : Reg) (refLo refHi : ℕ) : Bool :=
  let cb := centerBox M B bLog wd q x j r
  let d := den M wd
  let sLo : ℤ := (refLo : ℤ) - bias
  let sHi : ℤ := (refHi : ℤ) - bias
  let lhsLo : ℤ := (840 * ((j : ℤ) + 2) * q.totient) *
    (sLo * F * wd + cb.lo - 420 * F * wd * (r.c * D * (j + 1)))
  let rhsLo : ℤ := (d : ℤ) * (840 * ((j : ℤ) + 2) * ((xNext : ℤ) - x) - q.totient * M * x)
  let lhsHi : ℤ := (840 * ((j : ℤ) + 1) * q.totient) *
    (sHi * F * wd + cb.hi + 420 * F * wd * ((r.c * D + 11) * (j + 1)))
  let rhsHi : ℤ := (d : ℤ) * (q.totient * M * xPrev - 840 * ((j : ℤ) + 1) * ((x : ℤ) - xPrev))
  decide (rhsLo ≤ lhsLo ∧ lhsHi ≤ rhsHi)

theorem nodeCheck_sound {M W B bLog wd D q a xPrev x xNext j refLo refHi : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hwd : 0 < wd) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (hx3 : 3 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx37 : x < 37 ^ 8) (hpow : x ^ 2 ≤ B ^ 3)
    {E E₀ : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E)
    (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    {r : Reg} (hr : Reg.Correct M W (x / B) r)
    (hj : Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log x))
    (hb : Contains ⟨bLog, (bLog : ℤ) + 1⟩ ((M : ℝ) * Real.log B))
    (hshortLo : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) ≤
      ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n)
    (hshortHi : (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) ≤
      (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M))
    (hok : nodeCheck M B bLog wd D q xPrev x xNext j r refLo refHi = true) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = a % q), ArithmeticFunction.vonMangoldt n;
    -((M : ℝ) * x / (840 * (j + 2))) ≤ (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient ∧
    (ψ - x / q.totient) + ((x : ℝ) - xPrev) / q.totient ≤ (M : ℝ) * xPrev / (840 * (j + 1)) := by
  intro ψ
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hmLo, hmHi⟩ := full_mass_bounds_of_coprime W B q a x hW hWeq hc hB hx1 ht hx37
  have hlong := long_bound hw1 hq hdiv ha hc hden hB ep hE he hD hx1 hpow (x := x)
  conv at hlong => rhs; rw [show Long.divs W B x = divsN W (x / B) from rfl, ← hr.1]
  have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hlog_ub : Real.log x ≤ ((j : ℝ) + 1) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    exact (le_div_iff₀ hM0).mpr (by rw [mul_comm]; exact_mod_cast hj.2)
  have hcenter := centerBox_sound hM hB hwd hq hx3 hr hj hb
  have hlong_abs := abs_le.mp hlong
  have hshort_eq : mass W B q a x =
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) +
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) := by
    unfold mass; rw [Finset.sum_add_distrib]
  have hD0 : 0 ≤ (D : ℝ) := by
    have : 0 ≤ 4 * E + 3 * E₀ := by linarith
    linarith
  have hrc0 : 0 ≤ (r.c : ℝ) := Nat.cast_nonneg _
  have herrL : (r.c : ℝ) * D * Real.log x ≤ (r.c : ℝ) * D * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (mul_nonneg hrc0 hD0)
  have herrL11 : ((r.c : ℝ) * D + 11) * Real.log x ≤ ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (by linarith [mul_nonneg hrc0 hD0])
  have hden_pos : (0 : ℝ) < den M wd := by
    unfold den F; positivity
  have hF_pos : (0 : ℝ) < F := by unfold F; norm_num
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hwd_pos : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hden_eq : (den M wd : ℝ) = 420 * (M : ℝ) * (F : ℝ) * (wd : ℝ) := by
    unfold den; push_cast; ring
  have hψ_lo : ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
      420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd ≤ ψ - x / q.totient := by
    have h1 : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) ≤
        mass W B q a x - x / q.totient := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_lo : (centerBox M B bLog wd q x j r).lo / (den M wd : ℝ) ≤ centerVal W B wd q x :=
        (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.1)
      linarith [hshort_eq, hlong_abs.1, herrL, hcb_lo, hcv]
    have h2 : (((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
        420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd) =
        (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmLo, h1, h2]
  have hψ_hi : ψ - x / q.totient ≤
      ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd := by
    have h1 : mass W B q a x + 11 * Real.log x - x / q.totient ≤
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_hi : centerVal W B wd q x ≤ (centerBox M B bLog wd q x j r).hi / (den M wd : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.2)
      linarith [hshort_eq, hlong_abs.2, herrL11, hcb_hi, hcv]
    have h2 : (((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd) =
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmHi, h1, h2]
  unfold nodeCheck at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hokLo, hokHi⟩ := hok
  have hokLo_r : (den M wd : ℝ) * (840 * ((j : ℝ) + 2) * ((xNext : ℝ) - x) - q.totient * M * x) ≤
      (840 * ((j : ℝ) + 2) * q.totient) *
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) := by
    exact_mod_cast hokLo
  have hokHi_r : (840 * ((j : ℝ) + 1) * q.totient) *
        ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) ≤
      (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * ((x : ℝ) - xPrev)) := by
    exact_mod_cast hokHi
  have hj2 : (0 : ℝ) < 840 * ((j : ℝ) + 2) * q.totient * den M wd := by positivity
  have hj1 : (0 : ℝ) < 840 * ((j : ℝ) + 1) * q.totient * den M wd := by positivity
  constructor
  · have hstep : -((M : ℝ) * x / (840 * (j + 2))) + ((xNext : ℝ) - x) / q.totient ≤
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd := by
      rw [← sub_nonneg]
      have hd : (0 : ℝ) ≤ (840 * ((j : ℝ) + 2) * q.totient) *
          ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
            420 * (F : ℝ) * wd * (r.c * D * (j + 1))) -
          (den M wd : ℝ) * (840 * ((j : ℝ) + 2) * ((xNext : ℝ) - x) - q.totient * M * x) := by linarith
      have hd' := div_nonneg hd hj2.le
      convert hd' using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 2 ≠ 0 by positivity]
      ring
    linarith
  · have hstep : ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd ≤
        (M : ℝ) * xPrev / (840 * (j + 1)) - ((x : ℝ) - xPrev) / q.totient := by
      rw [← sub_nonneg]
      have hd : (0 : ℝ) ≤ (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * ((x : ℝ) - xPrev)) -
          (840 * ((j : ℝ) + 1) * q.totient) *
            ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
              420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) := by linarith
      have hd' := div_nonneg hd hj1.le
      convert hd' using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
    linarith

def nodeCheckR (M B bLog wd D q resv xPrev x xNext j : ℕ) (r : Reg) (refLo refHi : ℕ) : Bool :=
  let cb := centerBox M B bLog wd q x j r
  let d := den M wd
  let sLo : ℤ := (refLo : ℤ) - bias
  let sHi : ℤ := (refHi : ℤ) - bias
  let lhsLo : ℤ := (840 * ((j : ℤ) + 2) * q.totient) *
    (sLo * F * wd + cb.lo - 420 * F * wd * (r.c * D * (j + 1)))
  let rhsLo : ℤ := (d : ℤ) *
    (840 * ((j : ℤ) + 2) * (((xNext : ℤ) - x) + (resv : ℤ) * q.totient) - q.totient * M * x)
  let lhsHi : ℤ := (840 * ((j : ℤ) + 1) * q.totient) *
    (sHi * F * wd + cb.hi + 420 * F * wd * ((r.c * D + 11) * (j + 1)))
  let rhsHi : ℤ := (d : ℤ) *
    (q.totient * M * xPrev - 840 * ((j : ℤ) + 1) * (((x : ℤ) - xPrev) + (resv : ℤ) * q.totient))
  decide (rhsLo ≤ lhsLo ∧ lhsHi ≤ rhsHi)

theorem nodeCheckR_sound {M W B bLog wd D q resv a xPrev x xNext j refLo refHi : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hwd : 0 < wd) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (hx3 : 3 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx37 : x < 37 ^ 8) (hpow : x ^ 2 ≤ B ^ 3)
    {E E₀ : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E)
    (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    {r : Reg} (hr : Reg.Correct M W (x / B) r)
    (hj : Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log x))
    (hb : Contains ⟨bLog, (bLog : ℤ) + 1⟩ ((M : ℝ) * Real.log B))
    (hshortLo : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) ≤
      ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n)
    (hshortHi : (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) ≤
      (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M))
    (hok : nodeCheckR M B bLog wd D q resv xPrev x xNext j r refLo refHi = true) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = a % q), ArithmeticFunction.vonMangoldt n;
    -((M : ℝ) * x / (840 * (j + 2))) + (resv : ℝ) ≤ (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient ∧
    (ψ - x / q.totient) + ((x : ℝ) - xPrev) / q.totient + (resv : ℝ) ≤ (M : ℝ) * xPrev / (840 * (j + 1)) := by
  intro ψ
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hmLo, hmHi⟩ := full_mass_bounds_of_coprime W B q a x hW hWeq hc hB hx1 ht hx37
  have hlong := long_bound hw1 hq hdiv ha hc hden hB ep hE he hD hx1 hpow (x := x)
  conv at hlong => rhs; rw [show Long.divs W B x = divsN W (x / B) from rfl, ← hr.1]
  have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hlog_ub : Real.log x ≤ ((j : ℝ) + 1) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    exact (le_div_iff₀ hM0).mpr (by rw [mul_comm]; exact_mod_cast hj.2)
  have hcenter := centerBox_sound hM hB hwd hq hx3 hr hj hb
  have hlong_abs := abs_le.mp hlong
  have hshort_eq : mass W B q a x =
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) +
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) := by
    unfold mass; rw [Finset.sum_add_distrib]
  have hD0 : 0 ≤ (D : ℝ) := by
    have : 0 ≤ 4 * E + 3 * E₀ := by linarith
    linarith
  have hrc0 : 0 ≤ (r.c : ℝ) := Nat.cast_nonneg _
  have herrL : (r.c : ℝ) * D * Real.log x ≤ (r.c : ℝ) * D * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (mul_nonneg hrc0 hD0)
  have herrL11 : ((r.c : ℝ) * D + 11) * Real.log x ≤ ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (by linarith [mul_nonneg hrc0 hD0])
  have hden_pos : (0 : ℝ) < den M wd := by unfold den F; positivity
  have hF_pos : (0 : ℝ) < F := by unfold F; norm_num
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hwd_pos : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hden_eq : (den M wd : ℝ) = 420 * (M : ℝ) * (F : ℝ) * (wd : ℝ) := by
    unfold den; push_cast; ring
  have hψ_lo : ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
      420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd ≤ ψ - x / q.totient := by
    have h1 : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) ≤
        mass W B q a x - x / q.totient := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_lo : (centerBox M B bLog wd q x j r).lo / (den M wd : ℝ) ≤ centerVal W B wd q x :=
        (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.1)
      linarith [hshort_eq, hlong_abs.1, herrL, hcb_lo, hcv]
    have h2 : (((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
        420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd) =
        (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmLo, h1, h2]
  have hψ_hi : ψ - x / q.totient ≤
      ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd := by
    have h1 : mass W B q a x + 11 * Real.log x - x / q.totient ≤
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_hi : centerVal W B wd q x ≤ (centerBox M B bLog wd q x j r).hi / (den M wd : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.2)
      linarith [hshort_eq, hlong_abs.2, herrL11, hcb_hi, hcv]
    have h2 : (((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd) =
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmHi, h1, h2]
  unfold nodeCheckR at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hokLo, hokHi⟩ := hok
  have hokLo_r : (den M wd : ℝ) * (840 * ((j : ℝ) + 2) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) ≤
      (840 * ((j : ℝ) + 2) * q.totient) *
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) := by
    exact_mod_cast hokLo
  have hokHi_r : (840 * ((j : ℝ) + 1) * q.totient) *
        ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) ≤
      (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) := by
    exact_mod_cast hokHi
  have hj2 : (0 : ℝ) < 840 * ((j : ℝ) + 2) * q.totient * den M wd := by positivity
  have hj1 : (0 : ℝ) < 840 * ((j : ℝ) + 1) * q.totient * den M wd := by positivity
  constructor
  · have hstep : -((M : ℝ) * x / (840 * (j + 2))) + (resv : ℝ) + ((xNext : ℝ) - x) / q.totient ≤
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd := by
      rw [← sub_nonneg]
      have hd : (0 : ℝ) ≤ (840 * ((j : ℝ) + 2) * q.totient) *
          ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
            420 * (F : ℝ) * wd * (r.c * D * (j + 1))) -
          (den M wd : ℝ) * (840 * ((j : ℝ) + 2) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) := by linarith
      have hd' := div_nonneg hd hj2.le
      convert hd' using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 2 ≠ 0 by positivity]
      ring
    linarith
  · have hstep : ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd ≤
        (M : ℝ) * xPrev / (840 * (j + 1)) - ((x : ℝ) - xPrev) / q.totient - (resv : ℝ) := by
      rw [← sub_nonneg]
      have hd : (0 : ℝ) ≤ (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) -
          (840 * ((j : ℝ) + 1) * q.totient) *
            ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
              420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) := by linarith
      have hd' := div_nonneg hd hj1.le
      convert hd' using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
      ring
    linarith

end Bmor10797aCore.IntegerNode
end
noncomputable section
namespace Bmor10797aCore.Grid
open Finset Bmor10797aCore.Edges

def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k

theorem psi_mono {q a m n : ℕ} (h : m ≤ n) : psi q a m ≤ psi q a n := by
  unfold psi
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro k hk
  rcases mem_filter.mp hk with ⟨hm, hmod⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm; omega), hmod⟩

private theorem ceilProd_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ceilProd a b := by
  unfold ceilProd
  let D224 := 2 ^ 224
  have h1 : 0 < a * b := Nat.mul_pos ha hb
  have hD : 0 < D224 := by positivity
  exact Nat.div_pos (by omega) hD

theorem fastEdge_ge_exp {M j : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    (hp : tilePasses loWord hiWord seed (j / tileSize) = true) :
    Real.exp ((j : ℝ) / (M : ℝ)) ≤ (fastEdge unit seed j : ℝ) := by
  have hm' := hm
  unfold checkMicro at hm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm'
  rcases hm' with ⟨⟨hloW, hhiW⟩, hmicro_up⟩
  have hp' := hp
  unfold tilePasses at hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
  rcases hp' with ⟨hcap, hval⟩
  have hi_lt : j % tileSize < tileSize := Nat.mod_lt j (by decide)
  have hord1 : ∀ k < tileSize, (atIndex unit k).1 ≤ 2 ^ 113 := fun k hk =>
    (ordered_covers (atIndex_covers hu k)).trans (hmicro_up k hk)
  have hs1 : (seed (j / tileSize)).1 ≤ 2 ^ 153 := (ordered_covers (hs _)).trans hcap
  have hl1 := tile_packed_at (w := loWord) (x := (seed (j / tileSize)).1)
    (fun k => (atIndex unit k).1) hloW hs1 hord1 hi_lt
  have hl2 := tile_packed_at (w := hiWord) (x := (seed (j / tileSize)).2)
    (fun k => (atIndex unit k).2) hhiW hcap hmicro_up hi_lt
  have hceil_eq : fastEdge unit seed j =
      ceilProd (seed (j / tileSize)).2 (atIndex unit (j % tileSize)).2 := by
    unfold fastEdge
    rw [← hl1, ← hl2, hval]
  have hsc_pos : (0 : ℝ) < scale := Nat.cast_pos.mpr (by decide : 0 < scale)
  have hs2_pos : 0 < (seed (j / tileSize)).2 := by
    have h1 : (0 : ℝ) < ((seed (j / tileSize)).2 : ℝ) :=
      lt_of_lt_of_le (mul_pos hsc_pos (Real.exp_pos _)) (hs _).2
    exact_mod_cast h1
  have hr2_pos : 0 < (atIndex unit (j % tileSize)).2 := by
    have h1 : (0 : ℝ) < ((atIndex unit (j % tileSize)).2 : ℝ) :=
      lt_of_lt_of_le (mul_pos hsc_pos (Real.exp_pos _))
        (atIndex_covers hu _).2
    exact_mod_cast h1
  have hpos : 0 < fastEdge unit seed j := by
    rw [hceil_eq]
    exact ceilProd_pos hs2_pos hr2_pos
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by exact_mod_cast hpos), Real.log_exp]
  have hle := (fastEdge_le_index hM hu hm hs hp hpos).mp le_rfl
  have hbin := bin_le_log M hM hpos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hjm : (j : ℝ) / M ≤ (logBin M (fastEdge unit seed j) : ℝ) / M := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hMr.le
  exact hjm.trans hbin.1

theorem fastEdge_lt_exp_succ {M j : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    (hm1 : M + 1 ≤ fastEdge unit seed j) :
    (fastEdge unit seed j : ℝ) < Real.exp (((j : ℝ) + 1) / (M : ℝ)) := by
  let b := j / tileSize
  let i := j % tileSize
  let p := seed b
  let r := atIndex unit i
  have left := hs b
  have right := atIndex_covers hu i
  have hsc_pos : (0 : ℝ) < scale := Nat.cast_pos.mpr (by decide : 0 < scale)
  have hsc_pow : scale = 2 ^ 112 := by decide +kernel
  have hd224_pos : (0 : ℝ) < ((2 ^ 224 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos 224)
  have hl : (p.1 : ℝ) * r.1 ≤ ((2 ^ 224 : ℕ) : ℝ) * Real.exp ((j : ℝ) / (M : ℝ)) := by
    have eq : tileSize * b + i = j := Nat.div_add_mod j tileSize
    have es : (((tileSize * b : ℕ) : ℝ) / (M : ℝ)) + (i : ℝ) / (M : ℝ) = (j : ℝ) / (M : ℝ) := by
      rw [← add_div, ← Nat.cast_add, eq]
    calc (p.1 : ℝ) * r.1
        ≤ (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ))) *
          (scale * Real.exp ((i : ℝ) / (M : ℝ))) :=
          mul_le_mul left.1 right.1 (Nat.cast_nonneg _) (mul_nonneg hsc_pos.le (Real.exp_pos _).le)
      _ = ((scale : ℝ) * scale) *
          (Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ)) * Real.exp ((i : ℝ) / (M : ℝ))) := by ring
      _ = ((2 ^ 224 : ℕ) : ℝ) * Real.exp ((j : ℝ) / (M : ℝ)) := by
          rw [← Real.exp_add, es, hsc_pow]
          push_cast
          norm_num1
          rfl
  have hceil : (fastEdge unit seed j : ℝ) - 1 < (p.1 : ℝ) * r.1 / ((2 ^ 224 : ℕ) : ℝ) := by
    have hfx2 : 2 ≤ fastEdge unit seed j := by omega
    have hnot : ¬ fastEdge unit seed j ≤ fastEdge unit seed j - 1 := by omega
    have hd : (fastEdge unit seed j - 1) * 2 ^ 224 < p.1 * r.1 :=
      lt_of_not_ge ((ceilProd_le p.1 r.1 (fastEdge unit seed j - 1)).not.mp hnot)
    have hdr : ((fastEdge unit seed j - 1 : ℕ) : ℝ) * ((2 ^ 224 : ℕ) : ℝ) < (p.1 : ℝ) * r.1 := by
      exact_mod_cast hd
    have h1 : (fastEdge unit seed j : ℝ) - 1 = ((fastEdge unit seed j - 1 : ℕ) : ℝ) := by
      have : 1 ≤ fastEdge unit seed j := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [h1]
    exact (lt_div_iff₀ hd224_pos).mpr hdr
  have hfx_lt : (fastEdge unit seed j : ℝ) < Real.exp ((j : ℝ) / (M : ℝ)) + 1 := by
    have : (p.1 : ℝ) * r.1 / ((2 ^ 224 : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) / (M : ℝ)) :=
      (div_le_iff₀ hd224_pos).mpr (by rw [mul_comm (Real.exp _)]; exact hl)
    linarith
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((j : ℝ) / (M : ℝ)) := by
    have : (M : ℝ) ≤ (fastEdge unit seed j : ℝ) - 1 := by
      have : M ≤ fastEdge unit seed j - 1 := by omega
      have h1 : 1 ≤ fastEdge unit seed j := by omega
      have : (M : ℝ) ≤ ((fastEdge unit seed j - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub h1, Nat.cast_one] at this
    linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hexp1 : 1 + 1 / (M : ℝ) < Real.exp (1 / (M : ℝ)) := by
    have hne : (1 : ℝ) / M ≠ 0 := (div_pos one_pos hM_pos).ne'
    simpa [add_comm] using Real.add_one_lt_exp hne
  have hsucc_eq : (((j : ℝ) + 1) / (M : ℝ)) = (j : ℝ) / M + 1 / M := by ring
  rw [hsucc_eq, Real.exp_add]
  calc (fastEdge unit seed j : ℝ)
      < Real.exp ((j : ℝ) / M) + 1 := hfx_lt
    _ ≤ Real.exp ((j : ℝ) / M) + Real.exp ((j : ℝ) / M) / M := by
        linarith [(one_le_div hM_pos).mpr hM_le_exp]
    _ = Real.exp ((j : ℝ) / M) * (1 + 1 / M) := by ring
    _ < Real.exp ((j : ℝ) / M) * Real.exp (1 / M) :=
        mul_lt_mul_of_pos_left hexp1 (Real.exp_pos _)

theorem logBin_fastEdge_eq {M j : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    (hp : tilePasses loWord hiWord seed (j / tileSize) = true)
    (hm1 : M + 1 ≤ fastEdge unit seed j) :
    logBin M (fastEdge unit seed j) = j := by
  have h1 := fastEdge_ge_exp hM hu hm hs hp
  have h2 := fastEdge_lt_exp_succ hM hu hs hm1
  have hpos : 0 < fastEdge unit seed j := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [logBin]
  apply Nat.floor_eq_iff (mul_nonneg hMr.le (Real.log_nonneg (by exact_mod_cast hpos))) |>.mpr
  constructor
  · rw [mul_comm, ← div_le_iff₀ hMr, Real.le_log_iff_exp_le (by exact_mod_cast hpos)]
    exact h1
  · rw [mul_comm, ← lt_div_iff₀ hMr, Real.log_lt_iff_lt_exp (by exact_mod_cast hpos)]
    exact_mod_cast h2

theorem interpolate {q a x0 x1 j M n : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hx0_2 : 2 ≤ x0) (h01 : x0 ≤ x1) (hn0 : x0 ≤ n) (hn1 : n ≤ x1)
    (hlog : Real.log (x1 : ℝ) < ((j : ℝ) + 2) / M)
    (hlo : -((M : ℝ) * x0 / (840 * (j + 2))) ≤ (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient)
    (hhi : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient ≤ (M : ℝ) * x0 / (840 * (j + 2))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0_r : (x0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn_r : (n : ℝ) ≤ x1 := by exact_mod_cast hn1
  have hx1_pos : (0 : ℝ) < x1 := by exact_mod_cast (by omega : 0 < x1)
  have hlog_n_ub : Real.log (n : ℝ) ≤ ((j : ℝ) + 2) / M :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_r).trans hlog.le
  have hrhs : (M : ℝ) * x0 / (840 * (j + 2)) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
    have hj2 : (0 : ℝ) < 840 * ((j : ℝ) + 2) := by positivity
    have h840log : 0 < 840 * Real.log (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hj2 h840log]
    have hlogM : (M : ℝ) * Real.log (n : ℝ) ≤ (j : ℝ) + 2 :=
      (mul_comm (M : ℝ) _).trans_le ((le_div_iff₀ hM_pos).mp hlog_n_ub)
    calc (M : ℝ) * x0 * (840 * Real.log (n : ℝ))
        = (x0 : ℝ) * 840 * ((M : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (n : ℝ) * 840 * ((j : ℝ) + 2) := by
          gcongr
      _ = (n : ℝ) * (840 * ((j : ℝ) + 2)) := by ring
  have hpsi_lo : psi q a x0 ≤ psi q a n := psi_mono hn0
  have hpsi_hi : psi q a n ≤ psi q a x1 := psi_mono hn1
  have hx01 : (x0 : ℝ) ≤ x1 := by exact_mod_cast h01
  have hdiv_lo : (n : ℝ) / q.totient ≤ (x1 : ℝ) / q.totient :=
    div_le_div_of_nonneg_right hn_r hphi_pos.le
  have hdiv_hi : (x0 : ℝ) / q.totient ≤ (n : ℝ) / q.totient :=
    div_le_div_of_nonneg_right hx0_r hphi_pos.le
  apply abs_le.mpr
  constructor
  · have h1 : (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient = psi q a x0 - (x1 : ℝ) / q.totient := by
      field_simp [hphi_pos.ne']; ring
    linarith
  · have h1 : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient = psi q a x1 - (x0 : ℝ) / q.totient := by
      field_simp [hphi_pos.ne']; ring
    linarith

theorem interpolate_resv {q a x0 x1 j M n resv : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hx0_2 : 2 ≤ x0) (h01 : x0 ≤ x1) (hn0 : x0 ≤ n) (hn1 : n ≤ x1)
    (hlog : Real.log (x1 : ℝ) < ((j : ℝ) + 2) / M)
    (hlo : -((M : ℝ) * x0 / (840 * (j + 2))) + (resv : ℝ) ≤ (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient)
    (hhi : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient + (resv : ℝ) ≤ (M : ℝ) * x0 / (840 * (j + 2))) :
    |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0_r : (x0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn_r : (n : ℝ) ≤ x1 := by exact_mod_cast hn1
  have hlog_n_ub : Real.log (n : ℝ) ≤ ((j : ℝ) + 2) / M :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_r).trans hlog.le
  have hrhs : (M : ℝ) * x0 / (840 * (j + 2)) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
    have hj2 : (0 : ℝ) < 840 * ((j : ℝ) + 2) := by positivity
    have h840log : 0 < 840 * Real.log (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hj2 h840log]
    have hlogM : (M : ℝ) * Real.log (n : ℝ) ≤ (j : ℝ) + 2 :=
      (mul_comm (M : ℝ) _).trans_le ((le_div_iff₀ hM_pos).mp hlog_n_ub)
    calc (M : ℝ) * x0 * (840 * Real.log (n : ℝ))
        = (x0 : ℝ) * 840 * ((M : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (n : ℝ) * 840 * ((j : ℝ) + 2) := by gcongr
      _ = (n : ℝ) * (840 * ((j : ℝ) + 2)) := by ring
  have hpsi_lo : psi q a x0 ≤ psi q a n := psi_mono hn0
  have hpsi_hi : psi q a n ≤ psi q a x1 := psi_mono hn1
  have hdiv_lo : (n : ℝ) / q.totient ≤ (x1 : ℝ) / q.totient :=
    div_le_div_of_nonneg_right hn_r hphi_pos.le
  have hdiv_hi : (x0 : ℝ) / q.totient ≤ (n : ℝ) / q.totient :=
    div_le_div_of_nonneg_right hx0_r hphi_pos.le
  have habs : |psi q a n - (n : ℝ) / q.totient| ≤ (M : ℝ) * x0 / (840 * (j + 2)) - (resv : ℝ) := by
    apply abs_le.mpr
    constructor
    · have h1 : (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient = psi q a x0 - (x1 : ℝ) / q.totient := by
        field_simp [hphi_pos.ne']; ring
      linarith
    · have h1 : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient = psi q a x1 - (x0 : ℝ) / q.totient := by
        field_simp [hphi_pos.ne']; ring
      linarith
  linarith

theorem between_mid_resv {q a M jMin jMax resv hiBound : ℕ} {edge : ℕ → ℕ}
    (hq0 : 0 < q) (hM : 0 < M) (hjlt : jMin < jMax)
    (hlow : edge jMin ≤ 10000000000)
    (hhigh : hiBound ≤ edge jMax)
    (hx2 : ∀ j ∈ Icc jMin jMax, 2 ≤ edge j)
    (hmono : ∀ j ∈ Ico jMin jMax, edge j ≤ edge (j + 1))
    (hlog : ∀ j ∈ Ico jMin jMax, Real.log (edge (j + 1) : ℝ) < ((j : ℝ) + 2) / M)
    (hnodes : ∀ j ∈ Icc jMin jMax,
      (j < jMax → -((M : ℝ) * edge j / (840 * (j + 2))) + (resv : ℝ) ≤
        (psi q a (edge j) - edge j / q.totient) - ((edge (j + 1) : ℝ) - edge j) / q.totient) ∧
      (jMin < j → (psi q a (edge j) - edge j / q.totient) + ((edge j : ℝ) - edge (j - 1)) / q.totient + (resv : ℝ) ≤
        (M : ℝ) * edge (j - 1) / (840 * (j + 1)))) :
    ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro n h1 h2
  have hge : edge jMin ≤ n := le_trans hlow (by omega)
  have hle : n ≤ edge jMax := le_trans h2.le hhigh
  let S := (Ico jMin jMax).filter (fun j => edge j ≤ n)
  have hSne : S.Nonempty := ⟨jMin, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, hjlt⟩, hge⟩⟩
  let j := S.max' hSne
  have hjS : j ∈ S := max'_mem S hSne
  have hjIco : j ∈ Ico jMin jMax := (mem_filter.mp hjS).1
  have hj_lo : jMin ≤ j := (mem_Ico.mp hjIco).1
  have hj_lt : j < jMax := (mem_Ico.mp hjIco).2
  have hn0 : edge j ≤ n := (mem_filter.mp hjS).2
  have hn1 : n ≤ edge (j + 1) := by
    by_cases hlast : j + 1 = jMax
    · rw [hlast]; exact hle
    · have hmemIco : j + 1 ∈ Ico jMin jMax := mem_Ico.mpr ⟨by omega, by omega⟩
      by_contra hgt
      have hmemS : j + 1 ∈ S := mem_filter.mpr ⟨hmemIco, by omega⟩
      have hle_max := le_max' S (j + 1) hmemS
      omega
  have hx0_2 := hx2 j (mem_Icc.mpr ⟨hj_lo, hj_lt.le⟩)
  have h01 := hmono j hjIco
  have hlogj := hlog j hjIco
  have hlo := (hnodes j (mem_Icc.mpr ⟨hj_lo, hj_lt.le⟩)).1 hj_lt
  have hhi := (hnodes (j + 1) (mem_Icc.mpr ⟨by omega, hj_lt⟩)).2 (by omega)
  have hhi' : (psi q a (edge (j + 1)) - edge (j + 1) / q.totient) +
      ((edge (j + 1) : ℝ) - edge j) / q.totient + (resv : ℝ) ≤ (M : ℝ) * edge j / (840 * (j + 2)) := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hhi
  exact interpolate_resv hq0 hM hx0_2 h01 hn0 hn1 hlogj hlo hhi'

end Bmor10797aCore.Grid
end
noncomputable section
namespace Bmor10797aCore.Parity
open Finset

theorem psi_two_mul_diff {m a n : ℕ} (hm : Odd m) (ha : a.Coprime (2 * m)) (hn : n ≤ 2000000000000) :
    |(∑ k ∈ range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k) -
     (∑ k ∈ range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k)| ≤ 28 := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have ha_odd : a % 2 = 1 := by
    have h2 : a.Coprime 2 := (Nat.coprime_mul_iff_right.mp ha).1
    have hnd : ¬ 2 ∣ a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp h2.symm
    omega
  let S2 := (range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))
  let S1 := (range (n + 1)).filter (fun k => k % m = a % m)
  have hsub : S2 ⊆ S1 := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hr, hmod⟩
    refine mem_filter.mpr ⟨hr, ?_⟩
    have h1 : k % (2 * m) % m = a % (2 * m) % m := congrArg (· % m) hmod
    rwa [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at h1
  have hdiff_eq : (∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) - (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) =
      -(∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k) := by
    rw [← sum_sdiff hsub]; ring
  rw [hdiff_eq, abs_neg, abs_of_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
  have heven : ∀ k ∈ S1 \ S2, k % 2 = 0 := by
    intro k hk
    rcases mem_sdiff.mp hk with ⟨h1, h2⟩
    rcases mem_filter.mp h1 with ⟨hr, hmod⟩
    by_contra hne
    have hk_odd : k % 2 = 1 := by omega
    have hcop2m : Nat.Coprime 2 m := by
      rcases hm with ⟨r, rfl⟩
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have heq2m : k % (2 * m) = a % (2 * m) := by
      change k ≡ a [MOD 2 * m]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨by change k % 2 = a % 2; omega, hmod⟩
    exact h2 (mem_filter.mpr ⟨hr, heq2m⟩)
  let P2 := (Icc 1 40).image (fun j => 2 ^ j)
  have hzero : ∀ k ∈ S1 \ S2, k ∉ P2 → ArithmeticFunction.vonMangoldt k = 0 := by
    intro k hk hnot
    by_contra hne
    rw [ArithmeticFunction.vonMangoldt_apply] at hne
    split_ifs at hne with hpp
    · obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have h2k : 2 ∣ p ^ j := Nat.dvd_of_mod_eq_zero (heven _ hk)
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2k
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.nat_prime).mp h2p |>.symm
      subst hp2
      have hle : 2 ^ j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_sdiff.mp hk).1).1)
      have hj40 : j ≤ 40 := by
        by_contra hgt
        have h41 : 41 ≤ j := by omega
        have hpow : 2 ^ 41 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h41
        have : 2 ^ 41 = 2199023255552 := by decide
        omega
      exact hnot (mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj, hj40⟩, rfl⟩)
    · exact hne rfl
  have hle_sum : ∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k ≤
      ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k := by
    calc ∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k
        = ∑ k ∈ (S1 \ S2) ∩ P2, ArithmeticFunction.vonMangoldt k := by
          symm
          refine sum_subset inter_subset_left fun k hk hnot => ?_
          exact hzero k hk (fun hp => hnot (mem_inter.mpr ⟨hk, hp⟩))
      _ ≤ ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right
            fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hp2_le : ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k ≤ 40 * Real.log 2 := by
    calc ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k
        ≤ ∑ j ∈ Icc 1 40, ArithmeticFunction.vonMangoldt (2 ^ j) :=
          sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ _j ∈ Icc 1 40, Real.log 2 := by
          refine sum_congr rfl fun j hj => ?_
          have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
          simp [ArithmeticFunction.vonMangoldt_apply_pow hj0, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      _ = 40 * Real.log 2 := by simp
  have hl2 : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
  linarith

theorem totient_two_mul {m : ℕ} (hm : Odd m) : (2 * m).totient = m.totient := by
  have hcop : Nat.Coprime 2 m := by
    rcases hm with ⟨r, rfl⟩
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  rw [Nat.totient_mul hcop, show Nat.totient 2 = 1 by decide, one_mul]

theorem of_odd_mid_resv {m : ℕ} (hm : Odd m) {hiBound : ℕ} (hhi2 : hiBound ≤ 2000000000000)
    (hmid : ∀ a < m, a.Coprime m → ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |Bmor10797aCore.Grid.psi m a n - (n : ℝ) / (m.totient : ℝ)| + (28 : ℝ) ≤
        (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ))) :
    ∀ a n : ℕ, a < 2 * m → a.Coprime (2 * m) → 10000000000 < n → n < hiBound →
      |Bmor10797aCore.Grid.psi (2 * m) a n - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
        (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) := by
  intro a n _ha hc hlo hhi
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hdiff := psi_two_mul_diff hm hc (by omega : n ≤ 2000000000000)
  have hcm : (a % m).Coprime m := by
    have hcm0 : a.Coprime m := hc.coprime_dvd_right (dvd_mul_left m 2)
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hcm0
    exact hcm0
  have hbase := hmid (a % m) (Nat.mod_lt a hm_pos) hcm n hlo hhi
  have hpsi_eq : Bmor10797aCore.Grid.psi m (a % m) n =
      ∑ k ∈ range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k := by
    simp [Bmor10797aCore.Grid.psi]
  have htot := totient_two_mul hm
  have htri : |Bmor10797aCore.Grid.psi (2 * m) a n - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
      |Bmor10797aCore.Grid.psi (2 * m) a n - Bmor10797aCore.Grid.psi m (a % m) n| +
      |Bmor10797aCore.Grid.psi m (a % m) n - (n : ℝ) / (m.totient : ℝ)| := by
    rw [htot]
    calc |Bmor10797aCore.Grid.psi (2 * m) a n - (n : ℝ) / (m.totient : ℝ)|
        = |(Bmor10797aCore.Grid.psi (2 * m) a n - Bmor10797aCore.Grid.psi m (a % m) n) +
           (Bmor10797aCore.Grid.psi m (a % m) n - (n : ℝ) / (m.totient : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hd : |Bmor10797aCore.Grid.psi (2 * m) a n - Bmor10797aCore.Grid.psi m (a % m) n| ≤ 28 := by
    unfold Bmor10797aCore.Grid.psi at *
    simpa [Nat.mod_mod] using hdiff
  linarith

end Bmor10797aCore.Parity
end
noncomputable section
namespace Bmor10797aCore.ShortMass
open Finset Bmor10797aCore.LogShort Bmor10797aCore.WheelCert Bmor10797aCore.AtomTuples
open Bmor10797aCore.BinTransfer Bmor10797aCore.Edges

def Psum (q W B : ℕ) (bin : ℕ → ℕ) (k c m : ℕ) : ℕ :=
  ∑ i ∈ range (m + 1), count q W B bin k c i

def Qsum (q W B : ℕ) (bin : ℕ → ℕ) (k c m : ℕ) : ℕ :=
  ∑ i ∈ range (m + 1), i * count q W B bin k c i

def lowTerm (q W B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℕ :=
  Qsum q W B bin k c (j - k)

def highTerm (q W B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℕ :=
  Qsum q W B bin k c j + k * Psum q W B bin k c j

theorem weighted_power_bounds {q W B M k c x j : ℕ}
    (hM : 0 < M) (hB : 1 ≤ B) (hk0 : 0 < k) (hkj : k ≤ j)
    (hx_lo : Real.exp ((j : ℝ) / M) ≤ x)
    (hx_hi : Real.log (x : ℝ) < ((j : ℝ) + 1) / M) :
    ((lowTerm q W B (logBin M) k c j : ℕ) : ℝ) ≤
      (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q),
        Real.log n * (atoms W B ^ k) n ∧
    (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q),
        Real.log n * (atoms W B ^ k) n ≤
      ((highTerm q W B (logBin M) k c j : ℕ) : ℝ) := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [weighted_power_as_tuples q W B k x c hB, Finset.mul_sum]
  have tuple_log (t : Tuple W B k) :
      ((index (logBin M) t : ℕ) : ℝ) ≤ (M : ℝ) * Real.log (product t : ℕ) ∧
      (M : ℝ) * Real.log (product t : ℕ) < ((index (logBin M) t + k : ℕ) : ℝ) := by
    have hprod : (product t : ℝ) = ∏ i : Fin k, (value (t i) : ℝ) := by
      unfold product; push_cast; rfl
    have hpos_i : ∀ i : Fin k, (0 : ℝ) < value (t i) := fun i => by
      exact_mod_cast value_pos (t i)
    have hlog_prod : Real.log (product t : ℝ) = ∑ i : Fin k, Real.log (value (t i) : ℝ) := by
      rw [hprod, Real.log_prod (fun i _ => (hpos_i i).ne')]
    have hbin_i : ∀ i : Fin k,
        (logBin M (value (t i)) : ℝ) ≤ (M : ℝ) * Real.log (value (t i) : ℝ) ∧
        (M : ℝ) * Real.log (value (t i) : ℝ) < (logBin M (value (t i)) : ℝ) + 1 := by
      intro i
      have hb := bin_le_log M hM (value_pos (t i))
      exact ⟨(div_le_iff₀ hM0).mp hb.1 |>.trans_eq (mul_comm _ _),
        ((lt_div_iff₀ hM0).mp hb.2).trans_eq' (mul_comm _ _)⟩
    rw [hlog_prod, Finset.mul_sum]
    have hsum_eq : (index (logBin M) t : ℝ) = ∑ i : Fin k, (logBin M (value (t i)) : ℝ) := by
      unfold index; push_cast; rfl
    have hsum_k : ((index (logBin M) t + k : ℕ) : ℝ) =
        ∑ i : Fin k, ((logBin M (value (t i)) : ℝ) + 1) := by
      rw [Nat.cast_add, hsum_eq, sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hsum_eq, hsum_k]
    exact ⟨Finset.sum_le_sum (fun i _ => (hbin_i i).1),
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk0))
        (fun i _ => (hbin_i i).2)⟩
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx_lo
  have hlogx_lo : (j : ℝ) ≤ (M : ℝ) * Real.log (x : ℝ) := by
    have := (Real.le_log_iff_exp_le hx_pos).mpr hx_lo
    exact (div_le_iff₀ hM0).mp this |>.trans_eq (mul_comm _ _)
  have hlogx_hi : (M : ℝ) * Real.log (x : ℝ) < (j : ℝ) + 1 :=
    ((lt_div_iff₀ hM0).mp hx_hi).trans_eq' (mul_comm _ _)
  constructor
  · have hsub : (∑ t : Tuple W B k,
        if index (logBin M) t ≤ j - k ∧ product t % q = c % q then (index (logBin M) t : ℝ) else 0) ≤
        ∑ t : Tuple W B k,
          if product t ≤ x ∧ product t % q = c % q then (M : ℝ) * Real.log (product t) else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with h1 h2 h2
      · exact (tuple_log t).1
      · exfalso
        have hlt : (M : ℝ) * Real.log (product t : ℕ) < (j : ℝ) := by
          have h1' : ((index (logBin M) t + k : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : index (logBin M) t + k ≤ j)
          exact (tuple_log t).2.trans_le h1'
        have hlt2 : Real.log (product t : ℝ) < Real.log (x : ℝ) := by nlinarith
        have hp_pos : (0 : ℝ) < product t := by
          unfold product
          exact_mod_cast Finset.prod_pos fun i _ => value_pos (t i)
        have hlt3 : (product t : ℝ) < x := (Real.log_lt_log_iff hp_pos hx_pos).mp hlt2
        exact h2 ⟨by exact_mod_cast hlt3.le, h1.2⟩
      · exact mul_nonneg hM0.le (Real.log_nonneg (by unfold product; norm_cast; exact Finset.one_le_prod fun i _ => value_pos (t i)))
      · exact le_rfl
    have hcount : ((lowTerm q W B (logBin M) k c j : ℕ) : ℝ) =
        ∑ t : Tuple W B k,
          if index (logBin M) t ≤ j - k ∧ product t % q = c % q then (index (logBin M) t : ℝ) else 0 := by
      unfold lowTerm Qsum
      push_cast
      simp_rw [count_tuples]
      push_cast
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hi : index (logBin M) t ≤ j - k
      · rw [Finset.sum_eq_single (index (logBin M) t)]
        · by_cases hmod : product t % q = c % q <;> simp [hi, hmod]
        · intro i _ hne
          split_ifs with h
          · exfalso; exact hne h.1.symm
          · rfl
        · intro hni
          exfalso; exact hni (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_eq_zero]
        · rw [ite_eq_right (fun h => False.elim (hi h.1))]
        · intro i hir
          have hir' := Finset.mem_range.mp hir
          rw [ite_eq_right]
          intro h; exact hi (h.1 ▸ Nat.lt_succ_iff.mp hir')
    have hpull : (∑ t : Tuple W B k,
          if product t ≤ x ∧ product t % q = c % q then (M : ℝ) * Real.log (product t) else 0) =
        ∑ t : Tuple W B k, (M : ℝ) * if product t ≤ x ∧ product t % q = c % q then Real.log (product t) else 0 :=
      Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [hpull] at hsub
    exact hcount ▸ hsub
  · have hsup : (∑ t : Tuple W B k,
        if product t ≤ x ∧ product t % q = c % q then (M : ℝ) * Real.log (product t) else 0) ≤
        ∑ t : Tuple W B k,
          if index (logBin M) t ≤ j ∧ product t % q = c % q then ((index (logBin M) t + k : ℕ) : ℝ) else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with h1 h2 h2
      · exact (tuple_log t).2.le
      · exfalso
        have hp_pos : (0 : ℝ) < product t := by
          unfold product
          exact_mod_cast Finset.prod_pos fun i _ => value_pos (t i)
        have hlt : (index (logBin M) t : ℝ) < (j : ℝ) + 1 := by
          have := (tuple_log t).1
          have := Real.log_le_log hp_pos (by exact_mod_cast h1.1 : (product t : ℝ) ≤ x)
          nlinarith
        have hle : index (logBin M) t ≤ j := by
          have : (index (logBin M) t : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; exact hlt
          exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
        exact h2 ⟨hle, h1.2⟩
      · positivity
      · exact le_rfl
    have hcount : ((highTerm q W B (logBin M) k c j : ℕ) : ℝ) =
        ∑ t : Tuple W B k,
          if index (logBin M) t ≤ j ∧ product t % q = c % q then ((index (logBin M) t + k : ℕ) : ℝ) else 0 := by
      unfold highTerm Qsum Psum
      push_cast
      simp_rw [count_tuples]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [← add_mul, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hi : index (logBin M) t ≤ j
      · rw [Finset.sum_eq_single (index (logBin M) t)]
        · by_cases hmod : product t % q = c % q <;> simp [hi, hmod]
        · intro i _ hne
          split_ifs with h
          · exfalso; exact hne h.1.symm
          · rfl
        · intro hni
          exfalso; exact hni (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_eq_zero]
        · rw [ite_eq_right (fun h => False.elim (hi h.1))]
        · intro i hir
          have hir' := Finset.mem_range.mp hir
          rw [ite_eq_right]
          intro h; exact hi (h.1 ▸ Nat.lt_succ_iff.mp hir')
    have hpull : (∑ t : Tuple W B k,
          if product t ≤ x ∧ product t % q = c % q then (M : ℝ) * Real.log (product t) else 0) =
        ∑ t : Tuple W B k, (M : ℝ) * if product t ≤ x ∧ product t % q = c % q then Real.log (product t) else 0 :=
      Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [← hpull]
    exact hsup.trans hcount.symm.le

theorem short_bounds {q W B M c x j : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
    (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hc : c.Coprime q) (hj7 : 7 ≤ j)
    (hx_lo : Real.exp ((j : ℝ) / M) ≤ x) (hx_hi : Real.log (x : ℝ) < ((j : ℝ) + 1) / M) :
    let L := fun k => lowTerm q wheel B (logBin M) k c j
    let U := fun k => highTerm q wheel B (logBin M) k c j
    ((420 * (L 1 : ℤ) - 210 * U 2 + 140 * L 3 - 105 * U 4 + 84 * L 5 - 70 * U 6 + 60 * L 7 : ℤ) : ℝ) ≤
      420 * (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), short W B n ∧
    420 * (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), short W B n ≤
      ((420 * (U 1 : ℤ) - 210 * L 2 + 140 * U 3 - 105 * L 4 + 84 * U 5 - 70 * L 6 + 60 * U 7 : ℤ) : ℝ) := by
  have hcnt : ∀ k, lowTerm q W B (logBin M) k c j = lowTerm q wheel B (logBin M) k c j ∧
      highTerm q W B (logBin M) k c j = highTerm q wheel B (logBin M) k c j := by
    intro k
    unfold lowTerm highTerm Qsum Psum
    constructor
    · refine sum_congr rfl fun i _ => ?_
      rw [count_eq_wheel_of_coprime q W B hWeq _ _ _ _ hc]
    · congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [count_eq_wheel_of_coprime q W B hWeq _ _ _ _ hc]
      · congr 1; refine sum_congr rfl fun i _ => ?_
        rw [count_eq_wheel_of_coprime q W B hWeq _ _ _ _ hc]
  have hb (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
      ((lowTerm q wheel B (logBin M) k c j : ℕ) : ℝ) ≤
        (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q),
          Real.log n * (atoms W B ^ k) n ∧
      (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q),
          Real.log n * (atoms W B ^ k) n ≤
        ((highTerm q wheel B (logBin M) k c j : ℕ) : ℝ) := by
    have := weighted_power_bounds (q := q) (W := W) (B := B) (M := M) (k := k) (c := c) (x := x) (j := j)
      hM hB hk1 (hk7.trans hj7) hx_lo hx_hi
    rwa [(hcnt k).1, (hcnt k).2] at this
  have h1 := hb 1 (by decide) (by decide)
  have h2 := hb 2 (by decide) (by decide)
  have h3 := hb 3 (by decide) (by decide)
  have h4 := hb 4 (by decide) (by decide)
  have h5 := hb 5 (by decide) (by decide)
  have h6 := hb 6 (by decide) (by decide)
  have h7 := hb 7 (by decide) (by decide)
  have hshort : 420 * (M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = c % q), short W B n =
      420 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 1) n) -
      210 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 2) n) +
      140 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 3) n) -
      105 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 4) n) +
      84 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 5) n) -
      70 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 6) n) +
      60 * ((M : ℝ) * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), Real.log n * (atoms W B ^ 7) n) := by
    unfold short
    simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num
    ring
  dsimp only
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, hshort]

end Bmor10797aCore.ShortMass
end
noncomputable section
namespace Bmor10797aCore.Stage3Bridge
open Finset Bmor10797aCore.ShortMass Bmor10797aCore.Edges
open Bmor10797aConv

def extractByte27 (N l z : ℕ) : ℕ :=
  Nat.land (z >>> (8 * l)) (fastOnes 27 N * 255)

theorem extractByte27_sound (N l : ℕ) (c0 c1 c2 : ℕ → ℕ) (hl : l < 3)
    (hc0 : ∀ j < N, c0 j < 256) (hc1 : ∀ j < N, c1 j < 256) (hc2 : ∀ j < N, c2 j < 256) :
    extractByte27 N l (word (2 ^ 27) N (fun j => c0 j + 2 ^ 8 * c1 j + 2 ^ 16 * c2 j)) =
      word (2 ^ 27) N (fun j => match l with | 0 => c0 j | 1 => c1 j | _ => c2 j) :=
  extractByte27_eq N l c0 c1 c2 hl hc0 hc1 hc2

theorem lanes_lt_of_mask (w s N z : ℕ) (hs : s ≤ w) (hw0 : 0 < w)
    (hm : Nat.land z (fastOnes w N * (2 ^ s - 1)) = z) :
    z < 2 ^ (w * N) ∧ ∀ i < N, lane w i z < 2 ^ s := by
  have hmask_lt : ∀ _j < N, (2 ^ s - 1) < 2 ^ w := fun _ _ =>
    Nat.sub_lt (by positivity) (by decide) |>.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hmask_word : fastOnes w N * (2 ^ s - 1) = word (2 ^ w) N (fun _ => 2 ^ s - 1) := by
    rw [fastOnes_eq]; simp only [word, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hzb : z < 2 ^ (w * N) := by
    rw [← hm, hmask_word]
    have h1 := Nat.and_le_right (n := z) (m := word (2 ^ w) N (fun _ => 2 ^ s - 1))
    have h2 := word_bound (2 ^ w) N (fun _ => 2 ^ s - 1) (by positivity) hmask_lt
    rw [← pow_mul] at h2
    exact lt_of_le_of_lt (by simpa [nat_land_eq_and] using h1) h2
  refine ⟨hzb, fun i hi => ?_⟩
  have hlane_lt : lane w i z < 2 ^ w := by unfold lane; exact Nat.mod_lt _ (by positivity)
  have hbit : ∀ b, (lane w i z).testBit b = (lane w i z &&& (2 ^ s - 1)).testBit b := by
    intro b
    rw [Nat.testBit_and]
    by_cases hbw : b < w
    · have ht_lt : w * i + b < w * N := by nlinarith
      have hmask_b : (word (2 ^ w) N (fun _ => 2 ^ s - 1)).testBit (w * i + b) = (2 ^ s - 1).testBit b := by
        rw [Bmor10797aCore.word_testBit w N _ hmask_lt (w * i + b), ite_eq_left ht_lt]
        have hdiv : (w * i + b) / w = i := by
          rw [add_comm, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hbw, zero_add]
        have hmod : (w * i + b) % w = b := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
        rw [hmod]
      have hz_and : z.testBit (w * i + b) = (z.testBit (w * i + b) && (2 ^ s - 1).testBit b) := by
        conv_lhs => rw [← hm, nat_land_eq_and]
        rw [Nat.testBit_and, hmask_word, hmask_b]
      have hl_b : (lane w i z).testBit b = z.testBit (w * i + b) := by
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_true hbw, Bool.true_and, Nat.testBit_shiftRight, Nat.add_comm]
      rw [hl_b]
      exact hz_and
    · have hl_f : (lane w i z).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlane_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hl_f, Bool.false_and]
  have heq : lane w i z = lane w i z &&& (2 ^ s - 1) := Nat.eq_of_testBit_eq hbit
  have hle : lane w i z ≤ 2 ^ s - 1 := by
    rw [heq]; exact Nat.and_le_right
  have hpos2s : 0 < 2 ^ s := by positivity
  omega

theorem sliceWord_eq (w len shift nNodes : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < len, f i < 2 ^ w) (hfit : shift + nNodes ≤ len) :
    Nat.land ((word (2 ^ w) len f) >>> (w * shift)) ((1 <<< (w * nNodes)) - 1) =
      word (2 ^ w) nNodes (fun idx => f (shift + idx)) := by
  have hsplit : word (2 ^ w) len f = word (2 ^ w) shift f + 2 ^ (w * shift) * word (2 ^ w) (len - shift) (fun t => f (shift + t)) := by
    have := word_split (2 ^ w) shift (len - shift) f
    rw [show shift + (len - shift) = len by omega] at this
    simpa [pow_mul] using this
  have hlo : word (2 ^ w) shift f < 2 ^ (w * shift) := by
    have := word_bound (2 ^ w) shift f (by positivity) fun i hi => hf i (by omega)
    simpa [← pow_mul] using this
  have hdiv : (word (2 ^ w) len f) >>> (w * shift) = word (2 ^ w) (len - shift) (fun t => f (shift + t)) := by
    rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.mul_comm (2 ^ (w * shift)), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv, nat_land_eq_and, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hmod := word_mod_div (2 ^ w) nNodes (len - shift) (fun t => f (shift + t)) (by positivity)
    (fun i hi => hf (shift + i) (by omega)) (by omega)
  rw [pow_mul]
  exact hmod.1

theorem scaleAdd_word (w nNodes a z1 z2 : ℕ) (f1 f2 : ℕ → ℕ)
    (hz1 : z1 = word (2 ^ w) nNodes f1) (hz2 : z2 = word (2 ^ w) nNodes f2) :
    a * z1 + z2 = word (2 ^ w) nNodes (fun i => a * f1 i + f2 i) := by
  rw [hz1, hz2]
  simp only [word, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem scaleAdd3_word (w nNodes Q0 winBase : ℕ) (f1 f2 : ℕ → ℕ) :
    fastOnes w nNodes * Q0 + winBase * word (2 ^ w) nNodes f1 + word (2 ^ w) nNodes f2 =
      word (2 ^ w) nNodes (fun idx => Q0 + winBase * f1 idx + f2 idx) := by
  have hones : fastOnes w nNodes * Q0 = word (2 ^ w) nNodes (fun _ => Q0) := by
    rw [fastOnes_eq]
    simp only [word, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hones, add_assoc, scaleAdd_word w nNodes winBase _ _ f1 f2 rfl rfl, word_add]
  apply word_congr; intro idx _; ring

theorem window_sums_eq (kFold offK winBase lenWin s nNodes : ℕ)
    (f : ℕ → ℕ) (hf27 : ∀ i, f i < 2 ^ 27)
    (hpref_lo : ∀ i < offK, f i = 0)
    (hoff : offK ≤ winBase) (hfitK : winBase - offK ≤ 2 ^ kFold)
    (hPQ_cap1 : ∑ i ∈ range (2 ^ kFold), (if offK + i < winBase then f (offK + i) else 0) < 2 ^ 54)
    (hPQ_cap2 : ∑ i ∈ range (2 ^ kFold), i * (if offK + i < winBase then f (offK + i) else 0) < 2 ^ 54)
    (hPS_cap : ∀ t < lenWin, ∑ r ∈ range (t + 1), f (winBase + r) < 2 ^ 54)
    (hRS_cap : ∀ t < lenWin, ∑ r ∈ range (t + 1), r * f (winBase + r) < 2 ^ 54)
    (hfitS : s + nNodes ≤ lenWin) (hlenW : lenWin = 2 ^ 16) :
    let prefWord := word (2 ^ 27) (2 ^ kFold) (fun i => if offK + i < winBase then f (offK + i) else 0)
    let winWord := word (2 ^ 27) lenWin (fun i => f (winBase + i))
    let pq := foldPQ 27 kFold prefWord
    let P0 := pq.1
    let Q0 := offK * P0 + pq.2
    let win54 := widenWord 27 54 16 winWord
    let ps54 := prefixSum 54 lenWin win54
    let rs54 := prefixSum 54 lenWin (bitMul 54 16 lenWin win54)
    let ps80 := widenWord 54 80 16 ps54
    let rs80 := widenWord 54 80 16 rs54
    let pWin := fastOnes 80 nNodes * P0 + Nat.land (ps80 >>> (80 * s)) ((1 <<< (80 * nNodes)) - 1)
    let qWin := fastOnes 80 nNodes * Q0 + winBase * Nat.land (ps80 >>> (80 * s)) ((1 <<< (80 * nNodes)) - 1) +
      Nat.land (rs80 >>> (80 * s)) ((1 <<< (80 * nNodes)) - 1)
    (pWin = word (2 ^ 80) nNodes (fun idx => ∑ i ∈ range (winBase + s + idx + 1), f i) ∧
     qWin = word (2 ^ 80) nNodes (fun idx => ∑ i ∈ range (winBase + s + idx + 1), i * f i)) := by
  dsimp only
  let g : ℕ → ℕ := fun i => if offK + i < winBase then f (offK + i) else 0
  have hg27 : ∀ i < 2 ^ kFold, g i < 2 ^ 27 := fun i _ => by
    dsimp [g]; split_ifs
    · exact hf27 _
    · positivity
  have hcap2 : ∑ i ∈ range (2 ^ kFold), i * g i < 2 ^ (2 * 27) := by
    have hsum_eq : ∑ i ∈ range (2 ^ kFold), i * g i =
        ∑ i ∈ range (2 ^ kFold), (if offK + i < winBase then i * f (offK + i) else 0) :=
      Finset.sum_congr rfl fun i _ => by dsimp [g]; split_ifs <;> ring
    rw [hsum_eq]
    simpa [mul_two] using hPQ_cap2
  have hpq := foldPQ_eq 27 kFold (word (2 ^ 27) (2 ^ kFold) g) g hg27
    (by simpa [mul_two] using hPQ_cap1) hcap2 rfl
  have hP0_eq : (foldPQ 27 kFold (word (2 ^ 27) (2 ^ kFold) g)).1 = ∑ i ∈ range winBase, f i := by
    rw [hpq]
    have hsplit : winBase = offK + (winBase - offK) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have hz1 : (∑ i ∈ range offK, f i) = 0 :=
      Finset.sum_eq_zero fun i hi => hpref_lo i (Finset.mem_range.mp hi)
    rw [hz1, zero_add]
    have hsum_k : (∑ i ∈ range (2 ^ kFold), g i) = ∑ i ∈ range (winBase - offK), f (offK + i) := by
      have hsp : 2 ^ kFold = (winBase - offK) + (2 ^ kFold - (winBase - offK)) := by omega
      rw [hsp, Finset.sum_range_add]
      have hz2 : (∑ i ∈ range (2 ^ kFold - (winBase - offK)), g ((winBase - offK) + i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by dsimp [g]; rw [ite_eq_right (by intro h; omega)]
      rw [hz2, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      dsimp [g]; rw [ite_eq_left (by omega)]
    exact hsum_k
  have hQ0_eq : offK * (foldPQ 27 kFold (word (2 ^ 27) (2 ^ kFold) g)).1 +
      (foldPQ 27 kFold (word (2 ^ 27) (2 ^ kFold) g)).2 = ∑ i ∈ range winBase, i * f i := by
    rw [hpq]
    have hsplit : winBase = offK + (winBase - offK) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have hz1 : (∑ i ∈ range offK, i * f i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hpref_lo i (Finset.mem_range.mp hi), mul_zero]
    rw [hz1, zero_add]
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsp : 2 ^ kFold = (winBase - offK) + (2 ^ kFold - (winBase - offK)) := by omega
    rw [hsp, Finset.sum_range_add]
    have hz2 : (∑ i ∈ range (2 ^ kFold - (winBase - offK)),
        (offK * g ((winBase - offK) + i) + ((winBase - offK) + i) * g ((winBase - offK) + i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp [g]; rw [ite_eq_right (by intro h; omega)]; simp
    rw [hz2, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    dsimp [g]; rw [ite_eq_left (by omega)]; ring
  have hw54 : widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i))) =
      word (2 ^ 54) (2 ^ 16) (fun i => f (winBase + i)) := by
    rw [hlenW]
    exact widenWord_eq 27 54 16 _ (fun i => f (winBase + i)) (by decide) (fun i _ => hf27 _) rfl
  have hbm54 : bitMul 54 16 lenWin (widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i)))) =
      word (2 ^ 54) (2 ^ 16) (fun i => i * f (winBase + i)) := by
    rw [hw54, hlenW]
    exact bitMul_eq 54 16 (2 ^ 16) _ (fun i => f (winBase + i)) le_rfl
      (fun i _ => lt_trans (hf27 _) (Nat.pow_lt_pow_right (by decide) (by decide))) rfl
  let pFn : ℕ → ℕ := fun t => ∑ r ∈ range (t + 1), f (winBase + r)
  let rFn : ℕ → ℕ := fun t => ∑ r ∈ range (t + 1), r * f (winBase + r)
  have hps54 : prefixSum 54 lenWin (widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i)))) =
      word (2 ^ 54) (2 ^ 16) pFn := by
    rw [hw54, hlenW]
    exact prefixSum_eq 54 (2 ^ 16) _ _ (fun t ht => hPS_cap t (hlenW ▸ ht)) rfl
  have hrs54 : prefixSum 54 lenWin (bitMul 54 16 lenWin (widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i))))) =
      word (2 ^ 54) (2 ^ 16) rFn := by
    rw [hbm54, hlenW]
    exact prefixSum_eq 54 (2 ^ 16) _ _ (fun t ht => hRS_cap t (hlenW ▸ ht)) rfl
  have hps80 : widenWord 54 80 16 (prefixSum 54 lenWin (widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i))))) =
      word (2 ^ 80) (2 ^ 16) pFn := by
    rw [hps54]
    exact widenWord_eq 54 80 16 _ pFn (by decide) (fun t ht => hPS_cap t (hlenW ▸ ht)) rfl
  have hrs80 : widenWord 54 80 16 (prefixSum 54 lenWin (bitMul 54 16 lenWin (widenWord 27 54 16 (word (2 ^ 27) lenWin (fun i => f (winBase + i)))))) =
      word (2 ^ 80) (2 ^ 16) rFn := by
    rw [hrs54]
    exact widenWord_eq 54 80 16 _ rFn (by decide) (fun t ht => hRS_cap t (hlenW ▸ ht)) rfl
  have hps_sl := sliceWord_eq 80 (2 ^ 16) s nNodes pFn
    (fun i hi => lt_trans (hPS_cap i (hlenW ▸ hi)) (Nat.pow_lt_pow_right (by decide) (by decide))) (by omega)
  have hrs_sl := sliceWord_eq 80 (2 ^ 16) s nNodes rFn
    (fun i hi => lt_trans (hRS_cap i (hlenW ▸ hi)) (Nat.pow_lt_pow_right (by decide) (by decide))) (by omega)
  have hones : ∀ c : ℕ, fastOnes 80 nNodes * c = word (2 ^ 80) nNodes (fun _ => c) := by
    intro c; rw [fastOnes_eq]; simp only [word, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hps80, hrs80, hps_sl, hrs_sl]
  constructor
  · rw [hP0_eq, hones, word_add]
    apply word_congr; intro idx _
    rw [show winBase + s + idx + 1 = winBase + (s + idx + 1) by omega, Finset.sum_range_add]
  · rw [hQ0_eq, scaleAdd3_word 80 nNodes _ winBase (fun idx => pFn (s + idx)) (fun idx => rFn (s + idx))]
    apply word_congr; intro idx _
    dsimp only [pFn, rFn]
    have hsplit : (∑ i ∈ range (winBase + s + idx + 1), i * f i) =
        (∑ i ∈ range winBase, i * f i) + ∑ r ∈ range (s + idx + 1), (winBase + r) * f (winBase + r) := by
      rw [show winBase + s + idx + 1 = winBase + (s + idx + 1) by omega, Finset.sum_range_add]
    rw [hsplit]
    conv_lhs => rw [add_assoc]
    refine congrArg ((∑ i ∈ range winBase, i * f i) + ·) ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring

end Bmor10797aCore.Stage3Bridge
end
noncomputable section
namespace Bmor10797aCore.WheelSheets
open Finset Bmor10797aCore.LogShort Bmor10797aConv

abbrev cap : ℕ := 524288

def ones (w n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)

def strike (start size p : ℕ) : ℕ :=
  Nat.shiftLeft (ones (Nat.mul 8 p) (Nat.div (Nat.sub (Nat.add size p) 1) p))
    (Nat.mul 8 (Nat.mod (Nat.sub p (Nat.mod start p)) p))

def allowed (ps : List ℕ) (s n : ℕ) : ℕ :=
  let a := ones 8 n
  let h := ps.foldl (fun x p => Nat.lor x (strike s n p)) 0
  Nat.xor a (Nat.land a h)

def mask (l : List ℕ) : ℕ := allowed l 0 (Nat.add cap l.prod)

def portion (a p s n : ℕ) : ℕ :=
  let o := Nat.mod s p
  Nat.shiftRight (Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 (Nat.add o n))) 1)) (Nat.mul 8 o)

abbrev g1 : List ℕ := [31, 29, 23]
abbrev g2 : List ℕ := [19, 17, 13]
abbrev g3 : List ℕ := [11, 7, 5, 3, 2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a1 : {z : ℕ // z = mask g1} := by
  refine ⟨?v, ?eq⟩; case eq => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a2 : {z : ℕ // z = mask g2} := by
  refine ⟨?v, ?eq⟩; case eq => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a3 : {z : ℕ // z = mask g3} := by
  refine ⟨?v, ?eq⟩; case eq => reduce; rfl

noncomputable def segment (s n : ℕ) : ℕ :=
  if n ≤ cap then
    Nat.land (Nat.land (portion a1.val 20677 s n) (portion a2.val 4199 s n)) (portion a3.val 2310 s n)
  else 0

def sievedWord (s n : ℕ) : ℕ :=
  word (2 ^ 8) n (fun r => if (s + r).Coprime wheel then 1 else 0)

theorem ones_eq_word (w n : ℕ) (hw : 0 < w) :
    ones w n = word (2 ^ w) n (fun _ => 1) := by
  unfold ones
  change ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1) = word (2 ^ w) n (fun _ => 1)
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
  have hmul : word (2 ^ w) n (fun _ => 1) * (2 ^ w - 1) = 2 ^ (w * n) - 1 := by
    induction n with
    | zero => simp [word]
    | succ m ih =>
      rw [word, Finset.sum_range_succ, Nat.add_mul, one_mul]
      change word (2 ^ w) m (fun _ => 1) * (2 ^ w - 1) + (2 ^ w) ^ m * (2 ^ w - 1) = _
      rw [ih, Nat.mul_sub, Nat.mul_one, ← pow_succ]
      have h1 : 1 ≤ 2 ^ (w * m) := Nat.pow_pos (by positivity)
      have h0 : (2 ^ w) ^ m = 2 ^ (w * m) := by rw [← pow_mul]
      have hpow : (2 ^ w) ^ (m + 1) = 2 ^ (w * (m + 1)) := by rw [← pow_mul]
      have h2 : 2 ^ (w * m) ≤ 2 ^ (w * (m + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
  have hd : 0 < 2 ^ w - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hw.ne' (by decide))
  exact Nat.div_eq_of_eq_mul_left hd hmul.symm

theorem ones_testBit (w n t : ℕ) (hw : 0 < w) :
    (ones w n).testBit t = decide (t < w * n ∧ t % w = 0) := by
  rw [ones_eq_word w n hw]
  have h1 : ∀ _i < n, (1 : ℕ) < 2 ^ w := fun _ _ => Nat.one_lt_pow hw.ne' (by decide)
  rw [Bmor10797aCore.word_testBit w n _ h1 t]
  split_ifs with ht
  · have hmod : (1 : ℕ).testBit (t % w) = decide (t % w = 0) := by
      cases t % w with
      | zero => simp
      | succ k => simp [Nat.testBit_succ]
    rw [hmod]
    simp [ht]
  · simp [ht]

private theorem strike_zero_testBit (m p t : ℕ) (hp : 0 < p) :
    (strike 0 m p).testBit t = decide (t < 8 * p * ((m + p - 1) / p) ∧ t % (8 * p) = 0) := by
  unfold strike
  change ((ones (8 * p) ((m + p - 1) / p)) <<< (8 * ((p - 0 % p) % p))).testBit t =
    decide (t < 8 * p * ((m + p - 1) / p) ∧ t % (8 * p) = 0)
  have hsub : (p - 0 % p) % p = 0 := by simp
  rw [hsub, mul_zero, Nat.shiftLeft_zero]
  exact ones_testBit (8 * p) ((m + p - 1) / p) t (by positivity)

private theorem foldl_lor_testBit (ps : List ℕ) (m t : ℕ) (hp : ∀ p ∈ ps, 0 < p)
    (ht8 : t % 8 = 0) (htm : t < 8 * m) :
    (ps.foldl (fun x p => Nat.lor x (strike 0 m p)) 0).testBit t =
      decide (∃ p ∈ ps, p ∣ (t / 8)) := by
  have hgen : ∀ (l : List ℕ) (init : ℕ), (∀ p ∈ l, 0 < p) →
      (l.foldl (fun x p => Nat.lor x (strike 0 m p)) init).testBit t =
        (init.testBit t || decide (∃ p ∈ l, p ∣ (t / 8))) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons p l ih =>
      intro init hl
      have hp0 := hl p (List.mem_cons_self)
      rw [List.foldl_cons, ih _ (fun r hr => hl r (List.mem_cons_of_mem p hr)),
        nat_lor_eq_or, Nat.testBit_or, strike_zero_testBit m p t hp0]
      have hst : decide (t < 8 * p * ((m + p - 1) / p) ∧ t % (8 * p) = 0) = decide (p ∣ (t / 8)) := by
        have ht_eq : 8 * (t / 8) = t := by
          have := Nat.div_add_mod t 8
          rw [ht8, add_zero] at this; exact this
        have hlt_m : t / 8 < m := by
          rw [← ht_eq] at htm; exact (Nat.mul_lt_mul_left (by decide : 0 < 8)).mp htm
        have hdvd_eq : t % (8 * p) = 0 ↔ p ∣ (t / 8) := by
          rw [← Nat.dvd_iff_mod_eq_zero]
          conv_lhs => rw [← ht_eq]
          exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [mul_assoc] at hk; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hk⟩,
            fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩⟩
        have hlt_bnd : p ∣ (t / 8) → t < 8 * p * ((m + p - 1) / p) := by
          intro hpd
          have : (t / 8) / p < (m + p - 1) / p := by
            rw [Nat.div_lt_iff_lt_mul hp0]
            have h1 := Nat.lt_div_mul_add hp0 (a := m + p - 1)
            have hm1 : (t / 8) / p * p = t / 8 := Nat.div_mul_cancel hpd
            omega
          have h1 : t / 8 < p * ((m + p - 1) / p) := by
            rw [← Nat.div_mul_cancel hpd, Nat.mul_comm]
            exact Nat.mul_lt_mul_left hp0 |>.mpr this
          rw [← ht_eq, mul_assoc]
          exact Nat.mul_lt_mul_left (by decide : 0 < 8) |>.mpr h1
        rw [decide_eq_decide]
        exact ⟨fun h => hdvd_eq.mp h.2, fun h => ⟨hlt_bnd h, hdvd_eq.mpr h⟩⟩
      rw [hst]
      simp [Bool.or_assoc, exists_eq_or_imp]
  rw [hgen ps 0 hp, Nat.zero_testBit, Bool.false_or]

theorem allowed_zero_testBit (l : List ℕ) (m t : ℕ) (hpr : ∀ p ∈ l, p.Prime) :
    (allowed l 0 m).testBit t = decide (t < 8 * m ∧ t % 8 = 0 ∧ (t / 8).Coprime l.prod) := by
  unfold allowed
  rw [nat_xor_eq_xor, nat_land_eq_and, Nat.testBit_xor, Nat.testBit_and, ones_testBit 8 m t (by decide)]
  by_cases ht : t < 8 * m ∧ t % 8 = 0
  · simp only [ht.1, ht.2, and_self, decide_true, Bool.true_and]
    rw [foldl_lor_testBit l m t (fun p hp => (hpr p hp).pos) ht.2 ht.1]
    have hcop : ¬ (∃ p ∈ l, p ∣ (t / 8)) ↔ (t / 8).Coprime l.prod := by
      induction l with
      | nil => simp
      | cons p l ih =>
        have hp := hpr p (List.mem_cons_self)
        have ih' := ih (fun r hr => hpr r (List.mem_cons_of_mem p hr))
        rw [List.prod_cons, Nat.coprime_mul_iff_right, ← ih']
        have hc : (t / 8).Coprime p ↔ ¬ p ∣ (t / 8) := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
        rw [hc]
        simp only [List.mem_cons, exists_eq_or_imp, not_or]
    have hxor : ∀ b : Bool, (true ^^ b) = !b := by intro b; cases b <;> rfl
    rw [hxor]
    simp only [true_and]
    by_cases hcop' : (t / 8).Coprime l.prod
    · have hc1 : ¬ (∃ p ∈ l, p ∣ t / 8) := hcop.mpr hcop'
      rw [decide_eq_false hc1, decide_eq_true hcop']; rfl
    · have hc1 : ∃ p ∈ l, p ∣ t / 8 := by by_contra h'; exact hcop' (hcop.mp h')
      rw [decide_eq_true hc1, decide_eq_false hcop']; rfl
  · have ht_f : decide (t < 8 * m ∧ t % 8 = 0) = false := decide_eq_false ht
    have hfalse : decide (t < 8 * m ∧ t % 8 = 0 ∧ (t / 8).Coprime l.prod) = false :=
      decide_eq_false (fun h => ht ⟨h.1, h.2.1⟩)
    rw [ht_f, Bool.false_and, Bool.false_xor, hfalse]

theorem portion_mask_testBit (l : List ℕ) (s n t : ℕ) (hn : n ≤ cap) (hpr : ∀ p ∈ l, p.Prime) :
    (portion (mask l) l.prod s n).testBit t =
      decide (t < 8 * n ∧ t % 8 = 0 ∧ (s + t / 8).Coprime l.prod) := by
  unfold portion mask
  change ((allowed l 0 (cap + l.prod) &&& ((1 <<< (8 * (s % l.prod + n))) - 1)) >>> (8 * (s % l.prod))).testBit t = _
  have hprod_pos : 0 < l.prod := List.prod_pos (fun p hp => (hpr p hp).pos)
  let o := s % l.prod
  have ho_lt : o < l.prod := Nat.mod_lt s hprod_pos
  change ((allowed l 0 (cap + l.prod) &&& ((1 <<< (8 * (o + n))) - 1)) >>> (8 * o)).testBit t = _
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, allowed_zero_testBit l (cap + l.prod) (8 * o + t) hpr]
  by_cases htn : t < 8 * n
  · have hlt_m : 8 * o + t < 8 * (o + n) := by omega
    have hlt_cap : 8 * o + t < 8 * (cap + l.prod) := by omega
    have hmod8 : (8 * o + t) % 8 = t % 8 := by rw [Nat.mul_add_mod]
    have hdiv8 : (8 * o + t) / 8 = o + t / 8 := by rw [Nat.mul_add_div (by decide)]
    have hcop_eq : (o + t / 8).Coprime l.prod ↔ (s + t / 8).Coprime l.prod := by
      have hmeq : (o + t / 8) % l.prod = (s + t / 8) % l.prod := by
        dsimp [o]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [Nat.Coprime]
      rw [Nat.gcd_comm (o + t / 8), Nat.gcd_rec, hmeq, ← Nat.gcd_rec, Nat.gcd_comm]
    simp [htn, hlt_m, hlt_cap, hmod8, hdiv8, hcop_eq]
  · have hge : ¬ (8 * o + t < 8 * (o + n)) := by omega
    simp [htn, hge]

theorem segment_eq_sieved (s n : ℕ) (hn : n ≤ cap) : segment s n = sievedWord s n := by
  unfold segment
  rw [ite_eq_left hn, a1.prop, a2.prop, a3.prop]
  apply Nat.eq_of_testBit_eq; intro t
  rw [nat_land_eq_and, nat_land_eq_and, Nat.testBit_and, Nat.testBit_and]
  have hp1 : ∀ p ∈ g1, p.Prime := by decide +kernel
  have hp2 : ∀ p ∈ g2, p.Prime := by decide +kernel
  have hp3 : ∀ p ∈ g3, p.Prime := by decide +kernel
  have hg1p : g1.prod = 20677 := by decide
  have hg2p : g2.prod = 4199 := by decide
  have hg3p : g3.prod = 2310 := by decide
  have hwheel : g1.prod * g2.prod * g3.prod = wheel := by decide
  rw [← hg1p, ← hg2p, ← hg3p]
  rw [portion_mask_testBit g1 s n t hn hp1, portion_mask_testBit g2 s n t hn hp2,
    portion_mask_testBit g3 s n t hn hp3]
  unfold sievedWord
  have h1 : ∀ r < n, (if (s + r).Coprime wheel then 1 else 0) < 2 ^ 8 := fun _ _ => by split_ifs <;> decide
  rw [Bmor10797aCore.word_testBit 8 n _ h1 t]
  by_cases ht : t < 8 * n ∧ t % 8 = 0
  · rw [ite_eq_left ht.1]
    have ht1 : decide (t < 8 * n ∧ t % 8 = 0 ∧ (s + t / 8).Coprime g1.prod) = decide ((s + t / 8).Coprime g1.prod) := by
      simp [ht.1, ht.2]
    have ht2 : decide (t < 8 * n ∧ t % 8 = 0 ∧ (s + t / 8).Coprime g2.prod) = decide ((s + t / 8).Coprime g2.prod) := by
      simp [ht.1, ht.2]
    have ht3 : decide (t < 8 * n ∧ t % 8 = 0 ∧ (s + t / 8).Coprime g3.prod) = decide ((s + t / 8).Coprime g3.prod) := by
      simp [ht.1, ht.2]
    rw [ht1, ht2, ht3, ht.2]
    by_cases hcop : (s + t / 8).Coprime wheel
    · have hc1 : (s + t / 8).Coprime g1.prod := hcop.coprime_dvd_right (hwheel ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hc2 : (s + t / 8).Coprime g2.prod := hcop.coprime_dvd_right (hwheel ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hc3 : (s + t / 8).Coprime g3.prod := hcop.coprime_dvd_right (hwheel ▸ dvd_mul_left _ _)
      rw [ite_eq_left hcop, decide_eq_true hc1, decide_eq_true hc2, decide_eq_true hc3]
      rfl
    · have hnot : ¬ ((s + t / 8).Coprime g1.prod ∧ (s + t / 8).Coprime g2.prod ∧ (s + t / 8).Coprime g3.prod) := by
        rintro ⟨hc1, hc2, hc3⟩
        exact hcop (hwheel ▸ ((hc1.mul_right hc2).mul_right hc3))
      rw [ite_eq_right hcop, Nat.zero_testBit]
      by_cases h1' : (s + t / 8).Coprime g1.prod <;> by_cases h2' : (s + t / 8).Coprime g2.prod <;>
        by_cases h3' : (s + t / 8).Coprime g3.prod <;> simp_all
  · have hnt : ¬ t < 8 * n ∨ ¬ t % 8 = 0 := not_and_or.mp ht
    rcases hnt with hge | hm
    · simp [hge]
    · have h0 : ∀ r : ℕ, (if (s + r).Coprime wheel then 1 else 0).testBit (t % 8) = false := by
        intro r; split_ifs
        · cases hk : t % 8 with
          | zero => exact False.elim (hm hk)
          | succ k => simp [Nat.testBit_succ]
        · exact Nat.zero_testBit _
      rw [h0]; split_ifs <;> simp [hm]

end Bmor10797aCore.WheelSheets
end
