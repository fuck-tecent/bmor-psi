import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Bins
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Wheel
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Analytic
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.RegistersD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.FastEndAndPins3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.AlgebraCyclicB

-- ============================================================================
-- 1. SharpLongW: Wheel-generalized LongSum + Sharp Bounds (covers q=43,47 too!)
-- ============================================================================
namespace PrimeAP.SharpLongW
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.LogSplit
open PrimePowerAP.WheelCertificate PrimePowerAP.Long PrimePowerAP.Density
open PrimePowerAP.SharpLong PrimePowerAP.BinTransfer PrimeAP.Registers3
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable def psi3 (q a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1) with Nat.mod k q = Nat.mod a q, ArithmeticFunction.vonMangoldt k

theorem psi3_mono (q a : ℕ) : Monotone (psi3 q a) := by
  intro l n hln
  unfold psi3
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg

theorem interpolate3 (C : ℝ) (hC : 0 < C) (q a l n u : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (lower : (u : ℝ) / q.totient - (l : ℝ) / (C * Real.log (u : ℝ)) ≤ psi3 q a l)
    (upper : psi3 q a u ≤ (l : ℝ) / q.totient + (l : ℝ) / (C * Real.log (u : ℝ))) :
    |psi3 q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
  have hn : 1 < n := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlnR : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ u := by exact_mod_cast hnu
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hden : 0 < C * Real.log (n : ℝ) := by positivity
  have hden' : C * Real.log (n : ℝ) ≤ C * Real.log (u : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hnR]) hnuR) hC.le
  have budget : (l : ℝ) / (C * Real.log (u : ℝ)) ≤ (n : ℝ) / (C * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain := div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  have highMain := div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower, psi3_mono q a hln, highMain, budget]
  · linarith only [upper, psi3_mono q a hnu, lowMain, budget]

def multsW (q W B x d a : ℕ) : Finset ℕ :=
  (Ioc B (x / d)).filter (fun m => m.Coprime W ∧ Nat.mod (d * m) q = a)

private theorem coprime_of_mod_eq {n q a : ℕ} (hmod : Nat.mod n q = a) (ha : a.Coprime q) :
    n.Coprime q := by
  change Nat.gcd n q = 1
  change n % q = a at hmod
  rw [Nat.gcd_comm n q, Nat.gcd_rec q n, hmod]
  exact ha

theorem sum_eqW {q W B a x : ℕ} (hB : 0 < B) (ha : a.Coprime q)
    (hW : W = wheel ∨ W = wheel * q) :
    (∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long B n) =
      ∑ d ∈ divsW W B x, (μ d : ℝ) * ∑ m ∈ multsW q W B x d a, Real.log (d * m : ℕ) := by
  classical
  have hwd : wheel ∣ W := by
    rcases hW with rfl | rfl
    · exact dvd_refl _
    · exact dvd_mul_right _ _
  let rows := (range (x + 1)).filter (fun n => Nat.mod n q = a)
  let pairs := rows.biUnion (factors B)
  let wt := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1 * dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divsW W B x ∧ dm.2 ∈ multsW q W B x dm.1 a := by
    obtain ⟨d, m⟩ := dm
    change (d, m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion, rows, mem_filter, mem_range, factors, Nat.mem_divisorsAntidiagonal,
      divsW, dividersW, multsW, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx, hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d * B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m * d ≤ x := by rw [Nat.mul_comm]; omega
      have hcop : (d * m).Coprime q := coprime_of_mod_eq hr ha
      have hdq : d.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).1
      have hmq : m.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).2
      have hdW : d.Coprime W := by
        rcases hW with rfl | rfl
        · exact hd
        · exact hd.mul_right hdq
      have hmW : m.Coprime W := by
        rcases hW with rfl | rfl
        · exact hc
        · exact hc.mul_right hmq
      exact ⟨⟨⟨hdpos, (Nat.le_div_iff_mul_le hB).mpr hdx⟩, hdW⟩,
        ⟨⟨hm, (Nat.le_div_iff_mul_le hdpos).mpr hmx⟩, hmW, hr⟩⟩
    · rintro ⟨⟨⟨hdp, hdx⟩, hdW⟩, ⟨⟨hm, hmx⟩, hmW, hr⟩⟩
      have pos : 0 < d * m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0 < d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d * m, ⟨by omega, hr⟩, ⟨rfl, pos.ne'⟩, hm,
        Nat.Coprime.coprime_dvd_right hwd hdW, Nat.Coprime.coprime_dvd_right hwd hmW⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, wt dm := by simp_rw [Long.mass_eq]; rfl
    _ = ∑ dm ∈ pairs, wt dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divsW W B x, ∑ m ∈ multsW q W B x d a, wt (d, m) :=
      sum_finset_product pairs (divsW W B x) (fun d => multsW q W B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl

private theorem inverseW (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  change (d * (u : ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast (n := q) (a := d * (u : ZMod q).val), Nat.cast_mul, ZMod.natCast_zmod_val]
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  rw [eu, ZMod.val_natCast_of_lt a.isLt]

theorem rowW {q W B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hW1 : 1 < W) (hdiv : q ∣ W)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q W ρ E) (hB : 0 < B)
    (ep : AtEndpoint q W ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) (hd : d ∈ divsW W B x) :
    |(∑ m ∈ multsW q W B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv hcW
  obtain ⟨r, hr, hmod⟩ := inverseW q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : Nat.mod (d * m) q = a ↔ Nat.mod m q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change Nat.mod (d * m) q = Nat.mod (d * r.val) q ↔ Nat.mod m q = Nat.mod r.val q at h
    simpa only [hmod, mod_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := SharpLong.weight (w := W) hW1 r.isLt hr den ep hE he hD bp bound
    (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := (div_pos_iff_of_pos_right dp).mp (bp.trans_le bound)
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
  unfold multsW
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime W ∧ Nat.mod m q = r.val
  · rw [ite_eq_left ⟨hgood.1, (congruence m).mpr hgood.2⟩]
    change Real.log (d : ℝ) + Real.log (m : ℝ) =
      (Real.log (d : ℝ) + Real.log (m : ℝ)) * (if m.Coprime W ∧ Nat.mod m q = r.val then 1 else 0)
    rw [ite_eq_left hgood, mul_one]
  · rw [ite_eq_right (fun p => hgood ⟨p.1, (congruence m).mp p.2⟩)]
    change 0 = (Real.log (d : ℝ) + Real.log (m : ℝ)) * (if m.Coprime W ∧ Nat.mod m q = r.val then 1 else 0)
    rw [ite_eq_right hgood, mul_zero]

theorem totalW {q W B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hW1 : 1 < W) (hdiv : q ∣ W)
    (hW : W = wheel ∨ W = wheel * q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q W ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q W ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long B n) -
      ρ * ∑ d ∈ divsW W B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivsW W B x).card : ℝ) * (D * Real.log x) := by
  rw [sum_eqW hB hc hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D * Real.log x := mul_nonneg (by linarith only [he, hE, hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divsW W B x, |(μ d : ℝ) * (∑ m ∈ multsW q W B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divsW W B x, (if μ d ≠ 0 then (D * Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := rowW hq hW1 hdiv ha hc den hB ep hE he hD hx power hd
        rw [ite_eq_left hz, show (μ d : ℝ) * (∑ m ∈ multsW q W B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) = (μ d : ℝ) * ((∑ m ∈ multsW q W B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

theorem sharp_boundsW {R : ℕ+} {q W B x a j : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hW1 : 1 < W)
    (hdiv : q ∣ W) (hW : W = wheel ∨ W = wheel * q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q W ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q W ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) (hprod : x < (B + 1) * (B + 1))
    (hcap : x < 43 ^ (terms + 1)) {bin : ℕ → ℕ} (good : binGood R B bin)
    (jl : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let center := ρ * ∑ d ∈ divsW W B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivsW W B x).card : ℝ) * (D * Real.log x)
    ShortMass.bound R false q B bin a j + center - err ≤ psi3 q a x ∧
      psi3 q a x ≤ ShortMass.bound R true q B bin a j + center + err + 13 * Real.log x := by
  intro center err
  have hb := ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => Nat.mod n q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := totalW hq hW1 hdiv hW ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [mod_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi3 q a x ∧ psi3 q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [mod_of_lt ha] at hb
  change ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end PrimeAP.SharpLongW

-- ============================================================================
-- 2. NodeCert3 & CellCheck3
-- ============================================================================
namespace PrimeAP.NodeCert3
open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer PrimePowerAP.Long
open PrimeAP.Registers3 PrimeAP.SharpLongW
open scoped ArithmeticFunction.Moebius

abbrev cap : ℕ := 1000000000

def enclosure3 (q j nz : ℕ) (s c : Box) : Box :=
  let f : ℤ := PrimeAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := PrimeAP.allowance q
  ⟨f * s.lo + 840 * h * c.lo - 840 * f * nz * d * (j + 1),
   f * s.hi + 840 * h * c.hi + 840 * f * (nz * d + 13) * (j + 1)⟩

noncomputable def box3 (q a x : ℕ) : Box :=
  let r := PrimeAP.rate q
  let j := logBin r x
  enclosure3 q j (nonzeroDivsW (PrimeAP.wheelQ q) cap x).card
    (ShortInt.shortBox r q cap a j) (centerW r (PrimeAP.wheelQ q) cap x)

private theorem clear_den3 {f rd R0 F0 H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R0) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840 * R0 * f) (rcenter : rd * ρ = 840 * H * (F0 * R0))
    (hlog : R0 * L ≤ J) (slo : sl = (840 * R0) * l) (shi : su = (840 * R0) * u)
    (clo : cl ≤ F0 * R0 * m) (chi : F0 * R0 * m ≤ cu)
    (vl : l + ρ * m - z * (d * L) ≤ v) (vu : v ≤ u + ρ * m + z * (d * L) + 13 * L) :
    f * sl + 840 * H * cl - 840 * f * z * d * J ≤ rd * v ∧
    rd * v ≤ f * su + 840 * H * cu + 840 * f * (z * d + 13) * J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840 * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840 * H by positivity)
  have cE : rd * (ρ * m) = 840 * H * (F0 * R0 * m) := by rw [← mul_assoc, rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * z * d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * (z * d + 13) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [slo, shi]
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [cL, cU, eL, eU, lv, uv]

set_option maxHeartbeats 0 in
private theorem allowance_ok3 {q : ℕ} (hm : PrimeAP.Good q) :
    0 ≤ PrimeAP.uniform q ∧ 0 ≤ PrimeAP.endpointError q ∧
    4 * PrimeAP.uniform q + 3 * PrimeAP.endpointError q ≤ 3 * (PrimeAP.allowance q : ℝ) ∧
    0 < PrimeAP.denominator q := by
  have ht : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], p.totient = p - 1 := by decide
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [PrimeAP.uniform, PrimeAP.endpointError, PrimeAP.errNum, PrimeAP.denominator, PrimeAP.allowance,
      show Nat.totient 3 = 2 by decide, show Nat.totient 5 = 4 by decide, show Nat.totient 7 = 6 by decide,
      show Nat.totient 11 = 10 by decide, show Nat.totient 13 = 12 by decide, show Nat.totient 17 = 16 by decide,
      show Nat.totient 19 = 18 by decide, show Nat.totient 23 = 22 by decide, show Nat.totient 29 = 28 by decide,
      show Nat.totient 31 = 30 by decide, show Nat.totient 37 = 36 by decide, show Nat.totient 41 = 40 by decide]

theorem sound3 {q a x : ℕ} (hm : PrimeAP.Good q) (ha : a < q) (hc : a.Coprime q)
    (xl : 3 ≤ x) (xu : x ≤ cap * regMax q)
    (discrepancy : Density.ErrorBound q (PrimeAP.wheelQ q) (PrimeAP.rho q) (PrimeAP.uniform q)) :
    Contains (box3 q a x) ((PrimeAP.den q : ℝ) * psi3 q a x) := by
  let R := PrimeAP.rate q
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD := allowance_ok3 hm
  have hreg : regMax q ≤ 10600 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have xu_max : x ≤ 10600000000000 := xu.trans (by dsimp [cap]; omega)
  have hW1 : 1 < PrimeAP.wheelQ q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hW : PrimeAP.wheelQ q = LogShort.wheel ∨ PrimeAP.wheelQ q = LogShort.wheel * q := by
    unfold PrimeAP.wheelQ; split_ifs <;> simp
  have hlog := logBin_bounds R (n := x) (by omega)
  have power := (Nat.pow_le_pow_left xu_max 2).trans (by decide : (10600000000000 : ℕ) ^ 2 ≤ cap ^ 3)
  have h := sharp_boundsW (q := q) (W := PrimeAP.wheelQ q) (a := a) (B := cap) (x := x) (j := logBin R x)
    hq hW1 (PrimeAP.modulus_dvd_wheelQ hm) hW ha hc discrepancy (by decide) (by omega)
    hD.1 (PrimeAP.endpoint hm) hD.2.1 hD.2.2.1 power (xu_max.trans_lt (by decide)) (xu_max.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := centerW_ok R (PrimeAP.wheelQ q) (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (PrimeAP.den q : ℝ) = 840 * ((R : ℕ) : ℝ) * (PrimeAP.fac q : ℝ) := by
    simp [PrimeAP.den, R]
  have hpos : (0 : ℝ) < PrimeAP.denominator q := by exact_mod_cast hD.2.2.2
  have rc : (PrimeAP.den q : ℝ) * PrimeAP.rho q = 840 * (Rank.numerator : ℝ) * ((Center.F : ℝ) * (R : ℕ)) := by
    rw [rden]
    unfold PrimeAP.fac PrimeAP.rho
    push_cast
    field_simp <;> ring
  have upperLog : ((R : ℕ) : ℝ) * Real.log x ≤ (logBin R x : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).1 hlog.2).le
  have bounds := @clear_den3 (PrimeAP.fac q : ℝ) (PrimeAP.den q : ℝ) (R : ℕ) Center.F Rank.numerator
    (PrimeAP.rho q) ((nonzeroDivsW (PrimeAP.wheelQ q) cap x).card : ℝ) (PrimeAP.allowance q : ℝ)
    ((logBin R x : ℝ) + 1) (Real.log x)
    (∑ d ∈ divsW (PrimeAP.wheelQ q) cap x, (μ d : ℝ) * mainTerm cap x d)
    _ _ _ _ _ _ (psi3 q a x) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box3, enclosure3, R, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end PrimeAP.NodeCert3

namespace PrimeAP.CellCheck3
open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.CellCheck
open PrimeAP.Registers3 PrimeAP.SharpLongW PrimeAP.NodeCert3

def CellBound3 (q a i : ℕ) : Prop :=
  let l := PrimeAP.node q i
  let u := PrimeAP.node q (i + 1)
  let budget := (l : ℝ) / (3361 * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget ≤ psi3 q a l ∧
    psi3 q a u ≤ (l : ℝ) / q.totient + budget

private theorem bracket3 (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k)
    (hl : g 0 ≤ n) (hu : n ≤ g k) : ∃ i < k, g i ≤ n ∧ n ≤ g (i + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i, hi, h1, h2⟩ := ih hp (by omega)
      exact ⟨i, by omega, h1, h2⟩

theorem low_of_cells3 {q a n : ℕ} (hm : PrimeAP.Good q)
    (hn : 10 ^ 12 ≤ n) (ht : n ≤ PrimeAP.threshold q)
    (cert : ∀ i < PrimeAP.cellCount q, CellBound3 q a i) :
    |psi3 q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have ends := PrimeAP.endpoints hm
  have hk : 0 < PrimeAP.cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, lo, up⟩ := bracket3 (PrimeAP.node q) n (PrimeAP.cellCount q) hk (ends.1.trans hn) (ht.trans ends.2.1)
  obtain ⟨h2, l, u⟩ := cert i hi
  exact (interpolate3 3361 (by norm_num) q a _ n _ h2 lo up l u).trans
    (PrimePowerAP.log_reserve (by exact_mod_cast hn))

private theorem compare_bounds3 {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D * v) (wu : D * w ≤ hi)
    (t1 : (u * D - h * lo) * C ≤ D * h * l * r) (t2 : (h * hi - l * D) * C ≤ D * h * l * r) :
    u / h - (l * r) / C ≤ v ∧ w ≤ l / h + (l * r) / C := by
  have pos : 0 < h * C * D := by positivity
  have l1 := mul_le_mul_of_nonneg_left vl (show 0 ≤ h * C by positivity)
  have l2 := mul_le_mul_of_nonneg_left wu (show 0 ≤ h * C by positivity)
  have eq1 : (u / h - (l * r) / C) * (h * C * D) = (u * C - l * r * h) * D := by field_simp <;> ring
  have eq2 : (l / h + (l * r) / C) * (h * C * D) = (l * C + l * r * h) * D := by field_simp <;> ring
  constructor
  · apply (le_of_mul_le_mul_right · pos); rw [eq1]; linarith only [l1, t1]
  · apply (le_of_mul_le_mul_right · pos); rw [eq2]; linarith only [l2, t2]

noncomputable def checked3 (q a i : ℕ) : Prop :=
  let l := PrimeAP.node q i
  let u := PrimeAP.node q (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ cap * regMax q ∧
    CellCheck.test q.totient (PrimeAP.den q) (PrimeAP.rate q : ℕ) (logBin (PrimeAP.rate q) u) l u
      (box3 q a l).lo (box3 q a u).hi = true

theorem cell3 {q a i : ℕ} (hm : PrimeAP.Good q)
    (ha : a < q) (hc : a.Coprime q)
    (err : Density.ErrorBound q (PrimeAP.wheelQ q) (PrimeAP.rho q) (PrimeAP.uniform q))
    (ok : checked3 q a i) : CellBound3 q a i := by
  let l := PrimeAP.node q i
  let u := PrimeAP.node q (i + 1)
  let j := logBin (PrimeAP.rate q) u
  obtain ⟨hl, hgap, hu, chk⟩ := ok
  change 3 ≤ l at hl; change l ≤ u at hgap; change u ≤ cap * regMax q at hu
  have lp := (sound3 hm ha hc hl (hgap.trans hu) err).1
  have up := (sound3 hm ha hc (hl.trans hgap) hu err).2
  have hiD : 0 < PrimeAP.den q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have dp : (0 : ℝ) < PrimeAP.den q := by exact_mod_cast hiD
  have rp : (0 : ℝ) < (PrimeAP.rate q : ℕ) := by exact_mod_cast (PrimeAP.rate q).2
  have cp : 0 < 3361 * ((j : ℝ) + 1) := by positivity
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have logu := (logBin_bounds (PrimeAP.rate q) (n := u) (by omega)).2
  have lg : ((PrimeAP.rate q : ℕ) : ℝ) * Real.log u ≤ (j : ℝ) + 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ rp).1 logu).le
  have budget : (l : ℝ) * (PrimeAP.rate q : ℕ) / (3361 * ((j : ℝ) + 1)) ≤ (l : ℝ) / (3361 * Real.log u) := by
    apply (div_le_div_iff₀ cp (by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg l)]
  change CellCheck.test q.totient (PrimeAP.den q) (PrimeAP.rate q : ℕ) j l u (box3 q a l).lo (box3 q a u).hi = true at chk
  have tt := of_decide_eq_true chk
  have lh : ((u : ℝ) * PrimeAP.den q - (q.totient : ℝ) * (box3 q a l).lo) * (3361 * ((j : ℝ) + 1)) ≤
      (PrimeAP.den q : ℝ) * q.totient * l * (PrimeAP.rate q : ℕ) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ) * (box3 q a u).hi - (l : ℝ) * PrimeAP.den q) * (3361 * ((j : ℝ) + 1)) ≤
      (PrimeAP.den q : ℝ) * q.totient * l * (PrimeAP.rate q : ℕ) := by exact_mod_cast tt.2
  obtain ⟨h1, h2⟩ := compare_bounds3 hp dp cp lp up lh uh
  exact ⟨by omega, h1.trans' (sub_le_sub_left budget _), h2.trans (add_le_add_right budget _)⟩

theorem of_checks3
    (finite_checks : ∀ q a : ℕ, PrimeAP.Good q → a < q →
      a.Coprime q → ∀ i < PrimeAP.cellCount q, checked3 q a i)
    (q a n : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (ho : Odd q) (hp : Nat.Prime q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ (n : ℝ) / (3360 * Real.log n) - Real.log n := by
  have hm := PrimeAP.modulus_cases h3 h51 ho hp
  by_cases ht : PrimeAP.threshold q ≤ n
  · exact PrimeAP.high hm hc ht
  · exact low_of_cells3 hm hn (by omega) (fun i hi =>
      cell3 hm ha hc (PrimeAP.uniform_bounds q hm) (finite_checks q a hm ha hc i hi))

end PrimeAP.CellCheck3

-- ============================================================================
-- 3. AffineEdges3 & CellPages3
-- ============================================================================
namespace PrimeAP.AffineEdges3
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges
open PrimeAP.TileEdges3 PrimeAP.FastEnd3 PrimeAP.SharedPins3

def downStep3 (q x : ℕ) := ((x - 1) * ((Registers3.quick3 (PrimeAP.seed q) 4).1 - scale)) / scale
def upStep3 (q x : ℕ) := (x * ((Registers3.quick3 (PrimeAP.seed q) 4).2 - scale)) / scale + 1

theorem posNode3_eq (q i : ℕ) : endAt3 q (PrimeAP.nodeBin q i) = PrimeAP.node q i := by
  unfold endAt3 PrimeAP.node; rw [TileEdges3.quick3_eq]

private noncomputable def y3 (q s i : ℕ) :=
  Real.exp (((PrimeAP.nodeBin q (s + i) : ℕ) : ℝ) / ((PrimeAP.rate q : ℕ) : ℝ))

private theorem step_y3 (q s k : ℕ) :
    y3 q s (k + 1) = y3 q s k * Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) := by
  have idx : PrimeAP.nodeBin q (s + (k + 1)) = PrimeAP.nodeBin q (s + k) + 4 := by
    unfold PrimeAP.nodeBin; ring
  rw [y3, idx, Nat.cast_add, Nat.cast_ofNat, add_div, Real.exp_add]; rfl

private theorem mono_y3 (q s : ℕ) : Monotone (y3 q s) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show PrimeAP.nodeBin q (s + a) ≤ PrimeAP.nodeBin q (s + b) by
    unfold PrimeAP.nodeBin; omega)

private theorem near3 {q s i : ℕ} (h : EdgeFacts3 q (PrimeAP.nodeBin q (s + i))) :
    y3 q s i ≤ (PrimeAP.node q (s + i) : ℝ) ∧ (PrimeAP.node q (s + i) : ℝ) ≤ y3 q s i + 1 := by
  have eqn : PrimeAP.node q (s + i) = ⌈y3 q s i⌉₊ := by
    rw [← posNode3_eq]; exact h.edge
  rw [eqn]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le⟩

private theorem upper_cast3 (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ ((a / d + 1 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a / d))).le

private theorem rate_steps3 {q : ℕ} (hm : PrimeAP.Good q) (l u : ℕ) :
    (downStep3 q l : ℝ) ≤ ((l - 1 : ℕ) : ℝ) * (Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) - 1) ∧
    (u : ℝ) * (Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) - 1) ≤ (upStep3 q u : ℝ) := by
  let p := atIndex (PrimeAP.seed q) 4
  have cv := atIndex_covers (PrimeAP.seed_ok hm) 4
  have pl : scale ≤ p.1 := by
    change scale ≤ (atIndex (PrimeAP.seed q) 4).1
    rw [← Registers3.quick3_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel
  have ph : scale ≤ p.2 := pl.trans (by exact_mod_cast (cv.1.trans cv.2 : (p.1 : ℝ) ≤ p.2))
  have sp : (0 : ℝ) < scale := by norm_num
  have lo : (((p.1 - scale : ℕ) : ℝ) / scale) ≤ Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) - 1 := by
    rw [Nat.cast_sub pl, div_le_iff₀ sp]; linarith only [cv.1]
  have hi : Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) - 1 ≤ (((p.2 - scale : ℕ) : ℝ) / scale) := by
    rw [Nat.cast_sub ph, le_div_iff₀ sp]; linarith only [cv.2]
  rw [downStep3, upStep3, Registers3.quick3_eq]
  constructor
  · calc
      _ ≤ ((((l - 1) * (p.1 - scale) : ℕ) : ℝ) / scale) := Nat.cast_div_le
      _ = ((l - 1 : ℕ) : ℝ) * (((p.1 - scale : ℕ) : ℝ) / scale) := by rw [Nat.cast_mul, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  · calc
      _ ≤ (u : ℝ) * (((p.2 - scale : ℕ) : ℝ) / scale) := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = (((u * (p.2 - scale) : ℕ) : ℝ) / scale) := by rw [Nat.cast_mul, mul_div_assoc]
      _ ≤ _ := upper_cast3 _ _ (by decide)

theorem bounds3 {q s n : ℕ} (hm : PrimeAP.Good q)
    (facts : ∀ k ≤ n, EdgeFacts3 q (PrimeAP.nodeBin q (s + k))) (k : ℕ) (hk : k ≤ n) :
    endAt3 q (PrimeAP.nodeBin q s) - 1 + k * downStep3 q (endAt3 q (PrimeAP.nodeBin q s)) ≤ PrimeAP.node q (s + k) ∧
    PrimeAP.node q (s + k) ≤ endAt3 q (PrimeAP.nodeBin q s) + 1 + k * upStep3 q (endAt3 q (PrimeAP.nodeBin q (s + n))) := by
  let x := PrimeAP.node q s
  let z := PrimeAP.node q (s + n)
  let d := downStep3 q x
  let e := upStep3 q z
  have start := near3 (s := s) (i := 0) (facts _ (Nat.zero_le _))
  simp only [Nat.add_zero] at start
  have finish := near3 (s := s) (i := n) (facts _ le_rfl)
  have xp : 0 < x := by
    by_contra! bad
    have xz : x = 0 := by omega
    have val := start.1
    change y3 q s 0 ≤ (x : ℝ) at val
    rw [xz, Nat.cast_zero] at val
    exact (Real.exp_pos _).not_ge val
  have beg : ((x - 1 : ℕ) : ℝ) ≤ y3 q s 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    have h : (x : ℝ) ≤ y3 q s 0 + 1 := start.2
    linarith only [h]
  have steps := rate_steps3 hm x z
  have monot := mono_y3 q s
  have nonneg : 0 ≤ Real.exp (4 / ((PrimeAP.rate q : ℕ) : ℝ)) - 1 := by
    apply sub_nonneg.mpr; apply Real.one_le_exp; positivity
  have walk (i : ℕ) (hi : i ≤ n) :
      ((x - 1 : ℕ) : ℝ) + (i : ℝ) * d ≤ y3 q s i ∧ y3 q s i ≤ (x : ℝ) + (i : ℝ) * e := by
    induction i with
    | zero => simpa using And.intro beg start.1
    | succ i ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have small := beg.trans (monot (Nat.zero_le i))
      have large : y3 q s i ≤ (z : ℝ) := (monot (by omega : i ≤ n)).trans finish.1
      have dl := steps.1.trans (mul_le_mul_of_nonneg_right small nonneg)
      have du := (mul_le_mul_of_nonneg_right large nonneg).trans steps.2
      rw [step_y3]
      push_cast
      change (d : ℝ) ≤ _ at dl
      change _ ≤ (e : ℝ) at du
      constructor <;> linarith only [a, b, dl, du]
  have w := walk k hk
  have good := near3 (s := s) (i := k) (facts k hk)
  rw [posNode3_eq, posNode3_eq]
  constructor
  · exact_mod_cast w.1.trans good.1
  · have b := good.2.trans (add_le_add_left w.2 1)
    have h : (PrimeAP.node q (s + k) : ℝ) ≤ (x : ℝ) + 1 + k * (e : ℝ) := by linarith only [b]
    exact_mod_cast h

end PrimeAP.AffineEdges3

namespace PrimeAP.CellPages3
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.Thresholds PrimePowerAP.CellPages
open PrimePowerAP.KnotGrid PrimePowerAP.CubicEnvelope PrimePowerAP.GridTree PrimePowerAP.RangeEnvelope
open PrimeAP.Registers3 PrimeAP.TileEdges3 PrimeAP.FastEnd3 PrimeAP.SharedPins3 PrimeAP.AffineEdges3
open PrimeAP.Group3 PrimeAP.NodeMoments3 PrimeAP.SignedRows3 PrimeAP.NodeCert3 PrimeAP.CellCheck3

def staticPart3 {q : ℕ} (t : Table3 q) (x j : ℕ) : Box :=
  let s := t.data (x / cap)
  enclosure3 q j s.nz ⟨0, 0⟩ (centerUse (PrimeAP.rate q) cap x j (PrimeAP.capBin q) s)

private theorem splitBox3 {q a x j : ℕ} (hm : PrimeAP.Good q)
    (t : Table3 q) (hx : x ≤ cap * regMax q) (hj : logBin (PrimeAP.rate q) x = j) :
    (box3 q a x).lo = (PrimeAP.fac q : ℤ) * (ShortInt.shortBox (PrimeAP.rate q) q cap a j).lo + (staticPart3 t x j).lo ∧
    (box3 q a x).hi = (PrimeAP.fac q : ℤ) * (ShortInt.shortBox (PrimeAP.rate q) q cap a j).hi + (staticPart3 t x j).hi := by
  have hb : x / cap ≤ regMax q := by
    have hdiv := Nat.div_le_div_right (c := cap) hx
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < cap)] using hdiv
  have bc := (PrimeAP.pin_constants hm).2.1
  let s := recordW (PrimeAP.rate q) (PrimeAP.wheelQ q) (x / cap)
  have cen : centerUse (PrimeAP.rate q) cap x j (PrimeAP.capBin q) s =
      centerW (PrimeAP.rate q) (PrimeAP.wheelQ q) cap x := by
    rw [← hj, ← bc]; exact centerW_use (PrimeAP.rate q) (PrimeAP.wheelQ q) cap x
  have nz : s.nz = (nonzeroDivsW (PrimeAP.wheelQ q) cap x).card :=
    nzW_use (PrimeAP.rate q) (PrimeAP.wheelQ q) cap x
  simp only [box3, hj, staticPart3]
  have tc : t.data (x / cap) = s := t.correct _ hb
  rw [tc]
  change _ = _ + (enclosure3 q j s.nz ⟨0, 0⟩ (centerUse (PrimeAP.rate q) cap x j (PrimeAP.capBin q) s)).lo ∧
    _ = _ + (enclosure3 q j s.nz ⟨0, 0⟩ (centerUse (PrimeAP.rate q) cap x j (PrimeAP.capBin q) s)).hi
  rw [cen, nz]
  simp only [enclosure3, mul_zero, zero_add]
  constructor <;> ring

structure Certificate3 (q i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low : ℤ) - bias ≤ (ShortInt.shortBox (PrimeAP.rate q) q cap a (PrimeAP.nodeBin q i)).lo) →
    ((ShortInt.shortBox (PrimeAP.rate q) q cap a (PrimeAP.nodeBin q (i + 1))).hi ≤ (high : ℤ) - bias) →
    checked3 q a i

private theorem test_mono3 {h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ 3361 * (j + 1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : CellCheck.test h d r j l u (f * a + cl) (f * b + cu) = true) :
    CellCheck.test h d r j l u (f * sl + cl) (f * su + cu) = true := by
  simp only [CellCheck.test, decide_eq_true_eq] at ok ⊢
  have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hf) hh
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hf) hh
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p1]) hj).trans ok.1
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p2]) hj).trans ok.2

structure Entry3 (q i : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_lt : lo < limit
  hi_lt : hi < limit
  correct : Certificate3 q i lo hi

def cellW (q : ℕ) : ℕ := max 96 (4 * PrimeAP.width q)

def widenLane (d w cw x : ℕ) : ℕ :=
  if w < cw then spread d w cw x d else x

theorem widenLane_eq {d w cw n : ℕ} (hw : 0 < w) (hwe : w ≤ cw) (hn : n ≤ 2 ^ d)
    (f : ℕ → ℕ) (hfit : Fits w n f) :
    widenLane d w cw (packed w n f) = packed cw n f := by
  unfold widenLane
  split_ifs with hlt
  · let g := fun i => if i < n then f i else 0
    have hg : Fits w (2 ^ d) g := fun i _ => by
      dsimp only [g]; split_ifs with h
      · exact hfit i h
      · exact Nat.two_pow_pos _
    have hpad (b : ℕ) : packed b (2 ^ d) g = packed b n f := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
      rw [hr, packed, Packing.split]
      have h1 : packed b n g = packed b n f :=
        pack_congr b n fun i hi => by dsimp only [g]; rw [ite_eq_left hi]
      have h2 : Packing.word (2 ^ b) r (fun i => g (n + i)) = 0 := by
        simp [Packing.word, g]
      rw [show Packing.word (2 ^ b) n g = packed b n f from h1, h2, Nat.mul_zero, Nat.add_zero]
    rw [← hpad w, spread_eq hw hwe d g hg, hpad cw]
  · have heq : w = cw := by omega
    subst heq; rfl

structure Grid3 (q s n : ℕ) where
  lo : ℕ
  hi : ℕ
  entry : (i : ℕ) → i < n → Entry3 q (s + i)
  lowfun : ℕ → ℕ
  highfun : ℕ → ℕ
  low_ok : ∀ i (h : i < n), lowfun i = (entry i h).lo
  high_ok : ∀ i (h : i < n), highfun i = (entry i h).hi
  lo_eq : lo = packed (cellW q) n lowfun
  hi_eq : hi = packed (cellW q) n highfun

def check3 {q : ℕ} (G : Grid3 q 0 (PrimeAP.cellCount q)) (F : Family3 q) (c : ℕ) :=
  let w := 4 * PrimeAP.width q
  let cw := cellW q
  let d := PrimeAP.gridDepth q
  let n := PrimeAP.cellCount q
  let b := ones cw n * bias
  pageTest cw n (G.lo + widenLane d w cw (cut w n 0 (aggregate3 F c false true)))
    (b + widenLane d w cw (cut w n 0 (aggregate3 F c false false))) &&
  pageTest cw n (b + widenLane d w cw (cut w n 1 (aggregate3 F c true false)))
    (G.hi + widenLane d w cw (cut w n 1 (aggregate3 F c true true)))

theorem sound3 {q c : ℕ} (hm : PrimeAP.Good q) (hc : c < size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q)) (F : Family3 q)
    (ok : check3 G F c = true) (i : ℕ) (hi : i < PrimeAP.cellCount q) :
    checked3 q (res q c) i := by
  let w := 4 * PrimeAP.width q
  let cw := cellW q
  let d := PrimeAP.gridDepth q
  let n := PrimeAP.cellCount q
  let a := res q c
  have wp : 96 ≤ cw := le_max_left _ _
  have hwle : w ≤ cw := le_max_right _ _
  have hwpos : 0 < w := by
    have := (dimensions3 hm (by decide : 1 ≤ 7) false).1; dsimp [w]; omega
  have pos : 0 < cw := by omega
  have hn2d : n ≤ 2 ^ d := (dimensions3 hm (by decide : 1 ≤ 7) false).2.2.2.2.2.1
  have maxv : limit + 1408 * rowCap3 < 2 ^ (cw - 1) :=
    lt_of_lt_of_le (by decide : limit + 1408 * rowCap3 < 2 ^ 95)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have bsmall : bias ≤ limit := by decide
  have cap' (j : ℕ) (hj : j ≤ n) (u m : Bool) := atNode3_le hm hc hj F u m
  have capw (j : ℕ) (hj : j ≤ n) (u m : Bool) := atNode3_le_w hm hc hj F u m
  have hcapw_lt : 1408 * rowCapOf (PrimeAP.width q) < 2 ^ w := by
    dsimp [w]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have fit (u m : Bool) : Fits w (n + 1) (fun j => atNode3 q a j u m) :=
    fun j hj => (capw j (by omega) u m).trans_lt hcapw_lt
  have clip (s : ℕ) (hs : s ≤ 1) (u m : Bool) :
      widenLane d w cw (cut w n s (aggregate3 F c u m)) = packed cw n (fun j => atNode3 q a (s + j) u m) := by
    rw [aggregate3_eq hm hc, cut_eq _ (fit u m) (by omega)]
    exact widenLane_eq hwpos hwle hn2d _ (fun j hj => fit u m (s + j) (by omega))
  have boundsA (j : ℕ) (hj : j < n) : G.lowfun j < limit := (G.low_ok j hj) ▸ (G.entry j hj).lo_lt
  have boundsB (j : ℕ) (hj : j < n) : G.highfun j < limit := (G.high_ok j hj) ▸ (G.entry j hj).hi_lt
  change (CellPages.pageTest cw n _ _ && CellPages.pageTest cw n _ _) = true at ok
  rw [Bool.and_eq_true_iff] at ok
  obtain ⟨left, right⟩ := ok
  simp only [CellPages.pageTest, beq_iff_eq, Nat.one_shiftLeft] at left right
  change ((ones cw n * 2 ^ (cw - 1) + (ones cw n * bias + widenLane d w cw (cut w n 0 (aggregate3 F c false false))) -
    (G.lo + widenLane d w cw (cut w n 0 (aggregate3 F c false true)))) &&& _) = _ at left
  change ((ones cw n * 2 ^ (cw - 1) + (G.hi + widenLane d w cw (cut w n 1 (aggregate3 F c true true))) -
    (ones cw n * bias + widenLane d w cw (cut w n 1 (aggregate3 F c true false)))) &&& _) = _ at right
  rw [G.lo_eq, clip 0 (by decide), clip 0 (by decide), constant_eq cw n bias pos, pack_add, pack_add] at left
  rw [G.hi_eq, clip 1 (by decide), clip 1 (by decide), constant_eq cw n bias pos, pack_add, pack_add] at right
  have l := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add (boundsA j hj).le (cap' (0 + j) (by omega) false true)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add bsmall (cap' (0 + j) (by omega) false false)).trans_lt maxv) left hi
  have u := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add bsmall (cap' (1 + j) (by omega) true false)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add (boundsB j hj).le (cap' (1 + j) (by omega) true true)).trans_lt maxv) right hi
  simp only [G.low_ok i hi, G.high_ok i hi, Nat.zero_add, Nat.add_comm 1] at l u
  have transport {j k lo up : ℕ} (h : j = k) (c : Certificate3 q j lo up) : Certificate3 q k lo up := h ▸ c
  have cert := transport (Nat.zero_add i) (G.entry i hi).correct
  apply cert.valid a
  · have S := signed3 hm a i false
    simp only [Bool.false_eq_true, ite_false] at S; rw [← S]; dsimp only [a]; omega
  · have S := signed3 hm a (i + 1) true
    simp only [ite_true] at S; rw [← S]; dsimp only [a]; omega

def baseline3 (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  let r : ℤ := (PrimeAP.rate q : ℕ)
  let j : ℤ := PrimeAP.capBin q
  let b := sub ⟨j, j + 1⟩ (point r)
  let offsets := times ((cap : ℤ) * Center.F) (add (times s.mass b) ⟨s.ll, s.lu⟩)
  if upper then offsets.lo else offsets.hi

def model3 (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (PrimeAP.rate q : ℕ)
  let f : ℤ := PrimeAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := PrimeAP.allowance q
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baseline3 q s true) + 840 * f * (s.nz * d + 13) * (j + 1)
    else f * sh + 840 * h * (x * (s.il * (j - r)) - baseline3 q s false) - 840 * f * s.nz * d * (j + 1)

theorem model3_eq {q x j : ℕ} (t : Table3 q) (s : Reg) (which : Bool) (sh : ℤ)
    (eqn : t.data (x / cap) = s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model3 q s which x j sh = (PrimeAP.fac q : ℤ) * sh +
      (if which then (staticPart3 t x j).hi else (staticPart3 t x j).lo) := by
  have pos : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0 : ℤ) ≤ (cap : ℤ) * Center.F := by decide
  cases which <;>
    simp only [model3, staticPart3, eqn, enclosure3, centerUse, baseline3,
      sub, add, neg, point, posProd, times,
      il, iu, cp, pos, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add] <;> ring

theorem model3_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((PrimeAP.rate q : ℕ) : ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model3 q s upper x j sh ≤ model3 q s upper y j sh := by
  have h : (0 : ℤ) ≤ 840 * Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j + 1 - ((PrimeAP.rate q : ℕ) : ℤ) by omega))
  cases upper <;> simp only [model3, Bool.false_eq_true, ite_false, ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline3 q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline3 q s true)) h]

def margin3 (q : ℕ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := PrimeAP.den q
  let h : ℤ := size q
  let r : ℤ := (PrimeAP.rate q : ℕ)
  let j := start + 4 * i
  let cost := 3361 * (j + 5)
  let budget := d * h * val l i * r
  if upper then budget - (h * model3 q s true (val u i) (j + 4) (val short i) - val l i * d) * cost
    else budget - (val u i * d - h * model3 q s false (val l i) j (val short i)) * cost

theorem margin3_poly (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    polynomial (coefficients (margin3 q s upper l u sh start)) i = 6 * margin3 q s upper l u sh start i := by
  cases upper <;> simp only [polynomial, coefficients, margin3, model3, val, Bool.false_eq_true, ite_false, ite_true] <;> ring

def nodeTerms3 (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := PrimeAP.fac q
  let H : ℤ := 840 * Rank.numerator
  let R : ℤ := (PrimeAP.rate q : ℕ)
  let offset : ℤ := if upper then start + 5 else start + 1
  let j := if upper then start + 5 - R else start - R
  let w := H * (if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840 * f * (s.nz * (PrimeAP.allowance q : ℤ) + 13)
    else -(840 * f * s.nz * (PrimeAP.allowance q))
  ⟨f * sh.first + w * x.first * j - H * baseline3 q s upper + correction * offset,
   f * sh.step + w * (4 * x.first + x.step * j) + 4 * correction,
   4 * w * x.step⟩

def coefficientsAt3 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := PrimeAP.den q
  let h : ℤ := size q
  let budget := d * h * ((PrimeAP.rate q : ℕ) : ℤ)
  let j := start + 5
  let v := nodeTerms3 q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h * v.a - l.first * d, h * v.b - l.step * d, h * v.c⟩ : Quad)
    else ⟨u.first * d - h * v.a, u.step * d - h * v.b, -(h * v.c)⟩
  ⟨6 * (budget * l.first - 3361 * j * r.a),
   6 * (budget * l.step - 3361 * (j * r.b + 4 * r.a)),
   -(6 * 3361 * (j * r.c + 4 * r.b)),
   -(6 * 3361 * 4 * r.c)⟩

theorem coefficientsAt3_eq (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (j : ℤ) :
    coefficientsAt3 q s upper l u sh j = coefficients (margin3 q s upper l u sh j) := by
  cases upper <;>
    simp only [coefficientsAt3, nodeTerms3, coefficients, margin3, model3, val, ite_true, ite_false, Bool.false_eq_true] <;>
    congr 1 <;> ring

def cubicTest3 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt3 q s upper l u sh start) n)

theorem cubicTest3_ok {q n i : ℕ} (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : cubicTest3 q s u l h sh j n = true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin3 q s u l h sh j i := by
  obtain ⟨small, big, v⟩ := of_decide_eq_true ok
  rw [coefficientsAt3_eq] at v
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [margin3_poly] at z
  exact ⟨small, big, by omega⟩

private theorem extremal3 {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d * h * l * r - (u * d - h * lo) * k) (b : 0 ≤ d * h * l * r - (h * hi - l * d) * k) :
    (y * d - h * actL) * k ≤ d * h * x * r ∧ (h * actU - x * d) * k ≤ d * h * x * r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost), riskU.trans ((sub_nonneg.mp b).trans cost)⟩

def first3 (q s : ℕ) := endAt3 q (PrimeAP.nodeBin q s) - 1
def last3 (q s n : ℕ) := endAt3 q (PrimeAP.nodeBin q s) + 1 + n * upStep3 q (endAt3 q (PrimeAP.nodeBin q (s + n)))
def lowerLine3 (q s : ℕ) : Line := ⟨first3 q s, downStep3 q (endAt3 q (PrimeAP.nodeBin q s))⟩
def upperLine3 (q s n : ℕ) : Line :=
  let e := upStep3 q (endAt3 q (PrimeAP.nodeBin q (s + n)))
  ⟨(endAt3 q (PrimeAP.nodeBin q s) : ℤ) + 1 + e, e⟩

private def rows3Aux {q : ℕ} (t : Table3 q) (f : Reg → Bool) (prev : Reg) : ℕ → ℕ → Bool
  | _, 0 => true
  | idx, n + 1 =>
    let cur := t.data idx
    let ok := if cur == prev then true else f cur
    ok && rows3Aux t f cur (idx + 1) n

def rows3 {q : ℕ} (t : Table3 q) (start count : ℕ) (f : Reg → Bool) : Bool :=
  match count with
  | 0 => true
  | n + 1 =>
    let r0 := t.data start
    f r0 && rows3Aux t f r0 (start + 1) n

private theorem rows3Aux_eq {q : ℕ} (t : Table3 q) (f : Reg → Bool) (prev : Reg)
    (hprev : f prev = true) (idx n : ℕ) :
    rows3Aux t f prev idx n = (List.range n).all (fun i => f (t.data (idx + i))) := by
  induction n generalizing prev idx with
  | zero => simp [rows3Aux]
  | succ n ih =>
    unfold rows3Aux
    dsimp only
    rw [List.range_succ_eq_map, List.all_cons, List.all_map]
    by_cases heq : t.data idx = prev
    · simp only [heq, ite_self, Bool.true_and, hprev, Nat.add_zero, ih prev hprev (idx + 1)]
      apply List.all_congr rfl; intro i; dsimp only [Function.comp_def]; rw [show idx + (i + 1) = idx + 1 + i by omega]
    · have hbeq : (t.data idx == prev) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq, Bool.false_eq_true, ite_false, Nat.add_zero]
      by_cases hf : f (t.data idx) = true
      · simp only [hf, Bool.true_and, ih (t.data idx) hf (idx + 1)]
        apply List.all_congr rfl; intro i; dsimp only [Function.comp_def]; rw [show idx + (i + 1) = idx + 1 + i by omega]
      · have hff : f (t.data idx) = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_and]

theorem rows3_eq {q : ℕ} (t : Table3 q) (start count : ℕ) (f : Reg → Bool) :
    rows3 t start count f = (List.range count).all (fun i => f (t.data (start + i))) := by
  cases count with
  | zero => simp [rows3]
  | succ n =>
    unfold rows3
    dsimp only
    rw [List.range_succ_eq_map, List.all_cons, List.all_map]
    by_cases hf : f (t.data start) = true
    · simp only [hf, Bool.true_and, Nat.add_zero, rows3Aux_eq t f _ hf (start + 1) n]
      apply List.all_congr rfl; intro i; dsimp only [Function.comp_def]; rw [show start + (i + 1) = start + 1 + i by omega]
    · have hff : f (t.data start) = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_and, Nat.add_zero]

def rangeTests3 (q : ℕ) (K : ℕ → ℕ) (t : Table3 q) (s n : ℕ) :=
  let lo := first3 q s
  let up := last3 q s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ cap * regMax q ∧ (PrimeAP.rate q : ℕ) ≤ PrimeAP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      let v := t.data (start + i)
      cubicTest3 q v false (lowerLine3 q s) (upperLine3 q s n) (shortLine K s false) (PrimeAP.nodeBin q s) (n - 1) &&
      cubicTest3 q v true (lowerLine3 q s) (upperLine3 q s n) (shortLine K s true) (PrimeAP.nodeBin q s) (n - 1))

def fastRangeTests3 (q : ℕ) (K : ℕ → ℕ) (t : Table3 q) (s n : ℕ) :=
  ClassProduct.force (value3 q (PrimeAP.nodeBin q s)) fun a =>
  ClassProduct.force (value3 q (PrimeAP.nodeBin q (s + n))) fun b =>
  ClassProduct.force (downStep3 q a) fun d =>
  ClassProduct.force (upStep3 q b) fun e =>
  ClassProduct.force (K (s / 64)) fun v =>
  let lo := a - 1
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := PrimeAP.nodeBin q s
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ cap * regMax q ∧ (PrimeAP.rate q : ℕ) ≤ j) &&
    rows3 t start (stop + 1 - start) (fun reg =>
      cubicTest3 q reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTest3 q reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTests3_eq {q : ℕ} (hm : PrimeAP.Good q) (K : ℕ → ℕ) (t : Table3 q) (s n : ℕ) :
    fastRangeTests3 q K t s n = rangeTests3 q K t s n := by
  simp only [fastRangeTests3, rows3_eq, ClassProduct.force_eq, value3_eq hm]
  rfl

def extent3 (q p : ℕ) := min 64 (PrimeAP.cellCount q - 64 * p)

def pageTest3 (q : ℕ) (K : ℕ → ℕ) (t : Table3 q) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTests3 q K t (64 * (p + j)) (extent3 q (p + j))

abbrev PageOK3 (q : ℕ) (K : ℕ → ℕ) (t : Table3 q) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTests3 q K t (64 * j) (extent3 q j) = true

theorem page_ok3 {q p n : ℕ} (hm : PrimeAP.Good q) {K : ℕ → ℕ} {t : Table3 q}
    (ok : pageTest3 q K t p n = true) : PageOK3 q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTests3_eq hm, Nat.add_sub_of_le lo] using v

theorem page_join3 {q s n m : ℕ} {K : ℕ → ℕ} {t : Table3 q}
    (l : PageOK3 q K t s n) (r : PageOK3 q K t (s + n) m) : PageOK3 q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem rangeTests3_sound {q s n i : ℕ} (hm : PrimeAP.Good q) (K : ℕ → ℕ)
    (t : Table3 q)
    (facts : ∀ k ≤ n, EdgeFacts3 q (PrimeAP.nodeBin q (s + k)))
    (ok : rangeTests3 q K t s n = true) (hi : i < n) :
    Certificate3 q (s + i) (level K false (s + i)) (level K true (s + i)) := by
  simp only [rangeTests3, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := PrimeAP.node q (s + i)
  let y := PrimeAP.node q (s + (i + 1))
  let jl := PrimeAP.nodeBin q (s + i)
  let ju := PrimeAP.nodeBin q (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := AffineEdges3.bounds3 hm facts k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : first3 q s ≤ PrimeAP.node q (s + k) ∧
      PrimeAP.node q (s + k) ≤ last3 q s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : first3 q s ≤ z ∧ z ≤ last3 q s n) :=
    List.all_eq_true.mp table (z / cap - first3 q s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : first3 q s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : first3 q s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTest3_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTest3_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (PrimeAP.nodeBin q s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, PrimeAP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, PrimeAP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [margin3, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, shortLine_eq _ _ inside hi] at lo up
  have lower : val (lowerLine3 q s) i ≤ (x : ℤ) := by
    simpa only [lowerLine3, first3, val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using
      (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ val (upperLine3 q s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [upperLine3, val, y]; linarith only [z]
  have rl : ((PrimeAP.rate q : ℕ) : ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show PrimeAP.nodeBin q s ≤ jl by dsimp [jl, PrimeAP.nodeBin]; omega)
  have ru : ((PrimeAP.rate q : ℕ) : ℤ) ≤ ju := by omega
  have l := model3_mono (t.data (x / cap)) false _ _ _ ((level K false (s + i) : ℤ) - bias) lower rl la lb
  have u := model3_mono (t.data (y / cap)) true _ _ _ ((level K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [model3_eq t _ false _ rfl la lb] at l
  rw [model3_eq t _ true _ rfl ua ub] at u
  have htot : size q = q.totient := size_eq_totient hm
  rw [htot] at lo up
  have finals := extremal3 (h := (q.totient : ℤ)) (d := (PrimeAP.den q : ℤ)) (r := ((PrimeAP.rate q : ℕ) : ℤ))
    (k := 3361 * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) (by positivity) lower upper l u lo up
  have pl := facts i hi.le
  have pu := facts (i + 1) hi
  have el : endAt3 q jl = x := posNode3_eq q (s + i)
  have eu : endAt3 q ju = y := posNode3_eq q (s + (i + 1))
  have bl : logBin (PrimeAP.rate q) x = jl := by rw [← el]; exact pl.bin
  have bu : logBin (PrimeAP.rate q) y = ju := by rw [← eu]; exact pu.bin
  have xy : x ≤ y := by
    rw [← el, ← eu, pl.edge, pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [jl, ju, PrimeAP.nodeBin]; omega)
  have htest : CellCheck.test q.totient (PrimeAP.den q) (PrimeAP.rate q : ℕ) ju x y
      ((PrimeAP.fac q : ℤ) * ((level K false (s + i) : ℤ) - bias) + (staticPart3 t x jl).lo)
      ((PrimeAP.fac q : ℤ) * ((level K true (s + i) : ℤ) - bias) + (staticPart3 t y ju).hi) = true := by
    simp only [CellCheck.test, decide_eq_true_eq]; exact finals
  constructor
  intro a hlo hhi
  have hx_le : x ≤ cap * regMax q := xy.trans (B.2.trans top)
  have hy_le : y ≤ cap * regMax q := B.2.trans top
  have sbl := (splitBox3 (a := a) hm t hx_le bl).1
  have sbu := (splitBox3 (a := a) hm t hy_le bu).2
  have hok := test_mono3 (by positivity : (0 : ℤ) ≤ PrimeAP.fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) (by positivity : (0 : ℤ) ≤ 3361 * ((ju : ℤ) + 1))
    hlo hhi htest
  refine ⟨ge.trans A.1, xy, hy_le, ?_⟩
  change CellCheck.test q.totient (PrimeAP.den q) (PrimeAP.rate q : ℕ) (logBin (PrimeAP.rate q) y) x y
    (box3 q a x).lo (box3 q a y).hi = true
  rw [bu, sbl, sbu]
  simpa only [show s + i + 1 = s + (i + 1) by omega] using hok

def pageDepth3 : ℕ → ℕ
  | 3 => 15
  | 5 => 14
  | 7 => 13
  | 11 => 13
  | 13 => 13
  | 17 => 12
  | 19 => 12
  | 23 => 12
  | _ => 11

def gridWord3 (q : ℕ) (K : ℕ → ℕ) (u : Bool) : ℕ :=
  let w := cellW q
  let n := PrimeAP.cellCount q
  let count := (n + 63) / 64
  cut w n 0 (prefixWords w K u (pageDepth3 q) 0 count)

noncomputable def knotGrid3 {q : ℕ} (hm : PrimeAP.Good q) (K : ℕ → ℕ)
    (t : Table3 q)
    (pins : Pins3 q (origin3 q) (PrimeAP.cellCount q + 1))
    (all : PageOK3 q K t 0 ((PrimeAP.cellCount q + 63) / 64)) :
    Grid3 q 0 (PrimeAP.cellCount q) := by
  let w := cellW q
  let n := PrimeAP.cellCount q
  have wp : 96 ≤ w := le_max_left _ _
  have length : n ≤ 64 * 2 ^ (pageDepth3 q) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let count := (n + 63) / 64
  have pages : count ≤ 2 ^ (pageDepth3 q) := by dsimp [count]; omega
  have cells : n ≤ 64 * count := by dsimp [count]; omega
  have word (u : Bool) : gridWord3 q K u = packed w n (level K u) := by
    unfold gridWord3
    dsimp only [w, n, count]
    rw [prefixWords_eq (by omega : 0 < w) K u (pageDepth3 q) 0 count pages, cut_eq]
    · simp
    · intro i _
      exact (bounded K u _).trans_le (le_trans (by decide : limit ≤ 2 ^ 96) (Nat.pow_le_pow_right (by decide) wp))
    · omega
  have idx (k : ℕ) : 4 * (origin3 q + k) + phase3 q = PrimeAP.nodeBin q k := by
    have d : 4 * (PrimeAP.startBin q / 4) + Nat.mod (PrimeAP.startBin q) 4 = PrimeAP.startBin q := Nat.div_add_mod _ _
    dsimp only [origin3, phase3, PrimeAP.nodeBin]
    rw [Nat.mul_add]; omega
  have ok (i : ℕ) (hi : i < n) : Certificate3 q i (level K false i) (level K true i) := by
    let p := i / 64
    let r := Nat.mod i 64
    have hp : p < count := by dsimp [p, count]; omega
    have hrm : r < 64 := Nat.mod_lt i (by decide)
    have hdm : 64 * p + r = i := Nat.div_add_mod i 64
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr : r < extent3 q p := by dsimp [r, p, extent3]; omega
    have hfacts (k : ℕ) (hk : k ≤ extent3 q p) : EdgeFacts3 q (PrimeAP.nodeBin q (64 * p + k)) := by
      rw [← idx]
      have hcap : 64 * p + k ≤ n := by dsimp [p, extent3] at hk ⊢; omega
      exact pins (origin3 q + (64 * p + k)) (by omega) (by omega)
    have hc := rangeTests3_sound hm K t hfacts gate hr
    simpa only [hdm] using hc
  let e : (i : ℕ) → i < n → Entry3 q (0 + i) := fun i h =>
    ⟨level K false i, level K true i, bounded _ _ _, bounded _ _ _, by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨gridWord3 q K false, gridWord3 q K true, e, level K false, level K true,
    fun _ _ => rfl, fun _ _ => rfl, word false, word true⟩

end PrimeAP.CellPages3

-- ============================================================================
-- 4. Streaming3: Zero-Bloat 4-Accumulator Streaming Layer & Class Checker
-- ============================================================================
namespace PrimeAP.Streaming3
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.ClassProduct
open PrimePowerAP.ScalarLayers PrimePowerAP.SignedRows PrimePowerAP.CellPages PrimePowerAP.JointMoments
open PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.ClassProduct3
open PrimeAP.NodeMoments3 PrimeAP.SignedRows3 PrimeAP.FactorCyclo3 PrimeAP.CellCheck3 PrimeAP.CellPages3

def pair3 (q k x : ℕ) {α : Type} (next : ℕ → ℕ → α) :=
  let w := PrimeAP.width q
  let n := PrimeAP.cellCount q
  let lo := cut03 q k false
  let off := offset3 q k false
  withStats w lo x fun t s =>
  force (cut w k lo x) fun extra =>
  force (ones (4 * w) (n + 1)) fun one =>
  force (atHead w (PrimeAP.gridDepth q) n lo off x (off * t + s) one) fun l =>
  force (atHead w (PrimeAP.gridDepth q) n (cut03 q k true) (offset3 q k true) x
    ((offset3 q k true) * t + s + suffix w (offset3 q k true + lo) extra k) one) (next l)

theorem pair3_eq {q k c : ℕ} (hm : PrimeAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    {α : Type} (next : ℕ → ℕ → α) :
    pair3 q k (rows.data c) next = next (momentWord3 rows c false) (momentWord3 rows c true) := by
  obtain ⟨wl, wu, _, cap, lim, _, big⟩ := dimensions3 hm hk false
  obtain ⟨_, _, _, _, limU, _, _⟩ := dimensions3 hm hk true
  let f := (CP3 q k c).coeff
  let w := PrimeAP.width q
  let n := cut03 q k false
  let len := PrimeAP.span q k
  let off := offset3 q k false
  let x := rows.data c
  have fit : Fits w len f := fun i hi => (class_le_scalar3 hm hc k i).trans_lt (hfit i hi)
  have pack : x = packed w len f := lanes3 hm rows hfit hc
  have upper : n + k = cut03 q k true := by
    change PrimeAP.startBin q + 1 - (k * PrimeAP.baseBin q + k) + k =
      PrimeAP.startBin q + 1 - (k * PrimeAP.baseBin q + 0)
    omega
  have hp : n + k ≤ len := by rw [upper]; exact (Nat.le_add_right _ _).trans limU
  have caplow : n ≤ len := (Nat.le_add_right _ _).trans hp
  let C := hits w ((n + 3) / 4) (trim w n x) 4
  let M := weights w ((n + 3) / 4) (trim w n x) 4
  have eqC : C = ∑ i ∈ range n, f i := by dsimp only [C]; rw [pack]; exact hits_eq3 wl wu caplow cap f fit
  have eqM : M = ∑ i ∈ range n, i * f i := by
    have a := lowMoment_eq3 wl wu caplow cap 0 f fit
    rw [← pack, low_eq] at a
    simpa only [zero_mul, Nat.zero_add, moment] using a
  have eqL : off * C + M = lowMoment w n off x := (low_eq ..).symm
  let offU := offset3 q k true
  have eqU : offU * C + M + suffix w (offU + n) (cut w k n x) k = lowMoment w (cut03 q k true) offU x := by
    rw [eqC, eqM, pack, cut_eq f fit hp, suffix_eq _ (fun j hj => fit _ (by omega)) _ _ (le_refl _), ← upper]
    rw [lowMoment_eq3 wl wu hp cap offU f fit, moment, sum_range_add, mul_sum, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl (fun i _ => by ring)
    · exact sum_congr rfl (fun i _ => by ring)
  unfold pair3
  rw [withStats_eq, force_eq, force_eq, force_eq, force_eq]
  change next (atHead w (PrimeAP.gridDepth q) (PrimeAP.cellCount q) n off x (off * C + M) _)
    (atHead w (PrimeAP.gridDepth q) (PrimeAP.cellCount q) (cut03 q k true) offU x
      (offU * C + M + suffix w (offU + n) (cut w k n x) k) _) = _
  rw [eqL, eqU]; rfl

def pair3_k1 (q x : ℕ) {α : Type} (next : ℕ → ℕ → α) :=
  let w := PrimeAP.width q
  let n := PrimeAP.cellCount q
  withStats w (PrimeAP.baseLength q) x fun t s =>
  force (ones (4 * w) (n + 1)) fun one =>
  force (one * (offset3 q 1 false * t + s)) fun l =>
  force (one * (offset3 q 1 true * t + s)) (next l)

private theorem pair3_k1_aux {q k c : ℕ} (hk : k = 1) (hm : PrimeAP.Good q) (hc : c < size q)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    {α : Type} (next : ℕ → ℕ → α) :
    pair3_k1 q (rows.data c) next = next (momentWord3 rows c false) (momentWord3 rows c true) := by
  have hk7 : k ≤ 7 := by omega
  obtain ⟨wl, wu, olL, cap, limL, sz, _⟩ := dimensions3 hm hk7 false
  obtain ⟨_, _, olU, _, limU, _, _⟩ := dimensions3 hm hk7 true
  have hbl_le1 : PrimeAP.baseLength q ≤ cut03 q 1 false := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hbl_le : PrimeAP.baseLength q ≤ cut03 q k false := by rw [hk]; exact hbl_le1
  have hbl_leU : PrimeAP.baseLength q ≤ cut03 q k true := by
    have : cut03 q k false ≤ cut03 q k true := by unfold cut03; simp [NodeMoments.delta]; omega
    omega
  let f := (CP3 q k c).coeff
  let w := PrimeAP.width q
  let n := PrimeAP.cellCount q
  let bl := PrimeAP.baseLength q
  let len := PrimeAP.span q k
  have hbl_span : bl ≤ len := hbl_le.trans ((Nat.le_add_right _ _).trans limL)
  have fit : Fits w len f := fun i hi => (class_le_scalar3 hm hc k i).trans_lt (hfit i hi)
  have pack : rows.data c = packed w len f := lanes3 hm rows hfit hc
  let C := hits w ((bl + 3) / 4) (trim w bl (rows.data c)) 4
  let M := weights w ((bl + 3) / 4) (trim w bl (rows.data c)) 4
  have eqC : C = ∑ i ∈ range bl, f i := by dsimp only [C]; rw [pack]; exact hits_eq3 wl wu hbl_span cap f fit
  have eqM : M = ∑ i ∈ range bl, i * f i := by
    have a := lowMoment_eq3 wl wu hbl_span cap 0 f fit
    rw [← pack, low_eq] at a
    simpa only [zero_mul, Nat.zero_add, moment] using a
  have hvan (i : ℕ) (hi : bl ≤ i) : f i = 0 := by
    dsimp only [f]; rw [hk]; exact base_vanish3 hm hc hi
  have hmom (off m : ℕ) (hmle : bl ≤ m) : moment off f m = off * C + M := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmle
    rw [moment, sum_range_add]
    have hz : (∑ i ∈ range d, (off + (bl + i)) * f (bl + i)) = 0 :=
      sum_eq_zero fun i _ => by rw [hvan (bl + i) (Nat.le_add_right bl i), mul_zero]
    rw [hz, add_zero, eqC, eqM, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hword (u : Bool) : ones (4 * w) (n + 1) * (offset3 q k u * C + M) = momentWord3 rows c u := by
    have hu_le : bl ≤ cut03 q k u := by cases u <;> assumption
    have hlim : cut03 q k u + 4 * n ≤ len := by cases u <;> assumption
    have hol : offset3 q k u ≤ 2 ^ 26 := by cases u <;> assumption
    rw [momentWord3, pack, samples_eq3 wl wu hol hlim cap sz f fit, constant_eq (4 * w) (n + 1) _ (by omega)]
    exact pack_congr _ _ fun i _ => (hmom (offset3 q k u) (cut03 q k u + 4 * i) (hu_le.trans (Nat.le_add_right _ _))).symm
  unfold pair3_k1
  rw [withStats_eq, force_eq, force_eq, force_eq]
  change next (ones (4 * w) (n + 1) * (offset3 q 1 false * C + M))
    (ones (4 * w) (n + 1) * (offset3 q 1 true * C + M)) = _
  have ho (u : Bool) : offset3 q 1 u = offset3 q k u := by rw [hk]
  rw [ho false, ho true, hword false, hword true]

theorem pair3_k1_eq {q c : ℕ} (hm : PrimeAP.Good q) (hc : c < size q)
    (rows : Rows3 q 1) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q 1) (SP3 q 1).coeff)
    {α : Type} (next : ℕ → ℕ → α) :
    pair3_k1 q (rows.data c) next = next (momentWord3 rows c false) (momentWord3 rows c true) :=
  pair3_k1_aux rfl hm hc rows hfit next

def readAt (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0

def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => force3 x fun x' => forceList xs fun xs' => k (x' :: xs')

theorem forceList_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) : forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => rw [forceList, force3_eq, ih]

def forceLayer {α : Type} : List (ℕ × List ℕ) → (List (ℕ × List ℕ) → α) → α
  | [], k => k []
  | (d, xs) :: rest, k => forceList xs fun xs' => forceLayer rest fun rest' => k ((d, xs') :: rest')

theorem forceLayer_eq {α : Type} (L : List (ℕ × List ℕ)) (k : List (ℕ × List ℕ) → α) :
    forceLayer L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨d, xs⟩
    rw [forceLayer, forceList_eq, ih]

def lookupLayer : List (ℕ × List ℕ) → ℕ → List ℕ
  | [], _ => []
  | (d', xs) :: rest, d => if d' == d then xs else lookupLayer rest d

def evalLayer (L : List (ℕ × List ℕ)) (d r : ℕ) : ℕ :=
  IntegerMachine.read (lookupLayer L d) r

private theorem lookupLayer_map {f : ℕ → List ℕ} :
    ∀ {ds : List ℕ}, ds.Nodup → ∀ {d : ℕ}, d ∈ ds →
      lookupLayer (ds.map fun x => (x, f x)) d = f d
  | [], _, _, h => by simp at h
  | a :: ds, hnd, d, hmem => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, lookupLayer]
    by_cases hda : a = d
    · subst hda; simp
    · have hbeq : (a == d) = false := beq_eq_false_iff_ne.mpr hda
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have hmem' : d ∈ ds := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact (hda rfl).elim
        · exact h
      exact lookupLayer_map hnd' hmem'

def buildInitLayer (q : ℕ) (c1 : ℕ → ℕ) : List (ℕ × List ℕ) :=
  (divsList3 (size q)).map fun d => (d, initLayer3 q c1 d)

def buildMulLayer (q k : ℕ) (sq : Bool) (U V : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  (divsList3 (size q)).map fun d => (d, mulLayer3 q d k sq (evalLayer U d) (evalLayer V d))

private theorem div_mem_divsList3 {q d : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q) :
    d ∈ divsList3 (size q) := by
  have hfin := (divsList3_spec hm).2
  have hmem : d ∈ (divsList3 (size q)).toFinset := by
    rw [hfin]; exact Nat.mem_divisors.mpr ⟨hd, (size_pos hm).ne'⟩
  exact List.mem_toFinset.mp hmem

theorem buildInitLayer_valid {q : ℕ} (hm : PrimeAP.Good q) (first : Rows3 q 1) :
    ValidLayer3 hm 1 (evalLayer (buildInitLayer q first.data)) := by
  intro d hd r hr
  unfold evalLayer buildInitLayer
  rw [lookupLayer_map (divsList3_spec hm).1 (div_mem_divsList3 hm hd)]
  exact initLayer3_valid hm first d hd r hr

theorem buildMulLayer_valid {q a b : ℕ} (hm : PrimeAP.Good q) (ha : 1 ≤ a) (hb : 1 ≤ b) (sq : Bool)
    (U V : List (ℕ × List ℕ)) (same : sq = true → U = V)
    (hU : ValidLayer3 hm a (evalLayer U)) (hV : ValidLayer3 hm b (evalLayer V)) :
    ValidLayer3 hm (a + b) (evalLayer (buildMulLayer q (a + b) sq U V)) := by
  intro d hd r hr
  unfold evalLayer buildMulLayer
  rw [lookupLayer_map (divsList3_spec hm).1 (div_mem_divsList3 hm hd)]
  exact mulLayer3_valid hm ha hb sq (evalLayer U) (evalLayer V) (fun h => by rw [same h]) hU hV d hd r hr

def layerRows3 {q k : ℕ} (hm : PrimeAP.Good q) (hk : 2 ≤ k) (L : List (ℕ × List ℕ))
    (hL : ValidLayer3 hm k (evalLayer L)) : Rows3 q k where
  data c := reconstructClass3 q k c (evalLayer L)
  correct c hc := reconstructClass3_exact hm hk hc (evalLayer L) hL

def addOddK1Aux (q wt c : ℕ) (getRow : ℕ → ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | _, [] => ([], [])
  | f :: fs, t :: ts =>
    force3 (getRow c) fun x =>
    pair3_k1 q x fun l u =>
    force3 (f + wt * l) fun f' =>
    force3 (t + wt * u) fun t' =>
      match addOddK1Aux q wt (c + 1) getRow fs ts with
      | (fs', ts') => (f' :: fs', t' :: ts')

private theorem addOddK1Aux_spec {q wt : ℕ} (hm : PrimeAP.Good q)
    (rows : Rows3 q 1) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q 1) (SP3 q 1).coeff) :
    ∀ (fs ts : List ℕ) (c : ℕ), fs.length = ts.length → c + fs.length ≤ size q →
      let res := addOddK1Aux q wt c rows.data fs ts
      res.1.length = fs.length ∧ res.2.length = fs.length ∧
      ∀ i < fs.length,
        readAt res.1 i = readAt fs i + wt * momentWord3 rows (c + i) false ∧
        readAt res.2 i = readAt ts i + wt * momentWord3 rows (c + i) true
  | [], [], _, _, _ => by simp [addOddK1Aux]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | f :: fs, t :: ts, c, hlen, hcap => by
    simp only [List.length_cons] at hlen hcap
    have hc : c < size q := by omega
    have ih := addOddK1Aux_spec (wt := wt) hm rows hfit fs ts (c + 1) (by omega) (by omega)
    dsimp only at ih ⊢
    rw [addOddK1Aux, force3_eq, pair3_k1_eq hm hc rows hfit,
      force3_eq, force3_eq]
    refine ⟨by simp [ih.1], by simp [ih.2.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [readAt]
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' : i < fs.length := by omega
      have step := ih.2.2 i hi'
      simpa only [readAt, List.getD_cons_succ, show c + (i + 1) = c + 1 + i by omega] using step

def addOddAux (q k wt c : ℕ) (getRow : ℕ → ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | _, [] => ([], [])
  | f :: fs, t :: ts =>
    force3 (getRow c) fun x =>
    pair3 q k x fun l u =>
    force3 (f + wt * l) fun f' =>
    force3 (t + wt * u) fun t' =>
      match addOddAux q k wt (c + 1) getRow fs ts with
      | (fs', ts') => (f' :: fs', t' :: ts')

def addEvenAux (q k wt c : ℕ) (getRow : ℕ → ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | _, [] => ([], [])
  | f :: fs, t :: ts =>
    force3 (getRow c) fun x =>
    pair3 q k x fun l u =>
    force3 (f + wt * u) fun f' =>
    force3 (t + wt * l) fun t' =>
      match addEvenAux q k wt (c + 1) getRow fs ts with
      | (fs', ts') => (f' :: fs', t' :: ts')

private theorem addOddAux_spec {q k wt : ℕ} (hm : PrimeAP.Good q) (hk : k ≤ 7)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff) :
    ∀ (fs ts : List ℕ) (c : ℕ), fs.length = ts.length → c + fs.length ≤ size q →
      let res := addOddAux q k wt c rows.data fs ts
      res.1.length = fs.length ∧ res.2.length = fs.length ∧
      ∀ i < fs.length,
        readAt res.1 i = readAt fs i + wt * momentWord3 rows (c + i) false ∧
        readAt res.2 i = readAt ts i + wt * momentWord3 rows (c + i) true
  | [], [], _, _, _ => by simp [addOddAux]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | f :: fs, t :: ts, c, hlen, hcap => by
    simp only [List.length_cons] at hlen hcap
    have hc : c < size q := by omega
    have ih := addOddAux_spec (wt := wt) hm hk rows hfit fs ts (c + 1) (by omega) (by omega)
    dsimp only at ih ⊢
    rw [addOddAux, force3_eq, pair3_eq hm hk hc rows hfit,
      force3_eq, force3_eq]
    refine ⟨by simp [ih.1], by simp [ih.2.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [readAt]
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' : i < fs.length := by omega
      have step := ih.2.2 i hi'
      simpa only [readAt, List.getD_cons_succ, show c + (i + 1) = c + 1 + i by omega] using step

private theorem addEvenAux_spec {q k wt : ℕ} (hm : PrimeAP.Good q) (hk : k ≤ 7)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff) :
    ∀ (fs ts : List ℕ) (c : ℕ), fs.length = ts.length → c + fs.length ≤ size q →
      let res := addEvenAux q k wt c rows.data fs ts
      res.1.length = fs.length ∧ res.2.length = fs.length ∧
      ∀ i < fs.length,
        readAt res.1 i = readAt fs i + wt * momentWord3 rows (c + i) true ∧
        readAt res.2 i = readAt ts i + wt * momentWord3 rows (c + i) false
  | [], [], _, _, _ => by simp [addEvenAux]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | f :: fs, t :: ts, c, hlen, hcap => by
    simp only [List.length_cons] at hlen hcap
    have hc : c < size q := by omega
    have ih := addEvenAux_spec (wt := wt) hm hk rows hfit fs ts (c + 1) (by omega) (by omega)
    dsimp only at ih ⊢
    rw [addEvenAux, force3_eq, pair3_eq hm hk hc rows hfit,
      force3_eq, force3_eq]
    refine ⟨by simp [ih.1], by simp [ih.2.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [readAt]
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' : i < fs.length := by omega
      have step := ih.2.2 i hi'
      simpa only [readAt, List.getD_cons_succ, show c + (i + 1) = c + 1 + i by omega] using step

def checkAccAux (d w cw n gLo gHi b : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [] => true
  | ff :: ffs, ft :: fts, tf :: tfs, tt :: tts =>
    pageTest cw n (gLo + widenLane d w cw (cut w n 0 ft)) (b + widenLane d w cw (cut w n 0 ff)) &&
    pageTest cw n (b + widenLane d w cw (cut w n 1 tf)) (gHi + widenLane d w cw (cut w n 1 tt)) &&
    checkAccAux d w cw n gLo gHi b ffs fts tfs tts
  | _, _, _, _ => false

def checkAcc4 (q gLo gHi : ℕ) (ff ft tf tt : List ℕ) : Bool :=
  let w := 4 * PrimeAP.width q
  let cw := cellW q
  let d := PrimeAP.gridDepth q
  let n := PrimeAP.cellCount q
  force3 gLo fun gLo =>
  force3 gHi fun gHi =>
  force3 (ones cw n * Thresholds.bias) fun b =>
  checkAccAux d w cw n gLo gHi b ff ft tf tt

private theorem checkAccAux_sound (d w cw n gLo gHi b : ℕ) :
    ∀ (ff ft tf tt : List ℕ),
      ff.length = ft.length → ff.length = tf.length → ff.length = tt.length →
      checkAccAux d w cw n gLo gHi b ff ft tf tt = true →
      ∀ c < ff.length,
        (pageTest cw n (gLo + widenLane d w cw (cut w n 0 (readAt ft c)))
           (b + widenLane d w cw (cut w n 0 (readAt ff c))) &&
         pageTest cw n (b + widenLane d w cw (cut w n 1 (readAt tf c)))
           (gHi + widenLane d w cw (cut w n 1 (readAt tt c)))) = true
  | [], [], [], [], _, _, _, _, _, hc => by simp at hc
  | ff :: ffs, ft :: fts, tf :: tfs, tt :: tts, h1, h2, h3, hok, c, hc => by
    simp only [List.length_cons] at h1 h2 h3 hc
    simp only [checkAccAux, Bool.and_eq_true_iff] at hok
    cases c with
    | zero =>
      simp only [readAt, List.getD_cons_zero, Bool.and_eq_true_iff]
      exact hok.1
    | succ c =>
      exact checkAccAux_sound d w cw n gLo gHi b ffs fts tfs tts
        (by omega) (by omega) (by omega) hok.2 c (by omega)
  | [], _ :: _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _, _, _ => by simp at h3

private def stepOddK1 (q wt cStart : ℕ) (getRow : ℕ → ℕ) (ff tf : List ℕ) (next : List ℕ → List ℕ → Bool) : Bool :=
  match addOddK1Aux q wt cStart getRow ff tf with
  | (ff0, tf0) => forceList ff0 fun ff' => forceList tf0 fun tf' => next ff' tf'

private def stepOdd (q k wt cStart : ℕ) (getRow : ℕ → ℕ) (ff tf : List ℕ) (next : List ℕ → List ℕ → Bool) : Bool :=
  match addOddAux q k wt cStart getRow ff tf with
  | (ff0, tf0) => forceList ff0 fun ff' => forceList tf0 fun tf' => next ff' tf'

private def stepEven (q k wt cStart : ℕ) (getRow : ℕ → ℕ) (ft tt : List ℕ) (next : List ℕ → List ℕ → Bool) : Bool :=
  match addEvenAux q k wt cStart getRow ft tt with
  | (ft0, tt0) => forceList ft0 fun ft' => forceList tt0 fun tt' => next ft' tt'

private theorem stepOddK1_sound {q wt cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q)
    (rows : Rows3 q 1) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q 1) (SP3 q 1).coeff)
    (ff tf : List ℕ) (hf : ff.length = cCount) (ht : tf.length = cCount)
    (next : List ℕ → List ℕ → Bool)
    (hok : stepOddK1 q wt cStart rows.data ff tf next = true) :
    ∃ ff' tf', ff'.length = cCount ∧ tf'.length = cCount ∧
      (∀ i < cCount,
        readAt ff' i = readAt ff i + wt * momentWord3 rows (cStart + i) false ∧
        readAt tf' i = readAt tf i + wt * momentWord3 rows (cStart + i) true) ∧
      next ff' tf' = true := by
  unfold stepOddK1 at hok
  have sp := addOddK1Aux_spec (wt := wt) hm rows hfit ff tf cStart (hf.trans ht.symm) (by omega)
  dsimp only at sp
  cases hp : addOddK1Aux q wt cStart rows.data ff tf with
  | mk ff0 tf0 =>
    rw [hp] at hok sp
    dsimp only at hok sp
    rw [forceList_eq, forceList_eq] at hok
    exact ⟨ff0, tf0, sp.1.trans hf, sp.2.1.trans hf, fun i hi => sp.2.2 i (hf.symm ▸ hi), hok⟩

private theorem stepOdd_sound {q k wt cStart cCount : ℕ} (hm : PrimeAP.Good q) (hk : k ≤ 7)
    (hcap : cStart + cCount ≤ size q)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ff tf : List ℕ) (hf : ff.length = cCount) (ht : tf.length = cCount)
    (next : List ℕ → List ℕ → Bool)
    (hok : stepOdd q k wt cStart rows.data ff tf next = true) :
    ∃ ff' tf', ff'.length = cCount ∧ tf'.length = cCount ∧
      (∀ i < cCount,
        readAt ff' i = readAt ff i + wt * momentWord3 rows (cStart + i) false ∧
        readAt tf' i = readAt tf i + wt * momentWord3 rows (cStart + i) true) ∧
      next ff' tf' = true := by
  unfold stepOdd at hok
  have sp := addOddAux_spec (wt := wt) hm hk rows hfit ff tf cStart (hf.trans ht.symm) (by omega)
  dsimp only at sp
  cases hp : addOddAux q k wt cStart rows.data ff tf with
  | mk ff0 tf0 =>
    rw [hp] at hok sp
    dsimp only at hok sp
    rw [forceList_eq, forceList_eq] at hok
    exact ⟨ff0, tf0, sp.1.trans hf, sp.2.1.trans hf, fun i hi => sp.2.2 i (hf.symm ▸ hi), hok⟩

private theorem stepEven_sound {q k wt cStart cCount : ℕ} (hm : PrimeAP.Good q) (hk : k ≤ 7)
    (hcap : cStart + cCount ≤ size q)
    (rows : Rows3 q k) (hfit : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ft tt : List ℕ) (hf : ft.length = cCount) (ht : tt.length = cCount)
    (next : List ℕ → List ℕ → Bool)
    (hok : stepEven q k wt cStart rows.data ft tt next = true) :
    ∃ ft' tt', ft'.length = cCount ∧ tt'.length = cCount ∧
      (∀ i < cCount,
        readAt ft' i = readAt ft i + wt * momentWord3 rows (cStart + i) true ∧
        readAt tt' i = readAt tt i + wt * momentWord3 rows (cStart + i) false) ∧
      next ft' tt' = true := by
  unfold stepEven at hok
  have sp := addEvenAux_spec (wt := wt) hm hk rows hfit ft tt cStart (hf.trans ht.symm) (by omega)
  dsimp only at sp
  cases hp : addEvenAux q k wt cStart rows.data ft tt with
  | mk ft0 tt0 =>
    rw [hp] at hok sp
    dsimp only at hok sp
    rw [forceList_eq, forceList_eq] at hok
    exact ⟨ft0, tt0, sp.1.trans hf, sp.2.1.trans hf, fun i hi => sp.2.2 i (hf.symm ▸ hi), hok⟩

private theorem stepInit_sound {q : ℕ} (hm : PrimeAP.Good q) (first : Rows3 q 1)
    (next : List ℕ → Bool) (hok : forceList (collectForce first.data (size q) []) next = true) :
    ∃ (c1L : List ℕ) (r1 : Rows3 q 1), r1.data = (fun c => IntegerMachine.read c1L c) ∧ next c1L = true := by
  rw [forceList_eq] at hok
  refine ⟨collectForce first.data (size q) [],
    ⟨fun c => IntegerMachine.read (collectForce first.data (size q) []) c,
      fun c hc => by rw [read_collectForce first.data (size q) c hc]; exact first.correct c hc⟩, rfl, hok⟩

private theorem stepInitLayer_sound {q : ℕ} (hm : PrimeAP.Good q) (r1 : Rows3 q 1)
    (next : List (ℕ × List ℕ) → Bool) (hok : forceLayer (buildInitLayer q r1.data) next = true) :
    ∃ L1, ValidLayer3 hm 1 (evalLayer L1) ∧ next L1 = true := by
  rw [forceLayer_eq] at hok
  exact ⟨buildInitLayer q r1.data, buildInitLayer_valid hm r1, hok⟩

private theorem scAt {q : ℕ} (sc : ScalarFits3 q) (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff := by
  have h := sc ⟨k - 1, by omega⟩
  have heq : k - 1 + 1 = k := by omega
  rwa [heq] at h

private theorem stepMulLayer_sound {q a b k : ℕ} (hm : PrimeAP.Good q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : a + b = k) (sq : Bool)
    (LA LB : List (ℕ × List ℕ)) (hsq : sq = true → LA = LB)
    (hA : ValidLayer3 hm a (evalLayer LA)) (hB : ValidLayer3 hm b (evalLayer LB))
    (next : List (ℕ × List ℕ) → Bool) (hok : forceLayer (buildMulLayer q k sq LA LB) next = true) :
    ∃ L, ValidLayer3 hm k (evalLayer L) ∧ next L = true := by
  subst hk
  rw [forceLayer_eq] at hok
  exact ⟨buildMulLayer q (a + b) sq LA LB, buildMulLayer_valid hm ha hb sq LA LB hsq hA hB, hok⟩

private def stage7 (q gLo gHi cStart : ℕ) (L3 L4 : List (ℕ × List ℕ)) (ff5 ft6 tf5 tt6 : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 7 false L3 L4) fun L7 =>
  stepOdd q 7 120 cStart (fun c => reconstructClass3 q 7 c (evalLayer L7)) ff5 tf5 fun ff7 tf7 =>
  checkAcc4 q gLo gHi ff7 ft6 tf7 tt6

private def stage6 (q gLo gHi cStart : ℕ) (L3 L4 : List (ℕ × List ℕ)) (ff5 ft4 tf5 tt4 : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 6 true L3 L3) fun L6 =>
  stepEven q 6 140 cStart (fun c => reconstructClass3 q 6 c (evalLayer L6)) ft4 tt4 fun ft6 tt6 =>
  stage7 q gLo gHi cStart L3 L4 ff5 ft6 tf5 tt6

private def stage5 (q gLo gHi cStart : ℕ) (L2 L3 L4 : List (ℕ × List ℕ)) (ff3 ft4 tf3 tt4 : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 5 false L2 L3) fun L5 =>
  stepOdd q 5 168 cStart (fun c => reconstructClass3 q 5 c (evalLayer L5)) ff3 tf3 fun ff5 tf5 =>
  stage6 q gLo gHi cStart L3 L4 ff5 ft4 tf5 tt4

private def stage4 (q gLo gHi cStart : ℕ) (L2 L3 : List (ℕ × List ℕ)) (ff3 ft2 tf3 tt2 : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 4 true L2 L2) fun L4 =>
  stepEven q 4 210 cStart (fun c => reconstructClass3 q 4 c (evalLayer L4)) ft2 tt2 fun ft4 tt4 =>
  stage5 q gLo gHi cStart L2 L3 L4 ff3 ft4 tf3 tt4

private def stage3 (q gLo gHi cStart : ℕ) (L1 L2 : List (ℕ × List ℕ)) (ff1 ft2 tf1 tt2 : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 3 false L1 L2) fun L3 =>
  stepOdd q 3 280 cStart (fun c => reconstructClass3 q 3 c (evalLayer L3)) ff1 tf1 fun ff3 tf3 =>
  stage4 q gLo gHi cStart L2 L3 ff3 ft2 tf3 tt2

private def stage2 (q gLo gHi cStart : ℕ) (L1 : List (ℕ × List ℕ)) (ff1 tf1 z : List ℕ) : Bool :=
  forceLayer (buildMulLayer q 2 true L1 L1) fun L2 =>
  stepEven q 2 420 cStart (fun c => reconstructClass3 q 2 c (evalLayer L2)) z z fun ft2 tt2 =>
  stage3 q gLo gHi cStart L1 L2 ff1 ft2 tf1 tt2

def streamCheckSlice3 (q gLo gHi cStart cCount : ℕ) (c1 : ℕ → ℕ) : Bool :=
  forceList (collectForce c1 (size q) []) fun c1L =>
  let c1f := fun c => IntegerMachine.read c1L c
  let z := List.replicate cCount 0
  stepOddK1 q 840 cStart c1f z z fun ff1 tf1 =>
  forceLayer (buildInitLayer q c1f) fun L1 =>
  stage2 q gLo gHi cStart L1 ff1 tf1 z

def streamCheck3 (q gLo gHi : ℕ) (c1 : ℕ → ℕ) : Bool :=
  streamCheckSlice3 q gLo gHi 0 (size q) c1

private theorem stage7_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L3 L4 : List (ℕ × List ℕ)}
    (hL3 : ValidLayer3 hm 3 (evalLayer L3)) (hL4 : ValidLayer3 hm 4 (evalLayer L4))
    {ff5 ft6 tf5 tt6 : List ℕ}
    (lf5 : ff5.length = cCount) (lt5 : tf5.length = cCount)
    (lf6 : ft6.length = cCount) (lt6 : tt6.length = cCount)
    (ok : stage7 q G.lo G.hi cStart L3 L4 ff5 ft6 tf5 tt6 = true) :
    ∃ (r7 : Rows3 q 7) (ff7 tf7 : List ℕ),
      ff7.length = cCount ∧ tf7.length = cCount ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff5 i + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf5 i + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage7 at ok
  obtain ⟨L7, hL7, ok⟩ := stepMulLayer_sound (a := 3) (b := 4) (k := 7) hm (by decide) (by decide) rfl false L3 L4 (by simp) hL3 hL4 _ ok
  let r7 : Rows3 q 7 := layerRows3 hm (by decide) L7 hL7
  obtain ⟨ff7, tf7, lf7, lt7, e7, ok⟩ := stepOdd_sound (wt := 120) hm (by decide) hcap r7 (scAt sc 7 (by decide) (by decide)) ff5 tf5 lf5 lt5 _ ok
  rw [checkAcc4, force3_eq, force3_eq, force3_eq] at ok
  exact ⟨r7, ff7, tf7, lf7, lt7, e7, ok⟩

private theorem stage6_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L3 L4 : List (ℕ × List ℕ)}
    (hL3 : ValidLayer3 hm 3 (evalLayer L3)) (hL4 : ValidLayer3 hm 4 (evalLayer L4))
    {ff5 ft4 tf5 tt4 : List ℕ}
    (lf5 : ff5.length = cCount) (lt5 : tf5.length = cCount)
    (lf4 : ft4.length = cCount) (lt4 : tt4.length = cCount)
    (ok : stage6 q G.lo G.hi cStart L3 L4 ff5 ft4 tf5 tt4 = true) :
    ∃ (r6 : Rows3 q 6) (r7 : Rows3 q 7) (ff7 ft6 tf7 tt6 : List ℕ),
      ff7.length = cCount ∧ ft6.length = cCount ∧ tf7.length = cCount ∧ tt6.length = cCount ∧
      (∀ i < cCount,
        readAt ft6 i = readAt ft4 i + 140 * momentWord3 r6 (cStart + i) true ∧
        readAt tt6 i = readAt tt4 i + 140 * momentWord3 r6 (cStart + i) false) ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff5 i + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf5 i + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage6 at ok
  obtain ⟨L6, hL6, ok⟩ := stepMulLayer_sound (a := 3) (b := 3) (k := 6) hm (by decide) (by decide) rfl true L3 L3 (fun _ => rfl) hL3 hL3 _ ok
  let r6 : Rows3 q 6 := layerRows3 hm (by decide) L6 hL6
  obtain ⟨ft6, tt6, lf6, lt6, e6, ok⟩ := stepEven_sound (wt := 140) hm (by decide) hcap r6 (scAt sc 6 (by decide) (by decide)) ft4 tt4 lf4 lt4 _ ok
  obtain ⟨r7, ff7, tf7, lf7, lt7, e7, ok⟩ := stage7_sound hm hcap G sc hL3 hL4 lf5 lt5 lf6 lt6 ok
  exact ⟨r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e6, e7, ok⟩

private theorem stage5_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L2 L3 L4 : List (ℕ × List ℕ)}
    (hL2 : ValidLayer3 hm 2 (evalLayer L2)) (hL3 : ValidLayer3 hm 3 (evalLayer L3))
    (hL4 : ValidLayer3 hm 4 (evalLayer L4)) {ff3 ft4 tf3 tt4 : List ℕ}
    (lf3 : ff3.length = cCount) (lt3 : tf3.length = cCount)
    (lf4 : ft4.length = cCount) (lt4 : tt4.length = cCount)
    (ok : stage5 q G.lo G.hi cStart L2 L3 L4 ff3 ft4 tf3 tt4 = true) :
    ∃ (r5 : Rows3 q 5) (r6 : Rows3 q 6) (r7 : Rows3 q 7) (ff7 ft6 tf7 tt6 : List ℕ),
      ff7.length = cCount ∧ ft6.length = cCount ∧ tf7.length = cCount ∧ tt6.length = cCount ∧
      (∀ i < cCount,
        readAt ft6 i = readAt ft4 i + 140 * momentWord3 r6 (cStart + i) true ∧
        readAt tt6 i = readAt tt4 i + 140 * momentWord3 r6 (cStart + i) false) ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff3 i + 168 * momentWord3 r5 (cStart + i) false + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf3 i + 168 * momentWord3 r5 (cStart + i) true + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage5 at ok
  obtain ⟨L5, hL5, ok⟩ := stepMulLayer_sound (a := 2) (b := 3) (k := 5) hm (by decide) (by decide) rfl false L2 L3 (by simp) hL2 hL3 _ ok
  let r5 : Rows3 q 5 := layerRows3 hm (by decide) L5 hL5
  obtain ⟨ff5, tf5, lf5, lt5, e5, ok⟩ := stepOdd_sound (wt := 168) hm (by decide) hcap r5 (scAt sc 5 (by decide) (by decide)) ff3 tf3 lf3 lt3 _ ok
  obtain ⟨r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e6, e7, ok⟩ := stage6_sound hm hcap G sc hL3 hL4 lf5 lt5 lf4 lt4 ok
  refine ⟨r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e6, fun i hi => ?_, ok⟩
  exact ⟨by rw [(e7 i hi).1, (e5 i hi).1], by rw [(e7 i hi).2, (e5 i hi).2]⟩

private theorem stage4_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L2 L3 : List (ℕ × List ℕ)}
    (hL2 : ValidLayer3 hm 2 (evalLayer L2)) (hL3 : ValidLayer3 hm 3 (evalLayer L3))
    {ff3 ft2 tf3 tt2 : List ℕ}
    (lf3 : ff3.length = cCount) (lt3 : tf3.length = cCount)
    (lf2 : ft2.length = cCount) (lt2 : tt2.length = cCount)
    (ok : stage4 q G.lo G.hi cStart L2 L3 ff3 ft2 tf3 tt2 = true) :
    ∃ (r4 : Rows3 q 4) (r5 : Rows3 q 5) (r6 : Rows3 q 6) (r7 : Rows3 q 7) (ff7 ft6 tf7 tt6 : List ℕ),
      ff7.length = cCount ∧ ft6.length = cCount ∧ tf7.length = cCount ∧ tt6.length = cCount ∧
      (∀ i < cCount,
        readAt ft6 i = readAt ft2 i + 210 * momentWord3 r4 (cStart + i) true + 140 * momentWord3 r6 (cStart + i) true ∧
        readAt tt6 i = readAt tt2 i + 210 * momentWord3 r4 (cStart + i) false + 140 * momentWord3 r6 (cStart + i) false) ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff3 i + 168 * momentWord3 r5 (cStart + i) false + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf3 i + 168 * momentWord3 r5 (cStart + i) true + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage4 at ok
  obtain ⟨L4, hL4, ok⟩ := stepMulLayer_sound (a := 2) (b := 2) (k := 4) hm (by decide) (by decide) rfl true L2 L2 (fun _ => rfl) hL2 hL2 _ ok
  let r4 : Rows3 q 4 := layerRows3 hm (by decide) L4 hL4
  obtain ⟨ft4, tt4, lf4, lt4, e4, ok⟩ := stepEven_sound (wt := 210) hm (by decide) hcap r4 (scAt sc 4 (by decide) (by decide)) ft2 tt2 lf2 lt2 _ ok
  obtain ⟨r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e6, e57, ok⟩ := stage5_sound hm hcap G sc hL2 hL3 hL4 lf3 lt3 lf4 lt4 ok
  refine ⟨r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, fun i hi => ?_, e57, ok⟩
  exact ⟨by rw [(e6 i hi).1, (e4 i hi).1], by rw [(e6 i hi).2, (e4 i hi).2]⟩

private theorem stage3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L1 L2 : List (ℕ × List ℕ)}
    (hL1 : ValidLayer3 hm 1 (evalLayer L1)) (hL2 : ValidLayer3 hm 2 (evalLayer L2))
    {ff1 ft2 tf1 tt2 : List ℕ}
    (lf1 : ff1.length = cCount) (lt1 : tf1.length = cCount)
    (lf2 : ft2.length = cCount) (lt2 : tt2.length = cCount)
    (ok : stage3 q G.lo G.hi cStart L1 L2 ff1 ft2 tf1 tt2 = true) :
    ∃ (r3 : Rows3 q 3) (r4 : Rows3 q 4) (r5 : Rows3 q 5) (r6 : Rows3 q 6) (r7 : Rows3 q 7) (ff7 ft6 tf7 tt6 : List ℕ),
      ff7.length = cCount ∧ ft6.length = cCount ∧ tf7.length = cCount ∧ tt6.length = cCount ∧
      (∀ i < cCount,
        readAt ft6 i = readAt ft2 i + 210 * momentWord3 r4 (cStart + i) true + 140 * momentWord3 r6 (cStart + i) true ∧
        readAt tt6 i = readAt tt2 i + 210 * momentWord3 r4 (cStart + i) false + 140 * momentWord3 r6 (cStart + i) false) ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff1 i + 280 * momentWord3 r3 (cStart + i) false + 168 * momentWord3 r5 (cStart + i) false + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf1 i + 280 * momentWord3 r3 (cStart + i) true + 168 * momentWord3 r5 (cStart + i) true + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage3 at ok
  obtain ⟨L3, hL3, ok⟩ := stepMulLayer_sound (a := 1) (b := 2) (k := 3) hm (by decide) (by decide) rfl false L1 L2 (by simp) hL1 hL2 _ ok
  let r3 : Rows3 q 3 := layerRows3 hm (by decide) L3 hL3
  obtain ⟨ff3, tf3, lf3, lt3, e3, ok⟩ := stepOdd_sound (wt := 280) hm (by decide) hcap r3 (scAt sc 3 (by decide) (by decide)) ff1 tf1 lf1 lt1 _ ok
  obtain ⟨r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e46, e57, ok⟩ := stage4_sound hm hcap G sc hL2 hL3 lf3 lt3 lf2 lt2 ok
  refine ⟨r3, r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e46, fun i hi => ?_, ok⟩
  exact ⟨by rw [(e57 i hi).1, (e3 i hi).1], by rw [(e57 i hi).2, (e3 i hi).2]⟩

private theorem stage2_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q) (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (sc : ScalarFits3 q) {L1 : List (ℕ × List ℕ)} (hL1 : ValidLayer3 hm 1 (evalLayer L1))
    {ff1 tf1 z : List ℕ}
    (lf1 : ff1.length = cCount) (lt1 : tf1.length = cCount) (lz : z.length = cCount)
    (ok : stage2 q G.lo G.hi cStart L1 ff1 tf1 z = true) :
    ∃ (r2 : Rows3 q 2) (r3 : Rows3 q 3) (r4 : Rows3 q 4) (r5 : Rows3 q 5) (r6 : Rows3 q 6) (r7 : Rows3 q 7)
      (ff7 ft6 tf7 tt6 : List ℕ),
      ff7.length = cCount ∧ ft6.length = cCount ∧ tf7.length = cCount ∧ tt6.length = cCount ∧
      (∀ i < cCount,
        readAt ft6 i = readAt z i + 420 * momentWord3 r2 (cStart + i) true + 210 * momentWord3 r4 (cStart + i) true + 140 * momentWord3 r6 (cStart + i) true ∧
        readAt tt6 i = readAt z i + 420 * momentWord3 r2 (cStart + i) false + 210 * momentWord3 r4 (cStart + i) false + 140 * momentWord3 r6 (cStart + i) false) ∧
      (∀ i < cCount,
        readAt ff7 i = readAt ff1 i + 280 * momentWord3 r3 (cStart + i) false + 168 * momentWord3 r5 (cStart + i) false + 120 * momentWord3 r7 (cStart + i) false ∧
        readAt tf7 i = readAt tf1 i + 280 * momentWord3 r3 (cStart + i) true + 168 * momentWord3 r5 (cStart + i) true + 120 * momentWord3 r7 (cStart + i) true) ∧
      checkAccAux (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
        (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6 = true := by
  unfold stage2 at ok
  obtain ⟨L2, hL2, ok⟩ := stepMulLayer_sound (a := 1) (b := 1) (k := 2) hm (by decide) (by decide) rfl true L1 L1 (fun _ => rfl) hL1 hL1 _ ok
  let r2 : Rows3 q 2 := layerRows3 hm (by decide) L2 hL2
  obtain ⟨ft2, tt2, lf2, lt2, e2, ok⟩ := stepEven_sound (wt := 420) hm (by decide) hcap r2 (scAt sc 2 (by decide) (by decide)) z z lz lz _ ok
  obtain ⟨r3, r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, e46, e37, ok⟩ := stage3_sound hm hcap G sc hL1 hL2 lf1 lt1 lf2 lt2 ok
  refine ⟨r2, r3, r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, fun i hi => ?_, e37, ok⟩
  exact ⟨by rw [(e46 i hi).1, (e2 i hi).1], by rw [(e46 i hi).2, (e2 i hi).2]⟩

private def makeFamily3 {q : ℕ} (r1 : Rows3 q 1) (r2 : Rows3 q 2) (r3 : Rows3 q 3)
    (r4 : Rows3 q 4) (r5 : Rows3 q 5) (r6 : Rows3 q 6) (r7 : Rows3 q 7) (sc : ScalarFits3 q) : Family3 q where
  rows m := match m with
    | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3 | ⟨3, _⟩ => r4
    | ⟨4, _⟩ => r5 | ⟨5, _⟩ => r6 | ⟨6, _⟩ => r7
  scalar := sc

abbrev ClassRangeOK3 (q cStart cCount : ℕ) : Prop :=
  ∀ c, cStart ≤ c → c < cStart + cCount → ∀ i < PrimeAP.cellCount q, checked3 q (res q c) i

theorem classRange_join3 {q s n m : ℕ}
    (l : ClassRangeOK3 q s n) (r : ClassRangeOK3 q (s + n) m) : ClassRangeOK3 q s (n + m) := by
  intro c hlo hhi i hi
  by_cases h : c < s + n
  · exact l c hlo h i hi
  · exact r c (by omega) (by omega) i hi

theorem allChecked_of_range3 {q : ℕ} (hm : PrimeAP.Good q)
    (all : ClassRangeOK3 q 0 (size q)) :
    ∀ a < q, a.Coprime q → ∀ i < PrimeAP.cellCount q, checked3 q a i := by
  intro a ha hcop i hi
  have hloc := (cls_spec hm hcop).1
  have hres : res q (cls q a) = a := (cls_spec hm hcop).2.trans (Nat.mod_eq_of_lt ha)
  rw [← hres]
  exact all (cls q a) (Nat.zero_le _) (by simpa only [Nat.zero_add] using hloc) i hi

theorem streamCheckSlice3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (first : Rows3 q 1) (sc : ScalarFits3 q)
    (ok : streamCheckSlice3 q G.lo G.hi cStart cCount first.data = true) :
    ClassRangeOK3 q cStart cCount := by
  unfold streamCheckSlice3 at ok
  obtain ⟨c1L, r1, hr1, ok⟩ := stepInit_sound hm first _ ok
  dsimp only at ok
  rw [← hr1] at ok
  let z := List.replicate cCount 0
  have hz_len : z.length = cCount := List.length_replicate
  have hz_read (i : ℕ) (hi : i < cCount) : readAt z i = 0 := by
    simp [readAt, z, List.getD_eq_getElem?_getD, hi]
  obtain ⟨ff1, tf1, lf1, lt1, e1, ok⟩ := stepOddK1_sound (wt := 840) hm hcap r1 (scAt sc 1 (by decide) (by decide)) z z hz_len hz_len _ ok
  obtain ⟨L1, hL1, ok⟩ := stepInitLayer_sound hm r1 _ ok
  obtain ⟨r2, r3, r4, r5, r6, r7, ff7, ft6, tf7, tt6, lf7, lf6, lt7, lt6, eEv, eOd, ok⟩ :=
    stage2_sound hm hcap G sc hL1 lf1 lt1 hz_len ok
  let F : Family3 q := makeFamily3 r1 r2 r3 r4 r5 r6 r7 sc
  have hcheck := checkAccAux_sound (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
    (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6
    (lf7.trans lf6.symm) (lf7.trans lt7.symm) (lf7.trans lt6.symm) ok
  intro c hlo hhi i hi
  have hc : c < size q := by omega
  let idx := c - cStart
  have hidx : idx < cCount := by dsimp [idx]; omega
  have hc_eq : cStart + idx = c := Nat.add_sub_of_le hlo
  apply CellPages3.sound3 hm hc G F _ i hi
  have hokc := hcheck idx (lf7.symm ▸ hidx)
  have hff : readAt ff7 idx = aggregate3 F c false false := by
    rw [(eOd idx hidx).1, (e1 idx hidx).1, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.positive, Bool.false_eq_true, ite_false,
      Bool.false_xor, F, makeFamily3]
  have hft : readAt ft6 idx = aggregate3 F c false true := by
    rw [(eEv idx hidx).1, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.negative, ite_true,
      Bool.false_xor, F, makeFamily3]
  have htf : readAt tf7 idx = aggregate3 F c true false := by
    rw [(eOd idx hidx).2, (e1 idx hidx).2, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.positive, Bool.false_eq_true, ite_false,
      Bool.true_xor, Bool.not_false, F, makeFamily3]
  have htt : readAt tt6 idx = aggregate3 F c true true := by
    rw [(eEv idx hidx).2, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.negative, ite_true,
      Bool.true_xor, Bool.not_true, F, makeFamily3]
  unfold check3
  dsimp only at hokc ⊢
  rw [← hff, ← hft, ← htf, ← htt]
  exact hokc

theorem streamCheck3_sound {q : ℕ} (hm : PrimeAP.Good q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (first : Rows3 q 1) (sc : ScalarFits3 q)
    (ok : streamCheck3 q G.lo G.hi first.data = true) :
    ∀ a < q, a.Coprime q → ∀ i < PrimeAP.cellCount q, checked3 q a i :=
  allChecked_of_range3 hm (streamCheckSlice3_sound hm (by omega) G first sc ok)

theorem validLayer_of_list3 {q k : ℕ} (hm : PrimeAP.Good q) (L : List (ℕ × List ℕ))
    (h : ∀ d, (hd : d ∣ size q) → DivOK3 hm hd k (lookupLayer L d)) :
    ValidLayer3 hm k (evalLayer L) :=
  fun d hd r hr => h d hd r hr

private def pstage7 (q gLo gHi cStart : ℕ) (L7 : List (ℕ × List ℕ)) (ff5 ft6 tf5 tt6 : List ℕ) : Bool :=
  stepOdd q 7 120 cStart (fun c => reconstructClass3 q 7 c (evalLayer L7)) ff5 tf5 fun ff7 tf7 =>
    checkAcc4 q gLo gHi ff7 ft6 tf7 tt6

private def pstage6 (q gLo gHi cStart : ℕ) (L6 L7 : List (ℕ × List ℕ)) (ff5 ft4 tf5 tt4 : List ℕ) : Bool :=
  stepEven q 6 140 cStart (fun c => reconstructClass3 q 6 c (evalLayer L6)) ft4 tt4 fun ft6 tt6 =>
    pstage7 q gLo gHi cStart L7 ff5 ft6 tf5 tt6

private def pstage5 (q gLo gHi cStart : ℕ) (L5 L6 L7 : List (ℕ × List ℕ)) (ff3 ft4 tf3 tt4 : List ℕ) : Bool :=
  stepOdd q 5 168 cStart (fun c => reconstructClass3 q 5 c (evalLayer L5)) ff3 tf3 fun ff5 tf5 =>
    pstage6 q gLo gHi cStart L6 L7 ff5 ft4 tf5 tt4

private def pstage4 (q gLo gHi cStart : ℕ) (L4 L5 L6 L7 : List (ℕ × List ℕ)) (ff3 ft2 tf3 tt2 : List ℕ) : Bool :=
  stepEven q 4 210 cStart (fun c => reconstructClass3 q 4 c (evalLayer L4)) ft2 tt2 fun ft4 tt4 =>
    pstage5 q gLo gHi cStart L5 L6 L7 ff3 ft4 tf3 tt4

private def pstage3 (q gLo gHi cStart : ℕ) (L3 L4 L5 L6 L7 : List (ℕ × List ℕ)) (ff1 ft2 tf1 tt2 : List ℕ) : Bool :=
  stepOdd q 3 280 cStart (fun c => reconstructClass3 q 3 c (evalLayer L3)) ff1 tf1 fun ff3 tf3 =>
    pstage4 q gLo gHi cStart L4 L5 L6 L7 ff3 ft2 tf3 tt2

private def pstage2 (q gLo gHi cStart : ℕ) (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ)) (ff1 tf1 z : List ℕ) : Bool :=
  stepEven q 2 420 cStart (fun c => reconstructClass3 q 2 c (evalLayer L2)) z z fun ft2 tt2 =>
    pstage3 q gLo gHi cStart L3 L4 L5 L6 L7 ff1 ft2 tf1 tt2

def checkPrecompSlice3 (q gLo gHi cStart cCount : ℕ) (c1 : ℕ → ℕ)
    (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ)) : Bool :=
  let z := List.replicate cCount 0
  stepOddK1 q 840 cStart c1 z z fun ff1 tf1 =>
    pstage2 q gLo gHi cStart L2 L3 L4 L5 L6 L7 ff1 tf1 z

set_option maxHeartbeats 800000 in
theorem checkPrecompSlice3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q)
    (G : Grid3 q 0 (PrimeAP.cellCount q))
    (r1 : Rows3 q 1) (sc : ScalarFits3 q)
    (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ))
    (hL2 : ValidLayer3 hm 2 (evalLayer L2)) (hL3 : ValidLayer3 hm 3 (evalLayer L3))
    (hL4 : ValidLayer3 hm 4 (evalLayer L4)) (hL5 : ValidLayer3 hm 5 (evalLayer L5))
    (hL6 : ValidLayer3 hm 6 (evalLayer L6)) (hL7 : ValidLayer3 hm 7 (evalLayer L7))
    (ok : checkPrecompSlice3 q G.lo G.hi cStart cCount r1.data L2 L3 L4 L5 L6 L7 = true) :
    ClassRangeOK3 q cStart cCount := by
  unfold checkPrecompSlice3 at ok
  let z := List.replicate cCount 0
  have hz_len : z.length = cCount := List.length_replicate
  have hz_read (i : ℕ) (hi : i < cCount) : readAt z i = 0 := by
    simp [readAt, z, List.getD_eq_getElem?_getD, hi]
  obtain ⟨r2, hr2⟩ : ∃ r : Rows3 q 2, r.data = fun c => reconstructClass3 q 2 c (evalLayer L2) :=
    ⟨layerRows3 hm (by decide) L2 hL2, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ r : Rows3 q 3, r.data = fun c => reconstructClass3 q 3 c (evalLayer L3) :=
    ⟨layerRows3 hm (by decide) L3 hL3, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ r : Rows3 q 4, r.data = fun c => reconstructClass3 q 4 c (evalLayer L4) :=
    ⟨layerRows3 hm (by decide) L4 hL4, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ r : Rows3 q 5, r.data = fun c => reconstructClass3 q 5 c (evalLayer L5) :=
    ⟨layerRows3 hm (by decide) L5 hL5, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ r : Rows3 q 6, r.data = fun c => reconstructClass3 q 6 c (evalLayer L6) :=
    ⟨layerRows3 hm (by decide) L6 hL6, rfl⟩
  obtain ⟨r7, hr7⟩ : ∃ r : Rows3 q 7, r.data = fun c => reconstructClass3 q 7 c (evalLayer L7) :=
    ⟨layerRows3 hm (by decide) L7 hL7, rfl⟩
  obtain ⟨ff1, tf1, lf1, lt1, e1, ok⟩ :=
    stepOddK1_sound (wt := 840) hm hcap r1 (scAt sc 1 (by decide) (by decide)) z z hz_len hz_len _ ok
  unfold pstage2 at ok; rw [← hr2] at ok
  obtain ⟨ft2, tt2, lf2, lt2, e2, ok⟩ :=
    stepEven_sound (wt := 420) hm (by decide) hcap r2 (scAt sc 2 (by decide) (by decide)) z z hz_len hz_len _ ok
  unfold pstage3 at ok; rw [← hr3] at ok
  obtain ⟨ff3, tf3, lf3, lt3, e3, ok⟩ :=
    stepOdd_sound (wt := 280) hm (by decide) hcap r3 (scAt sc 3 (by decide) (by decide)) ff1 tf1 lf1 lt1 _ ok
  unfold pstage4 at ok; rw [← hr4] at ok
  obtain ⟨ft4, tt4, lf4, lt4, e4, ok⟩ :=
    stepEven_sound (wt := 210) hm (by decide) hcap r4 (scAt sc 4 (by decide) (by decide)) ft2 tt2 lf2 lt2 _ ok
  unfold pstage5 at ok; rw [← hr5] at ok
  obtain ⟨ff5, tf5, lf5, lt5, e5, ok⟩ :=
    stepOdd_sound (wt := 168) hm (by decide) hcap r5 (scAt sc 5 (by decide) (by decide)) ff3 tf3 lf3 lt3 _ ok
  unfold pstage6 at ok; rw [← hr6] at ok
  obtain ⟨ft6, tt6, lf6, lt6, e6, ok⟩ :=
    stepEven_sound (wt := 140) hm (by decide) hcap r6 (scAt sc 6 (by decide) (by decide)) ft4 tt4 lf4 lt4 _ ok
  unfold pstage7 at ok; rw [← hr7] at ok
  obtain ⟨ff7, tf7, lf7, lt7, e7, ok⟩ :=
    stepOdd_sound (wt := 120) hm (by decide) hcap r7 (scAt sc 7 (by decide) (by decide)) ff5 tf5 lf5 lt5 _ ok
  rw [checkAcc4, force3_eq, force3_eq, force3_eq] at ok
  let F : Family3 q := makeFamily3 r1 r2 r3 r4 r5 r6 r7 sc
  have hcheck := checkAccAux_sound (PrimeAP.gridDepth q) (4 * PrimeAP.width q) (cellW q) (PrimeAP.cellCount q) G.lo G.hi
    (ones (cellW q) (PrimeAP.cellCount q) * Thresholds.bias) ff7 ft6 tf7 tt6
    (lf7.trans lf6.symm) (lf7.trans lt7.symm) (lf7.trans lt6.symm) ok
  intro c hlo hhi i hi
  have hc : c < size q := by omega
  let idx := c - cStart
  have hidx : idx < cCount := by dsimp [idx]; omega
  have hc_eq : cStart + idx = c := Nat.add_sub_of_le hlo
  apply CellPages3.sound3 hm hc G F _ i hi
  have hokc := hcheck idx (lf7.symm ▸ hidx)
  have hff : readAt ff7 idx = aggregate3 F c false false := by
    rw [(e7 idx hidx).1, (e5 idx hidx).1, (e3 idx hidx).1, (e1 idx hidx).1, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.positive, Bool.false_eq_true, ite_false,
      Bool.false_xor, F, makeFamily3]
  have hft : readAt ft6 idx = aggregate3 F c false true := by
    rw [(e6 idx hidx).1, (e4 idx hidx).1, (e2 idx hidx).1, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.negative, ite_true,
      Bool.false_xor, F, makeFamily3]
  have htf : readAt tf7 idx = aggregate3 F c true false := by
    rw [(e7 idx hidx).2, (e5 idx hidx).2, (e3 idx hidx).2, (e1 idx hidx).2, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.positive, Bool.false_eq_true, ite_false,
      Bool.true_xor, Bool.not_false, F, makeFamily3]
  have htt : readAt tt6 idx = aggregate3 F c true true := by
    rw [(e6 idx hidx).2, (e4 idx hidx).2, (e2 idx hidx).2, hz_read idx hidx, Nat.zero_add, hc_eq]
    simp only [aggregate3, SignedRows.part, SignedRows.negative, ite_true,
      Bool.true_xor, Bool.not_true, F, makeFamily3]
  unfold check3
  dsimp only at hokc ⊢
  rw [← hff, ← hft, ← htf, ← htt]
  exact hokc

end PrimeAP.Streaming3
