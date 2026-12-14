import Conjectures.Cuts.Task1e6f865cb896baafce502f88.BridgeAndCheck
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.AnalyticTail
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.WheelExt
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.PeriodCert
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.RegistersExt
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.PinsExt
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.ScalarExt
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Algebra

-- ============================================================================
-- 1. NodeCertEven & CellCheckEven
-- ============================================================================
namespace Even4AP.NodeCertEven
open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer PrimePowerAP.Long PrimePowerAP.FiniteBand
open PrimePowerAP.LogShort PrimePowerAP.Density PrimePowerAP.SharpLong
open PrimePowerAP.Rank PrimePowerAP.Center PrimePowerAP.Registers
open scoped ArithmeticFunction.Moebius

abbrev cap : ℕ := 1000000000
def fac (q : ℕ) := Center.F * Rank.denominator q
def den (q : ℕ) := 840 * (Even4AP.rate q : ℕ) * fac q

def enclosureEven (q j nz : ℕ) (s c : Box) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := Even4AP.allowance q
  ⟨f * s.lo + 840 * h * c.lo - 840 * f * nz * d * (j + 1),
   f * s.hi + 840 * h * c.hi + 840 * f * (nz * d + 13) * (j + 1)⟩

noncomputable def boxEven (q a x : ℕ) : Box :=
  let r := Even4AP.rate q
  let j := logBin r x
  enclosureEven q j (nonzeroDivs cap x).card (ShortInt.shortBox r q cap a j) (Center.center r cap x)

private theorem clear_denEven {f rd R0 F0 H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R0) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840 * R0 * f) (rcenter : rd * ρ = 840 * H * (F0 * R0))
    (hlog : R0 * L ≤ J) (slo : sl = (840 * R0) * l) (shi : su = (840 * R0) * u)
    (clo : cl ≤ F0 * R0 * m) (chi : F0 * R0 * m ≤ cu)
    (vl : l + ρ * m - z * (d * L) - L ≤ v) (vu : v ≤ u + ρ * m + z * (d * L) + 13 * L) :
    f * sl + 840 * H * cl - 840 * f * z * d * J - rd * L ≤ rd * v ∧
    rd * v ≤ f * su + 840 * H * cu + 840 * f * (z * d + 13) * J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840 * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840 * H by positivity)
  have cE : rd * (ρ * m) = 840 * H * (F0 * R0 * m) := by rw [← mul_assoc, rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * z * d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * (z * d + 13) by positivity)
  have vl' : l + ρ * m - z * (d * L) ≤ v + L := by linarith only [vl]
  have lv := mul_le_mul_of_nonneg_left vl' rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [slo, shi]
  rw [rden] at lv uv ⊢
  constructor
  · have hstep : f * (840 * R0 * l) + 840 * H * cl - 840 * f * z * d * J ≤
        840 * R0 * f * v + 840 * R0 * f * L := by linarith only [cL, eL, lv]
    linarith only [hstep]
  · linarith only [cU, eU, uv]

theorem modulus_dvd_wheel {q : ℕ} (hm : Even4AP.Good q) : q ∣ LogShort.wheel ^ 5 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem soundEven {q a x : ℕ} (hm : Even4AP.Good q) (ha : a < q)
    (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 12000000000000)
    (discrepancy : Density.ErrorBound q LogShort.wheel (Rank.rho q) (Even4AP.uniform q)) :
    ((boxEven q a x).lo : ℝ) - (den q : ℝ) * Real.log (x : ℝ) ≤ (den q : ℝ) * psi q a x ∧
    (den q : ℝ) * psi q a x ≤ ((boxEven q a x).hi : ℝ) := by
  let R := Even4AP.rate q
  have hqb := Even4AP.good_mod_bounds hm
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hu0 : 0 ≤ Even4AP.uniform q := by unfold Even4AP.uniform; positivity
  have he0 : 0 ≤ Even4AP.endpointError q := by unfold Even4AP.endpointError; positivity
  have hcov := Even4AP.allowance_covers hm
  have hrpos : 0 < Rank.denominator q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlog := logBin_bounds R (n := x) (by omega)
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (12000000000000 : ℕ) ^ 2 ≤ cap ^ 3)
  have h := Even4AP.WheelExt.sharp_bounds_k8 (q := q) (a := a) (B := cap) (x := x) (j := logBin R x)
    hq (modulus_dvd_wheel hm) ha hc discrepancy (by decide) (by omega)
    hu0 (Even4AP.endpoint hm) he0 hcov power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := Center.center_ok R (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (den q : ℝ) = 840 * ((R : ℕ) : ℝ) * (fac q : ℝ) := by
    simp [den, R]
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast hrpos
  have rc : (den q : ℝ) * Rank.rho q = 840 * (Rank.numerator : ℝ) * ((Center.F : ℝ) * (R : ℕ)) := by
    rw [rden]
    unfold fac Rank.rho
    push_cast
    field_simp <;> ring
  have upperLog : ((R : ℕ) : ℝ) * Real.log x ≤ (logBin R x : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).1 hlog.2).le
  have bounds := @clear_denEven (fac q : ℝ) (den q : ℝ) (R : ℕ) Center.F Rank.numerator
    (Rank.rho q) ((nonzeroDivs cap x).card : ℝ) (Even4AP.allowance q : ℝ) ((logBin R x : ℝ) + 1)
    (Real.log x) (∑ d ∈ divs cap x, (μ d : ℝ) * mainTerm cap x d)
    _ _ _ _ _ _ (psi q a x) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [boxEven, enclosureEven, R, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end Even4AP.NodeCertEven

namespace Even4AP.CellCheckEven
open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer PrimePowerAP.Long PrimePowerAP.FiniteBand
open PrimePowerAP.LogShort PrimePowerAP.Density PrimePowerAP.SharpLong
open Even4AP.NodeCertEven Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole

def testEven (sd h D r j l u lo hi : ℤ) : Bool :=
  decide ((u * D - h * lo) * (sd * (j + 1)) ≤ D * h * l * r ∧
    (h * hi - l * D) * (sd * (j + 1)) ≤ D * h * l * r)

def CellBoundEven (q a i : ℕ) : Prop :=
  let l := Even4AP.node20 q i
  let u := Even4AP.node20 q (i + 1)
  let budget := (l : ℝ) / ((Even4AP.slabDen l : ℝ) * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget - Real.log (l : ℝ) ≤ psi q a l ∧
    psi q a u ≤ (l : ℝ) / q.totient + budget

private theorem bracketEven (f : ℕ → ℕ) (n count : ℕ) (hc : 0 < count) (lo : f 0 ≤ n) (hi : n ≤ f count) :
    ∃ i < count, f i ≤ n ∧ n ≤ f (i + 1) := by
  induction count with
  | zero => exact absurd hc (by omega)
  | succ k ih =>
    by_cases hk0 : k = 0
    · exact ⟨0, by omega, by simpa only [hk0] using lo, by simpa only [hk0] using hi⟩
    · have hp : 0 < k := by omega
      by_cases hn : n ≤ f k
      · obtain ⟨i, hlt, h1, h2⟩ := ih hp hn
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨k, by omega, by omega, hi⟩

theorem interpolateEven (C : ℝ) (hC : 0 < C) (q a l n u : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (lower : (u : ℝ) / q.totient - (l : ℝ) / (C * Real.log (u : ℝ)) - Real.log (l : ℝ) ≤ psi q a l)
    (upper : psi q a u ≤ (l : ℝ) / q.totient + (l : ℝ) / (C * Real.log (u : ℝ))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) + Real.log (n : ℝ) := by
  have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlR : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlnR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnu
  have hlogl : 0 < Real.log (l : ℝ) := Real.log_pos hl1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogln : Real.log (l : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hlnR
  have hlognu : Real.log (n : ℝ) ≤ Real.log (u : ℝ) := Real.log_le_log (by positivity) hnuR
  have hdiv : (l : ℝ) / (C * Real.log (u : ℝ)) ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
    apply div_le_div₀ hnR hlnR (by positivity)
    exact mul_le_mul_of_nonneg_left hlognu hC.le
  have hqt : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hql : (l : ℝ) / q.totient ≤ (n : ℝ) / q.totient := div_le_div_of_nonneg_right hlnR hqt
  have hqu : (n : ℝ) / q.totient ≤ (u : ℝ) / q.totient := div_le_div_of_nonneg_right hnuR hqt
  have hlo : (n : ℝ) / q.totient - ((n : ℝ) / (C * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤ psi q a n := by
    have pm := psi_mono q a hln
    linarith only [lower, pm, hdiv, hlogln, hqu]
  have hhi : psi q a n ≤ (n : ℝ) / q.totient + ((n : ℝ) / (C * Real.log (n : ℝ)) + Real.log (n : ℝ)) := by
    have pm := psi_mono q a hnu
    linarith only [upper, pm, hdiv, hql, hlogl, hlogln]
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem low_of_cellsEven {q a n : ℕ}
    (hn : 1000000000000 ≤ n) (ht : n ≤ Even4AP.threshold q)
    (hk : 0 < Even4AP.cellCount q) (h0 : Even4AP.node20 q 0 ≤ 1000000000000)
    (hlast : Even4AP.threshold q ≤ Even4AP.node20 q (Even4AP.cellCount q))
    (cert : ∀ i < Even4AP.cellCount q, CellBoundEven q a i) :
    |psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / ((Even4AP.slabDen n : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ) := by
  obtain ⟨i, hi, lo, up⟩ := bracketEven (Even4AP.node20 q) n (Even4AP.cellCount q) hk (h0.trans hn) (ht.trans hlast)
  obtain ⟨h2, hl, hu⟩ := cert i hi
  let l := Even4AP.node20 q i
  have hsd : (0 : ℝ) < Even4AP.slabDen l := by exact_mod_cast Even4AP.slabDen_pos l
  have hbi := interpolateEven (Even4AP.slabDen l : ℝ) hsd q a l n (Even4AP.node20 q (i + 1)) h2 lo up hl hu
  have hsd_anti : (Even4AP.slabDen n : ℝ) ≤ Even4AP.slabDen l := by
    exact_mod_cast Even4AP.slabDen_antitone lo
  have hsd_n : (0 : ℝ) < Even4AP.slabDen n := by exact_mod_cast Even4AP.slabDen_pos n
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv : (n : ℝ) / ((Even4AP.slabDen l : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((Even4AP.slabDen n : ℝ) * Real.log (n : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (mul_le_mul_of_nonneg_right hsd_anti hlogn.le)
  exact hbi.trans (by linarith only [hdiv])

private theorem compare_boundsEven {h D r C l u lo hi v w L : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo - D * L ≤ D * v) (wu : D * w ≤ hi)
    (t1 : (u * D - h * lo) * C ≤ D * h * l * r) (t2 : (h * hi - l * D) * C ≤ D * h * l * r) :
    u / h - (l * r) / C - L ≤ v ∧ w ≤ l / h + (l * r) / C := by
  have pos : 0 < h * C * D := by positivity
  have l1 := mul_le_mul_of_nonneg_left vl (show 0 ≤ h * C by positivity)
  have l2 := mul_le_mul_of_nonneg_left wu (show 0 ≤ h * C by positivity)
  have eq1 : (u / h - (l * r) / C - L) * (h * C * D) = D * C * u - D * h * l * r - h * C * D * L := by
    field_simp
  have eq2 : (l / h + (l * r) / C) * (h * C * D) = D * C * l + D * h * l * r := by
    field_simp
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [eq1]
    have hstep1 : D * C * u - D * h * l * r ≤ h * C * lo := by linarith only [t1]
    linarith only [hstep1, l1]
  · apply le_of_mul_le_mul_right _ pos
    rw [eq2]
    have hstep2 : h * C * hi ≤ D * C * l + D * h * l * r := by linarith only [t2]
    linarith only [hstep2, l2]

noncomputable def checkedEven (q a i : ℕ) : Prop :=
  let l := Even4AP.node20 q i
  let u := Even4AP.node20 q (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 12000000000000 ∧
    testEven (Even4AP.slabDen l) q.totient (den q) (Even4AP.rate q : ℕ) (logBin (Even4AP.rate q) u) l u
      (boxEven q a l).lo (boxEven q a u).hi = true

theorem cellEven {q a i : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q)
    (err : Density.ErrorBound q LogShort.wheel (Rank.rho q) (Even4AP.uniform q))
    (ok : checkedEven q a i) : CellBoundEven q a i := by
  let l := Even4AP.node20 q i
  let u := Even4AP.node20 q (i + 1)
  let j := logBin (Even4AP.rate q) u
  have hqb := Even4AP.good_mod_bounds hm
  have hq : 0 < q := by omega
  obtain ⟨hl, hgap, hu, tt⟩ := ok
  change 3 ≤ l at hl
  change l ≤ u at hgap
  change u ≤ 12000000000000 at hu
  have lp := (soundEven hm ha hc (by omega) (hgap.trans hu) err).1
  have up := (soundEven hm ha hc (by omega) hu err).2
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have dp : (0 : ℝ) < den q := by
    have hrp : 0 < Rank.denominator q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hfp : 0 < fac q := Nat.mul_pos (by decide : 0 < Center.F) hrp
    have h840 : 0 < 840 * (Even4AP.rate q : ℕ) * fac q :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Even4AP.rate q).2) hfp
    exact_mod_cast h840
  have rp : (0 : ℝ) < (Even4AP.rate q : ℕ) := by exact_mod_cast (Even4AP.rate q).2
  have hsd_pos : (0 : ℝ) < Even4AP.slabDen l := by exact_mod_cast Even4AP.slabDen_pos l
  have cp : 0 < (Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1) := by positivity
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have upperLog : ((Even4AP.rate q : ℕ) : ℝ) * Real.log (u : ℝ) ≤ (j : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ rp).1 (logBin_bounds (Even4AP.rate q) (n := u) (by omega)).2).le
  have budget : (l : ℝ) * (Even4AP.rate q : ℕ) / ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (l : ℝ) / ((Even4AP.slabDen l : ℝ) * Real.log (u : ℝ)) := by
    rw [div_le_div_iff₀ cp (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left upperLog (show 0 ≤ (l : ℝ) * (Even4AP.slabDen l : ℝ) by positivity)
    linarith only [hmul]
  simp only [testEven, Bool.and_eq_true_iff, decide_eq_true_eq] at tt
  have lh : ((u : ℝ) * den q - (q.totient : ℝ) * (boxEven q a l).lo) * ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (den q : ℝ) * q.totient * l * (Even4AP.rate q : ℕ) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ) * (boxEven q a u).hi - (l : ℝ) * den q) * ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (den q : ℝ) * q.totient * l * (Even4AP.rate q : ℕ) := by exact_mod_cast tt.2
  obtain ⟨h1, h2⟩ := compare_boundsEven hp dp cp lp up lh uh
  exact ⟨by omega, by linarith only [h1, budget], by linarith only [h2, budget]⟩

private theorem psiAP_eq_psi (q a n : ℕ) :
    psiAP (n : ℝ) q a = psi q a n := by
  unfold psiAP psi
  rw [Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter]
  have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, ite_self, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : Nat.ModEq q k a ↔ Nat.mod k q = Nat.mod a q := Iff.rfl
  simp [heq]

theorem of_checks20
    (finite_checks : ∀ q a : ℕ, Even4AP.Good20 q → a < q →
      a.Coprime q → ∀ i < Even4AP.cellCount q, checkedEven q a i)
    (q a n : ℕ) (hm : Even4AP.Good20 q) (ha : a < q) (hc : a.Coprime q) (hn : 1000000000000 ≤ n) :
    |∑ x11 ∈ Finset.range (n + 1) with Nat.mod x11 q = Nat.mod a q ∧ Nat.Prime x11, Real.log (x11 : ℝ) -
        (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        (Real.log 4 * Real.sqrt (n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hg := Even4AP.good_of_good20 hm
  by_cases ht : n ≤ Even4AP.threshold q
  · have hGRH : GRHHyp :=
      fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
    have hcc : 0 < Even4AP.cellCount q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hend := Even4AP.endpoints20 hm
    have hb := low_of_cellsEven hn ht hcc hend.1 hend.2.1
      (fun i hi => cellEven hg ha hc (Even4AP.uniform_bounds q hg) (finite_checks q a hm ha hc i hi))
    have hpsi : |psiAP (n : ℝ) q a - (n : ℝ) / (q.totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
      rw [psiAP_eq_psi]
      exact hb.trans (by linarith only [AnalyticTail.slabDen_le_psi_budget (n := n) hn])
    exact AnalyticTail.theta_of_psi_strong hGRH hn hpsi
  · exact AnalyticTail.high_theta hg hc (by omega)

end Even4AP.CellCheckEven

-- ============================================================================
-- 2. CellPagesEven & DistinctRegistersExt
-- ============================================================================
namespace Even4AP.DistinctRegistersExt
open PrimePowerAP.Registers PrimePowerAP.Mesh PrimePowerAP.LogShort
open Even4AP.RegistersExt

def rows {q : ℕ} (t : TableExt q) (start n : ℕ) (f : Reg → Bool) :=
  (List.range n).all fun i =>
    if i = 0 ∨ 12000 < start + i ∨ (start + i).Coprime wheel then f (t.data (start + i)) else true

private theorem previous {q d : ℕ} (t : TableExt q) (within : d + 1 ≤ 12000) (inactive : ¬ (d + 1).Coprime wheel) :
    t.data (d + 1) = t.data d := by
  rw [t.correct _ within, t.correct _ (by omega), record, moeb, ite_eq_right inactive, no_change]

theorem rows_eq {q : ℕ} (t : TableExt q) (start n : ℕ) (f : Reg → Bool) :
    rows t start n f = (List.range n).all (fun i => f (t.data (start + i))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro ok
    have accepted (i : ℕ) (hi : i < n) := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    have go (i : ℕ) (hi : i < n) : f (t.data (start + i)) = true := by
      induction i with
      | zero => simpa using accepted 0 hi
      | succ i ih =>
        by_cases h : i + 1 = 0 ∨ 12000 < start + (i + 1) ∨ (start + (i + 1)).Coprime wheel
        · simpa only [ite_eq_left h] using accepted (i + 1) hi
        · have cap : start + i + 1 ≤ 12000 := by
            by_contra! bad
            exact h (Or.inr (Or.inl bad))
          have inactive : ¬ (start + i + 1).Coprime wheel := fun e => h (Or.inr (Or.inr e))
          exact (congrArg f (previous t cap inactive)).trans (ih (by omega))
    exact List.all_eq_true.mpr (fun i hi => go i (List.mem_range.mp hi))
  · intro ok
    apply List.all_eq_true.mpr
    intro i hi
    split
    · exact List.all_eq_true.mp ok i hi
    · rfl

end Even4AP.DistinctRegistersExt

namespace Even4AP.CellPagesEven
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.Thresholds PrimePowerAP.CellPages
open PrimePowerAP.KnotGrid PrimePowerAP.CubicEnvelope PrimePowerAP.GridTree PrimePowerAP.AffineEdges
open PrimePowerAP.RangeEnvelope PrimePowerAP.FastEnd
open Even4AP.GroupEven Even4AP.SignedRowsEven Even4AP.NodeCertEven Even4AP.CellCheckEven
open Even4AP.RegistersExt Even4AP.DistinctRegistersExt

def staticPartEven {q : ℕ} (t : TableExt (Even4AP.refMod q)) (x j : ℕ) :=
  let s := t.data (x / cap)
  enclosureEven q j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate q) cap x j (Even4AP.capBin q) s)

private theorem splitBoxEven {q a x j : ℕ} (hm : Even4AP.Good20 q)
    (t : TableExt (Even4AP.refMod q)) (hx : x ≤ 12000000000000) (hj : logBin (Even4AP.rate q) x = j) :
    (boxEven q a x).lo = (fac q : ℤ) * (ShortInt.shortBox (Even4AP.rate q) q cap a j).lo + (staticPartEven t x j).lo ∧
    (boxEven q a x).hi = (fac q : ℤ) * (ShortInt.shortBox (Even4AP.rate q) q cap a j).hi + (staticPartEven t x j).hi := by
  have hb : x / cap ≤ 12000 := Nat.div_le_div_right hx
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have bc := (Even4AP.pin_constants20 hm).2.1
  let s := record (Even4AP.rate q) (x / cap)
  have hrq : Even4AP.rate q = Mesh.rate (Even4AP.refMod q) := by simp [Even4AP.rate, h12]
  have cen : centerUse (Even4AP.rate q) cap x j (Even4AP.capBin q) s = Center.center (Even4AP.rate q) cap x := by
    rw [← hj, ← bc]; exact center_use (Even4AP.rate q) cap x
  have nz : s.nz = (Long.nonzeroDivs cap x).card := nz_use (Even4AP.rate q) cap x
  simp only [boxEven, hj, staticPartEven]
  have tc : t.data (x / cap) = s := by dsimp [s]; rw [hrq]; exact t.correct _ hb
  rw [tc]
  change _ = _ + (enclosureEven q j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate q) cap x j (Even4AP.capBin q) s)).lo ∧
    _ = _ + (enclosureEven q j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate q) cap x j (Even4AP.capBin q) s)).hi
  rw [cen, nz]
  simp only [enclosureEven, mul_zero, zero_add]
  constructor <;> ring

structure CertificateEven (q i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low : ℤ) - bias ≤ (ShortInt.shortBox (Even4AP.rate q) q cap a (Even4AP.nodeBin q i)).lo) →
    ((ShortInt.shortBox (Even4AP.rate q) q cap a (Even4AP.nodeBin q (i + 1))).hi ≤ (high : ℤ) - bias) →
    checkedEven q a i

private theorem test_monoEven {sd h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ sd * (j + 1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : testEven sd h d r j l u (f * a + cl) (f * b + cu) = true) :
    testEven sd h d r j l u (f * sl + cl) (f * su + cu) = true := by
  simp only [testEven, decide_eq_true_eq] at ok ⊢
  have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hf) hh
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hf) hh
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [p1]) hj).trans ok.1,
    (mul_le_mul_of_nonneg_right (by linarith only [p2]) hj).trans ok.2⟩

private theorem shrink_denEven {sd1 sd2 h d r j l u lo hi : ℤ}
    (hs1 : 0 < sd1) (hs12 : sd1 ≤ sd2) (hj : 0 < j + 1)
    (hr : 0 ≤ d * h * l * r)
    (ok : testEven sd2 h d r j l u lo hi = true) :
    testEven sd1 h d r j l u lo hi = true := by
  simp only [testEven, decide_eq_true_eq] at ok ⊢
  have hdiff : sd1 * (j + 1) ≤ sd2 * (j + 1) := mul_le_mul_of_nonneg_right hs12 hj.le
  have h1p : 0 < sd1 * (j + 1) := mul_pos hs1 hj
  constructor
  · by_cases hx : 0 ≤ u * d - h * lo
    · exact (mul_le_mul_of_nonneg_left hdiff hx).trans ok.1
    · push_neg at hx; exact (mul_neg_of_neg_of_pos hx h1p).le.trans hr
  · by_cases hy : 0 ≤ h * hi - l * d
    · exact (mul_le_mul_of_nonneg_left hdiff hy).trans ok.2
    · push_neg at hy; exact (mul_neg_of_neg_of_pos hy h1p).le.trans hr

structure EntryEven (q i : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_lt : lo < limit
  hi_lt : hi < limit
  cert : CertificateEven q i lo hi

structure GridEven (q s n : ℕ) where
  lo : ℕ
  hi : ℕ
  entry : ∀ i < n, EntryEven q (s + i)
  lowfun : ℕ → ℕ
  highfun : ℕ → ℕ
  low_ok : ∀ i (h : i < n), lowfun i = (entry i h).lo
  high_ok : ∀ i (h : i < n), highfun i = (entry i h).hi
  lo_eq : lo = packed (4 * Even4AP.width q) n lowfun
  hi_eq : hi = packed (4 * Even4AP.width q) n highfun

def checkEven {q : ℕ} (G : GridEven q 0 (Even4AP.cellCount q)) (F : Family20 q) (c : ℕ) :=
  let w := 4 * Even4AP.width q
  let n := Even4AP.cellCount q
  let b := ones w n * bias
  pageTest w n (G.lo + cut w n 0 (aggregate20 F c false true))
    (b + cut w n 0 (aggregate20 F c false false)) &&
  pageTest w n (b + cut w n 1 (aggregate20 F c true false))
    (G.hi + cut w n 1 (aggregate20 F c true true))

theorem soundEven {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q)
    (G : GridEven q 0 (Even4AP.cellCount q)) (F : Family20 q)
    (ok : checkEven G F c = true) (i : ℕ) (hi : i < Even4AP.cellCount q) :
    checkedEven q (res q c) i := by
  let w := 4 * Even4AP.width q
  let n := Even4AP.cellCount q
  let a := res q c
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have pos : 0 < w := by omega
  have maxv : limit + 1408 * NodeMoments.rowCap < 2 ^ (w - 1) :=
    lt_of_lt_of_le (by decide : limit + 1408 * NodeMoments.rowCap < 2 ^ 95)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have bsmall : bias ≤ limit := by decide
  have cap' (j : ℕ) (hj : j ≤ n) (u m : Bool) : atNode20 q a j u m ≤ 1408 * NodeMoments.rowCap :=
    atNode20_le hm hc hj F u m
  have ww : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have fit (u m : Bool) : Fits w (n + 1) (fun j => atNode20 q a j u m) :=
    fun j hj => lt_of_le_of_lt (cap' j (by omega) u m) (by omega)
  have clip (s : ℕ) (hs : s ≤ 1) (u m : Bool) :
      cut w n s (aggregate20 F c u m) = packed w n (fun j => atNode20 q a (s + j) u m) := by
    rw [aggregate20_eq hm hc, cut_eq _ (fit u m) (by omega)]
  have boundsA (j : ℕ) (hj : j < n) : G.lowfun j < limit := (G.low_ok j hj) ▸ (G.entry j hj).lo_lt
  have boundsB (j : ℕ) (hj : j < n) : G.highfun j < limit := (G.high_ok j hj) ▸ (G.entry j hj).hi_lt
  change (pageTest w n _ _ && pageTest w n _ _) = true at ok
  rw [Bool.and_eq_true_iff] at ok
  obtain ⟨left, right⟩ := ok
  simp only [CellPages.pageTest, beq_iff_eq, Nat.one_shiftLeft] at left right
  change ((ones w n * 2 ^ (w - 1) + (ones w n * bias + cut w n 0 (aggregate20 F c false false)) -
    (G.lo + cut w n 0 (aggregate20 F c false true))) &&& _) = _ at left
  change ((ones w n * 2 ^ (w - 1) + (G.hi + cut w n 1 (aggregate20 F c true true)) -
    (ones w n * bias + cut w n 1 (aggregate20 F c true false))) &&& _) = _ at right
  rw [G.lo_eq, clip 0 (by decide) false false, clip 0 (by decide) false true,
    constant_eq w n bias (by omega), pack_add, pack_add] at left
  rw [G.hi_eq, clip 1 (by decide) true true, clip 1 (by decide) true false,
    constant_eq w n bias (by omega), pack_add, pack_add] at right
  simp only [Nat.zero_add] at left
  have hb := bsmall
  have hm_v := maxv
  have low := tagged_le pos _ _
    (fun j hj => by have h1 := boundsA j hj; have h2 := cap' j (by omega) false true; omega)
    (fun j hj => by have h1 := cap' j (by omega) false false; omega)
    left hi
  have high := tagged_le pos _ _
    (fun j hj => by have h1 := cap' (1 + j) (by omega) true false; omega)
    (fun j hj => by have h1 := boundsB j hj; have h2 := cap' (1 + j) (by omega) true true; omega)
    right hi
  rw [G.low_ok i hi] at low
  rw [G.high_ok i hi] at high
  suffices H : checkedEven q a (0 + i) by simpa only [Nat.zero_add] using H
  apply (G.entry i hi).cert.valid a
  · simp only [Nat.zero_add]
    have S := signed20 hm a i false
    simp only [Bool.false_eq_true, ite_false] at S
    change ((G.entry i hi).lo : ℤ) - bias ≤ (ShortInt.shortBox (Even4AP.rate q) q HistTile.bound a (Even4AP.nodeBin q i)).lo
    rw [← S]; omega
  · simp only [Nat.zero_add]
    have S := signed20 hm a (i + 1) true
    simp only [ite_true] at S
    change (ShortInt.shortBox (Even4AP.rate q) q HistTile.bound a (Even4AP.nodeBin q (i + 1))).hi ≤ ((G.entry i hi).hi : ℤ) - bias
    rw [← S, Nat.add_comm i 1]; omega

def baselineEven (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  CubicEnvelope.baseline (Even4AP.refMod q) s upper

def modelEven (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (Even4AP.rate q : ℕ)
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := Even4AP.allowance q
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baselineEven q s true) + 840 * f * (s.nz * d + 13) * (j + 1)
    else f * sh + 840 * h * (x * (s.il * (j - r)) - baselineEven q s false) - 840 * f * s.nz * d * (j + 1)

theorem modelEven_eq {q x j : ℕ} (hm : Even4AP.Good20 q) (t : TableExt (Even4AP.refMod q))
    (s : Reg) (which : Bool) (sh : ℤ) (r : t.data (x / cap) = s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    modelEven q s which x j sh =
      (fac q : ℤ) * sh + (if which then (staticPartEven t x j).hi else (staticPartEven t x j).lo) := by
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrq : Even4AP.rate q = Mesh.rate (Even4AP.refMod q) := by simp [Even4AP.rate, h12]
  have hcb : Even4AP.capBin q = Mesh.capBin (Even4AP.refMod q) := by simp [Even4AP.capBin, h12]
  have pos : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0 : ℤ) ≤ (cap : ℤ) * Center.F := by decide
  cases which <;>
    simp only [modelEven, staticPartEven, r, enclosureEven, centerUse, baselineEven, CubicEnvelope.baseline,
      hrq, hcb, sub, add, neg, point, posProd, times,
      il, iu, cp, pos, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add] <;> ring

theorem modelEven_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((Even4AP.rate q : ℕ) : ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    modelEven q s upper x j sh ≤ modelEven q s upper y j sh := by
  have h : (0 : ℤ) ≤ 840 * Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j + 1 - ((Even4AP.rate q : ℕ) : ℤ) by omega))
  cases upper <;> simp only [modelEven, Bool.false_eq_true, ite_false, ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baselineEven q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baselineEven q s true)) h]

def marginEven (q : ℕ) (sd : ℤ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := den q
  let h : ℤ := q.totient
  let r : ℤ := (Even4AP.rate q : ℕ)
  let j := start + 4 * i
  let cost := sd * (j + 5)
  let budget := d * h * val l i * r
  if upper then budget - (h * modelEven q s true (val u i) (j + 4) (val short i) - val l i * d) * cost
    else budget - (val u i * d - h * modelEven q s false (val l i) j (val short i)) * cost

theorem marginEven_poly (q : ℕ) (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    6 * marginEven q sd s upper l u sh start i =
      (let d : ℤ := den q
       let h : ℤ := q.totient
       let r : ℤ := (Even4AP.rate q : ℕ)
       let j := start + 4 * i
       let cost := sd * (j + 5)
       let budget := d * h * val l i * r
       6 * (if upper then budget - (h * modelEven q s true (val u i) (j + 4) (val sh i) - val l i * d) * cost
         else budget - (val u i * d - h * modelEven q s false (val l i) j (val sh i)) * cost)) := by
  rfl

def nodeTermsEven (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := fac q
  let H : ℤ := 840 * Rank.numerator
  let R : ℤ := (Even4AP.rate q : ℕ)
  let offset : ℤ := if upper then start + 5 else start + 1
  let j : ℤ := if upper then (start + 5) - R else start - R
  let w := H * (if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840 * f * (s.nz * (Even4AP.allowance q : ℤ) + 13)
    else -(840 * f * s.nz * (Even4AP.allowance q))
  ⟨f * sh.first + w * x.first * j - H * baselineEven q s upper + correction * offset,
   f * sh.step + w * (4 * x.first + x.step * j) + 4 * correction,
   4 * w * x.step⟩

def coefficientsAtEven (q : ℕ) (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := den q
  let h : ℤ := q.totient
  let budget := d * h * ((Even4AP.rate q : ℕ) : ℤ)
  let j := start + 5
  let v := nodeTermsEven q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h * v.a - l.first * d, h * v.b - l.step * d, h * v.c⟩ : Quad)
    else ⟨u.first * d - h * v.a, u.step * d - h * v.b, -(h * v.c)⟩
  ⟨6 * (budget * l.first - sd * j * r.a),
   6 * (budget * l.step - sd * (j * r.b + 4 * r.a)),
   -(6 * sd * (j * r.c + 4 * r.b)),
   -(6 * sd * 4 * r.c)⟩

theorem coefficientsAtEven_eq (q : ℕ) (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (j i : ℤ) :
    polynomial (coefficientsAtEven q sd s upper l u sh j) i = 6 * marginEven q sd s upper l u sh j i := by
  cases upper <;>
    simp only [polynomial, coefficientsAtEven, nodeTermsEven, marginEven, modelEven,
      val, ite_true, ite_false, Bool.false_eq_true] <;>
    congr 1 <;> ring

def cubicTestEven (q : ℕ) (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAtEven q sd s upper l u sh start) n)

theorem cubicTestEven_ok {q n i : ℕ} (sd : ℤ) (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : cubicTestEven q sd s u l h sh j n = true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ marginEven q sd s u l h sh j i := by
  obtain ⟨small, big, v⟩ := of_decide_eq_true ok
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [coefficientsAtEven_eq] at z
  exact ⟨small, big, by omega⟩

private theorem extremalEven {h d r k l u x y lo actL actU hi : ℤ}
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

def rangeTestsEven (q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :=
  let rq := Even4AP.refMod q
  let lo := RangeEnvelope.first rq s
  let sd : ℤ := Even4AP.slabDen lo
  let up := RangeEnvelope.last rq s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 12000000000000 ∧ (Even4AP.rate q : ℕ) ≤ Even4AP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      cubicTestEven q sd (t.data (start + i)) false (RangeEnvelope.lowerLine rq s) (RangeEnvelope.upperLine rq s n) (RangeEnvelope.shortLine K s false) (Even4AP.nodeBin q s) (n - 1) &&
      cubicTestEven q sd (t.data (start + i)) true (RangeEnvelope.lowerLine rq s) (RangeEnvelope.upperLine rq s n) (RangeEnvelope.shortLine K s true) (Even4AP.nodeBin q s) (n - 1))

def fastRangeTestsEven (q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :=
  let rq := Even4AP.refMod q
  ClassProduct.force (FastEnd.value rq (Even4AP.nodeBin q s)) fun a =>
  ClassProduct.force (FastEnd.value rq (Even4AP.nodeBin q (s + n))) fun b =>
  ClassProduct.force (downStep rq a) fun d =>
  ClassProduct.force (upStep rq b) fun e =>
  ClassProduct.force (K (s / 64)) fun v =>
  let lo := a - 1
  ClassProduct.force (Even4AP.slabDen lo) fun sdN =>
  let sd : ℤ := sdN
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := Even4AP.nodeBin q s
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ 12000000000000 ∧ (Even4AP.rate q : ℕ) ≤ j) &&
    rows t start (stop + 1 - start) (fun reg =>
      cubicTestEven q sd reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTestEven q sd reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTestsEven_eq {q : ℕ} (hm : Even4AP.Good20 q) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :
    fastRangeTestsEven q K t s n = rangeTestsEven q K t s n := by
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnb : Even4AP.nodeBin q s = Mesh.nodeBin (Even4AP.refMod q) s := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  have hnbn : Even4AP.nodeBin q (s + n) = Mesh.nodeBin (Even4AP.refMod q) (s + n) := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  simp only [fastRangeTestsEven, rangeTestsEven, rows_eq, ClassProduct.force_eq, hnb, hnbn, FastEnd.value_eq,
    RangeEnvelope.first, RangeEnvelope.last, RangeEnvelope.lowerLine, RangeEnvelope.upperLine, RangeEnvelope.shortLine,
    Thresholds.posNode]
  rfl

def extentEven (q p : ℕ) := min 64 (Even4AP.cellCount q - 64 * p)

def pageTestEven (q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTestsEven q K t (64 * (p + j)) (extentEven q (p + j))

abbrev PageOKEven (q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTestsEven q K t (64 * j) (extentEven q j) = true

theorem page_okEven {q p n : ℕ} {K : ℕ → ℕ} {t : TableExt (Even4AP.refMod q)} (hm : Even4AP.Good20 q)
    (ok : pageTestEven q K t p n = true) : PageOKEven q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTestsEven_eq hm, Nat.add_sub_of_le lo] using v

theorem page_joinEven {q s n m : ℕ} {K : ℕ → ℕ} {t : TableExt (Even4AP.refMod q)}
    (l : PageOKEven q K t s n) (r : PageOKEven q K t (s + n) m) : PageOKEven q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem node20_eq_mesh {q : ℕ} (hm : Even4AP.Good20 q) (i : ℕ) :
    Even4AP.node20 q i = Mesh.node (Even4AP.refMod q) i := by
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [Even4AP.node20, Mesh.node, Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, Even4AP.seed, h12]

private theorem rangeTestsEven_sound {q s n i : ℕ} (hm : Even4AP.Good20 q) (K : ℕ → ℕ)
    (t : TableExt (Even4AP.refMod q))
    (facts : ∀ k ≤ n, EdgeFacts (Even4AP.refMod q) (Even4AP.nodeBin q (s + k)))
    (ok : rangeTestsEven q K t s n = true) (hi : i < n) :
    CertificateEven q (s + i) (level K false (s + i)) (level K true (s + i)) := by
  have hrq := Even4AP.refGood20 hm
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnb (k : ℕ) : Even4AP.nodeBin q k = Mesh.nodeBin (Even4AP.refMod q) k := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  have hr_eq : Even4AP.rate q = Mesh.rate (Even4AP.refMod q) := by simp [Even4AP.rate, h12]
  have facts' : ∀ k ≤ n, EdgeFacts (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + k)) := by
    intro k hk; simpa only [← hnb (s + k)] using facts k hk
  simp only [rangeTestsEven, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := Mesh.node (Even4AP.refMod q) (s + i)
  let y := Mesh.node (Even4AP.refMod q) (s + (i + 1))
  let jl := Even4AP.nodeBin q (s + i)
  let ju := Even4AP.nodeBin q (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := AffineEdges.bounds hrq facts' k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : RangeEnvelope.first (Even4AP.refMod q) s ≤ Mesh.node (Even4AP.refMod q) (s + k) ∧
      Mesh.node (Even4AP.refMod q) (s + k) ≤ RangeEnvelope.last (Even4AP.refMod q) s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : RangeEnvelope.first (Even4AP.refMod q) s ≤ z ∧ z ≤ RangeEnvelope.last (Even4AP.refMod q) s n) :=
    List.all_eq_true.mp table (z / cap - RangeEnvelope.first (Even4AP.refMod q) s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : RangeEnvelope.first (Even4AP.refMod q) s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : RangeEnvelope.first (Even4AP.refMod q) s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTestEven_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTestEven_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (Even4AP.nodeBin q s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, Even4AP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, Even4AP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [marginEven, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, shortLine_eq _ _ inside hi] at lo up
  have lower : val (RangeEnvelope.lowerLine (Even4AP.refMod q) s) i ≤ (x : ℤ) := by
    simpa only [RangeEnvelope.lowerLine, RangeEnvelope.first, val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using
      (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ val (RangeEnvelope.upperLine (Even4AP.refMod q) s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [RangeEnvelope.upperLine, val, y]; linarith only [z]
  have rl : ((Even4AP.rate q : ℕ) : ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show Even4AP.nodeBin q s ≤ jl by dsimp [jl, Even4AP.nodeBin]; omega)
  have ru : ((Even4AP.rate q : ℕ) : ℤ) ≤ ju := by omega
  have l := modelEven_mono (t.data (x / cap)) false _ _ _ ((level K false (s + i) : ℤ) - bias) lower rl la lb
  have u := modelEven_mono (t.data (y / cap)) true _ _ _ ((level K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [modelEven_eq hm t _ false _ rfl la lb] at l
  rw [modelEven_eq hm t _ true _ rfl ua ub] at u
  let sdPage : ℤ := Even4AP.slabDen (RangeEnvelope.first (Even4AP.refMod q) s)
  have hsdP : 0 ≤ sdPage * ((ju : ℤ) + 1) := by
    have hsp := Even4AP.slabDen_pos (RangeEnvelope.first (Even4AP.refMod q) s)
    positivity
  have finals := extremalEven (h := (q.totient : ℤ)) (d := (den q : ℤ)) (r := ((Even4AP.rate q : ℕ) : ℤ))
    (k := sdPage * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) hsdP lower upper l u lo up
  have pl := facts' i hi.le
  have pu := facts' (i + 1) hi
  have el : endAt (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + i)) = x :=
    posNode_eq (Even4AP.refMod q) (s + i)
  have eu : endAt (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + (i + 1))) = y :=
    posNode_eq (Even4AP.refMod q) (s + (i + 1))
  have bl : logBin (Even4AP.rate q) x = jl := by dsimp only [jl] at *; rw [hr_eq, hnb, ← el]; exact pl.bin
  have bu : logBin (Even4AP.rate q) y = ju := by dsimp only [ju] at *; rw [hr_eq, hnb, ← eu]; exact pu.bin
  have xy : x ≤ y := by
    rw [← el, ← eu, pl.edge, pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [Mesh.nodeBin]; omega)
  have hpos_le : RangeEnvelope.first (Even4AP.refMod q) s ≤ x := A.1
  have hanti : Even4AP.slabDen x ≤ Even4AP.slabDen (RangeEnvelope.first (Even4AP.refMod q) s) :=
    Even4AP.slabDen_antitone hpos_le
  have htest0 : testEven sdPage q.totient (den q) (Even4AP.rate q : ℕ) ju x y
      ((fac q : ℤ) * ((level K false (s + i) : ℤ) - bias) + (staticPartEven t x jl).lo)
      ((fac q : ℤ) * ((level K true (s + i) : ℤ) - bias) + (staticPartEven t y ju).hi) = true := by
    simp only [testEven, decide_eq_true_eq]; exact finals
  have htest := shrink_denEven (sd1 := (Even4AP.slabDen x : ℤ)) (sd2 := sdPage)
    (by exact_mod_cast Even4AP.slabDen_pos x) (by dsimp only [sdPage]; exact_mod_cast hanti : (Even4AP.slabDen x : ℤ) ≤ sdPage)
    (by positivity : (0 : ℤ) < (ju : ℤ) + 1) (by positivity) htest0
  constructor
  intro a hlo hhi
  have hx_le : x ≤ 12000000000000 := xy.trans (B.2.trans top)
  have hy_le : y ≤ 12000000000000 := B.2.trans top
  have sbl := (splitBoxEven (a := a) hm t hx_le bl).1
  have sbu := (splitBoxEven (a := a) hm t hy_le bu).2
  have hsd_x : (0 : ℤ) ≤ (Even4AP.slabDen x : ℤ) * ((ju : ℤ) + 1) := by
    have := Even4AP.slabDen_pos x; positivity
  have hok := test_monoEven (by positivity : (0 : ℤ) ≤ fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) hsd_x hlo hhi htest
  have hx_node : Even4AP.node20 q (s + i) = x := node20_eq_mesh hm (s + i)
  have hy_node : Even4AP.node20 q (s + (i + 1)) = y := node20_eq_mesh hm (s + (i + 1))
  refine ⟨by rw [hx_node]; exact ge.trans A.1, by rw [hx_node, show s + i + 1 = s + (i + 1) by omega, hy_node]; exact xy,
    by rw [show s + i + 1 = s + (i + 1) by omega, hy_node]; exact hy_le, ?_⟩
  change testEven (Even4AP.slabDen (Even4AP.node20 q (s + i))) q.totient (den q) (Even4AP.rate q : ℕ)
      (logBin (Even4AP.rate q) (Even4AP.node20 q (s + i + 1))) (Even4AP.node20 q (s + i)) (Even4AP.node20 q (s + i + 1))
      (boxEven q a (Even4AP.node20 q (s + i))).lo (boxEven q a (Even4AP.node20 q (s + i + 1))).hi = true
  rw [hx_node, show s + i + 1 = s + (i + 1) by omega, hy_node, bu, sbl, sbu]
  exact hok

noncomputable def knotGridEven {q : ℕ} (hm : Even4AP.Good20 q) (K : ℕ → ℕ)
    (t : TableExt (Even4AP.refMod q))
    (pins : Pins (Even4AP.refMod q) (KnotGrid.origin (Even4AP.refMod q)) (Even4AP.cellCount q + 1))
    (all : PageOKEven q K t 0 ((Even4AP.cellCount q + 63) / 64)) :
    GridEven q 0 (Even4AP.cellCount q) := by
  let w := 4 * Even4AP.width q
  let n := Even4AP.cellCount q
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have length : n ≤ 64 * 2 ^ 13 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let count := (n + 63) / 64
  have pages : count ≤ 2 ^ 13 := by dsimp [count]; omega
  have cells : n ≤ 64 * count := by dsimp [count]; omega
  let value := fun u => cut w n 0 (prefixWords w K u 13 0 count)
  have word (u : Bool) : value u = packed w n (level K u) := by
    dsimp only [value]
    rw [prefixWords_eq (by omega : 0 < w) K u 13 0 count pages, cut_eq]
    · simp
    · intro i _
      exact (bounded K u _).trans_le (le_trans (by decide : limit ≤ 2 ^ 96) (Nat.pow_le_pow_right (by decide) wp))
    · omega
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have idx (k : ℕ) : 4 * (KnotGrid.origin (Even4AP.refMod q) + k) + KnotGrid.phase (Even4AP.refMod q) = Even4AP.nodeBin q k := by
    have d : 4 * (Mesh.startBin (Even4AP.refMod q) / 4) + Nat.mod (Mesh.startBin (Even4AP.refMod q)) 4 = Mesh.startBin (Even4AP.refMod q) := Nat.div_add_mod _ _
    dsimp only [KnotGrid.origin, KnotGrid.phase, Even4AP.nodeBin, Even4AP.startBin]
    simp only [h12, ite_eq_right, not_false_eq_true]
    rw [Nat.mul_add]; omega
  have ok (i : ℕ) (hi : i < n) : CertificateEven q i (level K false i) (level K true i) := by
    let p := i / 64
    let r := Nat.mod i 64
    have hdm : 64 * p + r = i := Nat.div_add_mod i 64
    have hp : p < count := by dsimp [p, count]; omega
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr : r < extentEven q p := by dsimp [r, p, extentEven]; omega
    have hfacts (k : ℕ) (hk : k ≤ extentEven q p) : EdgeFacts (Even4AP.refMod q) (Even4AP.nodeBin q (64 * p + k)) := by
      rw [← idx]
      have hcap : 64 * p + k ≤ n := by dsimp [p, extentEven] at hk ⊢; omega
      exact pins (KnotGrid.origin (Even4AP.refMod q) + (64 * p + k)) (by omega) (by omega)
    have hc := rangeTestsEven_sound hm K t hfacts gate hr
    simpa only [hdm] using hc
  let e : (i : ℕ) → i < n → EntryEven q (0 + i) := fun i h =>
    ⟨level K false i, level K true i, bounded _ _ _, bounded _ _ _, by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨value false, value true, e, level K false, level K true,
    fun _ _ => rfl, fun _ _ => rfl, word false, word true⟩

-- ============================================================================
-- 2b. Variable Page-Size (2^lg cells/page, lg ≤ 6) KnotGrid & PageTest
-- ============================================================================
private def levelN (lg : ℕ) (K : ℕ → ℕ) (u : Bool) (i : ℕ) : ℕ :=
  line (K (i / 2 ^ lg)) (Nat.mod i (2 ^ lg)) u

private theorem boundedN (lg : ℕ) (hlg : lg ≤ 6) (K : ℕ → ℕ) (u : Bool) (i : ℕ) :
    levelN lg K u i < limit := by
  have hps_pos : 0 < 2 ^ lg := Nat.two_pow_pos lg
  have hps_le : 2 ^ lg ≤ 64 := Nat.pow_le_pow_right (by decide) hlg
  have hr : Nat.mod i (2 ^ lg) < 64 := lt_of_lt_of_le (Nat.mod_lt i hps_pos) hps_le
  let idx := 64 * (i / 2 ^ lg) + Nat.mod i (2 ^ lg)
  have hdiv : idx / 64 = i / 2 ^ lg := by
    dsimp [idx]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : Nat.mod idx 64 = Nat.mod i (2 ^ lg) := by
    dsimp [idx]
    exact (Nat.mul_add_mod 64 (i / 2 ^ lg) (Nat.mod i (2 ^ lg))).trans (Nat.mod_eq_of_lt hr)
  have heq : levelN lg K u i = level K u idx := by
    simp only [levelN, level, hdiv, hmod]
  rw [heq]
  exact bounded K u idx

def lineWordN (lg w v : ℕ) (u : Bool) : ℕ :=
  unitSize * (ones w (2 ^ lg) * base v u + ramp w lg * delta v u - ramp w lg * 1024)

private theorem lineWordN_eq {lg w : ℕ} (hw : 0 < w) (hlg : lg ≤ 6) (v : ℕ) (u : Bool) :
    lineWordN lg w v u = packed w (2 ^ lg) (fun i => line v i u) := by
  have hps_le : 2 ^ lg ≤ 64 := Nat.pow_le_pow_right (by decide) hlg
  have h (i : ℕ) (hi : i < 2 ^ lg) : i * 1024 ≤ base v u + i * delta v u := by
    have hi64 : i < 64 := lt_of_lt_of_le hi hps_le
    unfold base; omega
  rw [lineWordN, constant_eq _ _ _ hw, ramp_eq _ _ hw]
  change unitSize * (packed w (2 ^ lg) (fun _ => base v u) + packed w (2 ^ lg) id * delta v u - packed w (2 ^ lg) id * 1024) = _
  rw [pack_scale, pack_scale, pack_add]
  simp only [id_eq]
  rw [pack_sub _ _ _ _ h, scale_pack]
  simp only [line, Nat.mul_comm]

def wordsN (lg w : ℕ) (K : ℕ → ℕ) (u : Bool) : ℕ → ℕ → ℕ
  | 0, p => lineWordN lg w (K p) u
  | k + 1, p =>
    let n := 1 <<< k
    wordsN lg w K u k p + (wordsN lg w K u k (p + n) <<< (w * (2 ^ lg * n)))

private theorem wordsN_eq {lg w : ℕ} (hw : 0 < w) (hlg : lg ≤ 6) (K : ℕ → ℕ) (u : Bool) (k p : ℕ) :
    wordsN lg w K u k p = packed w (2 ^ lg * 2 ^ k) (fun i => levelN lg K u (2 ^ lg * p + i)) := by
  let ps := 2 ^ lg
  have hps_pos : 0 < ps := Nat.two_pow_pos lg
  induction k generalizing p with
  | zero =>
    simp only [wordsN, lineWordN_eq hw hlg, pow_zero, Nat.mul_one]
    apply pack_congr
    intro i hi
    have div : (2 ^ lg * p + i) / 2 ^ lg = p := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hps_pos, Nat.div_eq_of_lt hi, Nat.zero_add]
    have md : Nat.mod (2 ^ lg * p + i) (2 ^ lg) = i := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hi)
    simp only [levelN, div, md]
  | succ k ih =>
    let n := 2 ^ lg * 2 ^ k
    have du : 2 ^ lg * 2 ^ (k + 1) = n + n := by dsimp [n]; rw [pow_succ]; ring
    have ix (i : ℕ) : 2 ^ lg * (p + 2 ^ k) + i = 2 ^ lg * p + (n + i) := by dsimp [n]; ring
    rw [wordsN, Nat.one_shiftLeft, ih, ih, du, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ (2 ^ lg * 2 ^ k))]
    simp only [ix]
    exact (Packing.split (2 ^ w) n n (fun i => levelN lg K u (2 ^ lg * p + i))).symm

def prefixWordsN (lg w : ℕ) (K : ℕ → ℕ) (u : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, p, c => if c = 0 then 0 else lineWordN lg w (K p) u
  | k + 1, p, c =>
    let n := 1 <<< k
    if c ≤ n then prefixWordsN lg w K u k p c
    else wordsN lg w K u k p + ((prefixWordsN lg w K u k (p + n) (c - n)) <<< (w * (2 ^ lg * n)))

private theorem prefixWordsN_eq {lg w : ℕ} (hw : 0 < w) (hlg : lg ≤ 6) (K : ℕ → ℕ) (u : Bool)
    (k p c : ℕ) (cap : c ≤ 2 ^ k) :
    prefixWordsN lg w K u k p c = packed w (2 ^ lg * c) (fun i => levelN lg K u (2 ^ lg * p + i)) := by
  let ps := 2 ^ lg
  induction k generalizing p c with
  | zero =>
    simp only [pow_zero] at cap
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp [prefixWordsN, packed, Packing.word]
    · simpa only [prefixWordsN, wordsN, show ¬1 = 0 by decide, ite_false, pow_zero, Nat.mul_one] using
        wordsN_eq hw hlg K u 0 p
  | succ k ih =>
    rw [prefixWordsN, Nat.one_shiftLeft]
    split_ifs with h
    · exact ih p c h
    · let n := 2 ^ k
      have bound : c - n ≤ n := by dsimp [n]; rw [pow_succ] at cap; omega
      have count : 2 ^ lg * n + 2 ^ lg * (c - n) = 2 ^ lg * c := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      have offset (i : ℕ) : 2 ^ lg * (p + n) + i = 2 ^ lg * p + (2 ^ lg * n + i) := by ring
      rw [wordsN_eq hw hlg, ih (p + n) (c - n) bound, Nat.shiftLeft_eq, pow_mul,
        Nat.mul_comm _ ((2 ^ w) ^ (2 ^ lg * 2 ^ k))]
      have join := Packing.split (2 ^ w) (2 ^ lg * n) (2 ^ lg * (c - n)) (fun i => levelN lg K u (2 ^ lg * p + i))
      rw [count] at join
      simpa only [n, offset] using join.symm

private def shortLineN (lg : ℕ) (K : ℕ → ℕ) (s : ℕ) (u : Bool) : Line :=
  ⟨(levelN lg K u s : ℤ) - bias, (unitSize : ℤ) * ((delta (K (s / 2 ^ lg)) u : ℤ) - 1024)⟩

private theorem line_castN (v i : ℕ) (u : Bool) (hi : i < 64) :
    (line v i u : ℤ) = (unitSize : ℤ) * ((base v u : ℤ) + ((delta v u : ℤ) - 1024) * i) := by
  have ge : 1024 * i ≤ base v u + delta v u * i := by unfold base; omega
  rw [line, Nat.cast_mul, Nat.cast_sub ge]
  push_cast; ring

private theorem shortLineN_eq {lg s i n : ℕ} (hlg : lg ≤ 6) (K : ℕ → ℕ) (u : Bool)
    (inside : Nat.mod s (2 ^ lg) + n ≤ 2 ^ lg) (hi : i < n) :
    val (shortLineN lg K s u) i = (levelN lg K u (s + i) : ℤ) - bias := by
  let ps := 2 ^ lg
  have hps_pos : 0 < ps := Nat.two_pow_pos lg
  have hps_le : ps ≤ 64 := Nat.pow_le_pow_right (by decide) hlg
  let off := Nat.mod s ps
  have small : off < ps := Nat.mod_lt _ hps_pos
  have small64 : off < 64 := lt_of_lt_of_le small hps_le
  have split : ps * (s / ps) + off = s := Nat.div_add_mod _ _
  have sm : off + i < ps := by change off + n ≤ ps at inside; omega
  have sm64 : off + i < 64 := lt_of_lt_of_le sm hps_le
  have e : s + i = ps * (s / ps) + (off + i) := by omega
  have dv : (s + i) / (2 ^ lg) = s / (2 ^ lg) := by
    change (s + i) / ps = s / ps
    rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ hps_pos, Nat.div_eq_of_lt sm, Nat.zero_add]
  have rem : Nat.mod (s + i) (2 ^ lg) = off + i := by
    change Nat.mod (s + i) ps = off + i
    exact e ▸ ((Nat.mul_add_mod ps (s / ps) (off + i)).trans (Nat.mod_eq_of_lt sm))
  simp only [shortLineN, val, levelN, dv, rem]
  rw [line_castN (K (s / 2 ^ lg)) (Nat.mod s (2 ^ lg)) u (lt_of_lt_of_le (Nat.mod_lt _ hps_pos) hps_le),
    line_castN (K (s / 2 ^ lg)) (off + i) u sm64]
  push_cast; dsimp only [off, ps]; ring

def rangeTestsEvenN (lg q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :=
  let rq := Even4AP.refMod q
  let lo := RangeEnvelope.first rq s
  let sd : ℤ := Even4AP.slabDen lo
  let up := RangeEnvelope.last rq s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s (2 ^ lg) + n ≤ 2 ^ lg ∧ 3 ≤ lo ∧ up ≤ 12000000000000 ∧ (Even4AP.rate q : ℕ) ≤ Even4AP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      cubicTestEven q sd (t.data (start + i)) false (RangeEnvelope.lowerLine rq s) (RangeEnvelope.upperLine rq s n) (shortLineN lg K s false) (Even4AP.nodeBin q s) (n - 1) &&
      cubicTestEven q sd (t.data (start + i)) true (RangeEnvelope.lowerLine rq s) (RangeEnvelope.upperLine rq s n) (shortLineN lg K s true) (Even4AP.nodeBin q s) (n - 1))

def fastRangeTestsEvenN (lg q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :=
  let rq := Even4AP.refMod q
  ClassProduct.force (FastEnd.value rq (Even4AP.nodeBin q s)) fun a =>
  ClassProduct.force (FastEnd.value rq (Even4AP.nodeBin q (s + n))) fun b =>
  ClassProduct.force (downStep rq a) fun d =>
  ClassProduct.force (upStep rq b) fun e =>
  ClassProduct.force (K (s / 2 ^ lg)) fun v =>
  let lo := a - 1
  ClassProduct.force (Even4AP.slabDen lo) fun sdN =>
  let sd : ℤ := sdN
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := Even4AP.nodeBin q s
  decide (Nat.mod s (2 ^ lg) + n ≤ 2 ^ lg ∧ 3 ≤ lo ∧ top ≤ 12000000000000 ∧ (Even4AP.rate q : ℕ) ≤ j) &&
    rows t start (stop + 1 - start) (fun reg =>
      cubicTestEven q sd reg false l u (CombinedPage.affine v (Nat.mod s (2 ^ lg)) false) j (n - 1) &&
      cubicTestEven q sd reg true l u (CombinedPage.affine v (Nat.mod s (2 ^ lg)) true) j (n - 1))

private theorem affine_shortLineN (lg : ℕ) (K : ℕ → ℕ) (s : ℕ) (u : Bool) :
    CombinedPage.affine (K (s / 2 ^ lg)) (Nat.mod s (2 ^ lg)) u = shortLineN lg K s u := by
  rfl

theorem fastRangeTestsEvenN_eq {lg q : ℕ} (hm : Even4AP.Good20 q) (K : ℕ → ℕ)
    (t : TableExt (Even4AP.refMod q)) (s n : ℕ) :
    fastRangeTestsEvenN lg q K t s n = rangeTestsEvenN lg q K t s n := by
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnb : Even4AP.nodeBin q s = Mesh.nodeBin (Even4AP.refMod q) s := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  have hnbn : Even4AP.nodeBin q (s + n) = Mesh.nodeBin (Even4AP.refMod q) (s + n) := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  simp only [fastRangeTestsEvenN, rangeTestsEvenN, rows_eq, ClassProduct.force_eq, hnb, hnbn, FastEnd.value_eq,
    RangeEnvelope.first, RangeEnvelope.last, RangeEnvelope.lowerLine, RangeEnvelope.upperLine, affine_shortLineN,
    Thresholds.posNode]

def extentEvenN (lg q p : ℕ) := min (2 ^ lg) (Even4AP.cellCount q - 2 ^ lg * p)

def pageTestEvenN (lg q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTestsEvenN lg q K t (2 ^ lg * (p + j)) (extentEvenN lg q (p + j))

abbrev PageOKEvenN (lg q : ℕ) (K : ℕ → ℕ) (t : TableExt (Even4AP.refMod q)) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTestsEvenN lg q K t (2 ^ lg * j) (extentEvenN lg q j) = true

theorem page_okEvenN {lg q p n : ℕ} {K : ℕ → ℕ} {t : TableExt (Even4AP.refMod q)} (hm : Even4AP.Good20 q)
    (ok : pageTestEvenN lg q K t p n = true) : PageOKEvenN lg q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTestsEvenN_eq hm, Nat.add_sub_of_le lo] using v

theorem page_joinEvenN {lg q s n m : ℕ} {K : ℕ → ℕ} {t : TableExt (Even4AP.refMod q)}
    (l : PageOKEvenN lg q K t s n) (r : PageOKEvenN lg q K t (s + n) m) : PageOKEvenN lg q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem rangeTestsEvenN_sound {lg q s n i : ℕ} (hlg : lg ≤ 6) (hm : Even4AP.Good20 q) (K : ℕ → ℕ)
    (t : TableExt (Even4AP.refMod q))
    (facts : ∀ k ≤ n, EdgeFacts (Even4AP.refMod q) (Even4AP.nodeBin q (s + k)))
    (ok : rangeTestsEvenN lg q K t s n = true) (hi : i < n) :
    CertificateEven q (s + i) (levelN lg K false (s + i)) (levelN lg K true (s + i)) := by
  have hrq := Even4AP.refGood20 hm
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnb (k : ℕ) : Even4AP.nodeBin q k = Mesh.nodeBin (Even4AP.refMod q) k := by
    simp [Even4AP.nodeBin, Mesh.nodeBin, Even4AP.startBin, h12]
  have hr_eq : Even4AP.rate q = Mesh.rate (Even4AP.refMod q) := by simp [Even4AP.rate, h12]
  have facts' : ∀ k ≤ n, EdgeFacts (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + k)) := by
    intro k hk; simpa only [← hnb (s + k)] using facts k hk
  simp only [rangeTestsEvenN, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := Mesh.node (Even4AP.refMod q) (s + i)
  let y := Mesh.node (Even4AP.refMod q) (s + (i + 1))
  let jl := Even4AP.nodeBin q (s + i)
  let ju := Even4AP.nodeBin q (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := AffineEdges.bounds hrq facts' k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : RangeEnvelope.first (Even4AP.refMod q) s ≤ Mesh.node (Even4AP.refMod q) (s + k) ∧
      Mesh.node (Even4AP.refMod q) (s + k) ≤ RangeEnvelope.last (Even4AP.refMod q) s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : RangeEnvelope.first (Even4AP.refMod q) s ≤ z ∧ z ≤ RangeEnvelope.last (Even4AP.refMod q) s n) :=
    List.all_eq_true.mp table (z / cap - RangeEnvelope.first (Even4AP.refMod q) s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : RangeEnvelope.first (Even4AP.refMod q) s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : RangeEnvelope.first (Even4AP.refMod q) s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTestEven_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTestEven_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (Even4AP.nodeBin q s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, Even4AP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, Even4AP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [marginEven, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, shortLineN_eq hlg _ _ inside hi] at lo up
  have lower : val (RangeEnvelope.lowerLine (Even4AP.refMod q) s) i ≤ (x : ℤ) := by
    simpa only [RangeEnvelope.lowerLine, RangeEnvelope.first, val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using
      (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ val (RangeEnvelope.upperLine (Even4AP.refMod q) s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [RangeEnvelope.upperLine, val, y]; linarith only [z]
  have rl : ((Even4AP.rate q : ℕ) : ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show Even4AP.nodeBin q s ≤ jl by dsimp [jl, Even4AP.nodeBin]; omega)
  have ru : ((Even4AP.rate q : ℕ) : ℤ) ≤ ju := by omega
  have l := modelEven_mono (t.data (x / cap)) false _ _ _ ((levelN lg K false (s + i) : ℤ) - bias) lower rl la lb
  have u := modelEven_mono (t.data (y / cap)) true _ _ _ ((levelN lg K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [modelEven_eq hm t _ false _ rfl la lb] at l
  rw [modelEven_eq hm t _ true _ rfl ua ub] at u
  let sdPage : ℤ := Even4AP.slabDen (RangeEnvelope.first (Even4AP.refMod q) s)
  have hsdP : 0 ≤ sdPage * ((ju : ℤ) + 1) := by
    have hsp := Even4AP.slabDen_pos (RangeEnvelope.first (Even4AP.refMod q) s)
    positivity
  have finals := extremalEven (h := (q.totient : ℤ)) (d := (den q : ℤ)) (r := ((Even4AP.rate q : ℕ) : ℤ))
    (k := sdPage * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) hsdP lower upper l u lo up
  have pl := facts' i hi.le
  have pu := facts' (i + 1) hi
  have el : endAt (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + i)) = x :=
    posNode_eq (Even4AP.refMod q) (s + i)
  have eu : endAt (Even4AP.refMod q) (Mesh.nodeBin (Even4AP.refMod q) (s + (i + 1))) = y :=
    posNode_eq (Even4AP.refMod q) (s + (i + 1))
  have bl : logBin (Even4AP.rate q) x = jl := by dsimp only [jl] at *; rw [hr_eq, hnb, ← el]; exact pl.bin
  have bu : logBin (Even4AP.rate q) y = ju := by dsimp only [ju] at *; rw [hr_eq, hnb, ← eu]; exact pu.bin
  have xy : x ≤ y := by
    rw [← el, ← eu, pl.edge, pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [Mesh.nodeBin]; omega)
  have hpos_le : RangeEnvelope.first (Even4AP.refMod q) s ≤ x := A.1
  have hanti : Even4AP.slabDen x ≤ Even4AP.slabDen (RangeEnvelope.first (Even4AP.refMod q) s) :=
    Even4AP.slabDen_antitone hpos_le
  have htest0 : testEven sdPage q.totient (den q) (Even4AP.rate q : ℕ) ju x y
      ((fac q : ℤ) * ((levelN lg K false (s + i) : ℤ) - bias) + (staticPartEven t x jl).lo)
      ((fac q : ℤ) * ((levelN lg K true (s + i) : ℤ) - bias) + (staticPartEven t y ju).hi) = true := by
    simp only [testEven, decide_eq_true_eq]; exact finals
  have htest := shrink_denEven (sd1 := (Even4AP.slabDen x : ℤ)) (sd2 := sdPage)
    (by exact_mod_cast Even4AP.slabDen_pos x) (by dsimp only [sdPage]; exact_mod_cast hanti : (Even4AP.slabDen x : ℤ) ≤ sdPage)
    (by positivity : (0 : ℤ) < (ju : ℤ) + 1) (by positivity) htest0
  constructor
  intro a hlo hhi
  have hx_le : x ≤ 12000000000000 := xy.trans (B.2.trans top)
  have hy_le : y ≤ 12000000000000 := B.2.trans top
  have sbl := (splitBoxEven (a := a) hm t hx_le bl).1
  have sbu := (splitBoxEven (a := a) hm t hy_le bu).2
  have hsd_x : (0 : ℤ) ≤ (Even4AP.slabDen x : ℤ) * ((ju : ℤ) + 1) := by
    have := Even4AP.slabDen_pos x; positivity
  have hok := test_monoEven (by positivity : (0 : ℤ) ≤ fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) hsd_x hlo hhi htest
  have hx_node : Even4AP.node20 q (s + i) = x := node20_eq_mesh hm (s + i)
  have hy_node : Even4AP.node20 q (s + (i + 1)) = y := node20_eq_mesh hm (s + (i + 1))
  refine ⟨by rw [hx_node]; exact ge.trans A.1, by rw [hx_node, show s + i + 1 = s + (i + 1) by omega, hy_node]; exact xy,
    by rw [show s + i + 1 = s + (i + 1) by omega, hy_node]; exact hy_le, ?_⟩
  change testEven (Even4AP.slabDen (Even4AP.node20 q (s + i))) q.totient (den q) (Even4AP.rate q : ℕ)
      (logBin (Even4AP.rate q) (Even4AP.node20 q (s + i + 1))) (Even4AP.node20 q (s + i)) (Even4AP.node20 q (s + i + 1))
      (boxEven q a (Even4AP.node20 q (s + i))).lo (boxEven q a (Even4AP.node20 q (s + i + 1))).hi = true
  rw [hx_node, show s + i + 1 = s + (i + 1) by omega, hy_node, bu, sbl, sbu]
  exact hok

noncomputable def knotGridEvenN {lg q : ℕ} (hlg : lg ≤ 6) (hm : Even4AP.Good20 q) (K : ℕ → ℕ)
    (t : TableExt (Even4AP.refMod q))
    (pins : Pins (Even4AP.refMod q) (KnotGrid.origin (Even4AP.refMod q)) (Even4AP.cellCount q + 1))
    (hpages : (Even4AP.cellCount q + (2 ^ lg - 1)) / 2 ^ lg ≤ 2 ^ 13)
    (all : PageOKEvenN lg q K t 0 ((Even4AP.cellCount q + (2 ^ lg - 1)) / 2 ^ lg)) :
    GridEven q 0 (Even4AP.cellCount q) := by
  let ps := 2 ^ lg
  have hps_pos : 0 < ps := Nat.two_pow_pos lg
  let w := 4 * Even4AP.width q
  let n := Even4AP.cellCount q
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let count := (n + (ps - 1)) / ps
  have pages : count ≤ 2 ^ 13 := hpages
  have cells : n ≤ ps * count := by
    dsimp [count]
    have hdm := Nat.div_add_mod (n + (ps - 1)) ps
    have hml := Nat.mod_lt (n + (ps - 1)) hps_pos
    omega
  let value := fun u => cut w n 0 (prefixWordsN lg w K u 13 0 count)
  have word (u : Bool) : value u = packed w n (levelN lg K u) := by
    dsimp only [value]
    rw [prefixWordsN_eq (by omega : 0 < w) hlg K u 13 0 count pages, cut_eq]
    · simp
    · intro i _
      exact (boundedN lg hlg K u _).trans_le (le_trans (by decide : limit ≤ 2 ^ 96) (Nat.pow_le_pow_right (by decide) wp))
    · rw [Nat.zero_add]; exact cells
  have h12 : q ≠ 12 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have idx (k : ℕ) : 4 * (KnotGrid.origin (Even4AP.refMod q) + k) + KnotGrid.phase (Even4AP.refMod q) = Even4AP.nodeBin q k := by
    have d : 4 * (Mesh.startBin (Even4AP.refMod q) / 4) + Nat.mod (Mesh.startBin (Even4AP.refMod q)) 4 = Mesh.startBin (Even4AP.refMod q) := Nat.div_add_mod _ _
    dsimp only [KnotGrid.origin, KnotGrid.phase, Even4AP.nodeBin, Even4AP.startBin]
    simp only [h12, ite_eq_right, not_false_eq_true]
    rw [Nat.mul_add]; omega
  have ok (i : ℕ) (hi : i < n) : CertificateEven q i (levelN lg K false i) (levelN lg K true i) := by
    let p := i / ps
    let r := Nat.mod i ps
    have hdm : ps * p + r = i := Nat.div_add_mod i ps
    have hp : p < count := by
      dsimp [p, count]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi cells)
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr_ps : r < ps := Nat.mod_lt i hps_pos
    have hr : r < extentEvenN lg q p := by
      change r < min ps (n - ps * p)
      omega
    have hfacts (k : ℕ) (hk : k ≤ extentEvenN lg q p) : EdgeFacts (Even4AP.refMod q) (Even4AP.nodeBin q (ps * p + k)) := by
      rw [← idx]
      have hk' : k ≤ min ps (n - ps * p) := hk
      have hcap : ps * p + k ≤ n := by omega
      exact pins (KnotGrid.origin (Even4AP.refMod q) + (ps * p + k)) (by omega) (by omega)
    have hc := rangeTestsEvenN_sound hlg hm K t hfacts gate hr
    simpa only [hdm] using hc
  let e : (i : ℕ) → i < n → EntryEven q (0 + i) := fun i h =>
    ⟨levelN lg K false i, levelN lg K true i, boundedN lg hlg _ _ _, boundedN lg hlg _ _ _, by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨value false, value true, e, levelN lg K false, levelN lg K true,
    fun _ _ => rfl, fun _ _ => rfl, word false, word true⟩

end Even4AP.CellPagesEven

-- ============================================================================
-- 3. JointClassGateEven
-- ============================================================================
namespace Even4AP.JointClassGateEven
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.ClassProduct
open PrimePowerAP.ScalarLayers PrimePowerAP.SignedRows PrimePowerAP.CellPages PrimePowerAP.JointMoments
open Even4AP.GroupEven Even4AP.PackedPowerEven Even4AP.ScalarExt Even4AP.ScalarLayersEven
open Even4AP.ClassProductEven Even4AP.NodeMomentsEven Even4AP.SignedRowsEven Even4AP.CellPagesEven

def wordsEven {q : ℕ} (f : Family20 q) (c i : ℕ) :=
  if h : i < 7 then (f.rows ⟨i, h⟩).data c else 0

def pairEven (q k x : ℕ) {α : Type} (next : ℕ → ℕ → α) :=
  let w := Even4AP.width q
  let n := Even4AP.cellCount q
  let lo := cut0_20 q k false
  let off := offset20 q k false
  withStats w lo x fun t s =>
  force (cut w k lo x) fun extra =>
  force (ones (4 * w) (n + 1)) fun one =>
  force (atHead w (Even4AP.gridDepth q) n lo off x (off * t + s) one) fun l =>
  force (atHead w (Even4AP.gridDepth q) n (cut0_20 q k true) (offset20 q k true) x
    ((offset20 q k true) * t + s + suffix w (offset20 q k true + lo) extra k) one) (next l)

theorem pairEven_eq {q k c : ℕ} (hm : Even4AP.Good20 q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows20 q k) (sc : Scalar20 q k) {α : Type} (next : ℕ → ℕ → α) :
    pairEven q k (rows.data c) next = next (momentWord20 rows c false) (momentWord20 rows c true) := by
  obtain ⟨wl, wu, _, cap, lim, _, big⟩ := dimensions20 hm hk false
  obtain ⟨_, _, _, _, limU, _, _⟩ := dimensions20 hm hk true
  let f := (CP20 q k c).coeff
  let w := Even4AP.width q
  let n := cut0_20 q k false
  let len := Even4AP.span q k
  let off := offset20 q k false
  let x := rows.data c
  have fit : Fits w len f := fun i hi => (class_le_scalar20 hm hc k i).trans_lt (sc.fits i hi)
  have pack : x = packed w len f := lanes20 hm rows sc hc
  have upper : n + k = cut0_20 q k true := by
    change Even4AP.startBin q + 1 - (k * Even4AP.baseBin q + k) + k =
      Even4AP.startBin q + 1 - (k * Even4AP.baseBin q + 0)
    omega
  have hp : n + k ≤ len := by rw [upper]; exact (Nat.le_add_right _ _).trans limU
  have caplow : n ≤ len := (Nat.le_add_right _ _).trans hp
  let C := hits w ((n + 3) / 4) (trim w n x) 4
  let M := weights w ((n + 3) / 4) (trim w n x) 4
  have eqC : C = ∑ i ∈ range n, f i := by dsimp only [C]; rw [pack]; exact hits_eq wl wu caplow cap f fit
  have eqM : M = ∑ i ∈ range n, i * f i := by
    have a := lowMoment_eq wl wu caplow cap 0 f fit
    rw [← pack, low_eq] at a
    simpa only [zero_mul, Nat.zero_add, moment] using a
  have eqL : off * C + M = lowMoment w n off x := (low_eq ..).symm
  let offU := offset20 q k true
  have eqU : offU * C + M + suffix w (offU + n) (cut w k n x) k = lowMoment w (cut0_20 q k true) offU x := by
    rw [eqC, eqM, pack, cut_eq f fit hp, suffix_eq _ (fun j hj => fit _ (by omega)) _ _ (le_refl _), ← upper]
    rw [lowMoment_eq wl wu hp cap offU f fit, moment, sum_range_add, mul_sum, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl (fun i _ => by ring)
    · exact sum_congr rfl (fun i _ => by ring)
  unfold pairEven
  rw [withStats_eq, force_eq, force_eq, force_eq, force_eq]
  change next (atHead w (Even4AP.gridDepth q) (Even4AP.cellCount q) n off x (off * C + M) _)
    (atHead w (Even4AP.gridDepth q) (Even4AP.cellCount q) (cut0_20 q k true) offU x
      (offU * C + M + suffix w (offU + n) (cut w k n x) k) _) = _
  rw [eqL, eqU]; rfl

def consumeEven (q : ℕ) (input : ℕ → ℕ) (next : List ℕ → List ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, ls, us => next ls us
  | j + 1, ls, us => force (input j) fun x =>
    pairEven q (j + 1) x fun l u => consumeEven q input next j (l :: ls) (u :: us)

def testEvenGate (q l h : ℕ) (ls us : List ℕ) :=
  let n := Even4AP.cellCount q
  let w := 4 * Even4AP.width q
  force (ones w n * Thresholds.bias) fun b =>
  pageTest w n (l + cut w n 0 (JointClassGate.value ls us false true))
    (b + cut w n 0 (JointClassGate.value ls us false false)) &&
  pageTest w n (b + cut w n 1 (JointClassGate.value ls us true false))
    (h + cut w n 1 (JointClassGate.value ls us true true))

def runEven (q l h : ℕ) (input : ℕ → ℕ) := consumeEven q input (testEvenGate q l h) 7 [] []

def boundEven {q : ℕ} (f : Family20 q) (c : ℕ) (u : Bool) (i : ℕ) :=
  if hi : i < 7 then momentWord20 (f.rows ⟨i, hi⟩) c u else 0

theorem consumeEven_eq {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (f : Family20 q)
    (next : List ℕ → List ℕ → Bool) (j : ℕ) (hj : j ≤ 7) (ls us : List ℕ) :
    consumeEven q (wordsEven f c) next j ls us =
      next ((List.range j).map (boundEven f c false) ++ ls) ((List.range j).map (boundEven f c true) ++ us) := by
  induction j generalizing ls us with
  | zero => rfl
  | succ j ih =>
    have h7 : j < 7 := by omega
    rw [consumeEven, force_eq, wordsEven, dite_eq_left h7,
      pairEven_eq hm (by omega) hc (f.rows ⟨j, h7⟩) (f.scalar ⟨j, h7⟩),
      ih (by omega), List.range_succ, List.map_append]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      boundEven, dite_eq_left h7]

theorem valueEven_eq {q : ℕ} (f : Family20 q) (c : ℕ) (u neg : Bool) :
    JointClassGate.value ((List.range 7).map (boundEven f c false)) ((List.range 7).map (boundEven f c true)) u neg =
      aggregate20 f c u neg := by
  apply congrArg (SignedRows.part neg)
  funext j
  have get (b : Bool) : ClassProduct.read ((List.range 7).map (boundEven f c b)) j.val = boundEven f c b j.val := by
    simp [ClassProduct.read, j.isLt]
  cases e : u.xor neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, get, boundEven, dite_eq_left j.isLt]

theorem runEven_eq {q : ℕ} (hm : Even4AP.Good20 q) (g : GridEven q 0 (Even4AP.cellCount q))
    (f : Family20 q) (c : ℕ) (hc : c < size q) :
    runEven q g.lo g.hi (wordsEven f c) = checkEven g f c := by
  simp only [runEven, consumeEven_eq hm hc f _ _ (le_refl 7), List.append_nil, testEvenGate, force_eq, valueEven_eq]
  rfl

theorem from_cacheEven {q : ℕ} (hm : Even4AP.Good20 q) (g : GridEven q 0 (Even4AP.cellCount q))
    (f : Family20 q) (c : ℕ) (hc : c < size q)
    (l : ExactClassGate.Cache g.lo) (h : ExactClassGate.Cache g.hi)
    (certificate : {_u : PUnit // runEven q l.val h.val (wordsEven f c) = true}) :
    checkEven g f c = true := by
  have lower : l.val = g.lo := l.property.trans (Nat.mul_one _)
  have upper : h.val = g.hi := h.property.trans (Nat.mul_one _)
  have yes := certificate.property
  rw [lower, upper, runEven_eq hm _ _ _ hc] at yes
  exact yes

end Even4AP.JointClassGateEven

-- ============================================================================
-- 4. Cross-Modulus Layer Transfer Helpers
-- ============================================================================
namespace Even4AP.FactorCycloEven
open Finset PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.IntegerMixer
open Even4AP.GroupEven Even4AP.HistBankEven Even4AP.PackedPowerEven Even4AP.PlansEven

theorem period20_dvd_of_le {q1 q2 k : ℕ}
    (hsz : size q1 = size q2) (href : Even4AP.refMod q1 = Even4AP.refMod q2)
    (h12_1 : q1 ≠ 12) (h12_2 : q2 ≠ 12) (hcc : Even4AP.cellCount q2 ≤ Even4AP.cellCount q1) :
    period20 q2 k ∣ period20 q1 k := by
  have hw : Even4AP.width q1 = Even4AP.width q2 := by
    simp only [Even4AP.width, href]
  have hb : Even4AP.baseBin q1 = Even4AP.baseBin q2 := by
    simp only [Even4AP.baseBin, h12_1, h12_2, ite_false, href]
  have hs : Even4AP.startBin q1 = Even4AP.startBin q2 := by
    simp only [Even4AP.startBin, h12_1, h12_2, ite_false, href]
  have hspan : Even4AP.span q2 k ≤ Even4AP.span q1 k := by
    unfold Even4AP.span Even4AP.nodeBin
    rw [hs, hb]
    exact Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hcc) _) 1) _
  have hbits : bits20 q2 k ≤ bits20 q1 k := by
    unfold bits20
    rw [← hw]
    exact Nat.mul_le_mul_left _ hspan
  unfold period20 FactorMixer.modulus
  rw [hsz]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hbits)

noncomputable def transferLayer {q1 q2 p1 m1 p2 m2 k : ℕ}
    (hm1 : Even4AP.Good20 q1) (hm2 : Even4AP.Good20 q2)
    (href : Even4AP.refMod q1 = Even4AP.refMod q2)
    (hdiv : period20 q2 k ∣ period20 q1 k)
    (hdim : (modeDiv q1 m1).totient = (modeDiv q2 m2).totient)
    (hcoord : ∀ (r : ℕ), r < (modeDiv q2 m2).totient →
      ∀ a < Nat.lcm q1 q2, a.Coprime (Nat.lcm q1 q2) →
        coord q1 p1 m1 r (cls q1 a) = coord q2 p2 m2 r (cls q2 a))
    (u : LayerEven q1 p1 m1 k) : LayerEven q2 p2 m2 k where
  data r := u.data ⟨r.val, hdim.symm ▸ r.isLt⟩
  valid r := by
    have hq1_12 : q1 ≠ 12 := by
      rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq2_12 : q2 ≠ 12 := by
      rcases hm2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hw : Even4AP.width q1 = Even4AP.width q2 := by simp only [Even4AP.width, href]
    have hrate : Even4AP.rate q1 = Even4AP.rate q2 := by simp only [Even4AP.rate, hq1_12, hq2_12, href]
    have hbase : Even4AP.baseBin q1 = Even4AP.baseBin q2 := by simp only [Even4AP.baseBin, hq1_12, hq2_12, ite_false, href]
    have hbin : bin20 q1 = bin20 q2 := by funext n; simp only [bin20, hrate, hbase]
    have hLpos : 0 < Nat.lcm q1 q2 := Nat.lcm_pos (q_pos hm1) (q_pos hm2)
    have hsp : signedPolyEven q1 p1 m1 r.val k = signedPolyEven q2 p2 m2 r.val k := by
      unfold signedPolyEven
      apply sum_congr rfl
      intro t _
      have ht1 : (product t).Coprime q1 := product_unit hm1 t
      have ht2 : (product t).Coprime q2 := product_unit hm2 t
      have htL : (product t).Coprime (Nat.lcm q1 q2) :=
        (ht1.mul_right ht2).coprime_dvd_right (Nat.lcm_dvd_mul q1 q2)
      let a := Nat.mod (product t) (Nat.lcm q1 q2)
      have ha_lt : a < Nat.lcm q1 q2 := Nat.mod_lt _ hLpos
      have ha_cop : a.Coprime (Nat.lcm q1 q2) := by
        change Nat.gcd (Nat.mod (product t) (Nat.lcm q1 q2)) (Nat.lcm q1 q2) = 1
        exact (Nat.gcd_rec (Nat.lcm q1 q2) (product t)).symm.trans ((Nat.gcd_comm (Nat.lcm q1 q2) (product t)).trans htL)
      have hc1 : cls q1 (product t) = cls q1 a := by
        unfold cls; exact congrArg (locate q1) (Nat.mod_mod_of_dvd (product t) (Nat.dvd_lcm_left q1 q2)).symm
      have hc2 : cls q2 (product t) = cls q2 a := by
        unfold cls; exact congrArg (locate q2) (Nat.mod_mod_of_dvd (product t) (Nat.dvd_lcm_right q1 q2)).symm
      rw [hc1, hc2, hcoord r.val r.isLt a ha_lt ha_cop, hbin]
    have hev : evaluationEven q1 p1 m1 k r.val = evaluationEven q2 p2 m2 k r.val := by
      unfold evaluationEven; rw [hsp, hw]
    rw [← hev]
    exact (u.valid ⟨r.val, hdim.symm ▸ r.isLt⟩).of_dvd (by exact_mod_cast hdiv)

end Even4AP.FactorCycloEven
