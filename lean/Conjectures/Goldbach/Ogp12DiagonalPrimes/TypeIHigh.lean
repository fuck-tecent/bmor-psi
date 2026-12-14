import Conjectures.Goldbach.Ogp12DiagonalPrimes.Core
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeI

namespace Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter ArithmeticFunction
noncomputable section

def firstSum1 (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c, typeI (smallCut X θ) (largeCut X) (normSq a b z)

def highSum1 (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ d ∈ labels a b (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs a b X q c,
    divisorWeight (smallCut X θ) (largeCut X) (normSq a b z) d * modes a b d z

def axisSum1 (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  ∑ _z ∈ primitivePairs a b X q c, (1 : ℝ)

def axisLogSum1 (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c, Real.log (normSq a b z)

theorem firstSum1_modes {a b : ℕ} (ha : 0 < a) {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8)
    {q c : ℕ} (hc : c.Coprime q) :
    firstSum1 a b X θ q c = highSum1 a b X θ q c +
      (axisLogSum1 a b X q c * logCoeff a b (smallCut X θ) (largeCut X) q +
       axisSum1 a b X q c * mainCoeff a b (smallCut X θ) (largeCut X) q) := by
  have hu : 1 ≤ smallCut X θ :=
    Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ.le))
  rw [firstSum1, highSum1, axisLogSum1, axisSum1, sum_comm (s := labels a b _ _ q),
    sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [typeI_modes ha hu hc hz, nonzeroModes, one_mul]

lemma axis1_bounds {a b : ℕ} (ha : 0 < a) {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |axisSum1 a b X q c| ≤ ((primitivePairs a b X q c).card : ℝ) * Real.log X ^ 2 ∧
    |axisLogSum1 a b X q c| ≤ ((primitivePairs a b X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn)
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ primitivePairs a b X q c) : z ∈ pairs a b X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ?_)
    rw [abs_one]
    exact one_le_pow₀ hl
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast _ (normSq_mem ha (hpair hz))).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))

def scalarError1 (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  axisLogSum1 a b X q c * logCoeff a b (smallCut X θ) (largeCut X) q +
    axisSum1 a b X q c * (mainCoeff a b (smallCut X θ) (largeCut X) q - normalizer a b q)

theorem scalar_estimate1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |scalarError1 a b X θ q (c q)| ≤ X / Real.log X ^ j := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (9 * 2 ^ 64),
    typeI_coefficient_saving ha hb hab hθ hθ' (67 + j)] with X hx hl he
  intro c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((primitivePairs a b X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha1, hb1⟩ := axis1_bounds ha hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
    _ ≤ 9 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := count_primitive ha hb hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 9 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

def diskTerm1 (a b U V d : ℕ) (z : ℕ × ℤ) : ℝ :=
  divisorWeight U V (normSq a b z) d * modes a b d z

def diskMode1 (a b : ℕ) (P : Finset ℕ) (j q c d : ℕ) : ℝ :=
  ∑ z ∈ fullDisk a b P j q c, modes a b d z

def invLogStep (k : ℕ) : ℝ := 1 / Real.log k - 1 / Real.log (k + 1 : ℕ)

lemma invLogStep_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ invLogStep k := by
  unfold invLogStep
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl : 0 < Real.log k := Real.log_pos hk1
  have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
    Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.le_succ k))
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hl hle)

lemma invLogStep_sum {n Y : ℕ} (hnY : n ≤ Y) :
    ∑ k ∈ Ico n Y, invLogStep k = 1 / Real.log n - 1 / Real.log Y := by
  have h : ∑ k ∈ Ico n Y, (-(1 / Real.log (k + 1 : ℕ)) - (-(1 / Real.log k))) =
      -(1 / Real.log Y) - -(1 / Real.log n) :=
    sum_Ico_sub (fun k : ℕ => -(1 / Real.log k)) hnY
  have heq : ∑ k ∈ Ico n Y, invLogStep k =
      ∑ k ∈ Ico n Y, (-(1 / Real.log (k + 1 : ℕ)) - (-(1 / Real.log k))) :=
    sum_congr rfl fun k _ => by unfold invLogStep; ring
  rw [heq, h]; ring

lemma inv_log_telescope {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) :
    1 / Real.log n = 1 / Real.log Y + ∑ k ∈ Ico 2 Y, if n ≤ k then invLogStep k else 0 := by
  have hfilt : (Ico 2 Y).filter (fun k => n ≤ k) = Ico n Y := by
    ext k; simp only [mem_filter, mem_Ico]; omega
  rw [← sum_filter, hfilt, invLogStep_sum hnY]; ring

lemma fullDisk_filter_le (a b : ℕ) (P : Finset ℕ) (k j q c : ℕ) :
    (fullDisk a b P j q c).filter (fun z => z.1 ≤ k) =
      fullDisk a b (P.filter (fun n => n ≤ k)) j q c := by
  ext z
  simp only [fullDisk, mem_filter]
  tauto

lemma diskMode1_expand {a b : ℕ} {P : Finset ℕ} {Y : ℕ}
    (hP : ∀ n ∈ P, 2 ≤ n ∧ n ≤ Y) (j q c d : ℕ) :
    diskMode1 a b P j q c d = (1 / Real.log Y) * diskMode a b P j q c d +
      ∑ k ∈ Ico 2 Y, invLogStep k * diskMode a b (P.filter (fun n => n ≤ k)) j q c d := by
  have hterm (z : ℕ × ℤ) (hz : z ∈ fullDisk a b P j q c) :
      modes a b d z = (1 / Real.log Y) * (Real.log z.1 * modes a b d z) +
        ∑ k ∈ Ico 2 Y, if z.1 ≤ k then invLogStep k * (Real.log z.1 * modes a b d z) else 0 := by
    obtain ⟨hn2, hnY⟩ := hP z.1 (mem_filter.mp hz).2
    have hl : Real.log z.1 ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < z.1 by omega))).ne'
    have htel := inv_log_telescope hn2 hnY
    have hmul := congrArg (fun x => x * (Real.log z.1 * modes a b d z)) htel
    have hlhs : 1 / Real.log z.1 * (Real.log z.1 * modes a b d z) = modes a b d z := by
      field_simp
    rw [hlhs, add_mul, sum_mul] at hmul
    refine hmul.trans (congrArg ((1 / Real.log Y) * (Real.log z.1 * modes a b d z) + ·) ?_)
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · simp
  rw [diskMode1, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_comm (t := Ico 2 Y)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, fullDisk_filter_le, ← mul_sum]; rfl

set_option maxHeartbeats 600000 in
theorem fullDisk_bound1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {P : Finset ℕ} {q c D Y j : ℕ} (hq : 0 < q) (hD : 0 < D) (hY2 : 2 ≤ Y)
    (hj : j.sqrt ≤ Y)
    {R : Finset ℕ} (hr : ∀ d ∈ R, d ∈ Icc 1 D ∧ d.Coprime a ∧ d.Coprime b ∧ d.Coprime q)
    (hy : q ≤ Y) (hc : c.Coprime q) {A L : ℝ} (hA : 1 ≤ A) (hl : 0 ≤ L)
    (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hcop : ∀ n ∈ P, n.Coprime q) (hlog : ∀ n ∈ P, |Real.log n| ≤ L) :
    ∑ d ∈ R, |diskMode1 a b P j q c d| ≤ 2 * diskCost a b q D Y A L := by
  have hP2 : ∀ n ∈ P, 2 ≤ n ∧ n ≤ Y := fun n hn => ⟨(hp n hn).1.two_le, (hp n hn).2.2⟩
  have hYpos : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hmain : ∑ d ∈ R, |diskMode a b P j q c d| ≤ diskCost a b q D Y A L :=
    fullDisk_bound ha hb hab hq hD hj hr hy hc hA hl hpow hp hcop hlog
  have hsub (k : ℕ) :
      ∑ d ∈ R, |diskMode a b (P.filter (fun n => n ≤ k)) j q c d| ≤ diskCost a b q D Y A L :=
    fullDisk_bound ha hb hab hq hD hj hr hy hc hA hl hpow
      (fun n hn => hp n (mem_filter.mp hn).1)
      (fun n hn => hcop n (mem_filter.mp hn).1)
      (fun n hn => hlog n (mem_filter.mp hn).1)
  have hcost : 0 ≤ diskCost a b q D Y A L := (sum_nonneg fun _ _ => abs_nonneg _).trans hmain
  calc
    _ ≤ ∑ d ∈ R, ((1 / Real.log Y) * |diskMode a b P j q c d| +
          ∑ k ∈ Ico 2 Y, invLogStep k * |diskMode a b (P.filter (fun n => n ≤ k)) j q c d|) := by
      refine sum_le_sum fun d _ => ?_
      rw [diskMode1_expand hP2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (invLogStep_nonneg (mem_Ico.mp hk).1)]
    _ = (1 / Real.log Y) * (∑ d ∈ R, |diskMode a b P j q c d|) +
          ∑ k ∈ Ico 2 Y, invLogStep k *
            (∑ d ∈ R, |diskMode a b (P.filter (fun n => n ≤ k)) j q c d|) := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (t := Ico 2 Y)]
      congr 1
      refine sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ (1 / Real.log Y) * diskCost a b q D Y A L +
          ∑ k ∈ Ico 2 Y, invLogStep k * diskCost a b q D Y A L := by
      refine add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) ?_
      exact sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hsub k) (invLogStep_nonneg (mem_Ico.mp hk).1)
    _ = (1 / Real.log Y + ∑ k ∈ Ico 2 Y, invLogStep k) * diskCost a b q D Y A L := by
      rw [← sum_mul, ← add_mul]
    _ = (1 / Real.log 2) * diskCost a b q D Y A L := by
      rw [invLogStep_sum hY2]; push_cast; ring
    _ ≤ 2 * diskCost a b q D Y A L := mul_le_mul_of_nonneg_right inv_log_two_le_two hcost

lemma diskTerm1_expand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (U V d N q c : ℕ) (P : Finset ℕ) :
    (∑ z ∈ fullDisk a b P N q c, diskTerm1 a b U V d z) =
      divisorWeight U V N d * diskMode1 a b P N q c d -
      ∑ j ∈ Ico 1 N, leading V d * logStep j * diskMode1 a b P j q c d := by
  have he (z : ℕ × ℤ) (hz : z ∈ fullDisk a b P N q c) : diskTerm1 a b U V d z =
      divisorWeight U V N d * modes a b d z - ∑ j ∈ Ico 1 N,
        if normSq a b z ≤ j then leading V d * logStep j * modes a b d z else 0 := by
    have hn := normSq_mem ha (mem_filter.mp hz).1
    rw [Nat.floor_natCast, mem_Icc] at hn
    rw [diskTerm1, weight_telescope U V d hn.1 hn.2, ← sum_filter, ← sum_filter, ← sum_mul]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_comm (t := Ico _ _)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, disk_filter_pos ha hb (mem_Ico.mp hj).2.le, ← mul_sum]; rfl

theorem weighted_disk1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {U V N q c : ℕ}
    {D : Finset ℕ} {L B : ℝ} (hN : 1 ≤ N)
    (hlog : Real.log N ≤ L) (hl : 0 ≤ L) (hbB : 0 ≤ B)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ Real.log d ≤ L)
    (h : ∀ j ≤ N, ∑ d ∈ D, |diskMode1 a b P j q c d| ≤ B) :
    |∑ d ∈ D, ∑ z ∈ fullDisk a b P N q c, diskTerm1 a b U V d z| ≤ 4 * L * B := by
  simp_rw [diskTerm1_expand ha hb]
  rw [sum_sub_distrib, sum_comm (t := Ico _ _)]
  refine (abs_sub _ _).trans (le_trans (b := 3 * L * B + L * B) (add_le_add ?_ ?_) (by linarith))
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h N le_rfl) (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun d hd' => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_bound (hd d hd').1 (hd d hd').2 hN hlog) (abs_nonneg _)
  · have hsum : ∑ j ∈ Ico 1 N, logStep j ≤ L := by
      unfold logStep; rw [sum_Ico_sub (fun j => Real.log j) hN]; simpa using hlog
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsum hbB))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj' := logStep_nonneg (mem_Ico.mp hj).1
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h j (mem_Ico.mp hj).2.le) hj'))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hj']
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hj' (leading_bound V d)) (abs_nonneg _)

theorem excluded_bound1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊) (q c : ℕ) :
    |∑ d ∈ labels a b U V q, ∑ z ∈ excludedDisk a b X q c, diskTerm1 a b U V d z| ≤
      excludedCost a b X := by
  have h0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsub : labels a b U V q ⊆ Icc 1 ⌊X⌋₊ :=
    Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hd)
  have hcop : ∀ d ∈ labels a b U V q, d.Coprime a ∧ d.Coprime b := by
    intro d hh
    have h3 := (mem_filter.mp hh).2.2
    have hab' := Nat.Coprime.coprime_mul_right_right h3
    exact ⟨Nat.Coprime.coprime_mul_right_right hab', Nat.Coprime.coprime_mul_left_right hab'⟩
  have hlog (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : Real.log n ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le h0.le))
  have hlog_ab : 1 + Real.log ((a + b : ℝ) * X) ≤ ((a + b : ℝ) + 2) * Real.log X := by
    have hab_pos : (0 : ℝ) < a + b := by positivity
    rw [Real.log_mul hab_pos.ne' h0.ne']
    have hlab : Real.log (a + b : ℝ) ≤ (a + b : ℝ) :=
      (Real.log_le_sub_one_of_pos hab_pos).trans (by linarith)
    nlinarith
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ excludedDisk a b X q c, 30 * Real.log X ^ 4 * tau (normSq a b z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
      have hp := excluded_subset a b X q c hz
      have hn := normSq_mem ha hp
      have hm := mode_total_log (by linarith : 1 ≤ X) hl hsub hcop (mem_Icc.mp hn).1
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.log X * (3 * Real.log X))).trans_eq (by ring)))
      rw [mul_sum]
      refine sum_le_sum fun d hh => ?_
      rw [diskTerm1, abs_mul]
      have hw := weight_bound (U := U) (V := V) (mem_Icc.mp (hsub hh)).1 (hlog _ (hsub hh))
        (mem_Icc.mp hn).1 (hlog _ hn)
      have hw' : |divisorWeight U V (normSq a b z) d| ≤ Real.log X * (3 * Real.log X) :=
        hw.trans (le_mul_of_one_le_left (by positivity) hl)
      exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
    _ ≤ 30 * Real.log X ^ 4 * (32 * (a + b : ℝ) * X ^ (3 / 4 : ℝ) *
        (((a + b : ℝ) + 2) * Real.log X) ^ 4) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((excluded_moment ha hb hx q c).trans ?_) (by positivity)
      have hnn : 0 ≤ 1 + Real.log ((a + b : ℝ) * X) := by
        have h1 : (1 : ℝ) ≤ (a + b : ℝ) * X := by
          have : (1 : ℝ) ≤ a + b := by exact_mod_cast (by omega : 1 ≤ a + b)
          nlinarith
        linarith [Real.log_nonneg h1]
      gcongr
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem highSum1_reduce {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) (hd : smallCut X θ * largeCut X ≤ ⌊X⌋₊) (q c : ℕ) :
    |highSum1 a b X θ q c| ≤
      |∑ d ∈ labels a b (smallCut X θ) (largeCut X) q,
        ∑ z ∈ coprimeDisk a b X q c, diskTerm1 a b (smallCut X θ) (largeCut X) d z| +
      excludedCost a b X := by
  have hs : primitivePairs a b X q c ⊆ coprimeDisk a b X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ primitivePairs a b X q c, diskTerm1 a b (smallCut X θ) (largeCut X) d z =
      (∑ z ∈ coprimeDisk a b X q c, diskTerm1 a b (smallCut X θ) (largeCut X) d z) -
        ∑ z ∈ excludedDisk a b X q c, diskTerm1 a b (smallCut X θ) (largeCut X) d z := by
    rw [excludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels a b (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs a b X q c,
    diskTerm1 a b (smallCut X θ) (largeCut X) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (excluded_bound1 ha hb hx hl hd q c) _)

set_option maxHeartbeats 600000 in
theorem typeI_high_bound1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hA : 32 * (2 * (a : ℝ) * b) ^ 3 ≤ X ^ typeIGain θ)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : c.Coprime q) :
    |highSum1 a b X θ q c| ≤
      1280000000 * (a : ℝ) ^ 3 * (b : ℝ) ^ 3 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q) +
      excludedCost a b X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hA1 : 1 ≤ X ^ typeIGain θ := by
    have : (1 : ℝ) ≤ (2 * (a : ℝ) * b) ^ 3 := by
      have : (1 : ℝ) ≤ 2 * (a : ℝ) * b := by
        have : (1 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast Nat.mul_pos ha hb
        linarith
      exact one_le_pow₀ this
    linarith
  let D := smallCut X θ * largeCut X
  let Q := coprimeMod a b q
  let Y := ⌊Real.sqrt X⌋₊
  have hY2 : 2 ≤ Y := Nat.le_floor (by simpa using (sqrt_bounds hx).1)
  obtain ⟨hd, hd', hdx⟩ := typeI_cut_bounds hx1 hθ hθ'
  obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp hq
  have hQ : 0 < Q := lt_of_lt_of_le hq (coprimeMod_bounds ha hb hq).1
  have hqx : (Q : ℝ) ≤ 2 * (a : ℝ) * b * X ^ θ := by
    refine (Nat.cast_le.mpr (coprimeMod_bounds ha hb hq).2.1).trans ?_
    push_cast; gcongr
  obtain ⟨hqa, hqn, hpow, hcut⟩ := typeI_block_range ha hb hx hθ hθ' hA hqx hd'
  have hy : Q ≤ Y := Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (by positivity) hA1).trans hqa)
  have hY := hQ.trans_le hy
  refine (highSum1_reduce ha hb hx hl hdx q c).trans (add_le_add_left ?_ _)
  simp_rw [coprimeDisk_sum ha hb hx hq hc]
  rw [sum_comm]
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx1)
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx0.le)
  have hlabel : ∀ d ∈ labels a b (smallCut X θ) (largeCut X) q,
      d ∈ Icc 1 D ∧ d.Coprime a ∧ d.Coprime b ∧ d.Coprime Q := by
    intro d hh
    obtain ⟨hm, ho, hcop⟩ := mem_filter.mp hh
    have hab' := Nat.Coprime.coprime_mul_right_right hcop
    exact ⟨hm, Nat.Coprime.coprime_mul_right_right hab',
      Nat.Coprime.coprime_mul_left_right hab', label_coprimeMod ho hcop⟩
  have hB : 0 ≤ 2 * diskCost a b Q D Y (X ^ typeIGain θ) (Real.log X) := by
    have hld : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
    unfold diskCost rangeCost tau; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hbudget := typeI_disk_budget ha hb hx hl hd hdx hq hqa
  have hper : ∀ r ∈ coprimeUnits a b q,
      |∑ d ∈ labels a b (smallCut X θ) (largeCut X) q,
        ∑ z ∈ fullDisk a b (diskPrimes X) ⌊X⌋₊ Q (coprimeLift (a := a) (b := b) hq c r),
          diskTerm1 a b (smallCut X θ) (largeCut X) d z| ≤
      640000000 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q) := by
    intro r hr
    have hrcop : r.Coprime (coprimeExtra a b q) := (mem_filter.mp hr).2
    have hlift_cop : (coprimeLift (a := a) (b := b) hq c r).Coprime Q :=
      (coprimeLift_spec (a := a) (b := b) hq hc hrcop).1
    refine le_trans ?_ (by linarith only [hbudget] :
      4 * Real.log X * (2 * diskCost a b Q D Y (X ^ typeIGain θ) (Real.log X)) ≤ _)
    refine weighted_disk1 ha hb hN hlog hl0.le hB ?_ ?_
    · intro d hh
      obtain ⟨h1, h2⟩ := mem_Icc.mp (hlabel d hh).1
      exact ⟨h1, (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr (h2.trans hdx))).trans hlog⟩
    · intro j hj
      refine fullDisk_bound1 ha hb hab hQ hd hY2
        ((Nat.sqrt_le_sqrt hj).trans (typeI_floor_sqrt hx).2.2)
        hlabel hy hlift_cop hA1 hl0.le hpow ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn, hp, hh⟩ := mem_filter.mp hn
        exact ⟨hp, hcut.trans_lt (mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr hY)), (mem_Icc.mp hn).2⟩
      · intro n hn
        obtain ⟨_, hp, hh⟩ := mem_filter.mp hn
        exact hp.coprime_iff_not_dvd.mpr fun h =>
          (Nat.cast_lt.mp (hqn.trans_lt hh)).not_ge (Nat.le_of_dvd hQ h)
      · intro n hn
        obtain ⟨hn, hp, _⟩ := mem_filter.mp hn
        rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))]
        exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
          ((typeI_floor_sqrt hx).1.trans (sqrt_bounds hx).2))
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard := coprimeUnits_card_le ha hb q
  have htauq : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem typeI_high_saving1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |highSum1 a b X θ q (c q)| ≤ X / Real.log X ^ j := by
  have hδ := typeIGain_pos hθ'
  let C1 : ℝ := 5120000000 * (a : ℝ) ^ 3 * (b : ℝ) ^ 3
  let C2 : ℝ := 960 * (a + b : ℝ) * ((a + b : ℝ) + 2) ^ 4
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 2,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (32 * (2 * (a : ℝ) * b) ^ 3)),
    power_saving (by linarith : 1 - typeIGain θ < 1) C1 6 (j + 1),
    power_saving (by linarith : 3 / 4 + θ < 1) C2 8 (j + 1)] with X hx hl hA h1 h2
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  obtain ⟨hn, hnX⟩ := modulus_range hx1 hθ (by linarith)
  have hsub : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  have ht : ∑ q ∈ unitModuli X θ c, tau q / q ≤ (2 * Real.log X) ^ 2 := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) hnX
    have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    have he : ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, tau q / q ≤ (1 + Real.log ⌊X ^ θ⌋₊) ^ 2 := by
      simpa using harmonic_majorant hn 1
    exact he.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hcard : ((unitModuli X θ c).card : ℝ) ≤ X ^ θ := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  refine (sum_le_sum fun q hq => typeI_high_bound1 ha hb hab hx (by linarith) hθ hθ' hA
    (mem_filter.mp hq).1 (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Real.rpow_add hx0 (3 / 4) θ]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ht
        (by positivity : 0 ≤ 1280000000 * (a : ℝ) ^ 3 * (b : ℝ) ^ 3 * Real.log X ^ 4 *
          X ^ (1 - typeIGain θ))).trans_eq (by unfold C1; ring))
      ((mul_le_mul_of_nonneg_right hcard
        (by unfold excludedCost; positivity : 0 ≤ excludedCost a b X)).trans_eq
        (by unfold excludedCost C2; ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12DiagonalPrimes_aux
