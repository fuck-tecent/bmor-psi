import Conjectures.Goldbach.Ogp12SmallPrimes.Harmonics
import Conjectures.Goldbach.Ogp12SmallPrimes.Modes

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (residual tau shiftedCenter oscillation character_indicator harmonic_majorant divisorWeight leading)
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares (saw)
open Gaussian (typeICode typeICode_eq crtPoint crtPoint_iff crtPoint_shift residue_saw
  twistRoot interval_residue_bound diskCost invLogStep invLogStep_nonneg invLogStep_sum
  inv_log_telescope inv_log_two_le_two leading_bound weight_bound weight_telescope logStep logStep_nonneg)
noncomputable section

variable {β color : ℕ}

def arcTop (β j n : ℕ) : ℤ := Nat.sqrt ((j - n ^ 2) / β)

def arcBot (β : ℕ) (j n : ℕ) : ℤ := if n ^ 2 ≤ j then -arcTop β j n - 1 else 0

lemma arc_order (j n : ℕ) : arcBot β j n ≤ arcTop β j n := by
  unfold arcBot arcTop; split <;> omega

lemma arc_iff [NeZero β] (j n : ℕ) (m : ℤ) : m ∈ Ioc (arcBot β j n) (arcTop β j n) ↔ value β (n, m) ≤ j := by
  rw [mem_Ioc, value_eq]
  change _ ↔ n ^ 2 + β * m.natAbs ^ 2 ≤ j
  by_cases h : n ^ 2 ≤ j
  · rw [arcBot, ite_eq_left h, ← Nat.le_sub_iff_add_le' h, mul_comm β, ← Nat.le_div_iff_mul_le (NeZero.pos β), arcTop, ← Nat.le_sqrt']
    omega
  · simp [arcBot, arcTop, h, Nat.sub_eq_zero_of_le (le_of_not_ge h)]; omega

lemma arc_bounds {j Y : ℕ} (hy : 0 < Y) (hj : j.sqrt ≤ Y) (n : ℕ) :
    |(arcBot β j n : ℝ)| ≤ 2 * Y ∧ |(arcTop β j n : ℝ)| ≤ 2 * Y := by
  have hu := (Nat.sqrt_le_sqrt ((Nat.div_le_self _ β).trans (Nat.sub_le j (n ^ 2)))).trans hj
  unfold arcBot arcTop
  split <;> rw [abs_le, abs_le] <;> exact_mod_cast (by omega)

def modRow (β : ℕ) (j q n v : ℕ) := (Ioc (arcBot β j n) (arcTop β j n)).filter fun m => Int.ModEq q m v

def fullDisk (β : ℕ) (P : Finset ℕ) (j q c : ℕ) := (box β (j : ℝ) q c).filter fun z => z.1 ∈ P

lemma disk_mem [NeZero β] {P : Finset ℕ} {j q c n : ℕ} {m : ℤ} :
    (n, m) ∈ fullDisk β P j q c ↔ n ∈ P ∧ 1 ≤ n ∧ value β (n, m) ≤ j ∧ Nat.ModEq q (value β (n, m)) c := by
  rw [fullDisk, mem_filter, mem_box (NeZero.pos β), Nat.floor_natCast, and_comm]; rfl

theorem disk_rows [NeZero β] {P : Finset ℕ} {q : ℕ} (hq : 0 < q) (hp : ∀ n ∈ P, q ≤ n ∧ n.Coprime q)
    (j c : ℕ) (f : ℕ × ℤ → ℝ) :
    ∑ z ∈ fullDisk β P j q c, f z =
      ∑ n ∈ P, ∑ v ∈ conicSection β q c n, ∑ m ∈ modRow β j q n v, f (n, m) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to (fun z hz => (mem_filter.mp hz).2 :
    ∀ z ∈ fullDisk β P j q c, z.1 ∈ P)]
  refine sum_congr rfl fun n hn => ?_
  let S := (fullDisk β P j q c).filter fun z => z.1 = n
  let V := fun z : ℕ × ℤ => (z.2 : ZMod q).val
  have hm : ∀ z ∈ S, V z ∈ conicSection β q c n := by
    rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    change r = n at he; subst r
    have hv := ZMod.val_lt (m : ZMod q)
    refine mem_filter.mpr ⟨mem_range.mpr hv, (hp n hn).1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), mem_range.mpr hv⟩,
      (Nat.mod_modEq n q).gcd_eq.trans (hp n hn).2, ?_⟩⟩
    exact (typeICode_value (q := q) β (n, m)).trans (disk_mem.mp hz).2.2.2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv, _, hc⟩ := mem_filter.mp hv
  have hlt := mem_range.mp hv
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm, he⟩ := mem_filter.mp hm
    have her : typeICode q (n, m) = (n % q, v) := (typeICode_eq hlt).mpr ⟨rfl, he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨disk_mem.mpr ⟨hn, hq.trans_le (hp n hn).1, (arc_iff _ _ _).mp hm, ?_⟩,
      rfl⟩, congrArg Prod.snd her⟩
    unfold Nat.ModEq
    rw [← typeICode_value, her]; exact (mem_filter.mp hc).2.2
  · rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz, hr⟩ := mem_filter.mp hz
    change r = n at hr; subst r
    exact mem_filter.mpr ⟨(arc_iff _ _ _).mpr (disk_mem.mp hz).2.2.1,
      ((typeICode_eq (z := (n, m)) (r := (n % q, v)) hlt).mp (Prod.ext rfl he)).2⟩
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp (mem_filter.mp hz).1).2.symm rfl

def crtLine (β : ℕ) (j q d a n v : ℕ) :=
  (modRow β j q n v).filter fun m => residual d (q * a % d) (n, m) = 0

lemma crtLine_saw {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q) (j a n v : ℕ) :
    ((crtLine β j q d a n v).card : ℝ) - ((arcTop β j n : ℝ) - arcBot β j n) / ((q * d : ℕ) : ℝ) =
      saw (shiftedCenter q (d, a) (fun n => arcBot β j n) n v) -
      saw (shiftedCenter q (d, a) (fun n => arcTop β j n) n v) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he := residue_saw (Nat.mul_pos hq hd) (arc_order (β := β) j n) (crtPoint q d a n v)
  rw [crtPoint_shift hq hd, crtPoint_shift hq hd] at he
  simpa only [crtLine, modRow, filter_filter, crtPoint_iff hc, shiftedCenter] using he
lemma twistRoot_mod {d q : ℕ} (hd : 0 < d) (hc : d.Coprime q) {ν : ℕ} (hν : ν ∈ roots β d) :
    q * twistRoot q d ν % d = ν := by
  let : NeZero d := ⟨hd.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime q d).mpr hc.symm
  have he : (q * twistRoot q d ν : ℕ) ≡ ν [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, twistRoot, ZMod.natCast_zmod_val,
      ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  exact Eq.trans he (Nat.mod_eq_of_lt ((root_iff _ _).mp hν).1)

def twistPairs (β : ℕ) (q : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D.sigma (roots β)).image fun z => (z.1, twistRoot q z.1 z.2)

lemma twistPairs_sum {q : ℕ} {D : Finset ℕ} (hd : ∀ d ∈ D, 0 < d ∧ d.Coprime q) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ twistPairs β q D, f p = ∑ d ∈ D, ∑ ν ∈ roots β d, f (d, twistRoot q d ν) := by
  unfold twistPairs
  rw [sum_image, sum_sigma]
  rintro ⟨d, a⟩ ha ⟨e, b⟩ hb he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain ⟨hd', ha⟩ := mem_sigma.mp ha
  obtain ⟨h0, hc⟩ := hd d hd'
  have h := twistRoot_mod h0 hc ha
  rw [he, twistRoot_mod h0 hc (mem_sigma.mp hb).2] at h
  change b = a at h; rw [h]

lemma twistPairs_mem {q N : ℕ} {D : Finset ℕ} (hd : ∀ d ∈ D, d ∈ Icc 1 N ∧ d.Coprime q) (hcolor : ∀ d ∈ D, d % β = color) :
    ∀ p ∈ twistPairs β q D, p.1 ∈ Icc 1 N ∧ p.2 < p.1 ∧ p.1 ∣ β * (q * p.2) ^ 2 + 1 ∧ p.1 % β = color := by
  intro p hp
  obtain ⟨⟨d, a⟩, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨hd', ha⟩ := mem_sigma.mp hz
  obtain ⟨hn, hc⟩ := hd d hd'
  have h0 := (mem_Icc.mp hn).1
  let : NeZero d := ⟨by omega⟩
  refine ⟨hn, ZMod.val_lt _, ?_, hcolor d hd'⟩
  change d ∣ β * (q * twistRoot q d a) ^ 2 + 1
  have hh : Nat.ModEq d (q * twistRoot q d a) a := (twistRoot_mod h0 hc ha).trans
    (Nat.mod_eq_of_lt ((root_iff _ _).mp ha).1).symm
  apply ((((hh.pow 2).mul_left β).add_right 1).dvd_iff dvd_rfl).mpr
  simpa [form, add_comm] using Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp ha).2

def endpointError (β : ℕ) (j q c : ℕ) (P : Finset ℕ) := rowFunctional β q c P fun n v =>
  ((arcTop β j n : ℝ) - arcBot β j n) / q - (modRow β j q n v).card

def diskMode (β : ℕ) (P : Finset ℕ) (j q c d : ℕ) := ∑ z ∈ fullDisk β P j q c, Real.log z.1 * modes β d z

lemma diskRoot_mode [NeZero β] {P : Finset ℕ} {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, q ≤ n ∧ n.Coprime q) (j c : ℕ) {ν : ℕ} (hν : ν ∈ roots β d) [NeZero d] :
    (∑ z ∈ fullDisk β P j q c, Real.log z.1 * oscillation (residual d ν z)) =
      sawRow β q c P (d, twistRoot q d ν) (fun n => arcBot β j n) -
      sawRow β q c P (d, twistRoot q d ν) (fun n => arcTop β j n) + endpointError β j q c P / d := by
  rw [disk_rows hq hp]
  unfold sawRow endpointError rowFunctional
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun v hv => ?_
  have he : (∑ m ∈ modRow β j q n v, oscillation (residual d ν (n, m))) =
      ((crtLine β j q d (twistRoot q d ν) n v).card : ℝ) - (modRow β j q n v).card / (d : ℝ) := by
    rw [crtLine, twistRoot_mod hd hc hν, ← sum_boole]
    simp_rw [character_indicator]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]; ring
  rw [← mul_sum, he, ← mul_sub, ← crtLine_saw hq hd hc, Nat.cast_mul]
  ring

lemma diskMode_bound [NeZero β] {P : Finset ℕ} {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, q ≤ n ∧ n.Coprime q) (j c : ℕ) :
    |diskMode β P j q c d| ≤ (∑ ν ∈ roots β d, rowError β q c P (fun n => arcBot β j n)
      (fun n => arcTop β j n) (d, twistRoot q d ν)) + 2 * (tau d / d) * |endpointError β j q c P| := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [diskMode]
  simp only [modes, dite_eq_right hd.ne', mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (ν : ℕ) (hν : ν ∈ roots β d) := (diskRoot_mode hq hd hc hp j c hν)
  refine le_trans (b := ∑ ν ∈ roots β d, (rowError β q c P (fun n => arcBot β j n)
    (fun n => arcTop β j n) (d, twistRoot q d ν) + |endpointError β j q c P / d|)) ?_ ?_
  · refine sum_le_sum fun ν hν => ?_
    rw [hh ν hν]; exact abs_add_le _ _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, abs_div, Nat.abs_cast]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (roots_divisor_bound β hd)
    (by positivity : 0 ≤ |endpointError β j q c P| / d)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem fullDisk_bound [NeZero β] {P : Finset ℕ} {q c D Y j : ℕ} (hq : 0 < q) (hD : 0 < D) (hj : j.sqrt ≤ Y)
    {R : Finset ℕ} (hr : ∀ d ∈ R, d ∈ Icc 1 D ∧ d.Coprime q)
    (hcolor : ∀ d ∈ R, d % β = color)
    (hy : q ≤ Y) (hc : c.Coprime q) {A L : ℝ} (ha : 1 ≤ A) (hl : 0 ≤ L)
    (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hcop : ∀ n ∈ P, q ≤ n ∧ n.Coprime q) (hlog : ∀ n ∈ P, |Real.log n| ≤ L) :
    ∑ d ∈ R, |diskMode β P j q c d| ≤ diskCost q D Y A L := by
  have hd (d : ℕ) (hd : d ∈ R) := (mem_Icc.mp (hr d hd).1).1
  have hpc (n : ℕ) (hn : n ∈ P) := And.intro (hcop n hn).1 (hcop n hn).2
  have he : |endpointError β j q c P| ≤ 2 * Y * tau q * L := by
    refine rowFunctional_bound hq hy hc (fun n hn => (hp n hn).2.2) hl hlog ?_
    intro n _ v _
    rw [abs_sub_comm]; exact interval_residue_bound hq _ _ _ (arc_order (β := β) j n)
  have ht : ∑ d ∈ R, tau d / d ≤ (1 + Real.log D) ^ 2 := by
    have hsub : R ⊆ Icc 1 D := fun d hd => (hr d hd).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    simpa using harmonic_majorant hD 1
  refine (sum_le_sum (fun d h => diskMode_bound (β := β) hq (hd d h) (hr d h).2 hpc j c)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← twistPairs_sum (β := β) (q := q)
    (fun d h => ⟨hd d h, (hr d h).2⟩) (rowError β q c P (fun n => arcBot β j n) (fun n => arcTop β j n))]
  exact add_le_add (rowError_total hq hD (twistPairs_mem hr hcolor) hy hc ha hl hpow hp hlog
    (fun n _ => (arc_bounds (β := β) (hq.trans_le hy) hj n).1) (fun n _ => (arc_bounds (β := β) (hq.trans_le hy) hj n).2))
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) he (abs_nonneg _) (by positivity))

def diskTerm1 (β : ℕ) (U V d : ℕ) (z : ℕ × ℤ) : ℝ :=
  divisorWeight U V (value β z) d * modes β d z

def diskMode1 (β : ℕ) (P : Finset ℕ) (j q c d : ℕ) : ℝ :=
  ∑ z ∈ fullDisk β P j q c, modes β d z

lemma fullDisk_filter_le (P : Finset ℕ) (k j q c : ℕ) :
    (fullDisk β P j q c).filter (fun z => z.1 ≤ k) = fullDisk β (P.filter (fun n => n ≤ k)) j q c := by
  ext z
  simp only [fullDisk, mem_filter]
  tauto

lemma diskMode1_expand {P : Finset ℕ} {Y : ℕ} (hP : ∀ n ∈ P, 2 ≤ n ∧ n ≤ Y) (j q c d : ℕ) :
    diskMode1 β P j q c d = (1 / Real.log Y) * diskMode β P j q c d +
      ∑ k ∈ Ico 2 Y, invLogStep k * diskMode β (P.filter (fun n => n ≤ k)) j q c d := by
  have hterm (z : ℕ × ℤ) (hz : z ∈ fullDisk β P j q c) :
      modes β d z = (1 / Real.log Y) * (Real.log z.1 * modes β d z) +
        ∑ k ∈ Ico 2 Y, if z.1 ≤ k then invLogStep k * (Real.log z.1 * modes β d z) else 0 := by
    obtain ⟨hn2, hnY⟩ := hP z.1 (mem_filter.mp hz).2
    have hl : Real.log z.1 ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < z.1 by omega))).ne'
    have htel := inv_log_telescope hn2 hnY
    have hmul := congrArg (fun x => x * (Real.log z.1 * modes β d z)) htel
    have hlhs : 1 / Real.log z.1 * (Real.log z.1 * modes β d z) = modes β d z := by
      field_simp
    rw [hlhs, add_mul, sum_mul] at hmul
    refine hmul.trans (congrArg ((1 / Real.log Y) * (Real.log z.1 * modes β d z) + ·) ?_)
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · simp
  rw [diskMode1, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_comm (t := Ico 2 Y)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, fullDisk_filter_le, ← mul_sum]; rfl

set_option maxHeartbeats 600000 in
theorem fullDisk_bound1 [NeZero β] {P : Finset ℕ} {q c D Y j : ℕ} (hq : 0 < q) (hD : 0 < D) (hY2 : 2 ≤ Y)
    (hj : j.sqrt ≤ Y) {R : Finset ℕ} (hr : ∀ d ∈ R, d ∈ Icc 1 D ∧ d.Coprime q)
    (hcolor : ∀ d ∈ R, d % β = color)
    (hy : q ≤ Y) (hc : c.Coprime q) {A L : ℝ} (ha : 1 ≤ A) (hl : 0 ≤ L)
    (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hcop : ∀ n ∈ P, q ≤ n ∧ n.Coprime q) (hlog : ∀ n ∈ P, |Real.log n| ≤ L) :
    ∑ d ∈ R, |diskMode1 β P j q c d| ≤ 2 * diskCost q D Y A L := by
  have hP2 : ∀ n ∈ P, 2 ≤ n ∧ n ≤ Y := fun n hn => ⟨(hp n hn).1.two_le, (hp n hn).2.2⟩
  have hYpos : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hmain : ∑ d ∈ R, |diskMode β P j q c d| ≤ diskCost q D Y A L :=
    fullDisk_bound (β := β) hq hD hj hr hcolor hy hc ha hl hpow hp hcop hlog
  have hsub (k : ℕ) : ∑ d ∈ R, |diskMode β (P.filter (fun n => n ≤ k)) j q c d| ≤ diskCost q D Y A L :=
    fullDisk_bound (β := β) hq hD hj hr hcolor hy hc ha hl hpow
      (fun n hn => hp n (mem_filter.mp hn).1)
      (fun n hn => hcop n (mem_filter.mp hn).1)
      (fun n hn => hlog n (mem_filter.mp hn).1)
  have hcost : 0 ≤ diskCost q D Y A L := (sum_nonneg fun _ _ => abs_nonneg _).trans hmain
  calc
    _ ≤ ∑ d ∈ R, ((1 / Real.log Y) * |diskMode β P j q c d| +
          ∑ k ∈ Ico 2 Y, invLogStep k * |diskMode β (P.filter (fun n => n ≤ k)) j q c d|) := by
      refine sum_le_sum fun d _ => ?_
      rw [diskMode1_expand hP2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (invLogStep_nonneg (mem_Ico.mp hk).1)]
    _ = (1 / Real.log Y) * (∑ d ∈ R, |diskMode β P j q c d|) +
          ∑ k ∈ Ico 2 Y, invLogStep k * (∑ d ∈ R, |diskMode β (P.filter (fun n => n ≤ k)) j q c d|) := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (t := Ico 2 Y)]
      congr 1
      refine sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ (1 / Real.log Y) * diskCost q D Y A L +
          ∑ k ∈ Ico 2 Y, invLogStep k * diskCost q D Y A L := by
      refine add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) ?_
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hsub k) (invLogStep_nonneg (mem_Ico.mp hk).1)
    _ = (1 / Real.log Y + ∑ k ∈ Ico 2 Y, invLogStep k) * diskCost q D Y A L := by
      rw [← sum_mul, ← add_mul]
    _ = (1 / Real.log 2) * diskCost q D Y A L := by
      rw [invLogStep_sum hY2]; push_cast; ring
    _ ≤ 2 * diskCost q D Y A L := mul_le_mul_of_nonneg_right inv_log_two_le_two hcost

lemma disk_filter [NeZero β] {j N : ℕ} (hj : j ≤ N) (P : Finset ℕ) (q c : ℕ) :
    (fullDisk β P N q c).filter (fun z => value β z ≤ j) = fullDisk β P j q c := by
  ext z
  simp only [fullDisk, mem_filter, mem_box (NeZero.pos β), Nat.floor_natCast]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2, h.1.1.2.2⟩, h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.1.2.1.trans hj, h.1.2.2⟩, h.2⟩, h.1.2.1⟩⟩

lemma diskTerm1_expand [NeZero β] (U V d N q c : ℕ) (P : Finset ℕ) :
    (∑ z ∈ fullDisk β P N q c, diskTerm1 β U V d z) = divisorWeight U V N d * diskMode1 β P N q c d -
      ∑ j ∈ Ico 1 N, leading V d * logStep j * diskMode1 β P j q c d := by
  have he (z : ℕ × ℤ) (hz : z ∈ fullDisk β P N q c) : diskTerm1 β U V d z =
      divisorWeight U V N d * modes β d z - ∑ j ∈ Ico 1 N,
        if value β z ≤ j then leading V d * logStep j * modes β d z else 0 := by
    have hn := box_value (NeZero.pos β) (mem_filter.mp hz).1
    rw [Nat.floor_natCast, mem_Icc] at hn
    rw [diskTerm1, weight_telescope U V d hn.1 hn.2, ← sum_filter, ← sum_filter, ← sum_mul]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_comm (t := Ico _ _)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, disk_filter (mem_Ico.mp hj).2.le, ← mul_sum]; rfl

theorem weighted_disk1 [NeZero β] {P : Finset ℕ} {U V N q c : ℕ} {D : Finset ℕ} {L B : ℝ} (hN : 1 ≤ N)
    (hlog : Real.log N ≤ L) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ Real.log d ≤ L)
    (h : ∀ j ≤ N, ∑ d ∈ D, |diskMode1 β P j q c d| ≤ B) :
    |∑ d ∈ D, ∑ z ∈ fullDisk β P N q c, diskTerm1 β U V d z| ≤ 4 * L * B := by
  simp_rw [diskTerm1_expand]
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
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsum hb))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj' := logStep_nonneg (mem_Ico.mp hj).1
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h j (mem_Ico.mp hj).2.le) hj'))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hj']
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hj' (leading_bound V d)) (abs_nonneg _)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
