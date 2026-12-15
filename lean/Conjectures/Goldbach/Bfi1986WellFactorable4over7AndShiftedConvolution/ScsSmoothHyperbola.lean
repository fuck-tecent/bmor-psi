import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothBox

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Smooth-`q'` Dyadic Hyperbola Reduction (`ScsSmoothHyperbola`).

Exports `scsRedDisc2`, `scsSmoothSum2_single_d_eq`, `scsSmoothDiscU`,
`scs_smooth_shell_to_boxes`, and master `scs_smooth_hyperbola_reduction`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

/-! ### 3. `(g, j)` Reduction of `scsSmoothSum2`, Smoothing, & Full Dyadic Box Reduction -/

/-- Weighted reduced discrepancy for `scsSmoothSum2`. -/
def scsRedDisc2 (x : ℝ) (g q' h₁ j : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 ⌊x / ((g * j : ℕ) : ℝ)⌋₊,
    scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) *
      ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) -
       (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))

/-- Exact `(g, j)` identity for a single `d ≥ 1` term of `scsSmoothSum2`. -/
theorem scsSmoothSum2_single_d_eq {x : ℝ} (hx : 0 ≤ x) {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) :
    let g := Nat.gcd h d
    let q' := d / g
    let h₁ := h / g
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
        ((if d ∣ n + h then (1 : ℝ) else 0) -
         (if Nat.gcd n d = g then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
    ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j),
      scsShiftCoeff g j * scsRedDisc2 x g q' h₁ j := by
  intro g q' h₁
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left d hh
  have hgd : g ∣ d := Nat.gcd_dvd_right h d
  have hgh : g ∣ h := Nat.gcd_dvd_left h d
  have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hd hgd) hg1
  have hcop_hq : h₁.Coprime q' := Nat.coprime_div_gcd_div_gcd hg1
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hdg : (d : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgd).symm
  have hratio : ∀ (j u : ℕ), 2 * ((g * (j * u) : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x) =
      2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x) := fun j u => by
    rw [hdg]; push_cast
    by_cases hsq : Real.sqrt x = 0
    · simp [hsq]
    · field_simp [hg_pos.ne', hsq]
  -- Split into AP and MT sums, reindex `n = g * m`, apply `scsTau3_mul_eq_conv`, reindex `m = j * u`!
  have hsplit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
          ((if d ∣ n + h then (1 : ℝ) else 0) -
           (if Nat.gcd n d = g then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h),
        scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) -
      (1 / ((Nat.totient q' : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g),
          scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) := by
    have h1 : ∀ n, scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
        ((if d ∣ n + h then (1 : ℝ) else 0) - (if Nat.gcd n d = g then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
        (if d ∣ n + h then scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) else 0) -
        (1 / ((Nat.totient q' : ℕ) : ℝ)) * (if Nat.gcd n d = g then scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) else 0) :=
      fun n => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun n _ => h1 n, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  -- Helper: `(g, j)` expansion for any weighted sum `∑_{m ∈ S} τ₃(g * m) * w(m)`!
  have hap_eq : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h),
        scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) =
      ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j), scsShiftCoeff g j *
        ∑ u ∈ (Finset.Icc 1 ⌊x / ((g * j : ℕ) : ℝ)⌋₊).filter (fun u => q' ∣ j * u + h₁),
          scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) := by
    have h1 : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h),
          scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) =
        ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => q' ∣ m + h₁),
          scsTau3 (g * m) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x)) := by
      refine Finset.sum_bij (fun n _ => n / g) (fun n hn => ?_) (fun n₁ h₁' n₂ h₂' heq => ?_) (fun m hm => ?_) (fun n hn => ?_)
      · obtain ⟨hnI, hdnh⟩ := Finset.mem_filter.mp hn
        have hgn : g ∣ n := (Nat.dvd_add_left hgh).mp (hgd.trans hdnh)
        have hq'm : q' ∣ n / g + h₁ := by
          obtain ⟨k, hk⟩ := hdnh; refine ⟨k, Nat.eq_of_mul_eq_mul_left hg1 ?_⟩
          calc g * (n / g + h₁) = g * (n / g) + g * h₁ := by ring
            _ = n + h := by rw [Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hgh]
            _ = (g * q') * k := by rw [Nat.mul_div_cancel' hgd, hk]
            _ = g * (q' * k) := by ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hgn) hg1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, hq'm⟩
      · have hg1' : g ∣ n₁ := (Nat.dvd_add_left hgh).mp (hgd.trans (Finset.mem_filter.mp h₁').2)
        have hg2' : g ∣ n₂ := (Nat.dvd_add_left hgh).mp (hgd.trans (Finset.mem_filter.mp h₂').2)
        rw [← Nat.mul_div_cancel' hg1', ← Nat.mul_div_cancel' hg2', heq]
      · obtain ⟨hmI, hq'm⟩ := Finset.mem_filter.mp hm
        obtain ⟨k, hk⟩ := hq'm
        refine ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (Finset.mem_Icc.mp hmI).1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp (Finset.mem_Icc.mp hmI).2⟩,
          ⟨k, by calc g * m + h = g * (m + h₁) := by rw [← Nat.mul_div_cancel' hgh]; ring
            _ = g * (q' * k) := by rw [hk]
            _ = d * k := by rw [← mul_assoc, Nat.mul_div_cancel' hgd]⟩⟩, Nat.mul_div_cancel_left m hg1⟩
      · have hgn : g ∣ n := (Nat.dvd_add_left hgh).mp (hgd.trans (Finset.mem_filter.mp hn).2)
        rw [Nat.mul_div_cancel' hgn]
    rw [h1]
    have hconv : (∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => q' ∣ m + h₁),
          scsTau3 (g * m) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x))) =
        ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => q' ∣ m + h₁),
          ∑ j ∈ (scsRadSq g).divisors, if j ∣ m then
            scsShiftCoeff g j * (scsTau3 (m / j) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x)))
          else 0 := Finset.sum_congr rfl fun m hm => by
      rw [scsTau3_mul_eq_conv hg1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hconv, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
      have hnc : ¬ q'.Coprime j := fun hc => hnot (Finset.mem_filter.mpr ⟨hj, hc⟩)
      refine Finset.sum_eq_zero fun m hm => by
        rw [ite_eq_right]; intro hjm; apply hnc; rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd q' j ∣ h₁ := (Nat.dvd_add_right ((Nat.gcd_dvd_right q' j).trans hjm)).mp
          ((Nat.gcd_dvd_left q' j).trans (Finset.mem_filter.mp hm).2)
        have hd2 : Nat.gcd q' j ∣ Nat.gcd h₁ q' := Nat.dvd_gcd hd1 (Nat.gcd_dvd_left q' j)
        rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1
    rw [← Finset.sum_filter, ← Finset.mul_sum, floor_div_nat_eq_div hx (Nat.mul_pos hg1 hj1)]
    congr 1
    refine Finset.sum_bij (fun m _ => m / j) (fun m hm => ?_) (fun m₁ h₁' m₂ h₂' heq => ?_) (fun u hu => ?_) (fun m hm => ?_)
    · obtain ⟨hm1, hjm⟩ := Finset.mem_filter.mp hm; obtain ⟨hmI, hq'm⟩ := Finset.mem_filter.mp hm1
      rw [← Nat.div_div_eq_div_mul]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hjm) hj1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, by rwa [Nat.mul_div_cancel' hjm]⟩
    · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁').2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂').2, heq]
    · obtain ⟨huI, hq'u⟩ := Finset.mem_filter.mp hu
      rw [← Nat.div_div_eq_div_mul] at huI
      exact ⟨j * u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 (Finset.mem_Icc.mp huI).1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp (Finset.mem_Icc.mp huI).2⟩, hq'u⟩, dvd_mul_right j u⟩,
        Nat.mul_div_cancel_left u hj1⟩
    · have hjm := (Finset.mem_filter.mp hm).2
      rw [← hratio j (m / j), Nat.mul_div_cancel' hjm]
  have hmt_eq : (1 / ((Nat.totient q' : ℕ) : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g),
        scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) =
      ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j), scsShiftCoeff g j *
        ((1 / ((Nat.totient q' : ℕ) : ℝ)) *
          ∑ u ∈ (Finset.Icc 1 ⌊x / ((g * j : ℕ) : ℝ)⌋₊).filter (fun u => u.Coprime q'),
            scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x))) := by
    have h1 : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g),
          scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) =
        ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => m.Coprime q'),
          scsTau3 (g * m) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x)) := by
      refine Finset.sum_bij (fun n _ => n / g) (fun n hn => ?_) (fun n₁ h₁' n₂ h₂' heq => ?_) (fun m hm => ?_) (fun n hn => ?_)
      · obtain ⟨hnI, hng⟩ := Finset.mem_filter.mp hn
        have hgn : g ∣ n := hng ▸ Nat.gcd_dvd_left n d
        have hcop : (n / g).Coprime q' := by have := Nat.coprime_div_gcd_div_gcd (m := n) (n := d) (hng.symm ▸ hg1); rwa [hng] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hgn) hg1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, hcop⟩
      · have hg1' : g ∣ n₁ := (Finset.mem_filter.mp h₁').2 ▸ Nat.gcd_dvd_left n₁ d
        have hg2' : g ∣ n₂ := (Finset.mem_filter.mp h₂').2 ▸ Nat.gcd_dvd_left n₂ d
        rw [← Nat.mul_div_cancel' hg1', ← Nat.mul_div_cancel' hg2', heq]
      · obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm
        exact ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (Finset.mem_Icc.mp hmI).1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp (Finset.mem_Icc.mp hmI).2⟩,
          by rw [← Nat.mul_div_cancel' hgd, Nat.gcd_mul_left, hmcop.gcd_eq_one, mul_one]⟩, Nat.mul_div_cancel_left m hg1⟩
      · have hgn : g ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n d
        rw [Nat.mul_div_cancel' hgn]
    rw [h1]
    have hconv : (∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => m.Coprime q'),
          scsTau3 (g * m) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x))) =
        ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / g)).filter (fun m => m.Coprime q'),
          ∑ j ∈ (scsRadSq g).divisors, if j ∣ m then
            scsShiftCoeff g j * (scsTau3 (m / j) * scsDyadStep (2 * ((g * m : ℕ) : ℝ) / ((d : ℝ) * Real.sqrt x)))
          else 0 := Finset.sum_congr rfl fun m hm => by
      rw [scsTau3_mul_eq_conv hg1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hconv, Finset.sum_comm, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
      have hnc : ¬ q'.Coprime j := fun hc => hnot (Finset.mem_filter.mpr ⟨hj, hc⟩)
      rw [Finset.sum_eq_zero, mul_zero]; intro m hm; rw [ite_eq_right]; intro hjm
      exact hnc ((Finset.mem_filter.mp hm).2.symm.coprime_dvd_right hjm)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1
    have hcop_qj : q'.Coprime j := (Finset.mem_filter.mp hj).2
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc, mul_comm (1 / _), mul_assoc,
      floor_div_nat_eq_div hx (Nat.mul_pos hg1 hj1)]
    congr 2
    refine Finset.sum_bij (fun m _ => m / j) (fun m hm => ?_) (fun m₁ h₁' m₂ h₂' heq => ?_) (fun u hu => ?_) (fun m hm => ?_)
    · obtain ⟨hm1, hjm⟩ := Finset.mem_filter.mp hm; obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm1
      rw [← Nat.div_div_eq_div_mul]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hjm) hj1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, hmcop.coprime_dvd_left (Nat.div_dvd_of_dvd hjm)⟩
    · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁').2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂').2, heq]
    · obtain ⟨huI, hucop⟩ := Finset.mem_filter.mp hu
      rw [← Nat.div_div_eq_div_mul] at huI
      exact ⟨j * u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 (Finset.mem_Icc.mp huI).1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp (Finset.mem_Icc.mp huI).2⟩,
        hcop_qj.symm.mul_left hucop⟩, dvd_mul_right j u⟩, Nat.mul_div_cancel_left u hj1⟩
    · have hjm := (Finset.mem_filter.mp hm).2
      rw [← hratio j (m / j), Nat.mul_div_cancel' hjm]
  rw [hsplit, hap_eq, hmt_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]; congr 1
  unfold scsRedDisc2
  have hrew : ∀ u, scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) *
      ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) - (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
      (if q' ∣ j * u + h₁ then scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 0) -
      (1 / ((Nat.totient q' : ℕ) : ℝ)) * (if u.Coprime q' then scsTau3 u * scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 0) :=
    fun u => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun u _ => hrew u, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]

/-- Unified smooth-`u` discrepancy for BOTH `isSum2 = false` and `isSum2 = true`. -/
def scsSmoothDiscU (x : ℝ) (isSum2 : Bool) (h₁ j : ℕ) (Z₀ P : ℝ) (q' : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊,
    scsTau3 u * scsCutP P ((u : ℝ) / Z₀) *
      (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
      ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) -
       (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))

/-- Exact triple dyadic decomposition of a single smooth `q'`-shell into `scsSmoothBoxErrRaw`. -/
theorem scs_smooth_shell_to_boxes {x Z₀ P Q₀ : ℝ} {h₁ j Kz : ℕ} {isSum2 : Bool} {W_q : ℝ → ℝ}
    (hZ₀ : 1 ≤ Z₀) (hP : 1 ≤ P) (_hQ₀ : 1 ≤ Q₀) (hKz : ⌊Z₀⌋₊ ≤ 2 ^ Kz)
    (_hWq_supp : ∀ t, 2 ≤ t → W_q t = 0) :
    (∑ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
      W_q ((q' : ℝ) / Q₀) * scsSmoothDiscU x isSum2 h₁ j Z₀ P q') =
    ∑ ka ∈ Finset.range (Kz + 1), ∑ kb ∈ Finset.range (Kz + 1), ∑ kc ∈ Finset.range (Kz + 1),
      scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P ((2 : ℝ) ^ ka) ((2 : ℝ) ^ kb) ((2 : ℝ) ^ kc) Q₀ W_q := by
  have hinner : ∀ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
      scsSmoothDiscU x isSum2 h₁ j Z₀ P q' =
      ∑ ka ∈ Finset.range (Kz + 1), ∑ kb ∈ Finset.range (Kz + 1), ∑ kc ∈ Finset.range (Kz + 1),
        ∑ a ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ka⌋₊).filter (fun a => a.Coprime q'),
          scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ka) *
            ∑ b ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ kb⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ kc⌋₊,
              scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ kb) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ kc) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := fun q' hq' => by
    have hcop_hq : q'.Coprime h₁ := (Finset.mem_filter.mp hq').2.1
    set N := 2 ^ Kz
    have hZ_le_N : ⌊Z₀⌋₊ ≤ N := hKz
    -- Step 1: Expand `scsTau3 u` into `(a, b, c) ∈ [1, N]^3`!
    let term (u : ℕ) : ℝ :=
      scsCutP P ((u : ℝ) / Z₀) *
        (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
        ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) -
         (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))
    have hterm_zero : ∀ u : ℕ, ⌊Z₀⌋₊ < u → term u = 0 := fun u hu => by
      dsimp only [term]
      have h1 : Z₀ < (u : ℝ) := (Nat.lt_floor_add_one Z₀).trans_le (by exact_mod_cast hu)
      rw [scsCutP_zero_of_one_le (by linarith) ((one_le_div (by linarith)).mpr h1.le), zero_mul, zero_mul]
    have hexp_abc : scsSmoothDiscU x isSum2 h₁ j Z₀ P q' =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N, term (a * b * c) := by
      unfold scsSmoothDiscU
      have h1 : (∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊, scsTau3 u * scsCutP P ((u : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
            ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) - (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
          ∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊,
            ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N,
              if a * b * c = u then term (a * b * c) else 0 := Finset.sum_congr rfl fun u hu => by
        have hu1 := (Finset.mem_Icc.mp hu).1; have huN : u ≤ N := (Finset.mem_Icc.mp hu).2.trans hZ_le_N
        have hmul_eq : scsTau3 u * scsCutP P ((u : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
            ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) - (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
            scsTau3 u * term u := by dsimp only [term]; ring
        rw [hmul_eq, scsTau3_eq_sum_triples u hu1, Finset.sum_mul]
        have hext_s : ∀ (f : ℕ → ℝ), (∀ k, u < k → f k = 0) →
            (∑ k ∈ Finset.Icc 1 u, f k) = ∑ k ∈ Finset.Icc 1 N, f k := fun f hf =>
          Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans huN⟩)
            fun k hk hnot => hf k (by have := Finset.mem_Icc.mp hk; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩))
        rw [hext_s _ (fun a ha => by
          rw [Finset.sum_eq_zero, zero_mul]; intro b hb; refine Finset.sum_eq_zero fun c hc => ?_
          have hb1 := (Finset.mem_Icc.mp hb).1; have hc1 := (Finset.mem_Icc.mp hc).1
          rw [ite_eq_right]; intro heq; nlinarith [Nat.mul_pos hb1 hc1])]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_mul, hext_s _ (fun b hb => by
          rw [Finset.sum_eq_zero, zero_mul]; intro c hc
          have ha1 := (Finset.mem_Icc.mp ha).1; have hc1 := (Finset.mem_Icc.mp hc).1
          rw [ite_eq_right]; intro heq; nlinarith [Nat.mul_pos ha1 hc1])]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_mul, hext_s _ (fun c hc => by
          have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
          rw [ite_eq_right, zero_mul]; intro heq; nlinarith [Nat.mul_pos ha1 hb1])]
        refine Finset.sum_congr rfl fun c _ => by split_ifs with h <;> [rw [h, one_mul]; rw [zero_mul]]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      have habc1 : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1) (Finset.mem_Icc.mp hc).1
      by_cases hle : a * b * c ≤ ⌊Z₀⌋₊
      · rw [Finset.sum_eq_single (a * b * c)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨habc1, hle⟩))
      · rw [hterm_zero _ (lt_of_not_ge hle)]
        refine Finset.sum_eq_zero fun u hu => by
          have hu_le := (Finset.mem_Icc.mp hu).2
          simp [show a * b * c ≠ u by omega]
    rw [hexp_abc]
    -- Step 2: Insert dyadic partitions `∑_{k ≤ Kz} scsDyadW0(m / 2^k) = 1` for each `m ∈ Icc 1 N`!
    have hdyad1 : ∀ m ∈ Finset.Icc 1 N, (∑ k ∈ Finset.range (Kz + 1), scsDyadW0 ((m : ℝ) / (2 : ℝ) ^ k)) = 1 := fun m hm =>
      sum_scsDyadW0_eq_one (by exact_mod_cast (Finset.mem_Icc.mp hm).1) (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
    have hinsert : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N, term (a * b * c)) =
        ∑ ka ∈ Finset.range (Kz + 1), ∑ kb ∈ Finset.range (Kz + 1), ∑ kc ∈ Finset.range (Kz + 1),
          ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N,
            scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ka) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ kb) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ kc) * term (a * b * c) := by
      have h1 : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N, ∀ c ∈ Finset.Icc 1 N,
          term (a * b * c) = ∑ ka ∈ Finset.range (Kz + 1), ∑ kb ∈ Finset.range (Kz + 1), ∑ kc ∈ Finset.range (Kz + 1),
            scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ka) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ kb) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ kc) * term (a * b * c) := by
        intro a ha b hb c hc
        simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, hdyad1 c hc, mul_one,
          ← Finset.sum_mul, hdyad1 b hb, mul_one, hdyad1 a ha, one_mul]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => h1 a ha b hb c hc]
      -- Swap `(a, b, c)` past `(ka, kb, kc)`:
      simp_rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.range (Kz + 1))]
    rw [hinsert]
    -- Step 3: For each `(ka, kb, kc)`, restrict `a, b, c` from `Icc 1 N` to `Icc 1 ⌊2 * 2^k⌋₊` and filter `a.Coprime q'`!
    refine Finset.sum_congr rfl fun ka hka => Finset.sum_congr rfl fun kb hkb => Finset.sum_congr rfl fun kc hkc => ?_
    have htrunc : ∀ (k : ℕ) (f : ℕ → ℝ), k ∈ Finset.range (Kz + 1) →
        (∀ m, ⌊2 * (2 : ℝ) ^ k⌋₊ < m → f m = 0) → (∀ m, N < m → f m = 0) →
        (∑ m ∈ Finset.Icc 1 N, f m) = ∑ m ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k⌋₊, f m := fun k f _ hf1 hf2 => by
      have hsub1 : (∑ m ∈ Finset.Icc 1 N, f m) = ∑ m ∈ Finset.Icc 1 (max N ⌊2 * (2 : ℝ) ^ k⌋₊), f m :=
        Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (le_max_left _ _)⟩)
          fun m hm hnot => hf2 m (by have := Finset.mem_Icc.mp hm; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩))
      have hsub2 : (∑ m ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k⌋₊, f m) = ∑ m ∈ Finset.Icc 1 (max N ⌊2 * (2 : ℝ) ^ k⌋₊), f m :=
        Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (le_max_right _ _)⟩)
          fun m hm hnot => hf1 m (by have := Finset.mem_Icc.mp hm; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩))
      rw [hsub1, hsub2]
    have hdyad_gt : ∀ (k m : ℕ), ⌊2 * (2 : ℝ) ^ k⌋₊ < m → scsDyadW0 ((m : ℝ) / (2 : ℝ) ^ k) = 0 := fun k m hm => by
      apply scsDyadW0_zero_of_two_le
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * (2 : ℝ) ^ k < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hm)
      linarith
    have hN_gt : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c → (N < a ∨ N < b ∨ N < c) → term (a * b * c) = 0 := fun a b c ha hb hc hor => by
      apply hterm_zero
      rcases hor with h | h | h <;> nlinarith [Nat.mul_pos ha hb, Nat.mul_pos hb hc, Nat.mul_pos ha hc]
    -- Truncate `a`, `b`, `c`:
    rw [htrunc ka _ hka (fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by rw [hdyad_gt ka a ha, zero_mul, zero_mul, zero_mul])
      (fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => by
        rw [hN_gt a b c (by omega) (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hc).1 (Or.inl ha), mul_zero])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 := (Finset.mem_Icc.mp ha).1
    by_cases hca : a.Coprime q'
    · rw [ite_eq_left_iff.mpr fun h => False.elim (h hca)]
      rw [htrunc kb _ hkb (fun b hb => Finset.sum_eq_zero fun c _ => by rw [hdyad_gt kb b hb, mul_zero, zero_mul, zero_mul])
        (fun b hb => Finset.sum_eq_zero fun c hc => by
          rw [hN_gt a b c ha1 (by omega) (Finset.mem_Icc.mp hc).1 (Or.inr (Or.inl hb)), mul_zero])]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 := (Finset.mem_Icc.mp hb).1
      rw [htrunc kc _ hkc (fun c hc => by rw [hdyad_gt kc c hc, mul_zero, zero_mul])
        (fun c hc => by rw [hN_gt a b c ha1 hb1 (by omega) (Or.inr (Or.inr hc)), mul_zero])]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      have hcop_iff : (a * b * c).Coprime q' ↔ (b * c).Coprime q' := by
        rw [mul_assoc]; exact ⟨fun h => h.coprime_dvd_left (dvd_mul_left (b * c) a), fun h => hca.mul_left h⟩
      dsimp only [term]; simp only [hcop_iff]; ring
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hca h)]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have hndvd : ¬ q' ∣ j * (a * b * c) + h₁ := by
        intro hdvd; apply hca; rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd a q' ∣ h₁ := (Nat.dvd_add_right
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q') b) c) j)).mp
          ((Nat.gcd_dvd_right a q').trans hdvd)
        have hd2 : Nat.gcd a q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right a q') hd1
        rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
      have hncop : ¬ (a * b * c).Coprime q' := fun h => hca (h.coprime_dvd_left ⟨b * c, by ring⟩)
      dsimp only [term]; simp [hndvd, hncop]
  rw [Finset.sum_congr rfl fun q' hq' => by rw [hinner q' hq']]
  simp_rw [Finset.mul_sum (s := Finset.range (Kz + 1))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ka _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kb _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kc _ => ?_
  unfold scsSmoothBoxErrRaw; rfl

set_option maxHeartbeats 2400000 in
/-- **Master Smooth-`q'` Hyperbola Reduction (`scs_smooth_hyperbola_reduction`)**:
If every structured box `p : ScsSmoothBoxParams x h` satisfies `|scsSmoothBoxErr h p| ≤ C_box * x^(8/9 + ε/2)`,
then `|∑_{n ≤ x} τ₃(n) d(n + h) - Main_Q| ≤ C_red * x^(8/9 + ε)` uniformly for `2^18 ≤ x`, `1 ≤ h ≤ x^(2/3)`! -/
theorem scs_smooth_hyperbola_reduction {ε δ : ℝ} (_hε : 0 < ε) (hδ : 0 < δ) (hδ_le : δ ≤ min (1 / 100) (ε / 20))
    {C_box : ℝ} (hCbox_pos : 0 < C_box)
    (hbox : ∀ (x : ℝ) (h : ℕ) (p : ScsSmoothBoxParams x h),
      2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      |scsSmoothBoxErr h p| ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2)) :
    ∃ C_red : ℝ, 0 < C_red ∧ ∀ (x : ℝ) (h : ℕ), 2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      let Q : ℕ := ⌊Real.sqrt x⌋₊
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
       (∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h))| ≤
        C_red * x ^ ((8 : ℝ) / 9 + ε) := by
  have hδ100 : δ ≤ 1 / 100 := hδ_le.trans (min_le_left _ _)
  have hδε : 20 * δ ≤ ε := by linarith [hδ_le.trans (min_le_right _ _)]
  obtain ⟨C_sa, hCsa_pos, hCsa⟩ := scs_smooth_avg_hyperbola hδ hδ100
  obtain ⟨C_abc, hCabc_pos, hCabc⟩ := scsSmoothBoxErrRaw_le_triv_ABC hδ hδ100
  obtain ⟨C_1d, hC1d_pos, hC1d⟩ := scsSmoothBoxErrRaw_le_1d_trivial (δ := δ) hδ
  obtain ⟨C_t, hCt_pos, hCt⟩ := scsTau3_le_rpow (δ := δ) hδ
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  obtain ⟨C_sh, hCsh_pos, hCsh⟩ := sum_abs_scsShiftCoeff_le (δ := δ) hδ
  -- Log-power bound: `(Nat.clog 2 (max 1 ⌊4 * √x⌋₊) + 1) * (Nat.clog 2 (max 1 ⌊x⌋₊) + 1)^3 ≤ C_lg * x^δ`
  -- AND `1 + log (4 * √x) ≤ C_lg * x^δ`!
  have hlog_all : ∃ C_lg : ℝ, 0 < C_lg ∧ ∀ x : ℝ, 2 ^ 18 ≤ x →
      1 + Real.log (4 * Real.sqrt x) ≤ C_lg * x ^ δ ∧
      ((Nat.clog 2 (max 1 ⌊4 * Real.sqrt x⌋₊) + 1 : ℕ) : ℝ) *
        ((Nat.clog 2 (max 1 ⌊x⌋₊) + 1 : ℕ) : ℝ) ^ 3 ≤ C_lg * x ^ δ := by
    refine ⟨(20 + 16 / δ) ^ 4, by positivity, fun x hx18 => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hlogx : Real.log x ≤ (4 / δ) * x ^ (δ / 4) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (δ / 4) by positivity)
      rw [Real.log_rpow hx_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / δ by positivity)
      have hcan : (4 / δ) * (δ / 4 * Real.log x) = Real.log x := by field_simp [hδ.ne']
      have hpos : 0 < 4 / δ := by positivity
      linarith
    have hge1 : (1 : ℝ) ≤ x ^ (δ / 4) := Real.one_le_rpow hx1 (by positivity)
    have hclog_le : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x → ((Nat.clog 2 N + 1 : ℕ) : ℝ) ≤ 4 + 2 * Real.log x := fun N hN1 hNx => by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1; linarith
      rcases eq_or_ne N 1 with rfl | hNne
      · simp only [Nat.clog_one_right, zero_add, Nat.cast_one]
        linarith [Real.log_nonneg hx1]
      · have h4 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
        have hgt : 2 ^ (Nat.clog 2 N - 1) < N := by
          by_contra hle; push Not at hle
          have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle; omega
        have h1 : (2 : ℝ) ^ (Nat.clog 2 N - 1) ≤ x :=
          (by exact_mod_cast hgt.le : (2 : ℝ) ^ (Nat.clog 2 N - 1) ≤ (N : ℝ)).trans hNx
        have h2 : ((Nat.clog 2 N - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
          rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
        have h3 : ((Nat.clog 2 N - 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by nlinarith
        have hcast : ((Nat.clog 2 N + 1 : ℕ) : ℝ) = ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 2 := by
          rw [Nat.cast_add, Nat.cast_sub h4]; push_cast; ring
        linarith
    have h4sq_le_x : 4 * Real.sqrt x ≤ x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      have h512 : (512 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
      nlinarith
    have h16eq : 16 / δ = 4 * (4 / δ) := by ring
    have hc1 : ((Nat.clog 2 (max 1 ⌊4 * Real.sqrt x⌋₊) + 1 : ℕ) : ℝ) ≤ (20 + 16 / δ) * x ^ (δ / 4) := by
      have h1 := hclog_le (max 1 ⌊4 * Real.sqrt x⌋₊) (le_max_left _ _) (by
        rcases le_total 1 ⌊4 * Real.sqrt x⌋₊ with h | h
        · rw [max_eq_right h]; exact (Nat.floor_le (by positivity)).trans h4sq_le_x
        · rw [max_eq_left h]; push_cast; linarith)
      have hpos : 0 < 4 / δ := by positivity
      calc _ ≤ 4 + 2 * ((4 / δ) * x ^ (δ / 4)) := by linarith
        _ ≤ (20 + 16 / δ) * x ^ (δ / 4) := by nlinarith [hge1, hpos, h16eq]
    have hc2 : ((Nat.clog 2 (max 1 ⌊x⌋₊) + 1 : ℕ) : ℝ) ≤ (20 + 16 / δ) * x ^ (δ / 4) := by
      have h1 := hclog_le (max 1 ⌊x⌋₊) (le_max_left _ _) (by
        have : 1 ≤ ⌊x⌋₊ := Nat.le_floor hx1
        rw [max_eq_right this]; exact Nat.floor_le hx_pos.le)
      have hpos : 0 < 4 / δ := by positivity
      calc _ ≤ 4 + 2 * ((4 / δ) * x ^ (δ / 4)) := by linarith
        _ ≤ (20 + 16 / δ) * x ^ (δ / 4) := by nlinarith [hge1, hpos, h16eq]
    have hpow4 : ((20 + 16 / δ) * x ^ (δ / 4)) ^ 4 = (20 + 16 / δ) ^ 4 * x ^ δ := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (δ / 4)) 4, ← Real.rpow_mul hx_pos.le]; congr 2; push_cast; ring
    constructor
    · have h1 : 1 + Real.log (4 * Real.sqrt x) ≤ 1 + Real.log x := by linarith [Real.log_le_log (by positivity) h4sq_le_x]
      have h2 : 1 + Real.log x ≤ (20 + 16 / δ) * x ^ (δ / 4) := by
        have hpos : 0 < 4 / δ := by positivity
        nlinarith [hlogx, hge1, hpos, h16eq]
      have h3 : (1 : ℝ) ≤ (20 + 16 / δ) * x ^ (δ / 4) := by
        have hpos : 0 < 16 / δ := by positivity
        nlinarith [hge1, hpos]
      calc 1 + Real.log (4 * Real.sqrt x) ≤ (20 + 16 / δ) * x ^ (δ / 4) := h1.trans h2
        _ ≤ ((20 + 16 / δ) * x ^ (δ / 4)) ^ 4 := le_self_pow₀ h3 (by norm_num)
        _ = (20 + 16 / δ) ^ 4 * x ^ δ := hpow4
    · calc ((Nat.clog 2 (max 1 ⌊4 * Real.sqrt x⌋₊) + 1 : ℕ) : ℝ) * ((Nat.clog 2 (max 1 ⌊x⌋₊) + 1 : ℕ) : ℝ) ^ 3
          ≤ ((20 + 16 / δ) * x ^ (δ / 4)) * ((20 + 16 / δ) * x ^ (δ / 4)) ^ 3 :=
            mul_le_mul hc1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 3) (by positivity) (by positivity)
        _ = ((20 + 16 / δ) * x ^ (δ / 4)) ^ 4 := by ring
        _ = (20 + 16 / δ) ^ 4 * x ^ δ := hpow4
  obtain ⟨C_lg, hClg_pos, hClg⟩ := hlog_all
  refine ⟨C_sa + 10 ^ 4 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1), by positivity,
    fun x h hx18 hh hhx => ?_⟩
  intro Q
  have hx_pos : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge : (512 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hh_le_x : (h : ℝ) ≤ x := hhx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
  have hh_rpow : (h : ℝ) ^ δ ≤ x ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hh_le_x hδ.le
  set P : ℝ := x ^ ((1 : ℝ) / 9)
  have hP_ge : 4 ≤ P := by
    have h2 : (4 : ℝ) = (2 ^ 18 : ℝ) ^ ((1 : ℝ) / 9) := by
      rw [show (2 ^ 18 : ℝ) = ((4 : ℝ) ^ (9 : ℕ)) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2]; exact Real.rpow_le_rpow (by norm_num) hx18 (by norm_num)
  have hP_pos : 0 < P := by linarith
  -- Helper 1: Bound `∑_{q' ≤ D_max / g} |∑_{u ∈ S} τ₃(u) * w_u * ((q' ∣ j u + h₁) - (u ⊥ q')/φ(q'))|`
  -- for ANY subset `S ⊆ Icc 1 ⌊Z₀⌋₊` and any `w_u ∈ [0, 1]` by `8 * C_t * C_d * C_lg * S.card * x^(3δ)`!
  have htriv_S : ∀ (g j D_max : ℕ) (S : Finset ℕ) (wf : ℕ → ℕ → ℝ),
      g ∈ h.divisors → 1 ≤ j → D_max ≤ ⌊4 * Real.sqrt x⌋₊ →
      S ⊆ Finset.Icc 1 ⌊x / ((g * j : ℕ) : ℝ)⌋₊ →
      (∀ q' u, 0 ≤ wf q' u ∧ wf q' u ≤ 1) →
      (∑ q' ∈ Finset.Icc 1 (D_max / g),
        |∑ u ∈ S, scsTau3 u * wf q' u *
          ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
           (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))|) ≤
      4 * C_t * C_d * (C_lg + 1) * (S.card : ℝ) * x ^ (3 * δ) := fun g j D_max S wf hg hj hD_le hS hwf => by
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hpt_q : ∀ q' ∈ Finset.Icc 1 (D_max / g),
        |∑ u ∈ S, scsTau3 u * wf q' u *
          ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
           (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
        ∑ u ∈ S, (C_t * x ^ δ) * ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) + (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := fun q' _ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      have huI := Finset.mem_Icc.mp (hS hu)
      have hu_le : (u : ℝ) ≤ x := by
        have h1 : (u : ℝ) ≤ x / ((g * j : ℕ) : ℝ) :=
          (by exact_mod_cast huI.2 : (u : ℝ) ≤ (⌊x / ((g * j : ℕ) : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        exact h1.trans (div_le_self hx_pos.le (by exact_mod_cast Nat.mul_pos hg1 hj))
      have htau : scsTau3 u ≤ C_t * x ^ δ :=
        (hCt u huI.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hu_le hδ.le) hCt_pos.le)
      rw [abs_mul, abs_mul, abs_of_nonneg (scsTau3_nonneg u), abs_of_nonneg (hwf q' u).1]
      have h1 : scsTau3 u * wf q' u ≤ C_t * x ^ δ := (mul_le_of_le_one_right (scsTau3_nonneg u) (hwf q' u).2).trans htau
      have h2 : |(if q' ∣ j * u + h / g then (1 : ℝ) else 0) - (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)| ≤
          (if q' ∣ j * u + h / g then (1 : ℝ) else 0) + (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) := by
        have ha : 0 ≤ if q' ∣ j * u + h / g then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hb : 0 ≤ if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0 := by split_ifs <;> positivity
        have hb' : (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0) ≤ 1 / ((Nat.totient q' : ℕ) : ℝ) := by
          split_ifs; exact le_rfl; positivity
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hpt_q).trans ?_
    have hrew_sum : (∑ q' ∈ Finset.Icc 1 (D_max / g), ∑ u ∈ S,
          (C_t * x ^ δ) * ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) + (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ))) =
        (C_t * x ^ δ) * ((∑ u ∈ S, ∑ q' ∈ Finset.Icc 1 (D_max / g), if q' ∣ j * u + h / g then (1 : ℝ) else 0) +
          (S.card : ℝ) * ∑ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by
      rw [Finset.sum_congr rfl fun q' _ => by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
    rw [hrew_sum]
    have hAP_u : ∀ u ∈ S, (∑ q' ∈ Finset.Icc 1 (D_max / g), if q' ∣ j * u + h / g then (1 : ℝ) else 0) ≤ 2 * C_d * x ^ δ := fun u hu => by
      have huI := Finset.mem_Icc.mp (hS hu)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hhg : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg1
      have hcard : ((Finset.Icc 1 (D_max / g)).filter (fun q' => q' ∣ j * u + h / g)).card ≤ (j * u + h / g).divisors.card :=
        Finset.card_le_card fun q' hq' => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq').2, by omega⟩
      have hval : ((j * u + h / g : ℕ) : ℝ) ≤ 2 * x := by
        have h1 : (j : ℝ) * (u : ℝ) ≤ x := by
          have hu' : (u : ℝ) ≤ x / ((g * j : ℕ) : ℝ) :=
            (by exact_mod_cast huI.2 : (u : ℝ) ≤ (⌊x / ((g * j : ℕ) : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
          have h2 : ((g * j : ℕ) : ℝ) * (u : ℝ) ≤ x := by
            have h' := (le_div_iff₀ (show (0 : ℝ) < ((g * j : ℕ) : ℝ) by positivity)).mp hu'
            linarith
          have hgj : (j : ℝ) ≤ ((g * j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left j hg1
          nlinarith [Nat.cast_nonneg (α := ℝ) u]
        have h2 : ((h / g : ℕ) : ℝ) ≤ x := (by exact_mod_cast Nat.div_le_self h g : ((h / g : ℕ) : ℝ) ≤ (h : ℝ)).trans hh_le_x
        push_cast; linarith
      have h2δ : (2 : ℝ) ^ δ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      calc (((Finset.Icc 1 (D_max / g)).filter (fun q' => q' ∣ j * u + h / g)).card : ℝ)
          ≤ ((j * u + h / g).divisors.card : ℝ) := by exact_mod_cast hcard
        _ ≤ C_d * ((j * u + h / g : ℕ) : ℝ) ^ δ := hCd _ (by omega)
        _ ≤ C_d * (2 * x) ^ δ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hval hδ.le) hCd_pos.le
        _ = C_d * (2 : ℝ) ^ δ * x ^ δ := by rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
        _ ≤ 2 * C_d * x ^ δ := by
            have hcdx : 0 ≤ C_d * x ^ δ := by positivity
            nlinarith [h2δ, hcdx]
    have hMT_q : (∑ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤ C_d * C_lg * x ^ (2 * δ) := by
      have hDg_le : ((D_max / g : ℕ) : ℝ) ≤ 4 * Real.sqrt x :=
        (by exact_mod_cast (Nat.div_le_self D_max g).trans hD_le : ((D_max / g : ℕ) : ℝ) ≤ (⌊4 * Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hDg_x : ((D_max / g : ℕ) : ℝ) ≤ x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le; nlinarith
      have hpt : ∀ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) ≤ (C_d * x ^ δ) * (1 / (q' : ℝ)) := fun q' hq' => by
        have hq'1 := (Finset.mem_Icc.mp hq').1
        have hq'_le : (q' : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hq').2 : (q' : ℝ) ≤ ((D_max / g : ℕ) : ℝ)).trans hDg_x
        have hphi : (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) ≤ (q'.divisors.card : ℝ) / (q' : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq'1) (by exact_mod_cast hq'1), one_mul, mul_comm]
          exact_mod_cast le_totient_mul_card_divisors hq'1
        have hdiv : (q'.divisors.card : ℝ) ≤ C_d * x ^ δ :=
          (hCd q' hq'1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le hδ.le) hCd_pos.le)
        calc _ ≤ (q'.divisors.card : ℝ) / (q' : ℝ) := hphi
          _ ≤ (C_d * x ^ δ) / (q' : ℝ) := div_le_div_of_nonneg_right hdiv (Nat.cast_nonneg q')
          _ = (C_d * x ^ δ) * (1 / (q' : ℝ)) := by ring
      have hharm : (∑ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / (q' : ℝ)) ≤ C_lg * x ^ δ := by
        rcases eq_or_ne (D_max / g) 0 with h0 | hne
        · rw [h0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; positivity
        · have h1 := Nat.pos_of_ne_zero hne
          have hdiff := (harmonic_sub_log_diff_bounds le_rfl h1).1
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hdiff
          have hlg := Real.log_le_log (by exact_mod_cast h1 : (0 : ℝ) < ((D_max / g : ℕ) : ℝ)) hDg_le
          linarith [(hClg x hx18).1]
      calc _ ≤ (C_d * x ^ δ) * ∑ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / (q' : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ (C_d * x ^ δ) * (C_lg * x ^ δ) := mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = C_d * C_lg * (x ^ δ * x ^ δ) := by ring
        _ = C_d * C_lg * x ^ (2 * δ) := by rw [← Real.rpow_add hx_pos, show δ + δ = 2 * δ by ring]
    have h1_le : x ^ δ ≤ x ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (C_t * x ^ δ) * ((∑ u ∈ S, ∑ q' ∈ Finset.Icc 1 (D_max / g), if q' ∣ j * u + h / g then (1 : ℝ) else 0) +
          (S.card : ℝ) * ∑ q' ∈ Finset.Icc 1 (D_max / g), (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ))
        ≤ (C_t * x ^ δ) * ((S.card : ℝ) * (2 * C_d * x ^ δ) + (S.card : ℝ) * (C_d * C_lg * x ^ (2 * δ))) := by
          have hA1 : (∑ u ∈ S, ∑ q' ∈ Finset.Icc 1 (D_max / g), if q' ∣ j * u + h / g then (1 : ℝ) else 0) ≤ (S.card : ℝ) * (2 * C_d * x ^ δ) :=
            (Finset.sum_le_sum hAP_u).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          exact mul_le_mul_of_nonneg_left (add_le_add hA1 (mul_le_mul_of_nonneg_left hMT_q (Nat.cast_nonneg _))) (by positivity)
      _ ≤ (C_t * x ^ δ) * ((S.card : ℝ) * (4 * C_d * (C_lg + 1) * x ^ (2 * δ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hA : (S.card : ℝ) * (2 * C_d * x ^ δ) ≤ (S.card : ℝ) * (2 * C_d * x ^ (2 * δ)) := by gcongr
          have hpos_cd : 0 ≤ (S.card : ℝ) * C_d * x ^ (2 * δ) := by positivity
          have hpos_clg : 0 ≤ (S.card : ℝ) * C_d * C_lg * x ^ (2 * δ) := by positivity
          nlinarith [hA, hpos_cd, hpos_clg]
      _ = 4 * C_t * C_d * (C_lg + 1) * (S.card : ℝ) * (x ^ δ * x ^ (2 * δ)) := by ring
      _ = 4 * C_t * C_d * (C_lg + 1) * (S.card : ℝ) * x ^ (3 * δ) := by rw [← Real.rpow_add hx_pos, show δ + 2 * δ = 3 * δ by ring]
  -- Helper 2: Bound a SINGLE `(g, j, isSum2)` weighted `q'`-sum (either `g*j ≥ P` trivially, or `g*j < P` via smooth boxes)!
  have hsingle_gj : ∀ (isSum2 : Bool) (g j : ℕ), g ∈ h.divisors → j ∈ (scsRadSq g).divisors →
      let D_max := if isSum2 then ⌊4 * Real.sqrt x⌋₊ else Q
      |∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
        (if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
          (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j)| ≤
      1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by
    intro isSum2 g j hg hj D_max
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_dvd : g ∣ h := Nat.dvd_of_mem_divisors hg
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    have hj_le : j ≤ g ^ 2 := dvd_scsRadSq_le_sq hg1 (Nat.dvd_of_mem_divisors hj)
    have hD_le : D_max ≤ ⌊4 * Real.sqrt x⌋₊ := by
      dsimp only [D_max]; split_ifs; exact le_rfl; exact Nat.floor_mono (by linarith)
    set Z₀ : ℝ := x / ((g * j : ℕ) : ℝ)
    have hZ₀_pos : 0 < Z₀ := by positivity
    -- Rewrite the inner discrepancy uniformly as `∑_{u ≤ ⌊Z₀⌋₊} τ₃(u) * wf q' u * (...)`!
    have hdisc_eq : ∀ q' : ℕ,
        (if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
          (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc Z₀ q' (h / g) j) =
        ∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊,
          scsTau3 u * ((if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x))
                        else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x))) *
            ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
             (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := fun q' => by
      cases isSum2
      · simp only [Bool.false_eq_true, ↓reduceIte, scsRedDisc]
        have hrew : (∑ u ∈ (Finset.Icc 1 ⌊Z₀⌋₊).filter (fun u => q' ∣ j * u + h / g), scsTau3 u) -
            (1 / ((Nat.totient q' : ℕ) : ℝ)) * (∑ u ∈ (Finset.Icc 1 ⌊Z₀⌋₊).filter (fun u => u.Coprime q'), scsTau3 u) =
            ∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊, scsTau3 u * ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
              (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [hrew, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      · simp only [↓reduceIte, one_mul, scsRedDisc2, Z₀]
    -- Case A: `P ≤ g * j` (`Z₀ ≤ x^(8/9)`): killed immediately by `htriv_S`!
    by_cases hgj : ((g * j : ℕ) : ℝ) < P
    · -- Case B: `g * j < P`, so `Z₀ > x^(8/9) ≥ 1`!
      have hZ₀_ge : x ^ ((8 : ℝ) / 9) ≤ Z₀ := by
        dsimp only [Z₀]; rw [le_div_iff₀ (by positivity)]
        calc x ^ ((8 : ℝ) / 9) * ((g * j : ℕ) : ℝ) ≤ x ^ ((8 : ℝ) / 9) * x ^ ((1 : ℝ) / 9) :=
              mul_le_mul_of_nonneg_left hgj.le (by positivity)
          _ = x ^ ((8 : ℝ) / 9 + (1 : ℝ) / 9) := (Real.rpow_add hx_pos _ _).symm
          _ = x := by norm_num
      have hZ₀_ge1 : 1 ≤ Z₀ := (Real.one_le_rpow hx1 (by norm_num)).trans hZ₀_ge
      -- Step B1: Smooth `1_{u ≤ ⌊Z₀⌋₊}` by `scsCutP P (u / Z₀)`!
      let wq (q' : ℕ) : ℝ := if isSum2 then 1 else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)
      have hband : |(∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              wq q' * (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc Z₀ q' (h / g) j)) -
            (∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q')| ≤
          16 * C_t * C_d * (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        let S_band : Finset ℕ := (Finset.Icc 1 ⌊Z₀⌋₊).filter (fun u => (1 - 1 / P) * Z₀ < (u : ℝ))
        have hband_card : (S_band.card : ℝ) ≤ 4 * x ^ ((8 : ℝ) / 9) := by
          set M := ⌊(1 - 1 / P) * Z₀⌋₊
          have hsub : S_band ⊆ Finset.Icc (M + 1) ⌊Z₀⌋₊ := fun u hu => by
            obtain ⟨huI, hgt⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp huI).2⟩
            have : M < u := by
              by_contra hle; push Not at hle
              have : (u : ℝ) ≤ (1 - 1 / P) * Z₀ := (by exact_mod_cast hle : (u : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (by
                have : 1 / P ≤ 1 := (div_le_one hP_pos).mpr (by linarith)
                nlinarith))
              linarith
            omega
          have hcard : S_band.card ≤ ⌊Z₀⌋₊ - M := (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
          have hdiff : ((⌊Z₀⌋₊ - M : ℕ) : ℝ) ≤ Z₀ / P + 2 := by
            by_cases hle : M ≤ ⌊Z₀⌋₊
            · rw [Nat.cast_sub hle]
              have h1 : (⌊Z₀⌋₊ : ℝ) ≤ Z₀ := Nat.floor_le hZ₀_pos.le
              have h2 : (1 - 1 / P) * Z₀ - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one ((1 - 1 / P) * Z₀)]
              have h3 : Z₀ - (1 - 1 / P) * Z₀ = Z₀ / P := by ring
              linarith
            · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; positivity
          have hZ_P : Z₀ / P ≤ x ^ ((8 : ℝ) / 9) := by
            have h1 : Z₀ ≤ x := div_le_self hx_pos.le (by exact_mod_cast Nat.mul_pos hg1 hj1)
            calc Z₀ / P ≤ x / x ^ ((1 : ℝ) / 9) := div_le_div_of_nonneg_right h1 hP_pos.le
              _ = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 9) := by rw [Real.rpow_one]
              _ = x ^ ((8 : ℝ) / 9) := by rw [← Real.rpow_sub hx_pos]; congr 1; norm_num
          have hx89 : (1 : ℝ) ≤ x ^ ((8 : ℝ) / 9) := Real.one_le_rpow hx1 (by norm_num)
          exact ((by exact_mod_cast hcard : (S_band.card : ℝ) ≤ ((⌊Z₀⌋₊ - M : ℕ) : ℝ)).trans hdiff).trans (by linarith)
        have hpt_q : ∀ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            |wq q' * (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc Z₀ q' (h / g) j) -
             wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q'| =
            |∑ u ∈ S_band, scsTau3 u *
              (wq q' * (1 - scsCutP P ((u : ℝ) / Z₀)) *
                (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1)) *
              ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
               (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| := fun q' _ => by
          congr 1
          calc wq q' * (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc Z₀ q' (h / g) j) -
                wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q'
              = ∑ u ∈ Finset.Icc 1 ⌊Z₀⌋₊,
                  scsTau3 u * (wq q' * (1 - scsCutP P ((u : ℝ) / Z₀)) *
                    (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1)) *
                  ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
                   (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
                rw [hdisc_eq q', scsSmoothDiscU, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                dsimp only [wq]
                cases isSum2
                · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; ring
                · simp only [↓reduceIte, one_mul]; ring
            _ = ∑ u ∈ S_band, scsTau3 u *
                  (wq q' * (1 - scsCutP P ((u : ℝ) / Z₀)) *
                    (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1)) *
                  ((if q' ∣ j * u + h / g then (1 : ℝ) else 0) -
                   (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_).symm
                have hle : (u : ℝ) ≤ (1 - 1 / P) * Z₀ := by
                  by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hu, hgt⟩)
                have h1 : scsCutP P ((u : ℝ) / Z₀) = 1 := scsCutP_one_of_le hP_pos ((div_le_iff₀ hZ₀_pos).mpr hle)
                rw [h1, sub_self, mul_zero, zero_mul, mul_zero, zero_mul]
        rw [Finset.sum_congr rfl hpt_q]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
        have hwf_bd : ∀ (q' u : ℕ), 0 ≤ wq q' * (1 - scsCutP P ((u : ℝ) / Z₀)) *
            (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ∧
            wq q' * (1 - scsCutP P ((u : ℝ) / Z₀)) *
            (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := fun q' u => by
          have h1 : 0 ≤ wq q' ∧ wq q' ≤ 1 := by dsimp only [wq]; split_ifs; exact ⟨zero_le_one, le_rfl⟩; exact ⟨scsHypW_nonneg _, scsHypW_le_one _⟩
          have h2 : 0 ≤ 1 - scsCutP P ((u : ℝ) / Z₀) ∧ 1 - scsCutP P ((u : ℝ) / Z₀) ≤ 1 :=
            ⟨by linarith [scsCutP_le_one P ((u : ℝ) / Z₀)], by linarith [scsCutP_nonneg P ((u : ℝ) / Z₀)]⟩
          have h3 : 0 ≤ (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ∧
              (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
            split_ifs; exact ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩; exact ⟨zero_le_one, le_rfl⟩
          exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
            (mul_le_mul ((mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)) h3.2 h3.1 zero_le_one).trans_eq (one_mul 1)⟩
        refine (htriv_S g j D_max S_band _ hg hj1 hD_le (Finset.filter_subset _ _) hwf_bd).trans ?_
        calc 4 * C_t * C_d * (C_lg + 1) * (S_band.card : ℝ) * x ^ (3 * δ)
            ≤ 4 * C_t * C_d * (C_lg + 1) * (4 * x ^ ((8 : ℝ) / 9)) * x ^ (3 * δ) := by gcongr
          _ = 16 * C_t * C_d * (C_lg + 1) * (x ^ ((8 : ℝ) / 9) * x ^ (3 * δ)) := by ring
          _ = 16 * C_t * C_d * (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ) := by rw [← Real.rpow_add hx_pos]
      -- Step B2: Dyadic `q'`-partition `Q₀ = 2^kq` (`kq ≤ Kq = Nat.clog 2 (max 1 (D_max / g))`)!
      set Kq := Nat.clog 2 (max 1 (D_max / g))
      set Kz := Nat.clog 2 (max 1 ⌊Z₀⌋₊)
      have hKq_le : Kq ≤ Nat.clog 2 (max 1 ⌊4 * Real.sqrt x⌋₊) := Nat.clog_mono_right 2 (max_le_max_left 1 ((Nat.div_le_self D_max g).trans hD_le))
      have hKz_le : Kz ≤ Nat.clog 2 (max 1 ⌊x⌋₊) := Nat.clog_mono_right 2 (max_le_max_left 1 (Nat.floor_mono (div_le_self hx_pos.le (by exact_mod_cast Nat.mul_pos hg1 hj1))))
      have h2Kq : D_max / g ≤ 2 ^ Kq := (le_max_right 1 (D_max / g)).trans (Nat.le_pow_clog (by norm_num) _)
      have h2Kz : ⌊Z₀⌋₊ ≤ 2 ^ Kz := (le_max_right 1 ⌊Z₀⌋₊).trans (Nat.le_pow_clog (by norm_num) _)
      -- Check `(g : ℝ) * 2^kq ≤ 8 * √x` for EVERY `kq ≤ Kq`:
      have hgQ_le : ∀ kq ∈ Finset.range (Kq + 1), (g : ℝ) * (2 : ℝ) ^ kq ≤ 8 * Real.sqrt x := fun kq hkq => by
        have hle : kq ≤ Kq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkq)
        have hpow_le : (2 : ℝ) ^ kq ≤ (2 : ℝ) ^ Kq := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
        have h2Kq_lt : (2 : ℝ) ^ Kq ≤ 8 * Real.sqrt x / (g : ℝ) := by
          rcases eq_or_ne Kq 0 with h0 | hne
          · rw [h0, pow_zero, le_div_iff₀ (by exact_mod_cast hg1), one_mul]
            have hg_lt : (g : ℝ) < Real.sqrt x := by
              have h1 : (g : ℝ) ≤ ((g * j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right g hj1
              have h2 : P ≤ Real.sqrt x := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              linarith
            linarith
          · have hlt1 : 1 < max 1 (D_max / g) := by
              by_contra hle'; push Not at hle'
              have heq1 : max 1 (D_max / g) = 1 := le_antisymm hle' (le_max_left _ _)
              exact hne (by dsimp only [Kq]; rw [heq1]; exact Nat.clog_one_right 2)
            have hgt : 2 ^ (Kq - 1) < max 1 (D_max / g) := by
              by_contra hle'; push Not at hle'
              have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle'
              have hKq1 : 1 ≤ Kq := Nat.pos_of_ne_zero hne
              change Kq ≤ Kq - 1 at this; omega
            have hmax_le : ((max 1 (D_max / g) : ℕ) : ℝ) ≤ 4 * Real.sqrt x / (g : ℝ) := by
              have h1 : (1 : ℝ) ≤ 4 * Real.sqrt x / (g : ℝ) := by
                rw [le_div_iff₀ (by exact_mod_cast hg1), one_mul]
                have hg_lt : (g : ℝ) < Real.sqrt x := by
                  have h1' : (g : ℝ) ≤ ((g * j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right g hj1
                  have h2' : P ≤ Real.sqrt x := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
                  linarith
                linarith
              have h2 : ((D_max / g : ℕ) : ℝ) ≤ 4 * Real.sqrt x / (g : ℝ) :=
                Nat.cast_div_le.trans (div_le_div_of_nonneg_right
                  ((by exact_mod_cast hD_le : (D_max : ℝ) ≤ (⌊4 * Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (by positivity)))
                  (Nat.cast_nonneg g))
              rcases le_total 1 (D_max / g) with h | h
              · rw [max_eq_right h]; exact h2
              · rw [max_eq_left h]; exact_mod_cast h1
            have hpow_eq : (2 : ℝ) ^ Kq = 2 * (2 : ℝ) ^ (Kq - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
            have hltR : (2 : ℝ) ^ (Kq - 1) ≤ ((max 1 (D_max / g) : ℕ) : ℝ) := by exact_mod_cast hgt.le
            have h8eq : 2 * (4 * Real.sqrt x / (g : ℝ)) = 8 * Real.sqrt x / (g : ℝ) := by ring
            linarith
        calc (g : ℝ) * (2 : ℝ) ^ kq ≤ (g : ℝ) * (2 : ℝ) ^ Kq := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg g)
          _ ≤ (g : ℝ) * (8 * Real.sqrt x / (g : ℝ)) := mul_le_mul_of_nonneg_left h2Kq_lt (Nat.cast_nonneg g)
          _ = 8 * Real.sqrt x := mul_div_cancel₀ _ (by exact_mod_cast (by omega : g ≠ 0))
      -- Insert `∑_{kq ≤ Kq} scsDyadW0(q' / 2^kq) = 1` and expand each shell via `scs_smooth_shell_to_boxes`!
      have hq_dyad : (∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q') =
          ∑ kq ∈ Finset.range (Kq + 1),
            ∑ q' ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ kq⌋₊).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' := by
        have h1 : ∀ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' =
            ∑ kq ∈ Finset.range (Kq + 1), (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' := fun q' hq' => by
          have hq'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
          have hq'1R : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'I.1
          have hq'KR : (q' : ℝ) ≤ (2 : ℝ) ^ Kq := by exact_mod_cast (hq'I.2.trans h2Kq)
          simp_rw [← Finset.sum_mul, sum_scsDyadW0_eq_one hq'1R hq'KR, one_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun kq _ => ?_
        -- Both `Icc 1 (D_max / g)` and `Icc 1 ⌊2 * 2^kq⌋₊` agree because outside `Icc 1 ⌊2 * 2^kq⌋₊` `scsDyadW0 = 0`,
        -- AND outside `Icc 1 (D_max / g)`, `wq q' * scsSmoothDiscU = 0`!
        have hvan_hi : ∀ q' : ℕ, ⌊2 * (2 : ℝ) ^ kq⌋₊ < q' → scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) = 0 := fun q' hq' => by
          apply scsDyadW0_zero_of_two_le; rw [le_div_iff₀ (by positivity)]
          linarith [Nat.lt_floor_add_one (2 * (2 : ℝ) ^ kq), (by exact_mod_cast hq' : (⌊2 * (2 : ℝ) ^ kq⌋₊ : ℝ) + 1 ≤ (q' : ℝ))]
        have hvan_Dg : ∀ q' : ℕ, D_max / g < q' → wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' = 0 := fun q' hq' => by
          have hgq_gt : D_max < g * q' := by
            by_contra hle; push Not at hle
            have : q' ≤ D_max / g := (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm]; exact hle)
            omega
          cases isSum2
          · simp only [wq, Bool.false_eq_true, ↓reduceIte]
            have hq_ge : Real.sqrt x < ((g * q' : ℕ) : ℝ) := by
              have : (Q : ℝ) + 1 ≤ ((g * q' : ℕ) : ℝ) := by exact_mod_cast hgq_gt
              linarith [Nat.lt_floor_add_one (Real.sqrt x)]
            rw [scsHypW_zero_of_half_le (by rw [le_div_iff₀ hsqrt_pos]; linarith), zero_mul]
          · simp only [wq, ↓reduceIte, one_mul, scsSmoothDiscU]
            refine Finset.sum_eq_zero fun u hu => ?_
            have h4sq_lt : 4 * Real.sqrt x < ((g * q' : ℕ) : ℝ) := by
              have : (⌊4 * Real.sqrt x⌋₊ : ℝ) + 1 ≤ ((g * q' : ℕ) : ℝ) := by exact_mod_cast hgq_gt
              linarith [Nat.lt_floor_add_one (4 * Real.sqrt x)]
            have hu_le : ((g * j : ℕ) : ℝ) * (u : ℝ) ≤ x := by
              have h1' : (u : ℝ) ≤ Z₀ := (by exact_mod_cast (Finset.mem_Icc.mp hu).2 : (u : ℝ) ≤ (⌊Z₀⌋₊ : ℝ)).trans (Nat.floor_le hZ₀_pos.le)
              have hgj_pos : (0 : ℝ) < ((g * j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg1 hj1
              have h2' := (le_div_iff₀ hgj_pos).mp h1'
              linarith
            have hstep0 : 2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x) ≤ 1 / 2 := by
              have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq'
              rw [div_le_iff₀ (by positivity)]
              have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
              have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
              have hmul : (g : ℝ) * (2 * ((j * u : ℕ) : ℝ)) ≤ (g : ℝ) * (1 / 2 * ((q' : ℝ) * Real.sqrt x)) := by
                push_cast at hu_le h4sq_lt ⊢; nlinarith
              nlinarith
            rw [scsDyadStep_zero_of_le_half hstep0, mul_zero, zero_mul]
        set M := max (D_max / g) ⌊2 * (2 : ℝ) ^ kq⌋₊
        have hs1 : (∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q') =
            ∑ q' ∈ (Finset.Icc 1 M).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' :=
          Finset.sum_subset (fun q' hq' => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2.trans (le_max_left _ _)⟩, (Finset.mem_filter.mp hq').2⟩)
            fun q' hq' hnot => by
              have hgt : D_max / g < q' := by
                obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq'
                by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, not_lt.mp hle⟩, hcop⟩)
              rw [mul_assoc, hvan_Dg q' hgt, mul_zero]
        have hs2 : (∑ q' ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ kq⌋₊).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q') =
            ∑ q' ∈ (Finset.Icc 1 M).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
              (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q' :=
          Finset.sum_subset (fun q' hq' => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2.trans (le_max_right _ _)⟩, (Finset.mem_filter.mp hq').2⟩)
            fun q' hq' hnot => by
              have hgt : ⌊2 * (2 : ℝ) ^ kq⌋₊ < q' := by
                obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq'
                by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, not_lt.mp hle⟩, hcop⟩)
              rw [hvan_hi q' hgt, zero_mul, zero_mul]
        rw [hs1, hs2]
      -- Step B3: Bound EVERY shell `kq` by `(Kz + 1)^3 * max(C_abc, C_1d, C_box) * x^(8/9 + ε/2 + 3δ)`!
      have hshell_bd : ∀ kq ∈ Finset.range (Kq + 1),
          |∑ q' ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ kq⌋₊).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            (scsDyadW0 ((q' : ℝ) / (2 : ℝ) ^ kq) * wq q') * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q'| ≤
          ((Kz + 1 : ℕ) : ℝ) ^ 3 * (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := fun kq hkq => by
        set Q₀ : ℝ := (2 : ℝ) ^ kq
        have hQ₀_ge : 1 ≤ Q₀ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hgQ : (g : ℝ) * Q₀ ≤ 8 * Real.sqrt x := hgQ_le kq hkq
        let α_q : ℝ := if isSum2 then 0 else (g : ℝ) * Q₀ / Real.sqrt x
        let W_q : ℝ → ℝ := fun t => scsDyadW0 t * scsHypW (α_q * t)
        have hWq_eq : ∀ q' : ℕ, scsDyadW0 ((q' : ℝ) / Q₀) * wq q' = W_q ((q' : ℝ) / Q₀) := fun q' => by
          dsimp only [W_q, wq, α_q]; cases isSum2
          · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; push_cast; field_simp [(by linarith : Q₀ ≠ 0)]
          · simp only [↓reduceIte, zero_mul, mul_one]; rw [scsHypW_one_of_le_quarter (by norm_num), mul_one]
        simp_rw [hWq_eq]
        -- If `¬ isSum2 ∧ 1 < α_q`: `W_q(t) = 0` for ALL `t` (`t ≤ 1/2 ⇒ scsDyadW0 = 0`, `t > 1/2 ⇒ α_q * t > 1/2 ⇒ scsHypW = 0`)!
        by_cases hα_gt : 1 < α_q
        · have hWq0 : ∀ t : ℝ, W_q t = 0 := fun t => by
            dsimp only [W_q]
            rcases le_or_gt t (1 / 2) with ht | ht
            · rw [scsDyadW0_zero_of_le_half ht, zero_mul]
            · rw [scsHypW_zero_of_half_le (by nlinarith), mul_zero]
          simp only [hWq0, zero_mul, Finset.sum_const_zero, abs_zero]; positivity
        · have hα_le : α_q ≤ 1 := le_of_not_gt hα_gt
          have hα_nn : 0 ≤ α_q := by dsimp only [α_q]; split_ifs <;> positivity
          have hWq_bd : ∀ t, 0 ≤ W_q t ∧ W_q t ≤ 1 := fun t =>
            ⟨mul_nonneg (scsDyadW0_nonneg t) (scsHypW_nonneg _),
             (mul_le_mul (scsDyadW0_le_one t) (scsHypW_le_one _) (scsHypW_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
          rw [scs_smooth_shell_to_boxes hZ₀_ge1 (by linarith) hQ₀_ge h2Kz
            (fun t ht => by dsimp only [W_q]; rw [scsDyadW0_zero_of_two_le ht, zero_mul])]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hbox_pt : ∀ ka ∈ Finset.range (Kz + 1), ∀ kb ∈ Finset.range (Kz + 1), ∀ kc ∈ Finset.range (Kz + 1),
              |scsSmoothBoxErrRaw (h / g) j isSum2 x Z₀ P ((2 : ℝ) ^ ka) ((2 : ℝ) ^ kb) ((2 : ℝ) ^ kc) Q₀ W_q| ≤
                (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := by
            intro ka _ kb _ kc _
            obtain ⟨A', B', C', hAB', hBC', hms, heq⟩ :=
              scsSmoothBoxErrRaw_perm_sort (h / g) j isSum2 x Z₀ P ((2 : ℝ) ^ ka) ((2 : ℝ) ^ kb) ((2 : ℝ) ^ kc) Q₀ W_q
            rw [heq]
            have hge1_all : 1 ≤ A' ∧ 1 ≤ B' ∧ 1 ≤ C' := by
              have hmem : ∀ t : ℝ, t ∈ ({A', B', C'} : Multiset ℝ) → 1 ≤ t := fun t ht => by
                rw [hms] at ht; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              exact ⟨hmem A' (by simp), hmem B' (by simp), hmem C' (by simp)⟩
            have h1 : x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            have h2 : x ^ ((8 : ℝ) / 9 + ε / 2) ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            -- Branch 1: `A' * B' * C' > 8 * Z₀` ⇒ identically 0!
            by_cases hhi : 8 * Z₀ < A' * B' * C'
            · rw [scsSmoothBoxErrRaw_eq_zero_of_large hZ₀_pos hP_pos (by linarith) (by linarith) (by linarith) hhi, abs_zero]
              positivity
            · push Not at hhi
              -- Branch 2: `A' * B' * C' ≤ x^(8/9)` ⇒ trivial ABC bound!
              by_cases habc : A' * B' * C' ≤ x ^ ((8 : ℝ) / 9)
              · have hh₁_1 : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd hh hg_dvd) hg1
                have hh₁_x : ((h / g : ℕ) : ℝ) ≤ x := (by exact_mod_cast Nat.div_le_self h g : ((h / g : ℕ) : ℝ) ≤ (h : ℝ)).trans hh_le_x
                have hjZ : (j : ℝ) * Z₀ ≤ x := by
                  dsimp only [Z₀]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                  have : (j : ℝ) ≤ ((g * j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left j hg1
                  nlinarith
                have hQ_8 : Q₀ ≤ 8 * Real.sqrt x := by
                  have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
                  nlinarith
                have htr := hCabc (h / g) j isSum2 x Z₀ P A' B' C' Q₀ W_q hx18 hh₁_1 hh₁_x hj1 hZ₀_pos hjZ
                  hge1_all.1 hge1_all.2.1 hge1_all.2.2 hQ₀_ge hQ_8 (by linarith) habc hWq_bd
                have hpos_x : 0 ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := by positivity
                nlinarith [htr, h1, hCabc_pos, hC1d_pos, hCbox_pos]
              · push Not at habc
                -- Branch 3: `A' * B' * Q₀ ≤ x^(8/9)` ⇒ 1D TV bound!
                by_cases habq : A' * B' * Q₀ ≤ x ^ ((8 : ℝ) / 9)
                · have hh₁_1 : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd hh hg_dvd) hg1
                  have h1d := hC1d (h / g) j isSum2 x Z₀ P A' B' C' Q₀ W_q hh₁_1 hj1 hx_pos hZ₀_pos (by linarith)
                    hge1_all.1 hge1_all.2.1 hge1_all.2.2 hQ₀_ge hWq_bd
                  have h2Q_le : (2 * Q₀) ^ δ ≤ 16 * x ^ δ := by
                    have hQ_8 : Q₀ ≤ 8 * Real.sqrt x := by
                      have h1g : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
                      nlinarith only [hgQ, h1g, hQ₀_ge]
                    have h16 : (16 : ℝ) ^ δ ≤ 16 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 16)
                    have hsq_x : Real.sqrt x ≤ x := by
                      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le; nlinarith
                    calc (2 * Q₀) ^ δ ≤ (16 * Real.sqrt x) ^ δ := Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
                      _ ≤ (16 * x) ^ δ := Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
                      _ = (16 : ℝ) ^ δ * x ^ δ := Real.mul_rpow (by norm_num) hx_pos.le
                      _ ≤ 16 * x ^ δ := by gcongr
                  have hbd : C_1d * A' * B' * Q₀ * (2 * Q₀) ^ δ ≤ 16 * C_1d * x ^ ((8 : ℝ) / 9 + 3 * δ) := by
                    calc C_1d * A' * B' * Q₀ * (2 * Q₀) ^ δ
                        = C_1d * (A' * B' * Q₀) * (2 * Q₀) ^ δ := by ring
                      _ ≤ C_1d * x ^ ((8 : ℝ) / 9) * (16 * x ^ δ) :=
                          mul_le_mul (mul_le_mul_of_nonneg_left habq hC1d_pos.le) h2Q_le (by positivity) (by positivity)
                      _ = 16 * C_1d * (x ^ ((8 : ℝ) / 9) * x ^ δ) := by ring
                      _ = 16 * C_1d * x ^ ((8 : ℝ) / 9 + δ) := by rw [← Real.rpow_add hx_pos]
                      _ ≤ 16 * C_1d * x ^ ((8 : ℝ) / 9 + 3 * δ) :=
                          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)
                  have hpos_x : 0 ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := by positivity
                  nlinarith [h1d, hbd, h1, hCabc_pos, hC1d_pos, hCbox_pos]
                · -- Branch 4: SURVIVING STRUCTURED BOX `p : ScsSmoothBoxParams x h`!
                  push Not at habq
                  let p : ScsSmoothBoxParams x h := {
                    g := g, j := j, isSum2 := isSum2, A := A', B := B', C := C', Q₀ := Q₀, α_q := α_q,
                    hg_dvd := hg_dvd, hg_pos := hg1, hj_pos := hj1, hj_le := hj_le, hgj_lt := hgj,
                    hA_ge := hge1_all.1, hAB := hAB', hBC := hBC', hQ₀_ge := hQ₀_ge, hQ₀_le := hgQ,
                    hα_nn := hα_nn, hα_le := hα_le, hABC_hi := by linarith, hABC_lo := habc, hABQ_lo := habq
                  }
                  have hbp := hbox x h p hx18 hh hhx
                  have hbp' : |scsSmoothBoxErrRaw (h / g) j isSum2 x Z₀ P A' B' C' Q₀ W_q| ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2) := hbp
                  have hpos_x : 0 ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := by positivity
                  have hbp'' : |scsSmoothBoxErrRaw (h / g) j isSum2 x Z₀ P A' B' C' Q₀ W_q| ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) :=
                    hbp'.trans (mul_le_mul_of_nonneg_left h2 hCbox_pos.le)
                  nlinarith only [hbp'', hpos_x, hCabc_pos, hC1d_pos]
          have hsum := Finset.sum_le_sum fun ka hka => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun kb hkb => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun kc hkc => hbox_pt ka hka kb hkb kc hkc))
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
          calc _ ≤ ((Kz + 1 : ℕ) : ℝ) * (((Kz + 1 : ℕ) : ℝ) * (((Kz + 1 : ℕ) : ℝ) * ((C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ)))) := hsum
            _ = ((Kz + 1 : ℕ) : ℝ) ^ 3 * (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ) := by ring
      -- Combine Step B1 (`hband`) + Step B2/B3 (`hq_dyad` + `hshell_bd`):
      have htot_sm : |∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q'| ≤
          C_lg * (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by
        rw [hq_dyad]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hshell_bd).trans ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcnt : ((Kq + 1 : ℕ) : ℝ) * ((Kz + 1 : ℕ) : ℝ) ^ 3 ≤ C_lg * x ^ δ := by
          have h1 : ((Kq + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (max 1 ⌊4 * Real.sqrt x⌋₊) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hKq_le 1
          have h2 : ((Kz + 1 : ℕ) : ℝ) ^ 3 ≤ ((Nat.clog 2 (max 1 ⌊x⌋₊) + 1 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hKz_le 1) 3
          exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (hClg x hx18).2
        calc ((Kq + 1 : ℕ) : ℝ) * (((Kz + 1 : ℕ) : ℝ) ^ 3 * (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ))
            = (((Kq + 1 : ℕ) : ℝ) * ((Kz + 1 : ℕ) : ℝ) ^ 3) * ((C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ)) := by ring
          _ ≤ (C_lg * x ^ δ) * ((C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ)) :=
              mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = C_lg * (C_abc + 16 * C_1d + C_box) * (x ^ δ * x ^ ((8 : ℝ) / 9 + ε / 2 + 3 * δ)) := by ring
          _ = C_lg * (C_abc + 16 * C_1d + C_box) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
      have htri := abs_sub_le (∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            wq q' * (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc Z₀ q' (h / g) j))
          (∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            wq q' * scsSmoothDiscU x isSum2 (h / g) j Z₀ P q') 0
      rw [sub_zero, sub_zero] at htri
      have h1_le_Clg : (1 : ℝ) ≤ C_lg * x ^ δ := by
        have h1 : (1 : ℝ) ≤ 4 * Real.sqrt x := by linarith
        linarith [Real.log_nonneg h1, (hClg x hx18).1]
      have hband_sc : 16 * C_t * C_d * (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ) ≤
          32 * C_lg * C_t * C_d * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by
        have h1 : (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ 2 * C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
          have ha : x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ x ^ ((8 : ℝ) / 9 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          have hb : x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
            calc x ^ ((8 : ℝ) / 9 + 3 * δ) = x ^ ((8 : ℝ) / 9 + 3 * δ) * 1 := (mul_one _).symm
              _ ≤ x ^ ((8 : ℝ) / 9 + 3 * δ) * (C_lg * x ^ δ) := mul_le_mul_of_nonneg_left h1_le_Clg (by positivity)
              _ = C_lg * (x ^ ((8 : ℝ) / 9 + 3 * δ) * x ^ δ) := by ring
              _ = C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
          nlinarith [hClg_pos]
        have h2 : x ^ ((8 : ℝ) / 9 + 4 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        calc 16 * C_t * C_d * (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ)
            = 16 * C_t * C_d * ((C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ)) := by ring
          _ ≤ 16 * C_t * C_d * (2 * C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 32 * C_lg * C_t * C_d * x ^ ((8 : ℝ) / 9 + 4 * δ) := by ring
          _ ≤ 32 * C_lg * C_t * C_d * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by gcongr
      have hpos_r : 0 ≤ C_lg * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by positivity
      have hprod_t : 0 ≤ C_t * C_d := by positivity
      nlinarith only [htri, hband, hband_sc, htot_sm, hpos_r, hprod_t, hCabc_pos, hC1d_pos, hCbox_pos]
    · -- Case A: `P ≤ g * j`, so `⌊Z₀⌋₊ ≤ Z₀ ≤ x^(8/9)`!
      push Not at hgj
      have hZ_le : (⌊Z₀⌋₊ : ℝ) ≤ x ^ ((8 : ℝ) / 9) := (Nat.floor_le hZ₀_pos.le).trans (by
        dsimp only [Z₀]; rw [div_le_iff₀ (by positivity)]
        calc x = x ^ ((8 : ℝ) / 9 + (1 : ℝ) / 9) := by norm_num
          _ = x ^ ((8 : ℝ) / 9) * x ^ ((1 : ℝ) / 9) := Real.rpow_add hx_pos _ _
          _ ≤ x ^ ((8 : ℝ) / 9) * ((g * j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hgj (by positivity))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [hdisc_eq]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
      have hwf : ∀ (q' u : ℕ), 0 ≤ (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) ∧
          (if isSum2 then scsDyadStep (2 * ((j * u : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) ≤ 1 := fun q' u => by
        cases isSum2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨scsHypW_nonneg _, scsHypW_le_one _⟩
        · exact ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩
      have htr := htriv_S g j D_max (Finset.Icc 1 ⌊Z₀⌋₊) _ hg hj1 hD_le Subset.rfl hwf
      rw [Nat.card_Icc, Nat.add_sub_cancel] at htr
      have h1_le_Clg : (1 : ℝ) ≤ C_lg * x ^ δ := by
        have h1 : (1 : ℝ) ≤ 4 * Real.sqrt x := by linarith
        linarith [Real.log_nonneg h1, (hClg x hx18).1]
      have h2 : x ^ ((8 : ℝ) / 9 + 4 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have h3 : (C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ 2 * C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
        have ha : x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ x ^ ((8 : ℝ) / 9 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have hb : x ^ ((8 : ℝ) / 9 + 3 * δ) ≤ C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
          calc x ^ ((8 : ℝ) / 9 + 3 * δ) = x ^ ((8 : ℝ) / 9 + 3 * δ) * 1 := (mul_one _).symm
            _ ≤ x ^ ((8 : ℝ) / 9 + 3 * δ) * (C_lg * x ^ δ) := mul_le_mul_of_nonneg_left h1_le_Clg (by positivity)
            _ = C_lg * (x ^ ((8 : ℝ) / 9 + 3 * δ) * x ^ δ) := by ring
            _ = C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
        nlinarith [hClg_pos]
      have hpos_r : 0 ≤ C_lg * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by positivity
      calc _ ≤ 4 * C_t * C_d * (C_lg + 1) * (⌊Z₀⌋₊ : ℝ) * x ^ (3 * δ) := htr
        _ ≤ 4 * C_t * C_d * (C_lg + 1) * x ^ ((8 : ℝ) / 9) * x ^ (3 * δ) := by gcongr
        _ = 4 * C_t * C_d * ((C_lg + 1) * (x ^ ((8 : ℝ) / 9) * x ^ (3 * δ))) := by ring
        _ = 4 * C_t * C_d * ((C_lg + 1) * x ^ ((8 : ℝ) / 9 + 3 * δ)) := by rw [← Real.rpow_add hx_pos]
        _ ≤ 4 * C_t * C_d * (2 * C_lg * x ^ ((8 : ℝ) / 9 + 4 * δ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 8 * C_lg * C_t * C_d * x ^ ((8 : ℝ) / 9 + 4 * δ) := by ring
        _ ≤ 8 * C_lg * C_t * C_d * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by gcongr
        _ ≤ 1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ) := by
            have hcoef : 8 * C_t * C_d ≤ 1000 * (C_t * C_d + C_abc + C_1d + C_box + 1) := by
              nlinarith [hCt_pos, hCd_pos, hCabc_pos, hC1d_pos, hCbox_pos]
            nlinarith [hcoef, hpos_r]
  -- Helper 3: Group BOTH `scsSmoothSum1` and `scsSmoothSum2` by `(g, j)` and apply `hsingle_gj`!
  have hgroup : ∀ (isSum2 : Bool),
      |(if isSum2 then scsSmoothSum2 x h else scsSmoothSum1 x h)| ≤
      1000 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 6 * δ) := fun isSum2 => by
    set D_max := if isSum2 then ⌊4 * Real.sqrt x⌋₊ else Q
    have hrew_gj : (if isSum2 then scsSmoothSum2 x h else scsSmoothSum1 x h) =
        ∑ g ∈ h.divisors, ∑ j ∈ (scsRadSq g).divisors, scsShiftCoeff g j *
          ∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            (if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
              (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j) := by
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 D_max) (t := h.divisors)
        (g := fun d => Nat.gcd h d) (fun d _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h d, by omega⟩)
        (f := fun d => if isSum2 then
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
              ((if d ∣ n + h then (1 : ℝ) else 0) - (if Nat.gcd n d = Nat.gcd h d then (1 : ℝ) / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))
          else scsHypW ((d : ℝ) / Real.sqrt x) * (scsAP x d h - scsMainAP x d h))).symm
      have hlhs : (if isSum2 then scsSmoothSum2 x h else scsSmoothSum1 x h) =
          ∑ d ∈ Finset.Icc 1 D_max, if isSum2 then
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
              ((if d ∣ n + h then (1 : ℝ) else 0) - (if Nat.gcd n d = Nat.gcd h d then (1 : ℝ) / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))
          else scsHypW ((d : ℝ) / Real.sqrt x) * (scsAP x d h - scsMainAP x d h) := by
        cases isSum2 <;> simp [scsSmoothSum1, scsSmoothSum2, D_max, Q]
      rw [hlhs, hfib]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
      have hg_dvd : g ∣ h := Nat.dvd_of_mem_divisors hg
      -- Biject `d ∈ (Icc 1 D_max).filter (gcd h d = g)` with `q' ∈ (Icc 1 (D_max / g)).filter (q'.Coprime (h / g))` via `q' = d / g`!
      have hbij_q : (∑ d ∈ (Finset.Icc 1 D_max).filter (fun d => Nat.gcd h d = g),
            if isSum2 then
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
                ((if d ∣ n + h then (1 : ℝ) else 0) - (if Nat.gcd n d = Nat.gcd h d then (1 : ℝ) / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))
            else scsHypW ((d : ℝ) / Real.sqrt x) * (scsAP x d h - scsMainAP x d h)) =
          ∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g)),
            ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j),
              scsShiftCoeff g j * ((if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
                (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j)) := by
        refine Finset.sum_bij (fun d _ => d / g) (fun d hd => ?_) (fun d₁ h₁' d₂ h₂' heq => ?_) (fun q' hq' => ?_) (fun d hd => ?_)
        · obtain ⟨hdI, hgcd⟩ := Finset.mem_filter.mp hd
          have hgd : g ∣ d := hgcd ▸ Nat.gcd_dvd_right h d
          have hcop : (d / g).Coprime (h / g) := by
            have h1 := Nat.coprime_div_gcd_div_gcd (m := h) (n := d) (hgcd.symm ▸ hg1)
            rw [hgcd] at h1; exact h1.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hdI).1 hgd) hg1,
            Nat.div_le_div_right (Finset.mem_Icc.mp hdI).2⟩, hcop⟩
        · have h1 : g ∣ d₁ := (Finset.mem_filter.mp h₁').2 ▸ Nat.gcd_dvd_right h d₁
          have h2 : g ∣ d₂ := (Finset.mem_filter.mp h₂').2 ▸ Nat.gcd_dvd_right h d₂
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · obtain ⟨hq'I, hq'cop⟩ := Finset.mem_filter.mp hq'
          refine ⟨g * q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (Finset.mem_Icc.mp hq'I).1,
            by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp (Finset.mem_Icc.mp hq'I).2⟩, ?_⟩, Nat.mul_div_cancel_left q' hg1⟩
          calc Nat.gcd h (g * q') = Nat.gcd (g * (h / g)) (g * q') := by rw [Nat.mul_div_cancel' hg_dvd]
            _ = g * Nat.gcd (h / g) q' := Nat.gcd_mul_left g (h / g) q'
            _ = g := by rw [hq'cop.symm.gcd_eq_one, mul_one]
        · obtain ⟨hdI, hgcd⟩ := Finset.mem_filter.mp hd
          have hd1 := (Finset.mem_Icc.mp hdI).1
          have hgd : g ∣ d := hgcd ▸ Nat.gcd_dvd_right h d
          cases isSum2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [scsAP_sub_scsMainAP_eq hx_pos.le hd1 hh, hgcd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.mul_div_cancel' hgd]; ring
          · simp only [↓reduceIte, one_mul]
            have h2 := scsSmoothSum2_single_d_eq hx_pos.le hd1 hh
            dsimp only at h2
            rw [hgcd]; rw [hgcd] at h2; exact h2
      rw [hbij_q]
      -- Swap `q'` and `j`!
      have hfilt_j : ∀ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g)),
          (∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j), scsShiftCoeff g j *
            ((if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
             (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j))) =
          ∑ j ∈ (scsRadSq g).divisors, if q'.Coprime j then scsShiftCoeff g j *
            ((if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
             (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j)) else 0 :=
        fun _ _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl hfilt_j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q'; simp only [Finset.mem_filter]; tauto
    rw [hrew_gj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_g : ∀ g ∈ h.divisors,
        |∑ j ∈ (scsRadSq g).divisors, scsShiftCoeff g j *
          ∑ q' ∈ (Finset.Icc 1 (D_max / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
            (if isSum2 then (1 : ℝ) else scsHypW (((g * q' : ℕ) : ℝ) / Real.sqrt x)) *
              (if isSum2 then scsRedDisc2 x g q' (h / g) j else scsRedDisc (x / ((g * j : ℕ) : ℝ)) q' (h / g) j)| ≤
        C_sh * x ^ δ * (1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ)) := fun g hg => by
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
      have hg_le : (g : ℝ) ≤ x := (by exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg) : (g : ℝ) ≤ (h : ℝ)).trans hh_le_x
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt_j : ∀ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j * _| ≤
          |scsShiftCoeff g j| * (1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ)) := fun j hj => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsingle_gj isSum2 g j hg hj) (abs_nonneg _)
      have hsh_g : (∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) ≤ C_sh * (g : ℝ) ^ δ :=
        (Finset.single_le_sum (f := fun g' => ∑ j ∈ (scsRadSq g').divisors, |scsShiftCoeff g' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)).trans (hCsh g hg1)
      calc _ ≤ (∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) *
              (1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ)) :=
            (Finset.sum_le_sum hpt_j).trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ (C_sh * (g : ℝ) ^ δ) * _ := mul_le_mul_of_nonneg_right hsh_g (by positivity)
        _ ≤ (C_sh * x ^ δ) * _ := by gcongr
    calc _ ≤ (h.divisors.card : ℝ) * (C_sh * x ^ δ * (1000 * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ))) :=
          (Finset.sum_le_sum hpt_g).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (C_d * (h : ℝ) ^ δ) * _ := mul_le_mul_of_nonneg_right (hCd h hh) (by positivity)
      _ ≤ (C_d * x ^ δ) * _ := by gcongr
      _ = 1000 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * (x ^ δ * x ^ δ * x ^ ((8 : ℝ) / 9 + ε / 2 + 4 * δ)) := by ring
      _ = 1000 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε / 2 + 6 * δ) := by
          congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
  -- Combine `scs_smooth_avg_hyperbola` + `hgroup false` + `hgroup true`!
  have hsa := hCsa x h hx18 hh hhx
  have hs1 := hgroup false
  have hs2 := hgroup true
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  simp only [↓reduceIte] at hs2
  have hx1_le : x ^ ((3 : ℝ) / 4 + 4 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx2_le : x ^ ((8 : ℝ) / 9 + ε / 2 + 6 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h1' : C_sa * x ^ ((3 : ℝ) / 4 + 4 * δ) ≤ C_sa * x ^ ((8 : ℝ) / 9 + ε) :=
    mul_le_mul_of_nonneg_left hx1_le hCsa_pos.le
  have h2' : |scsSmoothSum1 x h| ≤ 1000 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε) :=
    hs1.trans (mul_le_mul_of_nonneg_left hx2_le (by positivity))
  have h3' : |scsSmoothSum2 x h| ≤ 1000 * C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε) :=
    hs2.trans (mul_le_mul_of_nonneg_left hx2_le (by positivity))
  have hpos_big : 0 ≤ C_d * C_sh * C_lg * (C_t * C_d + C_abc + C_1d + C_box + 1) * x ^ ((8 : ℝ) / 9 + ε) := by positivity
  linarith

end Bfi47Scs
