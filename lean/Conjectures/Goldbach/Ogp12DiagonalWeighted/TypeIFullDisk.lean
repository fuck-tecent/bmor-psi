import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeICrt
import Conjectures.Goldbach.Ogp12DiagonalWeighted.ConicLifts
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

lemma roots_divisor_bound_coprime {a b d : ℕ} (hd : 0 < d)
    (hda : d.Coprime a) (hdb : d.Coprime b) :
    (roots a b d : ℝ) ≤ 2 * tau d := by
  have he (i : ℕ) (hi : i ∈ rootSet a b d) : Nat.ModEq d (a + b * i ^ 2) 0 := by
    simpa [form, Nat.ModEq] using (mem_filter.mp hi).2
  have hu (i : ℕ) (hi : i ∈ rootSet a b d) : i.Coprime d := by
    have hv : d ∣ a + b * i ^ 2 := Nat.modEq_zero_iff_dvd.mp (he i hi)
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := i.gcd d
    have hgi : g ∣ i := Nat.gcd_dvd_left i d
    have hgd : g ∣ d := Nat.gcd_dvd_right i d
    have hgab : g ∣ a + b * i ^ 2 := hgd.trans hv
    have hgbi : g ∣ b * i ^ 2 := dvd_mul_of_dvd_right (dvd_pow hgi (by decide : 2 ≠ 0)) b
    have hga : g ∣ a := (Nat.dvd_add_left hgbi).mp hgab
    have hcop : g.Coprime a := hda.coprime_dvd_left hgd
    exact Nat.eq_one_of_dvd_one (by have := Nat.dvd_gcd (dvd_refl g) hga; rwa [hcop.gcd_eq_one] at this)
  have hsq (i : ℕ) (hi : i ∈ rootSet a b d) (j : ℕ) (hj : j ∈ rootSet a b d) :
      Nat.ModEq d (i ^ 2) (j ^ 2) := by
    have h1 : Nat.ModEq d (b * i ^ 2) (b * j ^ 2) :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) ((he i hi).trans (he j hj).symm)
    exact Nat.ModEq.cancel_left_of_coprime hdb h1
  have ht := unit_square_fiber (rootSet a b d) id hd (Set.injOn_id _)
    (fun i hi => ((root_iff a b d i).mp hi).1) hu hsq
  unfold tau roots rootSet at *
  exact_mod_cast ht

def twistRoot (q d ν : ℕ) : ℕ := ((q : ZMod d)⁻¹ * (ν : ZMod d)).val

lemma twistRoot_mod {a b d q : ℕ} (hd : 0 < d) (hc : d.Coprime q) {ν : ℕ}
    (hν : ν ∈ rootSet a b d) :
    q * twistRoot q d ν % d = ν := by
  let : NeZero d := ⟨hd.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime q d).mpr hc.symm
  have he : (q * twistRoot q d ν : ℕ) ≡ ν [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, twistRoot, ZMod.natCast_zmod_val,
      ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  exact Eq.trans he (Nat.mod_eq_of_lt ((root_iff a b d ν).mp hν).1)

def twistPairs (a b q : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D.sigma (rootSet a b)).image fun z => (z.1, twistRoot q z.1 z.2)

lemma twistPairs_sum {a b q : ℕ} {D : Finset ℕ} (hd : ∀ d ∈ D, 0 < d ∧ d.Coprime q)
    (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ twistPairs a b q D, f p =
      ∑ d ∈ D, ∑ ν ∈ rootSet a b d, f (d, twistRoot q d ν) := by
  unfold twistPairs
  rw [sum_image, sum_sigma]
  rintro ⟨d, r₁⟩ hr₁ ⟨e, r₂⟩ hr₂ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain ⟨hd', hr₁⟩ := mem_sigma.mp hr₁
  obtain ⟨h0, hc⟩ := hd d hd'
  have h := twistRoot_mod h0 hc hr₁
  rw [he, twistRoot_mod h0 hc (mem_sigma.mp hr₂).2] at h
  change r₂ = r₁ at h; rw [h]

lemma twistPairs_mem {a b q N : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, d ∈ Icc 1 N ∧ d.Coprime q) :
    ∀ p ∈ twistPairs a b q D,
      p.1 ∈ Icc 1 N ∧ p.2 < p.1 ∧ p.1.Coprime q ∧ p.1 ∣ a + b * (q * p.2) ^ 2 := by
  intro p hp
  obtain ⟨⟨d, r⟩, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨hd', hr⟩ := mem_sigma.mp hz
  obtain ⟨hn, hc⟩ := hd d hd'
  have h0 := (mem_Icc.mp hn).1
  let : NeZero d := ⟨by omega⟩
  refine ⟨hn, ZMod.val_lt _, hc, ?_⟩
  change d ∣ a + b * (q * twistRoot q d r) ^ 2
  have hh : Nat.ModEq d (q * twistRoot q d r) r := (twistRoot_mod h0 hc hr).trans
    (Nat.mod_eq_of_lt ((root_iff a b d r).mp hr).1).symm
  have hm : Nat.ModEq d (a + b * (q * twistRoot q d r) ^ 2) (a + b * r ^ 2) :=
    Nat.ModEq.add_left a (Nat.ModEq.mul_left b (hh.pow 2))
  apply (hm.dvd_iff dvd_rfl).mpr
  simpa [form] using Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hr).2

def endpointError (a b j q c : ℕ) (P : Finset ℕ) : ℝ :=
  rowFunctional a b q c P fun n v =>
    ((arcTop a b j n : ℝ) - arcBot a b j n) / q - (modRow a b j q n v).card

def diskMode (a b : ℕ) (P : Finset ℕ) (j q c d : ℕ) : ℝ :=
  ∑ z ∈ fullDisk a b P j q c, Real.log z.1 * modes a b d z

lemma diskRoot_mode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q) (j c : ℕ) {ν : ℕ} (hν : ν ∈ rootSet a b d) [NeZero d] :
    (∑ z ∈ fullDisk a b P j q c, Real.log z.1 * oscillation (residual d ν z)) =
      sawRow a b q c P (d, twistRoot q d ν) (fun n => arcBot a b j n) -
      sawRow a b q c P (d, twistRoot q d ν) (fun n => arcTop a b j n) +
      endpointError a b j q c P / d := by
  rw [disk_rows ha hb hq hp]
  unfold sawRow endpointError rowFunctional
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun v hv => ?_
  have he : (∑ m ∈ modRow a b j q n v, oscillation (residual d ν (n, m))) =
      ((crtLine a b j q d (twistRoot q d ν) n v).card : ℝ) - (modRow a b j q n v).card / (d : ℝ) := by
    rw [crtLine, twistRoot_mod hd hc hν, ← sum_boole]
    simp_rw [character_indicator]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]; ring
  rw [← mul_sum, he, ← mul_sub, ← crtLine_saw hq hd hc, Nat.cast_mul]
  ring

lemma diskMode_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hda : d.Coprime a) (hdb : d.Coprime b) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q) (j c : ℕ) :
    |diskMode a b P j q c d| ≤
      (∑ ν ∈ rootSet a b d, rowError a b q c P (fun n => arcBot a b j n)
        (fun n => arcTop a b j n) (d, twistRoot q d ν)) +
      2 * (tau d / d) * |endpointError a b j q c P| := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [diskMode]
  simp only [modes, dite_eq_right hd.ne', mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (ν : ℕ) (hν : ν ∈ rootSet a b d) := diskRoot_mode ha hb hq hd hc hp j c hν
  refine le_trans (b := ∑ ν ∈ rootSet a b d, (rowError a b q c P (fun n => arcBot a b j n)
    (fun n => arcTop a b j n) (d, twistRoot q d ν) + |endpointError a b j q c P / d|)) ?_ ?_
  · refine sum_le_sum fun ν hν => ?_
    rw [hh ν hν]; exact abs_add_le _ _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, abs_div, Nat.abs_cast]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (roots_divisor_bound_coprime hd hda hdb)
    (by positivity : 0 ≤ |endpointError a b j q c P| / d)).trans_eq (by ring)

def diskCost (a b q D Y : ℕ) (A L : ℝ) : ℝ :=
  ((Nat.log 2 D : ℝ) + 1) * (12100000 * (a : ℝ) * b * rangeCost q Y A L) +
    2 * (1 + Real.log D) ^ 2 * (2 * Y * tau q * L)

set_option maxHeartbeats 600000 in
theorem fullDisk_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {P : Finset ℕ} {q c D Y j : ℕ} (hq : 0 < q) (hD : 0 < D) (hj : j.sqrt ≤ Y)
    {R : Finset ℕ} (hr : ∀ d ∈ R, d ∈ Icc 1 D ∧ d.Coprime a ∧ d.Coprime b ∧ d.Coprime q)
    (hy : q ≤ Y) (hc : c.Coprime q) {A L : ℝ} (hA : 1 ≤ A) (hl : 0 ≤ L)
    (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hcop : ∀ n ∈ P, n.Coprime q) (hlog : ∀ n ∈ P, |Real.log n| ≤ L) :
    ∑ d ∈ R, |diskMode a b P j q c d| ≤ diskCost a b q D Y A L := by
  have hd (d : ℕ) (hd : d ∈ R) := (mem_Icc.mp (hr d hd).1).1
  have hpc (n : ℕ) (hn : n ∈ P) := And.intro (hp n hn).1.pos (hcop n hn)
  have he : |endpointError a b j q c P| ≤ 2 * Y * tau q * L := by
    refine rowFunctional_bound ha hb hab hq hy hc (fun n hn => (hp n hn).2.2) hl hlog ?_
    intro n _ v _
    rw [abs_sub_comm]; exact interval_residue_le hq _ _ _ (arc_order a b j n)
  have ht : ∑ d ∈ R, tau d / d ≤ (1 + Real.log D) ^ 2 := by
    have hsub : R ⊆ Icc 1 D := fun d hd => (hr d hd).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    simpa using harmonic_majorant hD 1
  refine (sum_le_sum (fun d h => diskMode_bound ha hb hq (hd d h) (hr d h).2.1 (hr d h).2.2.1
    (hr d h).2.2.2 hpc j c)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← twistPairs_sum (a := a) (b := b) (q := q)
    (fun d h => ⟨hd d h, (hr d h).2.2.2⟩)
    (rowError a b q c P (fun n => arcBot a b j n) (fun n => arcTop a b j n))]
  exact add_le_add
    (rowError_total ha hb hab hq hD
      (twistPairs_mem (fun d h => ⟨(hr d h).1, (hr d h).2.2.2⟩))
      hy hc hA hl hpow hp hlog
      (fun n _ => (arc_bounds (hq.trans_le hy) hj n).1)
      (fun n _ => (arc_bounds (hq.trans_le hy) hj n).2))
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) he (abs_nonneg _) (by positivity))

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
