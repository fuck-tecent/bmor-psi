import Conjectures.Goldbach.Ogp12FiWeighted.TypeICrt
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIConvolution

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset
noncomputable section

def twistRoot (q d ν : ℕ) := ((q : ZMod d)⁻¹ * (ν : ZMod d)).val

lemma twistRoot_mod {d q : ℕ} (hd : 0 < d) (hc : d.Coprime q) {ν : ℕ} (hν : ν ∈ rootSet d) :
    q * twistRoot q d ν % d = ν := by
  let : NeZero d := ⟨hd.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime q d).mpr hc.symm
  have he : (q * twistRoot q d ν : ℕ) ≡ ν [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, twistRoot, ZMod.natCast_zmod_val,
      ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  exact Eq.trans he (Nat.mod_eq_of_lt ((root_iff _ _).mp hν).1)

def twistPairs (q : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D.sigma rootSet).image fun z => (z.1, twistRoot q z.1 z.2)

lemma twistPairs_sum {q : ℕ} {D : Finset ℕ} (hd : ∀ d ∈ D, 0 < d ∧ d.Coprime q) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ twistPairs q D, f p = ∑ d ∈ D, ∑ ν ∈ rootSet d, f (d, twistRoot q d ν) := by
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

lemma twistPairs_mem {q N : ℕ} {D : Finset ℕ} (hd : ∀ d ∈ D, d ∈ Icc 1 N ∧ d.Coprime q) :
    ∀ p ∈ twistPairs q D, p.1 ∈ Icc 1 N ∧ p.2 < p.1 ∧ p.1 ∣ (q * p.2) ^ 2 + 1 := by
  intro p hp
  obtain ⟨⟨d, a⟩, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨hd', ha⟩ := mem_sigma.mp hz
  obtain ⟨hn, hc⟩ := hd d hd'
  have h0 := (mem_Icc.mp hn).1
  let : NeZero d := ⟨by omega⟩
  refine ⟨hn, ZMod.val_lt _, ?_⟩
  change d ∣ (q * twistRoot q d a) ^ 2 + 1
  have hh : Nat.ModEq d (q * twistRoot q d a) a := (twistRoot_mod h0 hc ha).trans
    (Nat.mod_eq_of_lt ((root_iff _ _).mp ha).1).symm
  apply (((hh.pow 2).add_right 1).dvd_iff dvd_rfl).mpr
  simpa [form, add_comm] using Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp ha).2

def endpointError (j q c : ℕ) (P : Finset ℕ) := rowFunctional q c P fun n v =>
  ((arcTop j n : ℝ) - arcBot j n) / q - (modRow j q n v).card

def diskMode (P : Finset ℕ) (j q c d : ℕ) := ∑ z ∈ fullDisk P j q c, Real.log z.1 * modes d z

lemma diskRoot_mode {P : Finset ℕ} {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q) (j c : ℕ) {ν : ℕ} (hν : ν ∈ rootSet d) [NeZero d] :
    (∑ z ∈ fullDisk P j q c, Real.log z.1 * oscillation (residual d ν z)) =
      sawRow q c P (d, twistRoot q d ν) (fun n => arcBot j n) -
      sawRow q c P (d, twistRoot q d ν) (fun n => arcTop j n) + endpointError j q c P / d := by
  rw [disk_rows hq hp]
  unfold sawRow endpointError rowFunctional
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun v hv => ?_
  have he : (∑ m ∈ modRow j q n v, oscillation (residual d ν (n, m))) =
      ((crtLine j q d (twistRoot q d ν) n v).card : ℝ) - (modRow j q n v).card / (d : ℝ) := by
    rw [crtLine, twistRoot_mod hd hc hν, ← sum_boole]
    simp_rw [character_indicator]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]; ring
  rw [← mul_sum, he, ← mul_sub, ← crtLine_saw hq hd hc, Nat.cast_mul]
  ring

lemma diskMode_bound {P : Finset ℕ} {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q) (j c : ℕ) :
    |diskMode P j q c d| ≤ (∑ ν ∈ rootSet d, rowError q c P (fun n => arcBot j n)
      (fun n => arcTop j n) (d, twistRoot q d ν)) + 2 * (tau d / d) * |endpointError j q c P| := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [diskMode]
  simp only [modes, dite_eq_right hd.ne', mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (ν : ℕ) (hν : ν ∈ rootSet d) := (diskRoot_mode hq hd hc hp j c hν)
  refine le_trans (b := ∑ ν ∈ rootSet d, (rowError q c P (fun n => arcBot j n)
    (fun n => arcTop j n) (d, twistRoot q d ν) + |endpointError j q c P / d|)) ?_ ?_
  · refine sum_le_sum fun ν hν => ?_
    rw [hh ν hν]; exact abs_add_le _ _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, abs_div, Nat.abs_cast]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (roots_divisor_bound hd)
    (by positivity : 0 ≤ |endpointError j q c P| / d)).trans_eq (by ring)

def diskCost (q D Y : ℕ) (A L : ℝ) := ((Nat.log 2 D : ℝ) + 1) *
  (6100000 * rangeCost q Y A L) + 2 * (1 + Real.log D) ^ 2 * (2 * Y * tau q * L)

set_option maxHeartbeats 600000 in
theorem fullDisk_bound {P : Finset ℕ} {q c D Y j : ℕ} (hq : 0 < q) (hD : 0 < D) (hj : j.sqrt ≤ Y)
    {R : Finset ℕ} (hr : ∀ d ∈ R, d ∈ Icc 1 D ∧ d.Coprime q)
    (hy : q ≤ Y) (hc : c.Coprime q) {A L : ℝ} (ha : 1 ≤ A) (hl : 0 ≤ L)
    (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hcop : ∀ n ∈ P, n.Coprime q) (hlog : ∀ n ∈ P, |Real.log n| ≤ L) :
    ∑ d ∈ R, |diskMode P j q c d| ≤ diskCost q D Y A L := by
  have hd (d : ℕ) (hd : d ∈ R) := (mem_Icc.mp (hr d hd).1).1
  have hpc (n : ℕ) (hn : n ∈ P) := And.intro (hp n hn).1.pos (hcop n hn)
  have he : |endpointError j q c P| ≤ 2 * Y * tau q * L := by
    refine rowFunctional_bound hq hy hc (fun n hn => (hp n hn).2.2) hl hlog ?_
    intro n _ v _
    rw [abs_sub_comm]; exact interval_residue_bound hq _ _ _ (arc_order j n)
  have ht : ∑ d ∈ R, tau d / d ≤ (1 + Real.log D) ^ 2 := by
    have hsub : R ⊆ Icc 1 D := fun d hd => (hr d hd).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    simpa using harmonic_majorant hD 1
  refine (sum_le_sum (fun d h => diskMode_bound hq (hd d h) (hr d h).2 hpc j c)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← twistPairs_sum (q := q)
    (fun d h => ⟨hd d h, (hr d h).2⟩) (rowError q c P (fun n => arcBot j n) (fun n => arcTop j n))]
  exact add_le_add (rowError_total hq hD (twistPairs_mem hr) hy hc ha hl hpow hp hlog
    (fun n _ => (arc_bounds (hq.trans_le hy) hj n).1) (fun n _ => (arc_bounds (hq.trans_le hy) hj n).2))
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) he (abs_nonneg _) (by positivity))

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
