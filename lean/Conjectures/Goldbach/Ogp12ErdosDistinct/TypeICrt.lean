import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIDyadic
import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIRows

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares (saw)
noncomputable section

def arcTop (j n : ℕ) : ℤ := Nat.sqrt (j - n ^ 2)

def arcBot (j n : ℕ) : ℤ := if n ^ 2 ≤ j then -arcTop j n - 1 else 0

lemma arc_order (j n : ℕ) : arcBot j n ≤ arcTop j n := by
  unfold arcBot arcTop; split <;> omega

lemma arc_iff (j n : ℕ) (m : ℤ) : m ∈ Ioc (arcBot j n) (arcTop j n) ↔ normSq (n, m) ≤ j := by
  rw [mem_Ioc, normSq_eq]
  change _ ↔ n ^ 2 + m.natAbs ^ 2 ≤ j
  by_cases h : n ^ 2 ≤ j
  · rw [arcBot, ite_eq_left h, ← Nat.le_sub_iff_add_le' h, arcTop, ← Nat.le_sqrt']
    omega
  · simp [arcBot, arcTop, h, Nat.sub_eq_zero_of_le (le_of_not_ge h)]; omega

lemma arc_bounds {j Y : ℕ} (hy : 0 < Y) (hj : j.sqrt ≤ Y) (n : ℕ) :
    |(arcBot j n : ℝ)| ≤ 2 * Y ∧ |(arcTop j n : ℝ)| ≤ 2 * Y := by
  have hu := (Nat.sqrt_le_sqrt (Nat.sub_le j (n ^ 2))).trans hj
  unfold arcBot arcTop
  split <;> rw [abs_le, abs_le] <;> exact_mod_cast (by omega)

def modRow (j q n v : ℕ) := (Ioc (arcBot j n) (arcTop j n)).filter fun m => Int.ModEq q m v

def fullDisk (P : Finset ℕ) (j q c : ℕ) := (pairs (j : ℝ) q c).filter fun z => z.1 ∈ P

lemma disk_mem {P : Finset ℕ} {j q c n : ℕ} {m : ℤ} :
    (n, m) ∈ fullDisk P j q c ↔ n ∈ P ∧ 1 ≤ n ∧ normSq (n, m) ≤ j ∧ Nat.ModEq q (normSq (n, m)) c := by
  rw [fullDisk, mem_filter, mem_pairs, Nat.floor_natCast, and_comm]; rfl

theorem disk_rows {P : Finset ℕ} {q : ℕ} (hq : 0 < q) (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q)
    (j c : ℕ) (f : ℕ × ℤ → ℝ) :
    ∑ z ∈ fullDisk P j q c, f z =
      ∑ n ∈ P, ∑ v ∈ conicSection q c n, ∑ m ∈ modRow j q n v, f (n, m) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to (fun z hz => (mem_filter.mp hz).2 :
    ∀ z ∈ fullDisk P j q c, z.1 ∈ P)]
  refine sum_congr rfl fun n hn => ?_
  let S := (fullDisk P j q c).filter fun z => z.1 = n
  let V := fun z : ℕ × ℤ => (z.2 : ZMod q).val
  have hm : ∀ z ∈ S, V z ∈ conicSection q c n := by
    rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    change r = n at he; subst r
    have hv := ZMod.val_lt (m : ZMod q)
    refine mem_filter.mpr ⟨mem_range.mpr hv, mem_solutions.mpr ⟨⟨Nat.mod_lt _ hq, hv⟩,
      (Nat.mod_modEq n q).gcd_eq.trans (hp n hn).2, ?_⟩⟩
    exact (typeICode_norm (q := q) (n, m)).trans (disk_mem.mp hz).2.2.2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv, hc⟩ := mem_filter.mp hv
  have hlt := mem_range.mp hv
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm, he⟩ := mem_filter.mp hm
    have her : typeICode q (n, m) = (n % q, v) := (typeICode_eq hlt).mpr ⟨rfl, he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨disk_mem.mpr ⟨hn, (hp n hn).1, (arc_iff _ _ _).mp hm, ?_⟩,
      rfl⟩, congrArg Prod.snd her⟩
    unfold Nat.ModEq
    rw [← typeICode_norm, her]; exact (mem_solutions.mp hc).2.2
  · rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz, hr⟩ := mem_filter.mp hz
    change r = n at hr; subst r
    exact mem_filter.mpr ⟨(arc_iff _ _ _).mpr (disk_mem.mp hz).2.2.1,
      ((typeICode_eq (z := (n, m)) (r := (n % q, v)) hlt).mp (Prod.ext rfl he)).2⟩
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp (mem_filter.mp hz).1).2.symm rfl

def crtPoint (q d a n v : ℕ) : ℤ :=
  (d : ℤ) * (((d : ZMod q)⁻¹).val : ℤ) * v - ((d : ℤ) - a) * q * n

lemma crtPoint_iff {q d : ℕ} [NeZero q] (hc : d.Coprime q) (a n v : ℕ) (m : ℤ) :
    Int.ModEq (↑(q * d)) m (crtPoint q d a n v) ↔
      Int.ModEq q m v ∧ residual d (q * a % d) (n, m) = 0 := by
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc.symm),
    ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff,
    crtPoint, residual, sub_eq_zero]
  have hu := (ZMod.isUnit_iff_coprime d q).mpr hc
  push_cast
  simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_mod,
    ZMod.mul_inv_of_unit _ hu, one_mul, zero_mul, mul_zero, sub_zero]
  exact and_congr_right' (by rw [Nat.cast_mul]; ring_nf)

lemma crtPoint_shift {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (a n v : ℕ) (x : ℤ) :
    ((x : ℝ) - crtPoint q d a n v) / ((q * d : ℕ) : ℝ) =
      center q (d, a) n v + rowShift q d x := by
  simp only [center, rootSample, rowShift, crtPoint]
  push_cast
  field_simp; ring

theorem residue_saw {Q : ℕ} (hQ : 0 < Q) {x y : ℤ} (hxy : x ≤ y) (b : ℤ) :
    (((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) - ((y : ℝ) - x) / Q =
    saw (((x : ℝ) - b) / Q) - saw (((y : ℝ) - b) / Q) := by
  let lo := ((x : ℚ) - b) / Q
  let hi := ((y : ℚ) - b) / Q
  have hle : lo ≤ hi := by unfold lo hi; gcongr
  have hh := Int.Ioc_filter_modEq_card x y (Int.natCast_pos.mpr hQ) b
  change ((_:ℕ):ℤ) = max (⌊hi⌋ - ⌊lo⌋) 0 at hh
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hh
  have he : (((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) =
      (⌊(hi : ℝ)⌋ : ℝ) - (⌊(lo : ℝ)⌋ : ℝ) := by
    rw [Rat.floor_cast, Rat.floor_cast]; exact_mod_cast hh
  unfold hi lo at he
  push_cast at he
  rw [he, saw, saw]; ring

def crtLine (j q d a n v : ℕ) :=
  (modRow j q n v).filter fun m => residual d (q * a % d) (n, m) = 0

lemma crtLine_saw {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q) (j a n v : ℕ) :
    ((crtLine j q d a n v).card : ℝ) - ((arcTop j n : ℝ) - arcBot j n) / ((q * d : ℕ) : ℝ) =
      saw (shiftedCenter q (d, a) (fun n => arcBot j n) n v) -
      saw (shiftedCenter q (d, a) (fun n => arcTop j n) n v) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he := residue_saw (Nat.mul_pos hq hd) (arc_order j n) (crtPoint q d a n v)
  rw [crtPoint_shift hq hd, crtPoint_shift hq hd] at he
  simpa only [crtLine, modRow, filter_filter, crtPoint_iff hc, shiftedCenter] using he

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
