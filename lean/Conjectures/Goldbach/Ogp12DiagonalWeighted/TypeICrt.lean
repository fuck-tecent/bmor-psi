import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDyadic

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares (saw)
noncomputable section

def arcTop (a b j n : ℕ) : ℤ := Nat.sqrt ((j - a * n ^ 2) / b)

def arcBot (a b j n : ℕ) : ℤ := if a * n ^ 2 ≤ j then -arcTop a b j n - 1 else 0

lemma arc_order (a b j n : ℕ) : arcBot a b j n ≤ arcTop a b j n := by
  unfold arcBot arcTop; split <;> omega

lemma arc_iff {a b : ℕ} (hb : 0 < b) (j n : ℕ) (m : ℤ) :
    m ∈ Ioc (arcBot a b j n) (arcTop a b j n) ↔ normSq a b (n, m) ≤ j := by
  rw [mem_Ioc, normSq_eq]
  change _ ↔ a * n ^ 2 + b * m.natAbs ^ 2 ≤ j
  by_cases h : a * n ^ 2 ≤ j
  · rw [arcBot, ite_eq_left h, ← Nat.le_sub_iff_add_le' h, mul_comm b,
      ← Nat.le_div_iff_mul_le hb, arcTop, ← Nat.le_sqrt']
    omega
  · simp [arcBot, arcTop, h, Nat.sub_eq_zero_of_le (le_of_not_ge h)]; omega

lemma arc_bounds {a b j Y : ℕ} (hy : 0 < Y) (hj : j.sqrt ≤ Y) (n : ℕ) :
    |(arcBot a b j n : ℝ)| ≤ 2 * Y ∧ |(arcTop a b j n : ℝ)| ≤ 2 * Y := by
  have hu : Nat.sqrt ((j - a * n ^ 2) / b) ≤ Y :=
    (Nat.sqrt_le_sqrt ((Nat.div_le_self _ _).trans (Nat.sub_le j (a * n ^ 2)))).trans hj
  unfold arcBot arcTop
  split <;> rw [abs_le, abs_le] <;> exact_mod_cast (by omega)

def modRow (a b j q n v : ℕ) : Finset ℤ :=
  (Ioc (arcBot a b j n) (arcTop a b j n)).filter fun m => Int.ModEq q m v

def fullDisk (a b : ℕ) (P : Finset ℕ) (j q c : ℕ) : Finset (ℕ × ℤ) :=
  (pairs a b (j : ℝ) q c).filter fun z => z.1 ∈ P

lemma disk_mem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {j q c n : ℕ} {m : ℤ} :
    (n, m) ∈ fullDisk a b P j q c ↔
      n ∈ P ∧ 1 ≤ n ∧ normSq a b (n, m) ≤ j ∧ Nat.ModEq q (normSq a b (n, m)) c := by
  rw [fullDisk, mem_filter, mem_pairs, Nat.floor_natCast]
  constructor
  · rintro ⟨⟨h1, _, _, _, h5, h6⟩, hnP⟩
    exact ⟨hnP, h1, h5, h6⟩
  · rintro ⟨hnP, h1, h5, h6⟩
    have hn_le : n ≤ j := by
      have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hns := h5
      rw [normSq_eq] at hns
      nlinarith
    have hm_le : m.natAbs ≤ j := by
      have hsq : m.natAbs ≤ m.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m.natAbs
      have hns := h5
      rw [normSq_eq] at hns
      nlinarith
    exact ⟨⟨h1, hn_le, by omega, by omega, h5, h6⟩, hnP⟩

private def crtCode (q : ℕ) (z : ℕ × ℤ) : ℕ × ℕ := (z.1 % q, (z.2 : ZMod q).val)

private lemma crtCode_norm {a b q : ℕ} [NeZero q] (z : ℕ × ℤ) :
    form a b (crtCode q z).1 (crtCode q z).2 % q = normSq a b z % q := by
  change Nat.ModEq q _ _
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [cast_normSq, crtCode, form, ZMod.natCast_mod]

private lemma crtCode_eq {q : ℕ} [NeZero q] {z : ℕ × ℤ} {r : ℕ × ℕ} (hr : r.2 < q) :
    crtCode q z = r ↔ z.1 % q = r.1 ∧ Int.ModEq q z.2 r.2 := by
  rw [crtCode, Prod.ext_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact and_congr_right' ⟨fun h => by rw [← h, ZMod.natCast_zmod_val],
    fun h => by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hr]⟩

theorem disk_rows {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n ∈ P, 1 ≤ n ∧ n.Coprime q) (j c : ℕ) (f : ℕ × ℤ → ℝ) :
    ∑ z ∈ fullDisk a b P j q c, f z =
      ∑ n ∈ P, ∑ v ∈ conicSection a b q c n, ∑ m ∈ modRow a b j q n v, f (n, m) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to (fun z hz => (mem_filter.mp hz).2 :
    ∀ z ∈ fullDisk a b P j q c, z.1 ∈ P)]
  refine sum_congr rfl fun n hn => ?_
  let S := (fullDisk a b P j q c).filter fun z => z.1 = n
  let V := fun z : ℕ × ℤ => (z.2 : ZMod q).val
  have hm : ∀ z ∈ S, V z ∈ conicSection a b q c n := by
    rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    change r = n at he; subst r
    have hv := ZMod.val_lt (m : ZMod q)
    refine mem_filter.mpr ⟨mem_range.mpr hv, mem_solutions.mpr ⟨⟨Nat.mod_lt _ hq, hv⟩,
      (Nat.mod_modEq n q).gcd_eq.trans (hp n hn).2, ?_⟩⟩
    exact (crtCode_norm (a := a) (b := b) (q := q) (n, m)).trans
      ((disk_mem ha hb).mp hz).2.2.2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv, hc⟩ := mem_filter.mp hv
  have hlt := mem_range.mp hv
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm, he⟩ := mem_filter.mp hm
    have her : crtCode q (n, m) = (n % q, v) := (crtCode_eq hlt).mpr ⟨rfl, he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(disk_mem ha hb).mpr
      ⟨hn, (hp n hn).1, (arc_iff hb _ _ _).mp hm, ?_⟩, rfl⟩, congrArg Prod.snd her⟩
    unfold Nat.ModEq
    rw [← crtCode_norm (a := a) (b := b), her]; exact (mem_solutions.mp hc).2.2
  · rintro ⟨r, m⟩ hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz, hr⟩ := mem_filter.mp hz
    change r = n at hr; subst r
    exact mem_filter.mpr ⟨(arc_iff hb _ _ _).mpr ((disk_mem ha hb).mp hz).2.2.1,
      ((crtCode_eq (z := (n, m)) (r := (n % q, v)) hlt).mp (Prod.ext rfl he)).2⟩
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp (mem_filter.mp hz).1).2.symm rfl

def crtPoint (q d r n v : ℕ) : ℤ :=
  (d : ℤ) * (((d : ZMod q)⁻¹).val : ℤ) * v - ((d : ℤ) - r) * q * n

lemma crtPoint_iff {q d : ℕ} [NeZero q] (hc : d.Coprime q) (r n v : ℕ) (m : ℤ) :
    Int.ModEq (↑(q * d)) m (crtPoint q d r n v) ↔
      Int.ModEq q m v ∧ residual d (q * r % d) (n, m) = 0 := by
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc.symm),
    ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff,
    crtPoint, residual, sub_eq_zero]
  have hu := (ZMod.isUnit_iff_coprime d q).mpr hc
  push_cast
  simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_mod,
    ZMod.mul_inv_of_unit _ hu, one_mul, zero_mul, mul_zero, sub_zero]
  exact and_congr_right' (by rw [Nat.cast_mul]; ring_nf)

lemma crtPoint_shift {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (r n v : ℕ) (x : ℤ) :
    ((x : ℝ) - crtPoint q d r n v) / ((q * d : ℕ) : ℝ) =
      center q (d, r) n v + rowShift q d x := by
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
  change ((_ : ℕ) : ℤ) = max (⌊hi⌋ - ⌊lo⌋) 0 at hh
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hh
  have he : (((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) =
      (⌊(hi : ℝ)⌋ : ℝ) - (⌊(lo : ℝ)⌋ : ℝ) := by
    rw [Rat.floor_cast, Rat.floor_cast]; exact_mod_cast hh
  unfold hi lo at he
  push_cast at he
  rw [he, saw, saw]; ring

lemma interval_residue_le {Q : ℕ} (hQ : 0 < Q) (x y b : ℤ) (hxy : x ≤ y) :
    |(((Ioc x y).filter fun m => Int.ModEq Q m b).card : ℝ) - ((y : ℝ) - x) / Q| ≤ 1 := by
  rw [residue_saw hQ hxy b, saw, saw, abs_le]
  have h1 := Int.floor_le (((x : ℝ) - b) / Q)
  have h2 := Int.lt_floor_add_one (((x : ℝ) - b) / Q)
  have h3 := Int.floor_le (((y : ℝ) - b) / Q)
  have h4 := Int.lt_floor_add_one (((y : ℝ) - b) / Q)
  constructor <;> linarith

def crtLine (a b j q d r n v : ℕ) : Finset ℤ :=
  (modRow a b j q n v).filter fun m => residual d (q * r % d) (n, m) = 0

lemma crtLine_saw {a b q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q) (j r n v : ℕ) :
    ((crtLine a b j q d r n v).card : ℝ) - ((arcTop a b j n : ℝ) - arcBot a b j n) / ((q * d : ℕ) : ℝ) =
      saw (shiftedCenter q (d, r) (fun n => arcBot a b j n) n v) -
      saw (shiftedCenter q (d, r) (fun n => arcTop a b j n) n v) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he := residue_saw (Nat.mul_pos hq hd) (arc_order a b j n) (crtPoint q d r n v)
  rw [crtPoint_shift hq hd, crtPoint_shift hq hd] at he
  simpa only [crtLine, modRow, filter_filter, crtPoint_iff hc, shiftedCenter] using he

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
