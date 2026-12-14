import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.MicroTables3

namespace PrimeAP.TileEdges3
open Finset PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.LaneTools PrimePowerAP.TileEdges PrimePowerAP.BinTransfer
open PrimeAP.MicroTables3

def lowMicro3 : ℕ → ℕ
  | 3 => low21
  | 5 => low20
  | 7 => TileEdges.lowMicro 9
  | 11 => TileEdges.lowMicro 9
  | 13 => TileEdges.lowMicro 9
  | 17 => TileEdges.lowMicro 25
  | 19 => TileEdges.lowMicro 25
  | 23 => TileEdges.lowMicro 25
  | _ => TileEdges.lowMicro 49

def highMicro3 : ℕ → ℕ
  | 3 => high21
  | 5 => high20
  | 7 => TileEdges.highMicro 9
  | 11 => TileEdges.highMicro 9
  | 13 => TileEdges.highMicro 9
  | 17 => TileEdges.highMicro 25
  | 19 => TileEdges.highMicro 25
  | 23 => TileEdges.highMicro 25
  | _ => TileEdges.highMicro 49

theorem low_spec3 {q : ℕ} (hm : Good q) :
    lowMicro3 q = packed 384 256 (fun i => (atIndex (seed q) i).1) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact low21_spec
  · exact low20_spec
  · exact TileEdges.low_spec (q := 9) (by decide)
  · exact TileEdges.low_spec (q := 9) (by decide)
  · exact TileEdges.low_spec (q := 9) (by decide)
  · exact TileEdges.low_spec (q := 25) (by decide)
  · exact TileEdges.low_spec (q := 25) (by decide)
  · exact TileEdges.low_spec (q := 25) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)
  · exact TileEdges.low_spec (q := 49) (by decide)

theorem high_spec3 {q : ℕ} (hm : Good q) :
    highMicro3 q = packed 384 256 (fun i => (atIndex (seed q) i).2) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact high21_spec
  · exact high20_spec
  · exact TileEdges.high_spec (q := 9) (by decide)
  · exact TileEdges.high_spec (q := 9) (by decide)
  · exact TileEdges.high_spec (q := 9) (by decide)
  · exact TileEdges.high_spec (q := 25) (by decide)
  · exact TileEdges.high_spec (q := 25) (by decide)
  · exact TileEdges.high_spec (q := 25) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)
  · exact TileEdges.high_spec (q := 49) (by decide)

set_option maxHeartbeats 0 in
private theorem micro_cap_r (s : ℕ)
    (hs : s = seed2097152 ∨ s = seed1048576 ∨ s = seed524288 ∨ s = seed262144 ∨ s = seed131072) :
    ∀ k : Fin 256, scale ≤ (atIndex s k).1 ∧ (atIndex s k).2 ≤ 2 ^ 161 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem micro_bounds3 {q i : ℕ} (hm : Good q) (hi : i < 256) :
    scale ≤ (atIndex (seed q) i).1 ∧ (atIndex (seed q) i).2 ≤ 2 ^ 161 := by
  have hs : seed q = seed2097152 ∨ seed q = seed1048576 ∨ seed q = seed524288 ∨
      seed q = seed262144 ∨ seed q = seed131072 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [seed]
  exact micro_cap_r (seed q) hs ⟨i, hi⟩

private theorem rounded_model3 (micro x : ℕ) :
    rounded micro x = slice 384 256 320 48 (micro * x + ones 384 256 * (2 ^ 320 - 1)) := by
  have hb : roundBias = ones 384 256 * (2 ^ 320 - 1) := by decide +kernel
  have hm : roundMask = mask 384 256 48 := by decide +kernel
  rw [rounded, hb, hm]; rfl

private theorem rounded_eq3 {f : ℕ → ℕ} {micro x : ℕ} (eqn : micro = packed 384 256 f)
    (hx : x ≤ 2 ^ 205) (hf : ∀ i < 256, f i ≤ 2 ^ 161) :
    rounded micro x = packed 384 256 (fun i => ceilProd x (f i)) := by
  have bound (i : ℕ) (hi : i < 256) : f i * x + (2 ^ 320 - 1) ≤ 2 ^ 161 * 2 ^ 205 + (2 ^ 320 - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul (hf i hi) hx) _
  rw [rounded_model3, eqn, pack_scale, constant_eq _ _ _ (by decide), pack_add,
    slice_eq (by decide) _ _ _ (fun i hi => (bound i hi).trans_lt (by decide)) (by decide)]
  apply pack_congr
  intro i hi
  rw [Nat.shiftRight_eq_div_pow, small_mod ((Nat.div_le_div_right (bound i hi)).trans_lt (by decide)),
    ceilProd, Nat.mul_comm x]

private theorem descend_eq3 (s k j : ℕ) (hj : j < 2 ^ k) : descend s k j = atIndex s j := by
  induction k generalizing j with
  | zero =>
    have z : j = 0 := by simpa using hj
    subst j; rw [descend, atIndex]; simp
  | succ k ih =>
    have lo : j / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa only [pow_succ] using hj)
    rw [descend, atIndex, ih _ lo]

def quick3 (s j : ℕ) := if j < 67108864 then descend s 26 j else atIndex s j

theorem quick3_eq (s j : ℕ) : quick3 s j = atIndex s j := by
  rw [quick3]; split_ifs with h
  · exact descend_eq3 _ _ _ h
  · rfl

def passesPair3 (q : ℕ) (p : ℕ × ℕ) :=
  Nat.ble p.2 (2 ^ 205) && (rounded (lowMicro3 q) p.1 == rounded (highMicro3 q) p.2)

def passes3 (q j : ℕ) := passesPair3 q (quick3 (seed q) j)

theorem tileAt3 {q j : ℕ} (hm : Good q)
    {p : ℕ × ℕ} (cp : Covers (rate q) j p) (ok : passesPair3 q p = true) :
    rounded (lowMicro3 q) p.1 = packed 384 256 (fun i => ideal (rate q) (j + i)) := by
  have ordp : p.1 ≤ p.2 := by exact_mod_cast cp.1.trans cp.2
  have ord {i : ℕ} : (atIndex (seed q) i).1 ≤ (atIndex (seed q) i).2 := by
    have c := atIndex_covers (seed_ok hm) i
    exact_mod_cast c.1.trans c.2
  unfold passesPair3 at ok
  obtain ⟨cap, eqn⟩ := Bool.and_eq_true_iff.mp ok
  have up := Nat.ble_eq.mp cap
  have a := rounded_eq3 (low_spec3 hm) (ordp.trans up) (fun i hi => ord.trans (micro_bounds3 hm hi).2)
  have b := rounded_eq3 (high_spec3 hm) up (fun i hi => (micro_bounds3 hm hi).2)
  have same := (a.symm.trans (beq_iff_eq.mp eqn)).trans b
  change rounded (lowMicro3 q) p.1 = _
  rw [a]
  apply pack_congr
  intro i hi
  have eqi := congrArg (lane 384 i) same
  have size {v z : ℕ} (hv : v ≤ 2 ^ 205) (hz : z ≤ 2 ^ 161) : ceilProd v z < 2 ^ 384 := by
    unfold ceilProd
    exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hv hz) _)).trans_lt (by decide)
  rw [lane_word _ _ _ (fun t ht => size (ordp.trans up) (ord.trans (micro_bounds3 hm ht).2)) hi,
    lane_word _ _ _ (fun t ht => size up (micro_bounds3 hm ht).2) hi] at eqi
  exact tight_product cp (atIndex_covers (seed_ok hm) i) eqi

theorem tile_eq3 {q j : ℕ} (hm : Good q) (ok : passes3 q j = true) :
    rounded (lowMicro3 q) (atIndex (seed q) j).1 = packed 384 256 (fun i => ideal (rate q) (j + i)) := by
  apply tileAt3 hm (atIndex_covers (seed_ok hm) j)
  simpa only [passes3, quick3_eq] using ok

theorem terminal3 {q j : ℕ} (hm : Good q) (ok : exactEdge (atIndex (seed q) j) = true) :
    up (atIndex (seed q) j).1 = ideal (rate q) j :=
  terminalAt (atIndex_covers (seed_ok hm) j) ok

private theorem mul_bounded3 {p v : ℕ × ℕ} {a b : Limits} (h : Bounded p a) (g : Bounded v b) :
    Bounded (mul p v) (combine a b) := by
  let E := a.high * b.gap + b.high * a.gap
  have pe : p.1 + (p.2 - p.1) = p.2 := Nat.add_sub_of_le h.1
  have ve : v.1 + (v.2 - v.1) = v.2 := Nat.add_sub_of_le g.1
  have shift : p.2 * v.2 = p.1 * v.1 + p.2 * (v.2 - v.1) + (p.2 - p.1) * v.1 := by
    calc
      _ = p.2 * v.1 + p.2 * (v.2 - v.1) := by rw [← Nat.mul_add, ve]
      _ = (p.1 + (p.2 - p.1)) * v.1 + p.2 * (v.2 - v.1) := by rw [pe]
      _ = _ := by ring
  have err : p.2 * v.2 ≤ p.1 * v.1 + E := by
    have l := Nat.mul_le_mul h.2.1 g.2.2
    have r := Nat.mul_le_mul h.2.2 (g.1.trans g.2.1)
    dsimp only [E]; rw [mul_comm b.high a.gap]; omega
  have hmain := Nat.mul_le_mul h.1 g.1
  have hcap := Nat.mul_le_mul h.2.1 g.2.1
  have sp : 0 < scale := by decide
  have d : (p.2 * v.2 + scale - 1) / scale ≤ (p.1 * v.1 + E + scale) / scale :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ sp] at d
  have plus := Nat.add_div_le_div_add_div_add_one (p.1 * v.1) E scale
  refine ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega), ?_⟩
  change (p.2 * v.2 + scale - 1) / scale - p.1 * v.1 / scale ≤ E / scale + 2
  exact Nat.sub_le_of_le_add (d.trans ((Nat.add_le_add_right plus 1).trans_eq (by omega)))

private theorem index_bounded3 (s k j : ℕ) (hj : j < 2 ^ k) : Bounded (atIndex s j) (limits s k) := by
  induction k generalizing j with
  | zero =>
    have z : j = 0 := by simpa using hj
    subst j; rw [atIndex]; simp [Bounded, limits, Edges.one]
  | succ k ih =>
    let b := limits s k
    let l := combine b b
    let r := combine l ⟨s + 1, 1⟩
    have half : j / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa only [pow_succ] using hj)
    have q := ih _ half
    have even := mul_bounded3 q q
    have odd := mul_bounded3 even (show Bounded (unit s) ⟨s + 1, 1⟩ by simp [Bounded, unit])
    rw [atIndex]
    split_ifs with z parity
    · exact ⟨le_rfl, le_max_left .., Nat.zero_le _⟩
    · exact ⟨even.1, even.2.1.trans ((le_max_left l.high r.high).trans (le_max_right ..)),
        even.2.2.trans (le_max_left l.gap r.gap)⟩
    · exact ⟨odd.1, odd.2.1.trans ((le_max_right l.high r.high).trans (le_max_right ..)),
        odd.2.2.trans (le_max_right l.gap r.gap)⟩

theorem index_gap3 {q j : ℕ} (hm : Good q) (hj : j < 2 ^ (depth q)) :
    (atIndex (seed q) j).2 ≤ (atIndex (seed q) j).1 + buffer := by
  have h := (index_bounded3 (seed q) (depth q) j hj).2.2
  have maxGap : (limits (seed q) (depth q)).gap ≤ buffer := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  omega

def buffered3 (q j : ℕ) :=
  let p := quick3 (seed q) j
  Nat.ble buffer p.1 && Nat.ble (p.2 + buffer) (2 ^ 205) &&
    (rounded (lowMicro3 q) (p.1 - buffer) == rounded (highMicro3 q) (p.2 + buffer))

private theorem cross3 {R : ℕ+} {j i : ℕ} {a b v : ℕ × ℕ}
    (ha : Covers R j a) (hb : Covers R i b) (hv : Covers R (j + i) v) :
    a.1 * b.1 ≤ scale * v.2 ∧ scale * v.1 ≤ a.2 * b.2 := by
  have sp : 0 < (scale : ℝ) := by norm_num
  have id : ((scale : ℝ) * Real.exp ((j : ℝ) / (R : ℕ))) * ((scale : ℝ) * Real.exp ((i : ℝ) / (R : ℕ))) =
      scale * ((scale : ℝ) * Real.exp (((j + i : ℕ) : ℝ) / (R : ℕ))) := by
    rw [Nat.cast_add, add_div, Real.exp_add]; ring
  have low := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b.1) (mul_nonneg sp.le (Real.exp_pos _).le)
  have high := mul_le_mul ha.2 hb.2 (mul_nonneg sp.le (Real.exp_pos _).le) (Nat.cast_nonneg a.2)
  rw [id] at low high
  exact ⟨by exact_mod_cast low.trans (mul_le_mul_of_nonneg_left hv.2 sp.le),
    by exact_mod_cast (mul_le_mul_of_nonneg_left hv.1 sp.le).trans high⟩

private theorem buffered_point3 {L U m M v V : ℕ} (pl : buffer ≤ L) (ml : scale ≤ m) (mh : scale ≤ M)
    (gap : V ≤ v + buffer) (low : L * m ≤ scale * V) (hi : scale * v ≤ U * M) :
    (L - buffer) * m ≤ scale * v ∧ scale * V ≤ (U + buffer) * M := by
  have one := Nat.mul_le_mul_left buffer ml
  have two := Nat.mul_le_mul_left buffer mh
  have up := Nat.mul_le_mul_left scale gap
  have left : (L - buffer) * m + buffer * m = L * m := by rw [← Nat.add_mul, Nat.sub_add_cancel pl]
  rw [Nat.mul_add, Nat.mul_comm scale buffer] at up
  rw [Nat.add_mul]
  omega

private theorem ceil_squeeze3 {l m v V h M : ℕ} (ltop : l * m ≤ scale * v) (utop : scale * V ≤ h * M)
    (ord : v ≤ V) (same : ceilProd l m = ceilProd h M) : exactEdge (v, V) = true := by
  have S : scale * scale = 2 ^ 320 := by decide
  have ceille (x y n : ℕ) : ceilProd x y ≤ n ↔ x * y ≤ n * 2 ^ 320 := by
    unfold ceilProd; norm_num1; omega
  have L : ceilProd l m ≤ up v := by
    apply (ceille ..).mpr
    have u := (up_le v (up v)).mp le_rfl
    calc
      _ ≤ scale * v := ltop
      _ ≤ scale * (up v * scale) := Nat.mul_le_mul_left _ u
      _ = up v * 2 ^ 320 := by rw [← S]; ring
  have U : up V ≤ ceilProd h M := by
    apply (up_le ..).mpr
    apply Nat.le_of_mul_le_mul_left (c := scale) _ (by decide : 0 < scale)
    calc
      _ ≤ h * M := utop
      _ ≤ ceilProd h M * 2 ^ 320 := (ceille ..).mp le_rfl
      _ = _ := by rw [← S]; ring
  have order : up v ≤ up V := Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right ord _) _)
  exact beq_iff_eq.mpr (Nat.le_antisymm order (U.trans (same ▸ L)))

theorem buffered_exact3 {q j i : ℕ} (hm : Good q) (hi : i < 256)
    (size : j + i < 2 ^ (depth q)) (ok : buffered3 q j = true) :
    exactEdge (atIndex (seed q) (j + i)) = true := by
  let p := atIndex (seed q) j
  let b := atIndex (seed q) i
  let v := atIndex (seed q) (j + i)
  have cp := atIndex_covers (seed_ok hm) j
  have cb := atIndex_covers (seed_ok hm) i
  have cv := atIndex_covers (seed_ok hm) (j + i)
  have ord : p.1 ≤ p.2 := by exact_mod_cast cp.1.trans cp.2
  have mOrd (t : ℕ) : (atIndex (seed q) t).1 ≤ (atIndex (seed q) t).2 := by
    have h := atIndex_covers (seed_ok hm) t
    exact_mod_cast h.1.trans h.2
  simp only [buffered3, quick3_eq, Bool.and_eq_true_iff, Nat.ble_eq, beq_iff_eq] at ok
  obtain ⟨⟨pl, ph⟩, eqn⟩ := ok
  have lh : p.1 - buffer ≤ 2 ^ 205 := (Nat.sub_le ..).trans (ord.trans ((Nat.le_add_right ..).trans ph))
  have al := rounded_eq3 (low_spec3 hm) lh (fun t ht => (mOrd t).trans (micro_bounds3 hm ht).2)
  have au := rounded_eq3 (high_spec3 hm) ph (fun t ht => (micro_bounds3 hm ht).2)
  have h := congrArg (lane 384 i) ((al.symm.trans eqn).trans au)
  have cap {x y : ℕ} (hx : x ≤ 2 ^ 205) (hy : y ≤ 2 ^ 161) : ceilProd x y < 2 ^ 384 := by
    unfold ceilProd; exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hx hy) _)).trans_lt (by decide)
  rw [lane_word _ _ _ (fun t ht => cap lh ((mOrd t).trans (micro_bounds3 hm ht).2)) hi,
    lane_word _ _ _ (fun t ht => cap ph (micro_bounds3 hm ht).2) hi] at h
  have bounds := cross3 cp cb cv
  have B := buffered_point3 pl (micro_bounds3 hm hi).1 ((micro_bounds3 hm hi).1.trans (mOrd i))
    (index_gap3 hm size) bounds.1 bounds.2
  exact ceil_squeeze3 B.1 B.2 (mOrd (j + i)) h

end PrimeAP.TileEdges3

namespace PrimeAP.FineGeometry3
open Finset PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.LaneTools PrimePowerAP.TileEdges PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.HistBank PrimeAP.TileEdges3

noncomputable def e3 (q j : ℕ) := min HistTile.bound (ideal (rate q) j - 1)

theorem e3_mono (q : ℕ) : Monotone (e3 q) :=
  fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (ideal_mono _ h) 1)

def startBinAt3 (q t : ℕ) := baseBin q + 256 * t
def lastEdge3 (q j : ℕ) := up (quick3 (seed q) (j + 256)).1
def boundaryWord3 (q j : ℕ) := rounded (lowMicro3 q) (quick3 (seed q) j).1 - roundOnes

def cuts3 (q j : ℕ) :=
  let w := boundaryWord3 q j
  bif Nat.ble (lastEdge3 q j) (HistTile.bound + 1) then w else packed 384 256 (fun i => capAt (lane 384 i w))

def valid3 (q t : ℕ) : Bool :=
  let j := startBinAt3 q t
  bif Nat.blt (capBin q) j then true else passes3 q j && exactEdge (quick3 (seed q) (j + 256))

structure Source3 (q : ℕ) where
  anchor : ℕ → ℕ × ℕ
  covers : ∀ t, startBinAt3 q t ≤ capBin q → Covers (rate q) (startBinAt3 q t) (anchor t)

private theorem covers_scale {R1 R2 : ℕ+} {r j : ℕ} {p : ℕ × ℕ} (hr : 0 < r)
    (heq : (R2 : ℕ) = r * (R1 : ℕ)) (h : Covers R1 j p) : Covers R2 (r * j) p := by
  have rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have r1p : (0 : ℝ) < (R1 : ℕ) := Nat.cast_pos.mpr R1.2
  have eq : ((r * j : ℕ) : ℝ) / ((R2 : ℕ) : ℝ) = (j : ℝ) / ((R1 : ℕ) : ℝ) := by
    rw [heq]; push_cast; field_simp
  simpa only [Covers, eq] using h

private abbrev step20_256 : ℕ × ℕ := (1461858492813767198399099126990008579667512993126, 1461858492813767198399099126990008579667512993638)
private theorem step20_256_ok : step20_256 = atIndex seed1048576 256 := by decide +kernel

private abbrev step21_256 : ℕ × ℕ := (1461680054181969994179379447742714308142499014799, 1461680054181969994179379447742714308142499015310)
private abbrev step21_512 : ℕ × ℕ := (1461858492813767198399099126990008579667512993126, 1461858492813767198399099126990008579667512994150)
private abbrev step21_768 : ℕ × ℕ := (1462036953228953473681765418404470702066700916846, 1462036953228953473681765418404470702066700918382)
private theorem step21_256_ok : step21_256 = atIndex seed2097152 256 := by decide +kernel
private theorem step21_512_ok : step21_512 = atIndex seed2097152 512 := by decide +kernel
private theorem step21_768_ok : step21_768 = atIndex seed2097152 768 := by decide +kernel

def source20 : Source3 5 where
  anchor t :=
    let base := FineGeometry.Nine.source.anchor (t >>> 1)
    if (t &&& 1) == 0 then base else Edges.mul base step20_256
  covers t hb := by
    have hr : rate 5 = ⟨1048576, by decide⟩ := rfl
    have hbb : baseBin 5 = 3943904 := rfl
    have hcb : capBin 5 = 21729919 := rfl
    have hdiv : t >>> 1 = t / 2 := Nat.shiftRight_eq_div_pow t 1
    have hmod : t &&& 1 = Nat.mod t 2 := Nat.and_two_pow_sub_one_eq_mod t 1
    have h9 : HistBank.startBinAt 9 (t / 2) ≤ Mesh.capBin 9 := by
      unfold startBinAt3 at hb; unfold HistBank.startBinAt; rw [hbb, hcb] at hb
      change 1971952 + 256 * (t / 2) ≤ 10864959; omega
    have c9 := FineGeometry.Nine.source.covers (t / 2) h9
    have c20 := covers_scale (R2 := ⟨1048576, by decide⟩) (r := 2) (by decide) (by decide) c9
    have cstep : Covers ⟨1048576, by decide⟩ 256 step20_256 := by
      rw [step20_256_ok]; exact atIndex_covers unit1048576 256
    rw [hr, hdiv, hmod]
    have hlt : Nat.mod t 2 < 2 := Nat.mod_lt t (by decide)
    have hre : 2 * (t / 2) + Nat.mod t 2 = t := Nat.div_add_mod t 2
    by_cases h0 : Nat.mod t 2 = 0
    · simp only [h0, beq_self_eq_true, ite_true]
      have idx : 2 * HistBank.startBinAt 9 (t / 2) = startBinAt3 5 t := by
        unfold HistBank.startBinAt startBinAt3; rw [hbb]; change 2 * (1971952 + 256 * (t / 2)) = _; omega
      exact idx ▸ c20
    · have h1 : Nat.mod t 2 = 1 := by omega
      simp only [h1, show (1 == 0) = false by decide, Bool.false_eq_true, ite_false]
      have idx : 2 * HistBank.startBinAt 9 (t / 2) + 256 = startBinAt3 5 t := by
        unfold HistBank.startBinAt startBinAt3; rw [hbb]; change 2 * (1971952 + 256 * (t / 2)) + 256 = _; omega
      exact idx ▸ mul_covers c20 cstep

def source21 : Source3 3 where
  anchor t :=
    let base := FineGeometry.Nine.source.anchor (t >>> 2)
    let r := t &&& 3
    if r == 0 then base
    else if r == 1 then Edges.mul base step21_256
    else if r == 2 then Edges.mul base step21_512
    else Edges.mul base step21_768
  covers t hb := by
    have hdiv : t >>> 2 = t / 4 := Nat.shiftRight_eq_div_pow t 2
    have hmod : t &&& 3 = Nat.mod t 4 := Nat.and_two_pow_sub_one_eq_mod t 2
    have h9 : HistBank.startBinAt 9 (t / 4) ≤ Mesh.capBin 9 := by
      change 7887808 + 256 * t ≤ 43459838 at hb
      change 1971952 + 256 * (t / 4) ≤ 10864959; omega
    have c9 := FineGeometry.Nine.source.covers (t / 4) h9
    have c21 := covers_scale (R2 := ⟨2097152, by decide⟩) (r := 4) (by decide) (by decide) c9
    have cs1 : Covers ⟨2097152, by decide⟩ 256 step21_256 := by rw [step21_256_ok]; exact atIndex_covers unit2097152 256
    have cs2 : Covers ⟨2097152, by decide⟩ 512 step21_512 := by rw [step21_512_ok]; exact atIndex_covers unit2097152 512
    have cs3 : Covers ⟨2097152, by decide⟩ 768 step21_768 := by rw [step21_768_ok]; exact atIndex_covers unit2097152 768
    have hlt : Nat.mod t 4 < 4 := Nat.mod_lt t (by decide)
    have hre : 4 * (t / 4) + Nat.mod t 4 = t := Nat.div_add_mod t 4
    change Covers ⟨2097152, by decide⟩ (startBinAt3 3 t) _
    dsimp only; rw [hdiv, hmod]
    rcases (by omega : Nat.mod t 4 = 0 ∨ Nat.mod t 4 = 1 ∨ Nat.mod t 4 = 2 ∨ Nat.mod t 4 = 3) with h0 | h1 | h2 | h3
    · simp only [h0, beq_self_eq_true, ite_true]
      have idx : 4 * HistBank.startBinAt 9 (t / 4) = startBinAt3 3 t := by
        unfold HistBank.startBinAt startBinAt3; change 4 * (1971952 + 256 * (t / 4)) = 7887808 + 256 * t; omega
      exact idx ▸ c21
    · simp only [h1, show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      have idx : 4 * HistBank.startBinAt 9 (t / 4) + 256 = startBinAt3 3 t := by
        unfold HistBank.startBinAt startBinAt3; change 4 * (1971952 + 256 * (t / 4)) + 256 = 7887808 + 256 * t; omega
      exact idx ▸ mul_covers c21 cs1
    · simp only [h2, show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ite_false, ite_true]
      have idx : 4 * HistBank.startBinAt 9 (t / 4) + 512 = startBinAt3 3 t := by
        unfold HistBank.startBinAt startBinAt3; change 4 * (1971952 + 256 * (t / 4)) + 512 = 7887808 + 256 * t; omega
      exact idx ▸ mul_covers c21 cs2
    · simp only [h3, show (3 == 0) = false by decide, show (3 == 1) = false by decide,
        show (3 == 2) = false by decide, Bool.false_eq_true, ite_false]
      have idx : 4 * HistBank.startBinAt 9 (t / 4) + 768 = startBinAt3 3 t := by
        unfold HistBank.startBinAt startBinAt3; change 4 * (1971952 + 256 * (t / 4)) + 768 = 7887808 + 256 * t; omega
      exact idx ▸ mul_covers c21 cs3

def checked3 {q : ℕ} (src : Source3 q) (t : ℕ) :=
  let j := startBinAt3 q t
  if j + 256 ≤ capBin q then passesPair3 q (src.anchor t)
  else if j ≤ capBin q then valid3 q t else true

def tile3 {q : ℕ} (src : Source3 q) (t : ℕ) :=
  let j := startBinAt3 q t
  if j + 256 ≤ capBin q then
    compact 8 384 96 (rounded (lowMicro3 q) (src.anchor t).1 - roundOnes)
  else if j ≤ capBin q then compact 8 384 96 (cuts3 q j) else ones 96 256 * HistTile.bound

private theorem live_eq3 {q j : ℕ} (hm : Good q) (hj : j ≤ capBin q) :
    e3 q j = ideal (rate q) j - 1 := by
  have h := (pin_constants hm).2.1
  have cover : ideal (rate q) j ≤ HistTile.bound :=
    (ideal_log (by decide : 0 < HistTile.bound)).2 (h ▸ hj)
  exact min_eq_right (by omega)

private theorem dead_eq3 {q j : ℕ} (hm : Good q) (hj : capBin q < j) : e3 q j = HistTile.bound := by
  apply min_eq_left
  have h := (pin_constants hm).2.1
  have beyond : ¬ideal (rate q) j ≤ HistTile.bound := by
    intro x; have val := (ideal_log (by decide : 0 < HistTile.bound)).1 x
    change j ≤ logBin (rate q) 1000000000 at val; omega
  omega

private theorem ideal_cap3 {q j : ℕ} (hm : Good q) (h : j ≤ capBin q + 256) :
    ideal (rate q) j ≤ 2000000000 := by
  have cut : exactEdge (quick3 (seed q) (capBin q + 256)) = true ∧
      up (quick3 (seed q) (capBin q + 256)).1 ≤ 2000000000 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [quick3_eq] at cut
  have hi := cut.2
  rw [terminal3 hm cut.1] at hi
  exact (ideal_mono _ h).trans hi

private theorem by_le3 {α : Type} (a b : ℕ) (x y : α) :
    (bif Nat.ble a b then x else y) = (if a ≤ b then x else y) := by
  cases e : Nat.ble a b
  · have no : ¬a ≤ b := fun h => Bool.false_ne_true (e.symm.trans (Nat.ble_eq.mpr h))
    simp [no]
  · simp [Nat.ble_eq.mp e]

private theorem capAt_eq3 (x : ℕ) : capAt x = min HistTile.bound x := by
  rw [capAt, by_le3]
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (by omega)).symm

private theorem cuts3_eq {q j : ℕ} (hm : Good q) (h : j ≤ capBin q)
    (tile : passes3 q j = true) (last : exactEdge (atIndex (seed q) (j + 256)) = true) :
    cuts3 q j = packed 384 256 (fun i => e3 q (j + i)) := by
  have next : lastEdge3 q j = ideal (rate q) (j + 256) := by rw [lastEdge3, quick3_eq]; exact terminal3 hm last
  have rawcuts : boundaryWord3 q j = packed 384 256 (fun i => ideal (rate q) (j + i) - 1) := by
    rw [boundaryWord3, quick3_eq, tile_eq3 hm tile, round_ones, ones_eq _ _ (by decide : 0 < 384), pack_sub]
    exact fun i _ => Nat.ceil_pos.mpr (Real.exp_pos _)
  have fit : Fits 384 256 (fun i => ideal (rate q) (j + i) - 1) := by
    intro i hi
    have cap := ideal_cap3 hm (show j + i ≤ capBin q + 256 by omega)
    change ideal (rate q) (j + i) - 1 < 2 ^ 384
    exact (Nat.sub_le _ _).trans_lt (cap.trans_lt (by decide))
  rw [cuts3, rawcuts, next, by_le3]
  split_ifs with hc
  · apply pack_congr; intro i hi
    have mon := ideal_mono (rate q) (show j + i ≤ j + 256 by omega)
    unfold e3; omega
  · apply pack_congr; intro i hi
    rw [lane_word _ _ _ fit hi, capAt_eq3]; rfl

theorem tile3_eq {q : ℕ} (hm : Good q) (src : Source3 q) (t : ℕ) (ok : checked3 src t = true) :
    tile3 src t = packed 96 256 (fun i => e3 q (startBinAt3 q t + i)) := by
  by_cases h : startBinAt3 q t + 256 ≤ capBin q
  · rw [checked3, ite_eq_left h] at ok
    rw [tile3, ite_eq_left h]
    have raw := tileAt3 hm (src.covers t (by omega)) ok
    have one (i : ℕ) (_ : i < 256) : 1 ≤ ideal (rate q) (startBinAt3 q t + i) := Nat.ceil_pos.mpr (Real.exp_pos _)
    have sub : rounded (lowMicro3 q) (src.anchor t).1 - roundOnes = packed 384 256 (fun i => e3 q (startBinAt3 q t + i)) := by
      rw [raw, round_ones, ones_eq _ _ (by decide : 0 < 384), pack_sub _ _ _ _ one]
      exact pack_congr _ _ fun i hi => (live_eq3 hm (by omega)).symm
    exact (congrArg (compact 8 384 96) sub).trans
      (compact_eq 8 384 96 (by decide) (by decide) _ (fun i _ => (min_le_left _ _ : e3 q _ ≤ HistTile.bound).trans_lt (by decide)))
  · rw [checked3, ite_eq_right h] at ok
    rw [tile3, ite_eq_right h]
    by_cases v : startBinAt3 q t ≤ capBin q
    · rw [ite_eq_left v] at ok ⊢
      let j := startBinAt3 q t
      have nv : Nat.blt (capBin q) j = false := Bool.eq_false_iff.mpr
        (fun z => (Nat.not_lt_of_ge v) (Nat.blt_eq.mp z))
      change (bif Nat.blt (capBin q) j then true else passes3 q j && exactEdge (quick3 (seed q) (j + 256))) = true at ok
      rw [nv] at ok
      change (passes3 q j && exactEdge (quick3 (seed q) (j + 256))) = true at ok
      rw [Bool.and_eq_true_iff, quick3_eq] at ok
      exact (congrArg (compact 8 384 96) (cuts3_eq hm v ok.1 ok.2)).trans
        (compact_eq 8 384 96 (by decide) (by decide) _ (fun i _ => (min_le_left _ _ : e3 q _ ≤ HistTile.bound).trans_lt (by decide)))
    · rw [ite_eq_right v, constant_eq _ _ _ (by decide : 0 < 96)]
      exact pack_congr _ _ fun i _ => (dead_eq3 hm (show capBin q < startBinAt3 q t + i by omega)).symm

private def forceN (x : ℕ) {α : Type} (f : ℕ → α) : α :=
  Nat.casesOn x (f 0) (fun j => f (j + 1))

private theorem forceN_eq (x : ℕ) {α : Type} (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl

def collect3 {q : ℕ} (src : Source3 q) : ℕ → ℕ → Bool × ℕ
  | 0, t =>
    if checked3 src t then forceN (tile3 src t) fun w => (true, w)
    else (false, 0)
  | k + 1, t =>
    let n := 1 <<< k
    match collect3 src k t with
    | (false, _) => (false, 0)
    | (true, lw) =>
      match collect3 src k (t + n) with
      | (false, _) => (false, 0)
      | (true, uw) => forceN (lw + (uw <<< (96 * (256 * n)))) fun w => (true, w)

theorem collect3_eq {q : ℕ} (hm : Good q) (src : Source3 q) (k t : ℕ)
    (ok : (collect3 src k t).1 = true) :
    (collect3 src k t).2 = packed 96 (256 * 2 ^ k) (fun i => e3 q (startBinAt3 q t + i)) := by
  induction k generalizing t with
  | zero =>
    unfold collect3 at ok ⊢
    by_cases hc : checked3 src t = true
    · simp only [hc, ite_true, forceN_eq] at ok ⊢
      simpa only [pow_zero, Nat.mul_one] using tile3_eq hm src t hc
    · simp only [hc, ite_false] at ok; exact Bool.noConfusion ok
  | succ k ih =>
    unfold collect3 at ok ⊢
    dsimp only at ok ⊢
    cases hl : collect3 src k t with
    | mk bl lw =>
      cases bl with
      | false => rw [hl] at ok; exact Bool.noConfusion ok
      | true =>
        cases hu : collect3 src k (t + (1 <<< k)) with
        | mk bu uw =>
          cases bu with
          | false => rw [hl, hu] at ok; exact Bool.noConfusion ok
          | true =>
            simp only [forceN_eq, Nat.one_shiftLeft] at ⊢
            have h1 : lw = packed 96 (256 * 2 ^ k) (fun i => e3 q (startBinAt3 q t + i)) := by
              have h := ih t (by rw [hl]); rwa [hl] at h
            have h2 : uw = packed 96 (256 * 2 ^ k) (fun i => e3 q (startBinAt3 q (t + 2 ^ k) + i)) := by
              rw [Nat.one_shiftLeft] at hu
              have h := ih (t + 2 ^ k) (by rw [hu]); rwa [hu] at h
            rw [h1, h2, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 96) ^ (256 * 2 ^ k))]
            have dim : 256 * 2 ^ (k + 1) = 256 * 2 ^ k + 256 * 2 ^ k := by ring
            have ix (i : ℕ) : startBinAt3 q (t + 2 ^ k) + i = startBinAt3 q t + (256 * 2 ^ k + i) := by unfold startBinAt3; ring
            simp only [dim, ix]; exact (Packing.split _ _ _ _).symm

theorem e3_rate {R1 R2 : ℕ+} {r : ℕ} (rpos : 0 < r) (hr : (R1 : ℕ) = r * (R2 : ℕ)) (i : ℕ) :
    min HistTile.bound (ideal R1 (r * i) - 1) = min HistTile.bound (ideal R2 i - 1) := by
  have pos : (0 : ℝ) < r := Nat.cast_pos.mpr rpos
  have qp : (0 : ℝ) < (R2 : ℕ) := Nat.cast_pos.mpr R2.2
  have eqn : ((r * i : ℕ) : ℝ) / ((R1 : ℕ) : ℝ) = (i : ℝ) / ((R2 : ℕ) : ℝ) := by
    rw [hr]; push_cast; field_simp
  simp only [ideal, eqn]

theorem e3_group_from9 {q r : ℕ} (rpos : 0 < r)
    (hr : (Mesh.rate 9 : ℕ) = r * (rate q : ℕ)) (hb : Mesh.baseBin 9 = r * baseBin q) (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (r * t) + r * i) = e3 q (startBinAt3 q t + i) := by
  have idx : HistBank.startBinAt 9 (r * t) + r * i = r * (startBinAt3 q t + i) := by
    unfold HistBank.startBinAt startBinAt3; rw [hb]; ring
  rw [idx]; exact e3_rate rpos hr (startBinAt3 q t + i)

theorem e3_group_to_fine {q r : ℕ} (rpos : 0 < r)
    (hr : (rate q : ℕ) = r * (Mesh.rate 9 : ℕ)) (hb : baseBin q = r * Mesh.baseBin 9) (t i : ℕ) :
    e3 q (startBinAt3 q (r * t) + r * i) = HistTile.e 9 (HistBank.startBinAt 9 t + i) := by
  have idx : startBinAt3 q (r * t) + r * i = r * (HistBank.startBinAt 9 t + i) := by
    unfold HistBank.startBinAt startBinAt3; rw [hb]; ring
  rw [idx]; exact e3_rate rpos hr (HistBank.startBinAt 9 t + i)

end PrimeAP.FineGeometry3

namespace PrimeAP.RefineBand
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.SharedBand PrimePowerAP.RotateRows
open PrimePowerAP.SingleGap PrimeAP.FineGeometry3

theorem payload_split {w s l r : ℕ} (cap : l + r + 49 ≤ w) :
    (payload w s 0 (l + r) &&& ((1 <<< l) - 1) = payload w s 0 l) ∧
    (payload w s 0 (l + r) >>> l = payload w (s + l) 0 r) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      payload_bit (Nat.zero_le _) cap, payload_bit (Nat.zero_le _) (by omega)]
    by_cases h : k < l
    · have h2 : k < l + r := by omega
      simp [h, h2]
    · simp [h]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_shiftRight, payload_bit (Nat.zero_le _) cap, payload_bit (Nat.zero_le _) (by omega)]
    have h1 : l + k < l + r ↔ k < r := by omega
    have h2 : s + (l + k) + 1 = s + l + k + 1 := by omega
    simp [h1, h2]

theorem payload_width_eq {w w' s u : ℕ} (c1 : u + 49 ≤ w) (c2 : u + 49 ≤ w') :
    payload w s 0 u = payload w' s 0 u := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [payload_bit (Nat.zero_le _) c1, payload_bit (Nat.zero_le _) c2]

private def forceR (x : ℕ) {α : Type} (f : ℕ → α) : α :=
  Nat.casesOn x (f 0) (fun j => f (j + 1))

private theorem forceR_eq (x : ℕ) {α : Type} (f : ℕ → α) : forceR x f = f x := by
  cases x <;> rfl

def reachRight (w op amt : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    forceR x fun x =>
    let s := 1 <<< k
    forceR ((amt >>> k) &&& op) fun tag =>
    forceR (x &&& wideMask tag w) fun active =>
    let keep := active - (active &&& wideMask tag s)
    reachRight w op amt k ((x - active) + (keep >>> s))

private theorem div_pow_mul_sub (x s : ℕ) : x - (x &&& (2 ^ s - 1)) = (x >>> s) * 2 ^ s := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  have h := Nat.div_add_mod x (2 ^ s)
  omega

private theorem shiftRight_step {w n k : ℕ} (wp : 0 < w) (hk : 2 ^ k ≤ w) (hk2 : k + 1 ≤ w)
    (amt : ℕ → ℕ) (af : Fits w n amt) (f : ℕ → ℕ) (ff : Fits w n f) :
    let s := 1 <<< k
    let op := ones w n
    let tag := (packed w n amt >>> k) &&& op
    let m := wideMask tag w
    let active := packed w n f &&& m
    let keep := active - (active &&& wideMask tag s)
    (packed w n f - active) + (keep >>> s) =
      packed w n (fun i => if Nat.mod (amt i >>> k) 2 = 1 then f i >>> (2 ^ k) else f i) := by
  dsimp only
  let s := 2 ^ k
  let bit := fun i => Nat.mod (amt i >>> k) 2
  let act := fun i => if bit i = 1 then f i else 0
  let kp := fun i => if bit i = 1 then (f i >>> s) * 2 ^ s else 0
  have sb (i : ℕ) : bit i < 2 := Nat.mod_lt _ (by decide)
  have htag : (packed w n amt >>> k) &&& ones w n = packed w n bit := by
    have e : ones w n = mask w n 1 := by simp [mask]
    rw [e]; exact slice_eq wp k 1 amt af hk2
  have hact : packed w n f &&& wideMask (packed w n bit) w = packed w n act := by
    rw [wideMask_eq, pack_scale, word_and wp _ _ ff (fun i _ => by
      have h := sb i; rcases (show bit i = 0 ∨ bit i = 1 by omega) with v | v <;> simp [v])]
    apply pack_congr; intro i hi
    by_cases h1 : bit i = 1
    · simp [act, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ff i hi)]
    · have h0 : bit i = 0 := by have := sb i; omega
      simp [act, h0]
  have act_le (i : ℕ) : act i ≤ f i := by unfold act; split <;> omega
  have act_fit : Fits w n act := fun i hi => (act_le i).trans_lt (ff i hi)
  have hlow : packed w n act &&& wideMask (packed w n bit) s = packed w n (fun i => act i &&& (2 ^ s - 1)) := by
    have hsle : s ≤ w := hk
    have sm : 2 ^ s - 1 < 2 ^ w := by
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hsle
      have h2 := Nat.two_pow_pos s; omega
    rw [wideMask_eq, pack_scale, word_and wp _ _ act_fit (fun i _ => by
      have h := sb i; rcases (show bit i = 0 ∨ bit i = 1 by omega) with v | v <;> simp [v, sm])]
    apply pack_congr; intro i _
    by_cases h1 : bit i = 1
    · simp [h1]
    · have h0 : bit i = 0 := by have := sb i; omega
      simp [act, h0]
  have hkeep : packed w n act - packed w n (fun i => act i &&& (2 ^ s - 1)) = packed w n kp := by
    rw [pack_sub _ _ _ _ (fun i _ => Nat.and_le_left)]
    apply pack_congr; intro i _
    by_cases h1 : bit i = 1
    · simp only [act, kp, h1, ite_true]; exact div_pow_mul_sub (f i) s
    · simp only [act, kp, h1, ite_false, Nat.zero_and, Nat.sub_zero]
  have hsh : packed w n kp >>> s = packed w n (fun i => if bit i = 1 then f i >>> s else 0) := by
    have hk_sc : packed w n kp = packed w n (fun i => if bit i = 1 then f i >>> s else 0) * 2 ^ s := by
      rw [pack_scale]; apply pack_congr; intro i _; by_cases h1 : bit i = 1 <;> simp [kp, h1]
    rw [hk_sc, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
  rw [Nat.one_shiftLeft, htag, hact, hlow, hkeep, hsh, pack_sub _ _ _ _ (fun i _ => act_le i), pack_add]
  apply pack_congr; intro i _
  by_cases h1 : bit i = 1
  · have h1' : Nat.mod (amt i >>> k) 2 = 1 := h1
    simp [act, h1, h1', s]
  · have h1' : ¬Nat.mod (amt i >>> k) 2 = 1 := h1
    simp [act, h1, h1']

theorem reachRight_eq {w n : ℕ} (wp : 0 < w) (amt : ℕ → ℕ) (af : Fits w n amt)
    (k : ℕ) (hk : ∀ j < k, 2 ^ j ≤ w) (hk2 : k ≤ w) (f : ℕ → ℕ) (ff : Fits w n f) :
    reachRight w (ones w n) (packed w n amt) k (packed w n f) =
      packed w n (fun i => f i >>> Nat.mod (amt i) (2 ^ k)) := by
  induction k generalizing f with
  | zero =>
    have z (x : ℕ) : Nat.mod x 1 = 0 := Nat.mod_one _
    simp [reachRight, z]
  | succ k ih =>
    have hstep := shiftRight_step wp (hk k (by omega)) hk2 amt af f ff
    let f' := fun i => if Nat.mod (amt i >>> k) 2 = 1 then f i >>> (2 ^ k) else f i
    have ff' : Fits w n f' := fun i hi => by
      dsimp only [f']; split_ifs
      · rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self _ _).trans_lt (ff i hi)
      · exact ff i hi
    rw [reachRight, forceR_eq, forceR_eq, forceR_eq]
    dsimp only
    rw [hstep, ih (fun j hj => hk j (by omega)) (by omega) f' ff']
    apply pack_congr; intro i _
    have dig : Nat.mod (amt i) (2 ^ (k + 1)) = Nat.mod (amt i) (2 ^ k) + 2 ^ k * Nat.mod (amt i >>> k) 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_succ]; exact Nat.mod_mul ..
    have b2 : Nat.mod (amt i >>> k) 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only [f']
    by_cases h1 : Nat.mod (amt i >>> k) 2 = 1
    · simp only [h1, ite_true, Nat.mul_one] at dig ⊢
      rw [dig, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm (2 ^ k)]
    · have h0 : Nat.mod (amt i >>> k) 2 = 0 := by omega
      simp only [h0, Nat.mul_zero, Nat.add_zero] at dig
      simp only [h1, ite_false, dig]

private theorem pair_parts3 {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * n) f) :
    slice (2 * w) n 0 w (packed w (2 * n) f) = packed (2 * w) n (fun i => f (2 * i)) ∧
    slice (2 * w) n w w (packed w (2 * n) f) = packed (2 * w) n (fun i => f (2 * i + 1)) := by
  let F := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have l (i : ℕ) (hi : i < n) := fit (2 * i) (by omega)
  have h (i : ℕ) (hi : i < n) := fit (2 * i + 1) (by omega)
  have both : Fits (2 * w) n F := fun i hi => pair_bound (le_refl w) (l i hi) (h i hi)
  rw [pairs w n f]
  change slice (2 * w) n 0 w (packed (2 * w) n F) = _ ∧ slice (2 * w) n w w (packed (2 * w) n F) = _
  rw [slice_eq (by omega) 0 w F both (by omega), slice_eq (by omega) w w F both (by omega)]
  constructor <;> apply pack_congr <;> intro i hi <;> dsimp only [F, Nat.shiftRight_zero]
  · rw [add_right_mod, small_mod (l i hi)]
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (l i hi),
      Nat.zero_add, small_mod (h i hi)]

private theorem shift_cuts3 (g : ℕ) (f : ℕ → ℕ) (fit : ∀ i < 2 ^ g, f i < 2 ^ 96) :
    SieveBank.nextCuts g (packed 96 (2 ^ g) f) (f (2 ^ g)) = packed 96 (2 ^ g) (fun i => f (i + 1)) := by
  let n := 2 ^ g - 1
  have dim : 2 ^ g = n + 1 := by dsimp [n]; have := Nat.two_pow_pos g; omega
  have split := (split_word 96 1 n f (fun i hi => fit i (by omega))).2
  have idx (i : ℕ) : 1 + i = i + 1 := by omega
  rw [Nat.add_comm 1 n, ← dim] at split
  simp only [Nat.mul_one, idx] at split
  rw [SieveBank.nextCuts, Nat.one_shiftLeft, split, Nat.shiftLeft_eq, pow_mul]
  conv_rhs => rw [dim]
  change packed 96 n (fun i => f (i + 1)) + f (2 ^ g) * (2 ^ 96) ^ n = _
  rw [show packed 96 (n + 1) (fun i => f (i + 1)) =
    packed 96 n (fun i => f (i + 1)) + f (n + 1) * (2 ^ 96) ^ n from sum_range_succ .., ← dim]

def refineDataFast (g fineEdges data : ℕ) : ℕ :=
  let n := 1 <<< g
  forceR fineEdges fun fineEdges =>
  let E := slice 192 n 0 96 fineEdges
  let O := slice 192 n 96 96 fineEdges
  let L := O - E
  forceR (spread g 96 192 data g) fun d192 =>
  forceR (d192 &&& L) fun left192 =>
  let right192 := d192 - left192
  left192 + (right192 <<< 96)

def refineDataGeneral (g w w' fineEdges data : ℕ) : ℕ :=
  let n := 1 <<< g
  forceR fineEdges fun fineEdges =>
  forceR data fun data =>
  let E := slice 192 n 0 96 fineEdges
  let O := slice 192 n 96 96 fineEdges
  forceR (RotateRows.resize g 192 w (O - E)) fun L =>
  forceR (ones w n) fun ow =>
  let k := Nat.log2 w + 1
  let leftMask := reach w ow L k ow - ow
  forceR (data &&& leftMask) fun leftW =>
  forceR (reachRight w ow L k data) fun rightW =>
  let left' := RotateRows.resize g w w' leftW
  let right' := RotateRows.resize g w w' rightW
  spread g w' (2 * w') left' g + (spread g w' (2 * w') right' g <<< w')

def refineData (g w w' fineEdges data : ℕ) (fast : Bool) : ℕ :=
  if fast then refineDataFast g fineEdges data else refineDataGeneral g w w' fineEdges data

def wordWidth3 (q last : ℕ) :=
  let v := last / (rate q : ℕ)
  max 96 (v + v / 256 + 54)

def fitsFine (g w' fineEdges last : ℕ) : Bool :=
  Nat.ble 96 w' && SieveBank.fitsBand (g + 1) w' (SieveBank.nextCuts (g + 1) fineEdges last - fineEdges)

private theorem fitsFine_span {g w' : ℕ} {ff : ℕ → ℕ} (edges last : ℕ)
    (he : edges = packed 96 (2 ^ (g + 1)) ff) (hl : last = ff (2 ^ (g + 1)))
    (hmon : ∀ i < 2 ^ (g + 1), ff i ≤ ff (i + 1))
    (hb : ∀ i ≤ 2 ^ (g + 1), ff i ≤ HistTile.bound)
    (hwcap : w' ≤ 2 ^ 14)
    (hok : fitsFine g w' edges last = true) :
    96 ≤ w' ∧ ∀ i < 2 ^ (g + 1), ff (i + 1) - ff i + 49 ≤ w' := by
  simp only [fitsFine, Bool.and_eq_true_iff, Nat.ble_eq] at hok
  obtain ⟨h96, hsp⟩ := hok
  refine ⟨h96, ?_⟩
  let n := 2 ^ (g + 1)
  have hgw : SieveBank.nextCuts (g + 1) edges last - edges = packed 96 n (fun i => ff (i + 1) - ff i) := by
    rw [he, hl, shift_cuts3 (g + 1) ff (fun i hi => (hb i hi.le).trans_lt (by decide)),
      pack_sub 96 n _ _ hmon]
  change SieveBank.fitsBand (g + 1) w' (SieveBank.nextCuts (g + 1) edges last - edges) = true at hsp
  rw [hgw] at hsp
  simp only [SieveBank.fitsBand, Nat.one_shiftLeft, beq_iff_eq] at hsp
  change ((ones 96 n * 2 ^ 95 + ones 96 n * (w' - 49) - packed 96 n (fun i => ff (i + 1) - ff i)) &&& _) = _ at hsp
  rw [constant_eq 96 n (w' - 49) (by decide)] at hsp
  intro i hi
  have v := tagged_le (by decide : 0 < 96) (fun j => ff (j + 1) - ff j) (fun _ => w' - 49)
    (fun j hj => (Nat.sub_le _ _).trans_lt ((hb (j + 1) (by omega)).trans_lt (by decide)))
    (fun _ _ => by omega) hsp hi
  omega

private theorem refineFastLane (s l r : ℕ) (hlr : l + r ≤ 1) :
    let p := payload 96 s 0 (l + r)
    (p &&& l) + (p - (p &&& l)) * 2 ^ 96 = payload 96 s 0 l + payload 96 (s + l) 0 r * 2 ^ 96 := by
  intro p
  have hp : p ≤ 1 := by dsimp [p]; rw [SingleGap.flag hlr (by omega)]; split <;> decide
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · have hz : payload 96 s 0 0 = 0 := by rw [SingleGap.flag (by omega) (by decide)]; simp
    rw [Nat.and_zero, Nat.sub_zero, Nat.zero_add, Nat.add_zero, hz, Nat.zero_add]
    dsimp [p]; rw [Nat.zero_add]
  · have hr : r = 0 := by omega
    subst hr
    have h1 : p &&& 1 = p := by
      rcases (by omega : p = 0 ∨ p = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hz : payload 96 (s + 1) 0 0 = 0 := by rw [SingleGap.flag (by omega) (by decide)]; simp
    rw [h1, Nat.sub_self, Nat.zero_mul, Nat.add_zero, hz, Nat.zero_mul, Nat.add_zero]

private theorem refineDataFast_eq {g : ℕ} {fc ff : ℕ → ℕ}
    (a : SharedBand.Block g fc) (hw96 : a.width = 96) (hamo : SingleGap.atMostOne a = true)
    (halign : ∀ i ≤ 2 ^ g, ff (2 * i) = fc i)
    (hmon : ∀ i < 2 ^ (g + 1), ff i ≤ ff (i + 1))
    (hb : ∀ i ≤ 2 ^ (g + 1), ff i ≤ HistTile.bound)
    (fineEdges : ℕ) (he : fineEdges = packed 96 (2 ^ (g + 1)) ff) :
    refineDataFast g fineEdges a.data =
      packed 96 (2 ^ (g + 1)) (fun i => payload 96 (ff i) 0 (ff (i + 1) - ff i)) := by
  let n := 2 ^ g
  have h2n : 2 ^ (g + 1) = 2 * n := pow_succ' 2 g
  have hB96 : HistTile.bound < 2 ^ 96 :=
    (by decide : HistTile.bound < 2 ^ 32).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 96))
  have feFit : Fits 96 (2 * n) ff := fun i hi => (hb i (by rw [h2n]; omega)).trans_lt hB96
  have eparts := pair_parts3 (by decide : 0 < 96) ff feFit
  have hL (i : ℕ) (hi : i < n) : ff (2 * i) ≤ ff (2 * i + 1) := hmon (2 * i) (by rw [h2n]; omega)
  have hR (i : ℕ) (hi : i < n) : ff (2 * i + 1) ≤ ff (2 * (i + 1)) := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; exact hmon (2 * i + 1) (by rw [h2n]; omega)
  let L := fun i => ff (2 * i + 1) - ff (2 * i)
  let R := fun i => ff (2 * (i + 1)) - ff (2 * i + 1)
  have hLR (i : ℕ) (hi : i < n) : L i + R i = fc (i + 1) - fc i := by
    have e0 := halign i hi.le; have e1 := halign (i + 1) (by omega)
    have m1 := hL i hi; have m2 := hR i hi; dsimp [L, R]; omega
  have hg1 := SingleGap.gaps_le_one a hamo
  let payc := fun i => payload 96 (fc i) 0 (fc (i + 1) - fc i)
  have payc_le (i : ℕ) (hi : i < n) : payc i ≤ 1 := by
    dsimp [payc]; rw [SingleGap.flag (hg1 i hi) (hw96 ▸ a.span i hi)]; split <;> decide
  have h1_96 : 1 < 2 ^ 96 := Nat.one_lt_two_pow_iff.mpr (by decide)
  have h1_192 : 1 < 2 ^ 192 := Nat.one_lt_two_pow_iff.mpr (by decide)
  have payc_fit96 : Fits 96 n payc := fun i hi => (payc_le i hi).trans_lt h1_96
  have payc_fit192 : Fits 192 n payc := fun i hi => (payc_le i hi).trans_lt h1_192
  have hL1 (i : ℕ) (hi : i < n) : L i ≤ 1 := by have := hLR i hi; have := hg1 i hi; omega
  have Lfit192 : Fits 192 n L := fun i hi => (hL1 i hi).trans_lt h1_192
  have hdata : a.data = packed 96 n payc := by
    have h := a.data_eq; rw [hw96] at h; exact h
  have hE : slice 192 n 0 96 fineEdges = packed 192 n (fun i => ff (2 * i)) := by
    rw [he, h2n]; exact eparts.1
  have hO : slice 192 n 96 96 fineEdges = packed 192 n (fun i => ff (2 * i + 1)) := by
    rw [he, h2n]; exact eparts.2
  unfold refineDataFast
  simp only [forceR_eq, Nat.one_shiftLeft]
  change (spread g 96 192 a.data g &&& (slice 192 n 96 96 fineEdges - slice 192 n 0 96 fineEdges)) +
    ((spread g 96 192 a.data g - (spread g 96 192 a.data g &&& (slice 192 n 96 96 fineEdges - slice 192 n 0 96 fineEdges))) <<< 96) = _
  rw [hE, hO, pack_sub 192 n _ _ hL, hdata,
    spread_eq (by decide : 0 < 96) (by decide : 96 ≤ 192) g payc payc_fit96,
    word_and (by decide : 0 < 192) payc L payc_fit192 Lfit192,
    pack_sub 192 n _ _ (fun i _ => Nat.and_le_left), Nat.shiftLeft_eq, pack_scale, pack_add,
    h2n, pairs 96 n (fun i => payload 96 (ff i) 0 (ff (i + 1) - ff i))]
  apply pack_congr; intro i hi
  have hLR1 : L i + R i ≤ 1 := by rw [hLR i hi]; exact hg1 i hi
  have hpc : payc i = payload 96 (ff (2 * i)) 0 (L i + R i) := by
    dsimp [payc]; rw [← hLR i hi, ← halign i hi.le]
  have hadd : ff (2 * i) + L i = ff (2 * i + 1) := Nat.add_sub_of_le (hL i hi)
  have h2i : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
  have hlane := refineFastLane (ff (2 * i)) (L i) (R i) hLR1
  dsimp only at hlane
  rw [hadd, ← hpc] at hlane
  simpa only [L, R, h2i] using hlane

noncomputable def refine1 {g : ℕ} {fc ff : ℕ → ℕ}
    (a : SharedBand.Block g fc)
    (halign : ∀ i ≤ 2 ^ g, ff (2 * i) = fc i)
    (hmon : ∀ i < 2 ^ (g + 1), ff i ≤ ff (i + 1))
    (hb : ∀ i ≤ 2 ^ (g + 1), ff i ≤ HistTile.bound)
    (fineEdges : ℕ) (he : fineEdges = packed 96 (2 ^ (g + 1)) ff)
    (w' : ℕ) (hww : w' ≤ a.width) (hwcap : w' ≤ 2 ^ 14)
    (hok : fitsFine g w' fineEdges a.last = true)
    (fast : Bool) (hfast : fast = true → a.width = 96 ∧ w' = 96 ∧ SingleGap.atMostOne a = true)
    (refinedData : ℕ) (hrd : refinedData = refineData g a.width w' fineEdges a.data fast) :
    SharedBand.Block (g + 1) ff := by
  let n := 2 ^ g
  have h2n : 2 ^ (g + 1) = 2 * n := pow_succ' 2 g
  have hlast : a.last = ff (2 ^ (g + 1)) := by
    rw [a.last_eq, h2n, halign (2 ^ g) le_rfl]
  obtain ⟨h96, hspan⟩ := fitsFine_span fineEdges a.last he hlast hmon hb hwcap hok
  have wpos : 0 < a.width := by have := a.minWidth; omega
  have w'pos : 0 < w' := by omega
  have hB96 : HistTile.bound < 2 ^ 96 :=
    (by decide : HistTile.bound < 2 ^ 32).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 96))
  have feFit : Fits 96 (2 * n) ff := fun i hi => (hb i (by rw [h2n]; omega)).trans_lt hB96
  have eparts := pair_parts3 (by decide : 0 < 96) ff feFit
  have hL (i : ℕ) (hi : i < n) : ff (2 * i) ≤ ff (2 * i + 1) := hmon (2 * i) (by rw [h2n]; omega)
  have hR (i : ℕ) (hi : i < n) : ff (2 * i + 1) ≤ ff (2 * (i + 1)) := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; exact hmon (2 * i + 1) (by rw [h2n]; omega)
  let L := fun i => ff (2 * i + 1) - ff (2 * i)
  let R := fun i => ff (2 * (i + 1)) - ff (2 * i + 1)
  have hLR (i : ℕ) (hi : i < n) : L i + R i = fc (i + 1) - fc i := by
    have e0 := halign i hi.le
    have e1 := halign (i + 1) (by omega)
    have m1 := hL i hi; have m2 := hR i hi
    dsimp [L, R]; omega
  have hsum_cap (i : ℕ) (hi : i < n) : L i + R i + 49 ≤ a.width := by
    rw [hLR i hi]; exact a.span i hi
  have hLcap (i : ℕ) (hi : i < n) : L i + 49 ≤ w' := hspan (2 * i) (by rw [h2n]; omega)
  have hRcap (i : ℕ) (hi : i < n) : R i + 49 ≤ w' := by
    have := hspan (2 * i + 1) (by rw [h2n]; omega)
    simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using this
  have hData : refineData g a.width w' fineEdges a.data fast =
      packed w' (2 ^ (g + 1)) (fun i => payload w' (ff i) 0 (ff (i + 1) - ff i)) := by
    unfold refineData
    by_cases hfb : fast = true
    · obtain ⟨hw96, hw'96, hamo⟩ := hfast hfb
      rw [ite_eq_left hfb, hw'96]
      exact refineDataFast_eq a hw96 hamo halign hmon hb fineEdges he
    · rw [ite_eq_right hfb, refineDataGeneral]
      simp only [forceR_eq, Nat.one_shiftLeft]
      rw [he, h2n, eparts.1, eparts.2, pack_sub 192 n _ _ hL, a.data_eq]
      let w := a.width
      let k := Nat.log2 w + 1
      have hLw (i : ℕ) (hi : i < n) : L i < w := by have := hsum_cap i hi; dsimp [w]; omega
      have hL192 : Fits 192 n L := fun i hi =>
        ((Nat.sub_le _ _).trans_lt ((hb (2 * i + 1) (by rw [h2n]; omega)).trans_lt
          (by decide : HistTile.bound < 2 ^ 32))).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 192))
      have hLw_fit : Fits w n L := fun i hi => (hLw i hi).trans Nat.lt_two_pow_self
      have hLmod (i : ℕ) (hi : i < n) : Nat.mod (L i) (2 ^ k) = L i :=
        Nat.mod_eq_of_lt ((hLw i hi).trans Nat.lt_log2_self)
      have hk_le : k ≤ w := by
        have hlt : Nat.log2 w < w := (Nat.log2_lt wpos.ne').mpr Nat.lt_two_pow_self
        dsimp [k]; omega
      have hk_pow : ∀ j < k, 2 ^ j ≤ w := fun j hj =>
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k] at hj; omega : j ≤ Nat.log2 w)).trans
          (Nat.log2_self_le wpos.ne')
      have hresL := RotateRows.resize_eq (by decide : 0 < 192) g L hL192 hLw_fit
      have hone_fit : Fits w n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr wpos.ne'
      have hreach_lt : ∀ i < n, 1 * 2 ^ Nat.mod (L i) (2 ^ k) < 2 ^ w := fun i hi => by
        rw [Nat.one_mul, hLmod i hi]; exact Nat.pow_lt_pow_right (by decide) (hLw i hi)
      have hreach := reach_eq wpos L hLw_fit k hk_le (fun _ => 1) hreach_lt
      have hmask : reach w (ones w n) (packed w n L) k (ones w n) - ones w n =
          packed w n (fun i => 2 ^ L i - 1) := by
        have h1 : reach w (ones w n) (packed w n L) k (ones w n) =
            packed w n (fun i => 1 * 2 ^ Nat.mod (L i) (2 ^ k)) := by
          conv_lhs => rw [show reach w (ones w n) (packed w n L) k (ones w n) =
            reach w (ones w n) (packed w n L) k (packed w n (fun _ => 1)) by rw [ones_eq w n wpos]]
          exact hreach
        rw [h1, ones_eq w n wpos, pack_sub _ _ _ _ (fun i _ => by rw [Nat.one_mul]; exact Nat.one_le_two_pow)]
        exact pack_congr w n (fun i hi => by rw [Nat.one_mul, hLmod i hi])
      let payc := fun i => payload w (fc i) 0 (fc (i + 1) - fc i)
      have payc_fit : Fits w n payc := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [w]; omega)
      have hmask_fit : Fits w n (fun i => 2 ^ L i - 1) := fun i hi =>
        (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (hLw i hi))
      have hleftW : packed w n payc &&& packed w n (fun i => 2 ^ L i - 1) =
          packed w n (fun i => payload w' (ff (2 * i)) 0 (L i)) := by
        rw [word_and wpos _ _ payc_fit hmask_fit]
        apply pack_congr; intro i hi
        have hsp := (payload_split (s := ff (2 * i)) (hsum_cap i hi)).1
        rw [Nat.one_shiftLeft] at hsp
        dsimp only [payc]
        rw [← hLR i hi, ← halign i hi.le, hsp]
        exact payload_width_eq (by have := hsum_cap i hi; omega) (hLcap i hi)
      have hrightW : reachRight w (ones w n) (packed w n L) k (packed w n payc) =
          packed w n (fun i => payload w' (ff (2 * i + 1)) 0 (R i)) := by
        rw [reachRight_eq wpos L hLw_fit k hk_pow hk_le payc payc_fit]
        apply pack_congr; intro i hi
        have hsp := (payload_split (s := ff (2 * i)) (hsum_cap i hi)).2
        have hadd : ff (2 * i) + L i = ff (2 * i + 1) := Nat.add_sub_of_le (hL i hi)
        dsimp only [payc]
        rw [hLmod i hi, ← hLR i hi, ← halign i hi.le, hsp, hadd]
        exact payload_width_eq (by have := hsum_cap i hi; omega) (hRcap i hi)
      have hfL' : Fits w' n (fun i => payload w' (ff (2 * i)) 0 (L i)) :=
        fun i hi => payload_fit (Nat.zero_le _) (by have := hLcap i hi; omega)
      have hfR' : Fits w' n (fun i => payload w' (ff (2 * i + 1)) 0 (R i)) :=
        fun i hi => payload_fit (Nat.zero_le _) (by have := hRcap i hi; omega)
      have hfLw : Fits w n (fun i => payload w' (ff (2 * i)) 0 (L i)) :=
        fun i hi => (hfL' i hi).trans_le (Nat.pow_le_pow_right (by decide) hww)
      have hfRw : Fits w n (fun i => payload w' (ff (2 * i + 1)) 0 (R i)) :=
        fun i hi => (hfR' i hi).trans_le (Nat.pow_le_pow_right (by decide) hww)
      change spread g w' (2 * w') (RotateRows.resize g w w' (packed w n payc &&&
        (reach w (ones w n) (RotateRows.resize g 192 w (packed 192 n L)) k (ones w n) - ones w n))) g +
        (spread g w' (2 * w') (RotateRows.resize g w w' (reachRight w (ones w n)
          (RotateRows.resize g 192 w (packed 192 n L)) k (packed w n payc))) g <<< w') = _
      rw [hresL, hmask, hleftW, hrightW,
        RotateRows.resize_eq wpos g _ hfLw hfL',
        RotateRows.resize_eq wpos g _ hfRw hfR',
        spread_eq w'pos (by omega : w' ≤ 2 * w') g _ hfL',
        spread_eq w'pos (by omega : w' ≤ 2 * w') g _ hfR',
        Nat.shiftLeft_eq, pack_scale, pack_add,
        pairs w' n (fun i => payload w' (ff i) 0 (ff (i + 1) - ff i))]
      apply pack_congr; intro i hi
      have h2i : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      simp only [L, R, h2i]
  exact ⟨w', fineEdges, a.last, refinedData,
    h96, hmon, hb, hspan, he, hlast, hrd.trans hData⟩

end PrimeAP.RefineBand
