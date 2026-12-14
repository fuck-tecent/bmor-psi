import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

/- Logarithmic meshes for the prime moduli. The scale, directed products and
   bucket convention are those of PrimePowerAP.Edges and PrimePowerAP.Mesh. -/
namespace AP3361.PrimeGeometry

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer
open PrimePowerAP.TileEdges (ideal ideal_log ideal_mono)
open private PrimePowerAP.TileEdges.index_bounded PrimePowerAP.TileEdges.descend_eq
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

abbrev bound : ℕ := 1000000000
abbrev stop : ℕ := 11000000000000
abbrev ceiling : ℕ := 11001000000000

abbrev seed1048576 : ℕ := 1461503031128142440576798787045083955581731809442
abbrev seed2097152 : ℕ := 1461502334229356525811540510844591417150708459476

theorem unit1048576 : Covers 1048576 1 (unit seed1048576) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 1048576 by norm_num) 9
  have hi := Real.exp_bound' (n:=9) (show (0 : ℝ) ≤ 1 / 1048576 by norm_num)
    (show (1 : ℝ) / 1048576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed1048576 : ℝ) ≤ scale * Real.exp (1 / 1048576) ∧
    scale * Real.exp (1 / 1048576) ≤ ((seed1048576+1 : ℕ) : ℝ)
  norm_num only [seed1048576, scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

theorem unit2097152 : Covers 2097152 1 (unit seed2097152) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2097152 by norm_num) 9
  have hi := Real.exp_bound' (n:=9) (show (0 : ℝ) ≤ 1 / 2097152 by norm_num)
    (show (1 : ℝ) / 2097152 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed2097152 : ℝ) ≤ scale * Real.exp (1 / 2097152) ∧
    scale * Real.exp (1 / 2097152) ≤ ((seed2097152+1 : ℕ) : ℝ)
  norm_num only [seed2097152, scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

inductive Level where
  | r21 | r20 | r19 | r18 | r17

def level (q : ℕ) : Level :=
  if q < 5 then .r21 else if q < 7 then .r20 else if q < 17 then .r19
  else if q = 29 then .r17 else if q < 31 then .r18 else .r17

structure Grid where
  res : ℕ+
  unitSeed : ℕ
  bits : ℕ
  base : ℕ
  cap : ℕ
  start : ℕ
  top : ℕ
  cells : ℕ

def grid : Level → Grid
  | .r21 => ⟨2097152, seed2097152, 26, 7887808, 43459838, 57946451, 62975202, 1257188⟩
  | .r20 => ⟨1048576, seed1048576, 25, 3943904, 21729919, 28973225, 31487601, 628595⟩
  | .r19 => ⟨524288, seed524288, 24, 1971952, 10864959, 14486612, 15743800, 314298⟩
  | .r18 => ⟨262144, seed262144, 23, 985976, 5432479, 7243306, 7871900, 157149⟩
  | .r17 => ⟨131072, seed131072, 22, 492988, 2716239, 3621653, 3935950, 78575⟩

def rate (q : ℕ) := (grid (level q)).res
def seed (q : ℕ) := (grid (level q)).unitSeed
def depth (q : ℕ) := (grid (level q)).bits
def baseBin (q : ℕ) := (grid (level q)).base
def capBin (q : ℕ) := (grid (level q)).cap
def startBin (q : ℕ) := (grid (level q)).start
def topBin (q : ℕ) := (grid (level q)).top
def cellCount (q : ℕ) := (grid (level q)).cells
def nodeBin (q i : ℕ) := startBin q + 4*i
def tileCount (q : ℕ) := (capBin q - baseBin q)/256 + 1
def startBinAt (q t : ℕ) := baseBin q + 256*t

theorem seed_ok (q : ℕ) : Covers (rate q) 1 (unit (seed q)) := by
  unfold rate seed
  cases level q
  · exact unit2097152
  · exact unit1048576
  · exact unit524288
  · exact unit262144
  · exact unit131072

set_option maxHeartbeats 0 in
theorem pin_constants (q : ℕ) :
    logBin (rate q) 43 = baseBin q ∧ logBin (rate q) bound = capBin q ∧
    logBin (rate q) (10^12) = startBin q ∧ logBin (rate q) stop = topBin q := by
  have tests : Mesh.pins (seed q) 43 (baseBin q) = true ∧
      Mesh.pins (seed q) bound (capBin q) = true ∧
      Mesh.pins (seed q) (10^12) (startBin q) = true ∧
      Mesh.pins (seed q) stop (topBin q) = true := by
    unfold seed baseBin capBin startBin topBin
    cases level q <;> decide +kernel
  exact ⟨Mesh.pins_sound (seed_ok q) (by decide) tests.1,
    Mesh.pins_sound (seed_ok q) (by decide) tests.2.1,
    Mesh.pins_sound (seed_ok q) (by decide) tests.2.2.1,
    Mesh.pins_sound (seed_ok q) (by decide) tests.2.2.2⟩

theorem layout (q : ℕ) :
    0 < baseBin q ∧ 0 < cellCount q ∧ (rate q : ℕ) ≤ 2097152 ∧
    capBin q + 256 < 2 ^ depth q ∧ nodeBin q (cellCount q) < 2 ^ depth q ∧
    nodeBin q (cellCount q - 1) ≤ topBin q ∧ topBin q < nodeBin q (cellCount q) ∧
    startBinAt q (tileCount q - 1) ≤ capBin q ∧ capBin q < startBinAt q (tileCount q) := by
  unfold nodeBin startBinAt tileCount baseBin cellCount rate capBin depth startBin topBin
  cases level q <;> decide

def quick (q j : ℕ) := TileEdges.descend (seed q) (depth q) j

theorem quick_eq {q j : ℕ} (hj : j < 2 ^ depth q) : quick q j = atIndex (seed q) j :=
  PrimePowerAP.TileEdges.descend_eq _ _ _ hj

theorem node_index {q i : ℕ} (hi : i ≤ cellCount q) : nodeBin q i < 2 ^ depth q := by
  have h := (layout q).2.2.2.2.1
  unfold nodeBin at *
  omega

/-- Rounding the upper directed endpoint guarantees membership in the intended
    bin even when the two integer roundings have not been compared. -/
def node (q i : ℕ) := up (quick q (nodeBin q i)).2

set_option maxHeartbeats 0 in
theorem endpoints (q : ℕ) :
    999990000000 ≤ node q 0 ∧ node q 0 ≤ 10^12 ∧
    stop ≤ node q (cellCount q) ∧ node q (cellCount q) ≤ ceiling := by
  unfold node quick nodeBin seed depth startBin cellCount
  cases level q <;> decide +kernel

def splitPoint (q : ℕ) := if q = 7 then 10000000000000 else 11000000000000

def covered (q : ℕ) := if q = 7 then 307264 else cellCount q

set_option maxHeartbeats 0 in
theorem covered_end (q : ℕ) : splitPoint q ≤ node q (covered q) := by
  by_cases h : q = 7
  · subst q
    decide +kernel
  · rw [splitPoint, covered, if_neg h, if_neg h]
    exact (endpoints q).2.2.1

theorem same_node {q i : ℕ} (hi : i ≤ cellCount q)
    (ok : exactEdge (atIndex (seed q) (nodeBin q i)) = true) :
    node q i = up (atIndex (seed q) (nodeBin q i)).1 := by
  rw [node, quick_eq (node_index hi)]
  exact (beq_iff_eq.mp ok).symm

set_option maxHeartbeats 0 in
theorem index_gap {q j : ℕ} (hj : j < 2 ^ depth q) :
    (atIndex (seed q) j).2 ≤ (atIndex (seed q) j).1 + TileEdges.buffer := by
  have h := (PrimePowerAP.TileEdges.index_bounded (seed q) (depth q) j hj).2.2
  have cap : (TileEdges.limits (seed q) (depth q)).gap ≤ TileEdges.buffer := by
    unfold seed depth
    cases level q <;> decide +kernel
  omega

theorem node_close {q i : ℕ} (hi : i ≤ cellCount q) :
    ideal (rate q) (nodeBin q i) ≤ node q i ∧ node q i ≤ ideal (rate q) (nodeBin q i) + 1 := by
  let j := nodeBin q i
  let p := atIndex (seed q) j
  have h : Covers (rate q) j p := atIndex_covers (seed_ok q) j
  have sp : (0 : ℝ) < scale := by norm_num
  rw [node, quick_eq (node_index hi)]
  change ideal (rate q) j ≤ up p.2 ∧ up p.2 ≤ ideal (rate q) j + 1
  constructor
  · apply Nat.ceil_le.mpr
    apply le_of_mul_le_mul_left _ sp
    have v : p.2 ≤ up p.2 * scale := (up_le _ _).mp le_rfl
    rw [mul_comm (scale : ℝ) (↑(up p.2))]
    exact h.2.trans (by exact_mod_cast v)
  · have v : p.1 ≤ ideal (rate q) j * scale := by
      have z := h.1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) sp.le)
      rw [mul_comm (scale : ℝ) _] at z
      exact_mod_cast z
    have z : p.2 ≤ p.1 + scale :=
      (index_gap (node_index hi)).trans (Nat.add_le_add_left (by decide : TileEdges.buffer ≤ scale) _)
    rw [up_le, Nat.add_mul, Nat.one_mul]
    exact z.trans (Nat.add_le_add_right v _)

theorem node_interval {q i : ℕ} (hi : i ≤ cellCount q) :
    ideal (rate q) (nodeBin q i) ≤ node q i ∧
      node q i < ideal (rate q) (nodeBin q i + 1) := by
  obtain ⟨lo, hi'⟩ := node_close hi
  refine ⟨lo, ?_⟩
  let x := Real.exp ((nodeBin q i : ℝ) / (rate q : ℕ))
  have big : 10000000 < x := by
    have z := (node_close (Nat.zero_le (cellCount q))).2
    have l := (endpoints q).1
    have m := ideal_mono (rate q) (show nodeBin q 0 ≤ nodeBin q i by unfold nodeBin; omega)
    by_contra! h
    have u : ideal (rate q) (nodeBin q i) ≤ 10000000 :=
      Nat.ceil_le.mpr (by norm_num; exact h)
    omega
  have hr : (0 : ℝ) < (rate q : ℕ) := by exact_mod_cast (rate q).2
  have hmax : ((rate q : ℕ) : ℝ) ≤ 2097152 := by exact_mod_cast (layout q).2.2.1
  have growth : 2 ≤ x / (rate q : ℕ) := by rw [le_div_iff₀ hr]; linarith
  have inc : x + 2 ≤ Real.exp (((nodeBin q i + 1 : ℕ) : ℝ) / (rate q : ℕ)) := by
    rw [Nat.cast_add,Nat.cast_one,add_div,Real.exp_add]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (rate q : ℕ)))
      (show 0 ≤ x by linarith)
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at h
    change x + 2 ≤ x * _
    linarith only [growth, h]
  have low : (ideal (rate q) (nodeBin q i) : ℝ) < x + 1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have top : x + 2 ≤ (ideal (rate q) (nodeBin q i + 1) : ℝ) := inc.trans (Nat.le_ceil _)
  have h : (node q i : ℝ) ≤ ideal (rate q) (nodeBin q i) + (1 : ℝ) := by exact_mod_cast hi'
  exact_mod_cast (show (node q i : ℝ) < (ideal (rate q) (nodeBin q i + 1) : ℝ) by linarith)

theorem node_mono {q i k : ℕ} (hik : i < k) (hk : k ≤ cellCount q) : node q i < node q k := by
  have ix : nodeBin q i + 1 ≤ nodeBin q k := by unfold nodeBin; omega
  exact ((node_interval (hik.le.trans hk)).2.trans_le (ideal_mono _ ix)).trans_le
    (node_interval hk).1

theorem node_bounds {q i : ℕ} (hi : i ≤ cellCount q) :
    999990000000 ≤ node q i ∧ node q i ≤ ceiling := by
  obtain ⟨lo, _, _, up⟩ := endpoints q
  constructor
  · rcases (Nat.zero_le i).eq_or_lt with h | h
    · exact h ▸ lo
    · exact lo.trans (node_mono h hi).le
  · rcases hi.eq_or_lt with h | h
    · exact h.symm ▸ up
    · exact (node_mono h le_rfl).le.trans up

theorem logBin_node {q i : ℕ} (hi : i ≤ cellCount q) :
    logBin (rate q) (node q i) = nodeBin q i := by
  have hpos : 0 < node q i := (by decide : 0 < 999990000000).trans_le (node_bounds hi).1
  have lhs := (ideal_log hpos).1 (node_interval hi).1
  have rhs : ¬nodeBin q i + 1 ≤ logBin (rate q) (node q i) := by
    intro h
    exact (node_interval hi).2.not_ge ((ideal_log hpos).2 h)
  omega

theorem bracket {q n : ℕ} (hn : 10^12 ≤ n) (hu : n ≤ stop) :
    ∃ i < cellCount q, node q i ≤ n ∧ n ≤ node q (i+1) := by
  have first := (endpoints q).2.1.trans hn
  have last := hu.trans (endpoints q).2.2.1
  have hk := (layout q).2.1
  generalize cellCount q = k at last hk ⊢
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : node q k ≤ n
    · exact ⟨k, Nat.lt_succ_self _, h, last⟩
    · have hp : 0 < k := by
        by_contra! h0
        have : k = 0 := by omega
        exact h (this ▸ first)
      obtain ⟨i, hi, v⟩ := ih (by omega) hp
      exact ⟨i, by omega, v⟩

noncomputable def e (q j : ℕ) := min bound (ideal (rate q) j - 1)

theorem e_mono (q : ℕ) : Monotone (e q) :=
  fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (ideal_mono _ h) 1)

theorem e_live {q j : ℕ} (h : j ≤ capBin q) : e q j = ideal (rate q) j - 1 := by
  have v := (ideal_log (by decide : 0 < bound)).2 (h.trans_eq (pin_constants q).2.1.symm)
  exact min_eq_right (by omega)

theorem e_dead {q j : ℕ} (h : capBin q < j) : e q j = bound := by
  have v : ¬ideal (rate q) j ≤ bound := by
    rw [ideal_log (by decide : 0 < bound), (pin_constants q).2.1]
    exact h.not_ge
  exact min_eq_left (by omega)

/-- Active atoms are odd, so an odd residue modulus can use twice its stride. -/
def period (q : ℕ) := if q = 7 ∨ q = 29 then 2 * q else q

private theorem unit_bound {q : ℕ} (hq : 3 ≤ q) :
    Real.exp (1 / ((rate q : ℕ) : ℝ)) ≤ 1 + 250 * (period q : ℝ) / bound := by
  have cap : bound * (seed q + 1) ≤ scale * (bound + 250 * period q) := by
    unfold seed level period
    split_ifs <;> norm_num [grid, bound, scale, seed2097152, seed1048576,
      seed524288, seed262144, seed131072] <;> omega
  have t : (bound : ℝ) * ((seed q + 1 : ℕ) : ℝ) ≤ scale * (bound + 250 * (period q : ℝ)) :=
    by exact_mod_cast cap
  have u := (seed_ok q).2
  rw [Nat.cast_one] at u
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < scale)
  refine u.trans ?_
  dsimp only [bound, unit] at t ⊢
  norm_num only [Nat.cast_ofNat] at t ⊢
  linarith only [t]

theorem gap {q : ℕ} (hq : 3 ≤ q) (j : ℕ) : e q (j+1) - e q j ≤ 250 * period q := by
  by_cases cap : ideal (rate q) j ≤ bound
  · let l := ideal (rate q) j
    have lr : (l : ℝ) ≤ bound := by exact_mod_cast cap
    have lp : 0 < l := Nat.ceil_pos.mpr (Real.exp_pos _)
    have near : ideal (rate q) (j+1) ≤ l + 250 * period q := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      have first : Real.exp ((j : ℝ) / (rate q : ℕ)) ≤ (l : ℝ) := Nat.le_ceil _
      have ev := mul_le_mul first (unit_bound hq) (Real.exp_pos _).le (Nat.cast_nonneg l)
      have h := mul_le_mul_of_nonneg_right lr (show (0 : ℝ) ≤ 250 * (period q : ℝ) / bound by positivity)
      push_cast
      dsimp [bound] at h ev
      linarith only [h, ev]
    change min bound (ideal (rate q) (j+1) - 1) - min bound (l-1) ≤ 250 * period q
    omega
  · unfold e
    omega

open Finset PrimePowerAP.AtomTuples PrimePowerAP.HistSieve

theorem atom_bounds (q : ℕ) (v : Atom bound) :
    baseBin q ≤ logBin (rate q) (value v) ∧ logBin (rate q) (value v) ≤ capBin q := by
  have low : 43 ≤ value v := by
    have small : ∀ m : Fin 43, m.val.Coprime LogShort.wheel → m.val = 1 := by decide +kernel
    by_contra! h
    have z : value v = 1 := small ⟨value v, h⟩ v.prop.2
    exact (show 1 < value v from v.prop.1).ne z.symm
  have high : value v ≤ bound := Nat.lt_succ_iff.mp v.val.isLt
  have hp := value_pos v
  have below := (ideal_log (by decide : 0 < 43)).2 (pin_constants q).1.ge
  have above := (ideal_log (R := rate q) hp).2 (le_refl _)
  exact ⟨(ideal_log hp).1 (below.trans low),
    ((ideal_log (by decide : 0 < bound)).1 (above.trans high)).trans_eq (pin_constants q).2.1⟩

noncomputable def hist (q a j : ℕ) := BinTransfer.count q bound (logBin (rate q)) 1 a j

theorem hist_support {q a j : ℕ} (hn : hist q a j ≠ 0) : baseBin q ≤ j ∧ j ≤ capBin q := by
  classical
  by_contra bad
  apply hn
  rw [hist, count_tuples]
  apply sum_eq_zero
  intro t _
  apply ite_eq_right
  rintro ⟨h, _⟩
  simp only [index, Fin.sum_univ_one] at h
  exact bad (h ▸ atom_bounds q (t 0))

theorem before_base {q a j : ℕ} (h : j < baseBin q) : hist q a j = 0 := by
  by_contra hn
  exact h.not_ge (hist_support hn).1

theorem past_cap {q a j : ℕ} (h : capBin q < j) : hist q a j = 0 := by
  by_contra hn
  exact h.not_ge (hist_support hn).2

private theorem histogram_one {q a : ℕ} (ha : a < q) (B j s u : ℕ) (first : 1 ≤ s)
    (cut : ∀ m : ℕ, 0 < m → (logBin (rate q) m = j ∧ m ≤ B ↔ s < m ∧ m ≤ u)) :
    BinTransfer.count q B (logBin (rate q)) 1 a j = countCell q s (u - s) a := by
  classical
  let T := (active s (u-s)).filter (fun i => Nat.mod (s+i+1) q = a)
  have mem (i : ℕ) : i ∈ T ↔
      i < u-s ∧ (s+i+1).Coprime LogShort.wheel ∧ Nat.mod (s+i+1) q = a := by
    simp only [T, active, mem_filter, mem_range, and_assoc]
  let V := (univ : Finset (Tuple B 1)).filter (fun t =>
    logBin (rate q) (value (t 0)) = j ∧ Nat.mod (value (t 0)) q = a)
  have dom (t : Tuple B 1) : t ∈ V ↔
      logBin (rate q) (value (t 0)) = j ∧ Nat.mod (value (t 0)) q = a := by
    simp only [V, mem_filter, mem_univ, true_and]
  rw [count_tuples]
  have rem : Nat.mod a q = a := Nat.mod_eq_of_lt ha
  simp only [index, product, Fin.sum_univ_one, Fin.prod_univ_one, rem]
  rw [← card_filter]
  change V.card = T.card
  apply card_bij (fun t _ => value (t 0) - (s+1))
  · intro t ht
    obtain ⟨bin, lane⟩ := (dom t).mp ht
    have hi : value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    obtain ⟨l, r⟩ := (cut _ (value_pos (t 0))).1 ⟨bin, hi⟩
    rw [mem, show s + (value (t 0) - (s+1)) + 1 = value (t 0) by omega]
    exact ⟨by omega, (t 0).prop.2, lane⟩
  · intro t ht v hv eqn
    have above (w : Tuple B 1) (h : logBin (rate q) (value (w 0)) = j) : s < value (w 0) :=
      ((cut _ (value_pos (w 0))).1 ⟨h, Nat.lt_succ_iff.mp (w 0).val.isLt⟩).1
    have l := above t ((dom t).mp ht).1
    have r := above v ((dom v).mp hv).1
    have same : value (t 0) = value (v 0) := by omega
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext (Fin.ext same)
  · intro i hi
    obtain ⟨h, w, r⟩ := (mem i).1 hi
    obtain ⟨b, le⟩ := (cut (s+i+1) (by omega)).2 ⟨by omega, by omega⟩
    let v : Atom B := ⟨⟨s+i+1, Nat.lt_succ_of_le le⟩, (show 1 < s+i+1 by omega), w⟩
    refine ⟨fun _ => v, (dom _).mpr ⟨b, r⟩, ?_⟩
    change s+i+1 - (s+1) = i
    omega

theorem hist_eq {q a j : ℕ} (ha : a < q) (hj : baseBin q ≤ j) :
    hist q a j = countCell q (e q j) (e q (j+1) - e q j) a := by
  apply histogram_one ha
  · have h := (layout q).1
    have low : 1 < ideal (rate q) j := by
      by_contra! le
      have x := (ideal_log (by decide : 0 < 1)).1 le
      simp only [logBin, Nat.cast_one, Real.log_one, mul_zero, Nat.floor_zero] at x
      omega
    exact le_min (by decide) (by omega)
  · intro m hm
    have bins : logBin (rate q) m = j ↔
        ideal (rate q) j ≤ m ∧ m < ideal (rate q) (j+1) := by
      rw [ideal_log hm, ← not_le, ideal_log hm]
      omega
    rw [bins]
    unfold e
    omega

theorem count_cap_period {q n : ℕ} (hq : 0 < q) (hn : n ≤ 250 * period q)
    (s a : ℕ) : countCell q s n a ≤ 250 := by
  unfold period at hn
  split at hn
  · rename_i special
    have cop : Nat.Coprime 2 q := by rcases special with rfl | rfl <;> decide
    let T := (active s n).filter fun i => Nat.mod (s+i+1) q = a
    have inside {i : ℕ} (hi : i ∈ T) : i < n :=
      mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have evenRem {i : ℕ} (hi : i ∈ T) : (s+1+i) % 2 = 1 := by
      have hc : Nat.Coprime (s+i+1) LogShort.wheel := (mem_filter.mp (mem_filter.mp hi).1).2
      rw [show s+1+i = s+i+1 by omega]
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (hc.coprime_dvd_right (by decide)))
    have rem {i : ℕ} (hi : i ∈ T) : Nat.mod (s+1+i) q = a := by
      rw [show s+1+i = s+i+1 by omega]
      exact (mem_filter.mp hi).2
    have bound : T.card ≤ (range 250).card := by
      apply card_le_card_of_injOn (fun i => i / (2*q))
      · intro i hi
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*q)).2
          ((inside hi).trans_le hn))
      · intro i hi j hj eqn
        have both : s+1+i ≡ s+1+j [MOD 2*q] :=
          (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
            ⟨(evenRem hi).trans (evenRem hj).symm, (rem hi).trans (rem hj).symm⟩
        have m := Nat.ModEq.add_left_cancel' (s+1) both
        change i % (2*q) = j % (2*q) at m
        change i / (2*q) = j / (2*q) at eqn
        have ei := Nat.div_add_mod i (2*q)
        rw [eqn, m] at ei
        exact ei.symm.trans (Nat.div_add_mod j (2*q))
    change T.card ≤ 250
    simpa only [card_range] using bound
  · exact count_cap hq hn s a

theorem hist_le {q a : ℕ} (h3 : 3 ≤ q) (ha : a < q) (j : ℕ) : hist q a j ≤ 250 := by
  by_cases hj : baseBin q ≤ j
  · rw [hist_eq ha hj]
    exact count_cap_period (by omega) (gap h3 j) _ _
  · rw [before_base (lt_of_not_ge hj)]
    decide

end AP3361.PrimeGeometry
