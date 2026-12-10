import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcB
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Parameters

namespace CompositeAP.Group2
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer

def halfSize : ℕ → ℕ
  | 15 => 4
  | 21 => 6
  | 33 => 10
  | 35 => 12
  | 39 => 12
  | 45 => 12
  | 51 => 16
  | _ => 1

def size (q : ℕ) : ℕ := 2 * halfSize q

def gen1 : ℕ → ℕ
  | 15 => 11
  | 21 => 13
  | 33 => 10
  | 35 => 6
  | 39 => 14
  | 45 => 26
  | 51 => 35
  | _ => 1

def gen2 : ℕ → ℕ
  | 51 => 5
  | _ => 2

def res (q c : ℕ) :=
  let m := halfSize q
  Nat.mod (gen1 q ^ (c / m) * gen2 q ^ (Nat.mod c m)) q

def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)

def op (q i j : ℕ) :=
  let m := halfSize q
  Nat.mod (i / m + j / m) 2 * m + Nat.mod (Nat.mod i m + Nat.mod j m) m

def subClass (q c i : ℕ) :=
  let m := halfSize q
  Nat.mod (c / m + 2 - i / m) 2 * m + Nat.mod (Nat.mod c m + m - Nat.mod i m) m

set_option maxHeartbeats 0 in
private theorem tables {q : ℕ} (hm : CompositeAP.Good q) :
    (∀ a : Fin q, a.val.Coprime q → locate q a.val < size q ∧ res q (locate q a.val) = a.val) ∧
    (∀ i j : Fin (size q), (res q i = res q j → i.val = j.val) ∧
      res q (op q i j) = Nat.mod (res q i * res q j) q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem op_lt {q i j : ℕ} (hm : CompositeAP.Good q) : op q i j < size q := by
  have hm0 : 0 < halfSize q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold op size
  have h1 : Nat.mod (i / halfSize q + j / halfSize q) 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : Nat.mod (Nat.mod i (halfSize q) + Nat.mod j (halfSize q)) (halfSize q) < halfSize q :=
    Nat.mod_lt _ hm0
  nlinarith

theorem subClass_lt {q c i : ℕ} (hm : CompositeAP.Good q) : subClass q c i < size q := by
  have hm0 : 0 < halfSize q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold subClass size
  have h1 : Nat.mod (c / halfSize q + 2 - i / halfSize q) 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : Nat.mod (Nat.mod c (halfSize q) + halfSize q - Nat.mod i (halfSize q)) (halfSize q) < halfSize q :=
    Nat.mod_lt _ hm0
  nlinarith

theorem op_iff {q i j c : ℕ} (hm : CompositeAP.Good q) (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  have htab : ∀ a b d : Fin (size q), op q a.val b.val = d.val ↔ b.val = subClass q d.val a.val := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact htab ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩

theorem cls_spec {q n : ℕ} (hm : CompositeAP.Good q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  exact (tables hm).1 ⟨Nat.mod n q, Nat.mod_lt n hp⟩ h

theorem cls_mul {q a b : ℕ} (hm : CompositeAP.Good q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a * b) = op q (cls q a) (cls q b) := by
  obtain ⟨la, ea⟩ := cls_spec hm ha
  obtain ⟨lb, eb⟩ := cls_spec hm hb
  obtain ⟨lc, ec⟩ := cls_spec hm (Nat.Coprime.mul_left ha hb)
  have tab := (tables hm).2 ⟨_, la⟩ ⟨_, lb⟩
  apply ((tables hm).2 ⟨_, lc⟩ ⟨_, op_lt hm⟩).1
  change res q (cls q (a * b)) = res q (op q (cls q a) (cls q b))
  rw [ec, tab.2, ea, eb]
  exact Nat.mul_mod a b q

theorem cls_eq_iff {q n c : ℕ} (hm : CompositeAP.Good q) (hn : n.Coprime q) (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  obtain ⟨h1, h2⟩ := cls_spec hm hn
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have reduced : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (Nat.mod_lt _ qp)
  rw [reduced]
  exact ⟨fun eqn => eqn ▸ h2.symm, fun eqn => ((tables hm).2 ⟨_, h1⟩ ⟨_, hc⟩).1 (h2.trans eqn)⟩

theorem product_unit {q B k : ℕ} (hm : CompositeAP.Good q) (t : Tuple B k) : (product t).Coprime q := by
  unfold product
  exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.coprime_dvd_right
    (CompositeAP.modulus_dvd_wheel hm) (t i).prop.2

noncomputable def tuplePoly2 (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if cls q (product t) = c then X ^ index bin t else 0

theorem poly_coeff2 {q : ℕ} (hm : CompositeAP.Good q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) (hc : c < size q) :
    (tuplePoly2 q B bin k c).coeff i = count q B bin k (res q c) i := by
  rw [tuplePoly2, finsetSum_coeff, count_tuples]
  apply sum_congr rfl
  intro t _
  have h := cls_eq_iff hm (product_unit hm t) hc
  by_cases hc1 : cls q (product t) = c
  · rw [ite_eq_left hc1, coeff_X_pow]
    by_cases hi : i = index bin t
    · simp [hi, h.mp hc1]
    · simp [hi, Ne.symm hi]
  · rw [ite_eq_right hc1, coeff_zero]
    have h2 : ¬(index bin t = i ∧ Nat.mod (product t) q = Nat.mod (res q c) q) := fun p => hc1 (h.mpr p.2)
    rw [ite_eq_right h2]

theorem poly_add2 {q : ℕ} (hm : CompositeAP.Good q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < size q) :
    tuplePoly2 q B bin (a + b) c =
      ∑ d ∈ range (size q), tuplePoly2 q B bin a d * tuplePoly2 q B bin b (subClass q c d) := by
  unfold tuplePoly2
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if cls q (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls q (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  have prod_append : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have idx_append : index bin (Fin.append u v) = index bin u + index bin v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [prod_append, idx_append, cls_mul hm (product_unit hm u) (product_unit hm v), pow_add]
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  have key := op_iff hm hu hv hc
  rw [Finset.sum_eq_single (cls q (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : op q (cls q (product u)) (cls q (product v)) = c
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hv' => h (key.mpr hv')), mul_zero]
  · intro d _ hne
    rw [ite_eq_right (Ne.symm hne), zero_mul]
  · intro hnot
    exact (hnot (mem_range.mpr hu)).elim

end CompositeAP.Group2

namespace CompositeAP.HistBank2
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve PrimePowerAP.TileEdges PrimePowerAP.HistTile PrimePowerAP.BinTransfer
open PrimePowerAP.AtomTuples PrimePowerAP.Edges

def startBinAt2 (q t : ℕ) := CompositeAP.baseBin q + 256 * t
noncomputable def e2 (q j : ℕ) := HistTile.e (CompositeAP.refMod q) j
noncomputable def hist2 (q a j : ℕ) := count q HistTile.bound (logBin (CompositeAP.rate q)) 1 a j

private theorem one_count2 (q B a j : ℕ) :
    count q B (logBin (CompositeAP.rate q)) 1 a j = ((Ico (ideal (CompositeAP.rate q) j) (ideal (CompositeAP.rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q)).card := by
  classical
  have char (m : ℕ) (hm : 0 < m) :
      logBin (CompositeAP.rate q) m = j ↔ m ∈ Ico (ideal (CompositeAP.rate q) j) (ideal (CompositeAP.rate q) (j + 1)) := by
    rw [mem_Ico, ideal_log hm, ← not_le, ideal_log hm]; omega
  rw [count_tuples]
  simp only [index, product, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← card_filter]
  apply card_bij (fun t _ => value (t 0))
  · intro t ht
    obtain ⟨hj, hc⟩ := (mem_filter.mp ht).2
    have mx : value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    exact mem_filter.mpr ⟨(char _ (value_pos (t 0))).mp hj, (t 0).prop.1, mx, (t 0).prop.2, hc⟩
  · intro t _ u _ he
    funext i
    have ez : i = 0 := Subsingleton.elim _ _
    subst i
    exact Subtype.ext (Fin.ext he)
  · intro m hm
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := mem_filter.mp hm
    let v : Atom B := ⟨⟨m, by omega⟩, hm1, hmw⟩
    exact ⟨fun _ => v, mem_filter.mpr ⟨mem_univ _, (char m (by omega)).mpr inCell, hmc⟩, rfl⟩

theorem hist2_eq {q a j : ℕ} (ha : a < q) (hj : 1 < ideal (CompositeAP.rate q) j) :
    hist2 q a j = countCell q (e2 q j) (e2 q (j + 1) - e2 q j) a := by
  classical
  rw [hist2, one_count2]
  symm
  have char (m : ℕ) : e2 q j < m ∧ m ≤ e2 q (j + 1) ↔
      ideal (CompositeAP.rate q) j ≤ m ∧ m < ideal (CompositeAP.rate q) (j + 1) ∧ 1 < m ∧ m ≤ HistTile.bound := by
    have := ideal_mono (CompositeAP.rate q) (Nat.le_succ j)
    unfold e2 HistTile.e CompositeAP.rate at *; change _ ↔ _; omega
  let T := (active (e2 q j) (e2 q (j + 1) - e2 q j)).filter (fun i => Nat.mod (e2 q j + i + 1) q = a)
  change T.card = _
  have dom (i : ℕ) : i ∈ T ↔ i < e2 q (j + 1) - e2 q j ∧
      (e2 q j + i + 1).Coprime LogShort.wheel ∧ Nat.mod (e2 q j + i + 1) q = a := by
    simp only [T, active, mem_filter, mem_range, and_assoc]
  have cod (m : ℕ) : m ∈ (Ico (ideal (CompositeAP.rate q) j) (ideal (CompositeAP.rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ HistTile.bound ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q) ↔
      (e2 q j < m ∧ m ≤ e2 q (j + 1)) ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = a := by
    rw [char, small_mod ha]; simp only [mem_filter, mem_Ico, and_assoc]
  apply card_bij (fun i _ => e2 q j + i + 1)
  · intro i hi
    obtain ⟨h, c, r⟩ := (dom i).1 hi
    exact (cod _).2 ⟨⟨by omega, by omega⟩, c, r⟩
  · intro i _ k _ eqn; omega
  · intro m hm
    obtain ⟨⟨l, u⟩, c, r⟩ := (cod m).1 hm
    have eqn : e2 q j + (m - (e2 q j + 1)) + 1 = m := by omega
    refine ⟨m - (e2 q j + 1), (dom _).2 ⟨by omega, ?_, ?_⟩, eqn⟩ <;> rwa [eqn]

private theorem unit_bound2 {q : ℕ} (hm : CompositeAP.Good q) :
    Real.exp (1 / ((CompositeAP.rate q : ℕ) : ℝ)) ≤ 1 + 250 * (q : ℝ) / HistTile.bound := by
  have u := (CompositeAP.seed_ok hm).2
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [CompositeAP.rate, CompositeAP.seed, CompositeAP.refMod, Mesh.rate, Mesh.seed,
      unit, seed131072, seed262144, seed524288, scale, HistTile.bound] at u ⊢ <;> linarith only [u]

theorem gap2 {q : ℕ} (hm : CompositeAP.Good q) (j : ℕ) : e2 q (j + 1) - e2 q j ≤ 250 * q := by
  by_cases cap : ideal (CompositeAP.rate q) j ≤ HistTile.bound
  · let l := ideal (CompositeAP.rate q) j
    have lr : (l : ℝ) ≤ (HistTile.bound : ℝ) := by exact_mod_cast cap
    have lp : 0 < l := Nat.ceil_pos.mpr (Real.exp_pos _)
    have near : ideal (CompositeAP.rate q) (j + 1) ≤ l + 250 * q := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      have first : Real.exp ((j : ℝ) / (CompositeAP.rate q : ℕ)) ≤ (l : ℝ) := Nat.le_ceil _
      have ev := mul_le_mul first (unit_bound2 hm) (Real.exp_pos _).le (Nat.cast_nonneg l)
      have h := mul_le_mul_of_nonneg_right lr (show (0 : ℝ) ≤ 250 * (q : ℝ) / HistTile.bound by positivity)
      push_cast
      dsimp [HistTile.bound] at h ev
      linarith only [h, ev]
    change min HistTile.bound (ideal (CompositeAP.rate q) (j + 1) - 1) - min HistTile.bound (l - 1) ≤ 250 * q
    omega
  · unfold e2 HistTile.e CompositeAP.rate at *; change min HistTile.bound _ - min HistTile.bound _ ≤ _; omega

theorem edge_gt_one2 {q j : ℕ} (hm : CompositeAP.Good q) (h : CompositeAP.baseBin q ≤ j) :
    1 < ideal (CompositeAP.rate q) j := by
  have first : 0 < CompositeAP.baseBin q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_contra! le
  have x := (ideal_log (by decide : 0 < 1)).1 le
  have z : logBin (CompositeAP.rate q) 1 = 0 := by simp [logBin]
  omega

theorem fits_bytes2 {q j : ℕ} (hm : CompositeAP.Good q) (left : CompositeAP.baseBin q ≤ j) :
    Fits 8 q (fun a => hist2 q a j) := by
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro a ha
  change hist2 q a j < 2 ^ 8
  rw [hist2_eq ha (edge_gt_one2 hm left)]
  exact (count_cap qp (gap2 hm j) _ _).trans_lt (by decide)

theorem past_cap2 {q a j : ℕ} (hm : CompositeAP.Good q) (ha : a < q) (h : CompositeAP.capBin q < j) :
    hist2 q a j = 0 := by
  have c := (CompositeAP.pin_constants hm).2.1
  have n : HistTile.bound < ideal (CompositeAP.rate q) j := by
    by_contra! bad
    have v := (ideal_log (by decide : 0 < HistTile.bound)).1 bad
    change j ≤ logBin (CompositeAP.rate q) 1000000000 at v
    omega
  have m : ideal (CompositeAP.rate q) j ≤ ideal (CompositeAP.rate q) (j + 1) := ideal_mono _ (Nat.le_succ j)
  have hi : 1 < ideal (CompositeAP.rate q) j := (by decide : 1 ≤ HistTile.bound).trans_lt n
  rw [hist2_eq ha hi]
  have e1 : e2 q j = HistTile.bound := by
    unfold e2 HistTile.e CompositeAP.rate at *; exact min_eq_left (by omega)
  have e2' : e2 q (j + 1) = HistTile.bound := by
    unfold e2 HistTile.e CompositeAP.rate at *
    exact min_eq_left (show HistTile.bound ≤ ideal (Mesh.rate (CompositeAP.refMod q)) (j + 1) - 1 by omega)
  simp [e1, e2', countCell, active]

structure Block2 (q d t : ℕ) where
  data : ℕ → ℕ → ℕ
  correct : ∀ w, 8 ≤ w → w ≤ 8 * q → ∀ a < q, data w a =
    packed w (256 * 2 ^ d) (fun i => hist2 q a (startBinAt2 q t + i))

def join2 {q d t : ℕ} (l : Block2 q d t) (r : Block2 q d (t + 2 ^ d)) : Block2 q (d + 1) t where
  data w a := l.data w a + (r.data w a <<< (w * (256 * 2 ^ d)))
  correct w h1 h2 a ha := by
    rw [l.correct _ h1 h2 _ ha, r.correct _ h1 h2 _ ha]
    have len : 256 * 2 ^ (d + 1) = 256 * 2 ^ d + 256 * 2 ^ d := by ring
    have idx (i : ℕ) : startBinAt2 q (t + 2 ^ d) + i = startBinAt2 q t + (256 * 2 ^ d + i) := by
      unfold startBinAt2; ring
    simp only [idx, len, Nat.shiftLeft_eq]
    rw [pow_mul 2 w (256 * 2 ^ d), Nat.mul_comm _ ((2 ^ w) ^ (256 * 2 ^ d))]
    exact (Packing.split (2 ^ w) (256 * 2 ^ d) (256 * 2 ^ d) _).symm

noncomputable def empty2 {q d t : ℕ} (hm : CompositeAP.Good q) (late : CompositeAP.capBin q < startBinAt2 q t) :
    Block2 q d t where
  data _ _ := 0
  correct w _ _ a ha := by
    symm
    apply sum_eq_zero
    intro i _
    change hist2 q a (startBinAt2 q t + i) * (2 ^ w) ^ i = 0
    rw [past_cap2 hm ha (by omega), zero_mul]

end CompositeAP.HistBank2

namespace CompositeAP.PackedPower2
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.PackedPower
open CompositeAP.Group2 CompositeAP.HistBank2

noncomputable def bin2 (q n : ℕ) := PackedPower.bin (CompositeAP.refMod q) n
noncomputable def CP2 (q k c : ℕ) := tuplePoly2 q HistTile.bound (bin2 q) k c
noncomputable def SP2 (q k : ℕ) := PackedPower.SP (CompositeAP.refMod q) k

theorem shifted2 {q B k : ℕ} (hm : CompositeAP.Good q) (t : Tuple B k) :
    index (logBin (CompositeAP.rate q)) t = k * CompositeAP.baseBin q + index (bin2 q) t :=
  PackedPower.shifted (CompositeAP.refGood hm) t

private theorem coeff_shift2 {q B k a : ℕ} (hm : CompositeAP.Good q) (i : ℕ) :
    count q B (logBin (CompositeAP.rate q)) k a (k * CompositeAP.baseBin q + i) = count q B (bin2 q) k a i := by
  rw [count_tuples, count_tuples]
  apply sum_congr rfl
  intro t _
  rw [shifted2 hm t]
  simp only [Nat.add_left_cancel_iff]

theorem fine_coeff2 {q k c : ℕ} (hm : CompositeAP.Good q) (hc : c < size q) (i : ℕ) :
    count q HistTile.bound (logBin (CompositeAP.rate q)) k (res q c) (k * CompositeAP.baseBin q + i) =
      (CP2 q k c).coeff i :=
  (coeff_shift2 hm i).trans (poly_coeff2 hm _ _ _ _ _ hc).symm

theorem fine_zero2 {q B k a i : ℕ} (hm : CompositeAP.Good q) (hi : i < k * CompositeAP.baseBin q) :
    count q B (logBin (CompositeAP.rate q)) k a i = 0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  rw [shifted2 hm t]
  exact ite_eq_right (by intro h; omega)

theorem base_vanish2 {q c : ℕ} (hm : CompositeAP.Good q) (hc : c < size q) {i : ℕ} (hi : CompositeAP.baseLength q ≤ i) :
    (CP2 q 1 c).coeff i = 0 := by
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [← fine_coeff2 hm hc i, one_mul]
  exact past_cap2 (a := res q c) hm (Nat.mod_lt _ qp) (j := CompositeAP.baseBin q + i)
    (by dsimp [CompositeAP.baseLength] at hi; omega)

theorem scalar_eq_classes2 {q : ℕ} (hm : CompositeAP.Good q) (k : ℕ) :
    SP2 q k = ∑ c ∈ range (size q), CP2 q k c := by
  unfold SP2 PackedPower.SP PackedPower.scalar CP2 tuplePoly2 bin2
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_ite_eq (range (size q)) (cls q (product t)) (fun _ => (X ^ index (bin (CompositeAP.refMod q)) t : ℕ[X])),
    ite_eq_left (mem_range.mpr (cls_spec hm (product_unit hm t)).1)]

theorem class_le_scalar2 {q c : ℕ} (hm : CompositeAP.Good q) (hc : c < size q) (k i : ℕ) :
    (CP2 q k c).coeff i ≤ (SP2 q k).coeff i := by
  rw [scalar_eq_classes2 hm, finsetSum_coeff]
  exact single_le_sum (fun d _ => Nat.zero_le ((CP2 q k d).coeff i)) (mem_range.mpr hc)

theorem byte_fit2 {q c : ℕ} (hq : CompositeAP.Good q) (hc : c < size q) (i : ℕ) :
    (CP2 q 1 c).coeff i < 2 ^ 8 := by
  have qp : 0 < q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h := fits_bytes2 (q := q) (j := CompositeAP.baseBin q + i) hq (by omega) (res q c) (Nat.mod_lt _ qp)
  have e := fine_coeff2 (k := 1) hq hc i
  simp only [one_mul] at e
  exact e ▸ h

end CompositeAP.PackedPower2

namespace CompositeAP.ScalarLayers2
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open CompositeAP.Group2 CompositeAP.HistBank2 CompositeAP.PackedPower2

structure Input2 (q : ℕ) where
  data : ℕ → ℕ → ℕ
  sound : ∀ w, 8 ≤ w → w ≤ 8 * q → ∀ c < size q, data w c = (CP2 q 1 c).eval (2 ^ w)

noncomputable def of_block2 {q d : ℕ} (hm : CompositeAP.Good q) (r : Block2 q d 0)
    (length : CompositeAP.baseLength q ≤ 256 * 2 ^ d) : Input2 q where
  data w c := r.data w (res q c)
  sound w lo hi c hc := by
    have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have qa : res q c < q := Nat.mod_lt _ qp
    rw [r.correct _ lo hi _ qa, eval_of_vanish _ _ _ (fun i h => base_vanish2 hm hc (length.trans h))]
    apply pack_congr
    intro i _
    simpa only [startBinAt2, Nat.mul_zero, Nat.add_zero, one_mul, hist2] using fine_coeff2 (k := 1) hm hc i

structure Scalar2 (q k : ℕ) where
  data : ℕ
  correct : Exact 64 (CompositeAP.span q k) (SP2 q k) data
  fits : Fits (CompositeAP.width q) (CompositeAP.span q k) (SP2 q k).coeff

theorem span2_le {q a b : ℕ} (h : a ≤ b) : CompositeAP.span q b ≤ CompositeAP.span q a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

theorem span2_le_ref {q : ℕ} (hm : CompositeAP.Good q) (k : ℕ) :
    CompositeAP.span q k ≤ PackedPower.span (CompositeAP.refMod q) k := by
  have hc := CompositeAP.cellCount_le_ref hm
  unfold CompositeAP.span PackedPower.span CompositeAP.nodeBin Mesh.nodeBin
  change CompositeAP.startBin q + 4 * CompositeAP.cellCount q + 1 - k * CompositeAP.baseBin q ≤
    Mesh.startBin (CompositeAP.refMod q) + 4 * Mesh.cellCount (CompositeAP.refMod q) + 1 -
      k * Mesh.baseBin (CompositeAP.refMod q)
  have hs : CompositeAP.startBin q = Mesh.startBin (CompositeAP.refMod q) := rfl
  have hb : CompositeAP.baseBin q = Mesh.baseBin (CompositeAP.refMod q) := rfl
  rw [hs, hb]
  exact Nat.sub_le_sub_right (by omega) _

noncomputable def fromRef {q k : ℕ} (hm : CompositeAP.Good q) (s : Scalar (CompositeAP.refMod q) k) :
    Scalar2 q k where
  data := trim 64 (CompositeAP.span q k) s.data
  correct := by
    have h := ScalarLayers.smaller s.correct (span2_le_ref hm k)
    change trim 64 (CompositeAP.span q k) s.data = Nat.mod _ ((2 ^ 64) ^ (CompositeAP.span q k))
    rw [trim_eq] at h ⊢
    exact (Nat.mod_mod ..).symm.trans h
  fits i hi := s.fits i (hi.trans_le (span2_le_ref hm k))

noncomputable def refScalar9 : (m : Fin 7) → Scalar 9 (m.val + 1)
  | ⟨0, _⟩ => Q9Family.s1
  | ⟨1, _⟩ => Q9Family.s2
  | ⟨2, _⟩ => Q9Family.s3
  | ⟨3, _⟩ => Q9Family.s4
  | ⟨4, _⟩ => Q9Family.s5
  | ⟨5, _⟩ => Q9Family.s6
  | ⟨6, _⟩ => Q9Family.s7

noncomputable def refScalar25 : (m : Fin 7) → Scalar 25 (m.val + 1)
  | ⟨0, _⟩ => Q25Family.s1
  | ⟨1, _⟩ => Q25Family.s2
  | ⟨2, _⟩ => Q25Family.s3
  | ⟨3, _⟩ => Q25Family.s4
  | ⟨4, _⟩ => Q25Family.s5
  | ⟨5, _⟩ => Q25Family.s6
  | ⟨6, _⟩ => Q25Family.s7

noncomputable def refScalar49 : (m : Fin 7) → Scalar 49 (m.val + 1)
  | ⟨0, _⟩ => Q49Family.s1
  | ⟨1, _⟩ => Q49Family.s2
  | ⟨2, _⟩ => Q49Family.s3
  | ⟨3, _⟩ => Q49Family.s4
  | ⟨4, _⟩ => Q49Family.s5
  | ⟨5, _⟩ => Q49Family.s6
  | ⟨6, _⟩ => Q49Family.s7

noncomputable def scalarOf {q : ℕ} (hm : CompositeAP.Good q) (m : Fin 7) : Scalar2 q (m.val + 1) :=
  fromRef hm (
    if h9 : CompositeAP.refMod q = 9 then h9 ▸ refScalar9 m
    else if h25 : CompositeAP.refMod q = 25 then h25 ▸ refScalar25 m
    else (show CompositeAP.refMod q = 49 by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CompositeAP.refMod] at h9 h25 ⊢) ▸ refScalar49 m)

end CompositeAP.ScalarLayers2

namespace CompositeAP.ClassProduct2
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open CompositeAP.Group2 CompositeAP.PackedPower2 CompositeAP.ScalarLayers2

structure Rows2 (q k : ℕ) where
  data : ℕ → ℕ
  correct : ∀ c < size q, Exact (CompositeAP.width q) (CompositeAP.span q k) (CP2 q k c) (data c)

theorem first_exact2 {q c : ℕ} (hq : CompositeAP.Good q) (first : Rows2 q 1) (hc : c < size q) :
    first.data c = (CP2 q 1 c).eval (2 ^ (CompositeAP.width q)) := by
  have width8 : 8 ≤ CompositeAP.width q := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have cap : CompositeAP.baseLength q ≤ CompositeAP.span q 1 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have bound : (CP2 q 1 c).eval (2 ^ (CompositeAP.width q)) < (2 ^ (CompositeAP.width q)) ^ (CompositeAP.span q 1) := by
    rw [eval_of_vanish _ _ (CompositeAP.span q 1) (fun i hi => base_vanish2 hq hc (cap.trans hi))]
    exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
      (byte_fit2 hq hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width8))
  exact (first.correct c hc).trans (Nat.mod_eq_of_lt bound)

noncomputable def startRows2 {q : ℕ} (hm : CompositeAP.Good q) (B : Input2 q)
    (v : ℕ → ℕ) (hv : ∀ c < size q, v c = B.data (CompositeAP.width q) c) : Rows2 q 1 where
  data := v
  correct c hc := by
    have wb : 8 ≤ CompositeAP.width q ∧ CompositeAP.width q ≤ 8 * q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have cap : CompositeAP.baseLength q ≤ CompositeAP.span q 1 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have bound : (CP2 q 1 c).eval (2 ^ (CompositeAP.width q)) < (2 ^ (CompositeAP.width q)) ^ (CompositeAP.span q 1) := by
      rw [eval_of_vanish _ _ (CompositeAP.span q 1) (fun i hi => base_vanish2 hm hc (cap.trans hi))]
      exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
        (byte_fit2 hm hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) wb.1))
    rw [hv c hc, B.sound _ wb.1 wb.2 _ hc]
    exact (Nat.mod_eq_of_lt bound).symm

theorem lanes2 {q k c : ℕ} (hm : CompositeAP.Good q) (rows : Rows2 q k) (scalar : Scalar2 q k)
    (hc : c < size q) : rows.data c = packed (CompositeAP.width q) (CompositeAP.span q k) (CP2 q k c).coeff :=
  exact_pack (rows.correct c hc) (fun i hi => (class_le_scalar2 hm hc k i).trans_lt (scalar.fits i hi))

end CompositeAP.ClassProduct2

namespace CompositeAP.NodeMoments2
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.BinTransfer PrimePowerAP.HistTile
open PrimePowerAP.AtomTuples
open CompositeAP.Group2 CompositeAP.PackedPower2 CompositeAP.ScalarLayers2 CompositeAP.ClassProduct2

def cut02 (q k : ℕ) (upper : Bool) := CompositeAP.startBin q + 1 - (k * CompositeAP.baseBin q + delta upper k)
def offset2 (q k : ℕ) (upper : Bool) := k * CompositeAP.baseBin q + beta upper k

def momentWord2 {q k : ℕ} (rows : Rows2 q k) (c : ℕ) (upper : Bool) :=
  sampleWord (CompositeAP.width q) (CompositeAP.gridDepth q) (CompositeAP.cellCount q)
    (cut02 q k upper) (offset2 q k upper) (rows.data c)

theorem dimensions2 {q k : ℕ} (hm : CompositeAP.Good q) (hk : k ≤ 7) (upper : Bool) :
    24 ≤ CompositeAP.width q ∧ CompositeAP.width q ≤ 26 ∧ offset2 q k upper ≤ 2 ^ 25 ∧
    CompositeAP.span q k ≤ 2 ^ 24 ∧ cut02 q k upper + 4 * CompositeAP.cellCount q ≤ CompositeAP.span q k ∧
    CompositeAP.cellCount q ≤ 2 ^ (CompositeAP.gridDepth q) ∧
    k * CompositeAP.baseBin q + k ≤ CompositeAP.startBin q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases upper <;> interval_cases k <;> decide

private theorem shifted_sum2 {q k c : ℕ} (hm : CompositeAP.Good q) (hc : c < size q) (n d : ℕ)
    (h : k * CompositeAP.baseBin q ≤ n) :
    (∑ i ∈ range n, (i + d) * count q HistTile.bound (logBin (CompositeAP.rate q)) k (res q c) i) =
      moment (k * CompositeAP.baseBin q + d) (CP2 q k c).coeff (n - k * CompositeAP.baseBin q) := by
  let b := k * CompositeAP.baseBin q
  have z : (∑ i ∈ range b, (i + d) * count q HistTile.bound (logBin (CompositeAP.rate q)) k (res q c) i) = 0 :=
    sum_eq_zero fun i hi => by rw [fine_zero2 hm (mem_range.mp hi), mul_zero]
  conv_lhs => rw [show n = b + (n - b) by dsimp [b]; omega, sum_range_add, z, zero_add]
  apply sum_congr rfl
  intro i _
  dsimp only [b]
  rw [fine_coeff2 hm hc i]
  ring

noncomputable def natRow2 (q k a j : ℕ) (upper : Bool) :=
  ∑ i ∈ range (j + 1 - delta upper k),
    (i + beta upper k) * count q HistTile.bound (logBin (CompositeAP.rate q)) k a i

theorem row_spec2 {q k c : ℕ} (hm : CompositeAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (i : ℕ) (upper : Bool) :
    moment (offset2 q k upper) (CP2 q k c).coeff (cut02 q k upper + 4 * i) =
      natRow2 q k (res q c) (CompositeAP.nodeBin q i) upper := by
  obtain ⟨_, _, _, _, _, _, h⟩ := dimensions2 hm hk upper
  have sub : delta upper k ≤ k := by cases upper <;> simp [delta]
  have enough : k * CompositeAP.baseBin q ≤ CompositeAP.nodeBin q i + 1 - delta upper k := by
    dsimp [CompositeAP.nodeBin]; omega
  rw [natRow2, shifted_sum2 hm hc _ _ enough]
  have e : cut02 q k upper + 4 * i = CompositeAP.nodeBin q i + 1 - delta upper k - k * CompositeAP.baseBin q := by
    unfold cut02 CompositeAP.nodeBin; omega
  rw [e]; rfl

theorem momentWord2_eq {q k c : ℕ} (hm : CompositeAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows2 q k) (scalar : Scalar2 q k) (upper : Bool) :
    momentWord2 rows c upper = packed (4 * CompositeAP.width q) (CompositeAP.cellCount q + 1)
      (fun i => natRow2 q k (res q c) (CompositeAP.nodeBin q i) upper) := by
  obtain ⟨fw, wf, ol, cap, lim, sz, _⟩ := dimensions2 hm hk upper
  have fit := fun i (hi : i < CompositeAP.span q k) =>
    (class_le_scalar2 hm hc k i).trans_lt (scalar.fits i hi)
  rw [momentWord2, lanes2 hm rows scalar hc, samples_eq fw wf ol lim cap sz _ fit]
  exact pack_congr _ _ fun i _ => row_spec2 hm hk hc i upper

theorem natRow2_bound {q k c i : ℕ} (hm : CompositeAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (hi : i ≤ CompositeAP.cellCount q) (scalar : Scalar2 q k) (upper : Bool) :
    natRow2 q k (res q c) (CompositeAP.nodeBin q i) upper ≤ rowCap := by
  obtain ⟨_, wf, ol, cap, lim, _, _⟩ := dimensions2 hm hk upper
  rw [← row_spec2 hm hk hc]
  exact moment_bound _ wf (fun j hj => (class_le_scalar2 hm hc k j).trans_lt (scalar.fits j hj))
    ol (by omega) cap

theorem natRow2_lo {q k a j : ℕ} (h : k ≤ j) :
    ((natRow2 q k a j false : ℕ) : ℤ) = (ShortInt.row (CompositeAP.rate q) q HistTile.bound k a j).lo := by
  have eqn : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  simp only [natRow2, delta, beta, Bool.false_eq_true, ite_false, Nat.add_zero, ShortInt.row, eqn]

theorem natRow2_hi (q k a j : ℕ) :
    ((natRow2 q k a j true : ℕ) : ℤ) = (ShortInt.row (CompositeAP.rate q) q HistTile.bound k a j).hi := by
  simp only [natRow2, delta, beta, ite_true, Nat.sub_zero, ShortInt.row]

end CompositeAP.NodeMoments2

namespace CompositeAP.SignedRows2
open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.SignedRows
open PrimePowerAP.NodeMoments PrimePowerAP.HistTile
open CompositeAP.Group2 CompositeAP.ScalarLayers2 CompositeAP.ClassProduct2 CompositeAP.NodeMoments2

structure Family2 (q : ℕ) where
  rows : (m : Fin 7) → Rows2 q (m.val + 1)
  scalar : (m : Fin 7) → Scalar2 q (m.val + 1)

def aggregate2 {q : ℕ} (F : Family2 q) (c : ℕ) (upper minus : Bool) :=
  part minus (fun m => momentWord2 (F.rows m) c (upper.xor minus))

noncomputable def atNode2 (q a i : ℕ) (upper minus : Bool) :=
  part minus fun m => natRow2 q (m.val + 1) a (CompositeAP.nodeBin q i) (upper.xor minus)

theorem aggregate2_eq {q c : ℕ} (hm : CompositeAP.Good q) (hc : c < size q)
    (F : Family2 q) (upper minus : Bool) : aggregate2 F c upper minus =
    packed (4 * CompositeAP.width q) (CompositeAP.cellCount q + 1)
      (fun i => atNode2 q (res q c) i upper minus) := by
  have eqn (m : Fin 7) := momentWord2_eq hm (by omega : m.val + 1 ≤ 7) hc (F.rows m) (F.scalar m) (upper.xor minus)
  unfold aggregate2
  simp_rw [eqn]
  cases minus <;> simp only [part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    scale_pack, pack_add, atNode2]

theorem atNode2_le {q c i : ℕ} (hm : CompositeAP.Good q) (hc : c < size q) (hi : i ≤ CompositeAP.cellCount q)
    (F : Family2 q) (upper minus : Bool) : atNode2 q (res q c) i upper minus ≤ 1408 * rowCap := by
  have each (m : Fin 7) := natRow2_bound hm (by omega : m.val + 1 ≤ 7) hc hi (F.scalar m) (upper.xor minus)
  cases minus <;> simp only [atNode2, part, ite_true, ite_false, Bool.false_eq_true, positive, negative] <;>
    have a := each 0 <;> have b := each 1 <;> have c := each 2 <;> have d := each 3 <;>
    have e := each 4 <;> have f := each 5 <;> have g := each 6 <;> omega

private theorem expand2 (v : ℕ → Boxes.Box) :
    let b := Boxes.sum (Finset.range 7) (fun m => Boxes.times (ShortInt.coeff m) (v (m + 1)))
    b.lo = 840 * (v 1).lo + 280 * (v 3).lo + 168 * (v 5).lo + 120 * (v 7).lo -
      (420 * (v 2).hi + 210 * (v 4).hi + 140 * (v 6).hi) ∧
    b.hi = 840 * (v 1).hi + 280 * (v 3).hi + 168 * (v 5).hi + 120 * (v 7).hi -
      (420 * (v 2).lo + 210 * (v 4).lo + 140 * (v 6).lo) := by
  norm_num [Boxes.sum, Finset.sum_range_succ, ShortInt.coeff, Boxes.times] <;> constructor <;> ring

theorem signed2 {q : ℕ} (hm : CompositeAP.Good q) (a i : ℕ) (u : Bool) :
    (atNode2 q a i u false : ℤ) - (atNode2 q a i u true : ℤ) =
    (if u then (ShortInt.shortBox (CompositeAP.rate q) q HistTile.bound a (CompositeAP.nodeBin q i)).hi
      else (ShortInt.shortBox (CompositeAP.rate q) q HistTile.bound a (CompositeAP.nodeBin q i)).lo) := by
  have big : 7 ≤ CompositeAP.nodeBin q i := by
    have h : 7 ≤ CompositeAP.startBin q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold CompositeAP.nodeBin; omega
  have low (m : Fin 7) := natRow2_lo (q := q) (a := a) (j := CompositeAP.nodeBin q i) (k := m.val + 1) (by omega)
  have up (m : Fin 7) := natRow2_hi q (m.val + 1) a (CompositeAP.nodeBin q i)
  have eqn := expand2 (ShortInt.row (CompositeAP.rate q) q HistTile.bound · a (CompositeAP.nodeBin q i))
  cases u <;> simp only [atNode2, part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up] <;>
    first | exact eqn.1.symm | exact eqn.2.symm

end CompositeAP.SignedRows2
