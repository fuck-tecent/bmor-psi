import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.RefineBand

namespace PrimeAP.Group3
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer

def size (q : ℕ) : ℕ := q - 1

def gen : ℕ → ℕ
  | 3 => 2
  | 5 => 2
  | 7 => 3
  | 11 => 2
  | 13 => 2
  | 17 => 3
  | 19 => 2
  | 23 => 5
  | 29 => 2
  | 31 => 3
  | 37 => 2
  | 41 => 6
  | 43 => 3
  | 47 => 5
  | _ => 1

def res (q c : ℕ) := Nat.mod (gen q ^ c) q
def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)
def op (q i j : ℕ) := Nat.mod (i + j) (size q)
def subClass (q c i : ℕ) := Nat.mod (c + size q - i) (size q)

set_option maxHeartbeats 0 in
private theorem tables {q : ℕ} (hm : Good q) :
    (∀ a : Fin q, a.val.Coprime q → locate q a.val < size q ∧ res q (locate q a.val) = a.val) ∧
    (∀ i : Fin (size q), (res q i).Coprime q) ∧
    (∀ i j : Fin (size q), (res q i = res q j → i.val = j.val) ∧
      res q (op q i j) = Nat.mod (res q i * res q j) q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem size_pos {q : ℕ} (hm : Good q) : 0 < size q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem q_pos {q : ℕ} (hm : Good q) : 0 < q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem size_eq_totient {q : ℕ} (hm : Good q) : size q = q.totient := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem res_coprime {q c : ℕ} (hm : Good q) (hc : c < size q) : (res q c).Coprime q :=
  (tables hm).2.1 ⟨c, hc⟩

theorem res_lt {q c : ℕ} (hm : Good q) : res q c < q :=
  Nat.mod_lt _ (q_pos hm)

theorem op_lt {q i j : ℕ} (hm : Good q) : op q i j < size q :=
  Nat.mod_lt _ (size_pos hm)

theorem subClass_lt {q c i : ℕ} (hm : Good q) : subClass q c i < size q :=
  Nat.mod_lt _ (size_pos hm)

theorem op_iff {q i j c : ℕ} (hm : Good q) (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  have fold (x : ℕ) (hx : x < size q + size q) :
      Nat.mod x (size q) = if x < size q then x else x - size q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have e : x = (x - size q) + size q := by omega
      exact (congrArg (fun u => Nat.mod u (size q)) e).trans
        ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
  unfold op subClass
  rw [fold (i + j) (by omega), fold (c + size q - i) (by omega)]
  split_ifs <;> omega

theorem cls_spec {q n : ℕ} (hm : Good q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have h : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  exact (tables hm).1 ⟨Nat.mod n q, Nat.mod_lt n (q_pos hm)⟩ h

theorem cls_mul {q a b : ℕ} (hm : Good q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a * b) = op q (cls q a) (cls q b) := by
  obtain ⟨la, ea⟩ := cls_spec hm ha
  obtain ⟨lb, eb⟩ := cls_spec hm hb
  obtain ⟨lc, ec⟩ := cls_spec hm (Nat.Coprime.mul_left ha hb)
  have tab := (tables hm).2.2 ⟨_, la⟩ ⟨_, lb⟩
  apply ((tables hm).2.2 ⟨_, lc⟩ ⟨_, op_lt hm⟩).1
  change res q (cls q (a * b)) = res q (op q (cls q a) (cls q b))
  rw [ec, tab.2, ea, eb]
  exact Nat.mul_mod a b q

theorem cls_eq_iff {q n c : ℕ} (hm : Good q) (hc : c < size q) :
    (n.Coprime q ∧ cls q n = c) ↔ Nat.mod n q = Nat.mod (res q c) q := by
  have reduced : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (res_lt hm)
  rw [reduced]
  constructor
  · rintro ⟨hn, rfl⟩
    exact (cls_spec hm hn).2.symm
  · intro eqn
    have hcop : n.Coprime q := by
      change Nat.gcd n q = 1
      have g : Nat.gcd n q = Nat.gcd (Nat.mod n q) q :=
        (Nat.gcd_comm n q).trans (Nat.gcd_rec q n)
      rw [g, eqn]
      exact res_coprime hm hc
    obtain ⟨h1, h2⟩ := cls_spec hm hcop
    exact ⟨hcop, ((tables hm).2.2 ⟨_, h1⟩ ⟨_, hc⟩).1 (h2.trans eqn)⟩

noncomputable def tuplePoly3 (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if (product t).Coprime q ∧ cls q (product t) = c then X ^ index bin t else 0

theorem poly_coeff3 {q : ℕ} (hm : Good q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) (hc : c < size q) :
    (tuplePoly3 q B bin k c).coeff i = count q B bin k (res q c) i := by
  rw [tuplePoly3, finsetSum_coeff, count_tuples]
  apply sum_congr rfl
  intro t _
  have h := cls_eq_iff hm hc (n := product t)
  by_cases hc1 : (product t).Coprime q ∧ cls q (product t) = c
  · rw [ite_eq_left hc1, coeff_X_pow]
    by_cases hi : i = index bin t
    · simp [hi, h.mp hc1]
    · simp [hi, Ne.symm hi]
  · rw [ite_eq_right hc1, coeff_zero]
    have h2 : ¬(index bin t = i ∧ Nat.mod (product t) q = Nat.mod (res q c) q) := fun p => hc1 (h.mpr p.2)
    rw [ite_eq_right h2]

theorem poly_add3 {q : ℕ} (hm : Good q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < size q) :
    tuplePoly3 q B bin (a + b) c =
      ∑ d ∈ range (size q), tuplePoly3 q B bin a d * tuplePoly3 q B bin b (subClass q c d) := by
  unfold tuplePoly3
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if (product t).Coprime q ∧ cls q (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if (product (Fin.append u v)).Coprime q ∧ cls q (product (Fin.append u v)) = c then
    X ^ index bin (Fin.append u v) else 0) = _
  have prod_append : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have idx_append : index bin (Fin.append u v) = index bin u + index bin v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [prod_append, idx_append, pow_add]
  by_cases huc : (product u).Coprime q
  · by_cases hvc : (product v).Coprime q
    · have huv : (product u * product v).Coprime q := Nat.Coprime.mul_left huc hvc
      have hu := (cls_spec hm huc).1
      have hv := (cls_spec hm hvc).1
      have key := op_iff hm hu hv hc
      rw [cls_mul hm huc hvc]
      rw [Finset.sum_eq_single (cls q (product u))]
      · conv_rhs => rw [ite_eq_left ⟨huc, rfl⟩]
        by_cases h : op q (cls q (product u)) (cls q (product v)) = c
        · rw [ite_eq_left ⟨huv, h⟩, ite_eq_left ⟨hvc, key.mp h⟩]
        · rw [ite_eq_right (fun p => h p.2), ite_eq_right (fun p => h (key.mpr p.2)), mul_zero]
      · intro d _ hne
        rw [ite_eq_right (fun p => hne p.2.symm), zero_mul]
      · intro hnot
        exact (hnot (mem_range.mpr hu)).elim
    · have hnot : ¬(product u * product v).Coprime q := fun h => hvc (Nat.coprime_mul_iff_left.mp h).2
      rw [ite_eq_right (fun p => hnot p.1)]
      symm; apply Finset.sum_eq_zero; intro d _
      have h0 : (if (product v).Coprime q ∧ cls q (product v) = subClass q c d then X ^ index bin v else (0 : ℕ[X])) = 0 :=
        ite_eq_right (fun p => hvc p.1)
      rw [h0, mul_zero]
  · have hnot : ¬(product u * product v).Coprime q := fun h => huc (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_right (fun p => hnot p.1)]
    symm; apply Finset.sum_eq_zero; intro d _
    rw [ite_eq_right (fun p => huc p.1), zero_mul]

end PrimeAP.Group3

namespace PrimeAP.HistBank3
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve PrimePowerAP.TileEdges PrimePowerAP.HistTile PrimePowerAP.BinTransfer
open PrimePowerAP.AtomTuples PrimePowerAP.Edges
open PrimeAP.FineGeometry3

noncomputable def hist3 (q a j : ℕ) := count q HistTile.bound (logBin (rate q)) 1 a j

private theorem one_count3 (q B a j : ℕ) :
    count q B (logBin (rate q)) 1 a j = ((Ico (ideal (rate q) j) (ideal (rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q)).card := by
  classical
  have char (m : ℕ) (hm : 0 < m) :
      logBin (rate q) m = j ↔ m ∈ Ico (ideal (rate q) j) (ideal (rate q) (j + 1)) := by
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

theorem hist3_eq {q a j : ℕ} (ha : a < q) (hj : 1 < ideal (rate q) j) :
    hist3 q a j = countCell q (e3 q j) (e3 q (j + 1) - e3 q j) a := by
  classical
  rw [hist3, one_count3]
  symm
  have char (m : ℕ) : e3 q j < m ∧ m ≤ e3 q (j + 1) ↔
      ideal (rate q) j ≤ m ∧ m < ideal (rate q) (j + 1) ∧ 1 < m ∧ m ≤ HistTile.bound := by
    have := ideal_mono (rate q) (Nat.le_succ j)
    unfold e3; omega
  let T := (active (e3 q j) (e3 q (j + 1) - e3 q j)).filter (fun i => Nat.mod (e3 q j + i + 1) q = a)
  change T.card = _
  have dom (i : ℕ) : i ∈ T ↔ i < e3 q (j + 1) - e3 q j ∧
      (e3 q j + i + 1).Coprime LogShort.wheel ∧ Nat.mod (e3 q j + i + 1) q = a := by
    simp only [T, active, mem_filter, mem_range, and_assoc]
  have cod (m : ℕ) : m ∈ (Ico (ideal (rate q) j) (ideal (rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ HistTile.bound ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q) ↔
      (e3 q j < m ∧ m ≤ e3 q (j + 1)) ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = a := by
    rw [char, small_mod ha]; simp only [mem_filter, mem_Ico, and_assoc]
  apply card_bij (fun i _ => e3 q j + i + 1)
  · intro i hi
    obtain ⟨h, c, r⟩ := (dom i).1 hi
    exact (cod _).2 ⟨⟨by omega, by omega⟩, c, r⟩
  · intro i _ k _ eqn; omega
  · intro m hm
    obtain ⟨⟨l, u⟩, c, r⟩ := (cod m).1 hm
    have eqn : e3 q j + (m - (e3 q j + 1)) + 1 = m := by omega
    refine ⟨m - (e3 q j + 1), (dom _).2 ⟨by omega, ?_, ?_⟩, eqn⟩ <;> rwa [eqn]

theorem count_cap_odd {q n : ℕ} (hq : 0 < q) (ho : Odd q) (hn : n ≤ 500 * q) (s a : ℕ) :
    countCell q s n a ≤ 250 := by
  let T := (active s n).filter fun i => Nat.mod (s + i + 1) q = a
  have inside {i : ℕ} (hi : i ∈ T) : i < n := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have rem {i : ℕ} (hi : i ∈ T) : Nat.mod (s + 1 + i) q = a := by
    rw [show s + 1 + i = s + i + 1 by omega]; exact (mem_filter.mp hi).2
  have odd_val {i : ℕ} (hi : i ∈ T) : Nat.mod (s + 1 + i) 2 = 1 := by
    have hc : (s + i + 1).Coprime LogShort.wheel := (mem_filter.mp (mem_filter.mp hi).1).2
    have h2 : (s + i + 1).Coprime 2 := hc.coprime_dvd_right (by decide : 2 ∣ LogShort.wheel)
    have hnd : ¬2 ∣ (s + i + 1) := by
      intro hd; have := Nat.dvd_gcd hd (dvd_refl 2); rw [h2.gcd_eq_one] at this; omega
    have hlt : (s + i + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : (s + i + 1) % 2 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    change (s + 1 + i) % 2 = 1
    rw [show s + 1 + i = s + i + 1 by omega]
    omega
  have h2q : Nat.Coprime 2 q := by
    obtain ⟨k, rfl⟩ := ho
    rw [Nat.coprime_two_left]; exact ⟨k, by ring⟩
  have bound : T.card ≤ (range 250).card := by
    apply card_le_card_of_injOn (fun i => i / (2 * q))
    · intro i hi
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q)).2 (by have := inside hi; omega))
    · intro i hi j hj eqn
      have mq : s + 1 + i ≡ s + 1 + j [MOD q] := (rem hi).trans (rem hj).symm
      have m2 : s + 1 + i ≡ s + 1 + j [MOD 2] := (odd_val hi).trans (odd_val hj).symm
      have iq : i ≡ j [MOD q] := Nat.ModEq.add_left_cancel' (s + 1) mq
      have i2 : i ≡ j [MOD 2] := Nat.ModEq.add_left_cancel' (s + 1) m2
      have i2q : i ≡ j [MOD 2 * q] := (Nat.modEq_and_modEq_iff_modEq_mul h2q).mp ⟨i2, iq⟩
      have ei := Nat.div_add_mod i (2 * q)
      have ej := Nat.div_add_mod j (2 * q)
      change i % (2 * q) = j % (2 * q) at i2q
      change i / (2 * q) = j / (2 * q) at eqn
      rw [← ei, ← ej, eqn, i2q]
  change T.card ≤ 250
  simpa only [card_range] using bound

private theorem unit_bound3 {q : ℕ} (hm : Good q) :
    Real.exp (1 / ((rate q : ℕ) : ℝ)) ≤ 1 + 500 * (q : ℝ) / HistTile.bound := by
  have u : (scale : ℝ) * Real.exp (1 / ((rate q : ℕ) : ℝ)) ≤ ((seed q + 1 : ℕ) : ℝ) := (seed_ok hm).2
  have hnat : (seed q + 1) * HistTile.bound ≤ (HistTile.bound + 500 * q) * scale := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel
  have hreal : ((seed q + 1 : ℕ) : ℝ) * (HistTile.bound : ℝ) ≤
      ((HistTile.bound : ℝ) + 500 * (q : ℝ)) * (scale : ℝ) := by
    exact_mod_cast hnat
  have hsp : (0 : ℝ) < (scale : ℝ) := by positivity
  have hbp : (0 : ℝ) < (HistTile.bound : ℝ) := by positivity
  have hmul : (scale : ℝ) * Real.exp (1 / ((rate q : ℕ) : ℝ)) * (HistTile.bound : ℝ) ≤
      ((HistTile.bound : ℝ) + 500 * (q : ℝ)) * (scale : ℝ) :=
    (mul_le_mul_of_nonneg_right u hbp.le).trans hreal
  have hdiv : Real.exp (1 / ((rate q : ℕ) : ℝ)) * (HistTile.bound : ℝ) ≤ (HistTile.bound : ℝ) + 500 * (q : ℝ) := by
    nlinarith
  have : 1 + 500 * (q : ℝ) / (HistTile.bound : ℝ) = ((HistTile.bound : ℝ) + 500 * (q : ℝ)) / (HistTile.bound : ℝ) := by
    field_simp
  rw [this, le_div_iff₀ hbp]
  exact hdiv

theorem gap3 {q : ℕ} (hm : Good q) (j : ℕ) : e3 q (j + 1) - e3 q j ≤ 500 * q := by
  by_cases cap : ideal (rate q) j ≤ HistTile.bound
  · let l := ideal (rate q) j
    have lr : (l : ℝ) ≤ (HistTile.bound : ℝ) := by exact_mod_cast cap
    have lp : 0 < l := Nat.ceil_pos.mpr (Real.exp_pos _)
    have near : ideal (rate q) (j + 1) ≤ l + 500 * q := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      have first : Real.exp ((j : ℝ) / (rate q : ℕ)) ≤ (l : ℝ) := Nat.le_ceil _
      have ev := mul_le_mul first (unit_bound3 hm) (Real.exp_pos _).le (Nat.cast_nonneg l)
      have h := mul_le_mul_of_nonneg_right lr (show (0 : ℝ) ≤ 500 * (q : ℝ) / HistTile.bound by positivity)
      push_cast
      dsimp [HistTile.bound] at h ev
      linarith only [h, ev]
    change min HistTile.bound (ideal (rate q) (j + 1) - 1) - min HistTile.bound (l - 1) ≤ 500 * q
    omega
  · unfold e3; omega

theorem edge_gt_one3 {q j : ℕ} (hm : Good q) (h : baseBin q ≤ j) :
    1 < ideal (rate q) j := by
  have first : 0 < baseBin q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_contra! le
  have x := (ideal_log (by decide : 0 < 1)).1 le
  have z : logBin (rate q) 1 = 0 := by simp [logBin]
  omega

theorem good_odd {q : ℕ} (hm : Good q) : Odd q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.odd_iff.mpr (by decide)

theorem fits_bytes3 {q j : ℕ} (hm : Good q) (left : baseBin q ≤ j) :
    Fits 8 q (fun a => hist3 q a j) := by
  intro a ha
  change hist3 q a j < 2 ^ 8
  rw [hist3_eq ha (edge_gt_one3 hm left)]
  exact (count_cap_odd (Group3.q_pos hm) (good_odd hm) (gap3 hm j) _ _).trans_lt (by decide)

theorem past_cap3 {q a j : ℕ} (hm : Good q) (ha : a < q) (h : capBin q < j) :
    hist3 q a j = 0 := by
  have c := (pin_constants hm).2.1
  have n : HistTile.bound < ideal (rate q) j := by
    by_contra! bad
    have v := (ideal_log (by decide : 0 < HistTile.bound)).1 bad
    change j ≤ logBin (rate q) 1000000000 at v
    omega
  have m : ideal (rate q) j ≤ ideal (rate q) (j + 1) := ideal_mono _ (Nat.le_succ j)
  have hi : 1 < ideal (rate q) j := (by decide : 1 ≤ HistTile.bound).trans_lt n
  rw [hist3_eq ha hi]
  have e1 : e3 q j = HistTile.bound := min_eq_left (by omega)
  have e2' : e3 q (j + 1) = HistTile.bound := min_eq_left (show HistTile.bound ≤ ideal (rate q) (j + 1) - 1 by omega)
  simp [e1, e2', countCell, active]

end PrimeAP.HistBank3

namespace PrimeAP.PackedPower3
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.PackedPower
open PrimeAP.Group3 PrimeAP.HistBank3

noncomputable def bin3 (q n : ℕ) := logBin (rate q) n - baseBin q
noncomputable def CP3 (q k c : ℕ) := tuplePoly3 q HistTile.bound (bin3 q) k c
noncomputable def SP3 (q k : ℕ) := PackedPower.scalar HistTile.bound (bin3 q) k

theorem atom_bin_low3 {q B : ℕ} (hm : Good q) (a : Atom B) : baseBin q ≤ logBin (rate q) (value a) := by
  rw [← (pin_constants hm).1]
  exact logBin_mono _ (by decide) (atom_lower a)

theorem shifted3 {q B k : ℕ} (hm : Good q) (t : Tuple B k) :
    index (logBin (rate q)) t = k * baseBin q + index (bin3 q) t := by
  unfold index bin3
  have eqn : ∑ i : Fin k, logBin (rate q) (value (t i)) =
      ∑ i : Fin k, (baseBin q + (logBin (rate q) (value (t i)) - baseBin q)) :=
    sum_congr rfl fun i _ => (Nat.add_sub_cancel' (atom_bin_low3 hm (t i))).symm
  rw [eqn, sum_add_distrib]; simp

private theorem coeff_shift3 {q B k a : ℕ} (hm : Good q) (i : ℕ) :
    count q B (logBin (rate q)) k a (k * baseBin q + i) = count q B (bin3 q) k a i := by
  rw [count_tuples, count_tuples]
  apply sum_congr rfl; intro t _
  rw [shifted3 hm t]; simp only [Nat.add_left_cancel_iff]

theorem fine_coeff3 {q k c : ℕ} (hm : Good q) (hc : c < size q) (i : ℕ) :
    count q HistTile.bound (logBin (rate q)) k (res q c) (k * baseBin q + i) =
      (CP3 q k c).coeff i :=
  (coeff_shift3 hm i).trans (poly_coeff3 hm _ _ _ _ _ hc).symm

theorem fine_zero3 {q B k a i : ℕ} (hm : Good q) (hi : i < k * baseBin q) :
    count q B (logBin (rate q)) k a i = 0 := by
  rw [count_tuples]
  apply sum_eq_zero; intro t _
  rw [shifted3 hm t]; exact ite_eq_right (by intro h; omega)

theorem base_vanish3 {q c : ℕ} (hm : Good q) (hc : c < size q) {i : ℕ} (hi : baseLength q ≤ i) :
    (CP3 q 1 c).coeff i = 0 := by
  rw [← fine_coeff3 hm hc i, one_mul]
  exact past_cap3 (a := res q c) hm (res_lt hm) (j := baseBin q + i)
    (by dsimp [baseLength] at hi; omega)

theorem scalar_eq_classes_le41 {q : ℕ} (hm : Good q) (hle : q ≤ 41) (k : ℕ) :
    SP3 q k = ∑ c ∈ range (size q), CP3 q k c := by
  have hdvd : q ∣ LogShort.wheel := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | omega
  unfold SP3 PackedPower.scalar CP3 tuplePoly3
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro t _
  have hcop : (product t).Coprime q :=
    Nat.Coprime.prod_left fun i _ => (t i).prop.2.coprime_dvd_right hdvd
  have hlt : cls q (product t) < size q := (cls_spec hm hcop).1
  rw [Finset.sum_eq_single (cls q (product t))]
  · simp [hcop]
  · intro c _ hne; exact ite_eq_right (fun p => hne p.2.symm)
  · intro hnot; exact (hnot (mem_range.mpr hlt)).elim

theorem class_le_scalar3 {q c : ℕ} (hm : Good q) (hc : c < size q) (k i : ℕ) :
    (CP3 q k c).coeff i ≤ (SP3 q k).coeff i := by
  unfold CP3 SP3 PackedPower.scalar tuplePoly3
  rw [finsetSum_coeff, finsetSum_coeff]
  apply sum_le_sum; intro t _
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem scalar_add3 (q a b : ℕ) : SP3 q (a + b) = SP3 q a * SP3 q b := by
  unfold SP3 PackedPower.scalar
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom HistTile.bound) a b)
    (fun t : Tuple HistTile.bound (a + b) => (X ^ index (bin3 q) t : ℕ[X])),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change X ^ index (bin3 q) (Fin.append u v) = _
  simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right, pow_add]

private theorem atom_total3 (B : ℕ) (b : ℕ → ℕ) : (PackedPower.scalar B b 1).eval 1 ≤ B + 1 := by
  unfold PackedPower.scalar
  rw [eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_fun, Fintype.card_fin, pow_one]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

theorem base_total3 (q : ℕ) : (SP3 q 1).eval 1 ≤ HistTile.bound + 1 := atom_total3 _ _

theorem byte_fit3 {q c : ℕ} (hm : Good q) (hc : c < size q) (i : ℕ) :
    (CP3 q 1 c).coeff i < 2 ^ 8 := by
  have h := fits_bytes3 (q := q) (j := baseBin q + i) hm (by omega) (res q c) (res_lt hm)
  have e := fine_coeff3 (k := 1) hm hc i
  simp only [one_mul] at e
  exact e ▸ h

theorem sp3_rate_eq {q1 q2 : ℕ} (hr : rate q1 = rate q2) (hb : baseBin q1 = baseBin q2) (k : ℕ) :
    SP3 q1 k = SP3 q2 k := by
  unfold SP3 bin3; rw [hr, hb]

end PrimeAP.PackedPower3

namespace PrimeAP.ScalarLayers3
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers PrimePowerAP.ClassProduct
open PrimeAP.Group3 PrimeAP.HistBank3 PrimeAP.PackedPower3

theorem span3_le {q a b : ℕ} (h : a ≤ b) : span q b ≤ span q a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

def nextValue3 (q k first prev : ℕ) :=
  let n := span q (k + 1)
  mulLow (32 * n) (trim 64 n prev) (trim 64 n first)

private theorem nextValue3_eq (q k first prev : ℕ) :
    nextValue3 q k first prev = trim 64 (span q (k + 1))
      (trim 64 (span q (k + 1)) prev * trim 64 (span q (k + 1)) first) := by
  let n := span q (k + 1)
  change mulLow (32 * n) (trim 64 n prev) (trim 64 n first) = trim 64 n (trim 64 n prev * trim 64 n first)
  rw [mulLow_eq, trim_eq 64 n (trim 64 n prev * trim 64 n first), ← pow_mul, show 2 * (32 * n) = 64 * n by ring]

private theorem width3_le {q : ℕ} (hm : Good q) : width q ≤ 26 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def checkScalarLoop (q s1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | k, r + 1, sk =>
    force (nextValue3 q k s1 sk) fun snext =>
    fitsTest (width q) (span q (k + 1)) snext && checkScalarLoop q s1 (k + 1) r snext

def checkScalarFits (q baseScalar : ℕ) : Bool :=
  force (trim 64 (span q 1) baseScalar) fun s1 =>
  fitsTest (width q) (span q 1) s1 && checkScalarLoop q s1 1 6 s1

private theorem step_exact_fits {q k : ℕ} (hm : Good q) (s1 sk : ℕ)
    (he1 : Exact 64 (span q 1) (SP3 q 1) s1)
    (hek : Exact 64 (span q k) (SP3 q k) sk)
    (hfk : Fits (width q) (span q k) (SP3 q k).coeff)
    (hok : fitsTest (width q) (span q (k + 1)) (nextValue3 q k s1 sk) = true) :
    Exact 64 (span q (k + 1)) (SP3 q (k + 1)) (nextValue3 q k s1 sk) ∧
    Fits (width q) (span q (k + 1)) (SP3 q (k + 1)).coeff := by
  let n := span q (k + 1)
  have hp := smaller hek (span3_le (Nat.le_succ k))
  have hb := smaller he1 (span3_le (Nat.succ_le_succ (Nat.zero_le k)))
  have exactV : Exact 64 n (SP3 q (k + 1)) (nextValue3 q k s1 sk) := by
    rw [nextValue3_eq, trim_eq]
    change Nat.mod _ _ = Nat.mod _ _
    rw [scalar_add3 q k 1, eval_mul]
    exact hp.mul hb
  have wide : Fits 64 n (SP3 q (k + 1)).coeff := by
    intro i hi
    rw [scalar_add3 q k 1]
    have h := product_coeff_le (SP3 q k) (SP3 q 1) (hi.trans_le (span3_le (Nat.le_succ k)))
      (fun j hj => (hfk j hj).le)
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (width3_le hm))
      (base_total3 q))).trans_lt (by norm_num [HistTile.bound])
  rw [exact_pack exactV wide] at hok
  exact ⟨exactV, of_fits ((width3_le hm).trans (by decide)) _ wide hok⟩

private theorem loop_sound {q : ℕ} (hm : Good q) (s1 : ℕ)
    (he1 : Exact 64 (span q 1) (SP3 q 1) s1) :
    ∀ r k : ℕ, ∀ sk : ℕ,
      Exact 64 (span q k) (SP3 q k) sk →
      Fits (width q) (span q k) (SP3 q k).coeff →
      checkScalarLoop q s1 k r sk = true →
      ∀ j, k ≤ j → j ≤ k + r → Fits (width q) (span q j) (SP3 q j).coeff := by
  intro r
  induction r with
  | zero =>
    intro k sk _ hfk _ j hlo hhi
    have : j = k := by omega
    subst j; exact hfk
  | succ r ih =>
    intro k sk hek hfk hok j hlo hhi
    simp only [checkScalarLoop, force_eq, Bool.and_eq_true_iff] at hok
    obtain ⟨henext, hfnext⟩ := step_exact_fits hm s1 sk he1 hek hfk hok.1
    by_cases hj : j = k
    · subst j; exact hfk
    · exact ih (k + 1) _ henext hfnext hok.2 j (by omega) (by omega)

theorem fits_of_checkScalarFits {q : ℕ} (hm : Good q) (baseScalar : ℕ)
    (hbase : baseScalar = (SP3 q 1).eval (2 ^ 64))
    (hok : checkScalarFits q baseScalar = true) :
    ∀ m : Fin 7, Fits (width q) (span q (m.val + 1)) (SP3 q (m.val + 1)).coeff := by
  simp only [checkScalarFits, force_eq, Bool.and_eq_true_iff] at hok
  let s1 := trim 64 (span q 1) baseScalar
  have he1 : Exact 64 (span q 1) (SP3 q 1) s1 := by dsimp only [s1]; rw [hbase, trim_eq]; rfl
  have wide1 : Fits 64 (span q 1) (SP3 q 1).coeff := by
    intro i _
    have part := single_le_sum (fun j _ => Nat.zero_le ((SP3 q 1).coeff j)) (mem_range.mpr (Nat.lt_succ_self i))
    exact ((part.trans (sum_coeff_le _ _)).trans (base_total3 q)).trans_lt (by norm_num [HistTile.bound])
  have hf1 : Fits (width q) (span q 1) (SP3 q 1).coeff :=
    of_fits ((width3_le hm).trans (by decide)) _ wide1 (exact_pack he1 wide1 ▸ hok.1)
  have hall := loop_sound hm s1 he1 6 1 s1 he1 hf1 hok.2
  intro m
  exact hall (m.val + 1) (by omega) (by omega)

abbrev ScalarFits3 (q : ℕ) : Prop :=
  ∀ m : Fin 7, Fits (width q) (span q (m.val + 1)) (SP3 q (m.val + 1)).coeff

theorem scalarFits_transfer {q1 q2 : ℕ} (hr : rate q1 = rate q2) (hb : baseBin q1 = baseBin q2)
    (hw : width q1 = width q2) (hspan : ∀ m : Fin 7, span q2 (m.val + 1) ≤ span q1 (m.val + 1))
    (h : ScalarFits3 q1) : ScalarFits3 q2 := by
  intro m i hi
  rw [← hw, ← sp3_rate_eq hr hb]
  exact h m i (hi.trans_le (hspan m))

def chunkSlots : ℕ := 4194304

def chunkEvalOf (cs : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (chunkEvalOf cs xs <<< (64 * cs))

abbrev ChunkBoundedOf (cs : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x < 2 ^ (64 * cs)

private theorem trim_eq_mod (w n x : ℕ) : trim w n x = x % ((2 ^ w) ^ n) := trim_eq w n x

private theorem modEq_mul_mod {a b m c : ℕ} (h : a ≡ b [MOD m]) :
    a * c ≡ b * c [MOD m * c] := by
  change (a * c) % (m * c) = (b * c) % (m * c)
  rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
  exact congrArg (· * c) h

private theorem mod_mul_split {x y B M : ℕ} (hx : x < B) :
    (x + y * B) % (B * M) = x + (y % M) * B := by
  cases M with
  | zero => simp
  | succ M =>
    have hM : 0 < M + 1 := Nat.succ_pos M
    have hdiv := Nat.div_add_mod y (M + 1)
    have hlt : y % (M + 1) < M + 1 := Nat.mod_lt y hM
    have hsmall : x + (y % (M + 1)) * B < B * (M + 1) := by
      have h1 : (y % (M + 1)) * B ≤ M * B := Nat.mul_le_mul_right B (by omega)
      have h2 : B + M * B = B * (M + 1) := by ring
      omega
    have hrew : x + y * B = (x + (y % (M + 1)) * B) + B * (M + 1) * (y / (M + 1)) := by
      calc
        x + y * B = x + ((M + 1) * (y / (M + 1)) + y % (M + 1)) * B := by rw [hdiv]
        _ = (x + (y % (M + 1)) * B) + B * (M + 1) * (y / (M + 1)) := by ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

def chunkTrimOf (cs : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, n =>
    if n = 0 then []
    else if Nat.ble cs n then
      IntegerMachine.force (trim 64 cs x) fun x' =>
      x' :: chunkTrimOf cs xs (n - cs)
    else
      [trim 64 n x]

theorem chunkTrimOf_spec (cs : ℕ) (xs : List ℕ) (n : ℕ) :
    ChunkBoundedOf cs (chunkTrimOf cs xs n) ∧
    (ChunkBoundedOf cs xs → chunkEvalOf cs (chunkTrimOf cs xs n) = chunkEvalOf cs xs % ((2 ^ 64) ^ n)) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨by simp [chunkTrimOf, ChunkBoundedOf], fun _ => by simp [chunkTrimOf, chunkEvalOf]⟩
  | cons x xs ih =>
    unfold chunkTrimOf
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true]
      exact ⟨by simp [ChunkBoundedOf], fun _ => by simp [chunkEvalOf, Nat.mod_one]⟩
    · rw [ite_eq_right hn0]
      by_cases hle : Nat.ble cs n = true
      · simp only [hle, ite_true, IntegerMachine.force_eq]
        have hsn : cs ≤ n := Nat.ble_eq.mp hle
        have hih := ih (n - cs)
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · rw [trim_eq_mod, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact hih.1 z hmem
        · intro hbd
          have hx : x < 2 ^ (64 * cs) := hbd x List.mem_cons_self
          have hxs : ChunkBoundedOf cs xs := fun z hz => hbd z (List.mem_cons_of_mem x hz)
          have htx : trim 64 cs x = x := by
            rw [trim_eq_mod, ← pow_mul]; exact Nat.mod_eq_of_lt hx
          have hpow : (2 ^ 64) ^ n = 2 ^ (64 * cs) * (2 ^ 64) ^ (n - cs) := by
            rw [pow_mul, ← pow_add, Nat.add_sub_of_le hsn]
          simp only [chunkEvalOf, Nat.shiftLeft_eq, htx, hih.2 hxs, hpow]
          exact (mod_mul_split hx).symm
      · simp only [hle, Bool.false_eq_true, ite_false]
        have hlt : n < cs := by
          by_contra! hge; exact hle (Nat.ble_eq.mpr hge)
        constructor
        · intro z hz
          rcases List.mem_singleton.mp hz with rfl
          rw [trim_eq_mod]
          exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).trans_le
            (by rw [pow_mul]; exact Nat.pow_le_pow_right (by decide) hlt.le)
        · intro _
          simp only [chunkEvalOf, Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero, trim_eq_mod]
          have hdvd : (2 ^ 64) ^ n ∣ 2 ^ (64 * cs) := by
            rw [pow_mul]; exact pow_dvd_pow _ hlt.le
          obtain ⟨k, hk⟩ := hdvd
          rw [hk, ← Nat.mul_assoc, Nat.mul_comm (chunkEvalOf cs xs), Nat.mul_assoc, Nat.add_mul_mod_self_left]

def chunkAddCarryOf (cs : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, [], carry =>
    if carry == 0 then []
    else
      IntegerMachine.force (trim 64 cs carry) fun lo =>
      IntegerMachine.force (carry >>> (64 * cs)) fun hi =>
      lo :: chunkAddCarryOf cs k [] hi
  | k + 1, x :: xs, carry =>
    if carry == 0 then x :: chunkAddCarryOf cs k xs 0
    else
      IntegerMachine.force (x + carry) fun s =>
      IntegerMachine.force (trim 64 cs s) fun lo =>
      IntegerMachine.force (s >>> (64 * cs)) fun hi =>
      lo :: chunkAddCarryOf cs k xs hi

private theorem chunk_div_mod_split (cs v : ℕ) :
    trim 64 cs v + (v >>> (64 * cs)) * 2 ^ (64 * cs) = v := by
  rw [trim_eq_mod, ← pow_mul, Nat.shiftRight_eq_div_pow, Nat.mul_comm (v / _), Nat.add_comm]
  exact Nat.div_add_mod v (2 ^ (64 * cs))

private theorem chunkAddCarryOf_spec (cs k : ℕ) :
    ∀ (xs : List ℕ) (carry : ℕ), ChunkBoundedOf cs xs →
      ChunkBoundedOf cs (chunkAddCarryOf cs k xs carry) ∧
      chunkEvalOf cs (chunkAddCarryOf cs k xs carry) ≡ chunkEvalOf cs xs + carry [MOD (2 ^ (64 * cs)) ^ k] := by
  induction k with
  | zero =>
    intro xs carry _
    refine ⟨by simp [chunkAddCarryOf, ChunkBoundedOf], ?_⟩
    rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    intro xs carry hbd
    cases xs with
    | nil =>
      unfold chunkAddCarryOf
      by_cases hc : carry = 0
      · subst hc
        simp only [beq_self_eq_true, ite_true]
        exact ⟨by simp [ChunkBoundedOf], by simp [chunkEvalOf, Nat.ModEq]⟩
      · have hbeq : (carry == 0) = false := beq_eq_false_iff_ne.mpr hc
        simp only [hbeq, Bool.false_eq_true, ite_false, IntegerMachine.force_eq]
        have hih := ih [] (carry >>> (64 * cs)) (by simp [ChunkBoundedOf])
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hm
          · rw [trim_eq_mod, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact hih.1 z hm
        · simp only [chunkEvalOf, Nat.zero_add, Nat.shiftLeft_eq] at hih ⊢
          have hmul : chunkEvalOf cs (chunkAddCarryOf cs k [] (carry >>> (64 * cs))) * 2 ^ (64 * cs) ≡
              (carry >>> (64 * cs)) * 2 ^ (64 * cs) [MOD (2 ^ (64 * cs)) ^ (k + 1)] := by
            rw [pow_succ]; exact modEq_mul_mod hih.2
          have hsplit := chunk_div_mod_split cs carry
          simpa only [hsplit] using hmul.add_left (trim 64 cs carry)
    | cons x xs =>
      unfold chunkAddCarryOf
      have hx : x < 2 ^ (64 * cs) := hbd x List.mem_cons_self
      have hxs : ChunkBoundedOf cs xs := fun z hz => hbd z (List.mem_cons_of_mem x hz)
      by_cases hc : carry = 0
      · subst hc
        simp only [beq_self_eq_true, ite_true]
        have hih := ih xs 0 hxs
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hm
          · exact hx
          · exact hih.1 z hm
        · simp only [chunkEvalOf, Nat.add_zero, Nat.shiftLeft_eq] at hih ⊢
          rw [pow_succ]; exact (modEq_mul_mod hih.2).add_left x
      · have hbeq : (carry == 0) = false := beq_eq_false_iff_ne.mpr hc
        simp only [hbeq, Bool.false_eq_true, ite_false, IntegerMachine.force_eq]
        have hih := ih xs ((x + carry) >>> (64 * cs)) hxs
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hm
          · rw [trim_eq_mod, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact hih.1 z hm
        · simp only [chunkEvalOf, Nat.shiftLeft_eq] at hih ⊢
          have hmul : chunkEvalOf cs (chunkAddCarryOf cs k xs ((x + carry) >>> (64 * cs))) * 2 ^ (64 * cs) ≡
              (chunkEvalOf cs xs + ((x + carry) >>> (64 * cs))) * 2 ^ (64 * cs) [MOD (2 ^ (64 * cs)) ^ (k + 1)] := by
            rw [pow_succ]; exact modEq_mul_mod hih.2
          have hsplit := chunk_div_mod_split cs (x + carry)
          have hrhs : trim 64 cs (x + carry) +
              (chunkEvalOf cs xs + ((x + carry) >>> (64 * cs))) * 2 ^ (64 * cs) =
              x + chunkEvalOf cs xs * 2 ^ (64 * cs) + carry := by
            rw [Nat.add_mul]; omega
          simpa only [hrhs] using hmul.add_left (trim 64 cs (x + carry))

def chunkMulRowOf (cs a : ℕ) : ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | k + 1, [], acc, carry => chunkAddCarryOf cs (k + 1) acc carry
  | k + 1, y :: ys, acc, carry =>
    let cur := match acc with | [] => 0 | h :: _ => h
    let rest := match acc with | [] => [] | _ :: t => t
    IntegerMachine.force (cur + carry + a * y) fun s =>
    IntegerMachine.force (trim 64 cs s) fun lo =>
    IntegerMachine.force (s >>> (64 * cs)) fun hi =>
    lo :: chunkMulRowOf cs a k ys rest hi

private theorem chunkMulRowOf_spec (cs a k : ℕ) :
    ∀ (ys acc : List ℕ) (carry : ℕ), ChunkBoundedOf cs acc →
      ChunkBoundedOf cs (chunkMulRowOf cs a k ys acc carry) ∧
      chunkEvalOf cs (chunkMulRowOf cs a k ys acc carry) ≡ a * chunkEvalOf cs ys + chunkEvalOf cs acc + carry [MOD (2 ^ (64 * cs)) ^ k] := by
  induction k with
  | zero =>
    intro ys acc carry _
    refine ⟨by simp [chunkMulRowOf, ChunkBoundedOf], ?_⟩
    rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    intro ys acc carry hbd
    cases ys with
    | nil =>
      simpa only [chunkMulRowOf, chunkEvalOf, Nat.mul_zero, Nat.zero_add] using chunkAddCarryOf_spec cs (k + 1) acc carry hbd
    | cons y ys =>
      unfold chunkMulRowOf
      dsimp only
      simp only [IntegerMachine.force_eq]
      let cur := match acc with | [] => 0 | h :: _ => h
      let rest := match acc with | [] => [] | _ :: t => t
      have hrest : ChunkBoundedOf cs rest := by
        cases acc with
        | nil => simp [rest, ChunkBoundedOf]
        | cons h t => exact fun z hz => hbd z (List.mem_cons_of_mem h hz)
      have hacc : chunkEvalOf cs acc = cur + chunkEvalOf cs rest * 2 ^ (64 * cs) := by
        cases acc with
        | nil => simp [cur, rest, chunkEvalOf]
        | cons h t => simp [cur, rest, chunkEvalOf, Nat.shiftLeft_eq]
      let s := cur + carry + a * y
      have hih := ih ys rest (s >>> (64 * cs)) hrest
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · rw [trim_eq_mod, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact hih.1 z hm
      · simp only [chunkEvalOf, Nat.shiftLeft_eq] at hih ⊢
        have hmul : chunkEvalOf cs (chunkMulRowOf cs a k ys rest (s >>> (64 * cs))) * 2 ^ (64 * cs) ≡
            (a * chunkEvalOf cs ys + chunkEvalOf cs rest + (s >>> (64 * cs))) * 2 ^ (64 * cs) [MOD (2 ^ (64 * cs)) ^ (k + 1)] := by
          rw [pow_succ]; exact modEq_mul_mod hih.2
        have hsplit := chunk_div_mod_split cs s
        have hrhs : trim 64 cs s +
            (a * chunkEvalOf cs ys + chunkEvalOf cs rest + (s >>> (64 * cs))) * 2 ^ (64 * cs) =
            a * (y + chunkEvalOf cs ys * 2 ^ (64 * cs)) + chunkEvalOf cs acc + carry := by
          rw [hacc]
          have h1 : trim 64 cs s + (a * chunkEvalOf cs ys + chunkEvalOf cs rest + (s >>> (64 * cs))) * 2 ^ (64 * cs) =
              (trim 64 cs s + (s >>> (64 * cs)) * 2 ^ (64 * cs)) +
              (a * chunkEvalOf cs ys + chunkEvalOf cs rest) * 2 ^ (64 * cs) := by ring
          rw [h1, hsplit]; dsimp only [s]; ring
        simpa only [hrhs] using hmul.add_left (trim 64 cs s)

def chunkMulAuxOf (cs : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _, [], _ => []
  | k + 1, x :: xs, ys =>
    if x == 0 then
      0 :: chunkMulAuxOf cs k xs ys
    else
      let rest := chunkMulAuxOf cs k xs ys
      chunkMulRowOf cs x (k + 1) ys (0 :: rest) 0

private theorem chunkMulAuxOf_spec (cs k : ℕ) :
    ∀ (xs ys : List ℕ),
      ChunkBoundedOf cs (chunkMulAuxOf cs k xs ys) ∧
      chunkEvalOf cs (chunkMulAuxOf cs k xs ys) ≡ chunkEvalOf cs xs * chunkEvalOf cs ys [MOD (2 ^ (64 * cs)) ^ k] := by
  induction k with
  | zero =>
    intro xs ys
    refine ⟨by simp [chunkMulAuxOf, ChunkBoundedOf], ?_⟩
    rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    intro xs ys
    cases xs with
    | nil =>
      exact ⟨by simp [chunkMulAuxOf, ChunkBoundedOf], by simp [chunkMulAuxOf, chunkEvalOf, Nat.ModEq]⟩
    | cons x xs =>
      unfold chunkMulAuxOf
      have hih := ih xs ys
      have h0rest : ChunkBoundedOf cs (0 :: chunkMulAuxOf cs k xs ys) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact Nat.two_pow_pos _
        · exact hih.1 z hm
      have hrest_eq : chunkEvalOf cs (0 :: chunkMulAuxOf cs k xs ys) ≡
          chunkEvalOf cs xs * 2 ^ (64 * cs) * chunkEvalOf cs ys [MOD (2 ^ (64 * cs)) ^ (k + 1)] := by
        simp only [chunkEvalOf, Nat.zero_add, Nat.shiftLeft_eq]
        rw [pow_succ, show chunkEvalOf cs xs * 2 ^ (64 * cs) * chunkEvalOf cs ys = chunkEvalOf cs xs * chunkEvalOf cs ys * 2 ^ (64 * cs) by ring]
        exact modEq_mul_mod hih.2
      by_cases hx : x = 0
      · subst hx
        simp only [beq_self_eq_true, ite_true]
        refine ⟨h0rest, ?_⟩
        simpa only [chunkEvalOf, Nat.zero_add, Nat.shiftLeft_eq] using hrest_eq
      · have hbeq : (x == 0) = false := beq_eq_false_iff_ne.mpr hx
        simp only [hbeq, Bool.false_eq_true, ite_false]
        have hrow := chunkMulRowOf_spec cs x (k + 1) ys (0 :: chunkMulAuxOf cs k xs ys) 0 h0rest
        refine ⟨hrow.1, ?_⟩
        have hstep : x * chunkEvalOf cs ys + chunkEvalOf cs (0 :: chunkMulAuxOf cs k xs ys) + 0 ≡
            x * chunkEvalOf cs ys + chunkEvalOf cs xs * 2 ^ (64 * cs) * chunkEvalOf cs ys [MOD (2 ^ (64 * cs)) ^ (k + 1)] := by
          simpa only [Nat.add_zero] using hrest_eq.add_left (x * chunkEvalOf cs ys)
        have hrhs : x * chunkEvalOf cs ys + chunkEvalOf cs xs * 2 ^ (64 * cs) * chunkEvalOf cs ys =
            (x + chunkEvalOf cs xs * 2 ^ (64 * cs)) * chunkEvalOf cs ys := by ring
        simp only [chunkEvalOf, Nat.shiftLeft_eq]
        exact hrow.2.trans (hrhs ▸ hstep)

def chunkMulOf (cs n : ℕ) (xs ys : List ℕ) : List ℕ :=
  chunkTrimOf cs (chunkMulAuxOf cs ((n + cs - 1) / cs) xs ys) n

theorem chunkMulOf_spec {cs : ℕ} (hcs : 0 < cs) (n : ℕ) (xs ys : List ℕ) :
    ChunkBoundedOf cs (chunkMulOf cs n xs ys) ∧
    chunkEvalOf cs (chunkMulOf cs n xs ys) = (chunkEvalOf cs xs * chunkEvalOf cs ys) % ((2 ^ 64) ^ n) := by
  let k := (n + cs - 1) / cs
  have haux := chunkMulAuxOf_spec cs k xs ys
  have htr := chunkTrimOf_spec cs (chunkMulAuxOf cs k xs ys) n
  refine ⟨htr.1, ?_⟩
  rw [chunkMulOf, htr.2 haux.1]
  have hnk : n ≤ cs * k := by
    have hdiv := Nat.div_add_mod (n + cs - 1) cs
    have hlt := Nat.mod_lt (n + cs - 1) hcs
    dsimp only [k]; omega
  have hdvd : (2 ^ 64) ^ n ∣ (2 ^ (64 * cs)) ^ k := by
    rw [pow_mul 2 64 cs, ← pow_mul (2 ^ 64) cs k]
    exact pow_dvd_pow (2 ^ 64) hnk
  exact haux.2.of_dvd hdvd

def chunkFitsOf (cs w : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, n =>
    if n = 0 then true
    else if Nat.ble cs n then
      fitsTest w cs x && chunkFitsOf cs w xs (n - cs)
    else
      fitsTest w n x

theorem chunkFitsOf_sound (cs : ℕ) {w : ℕ} (hw : w ≤ 64) :
    ∀ (xs : List ℕ) (n : ℕ) (f : ℕ → ℕ),
      ChunkBoundedOf cs xs → chunkEvalOf cs xs = packed 64 n f → Fits 64 n f →
      chunkFitsOf cs w xs n = true → Fits w n f := by
  intro xs
  induction xs with
  | nil =>
    intro n f _ heq hfit _ i hi
    simp only [chunkEvalOf] at heq
    have hfi : f i = 0 := by
      have h0 : word (2 ^ 64) n f = 0 := heq.symm
      have hle := lane_word 64 n f hfit hi
      rw [h0] at hle
      simp [lane] at hle
      exact hle.symm
    rw [hfi]; exact Nat.two_pow_pos _
  | cons x xs ih =>
    intro n f hbd heq hfit hok
    have hx : x < 2 ^ (64 * cs) := hbd x List.mem_cons_self
    have hxs : ChunkBoundedOf cs xs := fun z hz => hbd z (List.mem_cons_of_mem x hz)
    unfold chunkFitsOf at hok
    by_cases hn0 : n = 0
    · intro i hi; omega
    · rw [ite_eq_right hn0] at hok
      by_cases hle : Nat.ble cs n = true
      · simp only [hle, ite_true, Bool.and_eq_true] at hok
        have hsn : cs ≤ n := Nat.ble_eq.mp hle
        have hsp : packed 64 n f = packed 64 cs f +
            packed 64 (n - cs) (fun i => f (cs + i)) * 2 ^ (64 * cs) := by
          have h1 := Packing.split (2 ^ 64) cs (n - cs) f
          rw [Nat.add_sub_of_le hsn, ← pow_mul, Nat.mul_comm (2 ^ (64 * cs))] at h1
          exact h1
        have hp1 : packed 64 cs f < 2 ^ (64 * cs) := by
          rw [pow_mul]; exact word_bound (2 ^ 64) cs f (by decide) (fun i hi => hfit i (by omega))
        simp only [chunkEvalOf, Nat.shiftLeft_eq] at heq
        rw [hsp] at heq
        have hBpos : 0 < 2 ^ (64 * cs) := Nat.two_pow_pos _
        have hxeq : x = packed 64 cs f := by
          have h1 := congrArg (fun v => v % (2 ^ (64 * cs))) heq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hp1] at h1
          exact h1
        have hxseq : chunkEvalOf cs xs = packed 64 (n - cs) (fun i => f (cs + i)) := by
          have h1 := congrArg (fun v => v / (2 ^ (64 * cs))) heq
          rw [Nat.add_mul_div_right _ _ hBpos, Nat.add_mul_div_right _ _ hBpos,
            Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hp1, Nat.zero_add, Nat.zero_add] at h1
          exact h1
        have hf1 : Fits w cs f :=
          of_fits hw f (fun i hi => hfit i (by omega)) (hxeq ▸ hok.1)
        have hf2 : Fits w (n - cs) (fun i => f (cs + i)) :=
          ih (n - cs) (fun i => f (cs + i)) hxs hxseq (fun i hi => hfit (cs + i) (by omega)) hok.2
        intro i hi
        by_cases hic : i < cs
        · exact hf1 i hic
        · have hsub : i - cs < n - cs := by omega
          simpa only [Nat.add_sub_of_le (show cs ≤ i by omega)] using hf2 (i - cs) hsub
      · simp only [hle] at hok
        have hlt : n < cs := by
          by_contra! hge; exact hle (Nat.ble_eq.mpr hge)
        have hpn : packed 64 n f < 2 ^ (64 * cs) := by
          have h1 := word_bound (2 ^ 64) n f (by decide) hfit
          exact h1.trans_le (by rw [pow_mul]; exact Nat.pow_le_pow_right (by decide) hlt.le)
        simp only [chunkEvalOf, Nat.shiftLeft_eq] at heq
        have hxeq : x = packed 64 n f := by
          have h1 := congrArg (fun v => v % (2 ^ (64 * cs))) heq
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hpn] at h1
          exact h1
        exact of_fits hw f hfit (hxeq ▸ hok)

def nextChunks3Of (cs q k : ℕ) (first prev : List ℕ) : List ℕ :=
  let n := span q (k + 1)
  chunkMulOf cs n (chunkTrimOf cs first n) (chunkTrimOf cs prev n)

def checkScalarLoopChunksOf (cs q : ℕ) (s1 : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | k, r + 1, sk =>
    let snext := nextChunks3Of cs q k s1 sk
    chunkFitsOf cs (width q) snext (span q (k + 1)) && checkScalarLoopChunksOf cs q s1 (k + 1) r snext

def checkScalarFitsChunksOf (cs q : ℕ) (baseChunks : List ℕ) : Bool :=
  let s1 := chunkTrimOf cs baseChunks (span q 1)
  chunkFitsOf cs (width q) s1 (span q 1) && checkScalarLoopChunksOf cs q s1 1 6 s1

private theorem step_exact_fits_chunks {cs q k : ℕ} (hcs : 0 < cs) (hm : Good q) (s1 sk : List ℕ)
    (hb1 : ChunkBoundedOf cs s1) (hbk : ChunkBoundedOf cs sk)
    (he1 : Exact 64 (span q 1) (SP3 q 1) (chunkEvalOf cs s1))
    (hek : Exact 64 (span q k) (SP3 q k) (chunkEvalOf cs sk))
    (hfk : Fits (width q) (span q k) (SP3 q k).coeff)
    (hok : chunkFitsOf cs (width q) (nextChunks3Of cs q k s1 sk) (span q (k + 1)) = true) :
    ChunkBoundedOf cs (nextChunks3Of cs q k s1 sk) ∧
    Exact 64 (span q (k + 1)) (SP3 q (k + 1)) (chunkEvalOf cs (nextChunks3Of cs q k s1 sk)) ∧
    Fits (width q) (span q (k + 1)) (SP3 q (k + 1)).coeff := by
  let n := span q (k + 1)
  have hp := smaller hek (span3_le (Nat.le_succ k))
  have hb := smaller he1 (span3_le (Nat.succ_le_succ (Nat.zero_le k)))
  have hmul := chunkMulOf_spec hcs n (chunkTrimOf cs s1 n) (chunkTrimOf cs sk n)
  have ht1 := (chunkTrimOf_spec cs s1 n).2 hb1
  have htk := (chunkTrimOf_spec cs sk n).2 hbk
  have exactV : Exact 64 n (SP3 q (k + 1)) (chunkEvalOf cs (nextChunks3Of cs q k s1 sk)) := by
    unfold nextChunks3Of
    rw [hmul.2, ht1, htk]
    change Nat.mod _ _ = Nat.mod _ _
    rw [scalar_add3 q k 1, eval_mul]
    have hcomm : chunkEvalOf cs s1 % ((2 ^ 64) ^ n) * (chunkEvalOf cs sk % ((2 ^ 64) ^ n)) =
        chunkEvalOf cs sk % ((2 ^ 64) ^ n) * (chunkEvalOf cs s1 % ((2 ^ 64) ^ n)) := Nat.mul_comm _ _
    rw [hcomm]
    rw [trim_eq_mod] at hp hb
    exact hp.mul hb
  have wide : Fits 64 n (SP3 q (k + 1)).coeff := by
    intro i hi
    rw [scalar_add3 q k 1]
    have h := product_coeff_le (SP3 q k) (SP3 q 1) (hi.trans_le (span3_le (Nat.le_succ k)))
      (fun j hj => (hfk j hj).le)
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (width3_le hm))
      (base_total3 q))).trans_lt (by norm_num [HistTile.bound])
  have hpk := exact_pack exactV wide
  exact ⟨hmul.1, exactV, chunkFitsOf_sound cs ((width3_le hm).trans (by decide)) _ _ _ hmul.1 hpk wide hok⟩

private theorem loop_chunks_sound {cs q : ℕ} (hcs : 0 < cs) (hm : Good q) (s1 : List ℕ)
    (hb1 : ChunkBoundedOf cs s1) (he1 : Exact 64 (span q 1) (SP3 q 1) (chunkEvalOf cs s1)) :
    ∀ r k : ℕ, ∀ sk : List ℕ,
      ChunkBoundedOf cs sk →
      Exact 64 (span q k) (SP3 q k) (chunkEvalOf cs sk) →
      Fits (width q) (span q k) (SP3 q k).coeff →
      checkScalarLoopChunksOf cs q s1 k r sk = true →
      ∀ j, k ≤ j → j ≤ k + r → Fits (width q) (span q j) (SP3 q j).coeff := by
  intro r
  induction r with
  | zero =>
    intro k sk _ _ hfk _ j hlo hhi
    have : j = k := by omega
    subst j; exact hfk
  | succ r ih =>
    intro k sk hbk hek hfk hok j hlo hhi
    simp only [checkScalarLoopChunksOf, Bool.and_eq_true] at hok
    obtain ⟨hbnext, henext, hfnext⟩ := step_exact_fits_chunks hcs hm s1 sk hb1 hbk he1 hek hfk hok.1
    by_cases hj : j = k
    · subst j; exact hfk
    · exact ih (k + 1) _ hbnext henext hfnext hok.2 j (by omega) (by omega)

theorem fits_of_checkScalarFitsChunksOf {cs q : ℕ} (hcs : 0 < cs) (hm : Good q) (baseChunks : List ℕ)
    (hbd : ChunkBoundedOf cs baseChunks)
    (hbase : chunkEvalOf cs baseChunks = (SP3 q 1).eval (2 ^ 64))
    (hok : checkScalarFitsChunksOf cs q baseChunks = true) :
    ScalarFits3 q := by
  simp only [checkScalarFitsChunksOf, Bool.and_eq_true] at hok
  let s1 := chunkTrimOf cs baseChunks (span q 1)
  have htr := chunkTrimOf_spec cs baseChunks (span q 1)
  have hb1 : ChunkBoundedOf cs s1 := htr.1
  have he1 : Exact 64 (span q 1) (SP3 q 1) (chunkEvalOf cs s1) := by
    dsimp only [s1]; rw [htr.2 hbd, hbase]; rfl
  have wide1 : Fits 64 (span q 1) (SP3 q 1).coeff := by
    intro i _
    have part := single_le_sum (fun j _ => Nat.zero_le ((SP3 q 1).coeff j)) (mem_range.mpr (Nat.lt_succ_self i))
    exact ((part.trans (sum_coeff_le _ _)).trans (base_total3 q)).trans_lt (by norm_num [HistTile.bound])
  have hf1 : Fits (width q) (span q 1) (SP3 q 1).coeff :=
    chunkFitsOf_sound cs ((width3_le hm).trans (by decide)) s1 (span q 1) _ hb1 (exact_pack he1 wide1) wide1 hok.1
  have hall := loop_chunks_sound hcs hm s1 hb1 he1 6 1 s1 hb1 he1 hf1 hok.2
  intro m
  exact hall (m.val + 1) (by omega) (by omega)

abbrev chunkEval := chunkEvalOf chunkSlots
abbrev ChunkBounded := ChunkBoundedOf chunkSlots
abbrev checkScalarFitsChunks := checkScalarFitsChunksOf chunkSlots

theorem fits_of_checkScalarFitsChunks {q : ℕ} (hm : Good q) (baseChunks : List ℕ)
    (hbd : ChunkBounded baseChunks)
    (hbase : chunkEval baseChunks = (SP3 q 1).eval (2 ^ 64))
    (hok : checkScalarFitsChunks q baseChunks = true) :
    ScalarFits3 q :=
  fits_of_checkScalarFitsChunksOf (by decide : 0 < chunkSlots) hm baseChunks hbd hbase hok

end PrimeAP.ScalarLayers3

namespace PrimeAP.ClassProduct3
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ScalarLayers3

structure Rows3 (q k : ℕ) where
  data : ℕ → ℕ
  correct : ∀ c < size q, Exact (width q) (span q k) (CP3 q k c) (data c)

theorem first_exact3 {q c : ℕ} (hm : Good q) (first : Rows3 q 1) (hc : c < size q) :
    first.data c = (CP3 q 1 c).eval (2 ^ (width q)) := by
  have width8 : 8 ≤ width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have cap : baseLength q ≤ span q 1 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have bound : (CP3 q 1 c).eval (2 ^ (width q)) < (2 ^ (width q)) ^ (span q 1) := by
    rw [eval_of_vanish _ _ (span q 1) (fun i hi => base_vanish3 hm hc (cap.trans hi))]
    exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
      (byte_fit3 hm hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width8))
  exact (first.correct c hc).trans (Nat.mod_eq_of_lt bound)

theorem lanes3 {q k c : ℕ} (hm : Good q) (rows : Rows3 q k)
    (hfit : Fits (width q) (span q k) (SP3 q k).coeff)
    (hc : c < size q) : rows.data c = packed (width q) (span q k) (CP3 q k c).coeff :=
  exact_pack (rows.correct c hc) (fun i hi => (class_le_scalar3 hm hc k i).trans_lt (hfit i hi))

end PrimeAP.ClassProduct3

namespace PrimeAP.NodeMoments3
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.JointMoments
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.AtomTuples PrimePowerAP.ScalarLayers
open PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.ClassProduct3

abbrev rowCapOf (w : ℕ) : ℕ := 2 ^ 26 * ((2 ^ 26 + 2 ^ 26) * 2 ^ w)
abbrev rowCap3 : ℕ := rowCapOf 26

theorem lowMoment_eq3 {w n len : ℕ} (hw : 22 ≤ w) (up : w ≤ 26) (hn : n ≤ len) (short : len ≤ 2 ^ 26)
    (offset : ℕ) (f : ℕ → ℕ) (fit : Fits w len f) :
    lowMoment w n offset (packed w len f) = moment offset f n := by
  let m := (n + 3) / 4
  let g := fun i => if i < n then f i else 0
  have nm : n ≤ 4 * m := by dsimp [m]; omega
  have mcap : m ≤ 2 ^ 24 := by dsimp [m]; omega
  have gsmall (i : ℕ) : g i < 2 ^ w := by
    dsimp [g]; split_ifs with h
    · exact fit i (h.trans_le hn)
    · exact Nat.two_pow_pos _
  have pad : packed w (4 * m) g = packed w n f := padded w n _ f nm
  have hM : 2 ^ 88 ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW : 2 ^ w ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) up
  have readr {r : ℕ} (hr : r < 4) : stats (4 * w) (stripe w m r (packed w (4 * m) g)) =
      (total (fun i => g (4 * i + r)) m, total (fun i => i * g (4 * i + r)) m) := by
    rw [stripe_eq (by omega) hr _ (fun i _ => gsmall i)]
    apply stats_eq
    · have le := total_cap (n := m) (L := 2 ^ 26) (fun i _ => (gsmall (4 * i + r)).le.trans hW)
      have cap := le.trans (Nat.mul_le_mul_right _ mcap)
      omega
    · have le := total_cap (n := m) (L := 2 ^ 24 * 2 ^ 26)
        (fun i hi => Nat.mul_le_mul (hi.le.trans mcap) ((gsmall (4 * i + r)).le.trans hW))
      have cap := le.trans (Nat.mul_le_mul_right _ mcap)
      omega
  unfold lowMoment
  rw [cut_zero f fit hn, ← pad]
  change (∑ r ∈ range 4, _) = _
  calc
    _ = ∑ r ∈ range 4, ∑ j ∈ range m, (offset + (4 * j + r)) * g (4 * j + r) := by
      apply sum_congr rfl; intro r hr
      rw [readr (mem_range.mp hr)]
      simp only [total, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro j _; ring
    _ = ∑ i ∈ range (4 * m), (offset + i) * g i := by rw [regroup 4 m, Finset.sum_comm]
    _ = moment offset f n := by
      obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le nm
      rw [ed, sum_range_add]
      have zero : (∑ i ∈ range d, (offset + (n + i)) * g (n + i)) = 0 :=
        sum_eq_zero fun i _ => by simp [g]
      rw [zero, add_zero]
      exact sum_congr rfl fun i hi => by simp only [g, mem_range.mp hi, ite_true]

theorem hits_eq3 {w n len : ℕ} (hw : 22 ≤ w) (up : w ≤ 26) (hn : n ≤ len) (short : len ≤ 2 ^ 26)
    (f : ℕ → ℕ) (fit : Fits w len f) :
    hits w ((n + 3) / 4) (trim w n (packed w len f)) 4 = ∑ i ∈ range n, f i := by
  have a := lowMoment_eq3 hw up hn short 0 f fit
  have b := lowMoment_eq3 hw up hn short 1 f fit
  rw [low_eq] at a b
  simp only [zero_mul, zero_add, moment] at a
  simp only [one_mul, moment, add_mul, sum_add_distrib] at b
  omega

theorem moment_bound3_w {w len offset n : ℕ} (f : ℕ → ℕ) (fit : Fits w len f)
    (ol : offset ≤ 2 ^ 26) (nl : n ≤ len) (cap : len ≤ 2 ^ 26) : moment offset f n ≤ rowCapOf w := by
  have val (i : ℕ) (hi : i < n) : (offset + i) * f i ≤ (2 ^ 26 + 2 ^ 26) * 2 ^ w :=
    Nat.mul_le_mul (Nat.add_le_add ol (hi.le.trans (nl.trans cap)))
      (fit i (hi.trans_le nl)).le
  exact (total_cap val).trans (Nat.mul_le_mul_right _ (nl.trans cap))

theorem moment_bound3 {w len offset n : ℕ} (f : ℕ → ℕ) (wf : w ≤ 26) (fit : Fits w len f)
    (ol : offset ≤ 2 ^ 26) (nl : n ≤ len) (cap : len ≤ 2 ^ 26) : moment offset f n ≤ rowCap3 := by
  exact (moment_bound3_w f fit ol nl cap).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) wf)))

private theorem delta_eq3 {w d n len start offset : ℕ} (fw : 22 ≤ w) (wf : w ≤ 26)
    (lim : start + 4 * n ≤ len) (size : n ≤ 2 ^ d) (f : ℕ → ℕ) (fit : Fits w len f) :
    deltaWord w d n start offset (packed w len f) = packed (4 * w) n (inc start offset f) := by
  let tail := fun i => f (start + i)
  have htail : Fits w (4 * n) tail := fun i hi => fit _ (by omega)
  have sliceR (r : ℕ) (hr : r < 4) :
      stripe w n r (cut w (4 * n) start (packed w len f)) =
        packed (4 * w) n (fun j => f (start + (4 * j + r))) := by
    rw [cut_eq f fit lim]; exact stripe_eq (by omega) hr tail htail
  let get := fun r => stripe w n r (cut w (4 * n) start (packed w len f))
  have cnt : (∑ r ∈ range 4, get r) = packed (4 * w) n (sum4 start f) := by
    rw [sum_congr rfl (fun i hi => sliceR i (mem_range.mp hi)), pack_sum]; rfl
  have loc : (∑ r ∈ range 4, r * get r) = packed (4 * w) n (offset4 start f) := by
    have h (i : ℕ) (hi : i ∈ range 4) : i * get i = packed (4 * w) n (fun j => i * f (start + (4 * j + i))) := by
      rw [show get i = _ from sliceR i (mem_range.mp hi), scale_pack]
    rw [sum_congr rfl h, pack_sum]; rfl
  have countfit : Fits (4 * w) n (sum4 start f) := by
    intro i hi
    have each (r : ℕ) (hr : r < 4) : f (start + (4 * i + r)) ≤ 2 ^ 26 :=
      (fit _ (by omega)).le.trans (Nat.pow_le_pow_right (by decide) wf)
    have h := total_cap (n := 4) each
    have large : 2 ^ 88 ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans_lt ((by decide : 4 * 2 ^ 26 < 2 ^ 88).trans_le large)
  change (offset + start) * (∑ r ∈ range 4, get r) +
    4 * MomentWords.fast d (4 * w) (∑ r ∈ range 4, get r) + (∑ r ∈ range 4, r * get r) = _
  rw [cnt, loc, fast_ok (by omega) size _ countfit, scale_pack, scale_pack, pack_add, pack_add]
  apply pack_congr; intro i _
  simp only [sum4, offset4, inc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro r _; ring

private theorem sum_inc3 (f : ℕ → ℕ) (s o j : ℕ) :
    moment o f s + total (inc s o f) j = moment o f (s + 4 * j) := by
  unfold moment total inc
  rw [sum_range_add, regroup 4 j]

theorem samples_eq3 {w d n len s o : ℕ} (fw : 22 ≤ w) (wf : w ≤ 26) (ol : o ≤ 2 ^ 26)
    (lim : s + 4 * n ≤ len) (cap : len ≤ 2 ^ 26) (size : n ≤ 2 ^ d)
    (f : ℕ → ℕ) (fit : Fits w len f) :
    sampleWord w d n s o (packed w len f) = packed (4 * w) (n + 1) (fun i => moment o f (s + 4 * i)) := by
  have low := lowMoment_eq3 fw wf (show s ≤ len by omega) cap o f fit
  have dword := delta_eq3 fw wf lim size f fit (offset := o)
  have bound := moment_bound3 f wf fit ol lim cap
  have totalBound : total (inc s o f) n < 2 ^ (4 * w) - 1 := by
    have h := sum_inc3 f s o n
    have large : 2 ^ 88 ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : rowCap3 < 2 ^ 88 - 1 := by decide
    omega
  rw [sampleWord, low, dword, prefix_eq (by omega) _ _ totalBound, constant_eq _ _ _ (by omega)]
  have shifted : packed (4 * w) n (cumulative (inc s o f)) <<< (4 * w) =
      packed (4 * w) (n + 1) (total (inc s o f)) := by
    rw [show n + 1 = 1 + n by omega]
    change _ = word (2 ^ (4 * w)) (1 + n) _
    rw [Packing.split]
    simp only [word, sum_range_one, total, range_zero, sum_empty, zero_mul, zero_add, pow_one,
      Nat.shiftLeft_eq, cumulative, Nat.add_comm 1, Nat.mul_comm (2 ^ (4 * w))]
  rw [shifted, pack_add]
  exact pack_congr _ _ fun i _ => sum_inc3 f s o i

def cut03 (q k : ℕ) (upper : Bool) := startBin q + 1 - (k * baseBin q + delta upper k)
def offset3 (q k : ℕ) (upper : Bool) := k * baseBin q + beta upper k

def momentWord3 {q k : ℕ} (rows : Rows3 q k) (c : ℕ) (upper : Bool) :=
  sampleWord (width q) (gridDepth q) (cellCount q) (cut03 q k upper) (offset3 q k upper) (rows.data c)

set_option maxHeartbeats 0 in
theorem dimensions3 {q k : ℕ} (hm : Good q) (hk : k ≤ 7) (upper : Bool) :
    22 ≤ width q ∧ width q ≤ 26 ∧ offset3 q k upper ≤ 2 ^ 26 ∧
    span q k ≤ 2 ^ 26 ∧ cut03 q k upper + 4 * cellCount q ≤ span q k ∧
    cellCount q ≤ 2 ^ (gridDepth q) ∧
    k * baseBin q + k ≤ startBin q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases upper <;> interval_cases k <;> decide +kernel

private theorem shifted_sum3 {q k c : ℕ} (hm : Good q) (hc : c < size q) (n d : ℕ)
    (h : k * baseBin q ≤ n) :
    (∑ i ∈ range n, (i + d) * count q HistTile.bound (logBin (rate q)) k (res q c) i) =
      moment (k * baseBin q + d) (CP3 q k c).coeff (n - k * baseBin q) := by
  let b := k * baseBin q
  have z : (∑ i ∈ range b, (i + d) * count q HistTile.bound (logBin (rate q)) k (res q c) i) = 0 :=
    sum_eq_zero fun i hi => by rw [fine_zero3 hm (mem_range.mp hi), mul_zero]
  conv_lhs => rw [show n = b + (n - b) by dsimp [b]; omega, sum_range_add, z, zero_add]
  apply sum_congr rfl; intro i _
  dsimp only [b]; rw [fine_coeff3 hm hc i]; ring

noncomputable def natRow3 (q k a j : ℕ) (upper : Bool) :=
  ∑ i ∈ range (j + 1 - delta upper k),
    (i + beta upper k) * count q HistTile.bound (logBin (rate q)) k a i

theorem row_spec3 {q k c : ℕ} (hm : Good q) (hk : k ≤ 7) (hc : c < size q)
    (i : ℕ) (upper : Bool) :
    moment (offset3 q k upper) (CP3 q k c).coeff (cut03 q k upper + 4 * i) =
      natRow3 q k (res q c) (nodeBin q i) upper := by
  obtain ⟨_, _, _, _, _, _, h⟩ := dimensions3 hm hk upper
  have sub : delta upper k ≤ k := by cases upper <;> simp [delta]
  have enough : k * baseBin q ≤ nodeBin q i + 1 - delta upper k := by dsimp [nodeBin]; omega
  rw [natRow3, shifted_sum3 hm hc _ _ enough]
  have e : cut03 q k upper + 4 * i = nodeBin q i + 1 - delta upper k - k * baseBin q := by
    unfold cut03 nodeBin; omega
  rw [e]; rfl

theorem momentWord3_eq {q k c : ℕ} (hm : Good q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows3 q k) (hfit : Fits (width q) (span q k) (SP3 q k).coeff) (upper : Bool) :
    momentWord3 rows c upper = packed (4 * width q) (cellCount q + 1)
      (fun i => natRow3 q k (res q c) (nodeBin q i) upper) := by
  obtain ⟨fw, wf, ol, cap, lim, sz, _⟩ := dimensions3 hm hk upper
  have fit := fun i (hi : i < span q k) => (class_le_scalar3 hm hc k i).trans_lt (hfit i hi)
  rw [momentWord3, lanes3 hm rows hfit hc, samples_eq3 fw wf ol lim cap sz _ fit]
  exact pack_congr _ _ fun i _ => row_spec3 hm hk hc i upper

theorem natRow3_bound_w {q k c i : ℕ} (hm : Good q) (hk : k ≤ 7) (hc : c < size q)
    (hi : i ≤ cellCount q) (hfit : Fits (width q) (span q k) (SP3 q k).coeff) (upper : Bool) :
    natRow3 q k (res q c) (nodeBin q i) upper ≤ rowCapOf (width q) := by
  obtain ⟨_, _, ol, cap, lim, _, _⟩ := dimensions3 hm hk upper
  rw [← row_spec3 hm hk hc]
  exact moment_bound3_w _ (fun j hj => (class_le_scalar3 hm hc k j).trans_lt (hfit j hj))
    ol (by omega) cap

theorem natRow3_bound {q k c i : ℕ} (hm : Good q) (hk : k ≤ 7) (hc : c < size q)
    (hi : i ≤ cellCount q) (hfit : Fits (width q) (span q k) (SP3 q k).coeff) (upper : Bool) :
    natRow3 q k (res q c) (nodeBin q i) upper ≤ rowCap3 := by
  obtain ⟨_, wf, _, _, _, _, _⟩ := dimensions3 hm hk upper
  exact (natRow3_bound_w hm hk hc hi hfit upper).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) wf)))

theorem natRow3_lo {q k a j : ℕ} (h : k ≤ j) :
    ((natRow3 q k a j false : ℕ) : ℤ) = (ShortInt.row (rate q) q HistTile.bound k a j).lo := by
  have eqn : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  simp only [natRow3, delta, beta, Bool.false_eq_true, ite_false, Nat.add_zero, ShortInt.row, eqn]

theorem natRow3_hi (q k a j : ℕ) :
    ((natRow3 q k a j true : ℕ) : ℤ) = (ShortInt.row (rate q) q HistTile.bound k a j).hi := by
  simp only [natRow3, delta, beta, ite_true, Nat.sub_zero, ShortInt.row]

end PrimeAP.NodeMoments3

namespace PrimeAP.SignedRows3
open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.SignedRows
open PrimePowerAP.NodeMoments PrimePowerAP.HistTile
open PrimeAP.Group3 PrimeAP.ScalarLayers3 PrimeAP.ClassProduct3 PrimeAP.NodeMoments3

structure Family3 (q : ℕ) where
  rows : (m : Fin 7) → Rows3 q (m.val + 1)
  scalar : ScalarFits3 q

def aggregate3 {q : ℕ} (F : Family3 q) (c : ℕ) (upper minus : Bool) :=
  part minus (fun m => momentWord3 (F.rows m) c (upper.xor minus))

noncomputable def atNode3 (q a i : ℕ) (upper minus : Bool) :=
  part minus fun m => natRow3 q (m.val + 1) a (nodeBin q i) (upper.xor minus)

theorem aggregate3_eq {q c : ℕ} (hm : Good q) (hc : c < size q)
    (F : Family3 q) (upper minus : Bool) : aggregate3 F c upper minus =
    packed (4 * width q) (cellCount q + 1)
      (fun i => atNode3 q (res q c) i upper minus) := by
  have eqn (m : Fin 7) := momentWord3_eq hm (by omega : m.val + 1 ≤ 7) hc (F.rows m) (F.scalar m) (upper.xor minus)
  unfold aggregate3
  simp_rw [eqn]
  cases minus <;> simp only [part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    scale_pack, pack_add, atNode3]

theorem atNode3_le_w {q c i : ℕ} (hm : Good q) (hc : c < size q) (hi : i ≤ cellCount q)
    (F : Family3 q) (upper minus : Bool) : atNode3 q (res q c) i upper minus ≤ 1408 * rowCapOf (width q) := by
  have each (m : Fin 7) := natRow3_bound_w hm (by omega : m.val + 1 ≤ 7) hc hi (F.scalar m) (upper.xor minus)
  cases minus <;> simp only [atNode3, part, ite_true, ite_false, Bool.false_eq_true, positive, negative] <;>
    have a := each 0 <;> have b := each 1 <;> have c := each 2 <;> have d := each 3 <;>
    have e := each 4 <;> have f := each 5 <;> have g := each 6 <;> omega

theorem atNode3_le {q c i : ℕ} (hm : Good q) (hc : c < size q) (hi : i ≤ cellCount q)
    (F : Family3 q) (upper minus : Bool) : atNode3 q (res q c) i upper minus ≤ 1408 * rowCap3 := by
  have each (m : Fin 7) := natRow3_bound hm (by omega : m.val + 1 ≤ 7) hc hi (F.scalar m) (upper.xor minus)
  cases minus <;> simp only [atNode3, part, ite_true, ite_false, Bool.false_eq_true, positive, negative] <;>
    have a := each 0 <;> have b := each 1 <;> have c := each 2 <;> have d := each 3 <;>
    have e := each 4 <;> have f := each 5 <;> have g := each 6 <;> omega

private theorem expand3 (v : ℕ → Boxes.Box) :
    let b := Boxes.sum (Finset.range 7) (fun m => Boxes.times (ShortInt.coeff m) (v (m + 1)))
    b.lo = 840 * (v 1).lo + 280 * (v 3).lo + 168 * (v 5).lo + 120 * (v 7).lo -
      (420 * (v 2).hi + 210 * (v 4).hi + 140 * (v 6).hi) ∧
    b.hi = 840 * (v 1).hi + 280 * (v 3).hi + 168 * (v 5).hi + 120 * (v 7).hi -
      (420 * (v 2).lo + 210 * (v 4).lo + 140 * (v 6).lo) := by
  norm_num [Boxes.sum, Finset.sum_range_succ, ShortInt.coeff, Boxes.times] <;> constructor <;> ring

theorem signed3 {q : ℕ} (hm : Good q) (a i : ℕ) (u : Bool) :
    (atNode3 q a i u false : ℤ) - (atNode3 q a i u true : ℤ) =
    (if u then (ShortInt.shortBox (rate q) q HistTile.bound a (nodeBin q i)).hi
      else (ShortInt.shortBox (rate q) q HistTile.bound a (nodeBin q i)).lo) := by
  have big : 7 ≤ nodeBin q i := by
    have h : 7 ≤ startBin q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold nodeBin; omega
  have low (m : Fin 7) := natRow3_lo (q := q) (a := a) (j := nodeBin q i) (k := m.val + 1) (by omega)
  have up (m : Fin 7) := natRow3_hi q (m.val + 1) a (nodeBin q i)
  have eqn := expand3 (ShortInt.row (rate q) q HistTile.bound · a (nodeBin q i))
  cases u <;> simp only [atNode3, part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up] <;>
    first | exact eqn.1.symm | exact eqn.2.symm

end PrimeAP.SignedRows3
