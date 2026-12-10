import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP02

open scoped BigOperators
noncomputable section

namespace F260
namespace ZModEngine
open Finset PackedWord
noncomputable section
theorem polyMulKron_fallback {m N S : ℕ} (hm1 : 1 ≤ m) (hSm : m * 2 ^ (2 * N) ≤ 2 ^ S) (hNS : N ≤ S)
    {a b : List ℕ} (ha : a.length = m) (hb : b.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) (hvb : ∀ i < m, b.getD i 0 < 2 ^ N) :
    let out := unpackKron S (2 ^ N - 1) (2 * m - 1) 0 (packKron S 0 a * packKron S 0 b)
    out.length = 2 * m - 1 ∧
    ∀ k < 2 * m - 1,
      out.getD k 0 < 2 ^ N ∧
      ((out.getD k 0 : ℕ) : ZMod (2 ^ N)) =
        ∑ i ∈ range m, ∑ j ∈ range m,
          if i + j = k then (a.getD i 0 : ZMod (2 ^ N)) * (b.getD j 0 : ZMod (2 ^ N)) else 0 := by
  intro out
  refine ⟨unpackKron_length .., ?_⟩
  let cf := fun k => ∑ i ∈ range m, ∑ j ∈ range m,
    if i + j = k then a.getD i 0 * b.getD j 0 else 0
  have hcf_lt : ∀ k < 2 * m - 1, cf k < 2 ^ S := fun k _ => by
    dsimp [cf]
    have hrow : ∀ i ∈ range m, (∑ j ∈ range m, if i + j = k then a.getD i 0 * b.getD j 0 else 0) ≤
        2 ^ (2 * N) - 1 := fun i hi => by
      have hi' := mem_range.mp hi
      by_cases hjk : i ≤ k ∧ k - i < m
      · rw [Finset.sum_eq_single (k - i)]
        · simp only [show i + (k - i) = k by omega, ↓reduceIte]
          have hp2 : a.getD i 0 * b.getD (k - i) 0 < 2 ^ (2 * N) := by
            rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' (hva i hi') (hvb (k - i) hjk.2)
          omega
        · intro j _ hj; rw [ite_eq_right]; intro heq; omega
        · intro hmem; exact absurd (mem_range.mpr hjk.2) hmem
      · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
        intro j hj; rw [ite_eq_right]; intro heq; have := mem_range.mp hj; omega
    have hpos : 0 < 2 ^ (2 * N) := Nat.two_pow_pos _
    calc ∑ i ∈ range m, ∑ j ∈ range m, (if i + j = k then a.getD i 0 * b.getD j 0 else 0)
        ≤ ∑ _i ∈ range m, (2 ^ (2 * N) - 1) := Finset.sum_le_sum hrow
      _ = m * (2 ^ (2 * N) - 1) := by simp
      _ < m * 2 ^ (2 * N) := Nat.mul_lt_mul_of_pos_left (by omega) hm1
      _ ≤ 2 ^ S := hSm
  have hprod : packKron S 0 a * packKron S 0 b = word (2 ^ S) (2 * m - 1) cf := by
    rw [packKron_eq, packKron_eq, ha, hb, pow_zero, one_mul, one_mul]
    unfold word
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hre : ∀ i j, a.getD i 0 * (2 ^ S) ^ i * (b.getD j 0 * (2 ^ S) ^ j) =
        (a.getD i 0 * b.getD j 0) * (2 ^ S) ^ (i + j) := fun i j => by rw [pow_add]; ring
    simp_rw [hre]
    conv_rhs =>
      arg 2; ext k
      rw [show cf k * (2 ^ S) ^ k = ∑ i ∈ range m, ∑ j ∈ range m,
        (if i + j = k then a.getD i 0 * b.getD j 0 * (2 ^ S) ^ k else 0) by
        dsimp [cf]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    symm; rw [Finset.sum_eq_single (i + j)]
    · simp
    · intro k _ hk; rw [ite_eq_right]; intro h; exact hk h.symm
    · intro hm'; exact absurd (mem_range.mpr (by omega)) hm'
  intro k hk
  dsimp [out]
  rw [unpackKron_getD _ _ _ _ _ _ hk, zero_add, hprod, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos N), ?_⟩
  have hlane := lane_word S (2 * m - 1) cf hcf_lt hk
  unfold lane at hlane
  have hmod_eq : (word (2 ^ S) (2 * m - 1) cf >>> (S * k)) % 2 ^ N = cf k % 2 ^ N := by
    rw [← hlane, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hNS)]
  rw [hmod_eq, ZMod.natCast_mod]
  dsimp [cf]; push_cast
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp


theorem andMask_spec (M x : ℕ) :
    x &&& (2 ^ M - 1) < 2 ^ M ∧ ((x &&& (2 ^ M - 1) : ℕ) : ZMod (2 ^ M)) = (x : ZMod (2 ^ M)) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos M), ZMod.natCast_mod x (2 ^ M)⟩

noncomputable def PolyMulOk (m N : ℕ) (fn : List ℕ → List ℕ → List ℕ) : Prop :=
  ∀ {a b : List ℕ}, a.length = m → b.length = m →
    (∀ i < m, a.getD i 0 < 2 ^ N) → (∀ i < m, b.getD i 0 < 2 ^ N) →
    let out := fn a b
    out.length = 2 * m - 1 ∧
    ∀ k < 2 * m - 1,
      out.getD k 0 < 2 ^ N ∧
      ((out.getD k 0 : ℕ) : ZMod (2 ^ N)) =
        ∑ i ∈ range m, ∑ j ∈ range m,
          if i + j = k then (a.getD i 0 : ZMod (2 ^ N)) * (b.getD j 0 : ZMod (2 ^ N)) else 0


theorem getD_append_zero {a : List ℕ} {m i : ℕ} (ha : a.length = m) :
    (a ++ [0]).getD i 0 = if i < m then a.getD i 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with hi
  · rw [List.getElem?_append_left (ha ▸ hi)]
  · rw [List.getElem?_append_right (by omega : a.length ≤ i)]
    cases h : i - a.length with
    | zero => simp
    | succ k => simp


theorem polyMulPad_ok {m N : ℕ} (hm1 : 1 ≤ m) {fn : List ℕ → List ℕ → List ℕ}
    (hfn : PolyMulOk (m + 1) N fn) : PolyMulOk m N (polyMulPad m fn) := by
  intro a b ha hb hva hvb
  have ha' : (a ++ [0]).length = m + 1 := by simp [ha]
  have hb' : (b ++ [0]).length = m + 1 := by simp [hb]
  have hva' : ∀ i < m + 1, (a ++ [0]).getD i 0 < 2 ^ N := fun i _ => by
    rw [getD_append_zero ha]; split_ifs with hi
    · exact hva i hi
    · exact Nat.two_pow_pos N
  have hvb' : ∀ i < m + 1, (b ++ [0]).getD i 0 < 2 ^ N := fun i _ => by
    rw [getD_append_zero hb]; split_ifs with hi
    · exact hvb i hi
    · exact Nat.two_pow_pos N
  obtain ⟨hlen, hspec⟩ := hfn ha' hb' hva' hvb'
  refine ⟨by dsimp [polyMulPad]; rw [List.length_take, hlen]; omega, fun k hk => ?_⟩
  have hget : (polyMulPad m fn a b).getD k 0 = (fn (a ++ [0]) (b ++ [0])).getD k 0 := by
    simp only [polyMulPad, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  rw [hget]
  obtain ⟨hlt, heq⟩ := hspec k (by omega)
  refine ⟨hlt, ?_⟩
  rw [heq, Finset.sum_range_succ]
  have hlast : ∑ j ∈ range (m + 1), (if m + j = k then ((a ++ [0]).getD m 0 : ZMod (2 ^ N)) * ((b ++ [0]).getD j 0 : ZMod (2 ^ N)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [getD_append_zero ha]; simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.mp hi
  rw [Finset.sum_range_succ]
  have hlastj : (if i + m = k then ((a ++ [0]).getD i 0 : ZMod (2 ^ N)) * ((b ++ [0]).getD m 0 : ZMod (2 ^ N)) else 0) = 0 := by
    rw [getD_append_zero hb]; simp
  rw [hlastj, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < m := Finset.mem_range.mp hj
  rw [getD_append_zero ha, getD_append_zero hb, if_pos hi', if_pos hj']


theorem getD_take_lt {a : List ℕ} {h i : ℕ} (hi : i < h) :
    (a.take h).getD i 0 = a.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem getD_drop_eq {a : List ℕ} {h i : ℕ} :
    (a.drop h).getD i 0 = a.getD (h + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_zipWith_addN {cap : ℕ} {x y : List ℕ} {h i : ℕ}
    (hx : x.length = h) (hy : y.length = h) (hi : i < h) :
    (List.zipWith (addN cap) x y).getD i 0 = addN cap (x.getD i 0) (y.getD i 0) := by
  have hiL : i < (List.zipWith (addN cap) x y).length := by simp [hx, hy, hi]
  rw [List.getD_eq_getElem _ _ hiL, List.getElem_zipWith,
      List.getD_eq_getElem _ _ (hx ▸ hi), List.getD_eq_getElem _ _ (hy ▸ hi)]


theorem polyMulDouble_ok {h N : ℕ} (hh1 : 1 ≤ h) {fn : List ℕ → List ℕ → List ℕ}
    (hfn : PolyMulOk h N fn) : PolyMulOk (2 * h) N (polyMulDouble (2 ^ N) h fn) := by
  intro a b ha hb hva hvb
  let aL := a.take h; let aH := a.drop h
  let bL := b.take h; let bH := b.drop h
  have haL_len : aL.length = h := by dsimp [aL]; rw [List.length_take, ha]; omega
  have haH_len : aH.length = h := by dsimp [aH]; rw [List.length_drop, ha]; omega
  have hbL_len : bL.length = h := by dsimp [bL]; rw [List.length_take, hb]; omega
  have hbH_len : bH.length = h := by dsimp [bH]; rw [List.length_drop, hb]; omega
  have hvaL : ∀ i < h, aL.getD i 0 < 2 ^ N := fun i hi => by dsimp [aL]; rw [getD_take_lt hi]; exact hva i (by omega)
  have hvaH : ∀ i < h, aH.getD i 0 < 2 ^ N := fun i hi => by dsimp [aH]; rw [getD_drop_eq]; exact hva (h + i) (by omega)
  have hvbL : ∀ i < h, bL.getD i 0 < 2 ^ N := fun i hi => by dsimp [bL]; rw [getD_take_lt hi]; exact hvb i (by omega)
  have hvbH : ∀ i < h, bH.getD i 0 < 2 ^ N := fun i hi => by dsimp [bH]; rw [getD_drop_eq]; exact hvb (h + i) (by omega)
  have haS_len : (List.zipWith (addN (2 ^ N)) aL aH).length = h := by simp [haL_len, haH_len]
  have hbS_len : (List.zipWith (addN (2 ^ N)) bL bH).length = h := by simp [hbL_len, hbH_len]
  have hvaS : ∀ i < h, (List.zipWith (addN (2 ^ N)) aL aH).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN haL_len haH_len hi]; exact addN_lt (hvaL i hi) (hvaH i hi)
  have hvbS : ∀ i < h, (List.zipWith (addN (2 ^ N)) bL bH).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN hbL_len hbH_len hi]; exact addN_lt (hvbL i hi) (hvbH i hi)
  obtain ⟨_, hp0⟩ := hfn haL_len hbL_len hvaL hvbL
  obtain ⟨_, hp2⟩ := hfn haH_len hbH_len hvaH hvbH
  obtain ⟨_, hp1⟩ := hfn haS_len hbS_len hvaS hvbS
  have hlen : (polyMulDouble (2 ^ N) h fn a b).length = 2 * (2 * h) - 1 := by
    dsimp [polyMulDouble]; rw [List.length_map, List.length_range]; omega
  refine ⟨hlen, fun k hk => ?_⟩
  have hk4 : k < 4 * h - 1 := by omega
  have hget : (polyMulDouble (2 ^ N) h fn a b).getD k 0 =
      let p0 := fn aL bL; let p2 := fn aH bH
      let p1 := fn (List.zipWith (addN (2 ^ N)) aL aH) (List.zipWith (addN (2 ^ N)) bL bH)
      let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
      let vm := if h ≤ k ∧ k < 3 * h - 1 then
                  subN (2 ^ N) (subN (2 ^ N) (p1.getD (k - h) 0) (p0.getD (k - h) 0)) (p2.getD (k - h) 0)
                else 0
      let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
      addN (2 ^ N) (addN (2 ^ N) v0 vm) v2 := by
    dsimp only [polyMulDouble]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk4),
        List.getElem_map, List.getElem_range]
  rw [hget]
  dsimp only
  set p0 := fn aL bL; set p2 := fn aH bH
  set p1 := fn (List.zipWith (addN (2 ^ N)) aL aH) (List.zipWith (addN (2 ^ N)) bL bH)
  set v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
  set vm := if h ≤ k ∧ k < 3 * h - 1 then
              subN (2 ^ N) (subN (2 ^ N) (p1.getD (k - h) 0) (p0.getD (k - h) 0)) (p2.getD (k - h) 0)
            else 0
  set v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
  have hv0_lt : v0 < 2 ^ N := by
    dsimp [v0]; split_ifs with h0
    · exact (hp0 k h0).1
    · exact Nat.two_pow_pos N
  have hvm_lt : vm < 2 ^ N := by
    dsimp [vm]; split_ifs with hm
    · exact subN_lt (subN_lt (hp1 (k - h) (by omega)).1 (hp0 (k - h) (by omega)).1) (hp2 (k - h) (by omega)).1
    · exact Nat.two_pow_pos N
  have hv2_lt : v2 < 2 ^ N := by
    dsimp [v2]; split_ifs with h2
    · exact (hp2 (k - 2 * h) (by omega)).1
    · exact Nat.two_pow_pos N
  refine ⟨addN_lt (addN_lt hv0_lt hvm_lt) hv2_lt, ?_⟩
  rw [addN_cast (addN_lt hv0_lt hvm_lt) hv2_lt, addN_cast hv0_lt hvm_lt]
  let A : ℕ → ZMod (2 ^ N) := fun i => (a.getD i 0 : ZMod (2 ^ N))
  let B : ℕ → ZMod (2 ^ N) := fun j => (b.getD j 0 : ZMod (2 ^ N))
  have hv0_eq : (v0 : ZMod (2 ^ N)) = ∑ i ∈ range h, ∑ j ∈ range h, if i + j = k then A i * B j else 0 := by
    dsimp [v0]; split_ifs with h0
    · rw [(hp0 k h0).2]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      dsimp [aL, bL, A, B]; rw [getD_take_lt hi', getD_take_lt hj']
    · rw [Nat.cast_zero]; symm
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
  have hv2_eq : (v2 : ZMod (2 ^ N)) = ∑ i ∈ range h, ∑ j ∈ range h, if (h + i) + (h + j) = k then A (h + i) * B (h + j) else 0 := by
    dsimp [v2]; split_ifs with h2
    · rw [(hp2 (k - 2 * h) (by omega)).2]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      dsimp [aH, bH, A, B]; rw [getD_drop_eq, getD_drop_eq]
      have hiff : (i + j = k - 2 * h) ↔ ((h + i) + (h + j) = k) := by omega
      simp only [hiff]
    · rw [Nat.cast_zero]; symm
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg (by omega)]
  have hvm_eq : (vm : ZMod (2 ^ N)) =
      (∑ i ∈ range h, ∑ j ∈ range h, if i + (h + j) = k then A i * B (h + j) else 0) +
      (∑ i ∈ range h, ∑ j ∈ range h, if (h + i) + j = k then A (h + i) * B j else 0) := by
    dsimp [vm]; split_ifs with hm
    · have hk' : k - h < 2 * h - 1 := by omega
      rw [subN_cast (subN_lt (hp1 (k - h) hk').1 (hp0 (k - h) hk').1) (hp2 (k - h) hk').1,
          subN_cast (hp1 (k - h) hk').1 (hp0 (k - h) hk').1,
          (hp1 (k - h) hk').2, (hp0 (k - h) hk').2, (hp2 (k - h) hk').2]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      rw [getD_zipWith_addN haL_len haH_len hi', getD_zipWith_addN hbL_len hbH_len hj',
          addN_cast (hvaL i hi') (hvaH i hi'), addN_cast (hvbL j hj') (hvbH j hj')]
      dsimp [aL, aH, bL, bH, A, B]
      rw [getD_take_lt hi', getD_drop_eq, getD_take_lt hj', getD_drop_eq]
      have hiff1 : (i + j = k - h) ↔ (i + (h + j) = k) := by omega
      have hiff2 : (i + j = k - h) ↔ ((h + i) + j = k) := by omega
      by_cases hij : i + j = k - h
      · simp only [if_pos hij, if_pos (hiff1.mp hij), if_pos (hiff2.mp hij)]; ring
      · simp only [if_neg hij, if_neg (mt hiff1.mpr hij), if_neg (mt hiff2.mpr hij)]; ring
    · rw [Nat.cast_zero]; symm
      have hz1 : ∑ i ∈ range h, ∑ j ∈ range h, (if i + (h + j) = k then A i * B (h + j) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; rw [if_neg (by omega)]
      have hz2 : ∑ i ∈ range h, ∑ j ∈ range h, (if (h + i) + j = k then A (h + i) * B j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; rw [if_neg (by omega)]
      rw [hz1, hz2, add_zero]
  rw [hv0_eq, hvm_eq, hv2_eq]
  have h2h : 2 * h = h + h := by omega
  rw [h2h, Finset.sum_range_add]
  have hsplit : ∀ f : ℕ → ZMod (2 ^ N), ∑ j ∈ range (h + h), f j = (∑ j ∈ range h, f j) + ∑ j ∈ range h, f (h + j) :=
    fun f => Finset.sum_range_add f h h
  conv_rhs => arg 1; arg 2; ext i; rw [hsplit]
  conv_rhs => arg 2; arg 2; ext i; rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  dsimp [A, B]; ring



theorem mul5K_ok (N : ℕ) : PolyMulOk 5 N (mul5KList (2 ^ N) (2 ^ N - 1)) := by
  intro a' b' ha' hb' hva' hvb'
  rcases a' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at ha'
  rcases b' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;> simp at hb'
  have ha0 : a0 < 2 ^ N := hva' 0 (by decide); have ha1 : a1 < 2 ^ N := hva' 1 (by decide)
  have ha2 : a2 < 2 ^ N := hva' 2 (by decide); have ha3 : a3 < 2 ^ N := hva' 3 (by decide)
  have ha4 : a4 < 2 ^ N := hva' 4 (by decide)
  have hb0 : b0 < 2 ^ N := hvb' 0 (by decide); have hb1 : b1 < 2 ^ N := hvb' 1 (by decide)
  have hb2 : b2 < 2 ^ N := hvb' 2 (by decide); have hb3 : b3 < 2 ^ N := hvb' 3 (by decide)
  have hb4 : b4 < 2 ^ N := hvb' 4 (by decide)
  have ⟨⟨hl0, hl1, hl2, hl3, hl4⟩, cl0, cl1, cl2, cl3, cl4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
  have ⟨⟨hh0, hh1, hh2⟩, ch0, ch1, ch2⟩ := mul2K_spec ha3 ha4 hb3 hb4
  have ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, cm0, cm1, cm2, cm3, cm4⟩ := mul3K_spec
    (addN_lt ha0 ha3) (addN_lt ha1 ha4) ha2 (addN_lt hb0 hb3) (addN_lt hb1 hb4) hb2
  refine ⟨by simp [mul5KList], fun k hk => ?_⟩
  simp only [mul5KList]
  interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
  · exact ⟨hl0, by rw [cl0]⟩
  · exact ⟨hl1, by rw [cl1]⟩
  · exact ⟨hl2, by rw [cl2]⟩
  · exact ⟨addN_lt hl3 (subN_lt (subN_lt hm0 hl0) hh0), by
      rw [addN_cast hl3 (subN_lt (subN_lt hm0 hl0) hh0), subN_cast (subN_lt hm0 hl0) hh0,
          subN_cast hm0 hl0, cl3, cm0, cl0, ch0, addN_cast ha0 ha3, addN_cast hb0 hb3]; ring⟩
  · exact ⟨addN_lt hl4 (subN_lt (subN_lt hm1 hl1) hh1), by
      rw [addN_cast hl4 (subN_lt (subN_lt hm1 hl1) hh1), subN_cast (subN_lt hm1 hl1) hh1,
          subN_cast hm1 hl1, cl4, cm1, cl1, ch1,
          addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast hb0 hb3, addN_cast hb1 hb4]; ring⟩
  · exact ⟨subN_lt (subN_lt hm2 hl2) hh2, by
      rw [subN_cast (subN_lt hm2 hl2) hh2, subN_cast hm2 hl2, cm2, cl2, ch2,
          addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast hb0 hb3, addN_cast hb1 hb4]; ring⟩
  · exact ⟨addN_lt (subN_lt hm3 hl3) hh0, by
      rw [addN_cast (subN_lt hm3 hl3) hh0, subN_cast hm3 hl3, cm3, cl3, ch0,
          addN_cast ha1 ha4, addN_cast hb1 hb4]; ring⟩
  · exact ⟨addN_lt (subN_lt hm4 hl4) hh1, by
      rw [addN_cast (subN_lt hm4 hl4) hh1, subN_cast hm4 hl4, cm4, cl4, ch1]; ring⟩
  · exact ⟨hh2, by rw [ch2]⟩


theorem polyMulOdd_ok {h N : ℕ} {fnH fnL : List ℕ → List ℕ → List ℕ} (hh : 2 ≤ h)
    (hfnH : PolyMulOk h N fnH) (hfnL : PolyMulOk (h - 1) N fnL) :
    PolyMulOk (2 * h - 1) N (polyMulOdd (2 ^ N) h fnH fnL) := by
  intro a b ha hb hva hvb
  set aL := a.take h; set aH := a.drop h; set bL := b.take h; set bH := b.drop h
  have haL_len : aL.length = h := by simp [aL, ha]; omega
  have haH_len : aH.length = h - 1 := by simp [aH, ha]; omega
  have hbL_len : bL.length = h := by simp [bL, hb]; omega
  have hbH_len : bH.length = h - 1 := by simp [bH, hb]; omega
  have hvaL : ∀ i < h, aL.getD i 0 < 2 ^ N := fun i hi => by rw [getD_take_lt hi]; exact hva i (by omega)
  have hvbL : ∀ i < h, bL.getD i 0 < 2 ^ N := fun i hi => by rw [getD_take_lt hi]; exact hvb i (by omega)
  have hvaH : ∀ i < h - 1, aH.getD i 0 < 2 ^ N := fun i hi => by rw [getD_drop_eq]; exact hva (h + i) (by omega)
  have hvbH : ∀ i < h - 1, bH.getD i 0 < 2 ^ N := fun i hi => by rw [getD_drop_eq]; exact hvb (h + i) (by omega)
  have haHp_len : (aH ++ [0]).length = h := by simp [haH_len]; omega
  have hbHp_len : (bH ++ [0]).length = h := by simp [hbH_len]; omega
  have getD_pad : ∀ (xs : List ℕ) (i : ℕ), xs.length = h - 1 → i < h →
      (xs ++ [0]).getD i 0 = if i < h - 1 then xs.getD i 0 else 0 := fun xs i hxl hi => by
    by_cases hlt : i < h - 1
    · rw [if_pos hlt, List.getD_eq_getElem _ _ (by simp [hxl]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
    · rw [if_neg hlt, List.getD_eq_getElem _ _ (by simp [hxl]; omega),
          List.getElem_append_right (by omega)]
      have hi_eq : i - xs.length = 0 := by omega
      simp [hi_eq]
  have hvaHp : ∀ i < h, (aH ++ [0]).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_pad aH i haH_len hi]; split_ifs with hlt
    · exact hvaH i hlt
    · exact Nat.two_pow_pos N
  have hvbHp : ∀ i < h, (bH ++ [0]).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_pad bH i hbH_len hi]; split_ifs with hlt
    · exact hvbH i hlt
    · exact Nat.two_pow_pos N
  have haS_len : (List.zipWith (addN (2 ^ N)) aL (aH ++ [0])).length = h := by simp [haL_len, haHp_len]
  have hbS_len : (List.zipWith (addN (2 ^ N)) bL (bH ++ [0])).length = h := by simp [hbL_len, hbHp_len]
  have hvaS : ∀ i < h, (List.zipWith (addN (2 ^ N)) aL (aH ++ [0])).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN haL_len haHp_len hi]; exact addN_lt (hvaL i hi) (hvaHp i hi)
  have hvbS : ∀ i < h, (List.zipWith (addN (2 ^ N)) bL (bH ++ [0])).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN hbL_len hbHp_len hi]; exact addN_lt (hvbL i hi) (hvbHp i hi)
  obtain ⟨_, hp0⟩ := hfnH haL_len hbL_len hvaL hvbL
  obtain ⟨_, hp2⟩ := hfnL haH_len hbH_len hvaH hvbH
  obtain ⟨_, hp1⟩ := hfnH haS_len hbS_len hvaS hvbS
  have hlen_eq : 2 * (2 * h - 1) - 1 = 4 * h - 3 := by omega
  refine ⟨by simp [polyMulOdd, hlen_eq], fun k hk => ?_⟩
  have hk4 : k < 4 * h - 3 := hlen_eq ▸ hk
  have hget : (polyMulOdd (2 ^ N) h fnH fnL a b).getD k 0 =
      let p0 := fnH aL bL; let p2 := fnL aH bH
      let p1 := fnH (List.zipWith (addN (2 ^ N)) aL (aH ++ [0])) (List.zipWith (addN (2 ^ N)) bL (bH ++ [0]))
      let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
      let vm := if h ≤ k ∧ k < 3 * h - 2 then
                  subN (2 ^ N) (subN (2 ^ N) (p1.getD (k - h) 0) (p0.getD (k - h) 0))
                    (if k - h < 2 * h - 3 then p2.getD (k - h) 0 else 0)
                else 0
      let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
      addN (2 ^ N) (addN (2 ^ N) v0 vm) v2 := by
    dsimp only [polyMulOdd]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk4),
        List.getElem_map, List.getElem_range]
  rw [hget]; dsimp only
  set p0 := fnH aL bL; set p2 := fnL aH bH
  set p1 := fnH (List.zipWith (addN (2 ^ N)) aL (aH ++ [0])) (List.zipWith (addN (2 ^ N)) bL (bH ++ [0]))
  set v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
  set vm := if h ≤ k ∧ k < 3 * h - 2 then
              subN (2 ^ N) (subN (2 ^ N) (p1.getD (k - h) 0) (p0.getD (k - h) 0))
                (if k - h < 2 * h - 3 then p2.getD (k - h) 0 else 0)
            else 0
  set v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
  have hv0_lt : v0 < 2 ^ N := by dsimp [v0]; split_ifs with h0; exact (hp0 k h0).1; exact Nat.two_pow_pos N
  have hp2_lt : ∀ t, (if t < 2 * h - 3 then p2.getD t 0 else 0) < 2 ^ N := fun t => by
    split_ifs with ht; exact (hp2 t (by omega)).1; exact Nat.two_pow_pos N
  have hvm_lt : vm < 2 ^ N := by
    dsimp [vm]; by_cases hm : h ≤ k ∧ k < 3 * h - 2
    · rw [if_pos hm]; exact subN_lt (subN_lt (hp1 (k - h) (by omega)).1 (hp0 (k - h) (by omega)).1) (hp2_lt (k - h))
    · rw [if_neg hm]; exact Nat.two_pow_pos N
  have hv2_lt : v2 < 2 ^ N := by dsimp [v2]; split_ifs with h2; exact (hp2 (k - 2 * h) (by omega)).1; exact Nat.two_pow_pos N
  refine ⟨addN_lt (addN_lt hv0_lt hvm_lt) hv2_lt, ?_⟩
  rw [addN_cast (addN_lt hv0_lt hvm_lt) hv2_lt, addN_cast hv0_lt hvm_lt]
  let A : ℕ → ZMod (2 ^ N) := fun i => (a.getD i 0 : ZMod (2 ^ N))
  let B : ℕ → ZMod (2 ^ N) := fun j => (b.getD j 0 : ZMod (2 ^ N))
  have hv0_eq : (v0 : ZMod (2 ^ N)) = ∑ i ∈ range h, ∑ j ∈ range h, if i + j = k then A i * B j else 0 := by
    dsimp [v0]; split_ifs with h0
    · rw [(hp0 k h0).2]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      dsimp [aL, bL, A, B]; rw [getD_take_lt hi', getD_take_lt hj']
    · rw [Nat.cast_zero]; symm
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
  have hv2_eq : (v2 : ZMod (2 ^ N)) = ∑ i ∈ range (h - 1), ∑ j ∈ range (h - 1), if (h + i) + (h + j) = k then A (h + i) * B (h + j) else 0 := by
    dsimp [v2]; split_ifs with h2
    · rw [(hp2 (k - 2 * h) (by omega)).2]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      dsimp [aH, bH, A, B]; rw [getD_drop_eq, getD_drop_eq]
      have hiff : (i + j = k - 2 * h) ↔ ((h + i) + (h + j) = k) := by omega
      simp only [hiff]
    · rw [Nat.cast_zero]; symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega)]
  have hvm_eq : (vm : ZMod (2 ^ N)) =
      (∑ i ∈ range h, ∑ j ∈ range (h - 1), if i + (h + j) = k then A i * B (h + j) else 0) +
      (∑ i ∈ range (h - 1), ∑ j ∈ range h, if (h + i) + j = k then A (h + i) * B j else 0) := by
    dsimp [vm]; by_cases hm : h ≤ k ∧ k < 3 * h - 2
    · rw [if_pos hm]
      have hk' : k - h < 2 * h - 1 := by omega
      rw [subN_cast (subN_lt (hp1 (k - h) hk').1 (hp0 (k - h) hk').1) (hp2_lt (k - h)),
          subN_cast (hp1 (k - h) hk').1 (hp0 (k - h) hk').1,
          (hp1 (k - h) hk').2, (hp0 (k - h) hk').2]
      let A' : ℕ → ZMod (2 ^ N) := fun i => if i < h - 1 then A (h + i) else 0
      let B' : ℕ → ZMod (2 ^ N) := fun j => if j < h - 1 then B (h + j) else 0
      have hsum_drop : ∀ (f : ℕ → ZMod (2 ^ N)), f (h - 1) = 0 → ∑ i ∈ range h, f i = ∑ i ∈ range (h - 1), f i := fun f hf => by
        have hh1 : h = (h - 1) + 1 := by omega
        conv_lhs => rw [hh1]
        rw [Finset.sum_range_succ, hf, add_zero]
      have hp2_cast : ((if k - h < 2 * h - 3 then p2.getD (k - h) 0 else 0 : ℕ) : ZMod (2 ^ N)) =
          ∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then A' i * B' j else 0 := by
        have hpad_sum : (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then A' i * B' j else 0) =
            ∑ i ∈ range (h - 1), ∑ j ∈ range (h - 1), if i + j = k - h then A (h + i) * B (h + j) else 0 := by
          rw [hsum_drop _ (Finset.sum_eq_zero fun j _ => by dsimp [A']; simp)]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hsum_drop _ (by dsimp [B']; simp)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          dsimp [A', B']; rw [if_pos hi', if_pos hj']
        rw [hpad_sum]
        split_ifs with hlt
        · rw [(hp2 (k - h) (by omega)).2]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp [aH, bH, A, B]; rw [getD_drop_eq, getD_drop_eq]
        · rw [Nat.cast_zero]; symm
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
          have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
          rw [if_neg (by omega)]
      rw [hp2_cast]
      have h12 : (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then ((List.zipWith (addN (2 ^ N)) aL (aH ++ [0])).getD i 0 : ZMod (2 ^ N)) *
            ((List.zipWith (addN (2 ^ N)) bL (bH ++ [0])).getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then (aL.getD i 0 : ZMod (2 ^ N)) * (bL.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then A' i * B' j else 0) =
          (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then A i * B' j else 0) +
          (∑ i ∈ range h, ∑ j ∈ range h, if i + j = k - h then A' i * B j else 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
        rw [getD_zipWith_addN haL_len haHp_len hi', getD_zipWith_addN hbL_len hbHp_len hj',
            addN_cast (hvaL i hi') (hvaHp i hi'), addN_cast (hvbL j hj') (hvbHp j hj'),
            getD_pad aH i haH_len hi', getD_pad bH j hbH_len hj']
        dsimp [aL, aH, bL, bH, A, B, A', B']
        rw [getD_take_lt hi', getD_take_lt hj']
        have hpa : ((if i < h - 1 then (a.drop h).getD i 0 else 0 : ℕ) : ZMod (2 ^ N)) = if i < h - 1 then (a.getD (h + i) 0 : ZMod (2 ^ N)) else 0 := by
          split_ifs; rw [getD_drop_eq]; exact Nat.cast_zero
        have hpb : ((if j < h - 1 then (b.drop h).getD j 0 else 0 : ℕ) : ZMod (2 ^ N)) = if j < h - 1 then (b.getD (h + j) 0 : ZMod (2 ^ N)) else 0 := by
          split_ifs; rw [getD_drop_eq]; exact Nat.cast_zero
        rw [hpa, hpb]; split_ifs <;> ring
      rw [h12]; congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_drop _ (by dsimp [B']; simp)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp [B']; rw [if_pos hj']
        have hiff : (i + j = k - h) ↔ (i + (h + j) = k) := by omega
        simp only [hiff]
      · rw [hsum_drop _ (Finset.sum_eq_zero fun j _ => by dsimp [A']; simp)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [A']; rw [if_pos hi']
        have hiff : (i + j = k - h) ↔ ((h + i) + j = k) := by omega
        simp only [hiff]
    · rw [if_neg hm, Nat.cast_zero]; symm
      have hz1 : ∑ i ∈ range h, ∑ j ∈ range (h - 1), (if i + (h + j) = k then A i * B (h + j) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; rw [if_neg (by omega)]
      have hz2 : ∑ i ∈ range (h - 1), ∑ j ∈ range h, (if (h + i) + j = k then A (h + i) * B j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; rw [if_neg (by omega)]
      rw [hz1, hz2, add_zero]
  rw [hv0_eq, hvm_eq, hv2_eq]
  have h2hm1 : 2 * h - 1 = h + (h - 1) := by omega
  rw [h2hm1, Finset.sum_range_add]
  have hsplit : ∀ f : ℕ → ZMod (2 ^ N), ∑ j ∈ range (h + (h - 1)), f j = (∑ j ∈ range h, f j) + ∑ j ∈ range (h - 1), f (h + j) :=
    fun f => Finset.sum_range_add f h (h - 1)
  conv_rhs => arg 1; arg 2; ext i; rw [hsplit]
  conv_rhs => arg 2; arg 2; ext i; rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  dsimp [A, B]; ring


theorem polyMulKron_spec {m N S : ℕ} (hm1 : 1 ≤ m) (hSm : m * 2 ^ (2 * N) ≤ 2 ^ S) (hNS : N ≤ S)
    {a b : List ℕ} (ha : a.length = m) (hb : b.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) (hvb : ∀ i < m, b.getD i 0 < 2 ^ N) :
    let out := polyMulKron m S (2 ^ N - 1) a b
    out.length = 2 * m - 1 ∧
    ∀ k < 2 * m - 1,
      out.getD k 0 < 2 ^ N ∧
      ((out.getD k 0 : ℕ) : ZMod (2 ^ N)) =
        ∑ i ∈ range m, ∑ j ∈ range m,
          if i + j = k then (a.getD i 0 : ZMod (2 ^ N)) * (b.getD j 0 : ZMod (2 ^ N)) else 0 := by
  have hcap : 2 ^ N - 1 + 1 = 2 ^ N := Nat.sub_add_cancel (Nat.two_pow_pos N)
  by_cases h3 : m = 3
  · subst h3
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide)
    have ⟨⟨hr0, hr1, hr2, hr3, hr4⟩, cr0, cr1, cr2, cr3, cr4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
    refine ⟨by simp [polyMulKron, hcap, mul3List], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul3List]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hr0, by rw [cr0]⟩
    · exact ⟨hr1, by rw [cr1]⟩
    · exact ⟨hr2, by rw [cr2]⟩
    · exact ⟨hr3, by rw [cr3]⟩
    · exact ⟨hr4, by rw [cr4]⟩
  by_cases h4 : m = 4
  · subst h4
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide); have ha3 : a3 < 2 ^ N := hva 3 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide); have hb3 : b3 < 2 ^ N := hvb 3 (by decide)
    have ⟨⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩, cr0, cr1, cr2, cr3, cr4, cr5, cr6⟩ :=
      mul4K_spec ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    refine ⟨by simp [polyMulKron, hcap, mul4List], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul4List]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hr0, by rw [cr0]⟩
    · exact ⟨hr1, by rw [cr1]⟩
    · exact ⟨hr2, by rw [cr2]⟩
    · exact ⟨hr3, by rw [cr3]⟩
    · exact ⟨hr4, by rw [cr4]⟩
    · exact ⟨hr5, by rw [cr5]⟩
    · exact ⟨hr6, by rw [cr6]⟩
  by_cases h6 : m = 6
  · subst h6
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide); have ha3 : a3 < 2 ^ N := hva 3 (by decide)
    have ha4 : a4 < 2 ^ N := hva 4 (by decide); have ha5 : a5 < 2 ^ N := hva 5 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide); have hb3 : b3 < 2 ^ N := hvb 3 (by decide)
    have hb4 : b4 < 2 ^ N := hvb 4 (by decide); have hb5 : b5 < 2 ^ N := hvb 5 (by decide)
    have ⟨⟨hl0, hl1, hl2, hl3, hl4⟩, cl0, cl1, cl2, cl3, cl4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
    have ⟨⟨hh0, hh1, hh2, hh3, hh4⟩, ch0, ch1, ch2, ch3, ch4⟩ := mul3K_spec ha3 ha4 ha5 hb3 hb4 hb5
    have ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, cm0, cm1, cm2, cm3, cm4⟩ := mul3K_spec
      (addN_lt ha0 ha3) (addN_lt ha1 ha4) (addN_lt ha2 ha5)
      (addN_lt hb0 hb3) (addN_lt hb1 hb4) (addN_lt hb2 hb5)
    refine ⟨by simp [polyMulKron, hcap, mul6KList], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul6KList]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hl0, by rw [cl0]⟩
    · exact ⟨hl1, by rw [cl1]⟩
    · exact ⟨hl2, by rw [cl2]⟩
    · exact ⟨addN_lt hl3 (subN_lt (subN_lt hm0 hl0) hh0), by
        rw [addN_cast hl3 (subN_lt (subN_lt hm0 hl0) hh0), subN_cast (subN_lt hm0 hl0) hh0,
            subN_cast hm0 hl0, cl3, cm0, cl0, ch0, addN_cast ha0 ha3, addN_cast hb0 hb3]; ring⟩
    · exact ⟨addN_lt hl4 (subN_lt (subN_lt hm1 hl1) hh1), by
        rw [addN_cast hl4 (subN_lt (subN_lt hm1 hl1) hh1), subN_cast (subN_lt hm1 hl1) hh1,
            subN_cast hm1 hl1, cl4, cm1, cl1, ch1,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast hb0 hb3, addN_cast hb1 hb4]; ring⟩
    · exact ⟨subN_lt (subN_lt hm2 hl2) hh2, by
        rw [subN_cast (subN_lt hm2 hl2) hh2, subN_cast hm2 hl2, cm2, cl2, ch2,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast ha2 ha5,
            addN_cast hb0 hb3, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm3 hl3) hh3) hh0, by
        rw [addN_cast (subN_lt (subN_lt hm3 hl3) hh3) hh0, subN_cast (subN_lt hm3 hl3) hh3,
            subN_cast hm3 hl3, cm3, cl3, ch3, ch0,
            addN_cast ha1 ha4, addN_cast ha2 ha5, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm4 hl4) hh4) hh1, by
        rw [addN_cast (subN_lt (subN_lt hm4 hl4) hh4) hh1, subN_cast (subN_lt hm4 hl4) hh4,
            subN_cast hm4 hl4, cm4, cl4, ch4, ch1,
            addN_cast ha2 ha5, addN_cast hb2 hb5]; ring⟩
    · exact ⟨hh2, by rw [ch2]⟩
    · exact ⟨hh3, by rw [ch3]⟩
    · exact ⟨hh4, by rw [ch4]⟩
  have h6ok : PolyMulOk 6 N (mul6KList (2 ^ N) (2 ^ N - 1)) := by
    intro a' b' ha' hb' hva' hvb'
    rcases a' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha'
    rcases b' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hb'
    have ha0 : a0 < 2 ^ N := hva' 0 (by decide); have ha1 : a1 < 2 ^ N := hva' 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva' 2 (by decide); have ha3 : a3 < 2 ^ N := hva' 3 (by decide)
    have ha4 : a4 < 2 ^ N := hva' 4 (by decide); have ha5 : a5 < 2 ^ N := hva' 5 (by decide)
    have hb0 : b0 < 2 ^ N := hvb' 0 (by decide); have hb1 : b1 < 2 ^ N := hvb' 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb' 2 (by decide); have hb3 : b3 < 2 ^ N := hvb' 3 (by decide)
    have hb4 : b4 < 2 ^ N := hvb' 4 (by decide); have hb5 : b5 < 2 ^ N := hvb' 5 (by decide)
    have ⟨⟨hl0, hl1, hl2, hl3, hl4⟩, cl0, cl1, cl2, cl3, cl4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
    have ⟨⟨hh0, hh1, hh2, hh3, hh4⟩, ch0, ch1, ch2, ch3, ch4⟩ := mul3K_spec ha3 ha4 ha5 hb3 hb4 hb5
    have ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, cm0, cm1, cm2, cm3, cm4⟩ := mul3K_spec
      (addN_lt ha0 ha3) (addN_lt ha1 ha4) (addN_lt ha2 ha5)
      (addN_lt hb0 hb3) (addN_lt hb1 hb4) (addN_lt hb2 hb5)
    refine ⟨by simp [mul6KList], fun k hk => ?_⟩
    simp only [mul6KList]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hl0, by rw [cl0]⟩
    · exact ⟨hl1, by rw [cl1]⟩
    · exact ⟨hl2, by rw [cl2]⟩
    · exact ⟨addN_lt hl3 (subN_lt (subN_lt hm0 hl0) hh0), by
        rw [addN_cast hl3 (subN_lt (subN_lt hm0 hl0) hh0), subN_cast (subN_lt hm0 hl0) hh0,
            subN_cast hm0 hl0, cl3, cm0, cl0, ch0, addN_cast ha0 ha3, addN_cast hb0 hb3]; ring⟩
    · exact ⟨addN_lt hl4 (subN_lt (subN_lt hm1 hl1) hh1), by
        rw [addN_cast hl4 (subN_lt (subN_lt hm1 hl1) hh1), subN_cast (subN_lt hm1 hl1) hh1,
            subN_cast hm1 hl1, cl4, cm1, cl1, ch1,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast hb0 hb3, addN_cast hb1 hb4]; ring⟩
    · exact ⟨subN_lt (subN_lt hm2 hl2) hh2, by
        rw [subN_cast (subN_lt hm2 hl2) hh2, subN_cast hm2 hl2, cm2, cl2, ch2,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast ha2 ha5,
            addN_cast hb0 hb3, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm3 hl3) hh3) hh0, by
        rw [addN_cast (subN_lt (subN_lt hm3 hl3) hh3) hh0, subN_cast (subN_lt hm3 hl3) hh3,
            subN_cast hm3 hl3, cm3, cl3, ch3, ch0,
            addN_cast ha1 ha4, addN_cast ha2 ha5, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm4 hl4) hh4) hh1, by
        rw [addN_cast (subN_lt (subN_lt hm4 hl4) hh4) hh1, subN_cast (subN_lt hm4 hl4) hh4,
            subN_cast hm4 hl4, cm4, cl4, ch4, ch1,
            addN_cast ha2 ha5, addN_cast hb2 hb5]; ring⟩
    · exact ⟨hh2, by rw [ch2]⟩
    · exact ⟨hh3, by rw [ch3]⟩
    · exact ⟨hh4, by rw [ch4]⟩
  have h5ok : PolyMulOk 5 N (mul5KList (2 ^ N) (2 ^ N - 1)) := mul5K_ok N
  have h11ok : PolyMulOk 11 N (polyMulOdd (2 ^ N) 6 (mul6KList (2 ^ N) (2 ^ N - 1)) (mul5KList (2 ^ N) (2 ^ N - 1))) :=
    polyMulOdd_ok (by decide) h6ok h5ok
  by_cases h5 : m = 5
  · subst h5; simpa [polyMulKron, hcap] using h5ok ha hb hva hvb
  by_cases h10 : m = 10
  · subst h10; simpa [polyMulKron, hcap] using polyMulDouble_ok (by decide) h5ok ha hb hva hvb
  by_cases h11 : m = 11
  · subst h11; simpa [polyMulKron, hcap] using h11ok ha hb hva hvb
  by_cases h12 : m = 12
  · subst h12; simpa [polyMulKron, hcap] using polyMulDouble_ok (by decide) h6ok ha hb hva hvb
  by_cases h22 : m = 22
  · subst h22; simpa [polyMulKron, hcap] using polyMulDouble_ok (by decide) h11ok ha hb hva hvb
  · have hfb : polyMulKron m S (2 ^ N - 1) a b =
        unpackKron S (2 ^ N - 1) (2 * m - 1) 0 (packKron S 0 a * packKron S 0 b) := by
      unfold polyMulKron; dsimp only; split <;> first | contradiction | rfl
    rw [show (polyMulKron m S (2 ^ N - 1) a b) = _ from hfb]
    exact polyMulKron_fallback hm1 hSm hNS ha hb hva hvb


theorem nat_eq_of_zmod_pow {N x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (he : (x : ZMod (2 ^ N)) = (y : ZMod (2 ^ N))) : x = y := by
  have hm := (ZMod.natCast_eq_natCast_iff' x y (2 ^ N)).mp he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm

theorem sq2K_eq {N a0 a1 : ℕ} (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) :
    sq2K (2 ^ N) (2 ^ N - 1) a0 a1 = mul2K (2 ^ N) (2 ^ N - 1) a0 a1 a0 a1 := by
  have ⟨⟨hl0, hl1, hl2⟩, _, cl1, _⟩ := mul2K_spec ha0 ha1 ha0 ha1
  have hab : mulN (2 ^ N - 1) a0 a1 < 2 ^ N := mulN_lt
  refine Prod.ext rfl (Prod.ext (nat_eq_of_zmod_pow (addN_lt hab hab) hl1 ?_) rfl)
  dsimp only [sq2K]; rw [addN_cast hab hab, mulN_cast, cl1]; ring


theorem sq3K_eq {N a0 a1 a2 : ℕ} (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N) :
    sq3K (2 ^ N) (2 ^ N - 1) a0 a1 a2 = mul3K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a0 a1 a2 := by
  have ⟨⟨_, hr1, hr2, hr3, _⟩, _, cr1, cr2, cr3, _⟩ := mul3K_spec ha0 ha1 ha2 ha0 ha1 ha2
  have hp1 : mulN (2 ^ N - 1) a1 a1 < 2 ^ N := mulN_lt
  have h01 : mulN (2 ^ N - 1) a0 a1 < 2 ^ N := mulN_lt
  have h02 : mulN (2 ^ N - 1) a0 a2 < 2 ^ N := mulN_lt
  have h12 : mulN (2 ^ N - 1) a1 a2 < 2 ^ N := mulN_lt
  refine Prod.ext rfl (Prod.ext (nat_eq_of_zmod_pow (addN_lt h01 h01) hr1 ?_)
    (Prod.ext (nat_eq_of_zmod_pow (addN_lt (addN_lt h02 h02) hp1) hr2 ?_)
      (Prod.ext (nat_eq_of_zmod_pow (addN_lt h12 h12) hr3 ?_) rfl)))
  · dsimp only [sq3K]; rw [addN_cast h01 h01, mulN_cast, cr1]; ring
  · dsimp only [sq3K]; rw [addN_cast (addN_lt h02 h02) hp1, addN_cast h02 h02, mulN_cast, mulN_cast, cr2]; ring
  · dsimp only [sq3K]; rw [addN_cast h12 h12, mulN_cast, cr3]; ring


theorem sq4K_eq {N a0 a1 a2 a3 : ℕ}
    (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N) (ha3 : a3 < 2 ^ N) :
    sq4K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a3 = mul4K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a3 a0 a1 a2 a3 := by
  unfold sq4K mul4K
  rw [sq2K_eq ha0 ha1, sq2K_eq ha2 ha3, sq2K_eq (addN_lt ha0 ha2) (addN_lt ha1 ha3)]


theorem sq5KList_eq {N : ℕ} {a : List ℕ} (ha : a.length = 5) (hva : ∀ i < 5, a.getD i 0 < 2 ^ N) :
    sq5KList (2 ^ N) (2 ^ N - 1) a = mul5KList (2 ^ N) (2 ^ N - 1) a a := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at ha
  have h0 : a0 < 2 ^ N := hva 0 (by decide); have h1 : a1 < 2 ^ N := hva 1 (by decide)
  have h2 : a2 < 2 ^ N := hva 2 (by decide); have h3 : a3 < 2 ^ N := hva 3 (by decide)
  have h4 : a4 < 2 ^ N := hva 4 (by decide)
  simp only [sq5KList, mul5KList]
  rw [sq3K_eq h0 h1 h2, sq2K_eq h3 h4, sq3K_eq (addN_lt h0 h3) (addN_lt h1 h4) h2]


theorem sq6KList_eq {N : ℕ} {a : List ℕ} (ha : a.length = 6) (hva : ∀ i < 6, a.getD i 0 < 2 ^ N) :
    sq6KList (2 ^ N) (2 ^ N - 1) a = mul6KList (2 ^ N) (2 ^ N - 1) a a := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha
  have h0 : a0 < 2 ^ N := hva 0 (by decide); have h1 : a1 < 2 ^ N := hva 1 (by decide)
  have h2 : a2 < 2 ^ N := hva 2 (by decide); have h3 : a3 < 2 ^ N := hva 3 (by decide)
  have h4 : a4 < 2 ^ N := hva 4 (by decide); have h5 : a5 < 2 ^ N := hva 5 (by decide)
  simp only [sq6KList, mul6KList]
  rw [sq3K_eq h0 h1 h2, sq3K_eq h3 h4 h5, sq3K_eq (addN_lt h0 h3) (addN_lt h1 h4) (addN_lt h2 h5)]


theorem polySqDouble_eq {h N : ℕ} {fsq : List ℕ → List ℕ} {fmul : List ℕ → List ℕ → List ℕ}
    (hfn : ∀ x : List ℕ, x.length = h → (∀ i < h, x.getD i 0 < 2 ^ N) → fsq x = fmul x x)
    {a : List ℕ} (ha : a.length = 2 * h) (hva : ∀ i < 2 * h, a.getD i 0 < 2 ^ N) :
    polySqDouble (2 ^ N) h fsq a = polyMulDouble (2 ^ N) h fmul a a := by
  have hL_len : (a.take h).length = h := by simp [ha]; omega
  have hH_len : (a.drop h).length = h := by simp [ha]; omega
  have hL_v : ∀ i < h, (a.take h).getD i 0 < 2 ^ N := fun i hi => by rw [getD_take_lt hi]; exact hva i (by omega)
  have hH_v : ∀ i < h, (a.drop h).getD i 0 < 2 ^ N := fun i hi => by rw [getD_drop_eq]; exact hva (h + i) (by omega)
  have hS_len : (List.zipWith (addN (2 ^ N)) (a.take h) (a.drop h)).length = h := by simp [hL_len, hH_len]
  have hS_v : ∀ i < h, (List.zipWith (addN (2 ^ N)) (a.take h) (a.drop h)).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN hL_len hH_len hi]; exact addN_lt (hL_v i hi) (hH_v i hi)
  unfold polySqDouble polyMulDouble
  dsimp only
  rw [hfn _ hL_len hL_v, hfn _ hH_len hH_v, hfn _ hS_len hS_v]


theorem polySqOdd_eq {h N : ℕ} {fsqH fsqL : List ℕ → List ℕ} {fmulH fmulL : List ℕ → List ℕ → List ℕ}
    (hh : 2 ≤ h)
    (hfnH : ∀ x : List ℕ, x.length = h → (∀ i < h, x.getD i 0 < 2 ^ N) → fsqH x = fmulH x x)
    (hfnL : ∀ x : List ℕ, x.length = h - 1 → (∀ i < h - 1, x.getD i 0 < 2 ^ N) → fsqL x = fmulL x x)
    {a : List ℕ} (ha : a.length = 2 * h - 1) (hva : ∀ i < 2 * h - 1, a.getD i 0 < 2 ^ N) :
    polySqOdd (2 ^ N) h fsqH fsqL a = polyMulOdd (2 ^ N) h fmulH fmulL a a := by
  have hL_len : (a.take h).length = h := by simp [ha]; omega
  have hH_len : (a.drop h).length = h - 1 := by simp [ha]; omega
  have hL_v : ∀ i < h, (a.take h).getD i 0 < 2 ^ N := fun i hi => by rw [getD_take_lt hi]; exact hva i (by omega)
  have hH_v : ∀ i < h - 1, (a.drop h).getD i 0 < 2 ^ N := fun i hi => by rw [getD_drop_eq]; exact hva (h + i) (by omega)
  have hHp_len : (a.drop h ++ [0]).length = h := by simp [hH_len]; omega
  have hHp_v : ∀ i < h, (a.drop h ++ [0]).getD i 0 < 2 ^ N := fun i hi => by
    by_cases hlt : i < h - 1
    · rw [List.getD_eq_getElem _ _ (by simp [hH_len]; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]; exact hH_v i hlt
    · rw [List.getD_eq_getElem _ _ (by simp [hH_len]; omega), List.getElem_append_right (by omega)]
      have : i - (a.drop h).length = 0 := by omega
      simp [this, Nat.two_pow_pos]
  have hS_len : (List.zipWith (addN (2 ^ N)) (a.take h) (a.drop h ++ [0])).length = h := by simp [hL_len, hHp_len]
  have hS_v : ∀ i < h, (List.zipWith (addN (2 ^ N)) (a.take h) (a.drop h ++ [0])).getD i 0 < 2 ^ N := fun i hi => by
    rw [getD_zipWith_addN hL_len hHp_len hi]; exact addN_lt (hL_v i hi) (hHp_v i hi)
  unfold polySqOdd polyMulOdd
  dsimp only
  rw [hfnH _ hL_len hL_v, hfnL _ hH_len hH_v, hfnH _ hS_len hS_v]


theorem polySqKron_eq_mul {m N S : ℕ} {a : List ℕ} (ha : a.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) :
    polySqKron m S (2 ^ N - 1) a = polyMulKron m S (2 ^ N - 1) a a := by
  have hcap : 2 ^ N - 1 + 1 = 2 ^ N := Nat.sub_add_cancel (Nat.two_pow_pos N)
  by_cases h3 : m = 3
  · subst h3; rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at ha
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide)
    change sq3List (2 ^ N - 1 + 1) (2 ^ N - 1) [a0, a1, a2] = mul3List (2 ^ N - 1 + 1) (2 ^ N - 1) [a0, a1, a2] [a0, a1, a2]
    rw [hcap]; dsimp only [sq3List, mul3List]; rw [sq3K_eq ha0 ha1 ha2]
  by_cases h4 : m = 4
  · subst h4; rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at ha
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide); have ha3 : a3 < 2 ^ N := hva 3 (by decide)
    change sq4List (2 ^ N - 1 + 1) (2 ^ N - 1) [a0, a1, a2, a3] = mul4List (2 ^ N - 1 + 1) (2 ^ N - 1) [a0, a1, a2, a3] [a0, a1, a2, a3]
    rw [hcap]; dsimp only [sq4List, mul4List]; rw [sq4K_eq ha0 ha1 ha2 ha3]
  by_cases h5 : m = 5
  · subst h5; change sq5KList (2 ^ N - 1 + 1) (2 ^ N - 1) a = mul5KList (2 ^ N - 1 + 1) (2 ^ N - 1) a a
    rw [hcap]; exact sq5KList_eq ha hva
  by_cases h6 : m = 6
  · subst h6; change sq6KList (2 ^ N - 1 + 1) (2 ^ N - 1) a = mul6KList (2 ^ N - 1 + 1) (2 ^ N - 1) a a
    rw [hcap]; exact sq6KList_eq ha hva
  by_cases h10 : m = 10
  · subst h10; change polySqDouble (2 ^ N - 1 + 1) 5 (sq5KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a = polyMulDouble (2 ^ N - 1 + 1) 5 (mul5KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a a
    rw [hcap]; exact polySqDouble_eq (fun _ hx hv => sq5KList_eq hx hv) ha hva
  by_cases h11 : m = 11
  · subst h11; change polySqOdd (2 ^ N - 1 + 1) 6 (sq6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) (sq5KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a = polyMulOdd (2 ^ N - 1 + 1) 6 (mul6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) (mul5KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a a
    rw [hcap]; exact polySqOdd_eq (by decide) (fun _ hx hv => sq6KList_eq hx hv) (fun _ hx hv => sq5KList_eq hx hv) ha hva
  by_cases h12 : m = 12
  · subst h12; change polySqDouble (2 ^ N - 1 + 1) 6 (sq6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a = polyMulDouble (2 ^ N - 1 + 1) 6 (mul6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) a a
    rw [hcap]; exact polySqDouble_eq (fun _ hx hv => sq6KList_eq hx hv) ha hva
  by_cases h22 : m = 22
  · subst h22; change polySqDouble (2 ^ N - 1 + 1) 11 (polySqOdd (2 ^ N - 1 + 1) 6 (sq6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) (sq5KList (2 ^ N - 1 + 1) (2 ^ N - 1))) a = polyMulDouble (2 ^ N - 1 + 1) 11 (polyMulOdd (2 ^ N - 1 + 1) 6 (mul6KList (2 ^ N - 1 + 1) (2 ^ N - 1)) (mul5KList (2 ^ N - 1 + 1) (2 ^ N - 1))) a a
    rw [hcap]; exact polySqDouble_eq (fun _ hx hv => polySqOdd_eq (by decide) (fun _ hx' hv' => sq6KList_eq hx' hv') (fun _ hx' hv' => sq5KList_eq hx' hv') hx hv) ha hva
  · unfold polySqKron; dsimp only; split <;> first | contradiction | rfl


theorem mulDeg1_ok {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G)
    {p0 p1 q0 q1 : α} {P0 P1 Q0 Q1 : ι → ZMod (2 ^ N)}
    (hp0 : S.valid p0) (hp1 : S.valid p1) (hq0 : S.valid q0) (hq1 : S.valid q1)
    (hrp0 : S.rep p0 P0) (hrp1 : S.rep p1 P1) (hrq0 : S.rep q0 Q0) (hrq1 : S.rep q1 Q1) :
    let r := mulDeg1 G.ops p0 p1 q0 q1
    (S.valid r.1 ∧ S.valid r.2.1 ∧ S.valid r.2.2) ∧
    S.rep r.1 (M P0 Q0) ∧
    S.rep r.2.1 (fun j => M P0 Q1 j + M P1 Q0 j) ∧
    S.rep r.2.2 (M P1 Q1) := by
  have ht0 := S.okMul hp0 hq0 hrp0 hrq0
  have ht2 := S.okMul hp1 hq1 hrp1 hrq1
  have hsp := S.okAdd hp0 hp1 hrp0 hrp1
  have hsq := S.okAdd hq0 hq1 hrq0 hrq1
  have hts := S.okMul hsp.1 hsq.1 hsp.2 hsq.2
  have hm1 := S.okSub hts.1 ht0.1 hts.2 ht0.2
  have hm2 := S.okSub hm1.1 ht2.1 hm1.2 ht2.2
  refine ⟨⟨ht0.1, hm2.1, ht2.1⟩, ht0.2, S.rep_congr (fun j => ?_) hm2.2, ht2.2⟩
  simp only [hM.blAddL, hM.blAddR]; ring


theorem neg4Mul_ok {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G)
    {a b : α × α × α × α} {A0 A1 A2 A3 B0 B1 B2 B3 : ι → ZMod (2 ^ N)}
    (ha : S.valid a.1 ∧ S.valid a.2.1 ∧ S.valid a.2.2.1 ∧ S.valid a.2.2.2)
    (hb : S.valid b.1 ∧ S.valid b.2.1 ∧ S.valid b.2.2.1 ∧ S.valid b.2.2.2)
    (hra : S.rep a.1 A0 ∧ S.rep a.2.1 A1 ∧ S.rep a.2.2.1 A2 ∧ S.rep a.2.2.2 A3)
    (hrb : S.rep b.1 B0 ∧ S.rep b.2.1 B1 ∧ S.rep b.2.2.1 B2 ∧ S.rep b.2.2.2 B3) :
    let r := neg4Mul G.ops a b
    (S.valid r.1 ∧ S.valid r.2.1 ∧ S.valid r.2.2.1 ∧ S.valid r.2.2.2) ∧
    S.rep r.1 (fun j => M A0 B0 j - M A1 B3 j - M A2 B2 j - M A3 B1 j) ∧
    S.rep r.2.1 (fun j => M A0 B1 j + M A1 B0 j - M A2 B3 j - M A3 B2 j) ∧
    S.rep r.2.2.1 (fun j => M A0 B2 j + M A1 B1 j + M A2 B0 j - M A3 B3 j) ∧
    S.rep r.2.2.2 (fun j => M A0 B3 j + M A1 B2 j + M A2 B1 j + M A3 B0 j) := by
  have hu := mulDeg1_ok hM S ha.1 ha.2.1 hb.1 hb.2.1 hra.1 hra.2.1 hrb.1 hrb.2.1
  have hv := mulDeg1_ok hM S ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 hra.2.2.1 hra.2.2.2 hrb.2.2.1 hrb.2.2.2
  have ha02 := S.okAdd ha.1 ha.2.2.1 hra.1 hra.2.2.1
  have ha13 := S.okAdd ha.2.1 ha.2.2.2 hra.2.1 hra.2.2.2
  have hb02 := S.okAdd hb.1 hb.2.2.1 hrb.1 hrb.2.2.1
  have hb13 := S.okAdd hb.2.1 hb.2.2.2 hrb.2.1 hrb.2.2.2
  have hw := mulDeg1_ok hM S ha02.1 ha13.1 hb02.1 hb13.1 ha02.2 ha13.2 hb02.2 hb13.2
  have hm0a := S.okSub hw.1.1 hu.1.1 hw.2.1 hu.2.1
  have hm0  := S.okSub hm0a.1 hv.1.1 hm0a.2 hv.2.1
  have hm1a := S.okSub hw.1.2.1 hu.1.2.1 hw.2.2.1 hu.2.2.1
  have hm1  := S.okSub hm1a.1 hv.1.2.1 hm1a.2 hv.2.2.1
  have hm2a := S.okSub hw.1.2.2 hu.1.2.2 hw.2.2.2 hu.2.2.2
  have hm2  := S.okSub hm2a.1 hv.1.2.2 hm2a.2 hv.2.2.2
  have hc0a := S.okSub hu.1.1 hm2.1 hu.2.1 hm2.2
  have hc0  := S.okSub hc0a.1 hv.1.1 hc0a.2 hv.2.1
  have hc1  := S.okSub hu.1.2.1 hv.1.2.1 hu.2.2.1 hv.2.2.1
  have hc2a := S.okAdd hu.1.2.2 hm0.1 hu.2.2.2 hm0.2
  have hc2  := S.okSub hc2a.1 hv.1.2.2 hc2a.2 hv.2.2.2
  refine ⟨⟨hc0.1, hc1.1, hc2.1, hm1.1⟩,
    S.rep_congr (fun j => ?_) hc0.2,
    S.rep_congr (fun j => ?_) hc1.2,
    S.rep_congr (fun j => ?_) hc2.2,
    S.rep_congr (fun j => ?_) hm1.2⟩
  · simp only [hM.blAddL, hM.blAddR]; ring
  · ring
  · simp only [hM.blAddL, hM.blAddR]; ring
  · simp only [hM.blAddL, hM.blAddR]; ring



theorem neg4Sq_ok {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G)
    {a : α × α × α × α} {A0 A1 A2 A3 : ι → ZMod (2 ^ N)}
    (ha : S.valid a.1 ∧ S.valid a.2.1 ∧ S.valid a.2.2.1 ∧ S.valid a.2.2.2)
    (hra : S.rep a.1 A0 ∧ S.rep a.2.1 A1 ∧ S.rep a.2.2.1 A2 ∧ S.rep a.2.2.2 A3) :
    let r := neg4Sq G.ops a
    (S.valid r.1 ∧ S.valid r.2.1 ∧ S.valid r.2.2.1 ∧ S.valid r.2.2.2) ∧
    S.rep r.1 (fun j => M A0 A0 j - M A1 A3 j - M A2 A2 j - M A3 A1 j) ∧
    S.rep r.2.1 (fun j => M A0 A1 j + M A1 A0 j - M A2 A3 j - M A3 A2 j) ∧
    S.rep r.2.2.1 (fun j => M A0 A2 j + M A1 A1 j + M A2 A0 j - M A3 A3 j) ∧
    S.rep r.2.2.2 (fun j => M A0 A3 j + M A1 A2 j + M A2 A1 j + M A3 A0 j) := by
  have hs02 := S.okAdd ha.1 ha.2.2.1 hra.1 hra.2.2.1
  have hd02 := S.okSub ha.1 ha.2.2.1 hra.1 hra.2.2.1
  have hs13 := S.okAdd ha.2.1 ha.2.2.2 hra.2.1 hra.2.2.2
  have hd13 := S.okSub ha.2.1 ha.2.2.2 hra.2.1 hra.2.2.2
  have hrA := S.okMul hs02.1 hd02.1 hs02.2 hd02.2
  have hp02 := S.okMul ha.1 ha.2.2.1 hra.1 hra.2.2.1
  have hiA := S.okAdd hp02.1 hp02.1 hp02.2 hp02.2
  have hrB := S.okMul hs13.1 hd13.1 hs13.2 hd13.2
  have hp13 := S.okMul ha.2.1 ha.2.2.2 hra.2.1 hra.2.2.2
  have hiB := S.okAdd hp13.1 hp13.1 hp13.2 hp13.2
  have hab0 := S.okMul ha.1 ha.2.1 hra.1 hra.2.1
  have hab2 := S.okMul ha.2.2.1 ha.2.2.2 hra.2.2.1 hra.2.2.2
  have habs := S.okMul hs02.1 hs13.1 hs02.2 hs13.2
  have hrAB := S.okSub hab0.1 hab2.1 hab0.2 hab2.2
  have hiAB0 := S.okSub habs.1 hab0.1 habs.2 hab0.2
  have hiAB := S.okSub hiAB0.1 hab2.1 hiAB0.2 hab2.2
  have hc0 := S.okSub hrA.1 hiB.1 hrA.2 hiB.2
  have hc1 := S.okAdd hrAB.1 hrAB.1 hrAB.2 hrAB.2
  have hc2 := S.okAdd hiA.1 hrB.1 hiA.2 hrB.2
  have hc3 := S.okAdd hiAB.1 hiAB.1 hiAB.2 hiAB.2
  refine ⟨⟨hc0.1, hc1.1, hc2.1, hc3.1⟩,
    S.rep_congr (fun j => ?_) hc0.2,
    S.rep_congr (fun j => ?_) hc1.2,
    S.rep_congr (fun j => ?_) hc2.2,
    S.rep_congr (fun j => ?_) hc3.2⟩
  · simp only [hM.blAddL, hM.blSubL, hM.blSubR]; rw [hM.comm A2 A0 j, hM.comm A3 A1 j]; ring
  · rw [hM.comm A1 A0 j, hM.comm A3 A2 j]; ring
  · simp only [hM.blAddL, hM.blSubL, hM.blSubR]; rw [hM.comm A2 A0 j, hM.comm A3 A1 j]; ring
  · simp only [hM.blAddL, hM.blAddR]; rw [hM.comm A2 A1 j, hM.comm A3 A0 j]; ring


noncomputable def mulNeg4 {ι R : Type} [CommRing R] (M : (ι → R) → (ι → R) → (ι → R))
    (F G : ℕ × ι → R) (p : ℕ × ι) : R :=
  if p.1 = 0 then M (fun j => F (0, j)) (fun j => G (0, j)) p.2 - M (fun j => F (1, j)) (fun j => G (3, j)) p.2 - M (fun j => F (2, j)) (fun j => G (2, j)) p.2 - M (fun j => F (3, j)) (fun j => G (1, j)) p.2
  else if p.1 = 1 then M (fun j => F (0, j)) (fun j => G (1, j)) p.2 + M (fun j => F (1, j)) (fun j => G (0, j)) p.2 - M (fun j => F (2, j)) (fun j => G (3, j)) p.2 - M (fun j => F (3, j)) (fun j => G (2, j)) p.2
  else if p.1 = 2 then M (fun j => F (0, j)) (fun j => G (2, j)) p.2 + M (fun j => F (1, j)) (fun j => G (1, j)) p.2 + M (fun j => F (2, j)) (fun j => G (0, j)) p.2 - M (fun j => F (3, j)) (fun j => G (3, j)) p.2
  else M (fun j => F (0, j)) (fun j => G (3, j)) p.2 + M (fun j => F (1, j)) (fun j => G (2, j)) p.2 + M (fun j => F (2, j)) (fun j => G (1, j)) p.2 + M (fun j => F (3, j)) (fun j => G (0, j)) p.2


noncomputable def liftNeg4Spec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 4 ∧ dom p.2) (mulNeg4 M) (liftNeg4 G) where
  valid x := S.valid x.1 ∧ S.valid x.2.1 ∧ S.valid x.2.2.1 ∧ S.valid x.2.2.2
  rep x F :=
    S.rep x.1 (fun j => F (0, j)) ∧ S.rep x.2.1 (fun j => F (1, j)) ∧
    S.rep x.2.2.1 (fun j => F (2, j)) ∧ S.rep x.2.2.2 (fun j => F (3, j))
  rep_congr h hr := ⟨S.rep_congr (fun j => h (0, j)) hr.1, S.rep_congr (fun j => h (1, j)) hr.2.1,
    S.rep_congr (fun j => h (2, j)) hr.2.2.1, S.rep_congr (fun j => h (3, j)) hr.2.2.2⟩
  okAdd hx hy hrx hry :=
    let a0 := S.okAdd hx.1 hy.1 hrx.1 hry.1
    let a1 := S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1
    let a2 := S.okAdd hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1
    let a3 := S.okAdd hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2
    ⟨⟨a0.1, a1.1, a2.1, a3.1⟩, a0.2, a1.2, a2.2, a3.2⟩
  okSub hx hy hrx hry :=
    let s0 := S.okSub hx.1 hy.1 hrx.1 hry.1
    let s1 := S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1
    let s2 := S.okSub hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1
    let s3 := S.okSub hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2
    ⟨⟨s0.1, s1.1, s2.1, s3.1⟩, s0.2, s1.2, s2.2, s3.2⟩
  okMul hx hy hrx hry :=
    let r := neg4Mul_ok hM S hx hy hrx hry
    ⟨r.1, S.rep_congr (fun j => by simp [mulNeg4]) r.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.2.2⟩
  okSq hx hrx :=
    let r := neg4Sq_ok hM S hx hrx
    ⟨r.1, S.rep_congr (fun j => by simp [mulNeg4]) r.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.2.1,
      S.rep_congr (fun j => by simp [mulNeg4]) r.2.2.2.2⟩
  scaleO_pos := S.scaleO_pos
  scaleO_odd := S.scaleO_odd
  fwd_ok := by
    intro f F hf
    have h0 : (0 : ℕ) < 4 := by decide
    have h1 : (1 : ℕ) < 4 := by decide
    have h2 : (2 : ℕ) < 4 := by decide
    have h3 : (3 : ℕ) < 4 := by decide
    have f0 := S.fwd_ok (fun j hj => hf (0, j) ⟨h0, hj⟩)
    have f1 := S.fwd_ok (fun j hj => hf (1, j) ⟨h1, hj⟩)
    have f2 := S.fwd_ok (fun j hj => hf (2, j) ⟨h2, hj⟩)
    have f3 := S.fwd_ok (fun j hj => hf (3, j) ⟨h3, hj⟩)
    exact ⟨⟨f0.1, f1.1, f2.1, f3.1⟩, f0.2, f1.2, f2.2, f3.2⟩
  inv_ok := by
    rintro x F ⟨v, j⟩ hx hrx ⟨hv, hj⟩
    dsimp only [liftNeg4]
    interval_cases v
    · simp only [↓reduceIte]; exact S.inv_ok hx.1 hrx.1 hj
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact S.inv_ok hx.2.1 hrx.2.1 hj
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact S.inv_ok hx.2.2.1 hrx.2.2.1 hj
    · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact S.inv_ok hx.2.2.2 hrx.2.2.2 hj


theorem prodCyc8_even_eq {ι : Type} {N : ℕ}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))} (hM : Bilin M)
    (F H : ℕ × ι → ZMod (2 ^ N)) (i : ℕ) (hi : i < 4) (j : ι) :
    prodCyc 4 M (fun p => F (p.1, p.2) + F (p.1 + 4, p.2)) (fun p => H (p.1, p.2) + H (p.1 + 4, p.2)) (i, j) =
    prodCyc 8 M F H (i, j) + prodCyc 8 M F H (i + 4, j) := by
  interval_cases i <;>
  · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num; simp only [hM.blAddL, hM.blAddR]; ring


theorem prodCyc8_odd_eq {ι : Type} {N : ℕ}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))} (hM : Bilin M)
    (F H : ℕ × ι → ZMod (2 ^ N)) (i : ℕ) (hi : i < 4) (j : ι) :
    mulNeg4 M (fun p => F (p.1, p.2) - F (p.1 + 4, p.2)) (fun p => H (p.1, p.2) - H (p.1 + 4, p.2)) (i, j) =
    prodCyc 8 M F H (i, j) - prodCyc 8 M F H (i + 4, j) := by
  interval_cases i <;>
  · simp only [mulNeg4, prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    norm_num; simp only [hM.blSubL, hM.blSubR]; ring


noncomputable def liftC8Spec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 8 ∧ dom p.2) (prodCyc 8 M) (liftC8 G) :=
  let SE := liftC4Spec hM S
  { valid := fun x => SE.valid x.1 ∧ S.valid x.2.1 ∧ S.valid x.2.2.1 ∧ S.valid x.2.2.2.1 ∧ S.valid x.2.2.2.2
    rep := fun x F =>
      SE.rep x.1 (fun p => F (p.1, p.2) + F (p.1 + 4, p.2)) ∧
      S.rep x.2.1 (fun j => F (0, j) - F (4, j)) ∧
      S.rep x.2.2.1 (fun j => F (1, j) - F (5, j)) ∧
      S.rep x.2.2.2.1 (fun j => F (2, j) - F (6, j)) ∧
      S.rep x.2.2.2.2 (fun j => F (3, j) - F (7, j))
    rep_congr := fun h hx =>
      ⟨SE.rep_congr (fun p => by rw [h, h]) hx.1,
       S.rep_congr (fun j => by rw [h, h]) hx.2.1,
       S.rep_congr (fun j => by rw [h, h]) hx.2.2.1,
       S.rep_congr (fun j => by rw [h, h]) hx.2.2.2.1,
       S.rep_congr (fun j => by rw [h, h]) hx.2.2.2.2⟩
    okAdd := fun hx hy hrx hry => by
      have he := SE.okAdd hx.1 hy.1 hrx.1 hry.1
      have h0 := S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1
      have h1 := S.okAdd hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1
      have h2 := S.okAdd hx.2.2.2.1 hy.2.2.2.1 hrx.2.2.2.1 hry.2.2.2.1
      have h3 := S.okAdd hx.2.2.2.2 hy.2.2.2.2 hrx.2.2.2.2 hry.2.2.2.2
      exact ⟨⟨he.1, h0.1, h1.1, h2.1, h3.1⟩,
        SE.rep_congr (fun p => by dsimp only; ring) he.2,
        S.rep_congr (fun j => by ring) h0.2,
        S.rep_congr (fun j => by ring) h1.2,
        S.rep_congr (fun j => by ring) h2.2,
        S.rep_congr (fun j => by ring) h3.2⟩
    okSub := fun hx hy hrx hry => by
      have he := SE.okSub hx.1 hy.1 hrx.1 hry.1
      have h0 := S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1
      have h1 := S.okSub hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1
      have h2 := S.okSub hx.2.2.2.1 hy.2.2.2.1 hrx.2.2.2.1 hry.2.2.2.1
      have h3 := S.okSub hx.2.2.2.2 hy.2.2.2.2 hrx.2.2.2.2 hry.2.2.2.2
      exact ⟨⟨he.1, h0.1, h1.1, h2.1, h3.1⟩,
        SE.rep_congr (fun p => by dsimp only; ring) he.2,
        S.rep_congr (fun j => by ring) h0.2,
        S.rep_congr (fun j => by ring) h1.2,
        S.rep_congr (fun j => by ring) h2.2,
        S.rep_congr (fun j => by ring) h3.2⟩
    okMul := fun {x y F H} hx hy hrx hry => by
      have he := SE.okMul hx.1 hy.1 hrx.1 hry.1
      have ho := neg4Mul_ok hM S hx.2 hy.2 hrx.2 hry.2
      refine ⟨⟨he.1, ho.1⟩,
        ⟨S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F H 0 (by decide), prodCyc8_even_eq hM F H 1 (by decide), prodCyc8_even_eq hM F H 2 (by decide), prodCyc8_even_eq hM F H 3 (by decide)]) he.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F H 0 (by decide), prodCyc8_even_eq hM F H 1 (by decide), prodCyc8_even_eq hM F H 2 (by decide), prodCyc8_even_eq hM F H 3 (by decide)]) he.2.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F H 0 (by decide), prodCyc8_even_eq hM F H 2 (by decide)]) he.2.2.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F H 1 (by decide), prodCyc8_even_eq hM F H 3 (by decide)]) he.2.2.2.2⟩,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.2.2⟩
    okSq := fun {x F} hx hrx => by
      have he := SE.okSq hx.1 hrx.1
      have ho := neg4Sq_ok hM S hx.2 hrx.2
      refine ⟨⟨he.1, ho.1⟩,
        ⟨S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F F 0 (by decide), prodCyc8_even_eq hM F F 1 (by decide), prodCyc8_even_eq hM F F 2 (by decide), prodCyc8_even_eq hM F F 3 (by decide)]) he.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F F 0 (by decide), prodCyc8_even_eq hM F F 1 (by decide), prodCyc8_even_eq hM F F 2 (by decide), prodCyc8_even_eq hM F F 3 (by decide)]) he.2.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F F 0 (by decide), prodCyc8_even_eq hM F F 2 (by decide)]) he.2.2.2.1,
         S.rep_congr (fun j => by simp only [prodCyc8_even_eq hM F F 1 (by decide), prodCyc8_even_eq hM F F 3 (by decide)]) he.2.2.2.2⟩,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.2.1,
        S.rep_congr (fun j => by simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; simp only [hM.blSubL, hM.blSubR]; ring) ho.2.2.2.2⟩
    scaleO_pos := S.scaleO_pos
    scaleO_odd := S.scaleO_odd
    fwd_ok := fun {f} {F} hf => by
      have h0 := S.fwd_ok (fun j hj => hf (0, j) ⟨by omega, hj⟩)
      have h1 := S.fwd_ok (fun j hj => hf (1, j) ⟨by omega, hj⟩)
      have h2 := S.fwd_ok (fun j hj => hf (2, j) ⟨by omega, hj⟩)
      have h3 := S.fwd_ok (fun j hj => hf (3, j) ⟨by omega, hj⟩)
      have h4 := S.fwd_ok (fun j hj => hf (4, j) ⟨by omega, hj⟩)
      have h5 := S.fwd_ok (fun j hj => hf (5, j) ⟨by omega, hj⟩)
      have h6 := S.fwd_ok (fun j hj => hf (6, j) ⟨by omega, hj⟩)
      have h7 := S.fwd_ok (fun j hj => hf (7, j) ⟨by omega, hj⟩)
      have e0 := S.okAdd h0.1 h4.1 h0.2 h4.2; have e1 := S.okAdd h1.1 h5.1 h1.2 h5.2
      have e2 := S.okAdd h2.1 h6.1 h2.2 h6.2; have e3 := S.okAdd h3.1 h7.1 h3.2 h7.2
      have s0 := S.okAdd e0.1 e2.1 e0.2 e2.2; have s1 := S.okAdd e1.1 e3.1 e1.2 e3.2
      have p0 := S.okAdd s0.1 s1.1 s0.2 s1.2; have p1 := S.okSub s0.1 s1.1 s0.2 s1.2
      have p2 := S.okSub e0.1 e2.1 e0.2 e2.2; have p3 := S.okSub e1.1 e3.1 e1.2 e3.2
      have o0 := S.okSub h0.1 h4.1 h0.2 h4.2; have o1 := S.okSub h1.1 h5.1 h1.2 h5.2
      have o2 := S.okSub h2.1 h6.1 h2.2 h6.2; have o3 := S.okSub h3.1 h7.1 h3.2 h7.2
      exact ⟨⟨⟨p0.1, p1.1, p2.1, p3.1⟩, o0.1, o1.1, o2.1, o3.1⟩,
        ⟨p0.2, p1.2, p2.2, p3.2⟩, o0.2, o1.2, o2.2, o3.2⟩
    inv_ok := fun {x F p} hx hrx hp => by
      rcases p with ⟨i, j⟩; rcases hp with ⟨hi, hj⟩
      dsimp only [liftC8, c4InvElem]
      have hadd := S.okAdd hx.1.1 hx.1.2.1 hrx.1.1 hrx.1.2.1
      have hsub := S.okSub hx.1.1 hx.1.2.1 hrx.1.1 hrx.1.2.1
      have h221 := S.okAdd hx.1.2.2.1 hx.1.2.2.1 hrx.1.2.2.1 hrx.1.2.2.1
      have h222 := S.okAdd hx.1.2.2.2 hx.1.2.2.2 hrx.1.2.2.2 hrx.1.2.2.2
      have ho02 := S.okAdd hx.2.1 hx.2.1 hrx.2.1 hrx.2.1; have ho04 := S.okAdd ho02.1 ho02.1 ho02.2 ho02.2
      have ho12 := S.okAdd hx.2.2.1 hx.2.2.1 hrx.2.2.1 hrx.2.2.1; have ho14 := S.okAdd ho12.1 ho12.1 ho12.2 ho12.2
      have ho22 := S.okAdd hx.2.2.2.1 hx.2.2.2.1 hrx.2.2.2.1 hrx.2.2.2.1; have ho24 := S.okAdd ho22.1 ho22.1 ho22.2 ho22.2
      have ho32 := S.okAdd hx.2.2.2.2 hx.2.2.2.2 hrx.2.2.2.2 hrx.2.2.2.2; have ho34 := S.okAdd ho32.1 ho32.1 ho32.2 ho32.2
      have he0 := S.okAdd hadd.1 h221.1 hadd.2 h221.2
      have he1 := S.okAdd hsub.1 h222.1 hsub.2 h222.2
      have he2 := S.okSub hadd.1 h221.1 hadd.2 h221.2
      have he3 := S.okSub hsub.1 h222.1 hsub.2 h222.2
      have hsc : ((2 ^ (G.scale2 + 3) * G.scaleO : ℕ) : ZMod (2 ^ N)) =
          ((2 ^ G.scale2 * G.scaleO : ℕ) : ZMod (2 ^ N)) * 8 := by
        rw [Nat.pow_add]; push_cast; ring
      interval_cases i
      · simp only [Nat.zero_mod, ↓reduceIte, show (0 : ℕ) < 4 by decide]
        have hf := S.okAdd he0.1 ho04.1 he0.2 ho04.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 1 % 4 = 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) < 4 by decide]
        have hf := S.okAdd he1.1 ho14.1 he1.2 ho14.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 2 % 4 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (2 : ℕ) < 4 by decide]
        have hf := S.okAdd he2.1 ho24.1 he2.2 ho24.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 3 % 4 = 3 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show (3 : ℕ) < 4 by decide]
        have hf := S.okAdd he3.1 ho34.1 he3.2 ho34.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 4 % 4 = 0 by decide, ↓reduceIte, show ¬(4 : ℕ) < 4 by decide]
        have hf := S.okSub he0.1 ho04.1 he0.2 ho04.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 5 % 4 = 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show ¬(5 : ℕ) < 4 by decide]
        have hf := S.okSub he1.1 ho14.1 he1.2 ho14.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 6 % 4 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show ¬(6 : ℕ) < 4 by decide]
        have hf := S.okSub he2.1 ho24.1 he2.2 ho24.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring
      · simp only [show 7 % 4 = 3 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬(7 : ℕ) < 4 by decide]
        have hf := S.okSub he3.1 ho34.1 he3.2 ho34.2
        have hinv := S.inv_ok hf.1 hf.2 hj
        refine ⟨hinv.1, ?_⟩; rw [hinv.2, hsc]; ring }


theorem c9_mul_part {N : ℕ} {x y : C9St} {F G : ℕ → ZMod (2 ^ N)}
    (hvx : x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2 < 2 ^ N ∧
           x.2.1.length = 3 ∧ x.2.2.length = 3 ∧
           (∀ j < 3, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.getD j 0 < 2 ^ N))
    (hvy : y.1.1 < 2 ^ N ∧ y.1.2.1 < 2 ^ N ∧ y.1.2.2 < 2 ^ N ∧
           y.2.1.length = 3 ∧ y.2.2.length = 3 ∧
           (∀ j < 3, y.2.1.getD j 0 < 2 ^ N ∧ y.2.2.getD j 0 < 2 ^ N))
    (hrx : (x.1.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) + (F 1 + F 4 + F 7) + (F 2 + F 5 + F 8) ∧
           (x.1.2.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) - (F 2 + F 5 + F 8) ∧
           (x.1.2.2 : ZMod (2 ^ N)) = (F 1 + F 4 + F 7) - (F 2 + F 5 + F 8) ∧
           ∀ j < 3, (x.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 6) ∧
                    (x.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 3) - F (j + 6))
    (hry : (y.1.1 : ZMod (2 ^ N)) = (G 0 + G 3 + G 6) + (G 1 + G 4 + G 7) + (G 2 + G 5 + G 8) ∧
           (y.1.2.1 : ZMod (2 ^ N)) = (G 0 + G 3 + G 6) - (G 2 + G 5 + G 8) ∧
           (y.1.2.2 : ZMod (2 ^ N)) = (G 1 + G 4 + G 7) - (G 2 + G 5 + G 8) ∧
           ∀ j < 3, (y.2.1.getD j 0 : ZMod (2 ^ N)) = G j - G (j + 6) ∧
                    (y.2.2.getD j 0 : ZMod (2 ^ N)) = G (j + 3) - G (j + 6)) :
    let z := (grC9 N (2 ^ N) (2 ^ N - 1)).ops.mul x y
    let H := cyc1 9 F G
    (z.1.1 < 2 ^ N ∧ z.1.2.1 < 2 ^ N ∧ z.1.2.2 < 2 ^ N ∧
     z.2.1.length = 3 ∧ z.2.2.length = 3 ∧
     ∀ j < 3, z.2.1.getD j 0 < 2 ^ N ∧ z.2.2.getD j 0 < 2 ^ N) ∧
    ((z.1.1 : ZMod (2 ^ N)) = (H 0 + H 3 + H 6) + (H 1 + H 4 + H 7) + (H 2 + H 5 + H 8) ∧
     (z.1.2.1 : ZMod (2 ^ N)) = (H 0 + H 3 + H 6) - (H 2 + H 5 + H 8) ∧
     (z.1.2.2 : ZMod (2 ^ N)) = (H 1 + H 4 + H 7) - (H 2 + H 5 + H 8) ∧
     ∀ j < 3, (z.2.1.getD j 0 : ZMod (2 ^ N)) = H j - H (j + 6) ∧
              (z.2.2.getD j 0 : ZMod (2 ^ N)) = H (j + 3) - H (j + 6)) := by
  have hS3 : 3 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
    rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
  have hsx := listAddN_spec hvx.2.2.2.1 hvx.2.2.2.2.1 (fun j hj => (hvx.2.2.2.2.2 j hj).1) (fun j hj => (hvx.2.2.2.2.2 j hj).2)
  have hsy := listAddN_spec hvy.2.2.2.1 hvy.2.2.2.2.1 (fun j hj => (hvy.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2 j hj).2)
  have hu := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hvx.2.2.2.1 hvy.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2 j hj).1)
  have hv := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hvx.2.2.2.2.1 hvy.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2 j hj).2) (fun j hj => (hvy.2.2.2.2.2 j hj).2)
  have hw := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hsx.1 hsy.1
    (fun j hj => (hsx.2 j hj).1) (fun j hj => (hsy.2 j hj).1)
  dsimp only at hu hv hw
  have hrr := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
  have h2v := listAddN_spec hv.1 hv.1 (fun k hk => (hv.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hri := listSubN_spec hwu.1 h2v.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (h2v.2 k hk).1)
  have hrrc : ∀ k < 5, ((listSubN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1)
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2)).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then
        (F i - F (i + 6)) * (G j - G (j + 6)) - (F (i + 3) - F (i + 6)) * (G (j + 3) - G (j + 6)) else 0 := by
    intro k hk; rw [(hrr.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs <;> simp only [(hrx.2.2.2 i hi').1, (hrx.2.2.2 i hi').2, (hry.2.2.2 j hj').1, (hry.2.2.2 j hj').2, sub_self]
  have hric : ∀ k < 5, ((listSubN (2 ^ N) (listSubN (2 ^ N)
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listAddN (2 ^ N) y.2.1 y.2.2))
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1))
      (listAddN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2)
        (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2))).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then
        ((F i - F (i + 6)) + (F (i + 3) - F (i + 6))) * ((G j - G (j + 6)) + (G (j + 3) - G (j + 6))) -
        (F i - F (i + 6)) * (G j - G (j + 6)) - 2 * ((F (i + 3) - F (i + 6)) * (G (j + 3) - G (j + 6))) else 0 := by
    intro k hk
    rw [(hri.2 k hk).2, (hwu.2 k hk).2, (h2v.2 k hk).2, (hw.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs
    · rw [(hsx.2 i hi').2, (hsy.2 j hj').2, (hrx.2.2.2 i hi').1, (hrx.2.2.2 i hi').2,
          (hry.2.2.2 j hj').1, (hry.2.2.2 j hj').2]; ring
    · ring
  refine ⟨⟨mulN_lt, subN_lt mulN_lt mulN_lt, subN_lt (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt),
    rfl, rfl, fun j hj => by
      interval_cases j <;> simp only [grC9, reduceX3Omega, List.getD_cons_zero, List.getD_cons_succ]
      · exact ⟨subN_lt (hrr.2 0 (by decide)).1 (hri.2 3 (by decide)).1,
               subN_lt (addN_lt (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1) (hri.2 3 (by decide)).1⟩
      · exact ⟨subN_lt (hrr.2 1 (by decide)).1 (hri.2 4 (by decide)).1,
               subN_lt (addN_lt (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1) (hri.2 4 (by decide)).1⟩
      · exact ⟨(hrr.2 2 (by decide)).1, (hri.2 2 (by decide)).1⟩⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [grC9]; rw [mulN_cast, hrx.1, hry.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · dsimp only [grC9]; rw [subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, hrx.2.1, hry.2.1, hrx.2.2.1, hry.2.2.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · dsimp only [grC9]
    rw [subN_cast (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt),
        subN_cast mulN_lt mulN_lt, addN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, mulN_cast,
        addN_cast hvx.2.1 hvx.2.2.1, addN_cast hvy.2.1 hvy.2.2.1,
        hrx.2.1, hrx.2.2.1, hry.2.1, hry.2.2.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · intro j hj
    interval_cases j <;> simp only [grC9, reduceX3Omega, List.getD_cons_zero, List.getD_cons_succ]
    · constructor
      · rw [subN_cast (hrr.2 0 (by decide)).1 (hri.2 3 (by decide)).1, hrrc 0 (by decide), hric 3 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [subN_cast (addN_lt (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1) (hri.2 3 (by decide)).1,
            addN_cast (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1,
            hric 0 (by decide), hrrc 3 (by decide), hric 3 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · constructor
      · rw [subN_cast (hrr.2 1 (by decide)).1 (hri.2 4 (by decide)).1, hrrc 1 (by decide), hric 4 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [subN_cast (addN_lt (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1) (hri.2 4 (by decide)).1,
            addN_cast (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1,
            hric 1 (by decide), hrrc 4 (by decide), hric 4 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · constructor
      · rw [hrrc 2 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [hric 2 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring


noncomputable def grC9Spec (N : ℕ) : GRSpec N (fun i => i < 9) (cyc1 9) (grC9 N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2 < 2 ^ N ∧
             x.2.1.length = 3 ∧ x.2.2.length = 3 ∧
             ∀ j < 3, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.getD j 0 < 2 ^ N
  rep x F :=
    (x.1.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) + (F 1 + F 4 + F 7) + (F 2 + F 5 + F 8) ∧
    (x.1.2.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) - (F 2 + F 5 + F 8) ∧
    (x.1.2.2 : ZMod (2 ^ N)) = (F 1 + F 4 + F 7) - (F 2 + F 5 + F 8) ∧
    ∀ j < 3, (x.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 6) ∧
             (x.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 3) - F (j + 6)
  rep_congr h hx :=
    ⟨by rw [hx.1]; simp only [h], by rw [hx.2.1]; simp only [h], by rw [hx.2.2.1]; simp only [h],
     fun j hj => ⟨by rw [(hx.2.2.2 j hj).1, h, h], by rw [(hx.2.2.2 j hj).2, h, h]⟩⟩
  okAdd hx hy hrx hry := by
    have ha1 := listAddN_spec hx.2.2.2.1 hy.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2 j hj).1)
    have ha2 := listAddN_spec hx.2.2.2.2.1 hy.2.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).2) (fun j hj => (hy.2.2.2.2.2 j hj).2)
    refine ⟨⟨addN_lt hx.1 hy.1, addN_lt hx.2.1 hy.2.1, addN_lt hx.2.2.1 hy.2.2.1, ha1.1, ha2.1,
      fun j hj => ⟨(ha1.2 j hj).1, (ha2.2 j hj).1⟩⟩,
      by dsimp [grC9]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1]; ring,
      by dsimp [grC9]; rw [addN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1]; ring,
      by dsimp [grC9]; rw [addN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC9]; rw [(ha1.2 j hj).2, (hrx.2.2.2 j hj).1, (hry.2.2.2 j hj).1]; ring,
                   by dsimp [grC9]; rw [(ha2.2 j hj).2, (hrx.2.2.2 j hj).2, (hry.2.2.2 j hj).2]; ring⟩⟩
  okSub hx hy hrx hry := by
    have hs1 := listSubN_spec hx.2.2.2.1 hy.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2 j hj).1)
    have hs2 := listSubN_spec hx.2.2.2.2.1 hy.2.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).2) (fun j hj => (hy.2.2.2.2.2 j hj).2)
    refine ⟨⟨subN_lt hx.1 hy.1, subN_lt hx.2.1 hy.2.1, subN_lt hx.2.2.1 hy.2.2.1, hs1.1, hs2.1,
      fun j hj => ⟨(hs1.2 j hj).1, (hs2.2 j hj).1⟩⟩,
      by dsimp [grC9]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1]; ring,
      by dsimp [grC9]; rw [subN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1]; ring,
      by dsimp [grC9]; rw [subN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC9]; rw [(hs1.2 j hj).2, (hrx.2.2.2 j hj).1, (hry.2.2.2 j hj).1]; ring,
                   by dsimp [grC9]; rw [(hs2.2 j hj).2, (hrx.2.2.2 j hj).2, (hry.2.2.2 j hj).2]; ring⟩⟩
  okMul hx hy hrx hry := c9_mul_part hx hy hrx hry
  okSq {x F} hx hrx := by
    have hS3 : 3 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
      rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
    have hp := hx.2.2.2.1; have hq := hx.2.2.2.2.1
    have hvp : ∀ j < 3, x.2.1.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2 j hj).1
    have hvq : ∀ j < 3, x.2.2.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2 j hj).2
    have hadd := listAddN_spec hp hq hvp hvq
    have hsub := listSubN_spec hp hq hvp hvq
    have h2p := listAddN_spec hp hp hvp hvp
    have h2pq := listSubN_spec h2p.1 hq (fun j hj => (h2p.2 j hj).1) hvq
    have hu := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hp hp hvp hvp
    have hv := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hq hq hvq hvq
    have hw := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hadd.1 hadd.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hadd.2 j hj).1)
    have hrr := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hadd.1 hsub.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hsub.2 j hj).1)
    have hri := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hq h2pq.1
      hvq (fun j hj => (h2pq.2 j hj).1)
    have hrr0 := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
    have h2v := listAddN_spec hv.1 hv.1 (fun k hk => (hv.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hri0 := listSubN_spec hwu.1 h2v.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (h2v.2 k hk).1)
    have hrr_eq : polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listSubN (2 ^ N) x.2.1 x.2.2) =
        listSubN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 x.2.1)
                         (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2) := by
      apply List.ext_getElem (hrr.1.trans hrr0.1.symm); intro k hk1 hk2
      rw [hrr.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (hrr.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hrr0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (hrr.2 k hk1).1 (hrr0.2 k hk1).1
      rw [(hrr.2 k hk1).2, (hrr0.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hcomm : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
          ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm j i]; split_ifs <;> ring
      have hexp : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then ((listAddN (2 ^ N) x.2.1 x.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) x.2.1 x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hsub.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hexp, hcomm]; ring
    have hri_eq : polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 (listSubN (2 ^ N) (listAddN (2 ^ N) x.2.1 x.2.1) x.2.2) =
        listSubN (2 ^ N) (listSubN (2 ^ N)
            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listAddN (2 ^ N) x.2.1 x.2.2))
            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 x.2.1))
          (listAddN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2)
                            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2)) := by
      apply List.ext_getElem (hri.1.trans hri0.1.symm); intro k hk1 hk2
      rw [hri.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (hri.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hri0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (hri.2 k hk1).1 (hri0.2 k hk1).1
      rw [(hri.2 k hk1).2, (hri0.2 k hk1).2, (hwu.2 k hk1).2, (h2v.2 k hk1).2,
          (hw.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hcomm : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
          ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm j i]; split_ifs <;> ring
      have hl : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) (listAddN (2 ^ N) x.2.1 x.2.1) x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          2 * (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(h2pq.2 j (mem_range.mp hj)).2, (h2p.2 j (mem_range.mp hj)).2]; ring
        · ring
      have hr : (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then ((listAddN (2 ^ N) x.2.1 x.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listAddN (2 ^ N) x.2.1 x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          ((∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
           (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0)) =
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hadd.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hl, hr, hcomm]; ring
    have hc3_re : mulN (2 ^ N - 1) (addN (2 ^ N) x.1.2.1 x.1.2.2) (subN (2 ^ N) x.1.2.1 x.1.2.2) =
        subN (2 ^ N) (mulN (2 ^ N - 1) x.1.2.1 x.1.2.1) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2) := by
      apply nat_eq_of_zmod_pow mulN_lt (subN_lt mulN_lt mulN_lt)
      rw [mulN_cast, addN_cast hx.2.1 hx.2.2.1, subN_cast hx.2.1 hx.2.2.1,
          subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast]; ring
    have hc3_im : mulN (2 ^ N - 1) x.1.2.2 (subN (2 ^ N) (addN (2 ^ N) x.1.2.1 x.1.2.1) x.1.2.2) =
        subN (2 ^ N) (subN (2 ^ N) (mulN (2 ^ N - 1) (addN (2 ^ N) x.1.2.1 x.1.2.2) (addN (2 ^ N) x.1.2.1 x.1.2.2))
            (mulN (2 ^ N - 1) x.1.2.1 x.1.2.1))
          (addN (2 ^ N) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2)) := by
      apply nat_eq_of_zmod_pow mulN_lt (subN_lt (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt))
      rw [mulN_cast, subN_cast (addN_lt hx.2.1 hx.2.1) hx.2.2.1, addN_cast hx.2.1 hx.2.1,
          subN_cast (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt), subN_cast mulN_lt mulN_lt,
          addN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, mulN_cast, addN_cast hx.2.1 hx.2.2.1]; ring
    have hsq : (grC9 N (2 ^ N) (2 ^ N - 1)).ops.sq x = (grC9 N (2 ^ N) (2 ^ N - 1)).ops.mul x x := by
      dsimp only [grC9]; rw [hc3_re, hc3_im, hrr_eq, hri_eq]
    rw [hsq]; exact c9_mul_part hx hx hrx hrx
  scaleO_pos := by show 0 < 9; decide
  scaleO_odd := by show Nat.Coprime 9 2; decide
  fwd_ok {f F} hf := by
    have hv : ∀ i < 9, f i < 2 ^ N := fun i hi => (hf i hi).1
    have hc : ∀ i < 9, (f i : ZMod (2 ^ N)) = F i := fun i hi => (hf i hi).2
    have h0 := addN_lt (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide))
    have h1 := addN_lt (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide))
    have h2 := addN_lt (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide))
    refine ⟨⟨addN_lt (addN_lt h0 h1) h2, subN_lt h0 h2, subN_lt h1 h2, rfl, rfl, fun j hj => by
      interval_cases j <;> simp only [grC9, List.getD_cons_zero, List.getD_cons_succ] <;>
        exact ⟨subN_lt (hv _ (by decide)) (hv _ (by decide)), subN_lt (hv _ (by decide)) (hv _ (by decide))⟩⟩,
      by dsimp [grC9]; rw [addN_cast (addN_lt h0 h1) h2, addN_cast h0 h1,
           addN_cast (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide)),
           addN_cast (hv 0 (by decide)) (hv 3 (by decide)),
           addN_cast (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide)),
           addN_cast (hv 1 (by decide)) (hv 4 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
           hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide)],
      by dsimp [grC9]; rw [subN_cast h0 h2,
           addN_cast (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide)),
           addN_cast (hv 0 (by decide)) (hv 3 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 0 (by decide), hc 3 (by decide), hc 6 (by decide), hc 2 (by decide), hc 5 (by decide), hc 8 (by decide)],
      by dsimp [grC9]; rw [subN_cast h1 h2,
           addN_cast (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide)),
           addN_cast (hv 1 (by decide)) (hv 4 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 1 (by decide), hc 4 (by decide), hc 7 (by decide), hc 2 (by decide), hc 5 (by decide), hc 8 (by decide)],
      fun j hj => by
        interval_cases j <;> simp only [grC9, List.getD_cons_zero, List.getD_cons_succ] <;>
          exact ⟨by rw [subN_cast (hv _ (by decide)) (hv _ (by decide)), hc _ (by decide), hc _ (by decide)],
                 by rw [subN_cast (hv _ (by decide)) (hv _ (by decide)), hc _ (by decide), hc _ (by decide)]⟩⟩
  inv_ok {x F c} hx hrx hc := by
    have htri_lt : ∀ t, t < 2 ^ N → addN (2 ^ N) (addN (2 ^ N) t t) t < 2 ^ N := fun t ht =>
      addN_lt (addN_lt ht ht) ht
    have htri_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) t t) t : ℕ) : ZMod (2 ^ N)) = 3 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (addN_lt ht ht) ht, addN_cast ht ht]; ring
    dsimp only [grC9]
    set j := c % 3; set q := c / 3
    have hj3 : j < 3 := Nat.mod_lt c (by decide)
    have hq3 : q < 3 := by omega
    let c3j :=
      if j = 0 then subN (2 ^ N) (addN (2 ^ N) x.1.1 (addN (2 ^ N) x.1.2.1 x.1.2.1)) x.1.2.2
      else if j = 1 then subN (2 ^ N) (addN (2 ^ N) x.1.1 (addN (2 ^ N) x.1.2.2 x.1.2.2)) x.1.2.1
      else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) x.1.2.2
    have hc3_lt : c3j < 2 ^ N := by
      dsimp only [c3j]
      interval_cases j
      · rw [if_pos rfl]; exact subN_lt (addN_lt hx.1 (addN_lt hx.2.1 hx.2.1)) hx.2.2.1
      · rw [if_neg (by decide), if_pos rfl]; exact subN_lt (addN_lt hx.1 (addN_lt hx.2.2.1 hx.2.2.1)) hx.2.1
      · rw [if_neg (by decide), if_neg (by decide)]; exact subN_lt (subN_lt hx.1 hx.2.1) hx.2.2.1
    have hc3_c : (c3j : ZMod (2 ^ N)) = 3 * (F j + F (j + 3) + F (j + 6)) := by
      dsimp only [c3j]
      interval_cases j
      · rw [if_pos rfl, subN_cast (addN_lt hx.1 (addN_lt hx.2.1 hx.2.1)) hx.2.2.1,
            addN_cast hx.1 (addN_lt hx.2.1 hx.2.1), addN_cast hx.2.1 hx.2.1,
            hrx.1, hrx.2.1, hrx.2.2.1]; ring
      · rw [if_neg (by decide), if_pos rfl, subN_cast (addN_lt hx.1 (addN_lt hx.2.2.1 hx.2.2.1)) hx.2.1,
            addN_cast hx.1 (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.2.2.1 hx.2.2.1,
            hrx.1, hrx.2.1, hrx.2.2.1]; ring
      · rw [if_neg (by decide), if_neg (by decide), subN_cast (subN_lt hx.1 hx.2.1) hx.2.2.1,
            subN_cast hx.1 hx.2.1, hrx.1, hrx.2.1, hrx.2.2.1]; ring
    have haj := (hx.2.2.2.2.2 j hj3).1
    have hbj := (hx.2.2.2.2.2 j hj3).2
    have hcj := hrx.2.2.2 j hj3
    rw [show ((2 ^ 0 * 9 : ℕ) : ZMod (2 ^ N)) = 9 by norm_num]
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with hq0 | hq1 | hq2
    · rw [if_pos hq0]
      have hd : subN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (x.2.2.getD j 0) < 2 ^ N :=
        subN_lt (addN_lt haj haj) hbj
      refine ⟨addN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [addN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, subN_cast (addN_lt haj haj) hbj,
          addN_cast haj haj, hcj.1, hcj.2, show c = j by omega]; ring
    · rw [if_neg (by omega : q ≠ 0), if_pos hq1]
      have hd : subN (2 ^ N) (addN (2 ^ N) (x.2.2.getD j 0) (x.2.2.getD j 0)) (x.2.1.getD j 0) < 2 ^ N :=
        subN_lt (addN_lt hbj hbj) haj
      refine ⟨addN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [addN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, subN_cast (addN_lt hbj hbj) haj,
          addN_cast hbj hbj, hcj.1, hcj.2, show c = j + 3 by omega]; ring
    · rw [if_neg (by omega : q ≠ 0), if_neg (by omega : q ≠ 1)]
      have hd : addN (2 ^ N) (x.2.1.getD j 0) (x.2.2.getD j 0) < 2 ^ N := addN_lt haj hbj
      refine ⟨subN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [subN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, addN_cast haj hbj,
          hcj.1, hcj.2, show c = j + 6 by omega]; ring


theorem c16_valid_rep_mul {N : ℕ} {x y : C16St} {F G : ℕ → ZMod (2 ^ N)}
    (hvx : x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2.1 < 2 ^ N ∧ x.1.2.2.2 < 2 ^ N ∧
           x.2.1.length = 4 ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4 ∧
           ∀ j < 4, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.1.getD j 0 < 2 ^ N ∧ x.2.2.2.getD j 0 < 2 ^ N)
    (hvy : y.1.1 < 2 ^ N ∧ y.1.2.1 < 2 ^ N ∧ y.1.2.2.1 < 2 ^ N ∧ y.1.2.2.2 < 2 ^ N ∧
           y.2.1.length = 4 ∧ y.2.2.1.length = 4 ∧ y.2.2.2.length = 4 ∧
           ∀ j < 4, y.2.1.getD j 0 < 2 ^ N ∧ y.2.2.1.getD j 0 < 2 ^ N ∧ y.2.2.2.getD j 0 < 2 ^ N)
    (hrx :
      (x.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, F i) ∧
      (x.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then F i else -F i)) ∧
      (x.1.2.2.1 : ZMod (2 ^ N)) = (F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14) ∧
      (x.1.2.2.2 : ZMod (2 ^ N)) = (F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15) ∧
      ∀ j < 4,
        (x.2.1.getD j 0 : ZMod (2 ^ N)) = (F j + F (j + 8)) - (F (j + 4) + F (j + 12)) ∧
        (x.2.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 8) ∧
        (x.2.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 4) - F (j + 12))
    (hry :
      (y.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, G i) ∧
      (y.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then G i else -G i)) ∧
      (y.1.2.2.1 : ZMod (2 ^ N)) = (G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14) ∧
      (y.1.2.2.2 : ZMod (2 ^ N)) = (G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15) ∧
      ∀ j < 4,
        (y.2.1.getD j 0 : ZMod (2 ^ N)) = (G j + G (j + 8)) - (G (j + 4) + G (j + 12)) ∧
        (y.2.2.1.getD j 0 : ZMod (2 ^ N)) = G j - G (j + 8) ∧
        (y.2.2.2.getD j 0 : ZMod (2 ^ N)) = G (j + 4) - G (j + 12)) :
    let cap := 2 ^ N; let mask := 2 ^ N - 1; let S := 2 * N + 2
    let n4 := reduceNeg4 cap (polyMulKron 4 S mask x.2.1 y.2.1)
    let u := polyMulKron 4 S mask x.2.2.1 y.2.2.1
    let v := polyMulKron 4 S mask x.2.2.2 y.2.2.2
    let w := polyMulKron 4 S mask (listAddN cap x.2.2.1 x.2.2.2) (listAddN cap y.2.2.1 y.2.2.2)
    let n8 := reduceNeg8 cap u v w
    let H := cyc1 16 F G
    (n4.length = 4 ∧ n8.1.length = 4 ∧ n8.2.length = 4 ∧
     ∀ j < 4, n4.getD j 0 < cap ∧ n8.1.getD j 0 < cap ∧ n8.2.getD j 0 < cap) ∧
    ∀ j < 4,
      (n4.getD j 0 : ZMod cap) = (H j + H (j + 8)) - (H (j + 4) + H (j + 12)) ∧
      (n8.1.getD j 0 : ZMod cap) = H j - H (j + 8) ∧
      (n8.2.getD j 0 : ZMod cap) = H (j + 4) - H (j + 12) := by
  have hS4 : 4 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by rw [pow_add]; norm_num; ring_nf; exact le_rfl
  have hp4 := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.1 hvy.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).1)
  have hsx := listAddN_spec hvx.2.2.2.2.2.1 hvx.2.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.2)
  have hsy := listAddN_spec hvy.2.2.2.2.2.1 hvy.2.2.2.2.2.2.1
    (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.2)
  have hu := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.2.1 hvy.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.1)
  have hv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.2.2.1 hvy.2.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.2)
  have hw := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hsx.1 hsy.1
    (fun j hj => (hsx.2 j hj).1) (fun j hj => (hsy.2 j hj).1)
  dsimp only at hp4 hu hv hw
  have huv := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
  have hm := listSubN_spec hwu.1 hv.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hneg_id : ∀ (n : ℕ) (hn : 0 < n) (A B : ℕ → ZMod (2 ^ N)) (k : ℕ) (hk : k < n),
      let a := fun i => A i - A (i + n)
      let b := fun i => B i - B (i + n)
      (∑ i ∈ range n, ∑ j ∈ range n, if i + j = k then a i * b j else 0) -
      (∑ i ∈ range n, ∑ j ∈ range n, if i + j = k + n then a i * b j else 0) =
      cyc1 (2 * n) A B k - cyc1 (2 * n) A B (k + n) := by
    intro n hn A B k hk a b
    rw [← Finset.sum_sub_distrib]
    unfold cyc1
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, Finset.sum_range_add]
    rw [show (∑ i ∈ range n, A i * B ((k + (n + n) - i) % (n + n))) +
             (∑ i ∈ range n, A (n + i) * B ((k + (n + n) - (n + i)) % (n + n))) -
             ((∑ i ∈ range n, A i * B ((k + n + (n + n) - i) % (n + n))) +
              (∑ i ∈ range n, A (n + i) * B ((k + n + (n + n) - (n + i)) % (n + n)))) =
             ∑ i ∈ range n,
               (A i - A (i + n)) *
                 (B ((k + (n + n) - i) % (n + n)) - B ((k + n + (n + n) - i) % (n + n))) by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      have e1 : (k + (n + n) - (n + i)) % (n + n) = (k + n + (n + n) - i) % (n + n) := by
        have : k + n + (n + n) - i = (n + n) + (k + (n + n) - (n + i)) := by omega
        rw [this, Nat.add_mod_left]
      have e2 : (k + n + (n + n) - (n + i)) % (n + n) = (k + (n + n) - i) % (n + n) := by
        congr 1; omega
      rw [e1, e2, Nat.add_comm n i]; ring]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    rw [← Finset.sum_sub_distrib]
    by_cases hik : i ≤ k
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
        dsimp only [a, b]
        have m1 : (k + (n + n) - i) % (n + n) = k - i := by
          rw [show k + (n + n) - i = (n + n) + (k - i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have m2 : (k + n + (n + n) - i) % (n + n) = k - i + n := by
          rw [show k + n + (n + n) - i = (n + n) + (k - i + n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2]
      · intro j hj' hj; have := mem_range.mp hj'; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
    · rw [Finset.sum_eq_single (k + n - i)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_sub]
        dsimp only [a, b]
        have m1 : (k + (n + n) - i) % (n + n) = k + n - i + n := by
          rw [show k + (n + n) - i = k + n - i + n by omega, Nat.mod_eq_of_lt (by omega)]
        have m2 : (k + n + (n + n) - i) % (n + n) = k + n - i := by
          rw [show k + n + (n + n) - i = (n + n) + (k + n - i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2]; ring
      · intro j hj' hj; have := mem_range.mp hj'; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
  have hcyc_fold8 : ∀ c < 8,
      cyc1 16 F G c + cyc1 16 F G (c + 8) =
      cyc1 8 (fun i => F i + F (i + 8)) (fun i => G i + G (i + 8)) c := by
    intro c hc; unfold cyc1
    rw [show (16 : ℕ) = 8 + 8 by decide, Finset.sum_range_add, Finset.sum_range_add]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    by_cases hic : i ≤ c
    · have a1 : (c + (8 + 8) - i) % (8 + 8) = c - i := by omega
      have a2 : (c + (8 + 8) - (8 + i)) % (8 + 8) = c - i + 8 := by omega
      have a3 : (c + 8 + (8 + 8) - i) % (8 + 8) = c - i + 8 := by omega
      have a4 : (c + 8 + (8 + 8) - (8 + i)) % (8 + 8) = c - i := by omega
      have a5 : (c + 8 - i) % 8 = c - i := by omega
      rw [a1, a2, a3, a4, a5, Nat.add_comm 8 i]; ring
    · have a1 : (c + (8 + 8) - i) % (8 + 8) = c + 8 - i + 8 := by omega
      have a2 : (c + (8 + 8) - (8 + i)) % (8 + 8) = c + 8 - i := by omega
      have a3 : (c + 8 + (8 + 8) - i) % (8 + 8) = c + 8 - i := by omega
      have a4 : (c + 8 + (8 + 8) - (8 + i)) % (8 + 8) = c + 8 - i + 8 := by omega
      have a5 : (c + 8 - i) % 8 = c + 8 - i := by omega
      rw [a1, a2, a3, a4, a5, Nat.add_comm 8 i]; ring
  let fo := fun i => F i - F (i + 8)
  let go := fun i => G i - G (i + 8)
  have huc : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 y.2.2.1).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0 := fun k hk => by
    rw [(hu.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    split_ifs <;> simp only [fo, go, (hrx.2.2.2.2 i (mem_range.mp hi)).2.1, (hry.2.2.2.2 j (mem_range.mp hj)).2.1]
  have hvc : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 y.2.2.2).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0 := fun k hk => by
    rw [(hv.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    split_ifs <;> simp only [fo, go, (hrx.2.2.2.2 i (mem_range.mp hi)).2.2, (hry.2.2.2.2 j (mem_range.mp hj)).2.2,
      show i + 4 + 8 = i + 12 by omega, show j + 4 + 8 = j + 12 by omega]
  have hmc : ∀ k < 7, ((listSubN (2 ^ N) (listSubN (2 ^ N)
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listAddN (2 ^ N) y.2.2.1 y.2.2.2))
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 y.2.2.1))
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 y.2.2.2)).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 := fun k hk => by
    rw [(hm.2 k hk).2, (hwu.2 k hk).2, (hw.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs
    · rw [(hsx.2 i hi').2, (hsy.2 j hj').2,
          (hrx.2.2.2.2 i hi').2.1, (hrx.2.2.2.2 i hi').2.2,
          (hry.2.2.2.2 j hj').2.1, (hry.2.2.2.2 j hj').2.2]; dsimp [fo, go]; ring
    · ring
  have h8sum : ∀ (k : ℕ),
      (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k then fo i * go j else 0) =
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k then fo (i + 4) * go (j + 4) else 0) := by
    intro k
    rw [show (8 : ℕ) = 4 + 4 by decide, Finset.sum_range_add]
    simp_rw [Finset.sum_range_add]
    have e1 : ∀ i j, (4 + i) + j = i + j + 4 := fun i j => by omega
    have e2 : ∀ i j, i + (4 + j) = i + j + 4 := fun i j => by omega
    have e3 : ∀ i j, (4 + i) + (4 + j) = i + j + 8 := fun i j => by omega
    have e4 : ∀ t, 4 + t = t + 4 := fun t => Nat.add_comm 4 t
    simp only [e3, e1, e2, e4]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmid : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) else 0) +
        (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    rw [← hmid]; ring
  have hzero_ge : ∀ (K : ℕ) (g : ℕ → ℕ → ZMod (2 ^ N)), 7 ≤ K →
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = K then g i j else 0) = 0 := fun K g hK =>
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right]; intro h; have := mem_range.mp hi; have := mem_range.mp hj; omega
  refine ⟨⟨rfl, rfl, rfl, fun j hj => by
    interval_cases j <;> simp only [reduceNeg4, reduceNeg8, List.getD_cons_zero, List.getD_cons_succ]
    · exact ⟨subN_lt (hp4.2 0 (by decide)).1 (hp4.2 4 (by decide)).1,
             subN_lt (huv.2 0 (by decide)).1 (hm.2 4 (by decide)).1,
             addN_lt (huv.2 4 (by decide)).1 (hm.2 0 (by decide)).1⟩
    · exact ⟨subN_lt (hp4.2 1 (by decide)).1 (hp4.2 5 (by decide)).1,
             subN_lt (huv.2 1 (by decide)).1 (hm.2 5 (by decide)).1,
             addN_lt (huv.2 5 (by decide)).1 (hm.2 1 (by decide)).1⟩
    · exact ⟨subN_lt (hp4.2 2 (by decide)).1 (hp4.2 6 (by decide)).1,
             subN_lt (huv.2 2 (by decide)).1 (hm.2 6 (by decide)).1,
             addN_lt (huv.2 6 (by decide)).1 (hm.2 2 (by decide)).1⟩
    · exact ⟨(hp4.2 3 (by decide)).1, (huv.2 3 (by decide)).1, (hm.2 3 (by decide)).1⟩⟩, ?_⟩
  have hp4c : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then
        ((F i + F (i + 8)) - (F (i + 4) + F (i + 12))) * ((G j + G (j + 8)) - (G (j + 4) + G (j + 12))) else 0 :=
    fun k hk => by
      rw [(hp4.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
      split_ifs <;> simp only [(hrx.2.2.2.2 i (mem_range.mp hi)).1, (hry.2.2.2.2 j (mem_range.mp hj)).1]
  intro j hj
  have hn4_eq : ∀ (k : ℕ) (hk : k < 4),
      ((if k < 3 then subN (2 ^ N) ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD k 0)
         ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD (k + 4) 0)
        else (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD 3 0) : ZMod (2 ^ N)) =
      (cyc1 16 F G k + cyc1 16 F G (k + 8)) - (cyc1 16 F G (k + 4) + cyc1 16 F G (k + 12)) := by
    intro k hk
    rw [hcyc_fold8 k (by omega), hcyc_fold8 (k + 4) (by omega),
        ← hneg_id 4 (by decide) (fun i => F i + F (i + 8)) (fun i => G i + G (i + 8)) k hk]
    dsimp only
    split_ifs with h3
    · rw [subN_cast (hp4.2 k (by omega)).1 (hp4.2 (k + 4) (by omega)).1, hp4c k (by omega), hp4c (k + 4) (by omega)]
    · have hk3 : k = 3 := by omega
      subst hk3; rw [hp4c 3 (by decide), hzero_ge 7 _ le_rfl, sub_zero]
  have hn8_lo : ∀ (k : ℕ) (hk : k < 4),
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0) -
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0) -
      (if k < 3 then ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0 else 0) =
      cyc1 16 F G k - cyc1 16 F G (k + 8) := by
    intro k hk
    rw [← hneg_id 8 (by decide) F G k (by omega)]
    change _ = (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k then fo i * go j else 0) -
               (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 8 then fo i * go j else 0)
    rw [h8sum k, h8sum (k + 8)]
    have z1 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z2 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k then fo (i + 4) * go (j + 4) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z3 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 8 then fo i * go j else 0) = 0 :=
      hzero_ge (k + 8) _ (by omega)
    have he4 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 8 then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k + 4
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    have he8 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 8 then fo (i + 4) * go (j + 4) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    rw [z1, z2, z3, he4, he8]
    by_cases h3 : k < 3
    · rw [if_pos h3]; ring
    · rw [if_neg h3]; have hk3 : k = 3 := by omega
      subst hk3; rw [hzero_ge 7 _ le_rfl]; ring
  have hn8_hi : ∀ (k : ℕ) (hk : k < 4),
      (if k < 3 then (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go j else 0) -
                     (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo (i + 4) * go (j + 4) else 0) else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
      cyc1 16 F G (k + 4) - cyc1 16 F G (k + 12) := by
    intro k hk
    rw [show k + 12 = (k + 4) + 8 by omega, ← hneg_id 8 (by decide) F G (k + 4) (by omega)]
    change _ = (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 4 then fo i * go j else 0) -
               (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 4 + 8 then fo i * go j else 0)
    rw [h8sum (k + 4), h8sum (k + 4 + 8)]
    have z1 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 4 then fo (i + 4) * go (j + 4) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z2 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 + 8 then fo i * go j else 0) = 0 :=
      hzero_ge _ _ (by omega)
    have z3 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 4 + 8 then fo i * go (j + 4) + fo (i + 4) * go j else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right]; have := mem_range.mp hi; have := mem_range.mp hj; omega
    have he4 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    have he8 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 4 + 8 then fo (i + 4) * go (j + 4) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo (i + 4) * go (j + 4) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k + 4
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    rw [z1, z2, z3, he4, he8]
    by_cases h3 : k < 3
    · rw [if_pos h3]; ring
    · rw [if_neg h3]; have hk3 : k = 3 := by omega
      subst hk3; rw [hzero_ge 7 _ le_rfl, hzero_ge 7 _ le_rfl]; ring
  interval_cases j <;> simp only [reduceNeg4, reduceNeg8, List.getD_cons_zero, List.getD_cons_succ]
  · refine ⟨by simpa using hn4_eq 0 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 0 (by decide)).1 (hm.2 4 (by decide)).1, (huv.2 0 (by decide)).2,
          huc 0 (by decide), hvc 0 (by decide), hmc 4 (by decide)]
      simpa using hn8_lo 0 (by decide)
    · rw [addN_cast (huv.2 4 (by decide)).1 (hm.2 0 (by decide)).1, (huv.2 4 (by decide)).2,
          huc 4 (by decide), hvc 4 (by decide), hmc 0 (by decide)]
      simpa using hn8_hi 0 (by decide)
  · refine ⟨by simpa using hn4_eq 1 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 1 (by decide)).1 (hm.2 5 (by decide)).1, (huv.2 1 (by decide)).2,
          huc 1 (by decide), hvc 1 (by decide), hmc 5 (by decide)]
      simpa using hn8_lo 1 (by decide)
    · rw [addN_cast (huv.2 5 (by decide)).1 (hm.2 1 (by decide)).1, (huv.2 5 (by decide)).2,
          huc 5 (by decide), hvc 5 (by decide), hmc 1 (by decide)]
      simpa using hn8_hi 1 (by decide)
  · refine ⟨by simpa using hn4_eq 2 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 2 (by decide)).1 (hm.2 6 (by decide)).1, (huv.2 2 (by decide)).2,
          huc 2 (by decide), hvc 2 (by decide), hmc 6 (by decide)]
      simpa using hn8_lo 2 (by decide)
    · rw [addN_cast (huv.2 6 (by decide)).1 (hm.2 2 (by decide)).1, (huv.2 6 (by decide)).2,
          huc 6 (by decide), hvc 6 (by decide), hmc 2 (by decide)]
      simpa using hn8_hi 2 (by decide)
  · refine ⟨by simpa using hn4_eq 3 (by decide), ?_, ?_⟩
    · rw [(huv.2 3 (by decide)).2, huc 3 (by decide), hvc 3 (by decide)]
      simpa using hn8_lo 3 (by decide)
    · rw [hmc 3 (by decide)]
      simpa using hn8_hi 3 (by decide)


theorem c16_c4_identities {R : Type} [CommRing R] (F G : ℕ → R) :
    let H := cyc1 16 F G
    (∑ i ∈ range 16, F i) * (∑ i ∈ range 16, G i) = ∑ i ∈ range 16, H i ∧
    (∑ i ∈ range 16, if i % 2 = 0 then F i else -F i) *
      (∑ i ∈ range 16, if i % 2 = 0 then G i else -G i) =
      ∑ i ∈ range 16, (if i % 2 = 0 then H i else -H i) ∧
    ((F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14)) *
      ((G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14)) -
    ((F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15)) *
      ((G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15)) =
      (H 0 + H 4 + H 8 + H 12) - (H 2 + H 6 + H 10 + H 14) ∧
    ((F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14)) *
      ((G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15)) +
    ((F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15)) *
      ((G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14)) =
      (H 1 + H 5 + H 9 + H 13) - (H 3 + H 7 + H 11 + H 15) := by
  have hchar : ∀ (chi : ℕ → R), (∀ a b, chi ((a + b) % 16) = chi a * chi b) →
      (∑ i ∈ range 16, chi i * F i) * (∑ j ∈ range 16, chi j * G j) =
      ∑ c ∈ range 16, chi c * cyc1 16 F G c := by
    intro chi hchi
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, cyc1, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    refine Finset.sum_bij (fun j _ => (i + j) % 16) ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro j1 h1 j2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
    · intro c hc; have := mem_range.mp hc
      exact ⟨(c + 16 - i) % 16, mem_range.mpr (Nat.mod_lt _ (by decide)), by omega⟩
    · intro j hj; have := mem_range.mp hj
      rw [hchi i j, show ((i + j) % 16 + 16 - i) % 16 = j by omega]; ring
  have h1 := hchar (fun _ => 1) (fun _ _ => by ring)
  have h2 := hchar (fun i => if i % 2 = 0 then 1 else -1) (fun a b => by
    have : (a + b) % 16 % 2 = (a + b) % 2 := by omega
    rw [this]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2 <;>
      rw [hab, ha, hb] <;> simp)
  have hfold : ∀ r < 4,
      cyc1 16 F G r + cyc1 16 F G (r + 4) + cyc1 16 F G (r + 8) + cyc1 16 F G (r + 12) =
      cyc1 4 (fun a => F a + F (a + 4) + F (a + 8) + F (a + 12))
             (fun a => G a + G (a + 4) + G (a + 8) + G (a + 12)) r := by
    intro r hr
    have hev : ∀ (s : ℕ), s < 16 →
        ∑ c ∈ range 4, cyc1 16 F G (s + 4 * c) = ∑ d ∈ range 16, F d * ∑ c ∈ range 4, G ((s + 4 * c + 16 - d) % 16) := by
      intro s _; unfold cyc1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    have h4 := hev r (by omega)
    rw [show cyc1 16 F G r + cyc1 16 F G (r + 4) + cyc1 16 F G (r + 8) + cyc1 16 F G (r + 12) =
      ∑ d ∈ range 16, F d * (G ((r + 16 - d) % 16) + G ((r + 4 + 16 - d) % 16) +
        G ((r + 8 + 16 - d) % 16) + G ((r + 12 + 16 - d) % 16)) by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
        show 4 * 2 = 8 by decide, show 4 * 3 = 12 by decide] using h4]
    rw [show (16 : ℕ) = 4 + 4 + 4 + 4 by decide, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    unfold cyc1; simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha; have ha' := mem_range.mp ha
    interval_cases r <;> interval_cases a <;> norm_num <;> ring
  refine ⟨by simpa using h1, ?_, ?_, ?_⟩
  · simpa only [ite_mul, one_mul, neg_mul] using h2
  · rw [hfold 0 (by decide), hfold 2 (by decide)]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · rw [hfold 1 (by decide), hfold 3 (by decide)]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring


end
end ZModEngine
end F260
