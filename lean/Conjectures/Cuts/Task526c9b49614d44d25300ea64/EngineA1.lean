import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistCode
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Dilate

noncomputable section

namespace Ap2PowGroupFFT
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowIntPoly Ap2PowHistBank

def groupMulIdx (k u v : ℕ) : ℕ :=
  let m := 1 <<< k
  ((u / m ^^^ v / m) * m) + ((u % m + v % m) % m)

theorem oddResidues_mul_ok : ∀ k ≤ 4, (List.range (2 * 2 ^ k)).all (fun u =>
    (List.range (2 * 2 ^ k)).all (fun v =>
      decide ((oddResidues k).getD (groupMulIdx k u v) 0 ==
        ((oddResidues k).getD u 0 * (oddResidues k).getD v 0) % (4 * 2 ^ k)))) = true := by
  decide

theorem oddResidues_cover_ok : ∀ k ≤ 4, (List.range (4 * 2 ^ k)).all (fun r =>
    decide (!r.Coprime (4 * 2 ^ k) || (oddResidues k).contains r)) = true := by
  decide

theorem oddResidues_nodup_ok : ∀ k ≤ 4, (oddResidues k).Nodup = true := by
  decide

theorem oddResidues_mul_spec {k u v : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (hv : v < 2 * 2 ^ k) :
    (oddResidues k).getD (groupMulIdx k u v) 0 =
      ((oddResidues k).getD u 0 * (oddResidues k).getD v 0) % (4 * 2 ^ k) := by
  have h1 := List.all_eq_true.mp (oddResidues_mul_ok k hk) u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
  exact beq_iff_eq.mp (of_decide_eq_true h2)

theorem groupMulIdx_lt {k u v : ℕ} (hu : u < 2 * 2 ^ k) (hv : v < 2 * 2 ^ k) :
    groupMulIdx k u v < 2 * 2 ^ k := by
  unfold groupMulIdx
  rw [Nat.one_shiftLeft]
  dsimp only
  have hm : 0 < 2 ^ k := Nat.two_pow_pos k
  have hx : u / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hm).mpr hu
  have hy : v / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hm).mpr hv
  have hxor : u / 2 ^ k ^^^ v / 2 ^ k ≤ 1 := by
    have hux : u / 2 ^ k = 0 ∨ u / 2 ^ k = 1 := by
      rcases Nat.eq_zero_or_pos (u / 2 ^ k) with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hx) h)
    have hvy : v / 2 ^ k = 0 ∨ v / 2 ^ k = 1 := by
      rcases Nat.eq_zero_or_pos (v / 2 ^ k) with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hy) h)
    rcases hux with h1 | h1 <;> rcases hvy with h2 | h2 <;> simp [h1, h2]
  have hmod : (u % 2 ^ k + v % 2 ^ k) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hm
  have hmul : (u / 2 ^ k ^^^ v / 2 ^ k) * 2 ^ k ≤ 2 ^ k := by nlinarith
  have hsum : (u / 2 ^ k ^^^ v / 2 ^ k) * 2 ^ k + (u % 2 ^ k + v % 2 ^ k) % 2 ^ k < 2 ^ k + 2 ^ k :=
    Nat.add_lt_add_of_le_of_lt hmul hmod
  omega

def listAddZ (b : ℕ) (xs ys : List ℕ) : List ℕ :=
  List.zipWith (addZ b) xs ys

def listSubZ (b : ℕ) (xs ys : List ℕ) : List ℕ :=
  List.zipWith (subZ b) xs ys

def listDiv2Z (hb : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (ediv2Z hb)

def convOpen (bK b2K : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => [mulZ bK b2K (xs.getD 0 0) (ys.getD 0 0), b2K]
  | d + 1, xs, ys =>
    let n := 1 <<< d
    let x0 := xs.take n
    let x1 := xs.drop n
    let y0 := ys.take n
    let y1 := ys.drop n
    let p0 := convOpen bK b2K d x0 y0
    let p1 := convOpen bK b2K d x1 y1
    let p2 := convOpen bK b2K d (listAddZ bK x0 x1) (listAddZ bK y0 y1)
    let mid := listSubZ b2K (listSubZ b2K p2 p0) p1
    p0.take n ++ listAddZ b2K (p0.drop n) (mid.take n) ++
      listAddZ b2K (mid.drop n) (p1.take n) ++ p1.drop n

def negReduce (b2K d : ℕ) (cs : List ℕ) : List ℕ :=
  let n := 1 <<< d
  listSubZ b2K (cs.take n) (cs.drop n)

def negConv (bK b2K : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => [mulZ bK b2K (xs.getD 0 0) (ys.getD 0 0)]
  | d + 1, xs, ys => negReduce b2K (d + 1) (convOpen bK b2K (d + 1) xs ys)

def sqZ (bK b2K x : ℕ) : ℕ :=
  let m := if Nat.blt x bK then bK - x else x - bK
  b2K + m * m

theorem sqZ_eq_mulZ (bK b2K x : ℕ) : sqZ bK b2K x = mulZ bK b2K x x := by
  unfold sqZ mulZ; dsimp only; cases Nat.blt x bK <;> simp

def convOpenSq (bK b2K : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => [sqZ bK b2K (xs.getD 0 0), b2K]
  | d + 1, xs =>
    let n := 1 <<< d
    let x0 := xs.take n
    let x1 := xs.drop n
    let p0 := convOpenSq bK b2K d x0
    let p1 := convOpenSq bK b2K d x1
    let p2 := convOpenSq bK b2K d (listAddZ bK x0 x1)
    let mid := listSubZ b2K (listSubZ b2K p2 p0) p1
    p0.take n ++ listAddZ b2K (p0.drop n) (mid.take n) ++
      listAddZ b2K (mid.drop n) (p1.take n) ++ p1.drop n

theorem convOpenSq_eq_convOpen (bK b2K : ℕ) : ∀ d xs, convOpenSq bK b2K d xs = convOpen bK b2K d xs xs := by
  intro d; induction d with
  | zero => intro xs; simp [convOpenSq, convOpen, sqZ_eq_mulZ]
  | succ d ih => intro xs; simp only [convOpenSq, convOpen, ih]

def negSq (bK b2K : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => [sqZ bK b2K (xs.getD 0 0)]
  | d + 1, xs => negReduce b2K (d + 1) (convOpenSq bK b2K (d + 1) xs)

theorem negSq_eq_negConv (bK b2K d : ℕ) (xs : List ℕ) :
    negSq bK b2K d xs = negConv bK b2K d xs xs := by
  cases d with
  | zero => simp [negSq, negConv, sqZ_eq_mulZ]
  | succ d => simp [negSq, negConv, convOpenSq_eq_convOpen]

def cycConv (bK b2K hb2K : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => [mulZ bK b2K (xs.getD 0 0) (ys.getD 0 0)]
  | d + 1, xs, ys =>
    let n := 1 <<< d
    let x0 := xs.take n
    let x1 := xs.drop n
    let y0 := ys.take n
    let y1 := ys.drop n
    let cEven := cycConv bK b2K hb2K d (listAddZ bK x0 x1) (listAddZ bK y0 y1)
    let cOdd  := negConv bK b2K d (listSubZ bK x0 x1) (listSubZ bK y0 y1)
    listDiv2Z hb2K (listAddZ b2K cEven cOdd) ++ listDiv2Z hb2K (listSubZ b2K cEven cOdd)

def groupConv (k W K : ℕ) (xs ys : List ℕ) : List ℕ :=
  let bK := bias W K
  let b2K := bias W (2 * K)
  let hb2K := halfBias W (2 * K)
  let m := 1 <<< k
  let x0 := xs.take m
  let x1 := xs.drop m
  let y0 := ys.take m
  let y1 := ys.drop m
  let cp := cycConv bK b2K hb2K k (listAddZ bK x0 x1) (listAddZ bK y0 y1)
  let cm := cycConv bK b2K hb2K k (listSubZ bK x0 x1) (listSubZ bK y0 y1)
  listDiv2Z hb2K (listAddZ b2K cp cm) ++ listDiv2Z hb2K (listSubZ b2K cp cm)
-- Specification & exact carry-free correctness

def EncList (W K n : ℕ) (xs : List ℕ) (f : ℕ → ℕ → ℤ) : Prop :=
  xs.length = n ∧ ∀ u < n, InBounds W K (f u) ∧ xs.getD u 0 = encZ W K (f u)

def L1Bounded (K n : ℕ) (f : ℕ → ℕ → ℤ) (S : ℕ → ℤ) : Prop :=
  ∀ i < K, (∑ u ∈ range n, |f u i|) ≤ S i

def specOpen (d K : ℕ) (f g : ℕ → ℕ → ℤ) (t m : ℕ) : ℤ :=
  ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if u + v = t then convZ K (f u) (g v) m else 0

def specNeg (d K : ℕ) (f g : ℕ → ℕ → ℤ) (t m : ℕ) : ℤ :=
  specOpen d K f g t m - specOpen d K f g (2 ^ d + t) m

def specCyc (d K : ℕ) (f g : ℕ → ℕ → ℤ) (t m : ℕ) : ℤ :=
  ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if (u + v) % 2 ^ d = t then convZ K (f u) (g v) m else 0

def specGroup (k K : ℕ) (f g : ℕ → ℕ → ℤ) (t m : ℕ) : ℤ :=
  ∑ u ∈ range (2 * 2 ^ k), ∑ v ∈ range (2 * 2 ^ k),
    if groupMulIdx k u v = t then convZ K (f u) (g v) m else 0

private theorem listAddZ_len {b : ℕ} {xs ys : List ℕ} :
    (listAddZ b xs ys).length = min xs.length ys.length := by
  simp [listAddZ]

private theorem listSubZ_len {b : ℕ} {xs ys : List ℕ} :
    (listSubZ b xs ys).length = min xs.length ys.length := by
  simp [listSubZ]

private theorem listDiv2Z_len {hb : ℕ} {xs : List ℕ} :
    (listDiv2Z hb xs).length = xs.length := by
  simp [listDiv2Z]

private theorem getD_take {xs : List ℕ} {n i : ℕ} (hi : i < n) :
    (xs.take n).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

private theorem getD_drop {xs : List ℕ} {n i : ℕ} :
    (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_append_lt {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_ge {xs ys : List ℕ} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_zipWith {f : ℕ → ℕ → ℕ} {xs ys : List ℕ} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, hx, hy]

private theorem getD_map {f : ℕ → ℕ} {xs : List ℕ} {i : ℕ} (hx : i < xs.length) :
    (xs.map f).getD i 0 = f (xs.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hx]

theorem EncList_congr {W K n : ℕ} {xs : List ℕ} {f g : ℕ → ℕ → ℤ}
    (hx : EncList W K n xs f) (h : ∀ u < n, ∀ i < K, f u i = g u i) :
    EncList W K n xs g := by
  refine ⟨hx.1, fun u hu => ?_⟩
  obtain ⟨hbu, heq⟩ := hx.2 u hu
  have hbg : InBounds W K (g u) := fun i hi => by rw [← h u hu i hi]; exact hbu i hi
  refine ⟨hbg, ?_⟩
  rw [heq]
  exact pack_congr W K fun i hi => by rw [h u hu i hi]

theorem EncList_take {W K n : ℕ} {xs : List ℕ} {f : ℕ → ℕ → ℤ} (h : EncList W K (2 * n) xs f) :
    EncList W K n (xs.take n) f :=
  ⟨by simp [h.1]; omega, fun u hu => by rw [getD_take hu]; exact h.2 u (by omega)⟩

theorem EncList_drop {W K n : ℕ} {xs : List ℕ} {f : ℕ → ℕ → ℤ} (h : EncList W K (2 * n) xs f) :
    EncList W K n (xs.drop n) (fun u i => f (n + u) i) :=
  ⟨by simp [h.1]; omega, fun u hu => by rw [getD_drop]; exact h.2 (n + u) (by omega)⟩

theorem EncList_add {W K n : ℕ} (hW : 2 ≤ W) {xs ys : List ℕ} {f g : ℕ → ℕ → ℤ}
    (hx : EncList W K n xs f) (hy : EncList W K n ys g)
    (hb : ∀ u < n, InBounds W K (fun i => f u i + g u i)) :
    EncList W K n (listAddZ (bias W K) xs ys) (fun u i => f u i + g u i) := by
  refine ⟨by rw [listAddZ_len, hx.1, hy.1, min_self], fun u hu => ⟨hb u hu, ?_⟩⟩
  rw [listAddZ, getD_zipWith (hx.1 ▸ hu) (hy.1 ▸ hu), (hx.2 u hu).2, (hy.2 u hu).2]
  exact addZ_eq hW (hx.2 u hu).1 (hy.2 u hu).1 (hb u hu)

theorem EncList_sub {W K n : ℕ} (hW : 2 ≤ W) {xs ys : List ℕ} {f g : ℕ → ℕ → ℤ}
    (hx : EncList W K n xs f) (hy : EncList W K n ys g)
    (hb : ∀ u < n, InBounds W K (fun i => f u i - g u i)) :
    EncList W K n (listSubZ (bias W K) xs ys) (fun u i => f u i - g u i) := by
  refine ⟨by rw [listSubZ_len, hx.1, hy.1, min_self], fun u hu => ⟨hb u hu, ?_⟩⟩
  rw [listSubZ, getD_zipWith (hx.1 ▸ hu) (hy.1 ▸ hu), (hx.2 u hu).2, (hy.2 u hu).2]
  exact subZ_eq hW (hx.2 u hu).1 (hy.2 u hu).1 (hb u hu)

theorem EncList_div2 {W K n : ℕ} (hW : 2 ≤ W) {xs : List ℕ} {f : ℕ → ℕ → ℤ}
    (hx : EncList W (2 * K) n xs f) (heven : ∀ u < n, ∀ i < 2 * K, (2 : ℤ) ∣ f u i) :
    EncList W (2 * K) n (listDiv2Z (halfBias W (2 * K)) xs) (fun u i => f u i / 2) := by
  refine ⟨by rw [listDiv2Z_len, hx.1], fun u hu => ?_⟩
  have hbu : InBounds W (2 * K) (fun i => f u i / 2) := fun i hi => by
    obtain ⟨_, _⟩ := (hx.2 u hu).1 i hi
    obtain ⟨q, hq⟩ := heven u hu i hi
    dsimp only
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by decide)
    omega
  refine ⟨hbu, ?_⟩
  rw [listDiv2Z, getD_map (hx.1 ▸ hu), (hx.2 u hu).2]
  exact ediv2Z_eq hW (hx.2 u hu).1 (heven u hu)

theorem EncList_append {W K n : ℕ} {xs ys : List ℕ} {f g : ℕ → ℕ → ℤ}
    (hx : EncList W K n xs f) (hy : EncList W K n ys g) :
    EncList W K (2 * n) (xs ++ ys) (fun u i => if u < n then f u i else g (u - n) i) := by
  refine ⟨by simp [hx.1, hy.1]; omega, fun u hu => ?_⟩
  by_cases hlt : u < n
  · rw [getD_append_lt (hx.1 ▸ hlt)]; simpa [hlt] using hx.2 u hlt
  · have hxle : xs.length ≤ u := by rw [hx.1]; omega
    rw [getD_append_ge hxle, hx.1]
    simpa [hlt] using hy.2 (u - n) (by omega)

theorem convZ_add_left (K : ℕ) (a b c : ℕ → ℤ) (m : ℕ) :
    convZ K (fun i => a i + b i) c m = convZ K a c m + convZ K b c m := by
  simp only [convZ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem convZ_sub_left (K : ℕ) (a b c : ℕ → ℤ) (m : ℕ) :
    convZ K (fun i => a i - b i) c m = convZ K a c m - convZ K b c m := by
  simp only [convZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem convZ_add_right (K : ℕ) (a b c : ℕ → ℤ) (m : ℕ) :
    convZ K a (fun j => b j + c j) m = convZ K a b m + convZ K a c m := by
  simp only [convZ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem convZ_sub_right (K : ℕ) (a b c : ℕ → ℤ) (m : ℕ) :
    convZ K a (fun j => b j - c j) m = convZ K a b m - convZ K a c m := by
  simp only [convZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem L1_fold_add {K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ} (hf : L1Bounded K (2 * n) f S) :
    L1Bounded K n (fun u i => f u i + f (n + u) i) S := by
  intro i hi
  calc ∑ u ∈ range n, |f u i + f (n + u) i|
      ≤ ∑ u ∈ range n, (|f u i| + |f (n + u) i|) := Finset.sum_le_sum fun u _ => abs_add_le _ _
    _ = ∑ u ∈ range (2 * n), |f u i| := by
        rw [Finset.sum_add_distrib, show 2 * n = n + n by omega, Finset.sum_range_add]
    _ ≤ S i := hf i hi

theorem L1_fold_sub {K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ} (hf : L1Bounded K (2 * n) f S) :
    L1Bounded K n (fun u i => f u i - f (n + u) i) S := by
  intro i hi
  calc ∑ u ∈ range n, |f u i - f (n + u) i|
      ≤ ∑ u ∈ range n, (|f u i| + |f (n + u) i|) := Finset.sum_le_sum fun u _ => abs_sub _ _
    _ = ∑ u ∈ range (2 * n), |f u i| := by
        rw [Finset.sum_add_distrib, show 2 * n = n + n by omega, Finset.sum_range_add]
    _ ≤ S i := hf i hi

theorem L1_take {K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ} (hf : L1Bounded K (2 * n) f S) :
    L1Bounded K n f S := fun i hi =>
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _).trans (hf i hi)

theorem L1_drop {K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ} (hf : L1Bounded K (2 * n) f S) :
    L1Bounded K n (fun u i => f (n + u) i) S := fun i hi => by
  have hle : (∑ u ∈ range n, |f (n + u) i|) ≤ ∑ u ∈ range (2 * n), |f u i| := by
    rw [show 2 * n = n + n by omega, Finset.sum_range_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact hle.trans (hf i hi)

theorem InBounds_of_L1 {W K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ}
    (hf : L1Bounded K n f S) (hS : ∀ i < K, S i < (2 ^ (W - 1) : ℤ)) :
    ∀ u < n, InBounds W K (f u) := by
  intro u hu i hi
  have habs : |f u i| ≤ ∑ v ∈ range n, |f v i| :=
    Finset.single_le_sum (fun v _ => abs_nonneg (f v i)) (mem_range.mpr hu)
  have hlt := (habs.trans (hf i hi)).trans_lt (hS i hi)
  exact abs_lt.mp hlt |> fun ⟨l, r⟩ => ⟨l.le, r⟩

private theorem convZ_abs_sum_le {K n : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K n f S_A) (hg : L1Bounded K n g S_B) (m : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, |convZ K (f u) (g v) m|) ≤ convZ K S_A S_B m := by
  have h1 : ∀ u v, |convZ K (f u) (g v) m| ≤
      ∑ i ∈ range (min K (m + 1)), if m - i < K then |f u i| * |g v (m - i)| else 0 := by
    intro u v
    calc |convZ K (f u) (g v) m|
        ≤ ∑ i ∈ range (min K (m + 1)), |if m - i < K then f u i * g v (m - i) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [abs_mul]
  calc ∑ u ∈ range n, ∑ v ∈ range n, |convZ K (f u) (g v) m|
      ≤ ∑ u ∈ range n, ∑ v ∈ range n, ∑ i ∈ range (min K (m + 1)),
          (if m - i < K then |f u i| * |g v (m - i)| else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
    _ = ∑ u ∈ range n, ∑ i ∈ range (min K (m + 1)), ∑ v ∈ range n,
          (if m - i < K then |f u i| * |g v (m - i)| else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ range (min K (m + 1)), ∑ u ∈ range n, ∑ v ∈ range n,
          (if m - i < K then |f u i| * |g v (m - i)| else 0) := Finset.sum_comm
    _ = ∑ i ∈ range (min K (m + 1)),
          if m - i < K then (∑ u ∈ range n, |f u i|) * (∑ v ∈ range n, |g v (m - i)|) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hm : m - i < K
        · simp only [hm, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        · simp [hm]
    _ ≤ convZ K S_A S_B m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiK : i < K := (mem_range.mp hi).trans_le (min_le_left _ _)
        by_cases hm : m - i < K
        · simp only [hm, ↓reduceIte]
          exact mul_le_mul (hf i hiK) (hg (m - i) hm) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hf i hiK))
        · simp [hm]

theorem specOpen_L1_le {d K : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K (2 ^ d) f S_A) (hg : L1Bounded K (2 ^ d) g S_B) (m : ℕ) :
    (∑ t ∈ range (2 * 2 ^ d), |specOpen d K f g t m|) ≤ convZ K S_A S_B m := by
  have h1 : ∀ t, |specOpen d K f g t m| ≤
      ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if u + v = t then |convZ K (f u) (g v) m| else 0 := by
    intro t
    calc |specOpen d K f g t m|
        ≤ ∑ u ∈ range (2 ^ d), |∑ v ∈ range (2 ^ d), if u + v = t then convZ K (f u) (g v) m else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ => by split_ifs <;> simp)
  calc ∑ t ∈ range (2 * 2 ^ d), |specOpen d K f g t m|
      ≤ ∑ t ∈ range (2 * 2 ^ d), ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = t then |convZ K (f u) (g v) m| else 0 := Finset.sum_le_sum fun t _ => h1 t
    _ = ∑ u ∈ range (2 ^ d), ∑ t ∈ range (2 * 2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = t then |convZ K (f u) (g v) m| else 0 := Finset.sum_comm
    _ = ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), ∑ t ∈ range (2 * 2 ^ d),
          if u + v = t then |convZ K (f u) (g v) m| else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), |convZ K (f u) (g v) m| := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        have hu' := mem_range.mp hu; have hv' := mem_range.mp hv
        rw [Finset.sum_eq_single (u + v)]
        · simp
        · intro t _ hne; simp [Ne.symm hne]
        · intro hnot; exfalso; exact hnot (mem_range.mpr (by omega))
    _ ≤ convZ K S_A S_B m := convZ_abs_sum_le hf hg m

theorem specOpen_entry_le {d K : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K (2 ^ d) f S_A) (hg : L1Bounded K (2 ^ d) g S_B) (t m : ℕ) :
    |specOpen d K f g t m| ≤ convZ K S_A S_B m := by
  by_cases ht : t < 2 * 2 ^ d
  · exact (Finset.single_le_sum (fun x _ => abs_nonneg _) (mem_range.mpr ht)).trans (specOpen_L1_le hf hg m)
  · have hz : specOpen d K f g t m = 0 := by
      apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv
      rw [if_neg (by omega)]
    rw [hz, abs_zero]
    exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (specOpen_L1_le hf hg m)

theorem specNeg_entry_le {d K : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K (2 ^ d) f S_A) (hg : L1Bounded K (2 ^ d) g S_B) {t : ℕ} (ht : t < 2 ^ d) (m : ℕ) :
    |specNeg d K f g t m| ≤ convZ K S_A S_B m := by
  have hle : |specNeg d K f g t m| ≤ |specOpen d K f g t m| + |specOpen d K f g (2 ^ d + t) m| :=
    abs_sub _ _
  have hsum : |specOpen d K f g t m| + |specOpen d K f g (2 ^ d + t) m| ≤
      ∑ s ∈ range (2 * 2 ^ d), |specOpen d K f g s m| := by
    rw [show 2 * 2 ^ d = 2 ^ d + 2 ^ d by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]
    exact Finset.single_le_sum
      (fun x _ => add_nonneg (abs_nonneg (specOpen d K f g x m)) (abs_nonneg (specOpen d K f g (2 ^ d + x) m)))
      (mem_range.mpr ht)
  exact (hle.trans hsum).trans (specOpen_L1_le hf hg m)

theorem specCyc_entry_le {d K : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K (2 ^ d) f S_A) (hg : L1Bounded K (2 ^ d) g S_B) {t : ℕ} (ht : t < 2 ^ d) (m : ℕ) :
    |specCyc d K f g t m| ≤ convZ K S_A S_B m := by
  have h1 : |specCyc d K f g t m| ≤
      ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if (u + v) % 2 ^ d = t then |convZ K (f u) (g v) m| else 0 := by
    calc |specCyc d K f g t m|
        ≤ ∑ u ∈ range (2 ^ d), |∑ v ∈ range (2 ^ d), if (u + v) % 2 ^ d = t then convZ K (f u) (g v) m else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ => by split_ifs <;> simp)
  have h2 : (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if (u + v) % 2 ^ d = t then |convZ K (f u) (g v) m| else 0) ≤
      ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), |convZ K (f u) (g v) m| := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> simp [abs_nonneg]
  exact (h1.trans h2).trans (convZ_abs_sum_le hf hg m)

theorem specGroup_entry_le {k K : ℕ} {f g : ℕ → ℕ → ℤ} {S_A S_B : ℕ → ℤ}
    (hf : L1Bounded K (2 * 2 ^ k) f S_A) (hg : L1Bounded K (2 * 2 ^ k) g S_B) (t m : ℕ) :
    |specGroup k K f g t m| ≤ convZ K S_A S_B m := by
  have h1 : |specGroup k K f g t m| ≤
      ∑ u ∈ range (2 * 2 ^ k), ∑ v ∈ range (2 * 2 ^ k),
        if groupMulIdx k u v = t then |convZ K (f u) (g v) m| else 0 := by
    calc |specGroup k K f g t m|
        ≤ ∑ u ∈ range (2 * 2 ^ k), |∑ v ∈ range (2 * 2 ^ k),
            if groupMulIdx k u v = t then convZ K (f u) (g v) m else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ => by split_ifs <;> simp)
  have h2 : (∑ u ∈ range (2 * 2 ^ k), ∑ v ∈ range (2 * 2 ^ k),
        if groupMulIdx k u v = t then |convZ K (f u) (g v) m| else 0) ≤
      ∑ u ∈ range (2 * 2 ^ k), ∑ v ∈ range (2 * 2 ^ k), |convZ K (f u) (g v) m| := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> simp [abs_nonneg]
  exact (h1.trans h2).trans (convZ_abs_sum_le hf hg m)

private theorem sum_ite_conv_add_left (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (fun i => a u i + b u i) (c v) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) +
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (b u) (c v) m else 0) := by
  simp only [convZ_add_left, ite_add_zero]
  simp only [Finset.sum_add_distrib]

private theorem sum_ite_conv_add_right (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (fun j => b v j + c v j) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (b v) m else 0) +
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) := by
  simp only [convZ_add_right, ite_add_zero]
  simp only [Finset.sum_add_distrib]

private theorem sum_ite_conv_sub_left (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (fun i => a u i - b u i) (c v) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) -
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (b u) (c v) m else 0) := by
  have hsub : ∀ (Q : Prop) [Decidable Q] (x y : ℤ),
      (if Q then x - y else 0) = (if Q then x else 0) - (if Q then y else 0) := by
    intro Q _ x y; split_ifs <;> simp
  simp only [convZ_sub_left, hsub, Finset.sum_sub_distrib]

private theorem sum_ite_conv_sub_right (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (fun j => b v j - c v j) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (b v) m else 0) -
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) := by
  have hsub : ∀ (Q : Prop) [Decidable Q] (x y : ℤ),
      (if Q then x - y else 0) = (if Q then x else 0) - (if Q then y else 0) := by
    intro Q _ x y; split_ifs <;> simp
  simp only [convZ_sub_right, hsub, Finset.sum_sub_distrib]

theorem specOpen_step (d K : ℕ) (f g : ℕ → ℕ → ℤ) (t m : ℕ) :
    let n := 2 ^ d
    let p0 := specOpen d K f g
    let p1 := specOpen d K (fun u => f (n + u)) (fun v => g (n + v))
    let p2 := specOpen d K (fun u i => f u i + f (n + u) i) (fun v i => g v i + g (n + v) i)
    specOpen (d + 1) K f g t m =
      (if t < 2 * n then p0 t m else 0) +
      (if n ≤ t ∧ t < 3 * n then p2 (t - n) m - p0 (t - n) m - p1 (t - n) m else 0) +
      (if 2 * n ≤ t then p1 (t - 2 * n) m else 0) := by
  intro n p0 p1 p2
  have h2n : 2 ^ (d + 1) = n + n := by rw [pow_succ]; dsimp [n]; omega
  unfold specOpen
  rw [h2n, Finset.sum_range_add]
  simp_rw [Finset.sum_range_add]
  have h00 : (∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then convZ K (f u) (g v) m else 0) =
      if t < 2 * n then p0 t m else 0 := by
    split_ifs with ht2
    · rfl
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  have h11 : (∑ u ∈ range n, ∑ v ∈ range n, if (n + u) + (n + v) = t then convZ K (f (n + u)) (g (n + v)) m else 0) =
      if 2 * n ≤ t then p1 (t - 2 * n) m else 0 := by
    split_ifs with ht2
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have heq : ((n + u) + (n + v) = t) ↔ (u + v = t - 2 * n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
      rw [if_neg (by omega)]
  have h01 : (∑ u ∈ range n, ∑ v ∈ range n, if u + (n + v) = t then convZ K (f u) (g (n + v)) m else 0) =
      if n ≤ t ∧ t < 3 * n then specOpen d K f (fun v => g (n + v)) (t - n) m else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have heq : (u + (n + v) = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  have h10 : (∑ u ∈ range n, ∑ v ∈ range n, if (n + u) + v = t then convZ K (f (n + u)) (g v) m else 0) =
      if n ≤ t ∧ t < 3 * n then specOpen d K (fun u => f (n + u)) g (t - n) m else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have heq : ((n + u) + v = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  have hp2_exp : ∀ s, p2 s m - p0 s m - p1 s m =
      specOpen d K f (fun v => g (n + v)) s m + specOpen d K (fun u => f (n + u)) g s m := by
    intro s
    dsimp [p2, p0, p1, specOpen]
    rw [sum_ite_conv_add_left n K (fun u v => u + v = s),
      sum_ite_conv_add_right n K (fun u v => u + v = s),
      sum_ite_conv_add_right n K (fun u v => u + v = s)]
    ring
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib]
  rw [h00, h01, h10, h11]
  by_cases hnt : n ≤ t ∧ t < 3 * n
  · simp only [ite_eq_left hnt, hp2_exp (t - n)]
    ring
  · simp only [ite_eq_right hnt]
    ring

theorem convZ_nonneg_of_L1 {K n : ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ} (hf : L1Bounded K n f S)
    {i : ℕ} (hi : i < K) : 0 ≤ S i :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hf i hi)

theorem convZ_SP_nonneg {K : ℕ} {S_A S_B : ℕ → ℤ}
    (hSA : ∀ i < K, 0 ≤ S_A i) (hSB : ∀ j < K, 0 ≤ S_B j) (m : ℕ) :
    0 ≤ convZ K S_A S_B m := by
  apply Finset.sum_nonneg
  intro i hi
  have hiK : i < K := (mem_range.mp hi).trans_le (min_le_left _ _)
  split_ifs with hmi
  · exact mul_nonneg (hSA i hiK) (hSB (m - i) hmi)
  · exact le_rfl

theorem encZ_zero (W n : ℕ) (hW : 1 ≤ W) :
    encZ W n (fun _ => 0) = bias W n := by
  rw [encZ, bias_eq W n hW]
  exact pack_congr W n fun _ _ => by simp only [zero_add]; exact_mod_cast Int.toNat_natCast (2 ^ (W - 1))

theorem InBounds_of_abs_le_S {W K : ℕ} {f : ℕ → ℤ} {S : ℕ → ℤ}
    (hf : ∀ m < K, |f m| ≤ S m) (hS : ∀ m < K, S m < (2 ^ (W - 1) : ℤ)) :
    InBounds W K f := fun m hm => by
  have hlt := (hf m hm).trans_lt (hS m hm)
  exact abs_lt.mp hlt |> fun ⟨l, r⟩ => ⟨l.le, r⟩

theorem convOpen_eq (W K : ℕ) (hW : 2 ≤ W) (S_A S_B : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSB0 : ∀ j < K, 0 ≤ S_B j)
    (hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (hSB : ∀ j < K, S_B j < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ)) :
    ∀ d xs ys (f g : ℕ → ℕ → ℤ),
      EncList W K (2 ^ d) xs f → EncList W K (2 ^ d) ys g →
      L1Bounded K (2 ^ d) f S_A → L1Bounded K (2 ^ d) g S_B →
      EncList W (2 * K) (2 * 2 ^ d) (convOpen (bias W K) (bias W (2 * K)) d xs ys) (specOpen d K f g) := by
  have hSP_nn : ∀ m, 0 ≤ convZ K S_A S_B m := convZ_SP_nonneg hSA0 hSB0
  have hSP1 : ∀ m < 2 * K, convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  have hSP2 : ∀ m < 2 * K, 2 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  intro d
  induction d with
  | zero =>
    intro xs ys f g hx hy hf hg
    rw [pow_zero] at hx hy hf hg ⊢
    have hp0 : InBounds W (2 * K) (specOpen 0 K f g 0) :=
      InBounds_of_abs_le_S (fun m _ => specOpen_entry_le hf hg 0 m) hSP1
    have hp0_eq : specOpen 0 K f g 0 = convZ K (f 0) (g 0) := by
      funext m; simp [specOpen]
    have hp1 : InBounds W (2 * K) (specOpen 0 K f g 1) :=
      InBounds_of_abs_le_S (fun m _ => specOpen_entry_le hf hg 1 m) hSP1
    have hp1_eq : specOpen 0 K f g 1 = fun _ => 0 := by
      funext m; simp [specOpen]
    have hmul := mulZ_eq hW (hx.2 0 (by decide)).1 (hy.2 0 (by decide)).1 (hp0_eq ▸ hp0)
    rw [← (hx.2 0 (by decide)).2, ← (hy.2 0 (by decide)).2] at hmul
    refine ⟨by simp [convOpen], fun u hu => ?_⟩
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · exact ⟨hp0, by simpa [convOpen, hp0_eq] using hmul⟩
    · refine ⟨hp1, ?_⟩
      simp only [convOpen, List.getD_cons_succ, List.getD_cons_zero]
      rw [hp1_eq, encZ_zero W (2 * K) (by omega)]
  | succ d ih =>
    intro xs ys f g hx hy hf hg
    let n := 2 ^ d
    have h2n : 2 ^ (d + 1) = 2 * n := pow_succ' 2 d
    have h2n' : 2 ^ (d + 1) = n + n := by rw [h2n]; omega
    rw [h2n] at hx hy hf hg
    let f0 := f
    let f1 : ℕ → ℕ → ℤ := fun u i => f (n + u) i
    let g0 := g
    let g1 : ℕ → ℕ → ℤ := fun v j => g (n + v) j
    let f01 : ℕ → ℕ → ℤ := fun u i => f u i + f (n + u) i
    let g01 : ℕ → ℕ → ℤ := fun v j => g v j + g (n + v) j
    have Lf0 : L1Bounded K n f0 S_A := L1_take hf
    have Lf1 : L1Bounded K n f1 S_A := L1_drop hf
    have Lf01 : L1Bounded K n f01 S_A := L1_fold_add hf
    have Lg0 : L1Bounded K n g0 S_B := L1_take hg
    have Lg1 : L1Bounded K n g1 S_B := L1_drop hg
    have Lg01 : L1Bounded K n g01 S_B := L1_fold_add hg
    have hf01_bnd : ∀ u < n, InBounds W K (f01 u) := InBounds_of_L1 Lf01 hSA
    have hg01_bnd : ∀ v < n, InBounds W K (g01 v) := InBounds_of_L1 Lg01 hSB
    have ex0 := EncList_take hx
    have ex1 := EncList_drop hx
    have ey0 := EncList_take hy
    have ey1 := EncList_drop hy
    have ex01 := EncList_add hW ex0 ex1 hf01_bnd
    have ey01 := EncList_add hW ey0 ey1 hg01_bnd
    have ip0 := ih (xs.take n) (ys.take n) f0 g0 ex0 ey0 Lf0 Lg0
    have ip1 := ih (xs.drop n) (ys.drop n) f1 g1 ex1 ey1 Lf1 Lg1
    have ip2 := ih (listAddZ (bias W K) (xs.take n) (xs.drop n))
      (listAddZ (bias W K) (ys.take n) (ys.drop n)) f01 g01 ex01 ey01 Lf01 Lg01
    let sp0 := specOpen d K f0 g0
    let sp1 := specOpen d K f1 g1
    let sp2 := specOpen d K f01 g01
    have hsp20_bnd : ∀ t < 2 * n, InBounds W (2 * K) (fun m => sp2 t m - sp0 t m) := fun t _ =>
      InBounds_of_abs_le_S (fun m _ => (abs_sub _ _).trans (by
        have h1 := specOpen_entry_le Lf01 Lg01 t m
        have h2 := specOpen_entry_le Lf0 Lg0 t m
        dsimp [sp2, sp0]; linarith)) hSP2
    have hmid_bnd : ∀ t < 2 * n, InBounds W (2 * K) (fun m => sp2 t m - sp0 t m - sp1 t m) := fun t _ =>
      InBounds_of_abs_le_S (fun m _ => (abs_sub _ _).trans (by
        have h1 := (abs_sub (sp2 t m) (sp0 t m)).trans (add_le_add (specOpen_entry_le Lf01 Lg01 t m) (specOpen_entry_le Lf0 Lg0 t m))
        have h2 := specOpen_entry_le Lf1 Lg1 t m
        dsimp [sp2, sp0, sp1]; linarith)) hSP
    have emid := EncList_sub hW (EncList_sub hW ip2 ip0 hsp20_bnd) ip1 hmid_bnd
    have emid' : EncList W (2 * K) (2 * n)
        (listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K))
          (convOpen (bias W K) (bias W (2 * K)) d (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n)))
          (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)))
          (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)))
        (fun t m => sp2 t m - sp0 t m - sp1 t m) := emid
    have eq0 := EncList_take ip0
    have eq1_raw := EncList_add hW (EncList_drop ip0) (EncList_take emid') (fun j hj => by
      refine InBounds_of_abs_le_S (fun m _ => ?_) hSP1
      have hstep := specOpen_step d K f g (n + j) m
      dsimp only at hstep
      have h2 : n + j < 2 * n := by omega
      have h3 : n ≤ n + j ∧ n + j < 3 * n := ⟨by omega, by omega⟩
      have h4 : ¬ 2 * n ≤ n + j := by omega
      rw [ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, add_zero, Nat.add_sub_cancel_left] at hstep
      have hbound := specOpen_entry_le (hf := h2n ▸ hf) (hg := h2n ▸ hg) (n + j) m
      change |specOpen d K f0 g0 (2 ^ d + j) m + (sp2 j m - sp0 j m - sp1 j m)| ≤ _
      change specOpen (d + 1) K f g (n + j) m =
        specOpen d K f0 g0 (2 ^ d + j) m + (sp2 j m - sp0 j m - sp1 j m) at hstep
      rw [← hstep]
      exact hbound)
    have eq2_raw := EncList_add hW (EncList_drop emid') (EncList_take ip1) (fun j hj => by
      refine InBounds_of_abs_le_S (fun m _ => ?_) hSP1
      have hstep := specOpen_step d K f g (2 * n + j) m
      dsimp only at hstep
      have h2 : ¬ 2 * n + j < 2 * n := by omega
      have h3 : n ≤ 2 * n + j ∧ 2 * n + j < 3 * n := ⟨by omega, by omega⟩
      have h4 : 2 * n ≤ 2 * n + j := by omega
      rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h4, zero_add] at hstep
      have hs1 : 2 * n + j - n = n + j := by omega
      have hs2 : 2 * n + j - 2 * n = j := by omega
      rw [hs1, hs2] at hstep
      have hbound := specOpen_entry_le (hf := h2n ▸ hf) (hg := h2n ▸ hg) (2 * n + j) m
      change |(sp2 (n + j) m - sp0 (n + j) m - sp1 (n + j) m) + specOpen d K f1 g1 j m| ≤ _
      change specOpen (d + 1) K f g (2 * n + j) m =
        (sp2 (n + j) m - sp0 (n + j) m - sp1 (n + j) m) + specOpen d K f1 g1 j m at hstep
      rw [← hstep]
      exact hbound)
    have eq3 := EncList_drop ip1
    have h01 := EncList_append eq0 eq1_raw
    have h23 := EncList_append eq2_raw eq3
    have h0123 := EncList_append h01 h23
    have hlen_eq : 2 * (2 * n) = 2 * 2 ^ (d + 1) := by rw [h2n]
    have hsh_eq : 1 <<< d = n := by rw [Nat.one_shiftLeft]
    unfold convOpen
    dsimp only
    rw [hsh_eq]
    have hassoc : (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)).take n ++
        listAddZ (bias W (2 * K)) ((convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)).drop n)
          ((listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K))
            (convOpen (bias W K) (bias W (2 * K)) d (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n))).take n) ++
        listAddZ (bias W (2 * K))
          ((listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K))
            (convOpen (bias W K) (bias W (2 * K)) d (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n))).drop n)
          ((convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)).take n) ++
        (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)).drop n =
        ((convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)).take n ++
         listAddZ (bias W (2 * K)) ((convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)).drop n)
          ((listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K))
            (convOpen (bias W K) (bias W (2 * K)) d (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n))).take n)) ++
        (listAddZ (bias W (2 * K))
          ((listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K))
            (convOpen (bias W K) (bias W (2 * K)) d (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)))
            (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n))).drop n)
          ((convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)).take n) ++
         (convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)).drop n) := by
      simp only [List.append_assoc]
    rw [hassoc]
    rw [← hlen_eq]
    refine EncList_congr h0123 fun t ht m _ => ?_
    have ht4 : t < 4 * n := by omega
    have hstep := specOpen_step d K f g t m
    dsimp only at hstep
    change _ = specOpen (d + 1) K f g t m
    rw [hstep]
    have hnd : 2 ^ d = n := rfl
    have h2nd : 2 * 2 ^ d = 2 * n := rfl
    by_cases h1 : t < n
    · have ha : t < 2 * n := by omega
      have hb : ¬ (n ≤ t ∧ t < 3 * n) := by omega
      have hc : ¬ 2 * n ≤ t := by omega
      simp only [hnd, h2nd, h1, ha, hb, hc, ↓reduceIte, add_zero]; rfl
    · by_cases h2 : t < 2 * n
      · have hb : n ≤ t ∧ t < 3 * n := ⟨by omega, by omega⟩
        have hc : ¬ 2 * n ≤ t := by omega
        have hn1 : ¬ t < n := h1
        have hsub : n + (t - n) = t := by omega
        simp only [hnd, h2nd, h2, hn1, hb, hc, ↓reduceIte, add_zero, hsub]
        rfl
      · by_cases h3 : t < 3 * n
        · have hb : n ≤ t ∧ t < 3 * n := ⟨by omega, h3⟩
          have hc : 2 * n ≤ t := by omega
          have hn2 : ¬ t < 2 * n := h2
          have hsub_lt : t - 2 * n < n := by omega
          have hsub1 : n + (t - 2 * n) = t - n := by omega
          simp only [hnd, h2nd, h2, hn2, hb, hc, hsub_lt, ↓reduceIte, zero_add, hsub1]
          rfl
        · have hb : ¬ (n ≤ t ∧ t < 3 * n) := by omega
          have hc : 2 * n ≤ t := by omega
          have hge : ¬ t - 2 * n < n := by omega
          have hsub : n + (t - 2 * n - n) = t - 2 * n := by omega
          simp only [hnd, h2nd, h2, hb, hc, hge, ↓reduceIte, zero_add, add_zero, hsub]
          rfl

theorem negConv_eq (W K : ℕ) (hW : 2 ≤ W) (S_A S_B : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSB0 : ∀ j < K, 0 ≤ S_B j)
    (hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (hSB : ∀ j < K, S_B j < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ)) :
    ∀ d xs ys (f g : ℕ → ℕ → ℤ),
      EncList W K (2 ^ d) xs f → EncList W K (2 ^ d) ys g →
      L1Bounded K (2 ^ d) f S_A → L1Bounded K (2 ^ d) g S_B →
      EncList W (2 * K) (2 ^ d) (negConv (bias W K) (bias W (2 * K)) d xs ys) (specNeg d K f g) := by
  have hSP_nn : ∀ m, 0 ≤ convZ K S_A S_B m := convZ_SP_nonneg hSA0 hSB0
  have hSP1 : ∀ m < 2 * K, convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  intro d xs ys f g hx hy hf hg
  cases d with
  | zero =>
    rw [pow_zero] at hx hy hf hg ⊢
    have hp0 : InBounds W (2 * K) (specNeg 0 K f g 0) :=
      InBounds_of_abs_le_S (fun m _ => specNeg_entry_le hf hg (by decide : 0 < 2 ^ 0) m) hSP1
    have hp0_eq : specNeg 0 K f g 0 = convZ K (f 0) (g 0) := by
      funext m; simp [specNeg, specOpen]
    have hmul := mulZ_eq hW (hx.2 0 (by decide)).1 (hy.2 0 (by decide)).1 (hp0_eq ▸ hp0)
    rw [← (hx.2 0 (by decide)).2, ← (hy.2 0 (by decide)).2] at hmul
    refine ⟨by simp [negConv], fun u hu => ?_⟩
    have : u = 0 := by omega
    subst this
    exact ⟨hp0, by simpa [negConv, hp0_eq] using hmul⟩
  | succ d =>
    have hco := convOpen_eq W K hW S_A S_B hSA0 hSB0 hSA hSB hSP (d + 1) xs ys f g hx hy hf hg
    have hsub := EncList_sub hW (EncList_take hco) (EncList_drop hco) fun t ht => by
      exact InBounds_of_abs_le_S (fun m _ => specNeg_entry_le hf hg ht m) hSP1
    unfold negConv negReduce
    dsimp only
    rw [Nat.one_shiftLeft]
    exact hsub

theorem specCyc_step (d K : ℕ) (f g : ℕ → ℕ → ℤ) {t : ℕ} (ht : t < 2 ^ d) (m : ℕ) :
    let n := 2 ^ d
    let fe : ℕ → ℕ → ℤ := fun u i => f u i + f (n + u) i
    let fo : ℕ → ℕ → ℤ := fun u i => f u i - f (n + u) i
    let ge : ℕ → ℕ → ℤ := fun v j => g v j + g (n + v) j
    let go : ℕ → ℕ → ℤ := fun v j => g v j - g (n + v) j
    specCyc d K fe ge t m + specNeg d K fo go t m = 2 * specCyc (d + 1) K f g t m ∧
    specCyc d K fe ge t m - specNeg d K fo go t m = 2 * specCyc (d + 1) K f g (n + t) m := by
  intro n fe fo ge go
  have h2n : 2 ^ (d + 1) = n + n := by rw [pow_succ]; dsimp [n]; omega
  have hexp : ∀ u v : ℕ,
      convZ K (fe u) (ge v) m + convZ K (fo u) (go v) m =
        2 * (convZ K (f u) (g v) m + convZ K (f (n + u)) (g (n + v)) m) ∧
      convZ K (fe u) (ge v) m - convZ K (fo u) (go v) m =
        2 * (convZ K (f u) (g (n + v)) m + convZ K (f (n + u)) (g v) m) := by
    intro u v
    dsimp [fe, fo, ge, go]
    simp only [convZ_add_left, convZ_add_right, convZ_sub_left, convZ_sub_right]
    constructor <;> ring
  have hmod_cases : ∀ u < n, ∀ v < n,
      (u + v < n ∧ ((u + v) % n = t ↔ u + v = t) ∧ ¬ (u + v = n + t) ∧
        ((u + v) % (2 * n) = t ↔ u + v = t) ∧
        (((n + u) + (n + v)) % (2 * n) = t ↔ u + v = t) ∧
        ((u + (n + v)) % (2 * n) = t ↔ False) ∧
        (((n + u) + v) % (2 * n) = t ↔ False) ∧
        ((u + v) % (2 * n) = n + t ↔ False) ∧
        (((n + u) + (n + v)) % (2 * n) = n + t ↔ False) ∧
        ((u + (n + v)) % (2 * n) = n + t ↔ u + v = t) ∧
        (((n + u) + v) % (2 * n) = n + t ↔ u + v = t)) ∨
      (n ≤ u + v ∧ ¬ (u + v = t) ∧ ((u + v) % n = t ↔ u + v = n + t) ∧
        ((u + v) % (2 * n) = t ↔ False) ∧
        (((n + u) + (n + v)) % (2 * n) = t ↔ False) ∧
        ((u + (n + v)) % (2 * n) = t ↔ u + v = n + t) ∧
        (((n + u) + v) % (2 * n) = t ↔ u + v = n + t) ∧
        ((u + v) % (2 * n) = n + t ↔ u + v = n + t) ∧
        (((n + u) + (n + v)) % (2 * n) = n + t ↔ u + v = n + t) ∧
        ((u + (n + v)) % (2 * n) = n + t ↔ False) ∧
        (((n + u) + v) % (2 * n) = n + t ↔ False)) := by
    intro u hu v hv
    by_cases hlt : u + v < n
    · left
      have e1 : (u + v) % n = u + v := Nat.mod_eq_of_lt hlt
      have e2 : (u + v) % (2 * n) = u + v := Nat.mod_eq_of_lt (by omega)
      have e3 : ((n + u) + (n + v)) % (2 * n) = u + v := by
        rw [show (n + u) + (n + v) = 2 * n + (u + v) by omega, Nat.add_mod_left, e2]
      have e4 : (u + (n + v)) % (2 * n) = n + (u + v) := by
        rw [show u + (n + v) = n + (u + v) by omega]; exact Nat.mod_eq_of_lt (by omega)
      have e5 : ((n + u) + v) % (2 * n) = n + (u + v) := by
        rw [show (n + u) + v = n + (u + v) by omega]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hlt, ⟨fun h => by rw [e1] at h; exact h, fun h => by rw [e1, h]⟩, by omega,
        ⟨fun h => by rw [e2] at h; exact h, fun h => by rw [e2, h]⟩,
        ⟨fun h => by rw [e3] at h; exact h, fun h => by rw [e3, h]⟩,
        ⟨fun h => by rw [e4] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e5] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e2] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e3] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e4] at h; omega, fun h => by rw [e4]; omega⟩,
        ⟨fun h => by rw [e5] at h; omega, fun h => by rw [e5]; omega⟩⟩
    · right
      have hge : n ≤ u + v := by omega
      have hsub : u + v - n < n := by omega
      have e1 : (u + v) % n = u + v - n := by
        conv_lhs => rw [← Nat.add_sub_cancel' hge]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      have e2 : (u + v) % (2 * n) = u + v := Nat.mod_eq_of_lt (by omega)
      have e3 : ((n + u) + (n + v)) % (2 * n) = u + v := by
        rw [show (n + u) + (n + v) = 2 * n + (u + v) by omega, Nat.add_mod_left, e2]
      have e4 : (u + (n + v)) % (2 * n) = u + v - n := by
        rw [show u + (n + v) = 2 * n + (u + v - n) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (hsub.trans (by omega : n < 2 * n))
      have e5 : ((n + u) + v) % (2 * n) = u + v - n := by
        rw [show (n + u) + v = 2 * n + (u + v - n) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (hsub.trans (by omega : n < 2 * n))
      refine ⟨hge, by omega, ⟨fun h => by rw [e1] at h; omega, fun h => by rw [e1]; omega⟩,
        ⟨fun h => by rw [e2] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e3] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e4] at h; omega, fun h => by rw [e4]; omega⟩,
        ⟨fun h => by rw [e5] at h; omega, fun h => by rw [e5]; omega⟩,
        ⟨fun h => by rw [e2] at h; exact h, fun h => by rw [e2, h]⟩,
        ⟨fun h => by rw [e3] at h; exact h, fun h => by rw [e3, h]⟩,
        ⟨fun h => by rw [e4] at h; omega, False.elim⟩,
        ⟨fun h => by rw [e5] at h; omega, False.elim⟩⟩
  have splitCyc : ∀ s, 2 * specCyc (d + 1) K f g s m =
      ∑ u ∈ range n, ∑ v ∈ range n, 2 * (
        (if (u + v) % (2 * n) = s then convZ K (f u) (g v) m else 0) +
        (if ((n + u) + (n + v)) % (2 * n) = s then convZ K (f (n + u)) (g (n + v)) m else 0) +
        (if (u + (n + v)) % (2 * n) = s then convZ K (f u) (g (n + v)) m else 0) +
        (if ((n + u) + v) % (2 * n) = s then convZ K (f (n + u)) (g v) m else 0)) := by
    intro s
    unfold specCyc
    rw [h2n, show n + n = 2 * n by omega, show (2 * n) = n + n by omega, Finset.sum_range_add]
    simp only [Finset.sum_range_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    ring
  rw [splitCyc t, splitCyc (n + t)]
  unfold specCyc specNeg specOpen
  change (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fe u) (ge v) m else 0) +
      ((∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then convZ K (fo u) (go v) m else 0) -
       ∑ u ∈ range n, ∑ v ∈ range n, if u + v = n + t then convZ K (fo u) (go v) m else 0) = _ ∧
    (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fe u) (ge v) m else 0) -
      ((∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then convZ K (fo u) (go v) m else 0) -
       ∑ u ∈ range n, ∑ v ∈ range n, if u + v = n + t then convZ K (fo u) (go v) m else 0) = _
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hnd : 2 ^ d = n := rfl
  constructor <;> apply Finset.sum_congr rfl <;> intro u hu <;> apply Finset.sum_congr rfl <;> intro v hv <;>
    have hu' := mem_range.mp hu <;> have hv' := mem_range.mp hv <;>
    rcases hmod_cases u hu' v hv' with
      ⟨_, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ | ⟨_, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  · simp only [hnd, c1, c2, c3, c4, c5, c6, ite_false]
    split_ifs <;> try contradiction
    · simp only [add_zero, zero_add, sub_zero]; exact (hexp u v).1
    · simp
  · simp only [hnd, c1, c2, c3, c4, c5, c6, ite_false]
    split_ifs <;> try contradiction
    · simp only [add_zero, zero_add, sub_zero]; have := (hexp u v).2; linarith
    · simp
  · simp only [hnd, c1, c2, c7, c8, c9, c10, ite_false]
    split_ifs <;> try contradiction
    · simp only [add_zero, zero_add, sub_zero]; exact (hexp u v).2
    · simp
  · simp only [hnd, c1, c2, c7, c8, c9, c10, ite_false]
    split_ifs <;> try contradiction
    · simp only [add_zero, zero_add, sub_zero]; have := (hexp u v).1; linarith
    · simp

theorem cycConv_eq (W K : ℕ) (hW : 2 ≤ W) (S_A S_B : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSB0 : ∀ j < K, 0 ≤ S_B j)
    (hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (hSB : ∀ j < K, S_B j < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ)) :
    ∀ d xs ys (f g : ℕ → ℕ → ℤ),
      EncList W K (2 ^ d) xs f → EncList W K (2 ^ d) ys g →
      L1Bounded K (2 ^ d) f S_A → L1Bounded K (2 ^ d) g S_B →
      EncList W (2 * K) (2 ^ d) (cycConv (bias W K) (bias W (2 * K)) (halfBias W (2 * K)) d xs ys) (specCyc d K f g) := by
  have hSP_nn : ∀ m, 0 ≤ convZ K S_A S_B m := convZ_SP_nonneg hSA0 hSB0
  have hSP1 : ∀ m < 2 * K, convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  have hSP2 : ∀ m < 2 * K, 2 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  intro d
  induction d with
  | zero =>
    intro xs ys f g hx hy hf hg
    rw [pow_zero] at hx hy hf hg ⊢
    have hp0 : InBounds W (2 * K) (specCyc 0 K f g 0) :=
      InBounds_of_abs_le_S (fun m _ => specCyc_entry_le hf hg (by decide : 0 < 2 ^ 0) m) hSP1
    have hp0_eq : specCyc 0 K f g 0 = convZ K (f 0) (g 0) := by
      funext m; simp [specCyc]
    have hmul := mulZ_eq hW (hx.2 0 (by decide)).1 (hy.2 0 (by decide)).1 (hp0_eq ▸ hp0)
    rw [← (hx.2 0 (by decide)).2, ← (hy.2 0 (by decide)).2] at hmul
    refine ⟨by simp [cycConv], fun u hu => ?_⟩
    have : u = 0 := by omega
    subst this
    exact ⟨hp0, by simpa [cycConv, hp0_eq] using hmul⟩
  | succ d ih =>
    intro xs ys f g hx hy hf hg
    let n := 2 ^ d
    have h2n : 2 ^ (d + 1) = 2 * n := pow_succ' 2 d
    rw [h2n] at hx hy hf hg
    let fe : ℕ → ℕ → ℤ := fun u i => f u i + f (n + u) i
    let fo : ℕ → ℕ → ℤ := fun u i => f u i - f (n + u) i
    let ge : ℕ → ℕ → ℤ := fun v j => g v j + g (n + v) j
    let go : ℕ → ℕ → ℤ := fun v j => g v j - g (n + v) j
    have Lfe := L1_fold_add hf; have Lfo := L1_fold_sub hf
    have Lge := L1_fold_add hg; have Lgo := L1_fold_sub hg
    have ex_e := EncList_add hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 Lfe hSA)
    have ex_o := EncList_sub hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 Lfo hSA)
    have ey_e := EncList_add hW (EncList_take hy) (EncList_drop hy) (InBounds_of_L1 Lge hSB)
    have ey_o := EncList_sub hW (EncList_take hy) (EncList_drop hy) (InBounds_of_L1 Lgo hSB)
    have ieven := ih _ _ fe ge ex_e ey_e Lfe Lge
    have iodd := negConv_eq W K hW S_A S_B hSA0 hSB0 hSA hSB hSP d _ _ fo go ex_o ey_o Lfo Lgo
    have hadd_bnd : ∀ t < n, InBounds W (2 * K) (fun m => specCyc d K fe ge t m + specNeg d K fo go t m) := fun t ht =>
      InBounds_of_abs_le_S (fun m _ => (abs_add_le _ _).trans (by
        have h1 := specCyc_entry_le Lfe Lge ht m
        have h2 := specNeg_entry_le Lfo Lgo ht m
        linarith)) hSP2
    have hsub_bnd : ∀ t < n, InBounds W (2 * K) (fun m => specCyc d K fe ge t m - specNeg d K fo go t m) := fun t ht =>
      InBounds_of_abs_le_S (fun m _ => (abs_sub _ _).trans (by
        have h1 := specCyc_entry_le Lfe Lge ht m
        have h2 := specNeg_entry_le Lfo Lgo ht m
        linarith)) hSP2
    have hdiv_even : ∀ t < n, ∀ m < 2 * K, (2 : ℤ) ∣ (specCyc d K fe ge t m + specNeg d K fo go t m) :=
      fun t ht m _ => ⟨specCyc (d + 1) K f g t m, (specCyc_step d K f g ht m).1⟩
    have hdiv_odd : ∀ t < n, ∀ m < 2 * K, (2 : ℤ) ∣ (specCyc d K fe ge t m - specNeg d K fo go t m) :=
      fun t ht m _ => ⟨specCyc (d + 1) K f g (n + t) m, (specCyc_step d K f g ht m).2⟩
    have hlo := EncList_div2 hW (EncList_add hW ieven iodd hadd_bnd) hdiv_even
    have hhi := EncList_div2 hW (EncList_sub hW ieven iodd hsub_bnd) hdiv_odd
    have hjoin := EncList_append hlo hhi
    unfold cycConv
    dsimp only
    rw [Nat.one_shiftLeft, h2n]
    refine EncList_congr hjoin fun t ht m _ => ?_
    by_cases hlt : t < n
    · rw [if_pos hlt, (specCyc_step d K f g hlt m).1, Int.mul_ediv_cancel_left _ (by decide)]
    · have hlt' : t - n < n := by omega
      rw [if_neg hlt, (specCyc_step d K f g hlt' m).2, Int.mul_ediv_cancel_left _ (by decide),
        show n + (t - n) = t by omega]

theorem specGroup_step (k K : ℕ) (f g : ℕ → ℕ → ℤ) {t : ℕ} (ht : t < 2 ^ k) (m : ℕ) :
    let n := 2 ^ k
    let fp : ℕ → ℕ → ℤ := fun u i => f u i + f (n + u) i
    let fm : ℕ → ℕ → ℤ := fun u i => f u i - f (n + u) i
    let gp : ℕ → ℕ → ℤ := fun v j => g v j + g (n + v) j
    let gm : ℕ → ℕ → ℤ := fun v j => g v j - g (n + v) j
    specCyc k K fp gp t m + specCyc k K fm gm t m = 2 * specGroup k K f g t m ∧
    specCyc k K fp gp t m - specCyc k K fm gm t m = 2 * specGroup k K f g (n + t) m := by
  intro n fp fm gp gm
  have hexp : ∀ u v : ℕ,
      convZ K (fp u) (gp v) m + convZ K (fm u) (gm v) m =
        2 * (convZ K (f u) (g v) m + convZ K (f (n + u)) (g (n + v)) m) ∧
      convZ K (fp u) (gp v) m - convZ K (fm u) (gm v) m =
        2 * (convZ K (f u) (g (n + v)) m + convZ K (f (n + u)) (g v) m) := by
    intro u v
    dsimp [fp, fm, gp, gm]
    simp only [convZ_add_left, convZ_add_right, convZ_sub_left, convZ_sub_right]
    constructor <;> ring
  have hgrp : ∀ s u v, u < 2 * n → v < 2 * n →
      (groupMulIdx k u v = (s * n + t) ↔ (u / n ^^^ v / n = s ∧ (u % n + v % n) % n = t)) := by
    intro s u v hu hv
    unfold groupMulIdx
    rw [Nat.one_shiftLeft]
    dsimp only [n]
    have hmod1 : (u % n + v % n) % n < n := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hnp : 0 < n := Nat.two_pow_pos k
    constructor
    · intro heq
      have hd := congrArg (· / n) heq
      have hm := congrArg (· % n) heq
      rw [Nat.mul_comm _ n, Nat.mul_add_div hnp, Nat.div_eq_of_lt hmod1, Nat.add_zero,
        Nat.mul_comm s n, Nat.mul_add_div hnp, Nat.div_eq_of_lt ht, Nat.add_zero] at hd
      rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod1,
        Nat.mul_comm s n, Nat.mul_add_mod, Nat.mod_eq_of_lt ht] at hm
      exact ⟨hd, hm⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  have splitGrp : ∀ s, 2 * specGroup k K f g (s * n + t) m =
      ∑ u ∈ range n, ∑ v ∈ range n, 2 * (
        (if groupMulIdx k u v = s * n + t then convZ K (f u) (g v) m else 0) +
        (if groupMulIdx k (n + u) (n + v) = s * n + t then convZ K (f (n + u)) (g (n + v)) m else 0) +
        (if groupMulIdx k u (n + v) = s * n + t then convZ K (f u) (g (n + v)) m else 0) +
        (if groupMulIdx k (n + u) v = s * n + t then convZ K (f (n + u)) (g v) m else 0)) := by
    intro s
    unfold specGroup
    rw [show 2 * 2 ^ k = n + n by dsimp [n]; omega, Finset.sum_range_add]
    simp only [Finset.sum_range_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    ring
  have hg0 := splitGrp 0
  have hg1 := splitGrp 1
  simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at hg0 hg1
  rw [hg0, hg1]
  change (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fp u) (gp v) m else 0) +
      (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fm u) (gm v) m else 0) = _ ∧
    (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fp u) (gp v) m else 0) -
      (∑ u ∈ range n, ∑ v ∈ range n, if (u + v) % n = t then convZ K (fm u) (gm v) m else 0) = _
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hnk : 2 ^ k = n := rfl
  constructor <;> apply Finset.sum_congr rfl <;> intro u hu <;> apply Finset.sum_congr rfl <;> intro v hv
  all_goals
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    have np : 0 < n := Nat.two_pow_pos k
    have div0 : ∀ a < n, a / n = 0 := fun a ha => Nat.div_eq_of_lt ha
    have div1 : ∀ a < n, (n + a) / n = 1 := fun a ha => by
      have hlt : n + a < 2 * n := by omega
      exact Nat.div_eq_of_lt_le (by omega) hlt
    have mod0 : ∀ a < n, a % n = a := fun a ha => Nat.mod_eq_of_lt ha
    have mod1 : ∀ a < n, (n + a) % n = a := fun a ha => by rw [Nat.add_mod_left, mod0 a ha]
    have g00_0 : groupMulIdx k u v = t ↔ (u + v) % n = t := by
      simpa [div0 u hu', div0 v hv', mod0 u hu', mod0 v hv'] using hgrp 0 u v (by omega) (by omega)
    have g11_0 : groupMulIdx k (n + u) (n + v) = t ↔ (u + v) % n = t := by
      simpa [div1 u hu', div1 v hv', mod1 u hu', mod1 v hv'] using hgrp 0 (n + u) (n + v) (by omega) (by omega)
    have g01_0 : groupMulIdx k u (n + v) = t ↔ False := by
      simpa [div0 u hu', div1 v hv', mod0 u hu', mod1 v hv'] using hgrp 0 u (n + v) (by omega) (by omega)
    have g10_0 : groupMulIdx k (n + u) v = t ↔ False := by
      simpa [div1 u hu', div0 v hv', mod1 u hu', mod0 v hv'] using hgrp 0 (n + u) v (by omega) (by omega)
    have g00_1 : groupMulIdx k u v = n + t ↔ False := by
      simpa [div0 u hu', div0 v hv', mod0 u hu', mod0 v hv'] using hgrp 1 u v (by omega) (by omega)
    have g11_1 : groupMulIdx k (n + u) (n + v) = n + t ↔ False := by
      simpa [div1 u hu', div1 v hv', mod1 u hu', mod1 v hv'] using hgrp 1 (n + u) (n + v) (by omega) (by omega)
    have g01_1 : groupMulIdx k u (n + v) = n + t ↔ (u + v) % n = t := by
      simpa [div0 u hu', div1 v hv', mod0 u hu', mod1 v hv'] using hgrp 1 u (n + v) (by omega) (by omega)
    have g10_1 : groupMulIdx k (n + u) v = n + t ↔ (u + v) % n = t := by
      simpa [div1 u hu', div0 v hv', mod1 u hu', mod0 v hv'] using hgrp 1 (n + u) v (by omega) (by omega)
  · simp only [hnk, g00_0, g11_0, g01_0, g10_0, ite_false, add_zero]
    split_ifs <;> try contradiction
    · exact (hexp u v).1
    · simp
  · simp only [hnk, g00_1, g11_1, g01_1, g10_1, ite_false, add_zero, zero_add]
    split_ifs <;> try contradiction
    · exact (hexp u v).2
    · simp

theorem groupConv_eq (W K k : ℕ) (hW : 2 ≤ W) (S_A S_B : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSB0 : ∀ j < K, 0 ≤ S_B j)
    (hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (hSB : ∀ j < K, S_B j < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ))
    {xs ys : List ℕ} {f g : ℕ → ℕ → ℤ}
    (hx : EncList W K (2 * 2 ^ k) xs f) (hy : EncList W K (2 * 2 ^ k) ys g)
    (hf : L1Bounded K (2 * 2 ^ k) f S_A) (hg : L1Bounded K (2 * 2 ^ k) g S_B) :
    EncList W (2 * K) (2 * 2 ^ k) (groupConv k W K xs ys) (specGroup k K f g) := by
  have hSP_nn : ∀ m, 0 ≤ convZ K S_A S_B m := convZ_SP_nonneg hSA0 hSB0
  have hSP2 : ∀ m < 2 * K, 2 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  let m := 2 ^ k
  let fp : ℕ → ℕ → ℤ := fun u i => f u i + f (m + u) i
  let fm : ℕ → ℕ → ℤ := fun u i => f u i - f (m + u) i
  let gp : ℕ → ℕ → ℤ := fun v j => g v j + g (m + v) j
  let gm : ℕ → ℕ → ℤ := fun v j => g v j - g (m + v) j
  have Lfp := L1_fold_add hf; have Lfm := L1_fold_sub hf
  have Lgp := L1_fold_add hg; have Lgm := L1_fold_sub hg
  have ex_p := EncList_add hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 Lfp hSA)
  have ex_m := EncList_sub hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 Lfm hSA)
  have ey_p := EncList_add hW (EncList_take hy) (EncList_drop hy) (InBounds_of_L1 Lgp hSB)
  have ey_m := EncList_sub hW (EncList_take hy) (EncList_drop hy) (InBounds_of_L1 Lgm hSB)
  have icp := cycConv_eq W K hW S_A S_B hSA0 hSB0 hSA hSB hSP k _ _ fp gp ex_p ey_p Lfp Lgp
  have icm := cycConv_eq W K hW S_A S_B hSA0 hSB0 hSA hSB hSP k _ _ fm gm ex_m ey_m Lfm Lgm
  have hadd_bnd : ∀ t < m, InBounds W (2 * K) (fun i => specCyc k K fp gp t i + specCyc k K fm gm t i) := fun t ht =>
    InBounds_of_abs_le_S (fun i _ => (abs_add_le _ _).trans (by
      have h1 := specCyc_entry_le Lfp Lgp ht i
      have h2 := specCyc_entry_le Lfm Lgm ht i
      linarith)) hSP2
  have hsub_bnd : ∀ t < m, InBounds W (2 * K) (fun i => specCyc k K fp gp t i - specCyc k K fm gm t i) := fun t ht =>
    InBounds_of_abs_le_S (fun i _ => (abs_sub _ _).trans (by
      have h1 := specCyc_entry_le Lfp Lgp ht i
      have h2 := specCyc_entry_le Lfm Lgm ht i
      linarith)) hSP2
  have hdiv_add : ∀ t < m, ∀ i < 2 * K, (2 : ℤ) ∣ (specCyc k K fp gp t i + specCyc k K fm gm t i) :=
    fun t ht i _ => ⟨specGroup k K f g t i, (specGroup_step k K f g ht i).1⟩
  have hdiv_sub : ∀ t < m, ∀ i < 2 * K, (2 : ℤ) ∣ (specCyc k K fp gp t i - specCyc k K fm gm t i) :=
    fun t ht i _ => ⟨specGroup k K f g (m + t) i, (specGroup_step k K f g ht i).2⟩
  have hlo := EncList_div2 hW (EncList_add hW icp icm hadd_bnd) hdiv_add
  have hhi := EncList_div2 hW (EncList_sub hW icp icm hsub_bnd) hdiv_sub
  have hjoin := EncList_append hlo hhi
  unfold groupConv
  dsimp only
  rw [Nat.one_shiftLeft]
  refine EncList_congr hjoin fun t ht i _ => ?_
  by_cases hlt : t < m
  · rw [if_pos hlt, (specGroup_step k K f g hlt i).1, Int.mul_ediv_cancel_left _ (by decide)]
  · have hlt' : t - m < m := by omega
    rw [if_neg hlt, (specGroup_step k K f g hlt' i).2, Int.mul_ediv_cancel_left _ (by decide),
      show m + (t - m) = t by omega]

/-! ## Fast Zero-Free Int-Karatsuba Negacyclic Convolution (`negConvI`, `negSqI`) -/

def listAddI (xs ys : List ℤ) : List ℤ :=
  List.zipWith (· + ·) xs ys

def listSubI (xs ys : List ℤ) : List ℤ :=
  List.zipWith (· - ·) xs ys

def convOpenI : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => [xs.getD 0 0 * ys.getD 0 0]
  | d + 1, xs, ys =>
    let n := 1 <<< d
    let x0 := xs.take n
    let x1 := xs.drop n
    let y0 := ys.take n
    let y1 := ys.drop n
    let p0 := convOpenI d x0 y0
    let p1 := convOpenI d x1 y1
    let p2 := convOpenI d (listAddI x0 x1) (listAddI y0 y1)
    let mid := listSubI (listSubI p2 p0) p1
    let m0 := mid.take (n - 1)
    let mMid := mid.getD (n - 1) 0
    let m1 := mid.drop n
    p0.take n ++ listAddI (p0.drop n) m0 ++ [mMid] ++ listAddI m1 (p1.take (n - 1)) ++ p1.drop (n - 1)

def convOpenSqI : ℕ → List ℤ → List ℤ
  | 0, xs =>
    let a := xs.getD 0 0
    [a * a]
  | d + 1, xs =>
    let n := 1 <<< d
    let x0 := xs.take n
    let x1 := xs.drop n
    let p0 := convOpenSqI d x0
    let p1 := convOpenSqI d x1
    let p2 := convOpenSqI d (listAddI x0 x1)
    let mid := listSubI (listSubI p2 p0) p1
    let m0 := mid.take (n - 1)
    let mMid := mid.getD (n - 1) 0
    let m1 := mid.drop n
    p0.take n ++ listAddI (p0.drop n) m0 ++ [mMid] ++ listAddI m1 (p1.take (n - 1)) ++ p1.drop (n - 1)

theorem convOpenSqI_eq_convOpenI (d : ℕ) (xs : List ℤ) :
    convOpenSqI d xs = convOpenI d xs xs := by
  induction d generalizing xs with
  | zero => simp [convOpenSqI, convOpenI]
  | succ d ih => simp only [convOpenSqI, convOpenI, ih]

def negReduceI (d : ℕ) (cs : List ℤ) : List ℤ :=
  let n := 1 <<< d
  listSubI (cs.take (n - 1)) (cs.drop n) ++ [cs.getD (n - 1) 0]

def negConvI (bK b2K d : ℕ) (xs ys : List ℕ) : List ℕ :=
  let bKi : ℤ := (bK : ℤ)
  let b2Ki : ℤ := (b2K : ℤ)
  let zsA := xs.map (fun (x : ℕ) => (x : ℤ) - bKi)
  let zsB := ys.map (fun (y : ℕ) => (y : ℤ) - bKi)
  (negReduceI d (convOpenI d zsA zsB)).map (fun z => (z + b2Ki).toNat)

def negSqI (bK b2K d : ℕ) (xs : List ℕ) : List ℕ :=
  let bKi : ℤ := (bK : ℤ)
  let b2Ki : ℤ := (b2K : ℤ)
  let zs := xs.map (fun (x : ℕ) => (x : ℤ) - bKi)
  (negReduceI d (convOpenSqI d zs)).map (fun z => (z + b2Ki).toNat)

theorem negSqI_eq_negConvI (bK b2K d : ℕ) (xs : List ℕ) :
    negSqI bK b2K d xs = negConvI bK b2K d xs xs := by
  simp only [negSqI, negConvI, convOpenSqI_eq_convOpenI]

theorem convOpenI_len (d : ℕ) : ∀ xs ys : List ℤ, (convOpenI d xs ys).length = 2 * 2 ^ d - 1 := by
  induction d with
  | zero => intro xs ys; simp [convOpenI]
  | succ d ih =>
    intro xs ys
    have hp := Nat.two_pow_pos d
    let x0 := xs.take (1 <<< d); let x1 := xs.drop (1 <<< d)
    let y0 := ys.take (1 <<< d); let y1 := ys.drop (1 <<< d)
    let p0 := convOpenI d x0 y0; let p1 := convOpenI d x1 y1
    let p2 := convOpenI d (listAddI x0 x1) (listAddI y0 y1)
    let mid := listSubI (listSubI p2 p0) p1
    have h0 : p0.length = 2 * 2 ^ d - 1 := ih x0 y0
    have h1 : p1.length = 2 * 2 ^ d - 1 := ih x1 y1
    have h2 : p2.length = 2 * 2 ^ d - 1 := ih _ _
    have hmid : mid.length = 2 * 2 ^ d - 1 := by simp [mid, listSubI, h0, h1, h2]
    change (p0.take (1 <<< d) ++ listAddI (p0.drop (1 <<< d)) (mid.take ((1 <<< d) - 1)) ++
      [mid.getD ((1 <<< d) - 1) 0] ++ listAddI (mid.drop (1 <<< d)) (p1.take ((1 <<< d) - 1)) ++
      p1.drop ((1 <<< d) - 1)).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop, listAddI, List.length_zipWith, h0, h1, hmid, Nat.one_shiftLeft, pow_succ']
    omega

theorem negReduceI_len (d : ℕ) {cs : List ℤ} (hcs : cs.length = 2 * 2 ^ d - 1) :
    (negReduceI d cs).length = 2 ^ d := by
  have hp := Nat.two_pow_pos d
  unfold negReduceI
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil, listSubI,
    List.length_zipWith, List.length_take, List.length_drop, Nat.one_shiftLeft, hcs]
  omega

theorem negConvI_len (bK b2K d : ℕ) (xs ys : List ℕ) :
    (negConvI bK b2K d xs ys).length = 2 ^ d := by
  unfold negConvI
  simp only [List.length_map]
  exact negReduceI_len d (convOpenI_len d _ _)

theorem negSqI_len (bK b2K d : ℕ) (xs : List ℕ) :
    (negSqI bK b2K d xs).length = 2 ^ d := by
  rw [negSqI_eq_negConvI]
  exact negConvI_len bK b2K d xs xs

private theorem getD_takeI {xs : List ℤ} {n i : ℕ} (hi : i < n) :
    (xs.take n).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

private theorem getD_dropI {xs : List ℤ} {n i : ℕ} :
    (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_append_ltI {xs ys : List ℤ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_geI {xs ys : List ℤ} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_zipWithI {f : ℤ → ℤ → ℤ} {xs ys : List ℤ} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, hx, hy]

private theorem getD_append5 (A0 A1 A2 A3 A4 : List ℤ) (n t : ℕ) (hn : 0 < n)
    (h0 : A0.length = n) (h1 : A1.length = n - 1) (h2 : A2.length = 1)
    (h3 : A3.length = n - 1) :
    (A0 ++ A1 ++ A2 ++ A3 ++ A4).getD t 0 =
      if t < n then A0.getD t 0
      else if t < 2 * n - 1 then A1.getD (t - n) 0
      else if t = 2 * n - 1 then A2.getD 0 0
      else if t < 3 * n - 1 then A3.getD (t - 2 * n) 0
      else A4.getD (t - (3 * n - 1)) 0 := by
  have hL2 : (A0 ++ A1).length = 2 * n - 1 := by rw [List.length_append, h0, h1]; omega
  have hL3 : (A0 ++ A1 ++ A2).length = 2 * n := by rw [List.length_append, hL2, h2]; omega
  have hL4 : (A0 ++ A1 ++ A2 ++ A3).length = 3 * n - 1 := by rw [List.length_append, hL3, h3]; omega
  by_cases hc0 : t < n
  · rw [if_pos hc0, getD_append_ltI (hL4 ▸ by omega), getD_append_ltI (hL3 ▸ by omega),
      getD_append_ltI (hL2 ▸ by omega), getD_append_ltI (h0 ▸ hc0)]
  · rw [if_neg hc0]
    by_cases hc1 : t < 2 * n - 1
    · rw [if_pos hc1, getD_append_ltI (hL4 ▸ by omega), getD_append_ltI (hL3 ▸ by omega),
        getD_append_ltI (hL2 ▸ hc1), getD_append_geI (h0 ▸ by omega), h0]
    · rw [if_neg hc1]
      by_cases hc2 : t = 2 * n - 1
      · subst hc2
        rw [if_pos rfl, getD_append_ltI (hL4 ▸ by omega), getD_append_ltI (hL3 ▸ by omega),
          getD_append_geI (hL2 ▸ le_rfl), hL2, Nat.sub_self]
      · rw [if_neg hc2]
        by_cases hc3 : t < 3 * n - 1
        · rw [if_pos hc3, getD_append_ltI (hL4 ▸ hc3), getD_append_geI (hL3 ▸ by omega), hL3]
        · rw [if_neg hc3, getD_append_geI (hL4 ▸ by omega), hL4]

private def openSpecI (n : ℕ) (xs ys : List ℤ) (s : ℕ) : ℤ :=
  ∑ u ∈ range n, ∑ v ∈ range n, if u + v = s then xs.getD u 0 * ys.getD v 0 else 0

private theorem openSpecI_vanish (n s : ℕ) (xs ys : List ℤ) (hs : 2 * n - 1 ≤ s) :
    openSpecI n xs ys s = 0 := by
  apply Finset.sum_eq_zero; intro u hu
  apply Finset.sum_eq_zero; intro v hv
  have := mem_range.mp hu; have := mem_range.mp hv
  rw [if_neg (by omega)]

private theorem openSpecI_cross (n s : ℕ) (x0 x1 y0 y1 : List ℤ)
    (hx0 : x0.length = n) (hx1 : x1.length = n)
    (hy0 : y0.length = n) (hy1 : y1.length = n) :
    openSpecI n (listAddI x0 x1) (listAddI y0 y1) s - openSpecI n x0 y0 s - openSpecI n x1 y1 s =
      openSpecI n x0 y1 s + openSpecI n x1 y0 s := by
  have hx01 : ∀ u ∈ range n, (listAddI x0 x1).getD u 0 = x0.getD u 0 + x1.getD u 0 := fun u hu => by
    rw [listAddI, getD_zipWithI (hx0 ▸ mem_range.mp hu) (hx1 ▸ mem_range.mp hu)]
  have hy01 : ∀ v ∈ range n, (listAddI y0 y1).getD v 0 = y0.getD v 0 + y1.getD v 0 := fun v hv => by
    rw [listAddI, getD_zipWithI (hy0 ▸ mem_range.mp hv) (hy1 ▸ mem_range.mp hv)]
  have hP2 : openSpecI n (listAddI x0 x1) (listAddI y0 y1) s =
      openSpecI n x0 y0 s + openSpecI n x0 y1 s + openSpecI n x1 y0 s + openSpecI n x1 y1 s := by
    dsimp [openSpecI]
    have hterm : (∑ u ∈ range n, ∑ v ∈ range n,
          if u + v = s then (listAddI x0 x1).getD u 0 * (listAddI y0 y1).getD v 0 else 0) =
        ∑ u ∈ range n, ∑ v ∈ range n,
          ((if u + v = s then x0.getD u 0 * y0.getD v 0 else 0) +
           (if u + v = s then x0.getD u 0 * y1.getD v 0 else 0) +
           (if u + v = s then x1.getD u 0 * y0.getD v 0 else 0) +
           (if u + v = s then x1.getD u 0 * y1.getD v 0 else 0)) := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      rw [hx01 u hu, hy01 v hv]
      split_ifs <;> ring
    rw [hterm]
    simp only [Finset.sum_add_distrib]
  linarith

private theorem openSpecI_split (n t : ℕ) (xs ys : List ℤ) :
    openSpecI (n + n) xs ys t =
      openSpecI n (xs.take n) (ys.take n) t +
        (if n ≤ t ∧ t < 3 * n - 1 then
          openSpecI n (xs.take n) (ys.drop n) (t - n) + openSpecI n (xs.drop n) (ys.take n) (t - n)
         else 0) +
        (if 2 * n ≤ t then openSpecI n (xs.drop n) (ys.drop n) (t - 2 * n) else 0) := by
  dsimp [openSpecI]
  rw [Finset.sum_range_add]
  simp_rw [Finset.sum_range_add]
  have h00 : (∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then xs.getD u 0 * ys.getD v 0 else 0) =
      ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then (xs.take n).getD u 0 * (ys.take n).getD v 0 else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [getD_takeI (mem_range.mp hu), getD_takeI (mem_range.mp hv)]
  have h11 : (∑ u ∈ range n, ∑ v ∈ range n,
        if (n + u) + (n + v) = t then xs.getD (n + u) 0 * ys.getD (n + v) 0 else 0) =
      if 2 * n ≤ t then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - 2 * n then (xs.drop n).getD u 0 * (ys.drop n).getD v 0 else 0
      else 0 := by
    split_ifs with ht2
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [getD_dropI, getD_dropI]
      have heq : ((n + u) + (n + v) = t) ↔ (u + v = t - 2 * n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _; rw [if_neg (by omega)]
  have h01 : (∑ u ∈ range n, ∑ v ∈ range n,
        if u + (n + v) = t then xs.getD u 0 * ys.getD (n + v) 0 else 0) =
      if n ≤ t ∧ t < 3 * n - 1 then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - n then (xs.take n).getD u 0 * (ys.drop n).getD v 0 else 0
      else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
      rw [getD_takeI (mem_range.mp hu), getD_dropI]
      have heq : (u + (n + v) = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  have h10 : (∑ u ∈ range n, ∑ v ∈ range n,
        if (n + u) + v = t then xs.getD (n + u) 0 * ys.getD v 0 else 0) =
      if n ≤ t ∧ t < 3 * n - 1 then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - n then (xs.drop n).getD u 0 * (ys.take n).getD v 0 else 0
      else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
      rw [getD_dropI, getD_takeI (mem_range.mp hv)]
      have heq : ((n + u) + v = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  simp only [Finset.sum_add_distrib, h00, h01, h10, h11]
  split_ifs <;> ring

private theorem convOpenI_combine (n t : ℕ) (hn : 0 < n) (ht : t < 4 * n - 1)
    (p0 p1 mid : List ℤ) (P0 P1 M : ℕ → ℤ)
    (hp0l : p0.length = 2 * n - 1) (hp1l : p1.length = 2 * n - 1) (hmidl : mid.length = 2 * n - 1)
    (hp0 : ∀ s < 2 * n - 1, p0.getD s 0 = P0 s)
    (hp1 : ∀ s < 2 * n - 1, p1.getD s 0 = P1 s)
    (hmid : ∀ s < 2 * n - 1, mid.getD s 0 = M s)
    (hP0v : ∀ s, 2 * n - 1 ≤ s → P0 s = 0) :
    (p0.take n ++ listAddI (p0.drop n) (mid.take (n - 1)) ++ [mid.getD (n - 1) 0] ++
      listAddI (mid.drop n) (p1.take (n - 1)) ++ p1.drop (n - 1)).getD t 0 =
      P0 t + (if n ≤ t ∧ t < 3 * n - 1 then M (t - n) else 0) + (if 2 * n ≤ t then P1 (t - 2 * n) else 0) := by
  have h0 : (p0.take n).length = n := by rw [List.length_take, hp0l]; omega
  have h1 : (listAddI (p0.drop n) (mid.take (n - 1))).length = n - 1 := by
    rw [listAddI, List.length_zipWith, List.length_drop, List.length_take, hp0l, hmidl]; omega
  have h2 : ([mid.getD (n - 1) 0] : List ℤ).length = 1 := rfl
  have h3 : (listAddI (mid.drop n) (p1.take (n - 1))).length = n - 1 := by
    rw [listAddI, List.length_zipWith, List.length_drop, List.length_take, hmidl, hp1l]; omega
  rw [getD_append5 _ _ _ _ _ n t hn h0 h1 h2 h3]
  by_cases hc0 : t < n
  · rw [if_pos hc0, getD_takeI hc0, hp0 t (by omega)]
    rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  · rw [if_neg hc0]
    by_cases hc1 : t < 2 * n - 1
    · rw [if_pos hc1]
      have hj : t - n < n - 1 := by omega
      have hp0d : (p0.drop n).length = n - 1 := by rw [List.length_drop, hp0l]; omega
      have hm0t : (mid.take (n - 1)).length = n - 1 := by rw [List.length_take, hmidl]; omega
      rw [listAddI, getD_zipWithI (hp0d ▸ hj) (by rw [hm0t]; exact hj), getD_dropI, getD_takeI hj,
        show n + (t - n) = t by omega, hp0 t hc1, hmid (t - n) (by omega)]
      rw [if_pos (⟨by omega, by omega⟩ : n ≤ t ∧ t < 3 * n - 1), if_neg (by omega), add_zero]
    · rw [if_neg hc1]
      by_cases hc2 : t = 2 * n - 1
      · subst hc2
        rw [if_pos rfl]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, show n - 1 = 2 * n - 1 - n by omega,
          hmid (2 * n - 1 - n) (by omega), hP0v (2 * n - 1) le_rfl]
        rw [if_pos (⟨by omega, by omega⟩ : n ≤ 2 * n - 1 ∧ 2 * n - 1 < 3 * n - 1),
          if_neg (by omega), zero_add, add_zero]
      · rw [if_neg hc2]
        by_cases hc3 : t < 3 * n - 1
        · rw [if_pos hc3]
          have hj : t - 2 * n < n - 1 := by omega
          have hmd : (mid.drop n).length = n - 1 := by rw [List.length_drop, hmidl]; omega
          have hp1t : (p1.take (n - 1)).length = n - 1 := by rw [List.length_take, hp1l]; omega
          rw [listAddI, getD_zipWithI (hmd ▸ hj) (by rw [hp1t]; exact hj), getD_dropI, getD_takeI hj,
            show n + (t - 2 * n) = t - n by omega, hmid (t - n) (by omega), hp1 (t - 2 * n) (by omega),
            hP0v t (by omega)]
          rw [if_pos (⟨by omega, hc3⟩ : n ≤ t ∧ t < 3 * n - 1), if_pos (by omega), zero_add]
        · rw [if_neg hc3]
          rw [getD_dropI, show n - 1 + (t - (3 * n - 1)) = t - 2 * n by omega,
            hp1 (t - 2 * n) (by omega), hP0v t (by omega)]
          rw [if_neg (by omega), if_pos (by omega), zero_add, zero_add]

private theorem convOpenI_spec (d : ℕ) : ∀ (xs ys : List ℤ),
    xs.length = 2 ^ d → ys.length = 2 ^ d →
    ∀ t < 2 * 2 ^ d - 1,
      (convOpenI d xs ys).getD t 0 =
        ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = t then xs.getD u 0 * ys.getD v 0 else 0 := by
  induction d with
  | zero =>
    intro xs ys _ _ t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [convOpenI]
  | succ d ih =>
    intro xs ys hxlen hylen t ht
    change (convOpenI (d + 1) xs ys).getD t 0 = openSpecI (2 ^ (d + 1)) xs ys t
    have hn : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2n : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hx0len : (xs.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hxlen]; omega
    have hx1len : (xs.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hxlen]; omega
    have hy0len : (ys.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hylen]; omega
    have hy1len : (ys.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hylen]; omega
    have hx01len : (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d))).length = 2 ^ d := by
      rw [listAddI, List.length_zipWith, hx0len, hx1len, min_self]
    have hy01len : (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))).length = 2 ^ d := by
      rw [listAddI, List.length_zipWith, hy0len, hy1len, min_self]
    have hp0l := convOpenI_len d (xs.take (2 ^ d)) (ys.take (2 ^ d))
    have hp1l := convOpenI_len d (xs.drop (2 ^ d)) (ys.drop (2 ^ d))
    have hp2l := convOpenI_len d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
      (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d)))
    have hmidl : (listSubI (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
        (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
        (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))))
        (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d)))).length = 2 * 2 ^ d - 1 := by
      rw [listSubI, List.length_zipWith, listSubI, List.length_zipWith, hp2l, hp0l, hp1l, min_self, min_self]
    have hp0 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))).getD s 0 =
          openSpecI (2 ^ d) (xs.take (2 ^ d)) (ys.take (2 ^ d)) s :=
      fun s hs => ih _ _ hx0len hy0len s hs
    have hp1 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d))).getD s 0 =
          openSpecI (2 ^ d) (xs.drop (2 ^ d)) (ys.drop (2 ^ d)) s :=
      fun s hs => ih _ _ hx1len hy1len s hs
    have hp2 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d)))).getD s 0 =
          openSpecI (2 ^ d) (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
            (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))) s :=
      fun s hs => ih _ _ hx01len hy01len s hs
    have hmid : ∀ s < 2 * 2 ^ d - 1,
        (listSubI (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
          (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))))
          (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d)))).getD s 0 =
          openSpecI (2 ^ d) (xs.take (2 ^ d)) (ys.drop (2 ^ d)) s +
            openSpecI (2 ^ d) (xs.drop (2 ^ d)) (ys.take (2 ^ d)) s := by
      intro s hs
      have hsub1l : (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
          (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d)))).length = 2 * 2 ^ d - 1 := by
        rw [listSubI, List.length_zipWith, hp2l, hp0l, min_self]
      rw [listSubI, getD_zipWithI (hsub1l ▸ hs) (hp1l ▸ hs),
        listSubI, getD_zipWithI (hp2l ▸ hs) (hp0l ▸ hs),
        hp2 s hs, hp0 s hs, hp1 s hs,
        openSpecI_cross (2 ^ d) s _ _ _ _ hx0len hx1len hy0len hy1len]
    rw [h2n, openSpecI_split (2 ^ d) t xs ys]
    unfold convOpenI
    dsimp only
    rw [Nat.one_shiftLeft]
    exact convOpenI_combine (2 ^ d) t hn (by rw [pow_succ'] at ht; omega) _ _ _ _ _ _
      hp0l hp1l hmidl hp0 hp1 hmid (fun s hs => openSpecI_vanish (2 ^ d) s _ _ hs)

theorem negConvI_eq (W K : ℕ) (hW : 2 ≤ W) (S_A S_B : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSB0 : ∀ j < K, 0 ≤ S_B j)
    (_hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (_hSB : ∀ j < K, S_B j < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_B m < (2 ^ (W - 1) : ℤ)) :
    ∀ d xs ys (f g : ℕ → ℕ → ℤ),
      EncList W K (2 ^ d) xs f → EncList W K (2 ^ d) ys g →
      L1Bounded K (2 ^ d) f S_A → L1Bounded K (2 ^ d) g S_B →
      EncList W (2 * K) (2 ^ d) (negConvI (bias W K) (bias W (2 * K)) d xs ys) (specNeg d K f g) := by
  have hSP_nn : ∀ m, 0 ≤ convZ K S_A S_B m := convZ_SP_nonneg hSA0 hSB0
  have hSP1 : ∀ m < 2 * K, convZ K S_A S_B m < (2 ^ (W - 1) : ℤ) := fun m hm => by
    have := hSP m hm; have := hSP_nn m; omega
  intro d xs ys f g hx hy hf hg
  let bK := bias W K
  let b2K := bias W (2 * K)
  let zsA := xs.map (fun (x : ℕ) => (x : ℤ) - (bK : ℤ))
  let zsB := ys.map (fun (y : ℕ) => (y : ℤ) - (bK : ℤ))
  have hzsA_len : zsA.length = 2 ^ d := by simp [zsA, hx.1]
  have hzsB_len : zsB.length = 2 ^ d := by simp [zsB, hy.1]
  have hzsA_get : ∀ u < 2 ^ d, zsA.getD u 0 = evalZ W K (f u) := fun u hu => by
    have hxlt : u < xs.length := hx.1 ▸ hu
    rw [show zsA.getD u 0 = (xs.getD u 0 : ℤ) - (bK : ℤ) by
      simp only [zsA, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hxlt, Option.map_some, Option.getD_some]]
    rw [(hx.2 u hu).2, encZ_cast (by omega) (hx.2 u hu).1]
    dsimp [bK]; ring
  have hzsB_get : ∀ v < 2 ^ d, zsB.getD v 0 = evalZ W K (g v) := fun v hv => by
    have hylt : v < ys.length := hy.1 ▸ hv
    rw [show zsB.getD v 0 = (ys.getD v 0 : ℤ) - (bK : ℤ) by
      simp only [zsB, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hylt, Option.map_some, Option.getD_some]]
    rw [(hy.2 v hv).2, encZ_cast (by omega) (hy.2 v hv).1]
    dsimp [bK]; ring
  let cs := convOpenI d zsA zsB
  have hcs_len : cs.length = 2 * 2 ^ d - 1 := convOpenI_len d zsA zsB
  have hspec_eval : ∀ s, (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then evalZ W (2 * K) (convZ K (f u) (g v)) else 0) =
      evalZ W (2 * K) (specOpen d K f g s) := fun s => by
    have hite : ∀ u v, (if u + v = s then evalZ W (2 * K) (convZ K (f u) (g v)) else 0) =
        ∑ m ∈ range (2 * K), (if u + v = s then convZ K (f u) (g v) m else 0) * ((2 : ℤ) ^ W) ^ m := by
      intro u v; split_ifs <;> simp [evalZ]
    simp_rw [hite]
    trans ∑ u ∈ range (2 ^ d), ∑ m ∈ range (2 * K), ∑ v ∈ range (2 ^ d),
        (if u + v = s then convZ K (f u) (g v) m else 0) * ((2 : ℤ) ^ W) ^ m
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      simp only [evalZ, specOpen]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← Finset.sum_mul]
  have hcs_get : ∀ s < 2 * 2 ^ d - 1, cs.getD s 0 = evalZ W (2 * K) (specOpen d K f g s) := fun s hs => by
    rw [convOpenI_spec d zsA zsB hzsA_len hzsB_len s hs]
    have hcongr : (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then zsA.getD u 0 * zsB.getD v 0 else 0) =
        ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = s then evalZ W (2 * K) (convZ K (f u) (g v)) else 0 := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      split_ifs
      · rw [hzsA_get u (mem_range.mp hu), hzsB_get v (mem_range.mp hv), evalZ_mul]
      · rfl
    rw [hcongr]
    exact hspec_eval s
  have hred_len : (negReduceI d cs).length = 2 ^ d := negReduceI_len d hcs_len
  refine ⟨by rw [negConvI]; simp only [List.length_map]; exact hred_len, fun t ht => ?_⟩
  have htb : InBounds W (2 * K) (specNeg d K f g t) :=
    InBounds_of_abs_le_S (fun m _ => specNeg_entry_le hf hg ht m) hSP1
  refine ⟨htb, ?_⟩
  have hget : (negConvI bK b2K d xs ys).getD t 0 =
      ((negReduceI d cs).getD t 0 + (b2K : ℤ)).toNat := by
    have hrt : t < (negReduceI d cs).length := hred_len ▸ ht
    simp only [negConvI, cs, zsA, zsB, bK, b2K, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hrt, Option.map_some, Option.getD_some]
  have hred_get : (negReduceI d cs).getD t 0 = evalZ W (2 * K) (specNeg d K f g t) := by
    have hlt_len : (listSubI (cs.take ((1 <<< d) - 1)) (cs.drop (1 <<< d))).length = 2 ^ d - 1 := by
      simp [listSubI, hcs_len, Nat.one_shiftLeft]
      have := Nat.two_pow_pos d; omega
    by_cases htl : t < 2 ^ d - 1
    · have ht1 : t < (cs.take ((1 <<< d) - 1)).length := by
        simp [hcs_len, Nat.one_shiftLeft]; omega
      have ht2 : t < (cs.drop (1 <<< d)).length := by
        simp [hcs_len, Nat.one_shiftLeft]; omega
      unfold negReduceI
      rw [getD_append_ltI (hlt_len ▸ htl), listSubI, getD_zipWithI ht1 ht2,
        getD_takeI (by rw [Nat.one_shiftLeft]; exact htl), getD_dropI, Nat.one_shiftLeft,
        hcs_get t (by omega), hcs_get (2 ^ d + t) (by omega)]
      simp only [evalZ, specNeg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    · have hteq : t = 2 ^ d - 1 := by omega
      subst hteq
      have hge : (listSubI (cs.take ((1 <<< d) - 1)) (cs.drop (1 <<< d))).length ≤ 2 ^ d - 1 := by omega
      unfold negReduceI
      rw [getD_append_geI hge, hlt_len, Nat.sub_self, Nat.one_shiftLeft]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      rw [← List.getD_eq_getElem?_getD, hcs_get (2 ^ d - 1) (by omega)]
      have hvan : ∀ m, specOpen d K f g (2 ^ d + (2 ^ d - 1)) m = 0 := fun m => by
        apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
        have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
      simp only [evalZ, specNeg, hvan, sub_zero]
  rw [hget, hred_get, ← encZ_cast (by omega) htb, Int.toNat_natCast]

theorem negSqI_eq (W K : ℕ) (hW : 2 ≤ W) (S_A : ℕ → ℤ)
    (hSA0 : ∀ i < K, 0 ≤ S_A i) (hSA : ∀ i < K, S_A i < (2 ^ (W - 1) : ℤ))
    (hSP : ∀ m < 2 * K, 3 * convZ K S_A S_A m < (2 ^ (W - 1) : ℤ)) :
    ∀ d xs (f : ℕ → ℕ → ℤ),
      EncList W K (2 ^ d) xs f → L1Bounded K (2 ^ d) f S_A →
      EncList W (2 * K) (2 ^ d) (negSqI (bias W K) (bias W (2 * K)) d xs) (specNeg d K f f) := by
  intro d xs f hx hf
  rw [negSqI_eq_negConvI]
  exact negConvI_eq W K hW S_A S_A hSA0 hSA0 hSA hSA hSP d xs xs f f hx hx hf hf

end Ap2PowGroupFFT
end
