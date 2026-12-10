import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB01

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

theorem sqPairWeight_next_row {nA i₀ i j : ℕ} (_hj : j < nA) :
    sqPairWeight (i₀ + 1) (i₀ + 1) i j = sqPairWeight i₀ nA i j := by
  unfold sqPairWeight upperMult
  split_ifs <;> omega

theorem sum_upperMult_eq (n : ℕ) (T : ℕ → ℕ → ℤ) (hsym : ∀ i j, T i j = T j i) :
    ∑ i ∈ range n, ∑ j ∈ range n, upperMult i j * T i j =
      ∑ i ∈ range n, ∑ j ∈ range n, T i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ i ∈ range n, ∑ j ∈ range (n + 1), upperMult i j * T i j) =
        (∑ i ∈ range n, ∑ j ∈ range n, upperMult i j * T i j) +
        ∑ i ∈ range n, 2 * T i n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [Finset.sum_range_succ]
      have hum : upperMult i n = 2 := by unfold upperMult; rw [if_neg (by omega), if_pos (by omega)]
      rw [hum]
    have hlast : (∑ j ∈ range (n + 1), upperMult n j * T n j) = T n n := by
      rw [Finset.sum_range_succ]
      have hz : ∑ j ∈ range n, upperMult n j * T n j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj' := mem_range.mp hj
          have hum : upperMult n j = 0 := by unfold upperMult; rw [if_neg (by omega), if_neg (by omega)]
          rw [hum, zero_mul]
      have hum : upperMult n n = 1 := by unfold upperMult; simp
      rw [hz, zero_add, hum, one_mul]
    rw [Finset.sum_range_succ, hsplit, hlast, ih]
    have hcol : ∑ i ∈ range n, (2 : ℤ) * T i n = (∑ i ∈ range n, T i n) + ∑ j ∈ range n, T n j := by
      have h2 : ∑ i ∈ range n, (2 : ℤ) * T i n = 2 * ∑ i ∈ range n, T i n := (Finset.mul_sum ..).symm
      rw [h2, two_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hsym j n
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => T n j)]
    have hinner : ∑ i ∈ range n, ∑ j ∈ range (n + 1), T i j =
        (∑ i ∈ range n, ∑ j ∈ range n, T i j) + ∑ i ∈ range n, T i n := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [hinner, hcol]
    ring

private theorem convN_range_z1 (K : ℕ) (a b : ℕ → ℕ) (z : ℕ) :
    convN K a b z = ∑ r ∈ range (z + 1), if r < K ∧ z - r < K then a r * b (z - r) else 0 := by
  unfold convN
  have hs1 : (∑ r ∈ range (z + 1), if r < K ∧ z - r < K then a r * b (z - r) else 0) =
      (∑ r ∈ range (min K (z + 1)), if r < K ∧ z - r < K then a r * b (z - r) else 0) +
      (∑ r ∈ Finset.Ico (min K (z + 1)) (z + 1), if r < K ∧ z - r < K then a r * b (z - r) else 0) :=
    (Finset.sum_range_add_sum_Ico _ (min_le_right K (z + 1))).symm
  have hz2 : ∑ r ∈ Finset.Ico (min K (z + 1)) (z + 1),
      (if r < K ∧ z - r < K then a r * b (z - r) else 0) = 0 :=
    Finset.sum_eq_zero fun r hr => by
      have hlo := (Finset.mem_Ico.mp hr).1
      have hhi := (Finset.mem_Ico.mp hr).2
      have hk : ¬ r < K := by omega
      simp [hk]
  rw [hs1, hz2, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrK : r < K := (mem_range.mp hr).trans_le (min_le_left _ _)
  simp [hrK]

theorem convN_symm (K : ℕ) (a b : ℕ → ℕ) (z : ℕ) :
    convN K a b z = convN K b a z := by
  rw [convN_range_z1, convN_range_z1]
  refine Finset.sum_bij (fun r _ => z - r) ?_ ?_ ?_ ?_
  · intro r hr; have := Nat.lt_succ_iff.mp (mem_range.mp hr); exact mem_range.mpr (by omega)
  · intro r1 hr1 r2 hr2 h
    have h1 := Nat.lt_succ_iff.mp (mem_range.mp hr1)
    have h2 := Nat.lt_succ_iff.mp (mem_range.mp hr2)
    omega
  · intro s hs
    have hs' := Nat.lt_succ_iff.mp (mem_range.mp hs)
    exact ⟨z - s, mem_range.mpr (by omega), by omega⟩
  · intro r hr
    have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [Nat.sub_sub_self hr']
    by_cases h1 : r < K <;> by_cases h2 : z - r < K <;> simp [h1, h2, Nat.mul_comm]

private theorem sq_abs_weighted_le {K nA c m : ℕ} (hK : 0 < K) (hm : m < K)
    {SA : ℕ → ℕ} (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    {Zlo Zhi : ℕ → ℕ → ℤ}
    (hZlo : ∀ i < nA, ∀ j < nA, |Zlo i j| ≤
      (if i + j = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) m : ℤ) else 0))
    (hZhi : ∀ i < nA, ∀ j < nA, |Zhi i j| ≤
      (if i + j + 1 = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) (K + m) : ℤ) else 0))
    {w1 w2 : ℕ → ℕ → ℤ}
    (hw1 : ∀ i j, 0 ≤ w1 i j ∧ w1 i j ≤ upperMult i j)
    (hw2 : ∀ i j, 0 ≤ w2 i j ∧ w2 i j ≤ upperMult i j) :
    |∑ i ∈ range nA, ∑ j ∈ range nA, (w1 i j * Zlo i j + w2 i j * Zhi i j)| ≤
      (fullConvN SA SA (c * K + m) : ℤ) := by
  let T : ℕ → ℕ → ℤ := fun i j =>
    (if i + j = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) m : ℤ) else 0) +
    (if i + j + 1 = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) (K + m) : ℤ) else 0)
  have hTsym : ∀ i j, T i j = T j i := fun i j => by
    dsimp only [T]
    rw [show i + j = j + i by omega, convN_symm K _ _ m, convN_symm K _ _ (K + m)]
  have hle1 : |∑ i ∈ range nA, ∑ j ∈ range nA, (w1 i j * Zlo i j + w2 i j * Zhi i j)| ≤
      ∑ i ∈ range nA, ∑ j ∈ range nA, upperMult i j * T i j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hiA := mem_range.mp hi
    have hjA := mem_range.mp hj
    have h1 := (hw1 i j).1; have h1u := (hw1 i j).2
    have h2 := (hw2 i j).1; have h2u := (hw2 i j).2
    calc |w1 i j * Zlo i j + w2 i j * Zhi i j|
        ≤ |w1 i j * Zlo i j| + |w2 i j * Zhi i j| := abs_add_le _ _
      _ = w1 i j * |Zlo i j| + w2 i j * |Zhi i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ upperMult i j * (if i + j = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) m : ℤ) else 0) +
          upperMult i j * (if i + j + 1 = c then (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) (K + m) : ℤ) else 0) := by
          refine add_le_add
            (mul_le_mul h1u (hZlo i hiA j hjA) (abs_nonneg _) (by unfold upperMult; split_ifs <;> omega))
            (mul_le_mul h2u (hZhi i hiA j hjA) (abs_nonneg _) (by unfold upperMult; split_ifs <;> omega))
      _ = upperMult i j * T i j := by dsimp only [T]; ring
  rw [sum_upperMult_eq nA T hTsym] at hle1
  refine hle1.trans_eq ?_
  have hfull := fullConvN_chunk hK hSA0 hSA0 c m hm
  rw [hfull]; push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [T]

private def sqLo1D (K nOut c m : ℕ) (F : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i + j < nOut ∧ i + j = c then convZ K (fun r => F (i * K + r)) (fun s => F (j * K + s)) m else 0

private def sqHi1D (K nOut c m : ℕ) (F : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i + j < nOut ∧ i + j + 1 < nOut ∧ i + j + 1 = c then
    convZ K (fun r => F (i * K + r)) (fun s => F (j * K + s)) (K + m)
  else 0

private def partialSqZ (K nA nOut : ℕ) (F : ℕ → ℤ) (i₀ j₀ c m : ℕ) : ℤ :=
  ∑ i ∈ range nA, ∑ j ∈ range nA,
    (sqPairWeight i₀ j₀ i j * sqLo1D K nOut c m F i j +
     sqPairWeight i₀ j₀ i j * sqHi1D K nOut c m F i j)

private theorem partialSqZ_bound {K nA nOut c m : ℕ} (hK : 0 < K) (hm : m < K)
    {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (w1 w2 : ℕ → ℕ → ℤ)
    (hw1 : ∀ i j, 0 ≤ w1 i j ∧ w1 i j ≤ upperMult i j)
    (hw2 : ∀ i j, 0 ≤ w2 i j ∧ w2 i j ≤ upperMult i j) :
    |∑ i ∈ range nA, ∑ j ∈ range nA,
      (w1 i j * sqLo1D K nOut c m F i j + w2 i j * sqHi1D K nOut c m F i j)| ≤
      (fullConvN SA SA (c * K + m) : ℤ) := by
  refine sq_abs_weighted_le hK hm hSA0 (fun i hi j hj => ?_) (fun i hi j hj => ?_) hw1 hw2
  · have hFi : ∀ r < K, |F (i * K + r)| ≤ (SA (i * K + r) : ℤ) := fun r hr => hFSA _ (by nlinarith)
    have hFj : ∀ s < K, |F (j * K + s)| ≤ (SA (j * K + s) : ℤ) := fun s hs => hFSA _ (by nlinarith)
    unfold sqLo1D
    by_cases h : i + j < nOut ∧ i + j = c
    · rw [if_pos h, if_pos h.2]; exact convZ_abs_le_convN K hFi hFj m
    · rw [if_neg h, abs_zero]; split_ifs <;> positivity
  · have hFi : ∀ r < K, |F (i * K + r)| ≤ (SA (i * K + r) : ℤ) := fun r hr => hFSA _ (by nlinarith)
    have hFj : ∀ s < K, |F (j * K + s)| ≤ (SA (j * K + s) : ℤ) := fun s hs => hFSA _ (by nlinarith)
    unfold sqHi1D
    by_cases h : i + j < nOut ∧ i + j + 1 < nOut ∧ i + j + 1 = c
    · rw [if_pos h, if_pos h.2.2]; exact convZ_abs_le_convN K hFi hFj (K + m)
    · rw [if_neg h, abs_zero]; split_ifs <;> positivity

private theorem partialSqZ_abs_le {K nA nOut c m : ℕ} (hK : 0 < K) (hm : m < K)
    {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (i₀ j₀ : ℕ) :
    |partialSqZ K nA nOut F i₀ j₀ c m| ≤ (fullConvN SA SA (c * K + m) : ℤ) :=
  partialSqZ_bound hK hm hFSA hSA0 _ _ (sqPairWeight_le_upper i₀ j₀) (sqPairWeight_le_upper i₀ j₀)

theorem sum_add_single_1D {nA i₀ j₀ : ℕ} (hi₀ : i₀ < nA) (hj₀n : j₀ < nA)
    (w1 w2 : ℕ → ℕ → ℤ) (a b : ℕ → ℕ → ℤ) (k1 k2 : ℤ) :
    (∑ i ∈ range nA, ∑ j ∈ range nA, (w1 i j * a i j + w2 i j * b i j)) +
      (k1 * a i₀ j₀ + k2 * b i₀ j₀) =
      ∑ i ∈ range nA, ∑ j ∈ range nA,
        ((w1 i j + (if i = i₀ ∧ j = j₀ then k1 else 0)) * a i j +
         (w2 i j + (if i = i₀ ∧ j = j₀ then k2 else 0)) * b i j) := by
  have hpoint : ∀ i j,
      (w1 i j + (if i = i₀ ∧ j = j₀ then k1 else 0)) * a i j +
        (w2 i j + (if i = i₀ ∧ j = j₀ then k2 else 0)) * b i j =
      (w1 i j * a i j + w2 i j * b i j) +
        (if i = i₀ ∧ j = j₀ then k1 * a i₀ j₀ + k2 * b i₀ j₀ else 0) := by
    intro i j; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; ring
    · ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_range.mpr hj₀n) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · intro h; exact absurd (mem_range.mpr hi₀) h

private theorem chunkSqZ_diag_eq {W K nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (hF_chunk : ∀ r < K, |F (i₀ * K + r)| < (2 ^ (W - 1) : ℤ))
    (a : ℕ) (ha : a = encZ W K (fun r => F (i₀ * K + r)))
    (acc : List ℕ) (hacc_len : acc.length = nOut)
    (hacc_bnd : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ i₀ c))
    (hacc_eq : ∀ c < nOut, acc.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ i₀ c)) :
    (chunkSqZ_diag W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a acc).length = nOut ∧
    (∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ (i₀ + 1) c)) ∧
    (∀ c < nOut, (chunkSqZ_diag W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a acc).getD c 0 =
      encZ W K (partialSqZ K nA nOut F i₀ (i₀ + 1) c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hnext_bnd : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ (i₀ + 1) c) := fun c hc m hm => by
    have hab := partialSqZ_abs_le (nOut := nOut) (c := c) hK hm hFSA hSA0 i₀ (i₀ + 1)
    exact abs_lt.mp (hab.trans_lt (hGuard _ (mul_add_lt_mul hc hm))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hstep_sum : ∀ c m, partialSqZ K nA nOut F i₀ (i₀ + 1) c m =
      partialSqZ K nA nOut F i₀ i₀ c m + (sqLo1D K nOut c m F i₀ i₀ + sqHi1D K nOut c m F i₀ i₀) := by
    intro c m
    have hum : upperMult i₀ i₀ = 1 := by unfold upperMult; simp
    have hs := sum_sqPairWeight_step hi₀ le_rfl hi₀ (fun i j => sqLo1D K nOut c m F i j + sqHi1D K nOut c m F i j)
    unfold partialSqZ
    simp_rw [← mul_add]
    rw [hs, hum, one_mul]
  by_cases h2i : 2 * i₀ < nOut
  · have hFi_in : InBounds W K (fun r => F (i₀ * K + r)) := fun r hr =>
      abs_lt.mp (hF_chunk r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hlo_bnd : InBounds W K (convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s))) := by
      intro z hz
      have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s)) z| ≤
          (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (i₀ * K + s)) z : ℤ) :=
        convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hFSA _ (by nlinarith)) z
      have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ i₀ z
      have hlt_full : (i₀ + i₀) * K + z < nOut * K := by
        have hlt := mul_add_lt_mul h2i hz
        rwa [show 2 * i₀ = i₀ + i₀ by omega] at hlt
      exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt (hGuard _ hlt_full))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hmul_lo : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a a)).1 =
        encZ W K (convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s))) := by
      rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha]
      exact mulZ_lo_eq hW hF_chunk hF_chunk hlo_bnd
    let acc1 := listAddAtZ (biasFast W K) (2 * i₀) (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a a)).1 acc
    have hacc1_len : acc1.length = nOut := by rw [listAddAtZ_len, hacc_len]
    have hacc1_in : ∀ c < nOut, InBounds W K (fun m =>
        partialSqZ K nA nOut F i₀ i₀ c m + sqLo1D K nOut c m F i₀ i₀) := fun c hc m hm => by
      have hw1 : ∀ i j, 0 ≤ sqPairWeight i₀ i₀ i j + (if i = i₀ ∧ j = i₀ then (1 : ℤ) else 0) ∧
          sqPairWeight i₀ i₀ i j + (if i = i₀ ∧ j = i₀ then (1 : ℤ) else 0) ≤ upperMult i j := fun i j => by
        unfold sqPairWeight upperMult; split_ifs <;> omega
      have heq := sum_add_single_1D hi₀ hi₀ (sqPairWeight i₀ i₀) (sqPairWeight i₀ i₀)
        (sqLo1D K nOut c m F) (sqHi1D K nOut c m F) 1 0
      simp only [one_mul, zero_mul, ite_self, add_zero] at heq
      have hbd := partialSqZ_bound (nOut := nOut) (c := c) hK hm hFSA hSA0 _ _ hw1 (sqPairWeight_le_upper i₀ i₀)
      rw [← heq] at hbd
      have hlt : (fullConvN SA SA (c * K + m) : ℤ) < 2 ^ (W - 1) := hGuard _ (mul_add_lt_mul hc hm)
      exact abs_lt.mp (hbd.trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hacc1_eq : ∀ c < nOut, acc1.getD c 0 = encZ W K (fun m =>
        partialSqZ K nA nOut F i₀ i₀ c m + sqLo1D K nOut c m F i₀ i₀) := by
      intro c hc
      dsimp only [acc1]
      rw [listAddAtZ_getD, hacc_len, hmul_lo]
      by_cases hcc : c = 2 * i₀
      · subst hcc
        rw [if_pos ⟨h2i, rfl⟩, hacc_eq _ h2i, biasFast_eq (by omega) hK28']
        have hlo : (fun m => partialSqZ K nA nOut F i₀ i₀ (2 * i₀) m + sqLo1D K nOut (2 * i₀) m F i₀ i₀) =
            (fun m => partialSqZ K nA nOut F i₀ i₀ (2 * i₀) m +
              convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s)) m) :=
          funext fun m => by rw [sqLo1D, if_pos ⟨by omega, by omega⟩]
        rw [hlo]
        exact addZ_eq hW (hacc_bnd _ h2i) hlo_bnd (hlo ▸ hacc1_in (2 * i₀) h2i)
      · rw [if_neg (fun h => hcc h.2), hacc_eq c hc]
        exact congrArg (encZ W K) (funext fun m => by simp [sqLo1D, show i₀ + i₀ ≠ c by omega])
    unfold chunkSqZ_diag
    rw [if_pos h2i, sqZ_eq_mulZ]
    dsimp only
    by_cases h2i1 : 2 * i₀ + 1 < nOut
    · have hprod_bnd : InBounds W (2 * K) (convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s))) := by
        intro z hz
        have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s)) z| ≤
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (i₀ * K + s)) z : ℤ) :=
          convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hFSA _ (by nlinarith)) z
        have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ i₀ z
        have hlt_full : (i₀ + i₀) * K + z < nOut * K := by
          have : i₀ + i₀ + 2 ≤ nOut := by omega
          nlinarith
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt (hGuard _ hlt_full))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hmul_hi : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a a)).2 =
          encZ W K (fun m => convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s)) (K + m)) := by
        rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha,
          mulZ_eq hW hFi_in hFi_in hprod_bnd, splitChunkZ_eq hW hprod_bnd]
      rw [if_pos h2i1]
      refine ⟨by rw [listAddAtZ_len]; exact hacc1_len, hnext_bnd, fun c hc => ?_⟩
      change (listAddAtZ (biasFast W K) (2 * i₀ + 1) _ acc1).getD c 0 = _
      rw [listAddAtZ_getD, hacc1_len, hmul_hi]
      by_cases hcc : c = 2 * i₀ + 1
      · subst hcc
        rw [if_pos ⟨h2i1, rfl⟩, hacc1_eq _ h2i1, biasFast_eq (by omega) hK28']
        have hfull_eq : (fun m => (partialSqZ K nA nOut F i₀ i₀ (2 * i₀ + 1) m + sqLo1D K nOut (2 * i₀ + 1) m F i₀ i₀) +
            convZ K (fun r => F (i₀ * K + r)) (fun s => F (i₀ * K + s)) (K + m)) =
            partialSqZ K nA nOut F i₀ (i₀ + 1) (2 * i₀ + 1) := funext fun m => by
          rw [hstep_sum (2 * i₀ + 1) m]
          rw [sqHi1D, if_pos ⟨by omega, by omega, by omega⟩, add_assoc]
        rw [addZ_eq hW (hacc1_in _ h2i1) (fun m hm => hprod_bnd (K + m) (by omega)) (hfull_eq ▸ hnext_bnd _ h2i1), hfull_eq]
      · rw [if_neg (fun h => hcc h.2), hacc1_eq c hc]
        refine congrArg (encZ W K) (funext fun m => ?_)
        rw [hstep_sum c m]
        have hne : i₀ + i₀ + 1 ≠ c := by omega
        simp [sqHi1D, hne]
    · rw [if_neg h2i1]
      refine ⟨hacc1_len, hnext_bnd, fun c hc => ?_⟩
      change acc1.getD c 0 = _
      rw [hacc1_eq c hc]
      refine congrArg (encZ W K) (funext fun m => ?_)
      rw [hstep_sum c m]
      have hnot : ¬ (i₀ + i₀ + 1 < nOut) := by omega
      simp [sqHi1D, hnot]
  · unfold chunkSqZ_diag
    rw [if_neg h2i]
    refine ⟨hacc_len, hnext_bnd, fun c hc => ?_⟩
    rw [hacc_eq c hc]
    refine congrArg (encZ W K) (funext fun m => ?_)
    rw [hstep_sum c m]
    have hnot : ¬ (i₀ + i₀ < nOut) := by omega
    simp [sqLo1D, sqHi1D, hnot]

private theorem chunkSqZ_off_eq {W K nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (hF_chunk : ∀ r < K, |F (i₀ * K + r)| < (2 ^ (W - 1) : ℤ))
    (a : ℕ) (ha : a = encZ W K (fun r => F (i₀ * K + r)))
    (j₀ : ℕ) (hj₀_gt : i₀ < j₀) (bs : List ℕ) (hbs_len : j₀ + bs.length = nA)
    (hbs_get : ∀ j < bs.length,
      (∀ s < K, |F ((j₀ + j) * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
      bs.getD j 0 = encZ W K (fun s => F ((j₀ + j) * K + s)))
    (acc : List ℕ) (hacc_len : acc.length = nOut)
    (hacc_bnd : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ j₀ c))
    (hacc_eq : ∀ c < nOut, acc.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ j₀ c)) :
    (chunkSqZ_off W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).length = nOut ∧
    (∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ nA c)) ∧
    (∀ c < nOut, (chunkSqZ_off W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).getD c 0 =
      encZ W K (partialSqZ K nA nOut F i₀ nA c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction bs generalizing j₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hbs_len
    subst hbs_len
    exact ⟨hacc_len, hacc_bnd, hacc_eq⟩
  | cons b bs ih =>
    simp only [List.length_cons] at hbs_len
    have hj₀A : j₀ < nA := by omega
    have hb_spec := hbs_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hb_spec
    have hbs_rest : ∀ j < bs.length,
        (∀ s < K, |F ((j₀ + 1 + j) * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
        bs.getD j 0 = encZ W K (fun s => F ((j₀ + 1 + j) * K + s)) := fun j hj => by
      simpa only [List.getD_cons_succ, show j₀ + (j + 1) = j₀ + 1 + j by omega] using hbs_get (j + 1) (Nat.succ_lt_succ hj)
    have hnext_bnd : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ (j₀ + 1) c) := fun c hc m hm => by
      have hab := partialSqZ_abs_le (nOut := nOut) (c := c) hK hm hFSA hSA0 i₀ (j₀ + 1)
      exact abs_lt.mp (hab.trans_lt (hGuard _ (mul_add_lt_mul hc hm))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hstep_sum : ∀ c m, partialSqZ K nA nOut F i₀ (j₀ + 1) c m =
        partialSqZ K nA nOut F i₀ j₀ c m + 2 * (sqLo1D K nOut c m F i₀ j₀ + sqHi1D K nOut c m F i₀ j₀) := by
      intro c m
      have hum : upperMult i₀ j₀ = 2 := by unfold upperMult; rw [if_neg (by omega), if_pos hj₀_gt]
      have hs := sum_sqPairWeight_step hi₀ hj₀_gt.le hj₀A (fun i j => sqLo1D K nOut c m F i j + sqHi1D K nOut c m F i j)
      unfold partialSqZ
      simp_rw [← mul_add]
      rw [hs, hum]
    by_cases hij : i₀ + j₀ < nOut
    · have hFi_in : InBounds W K (fun r => F (i₀ * K + r)) := fun r hr =>
        abs_lt.mp (hF_chunk r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hFj_in : InBounds W K (fun s => F (j₀ * K + s)) := fun s hs =>
        abs_lt.mp (hb_spec.1 s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hlo_bnd : InBounds W K (convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s))) := by
        intro z hz
        have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) z| ≤
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (j₀ * K + s)) z : ℤ) :=
          convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hFSA _ (by nlinarith)) z
        have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ j₀ z
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt (hGuard _ (mul_add_lt_mul hij hz)))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hmul_lo : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).1 =
          encZ W K (convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s))) := by
        rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha, hb_spec.2]
        exact mulZ_lo_eq hW hF_chunk hb_spec.1 hlo_bnd
      let sp := splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)
      let acc1 := listAddAtZ (biasFast W K) (i₀ + j₀) sp.1 acc
      let acc2 := listAddAtZ (biasFast W K) (i₀ + j₀) sp.1 acc1
      have hacc1_len : acc1.length = nOut := by rw [listAddAtZ_len, hacc_len]
      have hacc2_len : acc2.length = nOut := by rw [listAddAtZ_len, hacc1_len]
      have hw_bnd : ∀ (k1 k2 : ℤ), 0 ≤ k1 → k1 ≤ 2 → 0 ≤ k2 → k2 ≤ 2 → ∀ c < nOut, InBounds W K (fun m =>
          partialSqZ K nA nOut F i₀ j₀ c m + (k1 * sqLo1D K nOut c m F i₀ j₀ + k2 * sqHi1D K nOut c m F i₀ j₀)) := by
        intro k1 k2 hk10 hk12 hk20 hk22 c hc m hm
        have hw1 : ∀ i j, 0 ≤ sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k1 else 0) ∧
            sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k1 else 0) ≤ upperMult i j := fun i j => by
          unfold sqPairWeight upperMult; split_ifs <;> omega
        have hw2 : ∀ i j, 0 ≤ sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k2 else 0) ∧
            sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k2 else 0) ≤ upperMult i j := fun i j => by
          unfold sqPairWeight upperMult; split_ifs <;> omega
        have heq := sum_add_single_1D hi₀ hj₀A (sqPairWeight i₀ j₀) (sqPairWeight i₀ j₀)
          (sqLo1D K nOut c m F) (sqHi1D K nOut c m F) k1 k2
        have hbd := partialSqZ_bound (nOut := nOut) (c := c) hK hm hFSA hSA0 _ _ hw1 hw2
        rw [← heq] at hbd
        exact abs_lt.mp (hbd.trans_lt (hGuard _ (mul_add_lt_mul hc hm))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hacc1_in := hw_bnd 1 0 (by omega) (by omega) (by omega) (by omega)
      have hacc2_in := hw_bnd 2 0 (by omega) (by omega) (by omega) (by omega)
      have hacc1_eq : ∀ c < nOut, acc1.getD c 0 = encZ W K (fun m =>
          partialSqZ K nA nOut F i₀ j₀ c m + (1 * sqLo1D K nOut c m F i₀ j₀ + 0 * sqHi1D K nOut c m F i₀ j₀)) := by
        intro c hc; dsimp only [acc1, sp]
        rw [listAddAtZ_getD, hacc_len, hmul_lo]
        by_cases hcc : c = i₀ + j₀
        · subst hcc
          rw [if_pos ⟨hij, rfl⟩, hacc_eq _ hij, biasFast_eq (by omega) hK28']
          have hfn : (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀) m +
              (1 * sqLo1D K nOut (i₀ + j₀) m F i₀ j₀ + 0 * sqHi1D K nOut (i₀ + j₀) m F i₀ j₀)) =
              (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀) m +
                convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) m) := funext fun m => by
            simp [sqLo1D, hij]
          rw [hfn]
          exact addZ_eq hW (hacc_bnd _ hij) hlo_bnd (hfn ▸ hacc1_in _ hij)
        · rw [if_neg (fun h => hcc h.2), hacc_eq c hc]
          exact congrArg (encZ W K) (funext fun m => by simp [sqLo1D, show i₀ + j₀ ≠ c by omega])
      have hacc2_eq : ∀ c < nOut, acc2.getD c 0 = encZ W K (fun m =>
          partialSqZ K nA nOut F i₀ j₀ c m + (2 * sqLo1D K nOut c m F i₀ j₀ + 0 * sqHi1D K nOut c m F i₀ j₀)) := by
        intro c hc; dsimp only [acc2, sp]
        rw [listAddAtZ_getD, hacc1_len, hmul_lo]
        by_cases hcc : c = i₀ + j₀
        · subst hcc
          rw [if_pos ⟨hij, rfl⟩, hacc1_eq _ hij, biasFast_eq (by omega) hK28']
          have hfn1 : (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀) m +
              (1 * sqLo1D K nOut (i₀ + j₀) m F i₀ j₀ + 0 * sqHi1D K nOut (i₀ + j₀) m F i₀ j₀) +
              convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) m) =
              (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀) m +
                (2 * sqLo1D K nOut (i₀ + j₀) m F i₀ j₀ + 0 * sqHi1D K nOut (i₀ + j₀) m F i₀ j₀)) := funext fun m => by
            simp only [sqLo1D, hij, and_self, ↓reduceIte, zero_mul, add_zero]; ring
          rw [addZ_eq hW (hacc1_in _ hij) hlo_bnd (hfn1 ▸ hacc2_in _ hij), hfn1]
        · rw [if_neg (fun h => hcc h.2), hacc1_eq c hc]
          exact congrArg (encZ W K) (funext fun m => by simp [sqLo1D, show i₀ + j₀ ≠ c by omega])
      by_cases hij1 : i₀ + j₀ + 1 < nOut
      · have hprod_bnd : InBounds W (2 * K) (convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s))) := by
          intro z hz
          have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) z| ≤
              (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (j₀ * K + s)) z : ℤ) :=
            convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hFSA _ (by nlinarith)) z
          have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ j₀ z
          have hlt_full : (i₀ + j₀) * K + z < nOut * K := by have : i₀ + j₀ + 2 ≤ nOut := hij1; nlinarith
          exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt (hGuard _ hlt_full))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        have hmul_hi : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).2 =
            encZ W K (fun m => convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) (K + m)) := by
          rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha, hb_spec.2,
            mulZ_eq hW hFi_in hFj_in hprod_bnd, splitChunkZ_eq hW hprod_bnd]
        let acc3 := listAddAtZ (biasFast W K) (i₀ + j₀ + 1) sp.2 acc2
        let acc4 := listAddAtZ (biasFast W K) (i₀ + j₀ + 1) sp.2 acc3
        have hacc3_len : acc3.length = nOut := by rw [listAddAtZ_len, hacc2_len]
        have hacc4_len : acc4.length = nOut := by rw [listAddAtZ_len, hacc3_len]
        have hacc3_in := hw_bnd 2 1 (by omega) (by omega) (by omega) (by omega)
        have hacc3_eq : ∀ c < nOut, acc3.getD c 0 = encZ W K (fun m =>
            partialSqZ K nA nOut F i₀ j₀ c m + (2 * sqLo1D K nOut c m F i₀ j₀ + 1 * sqHi1D K nOut c m F i₀ j₀)) := by
          intro c hc; dsimp only [acc3, sp]
          rw [listAddAtZ_getD, hacc2_len, hmul_hi]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc
            rw [if_pos ⟨hij1, rfl⟩, hacc2_eq _ hij1, biasFast_eq (by omega) hK28']
            have hfn3 : (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀ + 1) m +
                (2 * sqLo1D K nOut (i₀ + j₀ + 1) m F i₀ j₀ + 0 * sqHi1D K nOut (i₀ + j₀ + 1) m F i₀ j₀) +
                convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) (K + m)) =
                (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀ + 1) m +
                  (2 * sqLo1D K nOut (i₀ + j₀ + 1) m F i₀ j₀ + 1 * sqHi1D K nOut (i₀ + j₀ + 1) m F i₀ j₀)) := funext fun m => by
              simp only [sqHi1D, hij, hij1, and_self, ↓reduceIte, zero_mul, add_zero, one_mul]; ring
            rw [addZ_eq hW (hacc2_in _ hij1) (fun m hm => hprod_bnd (K + m) (by omega)) (hfn3 ▸ hacc3_in _ hij1), hfn3]
          · rw [if_neg (fun h => hcc h.2), hacc2_eq c hc]
            exact congrArg (encZ W K) (funext fun m => by simp [sqHi1D, show i₀ + j₀ + 1 ≠ c by omega])
        have hacc4_eq : ∀ c < nOut, acc4.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ (j₀ + 1) c) := by
          intro c hc; dsimp only [acc4, sp]
          rw [listAddAtZ_getD, hacc3_len, hmul_hi]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc
            rw [if_pos ⟨hij1, rfl⟩, hacc3_eq _ hij1, biasFast_eq (by omega) hK28']
            have hfn4 : (fun m => partialSqZ K nA nOut F i₀ j₀ (i₀ + j₀ + 1) m +
                (2 * sqLo1D K nOut (i₀ + j₀ + 1) m F i₀ j₀ + 1 * sqHi1D K nOut (i₀ + j₀ + 1) m F i₀ j₀) +
                convZ K (fun r => F (i₀ * K + r)) (fun s => F (j₀ * K + s)) (K + m)) =
                partialSqZ K nA nOut F i₀ (j₀ + 1) (i₀ + j₀ + 1) := funext fun m => by
              rw [hstep_sum (i₀ + j₀ + 1) m]
              simp only [sqHi1D, hij, hij1, and_self, ↓reduceIte, one_mul]; ring
            rw [addZ_eq hW (hacc3_in _ hij1) (fun m hm => hprod_bnd (K + m) (by omega)) (hfn4 ▸ hnext_bnd _ hij1), hfn4]
          · rw [if_neg (fun h => hcc h.2), hacc3_eq c hc]
            refine congrArg (encZ W K) (funext fun m => ?_)
            rw [hstep_sum c m]; simp [sqHi1D, show i₀ + j₀ + 1 ≠ c by omega]
        have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc4 hacc4_len hnext_bnd hacc4_eq
        simpa only [chunkSqZ_off, if_pos hij, if_pos hij1] using hsub
      · have hacc2_eq' : ∀ c < nOut, acc2.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ (j₀ + 1) c) := by
          intro c hc; rw [hacc2_eq c hc]
          refine congrArg (encZ W K) (funext fun m => ?_)
          rw [hstep_sum c m]; simp [sqHi1D, hij1]
        have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc2 hacc2_len hnext_bnd hacc2_eq'
        simpa only [chunkSqZ_off, if_pos hij, if_neg hij1] using hsub
    · have hacc_eq' : ∀ c < nOut, acc.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ (j₀ + 1) c) := by
        intro c hc; rw [hacc_eq c hc]
        refine congrArg (encZ W K) (funext fun m => ?_)
        rw [hstep_sum c m]; simp [sqLo1D, sqHi1D, hij]
      have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc hacc_len hnext_bnd hacc_eq'
      simpa only [chunkSqZ_off, if_neg hij] using hsub

private theorem chunkSqZ_outer_eq {W K nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    (i₀ : ℕ) (as : List ℕ) (has_len : i₀ + as.length = nA)
    (has_get : ∀ i < as.length,
      (∀ r < K, |F ((i₀ + i) * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
      as.getD i 0 = encZ W K (fun r => F ((i₀ + i) * K + r)))
    (acc : List ℕ) (hacc_len : acc.length = nOut)
    (hacc_bnd : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F i₀ i₀ c))
    (hacc_eq : ∀ c < nOut, acc.getD c 0 = encZ W K (partialSqZ K nA nOut F i₀ i₀ c)) :
    (chunkSqZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ as acc).length = nOut ∧
    (∀ c < nOut, (chunkSqZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ as acc).getD c 0 =
      encZ W K (partialSqZ K nA nOut F nA nA c)) := by
  induction as generalizing i₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at has_len
    subst has_len
    exact ⟨hacc_len, hacc_eq⟩
  | cons a as ih =>
    simp only [List.length_cons] at has_len
    have hi₀A : i₀ < nA := by omega
    have ha_spec := has_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at ha_spec
    have has_rest : ∀ i < as.length,
        (∀ r < K, |F ((i₀ + 1 + i) * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
        as.getD i 0 = encZ W K (fun r => F ((i₀ + 1 + i) * K + r)) := fun i hi => by
      simpa only [List.getD_cons_succ, show i₀ + (i + 1) = i₀ + 1 + i by omega] using has_get (i + 1) (Nat.succ_lt_succ hi)
    have hdiag := chunkSqZ_diag_eq hW hK hK28 hFSA hSA0 hGuard hi₀A ha_spec.1 a ha_spec.2
      acc hacc_len hacc_bnd hacc_eq
    have hoff := chunkSqZ_off_eq hW hK hK28 hFSA hSA0 hGuard hi₀A ha_spec.1 a ha_spec.2
      (i₀ + 1) (by omega) as (by omega) has_rest _ hdiag.1 hdiag.2.1 hdiag.2.2
    have hshift : ∀ c m, partialSqZ K nA nOut F (i₀ + 1) (i₀ + 1) c m = partialSqZ K nA nOut F i₀ nA c m := by
      intro c m; unfold partialSqZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      rw [sqPairWeight_next_row (mem_range.mp hj)]
    have hbnd' : ∀ c < nOut, InBounds W K (partialSqZ K nA nOut F (i₀ + 1) (i₀ + 1) c) :=
      fun c hc m hm => by rw [hshift c m]; exact hoff.2.1 c hc m hm
    have heq' : ∀ c < nOut, (chunkSqZ_off W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a (i₀ + 1) as _).getD c 0 =
        encZ W K (partialSqZ K nA nOut F (i₀ + 1) (i₀ + 1) c) := fun c hc => by
      rw [hoff.2.2 c hc]; exact congrArg (encZ W K) (funext fun m => (hshift c m).symm)
    exact ih (i₀ + 1) (by omega) has_rest _ hoff.1 hbnd' heq'

theorem chunkSqZ_eq {W K nOut : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List ℕ} {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length,
      (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
      as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hFSA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1)) :
    ∀ c < nOut, (chunkSqZ W K nOut as).getD c 0 =
      encZ W K (fun m => fullConvZ F F (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit_zero : ∀ c m, partialSqZ K as.length nOut F 0 0 c m = 0 := fun c m => by
    unfold partialSqZ sqPairWeight; simp
  have hinit_bnd : ∀ c < nOut, InBounds W K (partialSqZ K as.length nOut F 0 0 c) :=
    fun c _ m _ => by
      rw [hinit_zero c m]
      have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
      exact ⟨by linarith, hpos⟩
  have hinit_eq : ∀ c < nOut, (List.replicate nOut (biasFast W K)).getD c 0 =
      encZ W K (partialSqZ K as.length nOut F 0 0 c) := fun c hc => by
    rw [biasFast_eq (by omega) hK28', bias_eq W K (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some, encZ]
    refine pack_congr W K fun m _ => ?_
    rw [hinit_zero c m, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  have hout := chunkSqZ_outer_eq hW hK hK28 hFSA hSA0 hGuard 0 as
    (Nat.zero_add _) (by simpa only [Nat.zero_add] using has)
    (List.replicate nOut (biasFast W K)) (List.length_replicate ..) hinit_bnd hinit_eq
  intro c hc
  change (chunkSqZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) 0 as
    (List.replicate nOut (biasFast W K))).getD c 0 = _
  rw [hout.2 c hc, encZ, encZ]
  refine pack_congr W K fun m hm => ?_
  have heq : partialSqZ K as.length nOut F as.length as.length c m = fullConvZ F F (c * K + m) := by
    let T : ℕ → ℕ → ℤ := fun i j => sqLo1D K nOut c m F i j + sqHi1D K nOut c m F i j
    have hconvZ_sym : ∀ i j z, convZ K (fun r => F (i * K + r)) (fun s => F (j * K + s)) z =
        convZ K (fun r => F (j * K + r)) (fun s => F (i * K + s)) z := by
      intro i j z
      unfold convZ
      have hr1 : (∑ r ∈ range (min K (z + 1)), if z - r < K then F (i * K + r) * F (j * K + (z - r)) else 0) =
          ∑ r ∈ range (z + 1), if r < K ∧ z - r < K then F (i * K + r) * F (j * K + (z - r)) else 0 := by
        have hs1 := (Finset.sum_range_add_sum_Ico
          (fun r => if r < K ∧ z - r < K then F (i * K + r) * F (j * K + (z - r)) else 0)
          (min_le_right K (z + 1))).symm
        have hz2 : ∑ r ∈ Finset.Ico (min K (z + 1)) (z + 1),
            (if r < K ∧ z - r < K then F (i * K + r) * F (j * K + (z - r)) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hlo := (Finset.mem_Ico.mp hr).1; have hhi := (Finset.mem_Ico.mp hr).2
            have hk : ¬ r < K := by omega
            simp [hk]
        rw [hs1, hz2, add_zero]
        exact Finset.sum_congr rfl fun r hr => by simp [(mem_range.mp hr).trans_le (min_le_left _ _)]
      have hr2 : (∑ r ∈ range (min K (z + 1)), if z - r < K then F (j * K + r) * F (i * K + (z - r)) else 0) =
          ∑ r ∈ range (z + 1), if r < K ∧ z - r < K then F (j * K + r) * F (i * K + (z - r)) else 0 := by
        have hs1 := (Finset.sum_range_add_sum_Ico
          (fun r => if r < K ∧ z - r < K then F (j * K + r) * F (i * K + (z - r)) else 0)
          (min_le_right K (z + 1))).symm
        have hz2 : ∑ r ∈ Finset.Ico (min K (z + 1)) (z + 1),
            (if r < K ∧ z - r < K then F (j * K + r) * F (i * K + (z - r)) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hlo := (Finset.mem_Ico.mp hr).1; have hhi := (Finset.mem_Ico.mp hr).2
            have hk : ¬ r < K := by omega
            simp [hk]
        rw [hs1, hz2, add_zero]
        exact Finset.sum_congr rfl fun r hr => by simp [(mem_range.mp hr).trans_le (min_le_left _ _)]
      rw [hr1, hr2]
      refine Finset.sum_bij (fun r _ => z - r) ?_ ?_ ?_ ?_
      · intro r hr; exact mem_range.mpr (by omega)
      · intro r1 hr1 r2 hr2 h; have h1 := Nat.lt_succ_iff.mp (mem_range.mp hr1); have h2 := Nat.lt_succ_iff.mp (mem_range.mp hr2); omega
      · intro s hs; have hs' := Nat.lt_succ_iff.mp (mem_range.mp hs); exact ⟨z - s, mem_range.mpr (by omega), by omega⟩
      · intro r hr; have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr); rw [Nat.sub_sub_self hr']
        by_cases h1 : r < K <;> by_cases h2 : z - r < K <;> simp [h1, h2, mul_comm]
    have hTsym : ∀ i j, T i j = T j i := fun i j => by
      dsimp only [T, sqLo1D, sqHi1D]
      rw [show i + j = j + i by omega, hconvZ_sym i j m, hconvZ_sym i j (K + m)]
    have hsum_w : partialSqZ K as.length nOut F as.length as.length c m =
        ∑ i ∈ range as.length, ∑ j ∈ range as.length, upperMult i j * T i j := by
      unfold partialSqZ; refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hw : sqPairWeight as.length as.length i j = upperMult i j := by
        unfold sqPairWeight; rw [if_pos (mem_range.mp hi)]
      rw [hw]; dsimp only [T]; ring
    rw [hsum_w, sum_upperMult_eq as.length T hTsym, fullConvZ_chunk hK hF0 hF0 c m hm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T, sqLo1D, sqHi1D]
    by_cases h1 : i + j = c
    · rw [if_pos ⟨by omega, h1⟩, if_neg (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : i + j + 1 = c
      · rw [if_neg (by omega), if_pos ⟨by omega, by omega, h2⟩, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  rw [heq]

def chunkNegConv_inner (W K d nOut bK b2K i : ℕ) (a : List ℕ) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let acc' :=
      if i + j < nOut then
        let prod := negConvI bK b2K d a b
        let sp := prod.map (splitChunkZ W K)
        let lo := sp.map Prod.fst
        let hi := sp.map Prod.snd
        let acc1 := listVecAddAtZ bK (i + j) lo acc
        if i + j + 1 < nOut then listVecAddAtZ bK (i + j + 1) hi acc1 else acc1
      else acc
    chunkNegConv_inner W K d nOut bK b2K i a (j + 1) bs acc'

theorem chunkNegConv_inner_len (W K d nOut bK b2K i : ℕ) (a : List ℕ)
    (j₀ : ℕ) (bs acc : List (List ℕ)) :
    (chunkNegConv_inner W K d nOut bK b2K i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkNegConv_inner]
  | cons b bs ih =>
    dsimp only [chunkNegConv_inner]
    rw [ih]
    split_ifs <;> simp [listVecAddAtZ_len]

def chunkNegConv_outer (W K d nOut bK b2K : ℕ) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], _, acc => acc
  | i, a :: as, bs, acc =>
    chunkNegConv_outer W K d nOut bK b2K (i + 1) as bs
      (chunkNegConv_inner W K d nOut bK b2K i a 0 bs acc)

theorem chunkNegConv_outer_len (W K d nOut bK b2K i₀ : ℕ) (as bs acc : List (List ℕ)) :
    (chunkNegConv_outer W K d nOut bK b2K i₀ as bs acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkNegConv_outer]
  | cons a as ih =>
    dsimp only [chunkNegConv_outer]
    rw [ih, chunkNegConv_inner_len]

def chunkNegConv (W K d nOut : ℕ) (as bs : List (List ℕ)) : List (List ℕ) :=
  let bK := biasFast W K
  let b2K := biasFast W (2 * K)
  let zeroVec := List.replicate (2 ^ d) bK
  chunkNegConv_outer W K d nOut bK b2K 0 as bs (List.replicate nOut zeroVec)

theorem chunkNegConv_len (W K d nOut : ℕ) (as bs : List (List ℕ)) :
    (chunkNegConv W K d nOut as bs).length = nOut := by
  unfold chunkNegConv
  rw [chunkNegConv_outer_len, List.length_replicate]

private theorem specNeg_eq_fullNegConv (d K : ℕ) (f g : ℕ → ℕ → ℤ) {t z : ℕ} (hz : z < 2 * K) :
    specNeg d K f g t z =
      ∑ r ∈ range K, ∑ s ∈ range K,
        if r + s = z then negMulZ d (fun u => f u r) (fun v => g v s) t else 0 := by
  have hconv : ∀ u v, convZ K (f u) (g v) z =
      ∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then f u r * g v s else 0 := by
    intro u v
    unfold convZ
    have hsplit_r : (∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then f u r * g v s else 0) =
        ∑ r ∈ range K, if r < min K (z + 1) then
          (if z - r < K then f u r * g v (z - r) else 0) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r < K := mem_range.mp hr
      by_cases hrz : r < min K (z + 1)
      · rw [if_pos hrz]
        by_cases hzk : z - r < K
        · rw [if_pos hzk, Finset.sum_eq_single (z - r)]
          · rw [if_pos (by omega)]
          · intro s _ hne; rw [if_neg (by omega)]
          · intro hnot; exact (hnot (mem_range.mpr hzk)).elim
        · rw [if_neg hzk]
          apply Finset.sum_eq_zero; intro s hs
          have hsK : s < K := mem_range.mp hs
          rw [if_neg (by omega)]
      · rw [if_neg hrz]
        apply Finset.sum_eq_zero; intro s _
        rw [if_neg (by omega)]
    rw [hsplit_r]
    symm
    refine (Finset.sum_subset (Finset.range_mono (min_le_left K (z + 1))) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr => if_pos (mem_range.mp hr))
    intro r _ hr
    exact if_neg (by simpa [mem_range] using hr)
  unfold specNeg specOpen
  simp_rw [hconv]
  have hswap1 : ∀ target,
      (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = target then ∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then f u r * g v s else 0 else 0) =
      ∑ r ∈ range K, ∑ s ∈ range K,
        if r + s = z then ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if u + v = target then f u r * g v s else 0 else 0 := by
    intro target
    have h1 : ∀ u v, (if u + v = target then ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = z then f u r * g v s else 0 else 0) =
        ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = z then (if u + v = target then f u r * g v s else 0) else 0 := by
      intro u v; by_cases huv : u + v = target <;> simp [huv]
    simp_rw [h1]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : r + s = z <;> simp [hrs]
  rw [hswap1 t, hswap1 (2 ^ d + t), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : r + s = z
  · simp [hrs, negMulZ]
  · simp [hrs]

theorem fullNegConv_chunk {K nA nB d : ℕ} (hK : 0 < K) {F G : ℕ → ℕ → ℤ}
    (hF : ∀ x, nA * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hG : ∀ y, nB * K ≤ y → ∀ v < 2 ^ d, G v y = 0)
    (t c m : ℕ) (hm : m < K) :
    fullNegConv d F G t (c * K + m) =
      ∑ i ∈ range nA, ∑ j ∈ range nB,
        ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
         (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0)) := by
  have hneg_zeroL : ∀ x, nA * K ≤ x → ∀ y, negMulZ d (fun u => F u x) (fun v => G v y) t = 0 := by
    intro x hx y
    unfold negMulZ
    have hz1 : ∀ tgt, (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = tgt then F u x * G v y else 0) = 0 := fun tgt => by
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v _
      split_ifs <;> simp [hF x hx u (mem_range.mp hu)]
    rw [hz1 t, hz1 (2 ^ d + t), sub_zero]
  have hneg_zeroR : ∀ x y, nB * K ≤ y → negMulZ d (fun u => F u x) (fun v => G v y) t = 0 := by
    intro x y hy
    unfold negMulZ
    have hz1 : ∀ tgt, (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = tgt then F u x * G v y else 0) = 0 := fun tgt => by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v hv
      split_ifs <;> simp [hG y hy v (mem_range.mp hv)]
    rw [hz1 t, hz1 (2 ^ d + t), sub_zero]
  have hreidx : fullNegConv d F G t (c * K + m) =
      ∑ x ∈ range (nA * K), ∑ y ∈ range (nB * K),
        if x + y = c * K + m then negMulZ d (fun u => F u x) (fun v => G v y) t else 0 := by
    unfold fullNegConv
    have hsplit : ∀ x ∈ range (c * K + m + 1),
        negMulZ d (fun u => F u x) (fun v => G v (c * K + m - x)) t =
          ∑ y ∈ range (nB * K), if x + y = c * K + m then
            negMulZ d (fun u => F u x) (fun v => G v y) t else 0 := by
      intro x hx
      have hxle : x ≤ c * K + m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      by_cases hy : c * K + m - x < nB * K
      · rw [Finset.sum_eq_single (c * K + m - x)]
        · rw [if_pos (by omega)]
        · intro y _ hne; rw [if_neg (by omega)]
        · intro hnot; exact (hnot (mem_range.mpr hy)).elim
      · rw [hneg_zeroR x _ (by omega)]
        symm; apply Finset.sum_eq_zero; intro y hyy
        have hyK : y < nB * K := mem_range.mp hyy
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hsplit]
    by_cases hA : c * K + m + 1 ≤ nA * K
    · obtain ⟨d0, hd0⟩ := Nat.exists_eq_add_of_le hA
      let L := c * K + m + 1
      change (∑ x ∈ range L, _) = _
      conv_rhs => rw [show nA * K = L + d0 from hd0, Finset.sum_range_add]
      have hz : (∑ x ∈ range d0, ∑ y ∈ range (nB * K),
          if L + x + y = c * K + m then negMulZ d (fun u => F u (L + x)) (fun v => G v y) t else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        dsimp only [L]; rw [if_neg (by omega)]
      rw [hz, add_zero]
    · have hle : nA * K ≤ c * K + m + 1 := by omega
      obtain ⟨d0, hd0⟩ := Nat.exists_eq_add_of_le hle
      conv_lhs => rw [hd0, Finset.sum_range_add]
      have hz : (∑ x ∈ range d0, ∑ y ∈ range (nB * K),
          if nA * K + x + y = c * K + m then negMulZ d (fun u => F u (nA * K + x)) (fun v => G v y) t else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        split_ifs
        · exact hneg_zeroL _ (by omega) _
        · rfl
      rw [hz, add_zero]
  rw [hreidx]
  have sum_range_mul_Z : ∀ n K (f : ℕ → ℤ),
      ∑ x ∈ range (n * K), f x = ∑ i ∈ range n, ∑ r ∈ range K, f (i * K + r) := by
    intro n K f
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [sum_range_mul_Z nA K]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, sum_range_mul_Z nB K]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h1 : (∑ r ∈ range K, ∑ s ∈ range K,
      if (i * K + r) + (j * K + s) = c * K + m then
        negMulZ d (fun u => F u (i * K + r)) (fun v => G v (j * K + s)) t else 0) =
      ((if i + j = c then ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = m then negMulZ d (fun u => F u (i * K + r)) (fun v => G v (j * K + s)) t else 0 else 0) +
       (if i + j + 1 = c then ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = K + m then negMulZ d (fun u => F u (i * K + r)) (fun v => G v (j * K + s)) t else 0 else 0)) := by
    by_cases h0 : i + j = c
    · have h1ne : ¬ (i + j + 1 = c) := by omega
      rw [if_pos h0, if_neg h1ne, add_zero]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = m := by
        rw [← h0]; ring_nf; omega
      simp [this]
    · by_cases h1c : i + j + 1 = c
      · rw [if_neg h0, if_pos h1c, zero_add]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = K + m := by
          rw [← h1c]; ring_nf; omega
        simp [this]
      · rw [if_neg h0, if_neg h1c, add_zero]
        apply Finset.sum_eq_zero; intro r hr
        apply Finset.sum_eq_zero; intro s hs
        have hrK : r < K := mem_range.mp hr
        have hsK : s < K := mem_range.mp hs
        have hne : (i * K + r) + (j * K + s) ≠ c * K + m := by
          intro heq
          have heq' : (i + j) * K + (r + s) = c * K + m := by
            calc (i + j) * K + (r + s) = (i * K + r) + (j * K + s) := by ring
              _ = c * K + m := heq
          rcases Nat.lt_or_ge (r + s) K with hrs | hrs
          · have hdiv2 : (c * K + m) / K = c := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hm, Nat.zero_add]
            have hdiv3 : ((i + j) * K + (r + s)) / K = i + j := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrs, Nat.zero_add]
            rw [heq'] at hdiv3; exact h0 (hdiv3.symm.trans hdiv2)
          · have hrs' : r + s - K < K := by omega
            have hdiv2 : (c * K + m) / K = c := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hm, Nat.zero_add]
            have hKmul : (i + j + 1) * K = (i + j) * K + K := by ring
            have heq2 : (i + j) * K + (r + s) = (i + j + 1) * K + (r + s - K) := by
              rw [hKmul]; omega
            have hdiv3 : ((i + j) * K + (r + s)) / K = i + j + 1 := by
              rw [heq2, Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrs', Nat.zero_add]
            rw [heq'] at hdiv3; exact h1c (hdiv3.symm.trans hdiv2)
        rw [if_neg hne]
  change (∑ r ∈ range K, ∑ s ∈ range K,
      if (i * K + r) + (j * K + s) = c * K + m then
        negMulZ d (fun u => F u (i * K + r)) (fun v => G v (j * K + s)) t else 0) = _
  rw [h1, specNeg_eq_fullNegConv d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) (by omega),
    specNeg_eq_fullNegConv d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) (by omega)]

private def partialNegZ (K nA nB nOut d : ℕ) (F G : ℕ → ℕ → ℤ) (i₀ j₀ c t m : ℕ) : ℤ :=
  ∑ i ∈ range nA, ∑ j ∈ range nB,
    if partialPairOk nOut i₀ j₀ i j then
      ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
       (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
    else 0

private theorem partialNegZ_abs_le (K nA nB nOut d : ℕ) {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (i₀ j₀ c : ℕ) {t m : ℕ} (ht : t < 2 ^ d) (hm : m < K) :
    |partialNegZ K nA nB nOut d F G i₀ j₀ c t m| ≤ (partialMulN K nA nB nOut SA SB i₀ j₀ c m : ℤ) := by
  unfold partialNegZ partialMulN
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hiA : i < nA := mem_range.mp hi
  have hjB : j < nB := mem_range.mp hj
  have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
    fun r hr => hFSA (i * K + r) (by nlinarith)
  have hLj : L1Bounded K (2 ^ d) (fun v s => G v (j * K + s)) (fun s => (SB (j * K + s) : ℤ)) :=
    fun s hs => hGSB (j * K + s) (by nlinarith)
  have hconv_eq : ∀ z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ)) z =
      (convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) z : ℤ) := fun z => by
    unfold convZ convN
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  by_cases hp : partialPairOk nOut i₀ j₀ i j
  · simp only [hp, ↓reduceIte, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h1 : i + j = c
      · simp only [h1, ↓reduceIte]; exact (specNeg_entry_le hLi hLj ht m).trans_eq (hconv_eq m)
      · simp [h1]
    · by_cases h2 : i + j + 1 = c
      · simp only [h2, ↓reduceIte]; exact (specNeg_entry_le hLi hLj ht (K + m)).trans_eq (hconv_eq (K + m))
      · simp [h2]
  · simp [hp]

private theorem partialNegZ_step_add (K nA nB nOut d : ℕ) (F G : ℕ → ℕ → ℤ)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < nA) (hj₀ : j₀ < nB) (hij : i₀ + j₀ < nOut) (c t m : ℕ) :
    partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c t m =
      partialNegZ K nA nB nOut d F G i₀ j₀ c t m +
        ((if i₀ + j₀ = c then specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t m else 0) +
         (if i₀ + j₀ + 1 = c then specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m) else 0)) := by
  unfold partialNegZ
  have hi_split : ∀ i ∈ range nA,
      (∑ j ∈ range nB, if partialPairOk nOut i₀ (j₀ + 1) i j then
          ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
           (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
        else 0) =
      (∑ j ∈ range nB, if partialPairOk nOut i₀ j₀ i j then
          ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
           (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
        else 0) +
      if i = i₀ then
        ((if i₀ + j₀ = c then specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t m else 0) +
         (if i₀ + j₀ + 1 = c then specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m) else 0))
      else 0 := by
    intro i _
    by_cases hii : i = i₀
    · subst hii
      rw [if_pos rfl]
      have hterm : ∀ j ∈ range nB,
          (if partialPairOk nOut i j₀ i j then
              ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
               (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
            else 0) +
          (if j = j₀ then
              ((if i + j₀ = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j₀ * K + s)) t m else 0) +
               (if i + j₀ + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m) else 0))
            else 0) =
          if partialPairOk nOut i (j₀ + 1) i j then
            ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
             (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
          else 0 := by
        intro j _
        by_cases hjj : j = j₀
        · subst hjj
          have hp0 : ¬ partialPairOk nOut i j i j := by simp [partialPairOk]
          have hp1 : partialPairOk nOut i (j + 1) i j := ⟨Or.inr ⟨rfl, Nat.lt_succ_self j⟩, hij⟩
          simp [hp0, hp1]
        · have heqv : partialPairOk nOut i (j₀ + 1) i j ↔ partialPairOk nOut i j₀ i j := by
            simp only [partialPairOk, true_and]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> omega
          simp [hjj, heqv]
      have hterm' : ∀ j ∈ range nB,
          (if partialPairOk nOut i (j₀ + 1) i j then
              ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
               (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
            else 0) =
          (if partialPairOk nOut i j₀ i j then
              ((if i + j = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t m else 0) +
               (if i + j + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s)) t (K + m) else 0))
            else 0) +
          if j = j₀ then
            ((if i + j₀ = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j₀ * K + s)) t m else 0) +
             (if i + j₀ + 1 = c then specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m) else 0))
          else 0 := fun j hj => (hterm j hj).symm
      rw [Finset.sum_congr rfl hterm', Finset.sum_add_distrib,
        Finset.sum_eq_single j₀ (fun j _ hne => if_neg hne) (fun h => (h (mem_range.mpr hj₀)).elim), if_pos rfl]
    · rw [if_neg hii, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqv : partialPairOk nOut i₀ (j₀ + 1) i j ↔ partialPairOk nOut i₀ j₀ i j := by
        simp only [partialPairOk, hii, false_and, or_false]
      simp [heqv]
  rw [Finset.sum_congr rfl hi_split, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i₀ (fun i _ hne => if_neg hne) (fun h => (h (mem_range.mpr hi₀)).elim), if_pos rfl]

private theorem partialNegZ_step_skip (K nA nB nOut d : ℕ) (F G : ℕ → ℕ → ℤ)
    {i₀ j₀ : ℕ} (hij : ¬ i₀ + j₀ < nOut) (c t m : ℕ) :
    partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c t m = partialNegZ K nA nB nOut d F G i₀ j₀ c t m := by
  unfold partialNegZ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have heqv : partialPairOk nOut i₀ (j₀ + 1) i j ↔ partialPairOk nOut i₀ j₀ i j := by
    unfold partialPairOk
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with hlt | ⟨rfl, hjlt⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hge
        have : j = j₀ := by omega
        subst this; exact hij h2
    · rintro ⟨h1, h2⟩
      exact ⟨by rcases h1 with hlt | ⟨rfl, hjlt⟩; exact Or.inl hlt; exact Or.inr ⟨rfl, by omega⟩, h2⟩
  simp [heqv]

private theorem chunkNegConv_inner_eq {W K d nOut nA nB : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (hSA : ∀ x < nA * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ y < nB * K, (SB y : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (a : List ℕ) (ha : EncList W K (2 ^ d) a (fun u r => F u (i₀ * K + r)))
    (j₀ : ℕ) (bs : List (List ℕ)) (hbs_len : j₀ + bs.length = nB)
    (hbs_get : ∀ j < bs.length,
      EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v ((j₀ + j) * K + s)))
    (acc : List (List ℕ)) (hacc_len : acc.length = nOut)
    (hacc_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegZ K nA nB nOut d F G i₀ j₀ c)) :
    (chunkNegConv_inner W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).length = nOut ∧
    (∀ c < nOut, EncList W K (2 ^ d)
      ((chunkNegConv_inner W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).getD c [])
      (partialNegZ K nA nB nOut d F G i₀ nB c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction bs generalizing j₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hbs_len
    subst hbs_len
    exact ⟨hacc_len, hacc_enc⟩
  | cons b bs ih =>
    simp only [List.length_cons] at hbs_len
    have hj₀B : j₀ < nB := by omega
    have hb_spec := hbs_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hb_spec
    have hbs_rest : ∀ j < bs.length,
        EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v ((j₀ + 1 + j) * K + s)) := fun j hj => by
      have h := hbs_get (j + 1) (Nat.succ_lt_succ hj)
      simpa only [List.getD_cons_succ, show j₀ + (j + 1) = j₀ + 1 + j by omega] using h
    by_cases hij : i₀ + j₀ < nOut
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i₀ * K + r)) (fun r => (SA (i₀ * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => G v (j₀ * K + s)) (fun s => (SB (j₀ * K + s) : ℤ)) :=
        fun s hs => hGSB _ (by nlinarith)
      have hSAi0 : ∀ r < K, (0 : ℤ) ≤ (SA (i₀ * K + r) : ℤ) := fun _ _ => Int.natCast_nonneg _
      have hSBj0 : ∀ s < K, (0 : ℤ) ≤ (SB (j₀ * K + s) : ℤ) := fun _ _ => Int.natCast_nonneg _
      have hSAi : ∀ r < K, (SA (i₀ * K + r) : ℤ) < 2 ^ (W - 1) := fun r hr => hSA _ (by nlinarith)
      have hSBj : ∀ s < K, (SB (j₀ * K + s) : ℤ) < 2 ^ (W - 1) := fun s hs => hSB _ (by nlinarith)
      have hlo_bnd : ∀ t < 2 ^ d,
          InBounds W K (specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t) := by
        intro t ht z hz
        have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SB (j₀ * K + s) : ℤ)) z =
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        have hab := (specNeg_entry_le hLi hLj ht z).trans_eq hconv_eq
        have hle := convN_piece_le_full (SA := SA) (SB := SB) K i₀ j₀ z
        have hlt1 : (fullConvN SA SB ((i₀ + j₀) * K + z) : ℤ) < 2 ^ (W - 1) :=
          (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt
            (hGuard _ (mul_add_lt_mul hij hz))
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt1)) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hneg_lo := negConvI_lo_eq hW ha hb_spec hLi hLj hSAi hSBj hlo_bnd
      rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_lo
      let prod := negConvI (biasFast W K) (biasFast W (2 * K)) d a b
      let sp := prod.map (splitChunkZ W K)
      let lo := sp.map Prod.fst
      have hlo_enc : EncList W K (2 ^ d) lo
          (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t m) := by
        refine ⟨by simp only [lo, sp, List.length_map]; exact hneg_lo.1, fun t ht => ?_⟩
        have ht_len : t < prod.length := by rw [hneg_lo.1]; exact ht
        refine ⟨hlo_bnd t ht, ?_⟩
        simp only [lo, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
        have h := hneg_lo.2 t ht
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h
      have hnext_bnd : ∀ c < nOut, ∀ t < 2 ^ d,
          InBounds W K (fun m => partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c t m) := by
        intro c hc t ht m hm
        have hab := partialNegZ_abs_le K nA nB nOut d hFSA hGSB i₀ (j₀ + 1) c ht hm
        have hle := @partialMulN_le_full K nA nB nOut hK SA SB hSA0 hSB0 i₀ (j₀ + 1) c m hm
        have hlt1 : (fullConvN SA SB (c * K + m) : ℤ) < 2 ^ (W - 1) :=
          (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hc hm))
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt1)) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      let acc1 := listVecAddAtZ (biasFast W K) (i₀ + j₀) lo acc
      have hacc1_len : acc1.length = nOut := by rw [listVecAddAtZ_len, hacc_len]
      have hacc1_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc1.getD c []) (fun t m =>
          partialNegZ K nA nB nOut d F G i₀ j₀ c t m +
          (if i₀ + j₀ = c then specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t m else 0)) := by
        intro c hc
        dsimp only [acc1]
        rw [listVecAddAtZ_getD, hacc_len]
        by_cases hcc : c = i₀ + j₀
        · subst hcc
          rw [if_pos ⟨hij, rfl⟩, biasFast_eq (by omega) hK28']
          have hsum_in : ∀ t < 2 ^ d, InBounds W K (fun m =>
              partialNegZ K nA nB nOut d F G i₀ j₀ (i₀ + j₀) t m +
              specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t m) := by
            intro t ht m hm
            have hstep := partialNegZ_step_add K nA nB nOut d F G hi₀ hj₀B hij (i₀ + j₀) t m
            have heq0 : (i₀ + j₀ = i₀ + j₀) := rfl
            have hne : ¬ (i₀ + j₀ + 1 = i₀ + j₀) := by omega
            dsimp only
            simp only [heq0, ↓reduceIte, hne, add_zero] at hstep
            rw [← hstep]; exact hnext_bnd (i₀ + j₀) hij t ht m hm
          have hadd := EncList_add hW (hacc_enc _ hij) hlo_enc hsum_in
          refine EncList_congr hadd fun t _ m _ => by simp
        · have hnot : ¬ (i₀ + j₀ < nOut ∧ c = i₀ + j₀) := fun h => hcc h.2
          rw [if_neg hnot]
          refine EncList_congr (hacc_enc c hc) fun t _ m _ => by
            have hne : i₀ + j₀ ≠ c := fun h => hcc h.symm
            simp [hne]
      by_cases hij1 : i₀ + j₀ + 1 < nOut
      · have hSP : ∀ z < 2 * K, 3 * convZ K (fun r => (SA (i₀ * K + r) : ℤ))
            (fun s => (SB (j₀ * K + s) : ℤ)) z < 2 ^ (W - 1) := by
          intro z hz
          have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SB (j₀ * K + s) : ℤ)) z =
              (convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z : ℤ) := by
            unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
          have hle := convN_piece_le_full (SA := SA) (SB := SB) K i₀ j₀ z
          have hlt_full : (i₀ + j₀) * K + z < nOut * K := by
            have : i₀ + j₀ + 2 ≤ nOut := hij1
            nlinarith
          rw [hconv_eq]
          exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by decide)).trans_lt (hGuard _ hlt_full)
        have hneg_enc := negConvI_eq W K hW (fun r => (SA (i₀ * K + r) : ℤ))
          (fun s => (SB (j₀ * K + s) : ℤ)) hSAi0 hSBj0 hSAi hSBj hSP d a b _ _ ha hb_spec hLi hLj
        rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_enc
        let hi := sp.map Prod.snd
        have hhi_enc : EncList W K (2 ^ d) hi
            (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m)) := by
          refine ⟨by simp only [hi, sp, List.length_map]; exact hneg_enc.1, fun t ht => ?_⟩
          have ht_len : t < prod.length := by rw [hneg_enc.1]; exact ht
          have hsp := splitChunkZ_eq hW (hneg_enc.2 t ht).1
          refine ⟨fun m hm => (hneg_enc.2 t ht).1 (K + m) (by omega), ?_⟩
          simp only [hi, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
          have hget : prod[t]'ht_len = encZ W (2 * K) (specNeg d K (fun u r => F u (i₀ * K + r))
              (fun v s => G v (j₀ * K + s)) t) := by
            have h := (hneg_enc.2 t ht).2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h
            exact h
          rw [hget, hsp]
        let acc2 := listVecAddAtZ (biasFast W K) (i₀ + j₀ + 1) hi acc1
        have hacc2_len : acc2.length = nOut := by rw [listVecAddAtZ_len, hacc1_len]
        have hacc2_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc2.getD c [])
            (partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c) := by
          intro c hc
          dsimp only [acc2]
          rw [listVecAddAtZ_getD, hacc1_len]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc
            rw [if_pos ⟨hij1, rfl⟩, biasFast_eq (by omega) hK28']
            have hne0 : ¬ (i₀ + j₀ = i₀ + j₀ + 1) := by omega
            have hsum_in : ∀ t < 2 ^ d, InBounds W K (fun m =>
                (partialNegZ K nA nB nOut d F G i₀ j₀ (i₀ + j₀ + 1) t m +
                 if i₀ + j₀ = i₀ + j₀ + 1 then specNeg d K (fun u r => F u (i₀ * K + r))
                   (fun v s => G v (j₀ * K + s)) t m else 0) +
                specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => G v (j₀ * K + s)) t (K + m)) := by
              intro t ht m hm
              have hstep := partialNegZ_step_add K nA nB nOut d F G hi₀ hj₀B hij (i₀ + j₀ + 1) t m
              have heq1 : (i₀ + j₀ + 1 = i₀ + j₀ + 1) := rfl
              dsimp only
              simp only [hne0, ↓reduceIte, add_zero, zero_add, heq1] at hstep
              rw [if_neg hne0, add_zero, ← hstep]
              exact hnext_bnd _ hij1 t ht m hm
            have hadd := EncList_add hW (hacc1_enc _ hij1) hhi_enc hsum_in
            refine EncList_congr hadd fun t _ m _ => ?_
            rw [partialNegZ_step_add K nA nB nOut d F G hi₀ hj₀B hij (i₀ + j₀ + 1) t m, if_pos rfl, add_assoc]
          · have hnot : ¬ (i₀ + j₀ + 1 < nOut ∧ c = i₀ + j₀ + 1) := fun h => hcc h.2
            rw [if_neg hnot]
            refine EncList_congr (hacc1_enc c hc) fun t _ m _ => ?_
            rw [partialNegZ_step_add K nA nB nOut d F G hi₀ hj₀B hij c t m]
            have hne : i₀ + j₀ + 1 ≠ c := fun h => hcc h.symm
            simp [hne]
        have hstep := ih (j₀ + 1) (by omega) hbs_rest acc2 hacc2_len hacc2_enc
        simpa only [chunkNegConv_inner, if_pos hij, if_pos hij1] using hstep
      · have hacc1_enc' : ∀ c < nOut, EncList W K (2 ^ d) (acc1.getD c [])
            (partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c) := by
          intro c hc
          refine EncList_congr (hacc1_enc c hc) fun t _ m _ => ?_
          rw [partialNegZ_step_add K nA nB nOut d F G hi₀ hj₀B hij c t m]
          have hne : i₀ + j₀ + 1 ≠ c := by omega
          simp [hne]
        have hstep := ih (j₀ + 1) (by omega) hbs_rest acc1 hacc1_len hacc1_enc'
        simpa only [chunkNegConv_inner, if_pos hij, if_neg hij1] using hstep
    · have hacc_enc' : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c [])
          (partialNegZ K nA nB nOut d F G i₀ (j₀ + 1) c) := by
        intro c hc
        refine EncList_congr (hacc_enc c hc) fun t _ m _ => ?_
        exact (partialNegZ_step_skip K nA nB nOut d F G hij c t m).symm
      have hstep := ih (j₀ + 1) (by omega) hbs_rest acc hacc_len hacc_enc'
      simpa only [chunkNegConv_inner, if_neg hij] using hstep

private theorem chunkNegConv_outer_eq {W K d nOut nA nB : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (hSA : ∀ x < nA * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ y < nB * K, (SB y : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    (i₀ : ℕ) (as bs : List (List ℕ)) (has_len : i₀ + as.length = nA) (hbs_len : bs.length = nB)
    (has_get : ∀ i < as.length,
      EncList W K (2 ^ d) (as.getD i []) (fun u r => F u ((i₀ + i) * K + r)))
    (hbs_get : ∀ j < bs.length,
      EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)))
    (acc : List (List ℕ)) (hacc_len : acc.length = nOut)
    (hacc_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegZ K nA nB nOut d F G i₀ 0 c)) :
    (chunkNegConv_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ as bs acc).length = nOut ∧
    (∀ c < nOut, EncList W K (2 ^ d)
      ((chunkNegConv_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ as bs acc).getD c [])
      (partialNegZ K nA nB nOut d F G nA 0 c)) := by
  induction as generalizing i₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at has_len
    subst has_len
    exact ⟨hacc_len, hacc_enc⟩
  | cons a as ih =>
    simp only [List.length_cons] at has_len
    have hi₀A : i₀ < nA := by omega
    have ha_spec := has_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at ha_spec
    have hbs_get' : ∀ j < bs.length,
        EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v ((0 + j) * K + s)) := by
      simpa only [Nat.zero_add] using hbs_get
    have hinner := chunkNegConv_inner_eq hW hK hK28 hFSA hGSB hSA0 hSB0 hSA hSB hGuard hi₀A
      a ha_spec 0 bs (by omega) hbs_get' acc hacc_len hacc_enc
    have hshift_eq : ∀ c t m, partialNegZ K nA nB nOut d F G (i₀ + 1) 0 c t m =
        partialNegZ K nA nB nOut d F G i₀ nB c t m := by
      intro c t m
      unfold partialNegZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hjB : j < nB := mem_range.mp hj
      have heqv : partialPairOk nOut (i₀ + 1) 0 i j ↔ partialPairOk nOut i₀ nB i j := by
        unfold partialPairOk; omega
      simp [heqv]
    have has_rest : ∀ i < as.length,
        EncList W K (2 ^ d) (as.getD i []) (fun u r => F u ((i₀ + 1 + i) * K + r)) := fun i hi => by
      have h := has_get (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.getD_cons_succ, show i₀ + (i + 1) = i₀ + 1 + i by omega] using h
    have henc' : ∀ c < nOut, EncList W K (2 ^ d)
        ((chunkNegConv_inner W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a 0 bs acc).getD c [])
        (partialNegZ K nA nB nOut d F G (i₀ + 1) 0 c) := fun c hc =>
      EncList_congr (hinner.2 c hc) fun t _ m _ => (hshift_eq c t m).symm
    exact ih (i₀ + 1) (by omega) has_rest _ hinner.1 henc'

theorem chunkNegConv_eq {W K d nOut : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List (List ℕ)} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length,
      EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hbs : ∀ j < bs.length,
      EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < bs.length * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → ∀ v < 2 ^ d, G v y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ y < bs.length * K, (SB y : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ (W - 1)) :
    ∀ c < nOut, EncList W K (2 ^ d) ((chunkNegConv W K d nOut as bs).getD c [])
      (fun t m => fullNegConv d F G t (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit_zero : ∀ c t m, partialNegZ K as.length bs.length nOut d F G 0 0 c t m = 0 := by
    intro c t m; unfold partialNegZ partialPairOk
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _; simp
  have hinit_enc : ∀ c < nOut,
      EncList W K (2 ^ d)
        ((List.replicate nOut (List.replicate (2 ^ d) (biasFast W K))).getD c [])
        (partialNegZ K as.length bs.length nOut d F G 0 0 c) := by
    intro c hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some]
    refine ⟨List.length_replicate .., fun t ht => ?_⟩
    rw [biasFast_eq (by omega) hK28']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, ht, ↓reduceIte, Option.getD_some]
    rw [bias_eq W K (by omega), encZ]
    have hb : InBounds W K (partialNegZ K as.length bs.length nOut d F G 0 0 c t) := fun m _ => by
      rw [hinit_zero c t m]
      have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
      exact ⟨by linarith, hpos⟩
    refine ⟨hb, ?_⟩
    refine pack_congr W K fun m _ => ?_
    rw [hinit_zero c t m, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  have hout := chunkNegConv_outer_eq hW hK hK28 hFSA hGSB hSA0 hSB0 hSA hSB hGuard 0 as bs
    (Nat.zero_add _) rfl (by simpa only [Nat.zero_add] using has) hbs
    (List.replicate nOut (List.replicate (2 ^ d) (biasFast W K))) (List.length_replicate ..) hinit_enc
  intro c hc
  change EncList W K (2 ^ d)
    ((chunkNegConv_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) 0 as bs
      (List.replicate nOut (List.replicate (2 ^ d) (biasFast W K)))).getD c []) _
  refine EncList_congr (hout.2 c hc) fun t _ m hm => ?_
  rw [fullNegConv_chunk hK hF0 hG0 t c m hm]
  unfold partialNegZ partialPairOk
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have hiA : i < as.length := mem_range.mp hi
  by_cases h1 : i + j = c
  · have hp : (i < as.length ∨ i = as.length ∧ j < 0) ∧ i + j < nOut := ⟨Or.inl hiA, by omega⟩
    rw [if_pos hp]
  · by_cases h2 : i + j + 1 = c
    · have hp : (i < as.length ∨ i = as.length ∧ j < 0) ∧ i + j < nOut := ⟨Or.inl hiA, by omega⟩
      rw [if_pos hp]
    · simp only [h1, h2, ↓reduceIte, add_zero, ite_self]


/-! ## Upper-Triangular Chunked Vector Negacyclic Squaring (`chunkNegSq`) -/

def chunkNegSq_diag (W K d nOut bK b2K idx : ℕ) (a : List ℕ) (acc : List (List ℕ)) :
    List (List ℕ) :=
  if 2 * idx < nOut then
    let prod := negSqI bK b2K d a
    let sp := prod.map (splitChunkZ W K)
    let lo := sp.map Prod.fst
    let hi := sp.map Prod.snd
    let acc1 := listVecAddAtZ bK (2 * idx) lo acc
    if 2 * idx + 1 < nOut then listVecAddAtZ bK (2 * idx + 1) hi acc1 else acc1
  else acc

theorem chunkNegSq_diag_len (W K d nOut bK b2K idx : ℕ) (a : List ℕ) (acc : List (List ℕ)) :
    (chunkNegSq_diag W K d nOut bK b2K idx a acc).length = acc.length := by
  unfold chunkNegSq_diag
  split_ifs <;> simp [listVecAddAtZ_len]

def chunkNegSq_off (W K d nOut bK b2K i : ℕ) (a : List ℕ) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let acc' :=
      if i + j < nOut then
        let prod := negConvI bK b2K d a b
        let sp := prod.map (splitChunkZ W K)
        let lo := sp.map Prod.fst
        let hi := sp.map Prod.snd
        let acc1 := listVecAddAtZ bK (i + j) lo acc
        let acc2 := listVecAddAtZ bK (i + j) lo acc1
        if i + j + 1 < nOut then
          let acc3 := listVecAddAtZ bK (i + j + 1) hi acc2
          listVecAddAtZ bK (i + j + 1) hi acc3
        else acc2
      else acc
    chunkNegSq_off W K d nOut bK b2K i a (j + 1) bs acc'

theorem chunkNegSq_off_len (W K d nOut bK b2K i : ℕ) (a : List ℕ)
    (j₀ : ℕ) (bs acc : List (List ℕ)) :
    (chunkNegSq_off W K d nOut bK b2K i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkNegSq_off]
  | cons b bs ih =>
    dsimp only [chunkNegSq_off]
    rw [ih]
    split_ifs <;> simp [listVecAddAtZ_len]

def chunkNegSq_outer (W K d nOut bK b2K : ℕ) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], acc => acc
  | i, a :: as, acc =>
    let acc1 := chunkNegSq_diag W K d nOut bK b2K i a acc
    let acc2 := chunkNegSq_off W K d nOut bK b2K i a (i + 1) as acc1
    chunkNegSq_outer W K d nOut bK b2K (i + 1) as acc2

theorem chunkNegSq_outer_len (W K d nOut bK b2K i₀ : ℕ) (as acc : List (List ℕ)) :
    (chunkNegSq_outer W K d nOut bK b2K i₀ as acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkNegSq_outer]
  | cons a as ih =>
    dsimp only [chunkNegSq_outer]
    rw [ih, chunkNegSq_off_len, chunkNegSq_diag_len]

def chunkNegSq (W K d nOut : ℕ) (as : List (List ℕ)) : List (List ℕ) :=
  let bK := biasFast W K
  let b2K := biasFast W (2 * K)
  let zeroVec := List.replicate (2 ^ d) bK
  chunkNegSq_outer W K d nOut bK b2K 0 as (List.replicate nOut zeroVec)

theorem chunkNegSq_len (W K d nOut : ℕ) (as : List (List ℕ)) :
    (chunkNegSq W K d nOut as).length = nOut := by
  unfold chunkNegSq
  rw [chunkNegSq_outer_len, List.length_replicate]

private theorem negMulZ_symm (d : ℕ) (a b : ℕ → ℤ) (t : ℕ) :
    negMulZ d a b t = negMulZ d b a t := by
  unfold negMulZ
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [show u + v = v + u by omega, mul_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [show u + v = v + u by omega, mul_comm]

theorem specNeg_symm (d K : ℕ) (f g : ℕ → ℕ → ℤ) {t z : ℕ} (hz : z < 2 * K) :
    specNeg d K f g t z = specNeg d K g f t z := by
  rw [specNeg_eq_fullNegConv d K f g hz, specNeg_eq_fullNegConv d K g f hz, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [show r + s = s + r by omega, negMulZ_symm]

def negSqLo (K d nOut c t m : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i + j < nOut ∧ i + j = c then
    specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t m
  else 0

def negSqHi (K d nOut c t m : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i + j < nOut ∧ i + j + 1 < nOut ∧ i + j + 1 = c then
    specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t (K + m)
  else 0

def partialNegSqZ (K nA nOut d : ℕ) (F : ℕ → ℕ → ℤ) (i₀ j₀ c t m : ℕ) : ℤ :=
  ∑ i ∈ range nA, ∑ j ∈ range nA,
    (sqPairWeight i₀ j₀ i j * negSqLo K d nOut c t m F i j +
     sqPairWeight i₀ j₀ i j * negSqHi K d nOut c t m F i j)

theorem partialNegSqZ_bound {K nA nOut d c t m : ℕ} (hK : 0 < K) (ht : t < 2 ^ d) (hm : m < K)
    {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (w1 w2 : ℕ → ℕ → ℤ)
    (hw1 : ∀ i j, 0 ≤ w1 i j ∧ w1 i j ≤ upperMult i j)
    (hw2 : ∀ i j, 0 ≤ w2 i j ∧ w2 i j ≤ upperMult i j) :
    |∑ i ∈ range nA, ∑ j ∈ range nA,
      (w1 i j * negSqLo K d nOut c t m F i j + w2 i j * negSqHi K d nOut c t m F i j)| ≤
      (fullConvN SA SA (c * K + m) : ℤ) := by
  have hconv_eq : ∀ i j z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) z =
      (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) z : ℤ) := fun i j z => by
    unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  refine sq_abs_weighted_le hK hm hSA0 (fun i hi j hj => ?_) (fun i hi j hj => ?_) hw1 hw2
  · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
      fun r hr => hFSA (i * K + r) (by nlinarith)
    have hLj : L1Bounded K (2 ^ d) (fun v s => F v (j * K + s)) (fun s => (SA (j * K + s) : ℤ)) :=
      fun s hs => hFSA (j * K + s) (by nlinarith)
    unfold negSqLo
    by_cases h : i + j < nOut ∧ i + j = c
    · rw [if_pos h, if_pos h.2]; exact (specNeg_entry_le hLi hLj ht m).trans_eq (hconv_eq i j m)
    · rw [if_neg h, abs_zero]; split_ifs <;> positivity
  · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
      fun r hr => hFSA (i * K + r) (by nlinarith)
    have hLj : L1Bounded K (2 ^ d) (fun v s => F v (j * K + s)) (fun s => (SA (j * K + s) : ℤ)) :=
      fun s hs => hFSA (j * K + s) (by nlinarith)
    unfold negSqHi
    by_cases h : i + j < nOut ∧ i + j + 1 < nOut ∧ i + j + 1 = c
    · rw [if_pos h, if_pos h.2.2]; exact (specNeg_entry_le hLi hLj ht (K + m)).trans_eq (hconv_eq i j (K + m))
    · rw [if_neg h, abs_zero]; split_ifs <;> positivity

theorem partialNegSqZ_abs_le {K nA nOut d c t m : ℕ} (hK : 0 < K) (ht : t < 2 ^ d) (hm : m < K)
    {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (i₀ j₀ : ℕ) :
    |partialNegSqZ K nA nOut d F i₀ j₀ c t m| ≤ (fullConvN SA SA (c * K + m) : ℤ) :=
  partialNegSqZ_bound hK ht hm hFSA hSA0 _ _ (sqPairWeight_le_upper i₀ j₀) (sqPairWeight_le_upper i₀ j₀)

theorem chunkNegSq_diag_eq {W K d nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSA : ∀ x < nA * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (a : List ℕ) (ha : EncList W K (2 ^ d) a (fun u r => F u (i₀ * K + r)))
    (acc : List (List ℕ)) (hacc_len : acc.length = nOut)
    (hacc_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegSqZ K nA nOut d F i₀ i₀ c)) :
    (chunkNegSq_diag W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a acc).length = nOut ∧
    (∀ c < nOut, EncList W K (2 ^ d)
      ((chunkNegSq_diag W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a acc).getD c [])
      (partialNegSqZ K nA nOut d F i₀ (i₀ + 1) c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hnext_bnd : ∀ c < nOut, ∀ t < 2 ^ d,
      InBounds W K (fun m => partialNegSqZ K nA nOut d F i₀ (i₀ + 1) c t m) := fun c hc t ht m hm => by
    have hab := partialNegSqZ_abs_le (nOut := nOut) (c := c) hK ht hm hFSA hSA0 i₀ (i₀ + 1)
    have hlt1 : (fullConvN SA SA (c * K + m) : ℤ) < 2 ^ (W - 1) :=
      (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hc hm))
    exact abs_lt.mp (hab.trans_lt hlt1) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hstep_sum : ∀ c t m, partialNegSqZ K nA nOut d F i₀ (i₀ + 1) c t m =
      partialNegSqZ K nA nOut d F i₀ i₀ c t m +
        (negSqLo K d nOut c t m F i₀ i₀ + negSqHi K d nOut c t m F i₀ i₀) := by
    intro c t m
    have hum : upperMult i₀ i₀ = 1 := by unfold upperMult; simp
    have hs := sum_sqPairWeight_step hi₀ le_rfl hi₀
      (fun i j => negSqLo K d nOut c t m F i j + negSqHi K d nOut c t m F i j)
    unfold partialNegSqZ; simp_rw [← mul_add]; rw [hs, hum, one_mul]
  by_cases h2i : 2 * i₀ < nOut
  · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i₀ * K + r)) (fun r => (SA (i₀ * K + r) : ℤ)) :=
      fun r hr => hFSA _ (by nlinarith)
    have hSAi0 : ∀ r < K, (0 : ℤ) ≤ (SA (i₀ * K + r) : ℤ) := fun _ _ => Int.natCast_nonneg _
    have hSAi : ∀ r < K, (SA (i₀ * K + r) : ℤ) < 2 ^ (W - 1) := fun r hr => hSA _ (by nlinarith)
    have hlo_bnd : ∀ t < 2 ^ d,
        InBounds W K (specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (i₀ * K + s)) t) := by
      intro t ht z hz
      have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SA (i₀ * K + s) : ℤ)) z =
          (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (i₀ * K + s)) z : ℤ) := by
        unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      have hab := (specNeg_entry_le hLi hLi ht z).trans_eq hconv_eq
      have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ i₀ z
      have hlt_full : (i₀ + i₀) * K + z < nOut * K := by
        have hlt := mul_add_lt_mul h2i hz
        rwa [show 2 * i₀ = i₀ + i₀ by omega] at hlt
      have hlt1 : (fullConvN SA SA ((i₀ + i₀) * K + z) : ℤ) < 2 ^ (W - 1) :=
        (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ hlt_full)
      exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt1)) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hneg_lo := negConvI_lo_eq hW ha ha hLi hLi hSAi hSAi hlo_bnd
    rw [← negSqI_eq_negConvI, ← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_lo
    let prod := negSqI (biasFast W K) (biasFast W (2 * K)) d a
    let sp := prod.map (splitChunkZ W K)
    let lo := sp.map Prod.fst
    have hlo_enc : EncList W K (2 ^ d) lo
        (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (i₀ * K + s)) t m) := by
      refine ⟨by simp only [lo, sp, List.length_map]; exact hneg_lo.1, fun t ht => ?_⟩
      have ht_len : t < prod.length := by rw [hneg_lo.1]; exact ht
      refine ⟨hlo_bnd t ht, ?_⟩
      simp only [lo, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
      have h := hneg_lo.2 t ht
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h
    let acc1 := listVecAddAtZ (biasFast W K) (2 * i₀) lo acc
    have hacc1_len : acc1.length = nOut := by rw [listVecAddAtZ_len, hacc_len]
    have hacc1_in : ∀ c < nOut, ∀ t < 2 ^ d, InBounds W K (fun m =>
        partialNegSqZ K nA nOut d F i₀ i₀ c t m + negSqLo K d nOut c t m F i₀ i₀) := fun c hc t ht m hm => by
      have hw1 : ∀ i j, 0 ≤ sqPairWeight i₀ i₀ i j + (if i = i₀ ∧ j = i₀ then (1 : ℤ) else 0) ∧
          sqPairWeight i₀ i₀ i j + (if i = i₀ ∧ j = i₀ then (1 : ℤ) else 0) ≤ upperMult i j := fun i j => by
        unfold sqPairWeight upperMult; split_ifs <;> omega
      have heq := sum_add_single_1D hi₀ hi₀ (sqPairWeight i₀ i₀) (sqPairWeight i₀ i₀)
        (fun i j => negSqLo K d nOut c t m F i j) (fun i j => negSqHi K d nOut c t m F i j) 1 0
      simp only [one_mul, zero_mul, ite_self, add_zero] at heq
      have hbd := partialNegSqZ_bound (nOut := nOut) (c := c) hK ht hm hFSA hSA0 _ _ hw1 (sqPairWeight_le_upper i₀ i₀)
      rw [← heq] at hbd
      have hlt1 : (fullConvN SA SA (c * K + m) : ℤ) < 2 ^ (W - 1) :=
        (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hc hm))
      exact abs_lt.mp (hbd.trans_lt hlt1) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hacc1_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc1.getD c []) (fun t m =>
        partialNegSqZ K nA nOut d F i₀ i₀ c t m + negSqLo K d nOut c t m F i₀ i₀) := by
      intro c hc; dsimp only [acc1]; rw [listVecAddAtZ_getD, hacc_len]
      by_cases hcc : c = 2 * i₀
      · subst hcc; rw [if_pos ⟨h2i, rfl⟩, biasFast_eq (by omega) hK28']
        have hlo : (fun t m => partialNegSqZ K nA nOut d F i₀ i₀ (2 * i₀) t m + negSqLo K d nOut (2 * i₀) t m F i₀ i₀) =
            (fun t m => partialNegSqZ K nA nOut d F i₀ i₀ (2 * i₀) t m +
              specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (i₀ * K + s)) t m) := funext fun t => funext fun m => by
          rw [negSqLo, if_pos ⟨by omega, by omega⟩]
        rw [hlo]
        exact EncList_add hW (hacc_enc _ h2i) hlo_enc (fun t ht => congrFun hlo t ▸ hacc1_in _ h2i t ht)
      · rw [if_neg (fun h => hcc h.2)]
        exact EncList_congr (hacc_enc c hc) fun t _ m _ => by simp [negSqLo, show i₀ + i₀ ≠ c by omega]
    unfold chunkNegSq_diag
    rw [if_pos h2i]
    dsimp only
    by_cases h2i1 : 2 * i₀ + 1 < nOut
    · have hSP : ∀ z < 2 * K, 3 * convZ K (fun r => (SA (i₀ * K + r) : ℤ))
          (fun s => (SA (i₀ * K + s) : ℤ)) z < 2 ^ (W - 1) := fun z hz => by
        have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SA (i₀ * K + s) : ℤ)) z =
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (i₀ * K + s)) z : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ i₀ z
        have hlt_full : (i₀ + i₀) * K + z < nOut * K := by
          have : i₀ + i₀ + 2 ≤ nOut := by omega
          nlinarith
        rw [hconv_eq]; exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by decide)).trans_lt (hGuard _ hlt_full)
      have hneg_enc := negConvI_eq W K hW (fun r => (SA (i₀ * K + r) : ℤ))
        (fun s => (SA (i₀ * K + s) : ℤ)) hSAi0 hSAi0 hSAi hSAi hSP d a a _ _ ha ha hLi hLi
      rw [← negSqI_eq_negConvI, ← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_enc
      let hi := sp.map Prod.snd
      have hhi_enc : EncList W K (2 ^ d) hi
          (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (i₀ * K + s)) t (K + m)) := by
        refine ⟨by simp only [hi, sp, List.length_map]; exact hneg_enc.1, fun t ht => ?_⟩
        have ht_len : t < prod.length := by rw [hneg_enc.1]; exact ht
        have hsp := splitChunkZ_eq hW (hneg_enc.2 t ht).1
        refine ⟨fun m hm => (hneg_enc.2 t ht).1 (K + m) (by omega), ?_⟩
        simp only [hi, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
        have hget : prod[t]'ht_len = encZ W (2 * K) (specNeg d K (fun u r => F u (i₀ * K + r))
            (fun v s => F v (i₀ * K + s)) t) := by
          have h := (hneg_enc.2 t ht).2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h; exact h
        rw [hget, hsp]
      rw [if_pos h2i1]
      refine ⟨by rw [listVecAddAtZ_len]; exact hacc1_len, fun c hc => ?_⟩
      change EncList W K (2 ^ d) ((listVecAddAtZ (biasFast W K) (2 * i₀ + 1) hi acc1).getD c []) _
      rw [listVecAddAtZ_getD, hacc1_len]
      by_cases hcc : c = 2 * i₀ + 1
      · subst hcc; rw [if_pos ⟨h2i1, rfl⟩, biasFast_eq (by omega) hK28']
        have hfn : (fun t m => (partialNegSqZ K nA nOut d F i₀ i₀ (2 * i₀ + 1) t m + negSqLo K d nOut (2 * i₀ + 1) t m F i₀ i₀) +
            specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (i₀ * K + s)) t (K + m)) =
            partialNegSqZ K nA nOut d F i₀ (i₀ + 1) (2 * i₀ + 1) := funext fun t => funext fun m => by
          rw [hstep_sum (2 * i₀ + 1) t m]
          rw [negSqHi, if_pos ⟨by omega, by omega, by omega⟩, add_assoc]
        rw [← hfn]
        exact EncList_add hW (hacc1_enc _ h2i1) hhi_enc (fun t ht => (congrFun hfn t).symm ▸ hnext_bnd _ h2i1 t ht)
      · rw [if_neg (fun h => hcc h.2)]
        exact EncList_congr (hacc1_enc c hc) fun t _ m _ => by
          rw [hstep_sum c t m]; simp [negSqHi, show i₀ + i₀ + 1 ≠ c by omega]
    · rw [if_neg h2i1]
      refine ⟨hacc1_len, fun c hc => ?_⟩
      exact EncList_congr (hacc1_enc c hc) fun t _ m _ => by
        rw [hstep_sum c t m]; simp [negSqHi, show ¬ (i₀ + i₀ + 1 < nOut) by omega]
  · unfold chunkNegSq_diag; rw [if_neg h2i]
    refine ⟨hacc_len, fun c hc => EncList_congr (hacc_enc c hc) fun t _ m _ => ?_⟩
    rw [hstep_sum c t m]; simp [negSqLo, negSqHi, show ¬ (i₀ + i₀ < nOut) by omega]


end Ap2PowCoordEngine
end
