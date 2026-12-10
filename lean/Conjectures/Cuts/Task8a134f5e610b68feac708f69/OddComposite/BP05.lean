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
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BP04

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BP05 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
namespace UBound
open Finset PackedWord HistSieve RowSieve
noncomputable section
theorem mod_one_eq (n : ℕ) : n.mod 1 = Nat.mod 0 1 := Nat.mod_one n

theorem checkLanesLt_sound {w len b : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < len, f i < 2 ^ w)
    (h : checkLanesLt w len b (word (2 ^ w) len f) = true) :
    ∀ i < len, f i < 2 ^ b := by
  unfold checkLanesLt at h
  by_cases hbw : b ≥ w
  · intro i hi; exact (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hbw)
  · rw [ite_eq_right hbw, beq_iff_eq] at h
    have hw : 0 < w := by omega
    have hm_lt : ((((1 : ℕ) <<< (w - b)) - 1) <<< b) < 2 ^ w := by
      rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
      have h1 : 2 ^ (w - b) - 1 < 2 ^ (w - b) := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
      calc (2 ^ (w - b) - 1) * 2 ^ b < 2 ^ (w - b) * 2 ^ b :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos b)
        _ = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [repW_eq w len _ hw, word_and f _ hf (fun _ _ => hm_lt)] at h
    intro i hi
    have hlt_and : ∀ j < len, (f j &&& ((((1 : ℕ) <<< (w - b)) - 1) <<< b)) < 2 ^ w := fun j hj =>
      Nat.lt_of_le_of_lt Nat.and_le_left (hf j hj)
    have hl := lane_word w len _ hlt_and hi
    rw [h] at hl
    have hzi : (f i &&& ((((1 : ℕ) <<< (w - b)) - 1) <<< b)) = 0 := by simpa [lane] using hl.symm
    have hdiv_lt : f i / 2 ^ b < 2 ^ (w - b) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact hf i hi
    have hsh : (f i >>> b) = 0 := by
      have h1 : (f i &&& ((((1 : ℕ) <<< (w - b)) - 1) <<< b)) >>> b = 0 := by rw [hzi]; simp
      rw [Nat.shiftRight_and_distrib, Nat.shiftLeft_eq] at h1
      simp only [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft] at h1 ⊢
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos b), Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hdiv_lt] at h1
      exact h1
    rw [Nat.shiftRight_eq_div_pow] at hsh
    by_contra hge; push Not at hge
    have := Nat.div_pos hge (Nat.two_pow_pos b); omega

theorem truncW_mul_eq {w La Lb L : ℕ} {fa fb : ℕ → ℕ}
    (hc : ∀ s < L, (∑ i ∈ range La, ∑ j ∈ range Lb, if i + j = s then fa i * fb j else 0) < 2 ^ w) :
    truncW w L (word (2 ^ w) La fa * word (2 ^ w) Lb fb) =
      word (2 ^ w) L (fun s => ∑ i ∈ range La, ∑ j ∈ range Lb, if i + j = s then fa i * fb j else 0) := by
  let c := fun s => ∑ i ∈ range La, ∑ j ∈ range Lb, if i + j = s then fa i * fb j else 0
  let M := max L (La + Lb)
  have hprod : word (2 ^ w) La fa * word (2 ^ w) Lb fb = ∑ s ∈ range M, c s * (2 ^ w) ^ s := by
    unfold word; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hfib : ∀ s ∈ range M, c s * (2 ^ w) ^ s =
        ∑ i ∈ range La, ∑ j ∈ range Lb, if i + j = s then fa i * (2 ^ w) ^ i * (fb j * (2 ^ w) ^ j) else 0 := by
      intro s _; dsimp only [c]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i + j = s
      · rw [ite_eq_left h, ite_eq_left h, ← h, pow_add]; ring
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    conv_rhs => rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i + j ∈ range M := mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
    symm
    rw [Finset.sum_eq_single_of_mem (i + j) hij]
    · simp
    · intro s _ hne; rw [ite_eq_right (Ne.symm hne)]
  have hsplit : ∑ s ∈ range M, c s * (2 ^ w) ^ s =
      word (2 ^ w) L c + (2 ^ w) ^ L * ∑ t ∈ range (M - L), c (L + t) * (2 ^ w) ^ t := by
    have hML : M = L + (M - L) := by omega
    conv_lhs => rw [hML, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [pow_add]; ring
  unfold truncW
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul, hprod, hsplit,
      Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (word_bound (2 ^ w) L c (Nat.two_pow_pos w) hc)]

theorem countQ_le_one (q sh k a j : ℕ) :
    countQ q BCUT (MicroGrid.binQ sh) k a j ≤ countQ 1 BCUT (MicroGrid.binQ sh) k 0 j := by
  unfold countQ
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; exact ⟨h1.1, mod_one_eq _⟩
  · exact Nat.zero_le _
  · exact le_rfl

theorem countQ1_conv {sh k1 k2 : ℕ} (hsh : sh ≤ 12) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    {s : ℕ} (hs : s < lenK sh (k1 + k2)) :
    countQ 1 BCUT (MicroGrid.binQ sh) (k1 + k2) 0 ((k1 + k2) * origQ sh + s) =
      ∑ i ∈ range (lenK sh k1), ∑ j ∈ range (lenK sh k2),
        if i + j = s then
          countQ 1 BCUT (MicroGrid.binQ sh) k1 0 (k1 * origQ sh + i) *
          countQ 1 BCUT (MicroGrid.binQ sh) k2 0 (k2 * origQ sh + j)
        else 0 := by
  have horig_le : ∀ (m : Atom BCUT), origQ sh ≤ MicroGrid.binQ sh (aval m) := fun m => by
    have hge := MicroGrid.bin0_ge_first0 (aval_ge29 m) (aval_le m)
    unfold origQ MicroGrid.binQ; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (by unfold baseOrigin MicroGrid.first0 at *; omega)
  have h1_lt : ∀ (m : Atom BCUT), MicroGrid.binQ sh (aval m) < origQ sh + totalLenQ sh := fun m => by
    have hle := MicroGrid.bin0_le_last0 (aval_le m)
    unfold origQ MicroGrid.binQ totalLenQ rowLenQ
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : 2 ^ sh ∣ baseOrigin ∧ 2 ^ sh ∣ NROW := by
      unfold baseOrigin NROW; interval_cases sh <;> decide
    have hlt : MicroGrid.last0 < baseOrigin + 234 * NROW := by decide
    have hsum : (baseOrigin / 2 ^ sh + 234 * (NROW / 2 ^ sh)) * 2 ^ sh = baseOrigin + 234 * NROW := by
      rw [add_mul, mul_assoc, Nat.div_mul_cancel hdiv.1, Nat.div_mul_cancel hdiv.2]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr (by omega)
  have ht_ge : ∀ (k : ℕ) (t : Tuple BCUT k), k * origQ sh ≤ tindex (MicroGrid.binQ sh) t := fun k t => by
    unfold tindex
    calc k * origQ sh = ∑ _r : Fin k, origQ sh := by simp
      _ ≤ ∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) := Finset.sum_le_sum fun r _ => horig_le (t r)
  have hlen_ge : ∀ (k : ℕ), 2 ≤ k → k ≤ k1 + k2 → lenK sh (k1 + k2) ≤ lenK sh k := fun k hk _ => by
    unfold lenK; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have : k * origQ sh ≤ (k1 + k2) * origQ sh := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Split Tuple BCUT (k1 + k2) into Tuple BCUT k1 x Tuple BCUT k2
  let splitT : Tuple BCUT (k1 + k2) → Tuple BCUT k1 × Tuple BCUT k2 := fun t =>
    (fun r => t ⟨r.val, by omega⟩, fun r => t ⟨k1 + r.val, by omega⟩)
  let joinT : Tuple BCUT k1 × Tuple BCUT k2 → Tuple BCUT (k1 + k2) := fun p r =>
    if h : r.val < k1 then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - k1, by omega⟩
  have hidx_add : ∀ t : Tuple BCUT (k1 + k2),
      tindex (MicroGrid.binQ sh) t =
        tindex (MicroGrid.binQ sh) (splitT t).1 + tindex (MicroGrid.binQ sh) (splitT t).2 := fun t => by
    unfold tindex splitT; exact Fin.sum_univ_add _
  have hbij : countQ 1 BCUT (MicroGrid.binQ sh) (k1 + k2) 0 ((k1 + k2) * origQ sh + s) =
      ∑ p : Tuple BCUT k1 × Tuple BCUT k2,
        if tindex (MicroGrid.binQ sh) p.1 + tindex (MicroGrid.binQ sh) p.2 = (k1 + k2) * origQ sh + s then 1 else 0 := by
    unfold countQ
    refine Finset.sum_bij (fun t _ => splitT t) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro t1 _ t2 _ h; funext r
      by_cases hr : r.val < k1
      · exact congrFun (congrArg Prod.fst h) ⟨r.val, hr⟩
      · have he := congrFun (congrArg Prod.snd h) ⟨r.val - k1, by omega⟩
        simpa [splitT, show k1 + (r.val - k1) = r.val by omega] using he
    · intro p _; refine ⟨joinT p, mem_univ _, Prod.ext ?_ ?_⟩
      · funext r; simp [splitT, joinT, r.isLt]
      · funext r; simp [splitT, joinT]
    · intro t _; rw [hidx_add]; simp only [mod_one_eq, and_true]
  rw [hbij, Fintype.sum_prod_type]
  -- Expand RHS into the same double sum over Tuple BCUT k1 and Tuple BCUT k2
  have hRHS : (∑ i ∈ range (lenK sh k1), ∑ j ∈ range (lenK sh k2),
      if i + j = s then
        countQ 1 BCUT (MicroGrid.binQ sh) k1 0 (k1 * origQ sh + i) *
        countQ 1 BCUT (MicroGrid.binQ sh) k2 0 (k2 * origQ sh + j)
      else 0) =
      ∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
        ∑ i ∈ range (lenK sh k1), ∑ j ∈ range (lenK sh k2),
          if i + j = s ∧ tindex (MicroGrid.binQ sh) t1 = k1 * origQ sh + i ∧
             tindex (MicroGrid.binQ sh) t2 = k2 * origQ sh + j then 1 else 0 := by
    have hinner : ∀ i j,
        (if i + j = s then
          countQ 1 BCUT (MicroGrid.binQ sh) k1 0 (k1 * origQ sh + i) *
          countQ 1 BCUT (MicroGrid.binQ sh) k2 0 (k2 * origQ sh + j)
        else 0) =
        ∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
          if i + j = s ∧ tindex (MicroGrid.binQ sh) t1 = k1 * origQ sh + i ∧
             tindex (MicroGrid.binQ sh) t2 = k2 * origQ sh + j then 1 else 0 := fun i j => by
      by_cases h : i + j = s
      · rw [ite_eq_left h]; unfold countQ; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
        simp only [h, true_and, mod_one_eq, and_true]
        split_ifs <;> simp_all
      · rw [ite_eq_right h]; symm; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
    simp_rw [hinner]
    trans (∑ i ∈ range (lenK sh k1), ∑ t1 : Tuple BCUT k1, ∑ j ∈ range (lenK sh k2), ∑ t2 : Tuple BCUT k2,
        if i + j = s ∧ tindex (MicroGrid.binQ sh) t1 = k1 * origQ sh + i ∧
           tindex (MicroGrid.binQ sh) t2 = k2 * origQ sh + j then 1 else 0)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t1 _ => ?_
    trans (∑ i ∈ range (lenK sh k1), ∑ t2 : Tuple BCUT k2, ∑ j ∈ range (lenK sh k2),
        if i + j = s ∧ tindex (MicroGrid.binQ sh) t1 = k1 * origQ sh + i ∧
           tindex (MicroGrid.binQ sh) t2 = k2 * origQ sh + j then 1 else 0)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hRHS]
  refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  have h1g := ht_ge k1 t1; have h2g := ht_ge k2 t2
  let i0 := tindex (MicroGrid.binQ sh) t1 - k1 * origQ sh
  let j0 := tindex (MicroGrid.binQ sh) t2 - k2 * origQ sh
  by_cases hsum : tindex (MicroGrid.binQ sh) t1 + tindex (MicroGrid.binQ sh) t2 = (k1 + k2) * origQ sh + s
  · rw [ite_eq_left hsum]
    have hi0j0 : i0 + j0 = s := by dsimp [i0, j0]; rw [add_mul] at hsum; omega
    have hi0_lt : i0 < lenK sh k1 := by
      by_cases hk1e : k1 = 1
      · subst hk1e
        have ht1 : tindex (MicroGrid.binQ sh) t1 = MicroGrid.binQ sh (aval (t1 0)) := by
          unfold tindex; exact Fin.sum_univ_one _
        change tindex (MicroGrid.binQ sh) t1 - 1 * origQ sh < totalLenQ sh
        rw [ht1, one_mul]; have := h1_lt (t1 0); omega
      · have := hlen_ge k1 (by omega) (by omega); omega
    have hj0_lt : j0 < lenK sh k2 := by
      by_cases hk2e : k2 = 1
      · subst hk2e
        have ht2 : tindex (MicroGrid.binQ sh) t2 = MicroGrid.binQ sh (aval (t2 0)) := by
          unfold tindex; exact Fin.sum_univ_one _
        change tindex (MicroGrid.binQ sh) t2 - 1 * origQ sh < totalLenQ sh
        rw [ht2, one_mul]; have := h1_lt (t2 0); omega
      · have := hlen_ge k2 (by omega) (by omega); omega
    symm
    rw [Finset.sum_eq_single_of_mem i0 (mem_range.mpr hi0_lt)]
    · rw [Finset.sum_eq_single_of_mem j0 (mem_range.mpr hj0_lt)]
      · rw [ite_eq_left ⟨hi0j0, by dsimp [i0]; omega, by dsimp [j0]; omega⟩]
      · intro j _ hne; rw [ite_eq_right (by rintro ⟨_, _, hj⟩; apply hne; dsimp [j0]; omega)]
    · intro i _ hne; exact Finset.sum_eq_zero fun j _ =>
        ite_eq_right (by rintro ⟨_, hi, _⟩; apply hne; dsimp [i0]; omega)
  · rw [ite_eq_right hsum]; symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    rintro ⟨hij, h1, h2⟩; apply hsum; rw [h1, h2, add_mul]; omega

theorem countQ_coarse_le {sh sh' k B j : ℕ} (hsh : sh ≤ sh') (hk : 1 ≤ k)
    (hj : j ≤ jhiQ sh)
    (hB : ∀ i ≤ jhiQ sh', countQ 1 BCUT (MicroGrid.binQ sh') k 0 i < B) :
    countQ 1 BCUT (MicroGrid.binQ sh) k 0 j < k * B := by
  let d := sh' - sh
  have hD : 0 < 2 ^ d := Nat.two_pow_pos d
  have hbin_div : ∀ m, MicroGrid.binQ sh' m = MicroGrid.binQ sh m / 2 ^ d := fun m => by
    unfold MicroGrid.binQ
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← pow_add, show sh + d = sh' by omega]
  have hdiv_sum : ∀ t : Tuple BCUT k,
      tindex (MicroGrid.binQ sh) t / 2 ^ d ≤ tindex (MicroGrid.binQ sh') t + (k - 1) ∧
      tindex (MicroGrid.binQ sh') t ≤ tindex (MicroGrid.binQ sh) t / 2 ^ d := fun t => by
    unfold tindex; simp_rw [hbin_div]
    have hmul_le : (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d) * 2 ^ d ≤
        ∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ => by
        rw [mul_comm]; exact Nat.mul_div_le _ _
    have hmul_ge : ∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) ≤
        (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d) * 2 ^ d + k * (2 ^ d - 1) := by
      rw [Finset.sum_mul]
      calc ∑ r : Fin k, MicroGrid.binQ sh (aval (t r))
          = ∑ r : Fin k, (MicroGrid.binQ sh (aval (t r)) / 2 ^ d * 2 ^ d +
              MicroGrid.binQ sh (aval (t r)) % 2 ^ d) := Finset.sum_congr rfl fun r _ => by
                rw [mul_comm, Nat.div_add_mod]
        _ = (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d * 2 ^ d) +
            (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) % 2 ^ d) := Finset.sum_add_distrib
        _ ≤ _ + ∑ _r : Fin k, (2 ^ d - 1) := Nat.add_le_add_left
            (Finset.sum_le_sum fun r _ => by have := Nat.mod_lt (MicroGrid.binQ sh (aval (t r))) hD; omega) _
        _ = _ := by simp
    refine ⟨?_, (Nat.le_div_iff_mul_le hD).mpr hmul_le⟩
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    have hsub : (k - 1) + 1 = k := by omega
    have hkl : k * (2 ^ d - 1) < k * 2 ^ d := Nat.mul_lt_mul_of_pos_left (by omega) hk
    calc ∑ r : Fin k, MicroGrid.binQ sh (aval (t r))
        ≤ (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d) * 2 ^ d + k * (2 ^ d - 1) := hmul_ge
      _ < (∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d) * 2 ^ d + k * 2 ^ d := by omega
      _ = ((∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) / 2 ^ d) + (k - 1) + 1) * 2 ^ d := by
            rw [add_assoc, hsub, add_mul]
  let S := Icc (j / 2 ^ d - (k - 1)) (j / 2 ^ d)
  have hle_sum : countQ 1 BCUT (MicroGrid.binQ sh) k 0 j ≤
      ∑ i ∈ S, countQ 1 BCUT (MicroGrid.binQ sh') k 0 i := by
    unfold countQ; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h : tindex (MicroGrid.binQ sh) t = j
    · simp only [h, mod_one_eq, and_true, ↓reduceIte]
      have hds := hdiv_sum t; rw [h] at hds
      have hmem : tindex (MicroGrid.binQ sh') t ∈ S := mem_Icc.mpr ⟨by omega, hds.2⟩
      exact le_trans (by simp : 1 ≤ if tindex (MicroGrid.binQ sh') t = tindex (MicroGrid.binQ sh') t then 1 else 0)
        (Finset.single_le_sum (f := fun x => if tindex (MicroGrid.binQ sh') t = x then 1 else 0) (fun _ _ => Nat.zero_le _) hmem)
    · simp [h]
  have hj_hi : j / 2 ^ d ≤ jhiQ sh' := by
    unfold jhiQ at hj ⊢
    rw [Nat.shiftRight_eq_div_pow] at hj ⊢
    calc j / 2 ^ d ≤ (jhi0Const / 2 ^ sh) / 2 ^ d := Nat.div_le_div_right hj
      _ = jhi0Const / 2 ^ sh' := by rw [Nat.div_div_eq_div_mul, ← pow_add, show sh + d = sh' by omega]
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hB 0 (Nat.zero_le _))
  have hcard : S.card ≤ k := by dsimp [S]; rw [Nat.card_Icc]; omega
  calc countQ 1 BCUT (MicroGrid.binQ sh) k 0 j
      ≤ ∑ i ∈ S, countQ 1 BCUT (MicroGrid.binQ sh') k 0 i := hle_sum
    _ ≤ ∑ _i ∈ S, (B - 1) := Finset.sum_le_sum fun i hi => by
        have := hB i ((mem_Icc.mp hi).2.trans hj_hi); omega
    _ = S.card * (B - 1) := by simp
    _ ≤ k * (B - 1) := Nat.mul_le_mul_right _ hcard
    _ < k * B := Nat.mul_lt_mul_of_pos_left (by omega) hk

theorem countQ_trivial_lt184 {sh k j : ℕ} (hk : k ≤ 7) :
    countQ 1 BCUT (MicroGrid.binQ sh) k 0 j < 2 ^ 184 := by
  have hle : countQ 1 BCUT (MicroGrid.binQ sh) k 0 j ≤ Fintype.card (Tuple BCUT k) := by
    unfold countQ
    calc _ ≤ ∑ _t : Tuple BCUT k, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = Fintype.card (Tuple BCUT k) := by simp
  have hatom : Fintype.card (Atom BCUT) ≤ BCUT + 1 := by
    calc Fintype.card (Atom BCUT) ≤ Fintype.card (Fin (BCUT + 1)) :=
          Fintype.card_subtype_le _
      _ = BCUT + 1 := Fintype.card_fin _
  have hlt : Fintype.card (Atom BCUT) < 2 ^ 26 := lt_of_le_of_lt hatom (by decide)
  calc countQ 1 BCUT (MicroGrid.binQ sh) k 0 j
      ≤ Fintype.card (Tuple BCUT k) := hle
    _ = (Fintype.card (Atom BCUT)) ^ k := by unfold Tuple; rw [Fintype.card_fun, Fintype.card_fin]
    _ ≤ (2 ^ 26) ^ k := Nat.pow_le_pow_left hlt.le k
    _ ≤ (2 ^ 26) ^ 7 := Nat.pow_le_pow_right (by decide) hk
    _ < 2 ^ 184 := by decide

theorem countQ_zero_below_orig {sh k j : ℕ} (hj : j < k * origQ sh) :
    countQ 1 BCUT (MicroGrid.binQ sh) k 0 j = 0 := by
  unfold countQ; refine Finset.sum_eq_zero fun t _ => ite_eq_right ?_
  rintro ⟨he, _⟩
  have hge : k * origQ sh ≤ tindex (MicroGrid.binQ sh) t := by
    unfold tindex
    calc k * origQ sh = ∑ _r : Fin k, origQ sh := by simp
      _ ≤ ∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) := Finset.sum_le_sum fun r _ => by
            have := MicroGrid.bin0_ge_first0 (aval_ge29 (t r)) (aval_le (t r))
            unfold origQ MicroGrid.binQ; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            exact Nat.div_le_div_right (by unfold baseOrigin MicroGrid.first0 at *; omega)
  omega

theorem sum_spec9_eq_U1 (sh j : ℕ) :
    (∑ c ∈ range 6, countQ 9 BCUT (MicroGrid.binQ sh) 1 (elemIdx spec9 c) j) =
      countQ 1 BCUT (MicroGrid.binQ sh) 1 0 j := by
  have hsv9 : SpecValid spec9 := specValid_of_idx 10 (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hel, hinj, hsurj, _⟩ := hsv9
  unfold countQ; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hidx : tindex (MicroGrid.binQ sh) t = j
  · simp only [hidx, mod_one_eq, and_true, true_and, ↓reduceIte]
    have hm_copW : (tprod t).Coprime W9 := by
      unfold tprod; simp only [Fin.prod_univ_one]; exact (t 0).prop.2
    have hm_cop3 : (tprod t).Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ W9) hm_copW
    have hm_cop9 : (tprod t).Coprime 9 := by
      simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using hm_cop3.pow_right 2
    have hmod_cop : (tprod t % 9).Coprime 9 := by
      change Nat.gcd (tprod t % 9) 9 = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hm_cop9.gcd_eq_one
    obtain ⟨c0, hc0, he0⟩ := hsurj (tprod t % 9) (Nat.mod_lt _ (by decide)) hmod_cop
    have hc0_6 : c0 < 6 := hc0
    rw [Finset.sum_eq_single_of_mem c0 (mem_range.mpr hc0_6)]
    · rw [ite_eq_left]; change tprod t % 9 = elemIdx spec9 c0 % 9
      rw [he0, Nat.mod_mod]
    · intro c hc hne; rw [ite_eq_right]; intro heq; apply hne
      change tprod t % 9 = elemIdx spec9 c % 9 at heq
      have hclt : elemIdx spec9 c < 9 := (hel c (mem_range.mp hc)).2.1
      rw [Nat.mod_eq_of_lt hclt] at heq
      exact hinj c (mem_range.mp hc) c0 hc0 (heq.symm.trans he0.symm)
  · simp [hidx]

theorem checkShiftU_sound {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    {sh w kMax : ℕ} (hsh : sh ≤ 3) (hw : 16 ≤ w) (hkMax : kMax = 4 ∨ kMax = 7)
    (hprior : ∀ k, 1 ≤ k → k ≤ kMax → ∀ s < lenK sh k,
      countQ 1 BCUT (MicroGrid.binQ sh) k 0 (k * origQ sh + s) < 2 ^ w)
    (hrun : checkShiftU rows9 sh w kMax = true) :
    ∀ k, 1 ≤ k → k ≤ kMax → ∀ s < lenK sh k,
      countQ 1 BCUT (MicroGrid.binQ sh) k 0 (k * origQ sh + s) < 2 ^ ub sh k := by
  have hsv9 : SpecValid spec9 := specValid_of_idx 10 (by decide)
  have hall := buildAllH1_sound hsv9 hmono hlen hrows (sh := sh) (w := w) (Nat.zero_le sh) hsh hw
  have hu1_eq : buildU1 rows9 sh w =
      word (2 ^ w) (lenK sh 1) (fun s => countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (1 * origQ sh + s)) := by
    unfold buildU1 lenK; simp only [↓reduceIte, one_mul]
    rw [(hall.2 0 (by decide)).1, (hall.2 1 (by decide)).1, (hall.2 2 (by decide)).1,
        (hall.2 3 (by decide)).1, (hall.2 4 (by decide)).1, (hall.2 5 (by decide)).1]
    simp only [word_add]
    refine word_congr fun s _ => ?_
    have hs := sum_spec9_eq_U1 sh (origQ sh + s)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
    exact hs
  have hmul_step : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 ≤ kMax →
      truncW w (lenK sh (k1 + k2))
        (word (2 ^ w) (lenK sh k1) (fun s => countQ 1 BCUT (MicroGrid.binQ sh) k1 0 (k1 * origQ sh + s)) *
         word (2 ^ w) (lenK sh k2) (fun s => countQ 1 BCUT (MicroGrid.binQ sh) k2 0 (k2 * origQ sh + s))) =
      word (2 ^ w) (lenK sh (k1 + k2))
        (fun s => countQ 1 BCUT (MicroGrid.binQ sh) (k1 + k2) 0 ((k1 + k2) * origQ sh + s)) := by
    intro k1 k2 h1 h2 h12
    rw [truncW_mul_eq (fun s hs => by
      rw [← countQ1_conv (by omega) h1 h2 hs]; exact hprior (k1 + k2) (by omega) h12 s hs)]
    exact word_congr fun s hs => (countQ1_conv (by omega) h1 h2 hs).symm
  have hif : ∀ {c r : Bool}, (if !c then false else r) = true → c = true ∧ r = true := by
    intro c r h; cases c <;> simp at h ⊢; exact h
  let f := fun k s => countQ 1 BCUT (MicroGrid.binQ sh) k 0 (k * origQ sh + s)
  unfold checkShiftU at hrun
  set u1 := buildU1 rows9 sh w
  have e1 : u1 = word (2 ^ w) (lenK sh 1) (f 1) := hu1_eq
  obtain ⟨hc1, hrun⟩ := hif hrun
  have hb1 := checkLanesLt_sound (hprior 1 (by decide) (by omega)) (e1 ▸ hc1)
  set u2 := truncW w (lenK sh 2) (u1 * u1)
  have e2 : u2 = word (2 ^ w) (lenK sh 2) (f 2) := by
    dsimp only [u2]; rw [e1]; exact hmul_step 1 1 (by decide) (by decide) (by omega)
  obtain ⟨hc2, hrun⟩ := hif hrun
  have hb2 := checkLanesLt_sound (hprior 2 (by decide) (by omega)) (e2 ▸ hc2)
  set u3 := truncW w (lenK sh 3) (u2 * u1)
  have e3 : u3 = word (2 ^ w) (lenK sh 3) (f 3) := by
    dsimp only [u3]; rw [e2, e1]; exact hmul_step 2 1 (by decide) (by decide) (by omega)
  obtain ⟨hc3, hrun⟩ := hif hrun
  have hb3 := checkLanesLt_sound (hprior 3 (by decide) (by omega)) (e3 ▸ hc3)
  set u4 := truncW w (lenK sh 4) (u2 * u2)
  have e4 : u4 = word (2 ^ w) (lenK sh 4) (f 4) := by
    dsimp only [u4]; rw [e2]; exact hmul_step 2 2 (by decide) (by decide) (by omega)
  obtain ⟨hc4, hrun⟩ := hif hrun
  have hb4 := checkLanesLt_sound (hprior 4 (by decide) (by omega)) (e4 ▸ hc4)
  rcases hkMax with rfl | rfl
  · intro k hk1 hk4; interval_cases k <;> assumption
  · rw [ite_eq_right (by decide : ¬(7 ≤ 4))] at hrun
    set u5 := truncW w (lenK sh 5) (u4 * u1)
    have e5 : u5 = word (2 ^ w) (lenK sh 5) (f 5) := by
      dsimp only [u5]; rw [e4, e1]; exact hmul_step 4 1 (by decide) (by decide) (by decide)
    obtain ⟨hc5, hrun⟩ := hif hrun
    have hb5 := checkLanesLt_sound (hprior 5 (by decide) (by decide)) (e5 ▸ hc5)
    set u6 := truncW w (lenK sh 6) (u4 * u2)
    have e6 : u6 = word (2 ^ w) (lenK sh 6) (f 6) := by
      dsimp only [u6]; rw [e4, e2]; exact hmul_step 4 2 (by decide) (by decide) (by decide)
    obtain ⟨hc6, hrun⟩ := hif hrun
    have hb6 := checkLanesLt_sound (hprior 6 (by decide) (by decide)) (e6 ▸ hc6)
    set u7 := truncW w (lenK sh 7) (u4 * u3)
    have e7 : u7 = word (2 ^ w) (lenK sh 7) (f 7) := by
      dsimp only [u7]; rw [e4, e3]; exact hmul_step 4 3 (by decide) (by decide) (by decide)
    have hb7 := checkLanesLt_sound (hprior 7 (by decide) (by decide)) (e7 ▸ hrun)
    intro k hk1 hk7; interval_cases k <;> assumption

theorem buildU1Coarse12_eq {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r [])) :
    buildU1Coarse12 rows9 =
      word (2 ^ 184) (lenK 12 1) (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (1 * origQ 12 + s)) := by
  have hsv9 : SpecValid spec9 := specValid_of_idx 10 (by decide)
  have hsum12 : ∀ s < 234 * 8,
      (∑ t ∈ range (2 ^ 12),
        ∑ c ∈ range 6, cntW9 9 (MicroGrid.left0 (baseOrigin + (s * 2 ^ 12 + t)))
          (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ 12 + t))) (elemIdx spec9 c)) =
      countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s) := by
    intro s hs
    have horig : origQ 12 * 2 ^ 12 = baseOrigin := by decide
    have hstep : ∀ t ∈ range (2 ^ 12),
        (∑ c ∈ range 6, cntW9 9 (MicroGrid.left0 (baseOrigin + (s * 2 ^ 12 + t)))
          (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ 12 + t))) (elemIdx spec9 c)) =
        countQ 1 BCUT MicroGrid.bin0 1 0 ((origQ 12 + s) * 2 ^ 12 + t) := by
      intro t ht
      have ht' := mem_range.mp ht
      have hidx : baseOrigin + (s * 2 ^ 12 + t) = (origQ 12 + s) * 2 ^ 12 + t := by
        rw [add_mul, horig]; ring
      have hlt : baseOrigin + (s * 2 ^ 12 + t) < baseOrigin + 234 * NROW := by unfold NROW; omega
      have hc_eq : ∀ c ∈ range 6,
          cntW9 9 (MicroGrid.left0 (baseOrigin + (s * 2 ^ 12 + t)))
            (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ 12 + t))) (elemIdx spec9 c) =
          countQ 9 BCUT MicroGrid.bin0 1 (elemIdx spec9 c) ((origQ 12 + s) * 2 ^ 12 + t) := by
        intro c hc
        have hal : elemIdx spec9 c < 9 := (hsv9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c (mem_range.mp hc)).2.1
        rw [cntW9_eq_countQ1 hmono hal (by omega) hlt, hidx]
      rw [Finset.sum_congr rfl hc_eq]
      exact sum_spec9_eq_U1 0 ((origQ 12 + s) * 2 ^ 12 + t)
    rw [Finset.sum_congr rfl hstep]; unfold countQ; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tup _ => ?_
    simp only [tindex, Fin.sum_univ_one, MicroGrid.binQ, Nat.shiftRight_eq_div_pow, mod_one_eq, and_true]
    by_cases hdiv : MicroGrid.bin0 (aval (tup 0)) / 2 ^ 12 = origQ 12 + s
    · rw [ite_eq_left hdiv]
      let rem := MicroGrid.bin0 (aval (tup 0)) % 2 ^ 12
      rw [Finset.sum_eq_single_of_mem rem (mem_range.mpr (Nat.mod_lt _ (by decide)))]
      · rw [ite_eq_left (by dsimp [rem]; omega)]
      · intro t ht hne; rw [ite_eq_right (by
          intro heq; apply hne
          have := congrArg (· % 2 ^ 12) heq
          rw [mul_comm (origQ 12 + s), Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ht)] at this
          exact this.symm)]
    · rw [ite_eq_right hdiv]; exact Finset.sum_eq_zero fun t ht => ite_eq_right (by
        intro heq; apply hdiv
        rw [heq, mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (mem_range.mp ht), add_zero])
  have hrow_eq : ∀ r (hr : r < 234),
      let sm1 := repW 4 NROW 1; let em1 := mkExpandMasks 20 4 15 1
      let sm2 := repW 8 NROW 3; let em2 := mkExpandMasks 20 8 15 1
      let sm4 := repW 16 NROW 15; let em4 := mkExpandMasks 20 16 15 1
      let fms := mkFoldMasks 20 15 12
      let getC (c : ℕ) : ℕ :=
        let rw_ := (rows9.getD r []).getD (c / 4) 0
        if r < 196 then unpackClassRow 1 20 15 (c % 4) sm1 em1 rw_
        else if r < 219 then unpackClassRow 2 20 15 (c % 4) sm2 em2 rw_
        else unpackClassRow 4 20 15 (c % 4) sm4 em4 rw_
      foldRowWithMasks 20 fms (getC 0 + getC 1 + getC 2 + getC 3 + getC 4 + getC 5) =
        word (2 ^ 20) 8 (fun j => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + (r * 8 + j))) ∧
      ∀ j < 8, countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + (r * 8 + j)) < 2 ^ 20 := by
    intro r hr sm1 em1 sm2 em2 sm4 em4 fms getC
    have hrmv := hrows r hr
    have hget_c : ∀ c < 6,
        getC c = word (2 ^ 20) (2 ^ 15) (fun i =>
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c)) ∧
        ∀ i < 2 ^ 15, cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c) < 16 := by
      intro c hc
      obtain ⟨hrw, hlt⟩ := hrmv.2 (c / 4) (by show c / 4 < (6 + 3) / 4; omega)
      dsimp only at hrw hlt
      have hb_le : 2 ^ rowBits r ≤ 16 := by unfold rowBits; split_ifs <;> decide
      have hlt' : ∀ i < 2 ^ 15,
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c) < 16 := fun i hi => by
        clear sm1 em1 sm2 em2 sm4 em4 fms getC hrw hrmv
        obtain ⟨h40, h41, h42, h43⟩ := hlt i (by simpa [rowLenQ, spec9, NROW] using hi)
        simp only [spec9, pow_zero, mul_one, range_one, sum_singleton, add_zero] at h40 h41 h42 h43
        interval_cases c
        · exact h40.trans_le hb_le
        · exact h41.trans_le hb_le
        · exact h42.trans_le hb_le
        · exact h43.trans_le hb_le
        · exact h40.trans_le hb_le
        · exact h41.trans_le hb_le
      refine ⟨?_, hlt'⟩
      have hrw' : (rows9.getD r []).getD (c / 4) 0 = word (2 ^ (4 * rowBits r)) (2 ^ 15)
          (pack4Fn (rowBits r)
            (fun j => ∑ t ∈ range (2 ^ spec9.shMin), cntW9 spec9.q (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t)))
              (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t))) (if 4 * (c / 4) < spec9.phi then elemIdx spec9 (4 * (c / 4)) else 1))
            (fun j => ∑ t ∈ range (2 ^ spec9.shMin), cntW9 spec9.q (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t)))
              (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t))) (if 4 * (c / 4) + 1 < spec9.phi then elemIdx spec9 (4 * (c / 4) + 1) else 1))
            (fun j => ∑ t ∈ range (2 ^ spec9.shMin), cntW9 spec9.q (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t)))
              (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t))) (if 4 * (c / 4) + 2 < spec9.phi then elemIdx spec9 (4 * (c / 4) + 2) else 1))
            (fun j => ∑ t ∈ range (2 ^ spec9.shMin), cntW9 spec9.q (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t)))
              (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ spec9.shMin + t))) (if 4 * (c / 4) + 3 < spec9.phi then elemIdx spec9 (4 * (c / 4) + 3) else 1))) := by
        simpa only [show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hrw
      have hsel_eq : ∀ i,
          (if c % 4 = 0 then cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i))
              (if 4 * (c / 4) < 6 then elemIdx spec9 (4 * (c / 4)) else 1)
           else if c % 4 = 1 then cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i))
              (if 4 * (c / 4) + 1 < 6 then elemIdx spec9 (4 * (c / 4) + 1) else 1)
           else if c % 4 = 2 then cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i))
              (if 4 * (c / 4) + 2 < 6 then elemIdx spec9 (4 * (c / 4) + 2) else 1)
           else cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i))
              (if 4 * (c / 4) + 3 < 6 then elemIdx spec9 (4 * (c / 4) + 3) else 1)) =
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c) := fun i => by
        clear sm1 em1 sm2 em2 sm4 em4 fms getC hrw hrw' hlt hlt' hrmv hb_le
        interval_cases c <;> simp
      dsimp only [getC]
      by_cases h1 : r < 196
      · have hrb : rowBits r = 1 := by simp [rowBits, h1]
        rw [ite_eq_left h1, hrw', hrb]
        exact (unpackClassRow_spec (b := 1) (w := 20) (d := 15) (t := c % 4) (by decide) (by decide)
          (Nat.mod_lt c (by decide)) (fun i hi => by
            simpa only [hrb, show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hlt i (by simpa only [show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hi))).trans
          (word_congr fun i _ => by
            simp only [show spec9.q = 9 from rfl, show spec9.phi = 6 from rfl, show spec9.shMin = 0 from rfl,
              pow_zero, mul_one, range_one, sum_singleton, add_zero]
            exact hsel_eq i)
      · rw [ite_eq_right h1]
        by_cases h2 : r < 219
        · have hrb : rowBits r = 2 := by simp [rowBits, h1, h2]
          rw [ite_eq_left h2, hrw', hrb]
          exact (unpackClassRow_spec (b := 2) (w := 20) (d := 15) (t := c % 4) (by decide) (by decide)
            (Nat.mod_lt c (by decide)) (fun i hi => by
              simpa only [hrb, show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hlt i (by simpa only [show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hi))).trans
            (word_congr fun i _ => by
            simp only [show spec9.q = 9 from rfl, show spec9.phi = 6 from rfl, show spec9.shMin = 0 from rfl,
              pow_zero, mul_one, range_one, sum_singleton, add_zero]
            exact hsel_eq i)
        · have hrb : rowBits r = 4 := by simp [rowBits, h1, h2]
          rw [ite_eq_right h2, hrw', hrb]
          exact (unpackClassRow_spec (b := 4) (w := 20) (d := 15) (t := c % 4) (by decide) (by decide)
            (Nat.mod_lt c (by decide)) (fun i hi => by
              simpa only [hrb, show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hlt i (by simpa only [show rowLenQ spec9.shMin = 2 ^ 15 by decide] using hi))).trans
            (word_congr fun i _ => by
            simp only [show spec9.q = 9 from rfl, show spec9.phi = 6 from rfl, show spec9.shMin = 0 from rfl,
              pow_zero, mul_one, range_one, sum_singleton, add_zero]
            exact hsel_eq i)
    have hsum6 : getC 0 + getC 1 + getC 2 + getC 3 + getC 4 + getC 5 =
        word (2 ^ 20) (2 ^ 15) (fun i => ∑ c ∈ range 6,
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c)) := by
      rw [(hget_c 0 (by decide)).1, (hget_c 1 (by decide)).1, (hget_c 2 (by decide)).1,
          (hget_c 3 (by decide)).1, (hget_c 4 (by decide)).1, (hget_c 5 (by decide)).1]
      simp only [word_add]; exact word_congr fun i _ => by simp [Finset.sum_range_succ]
    have hfold_bd : ∀ j < 2 ^ (15 - 12),
        (∑ t ∈ range (2 ^ 12), ∑ c ∈ range 6,
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ 12 + t)))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ 12 + t))) (elemIdx spec9 c)) < 2 ^ 20 := by
      intro j hj
      calc _ ≤ ∑ _t ∈ range (2 ^ 12), (6 * 16) := Finset.sum_le_sum fun t ht => by
            have hidx : j * 2 ^ 12 + t < 2 ^ 15 := by have := mem_range.mp ht; omega
            calc _ ≤ ∑ _c ∈ range 6, 16 := Finset.sum_le_sum fun c hc => ((hget_c c (mem_range.mp hc)).2 _ hidx).le
              _ = 6 * 16 := by simp
        _ = 2 ^ 12 * (6 * 16) := by simp
        _ < 2 ^ 20 := by decide
    have hval : ∀ j < 8,
        (∑ t ∈ range (2 ^ 12), ∑ c ∈ range 6,
          cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ 12 + t)))
            (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ 12 + t))) (elemIdx spec9 c)) =
        countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + (r * 8 + j)) := by
      clear sm1 em1 sm2 em2 sm4 em4 fms getC hsum6 hfold_bd hget_c hrmv
      intro j hj; rw [← hsum12 (r * 8 + j) (by omega)]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
      rw [show baseOrigin + r * NROW + (j * 2 ^ 12 + t) = baseOrigin + ((r * 8 + j) * 2 ^ 12 + t) by
        unfold NROW; ring]
    refine ⟨?_, fun j hj => by rw [← hval j hj]; exact hfold_bd j hj⟩
    have hf := foldRowWithMasks_spec (w := 20) (by decide) 12 15 (by decide)
      (fun i => ∑ c ∈ range 6, cntW9 9 (MicroGrid.left0 (baseOrigin + r * NROW + i))
        (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (elemIdx spec9 c)) hfold_bd
    rw [hsum6]
    exact hf.trans (word_congr fun j hj => hval j hj)
  unfold buildU1Coarse12 expand1872
  have hgo : ∀ (base : ℕ) (ys : List (List ℕ)), base + ys.length = 234 →
      (∀ i (hi : i < ys.length), ys[i] = rows9.getD (base + i) []) →
      let out := mapU1Rows12 (repW 4 NROW 1) (repW 8 NROW 3) (repW 16 NROW 15)
        (mkExpandMasks 20 4 15 1) (mkExpandMasks 20 8 15 1) (mkExpandMasks 20 16 15 1)
        (mkFoldMasks 20 15 12) base ys
      ∃ hl : out.length = ys.length, ∀ i (hi : i < ys.length),
        out[i]'(hl.symm ▸ hi) = word (2 ^ 20) 8 (fun j => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + ((base + i) * 8 + j))) := by
    intro base ys; induction ys generalizing base with
    | nil => intro _ _; exact ⟨by simp [mapU1Rows12], fun i hi => by simp at hi⟩
    | cons y rest ih =>
      intro hl hg
      obtain ⟨hrecl, hrecg⟩ := ih (base + 1) (by simp at hl; omega) (fun i hi => by
        have h := hg (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        rwa [show base + 1 + i = base + (i + 1) by omega])
      refine ⟨by simp [mapU1Rows12, hrecl], fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [mapU1Rows12, List.getElem_cons_zero, add_zero]
        have hy0 := hg 0 (by simp); simp only [List.getElem_cons_zero, add_zero] at hy0
        rw [hy0]; exact (hrow_eq base (by simp at hl; omega)).1
      | succ i =>
        simp only [mapU1Rows12, List.getElem_cons_succ]
        have h := hrecg i (by simp at hi; omega)
        rwa [show base + 1 + i = base + (i + 1) by omega] at h
  obtain ⟨hg0l, hg0g⟩ := hgo 0 rows9 (by omega) (fun i hi => by
    simp only [zero_add, List.getD_eq_getElem _ _ hi])
  have hcat := catTree_spec 20 8
    (mapU1Rows12 (repW 4 NROW 1) (repW 8 NROW 3) (repW 16 NROW 15)
      (mkExpandMasks 20 4 15 1) (mkExpandMasks 20 8 15 1) (mkExpandMasks 20 16 15 1)
      (mkFoldMasks 20 15 12) 0 rows9)
    (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s))
    (fun r hr => by simpa only [zero_add] using hg0g r (hg0l ▸ hr))
  change expandWithMasks 184 20 11 (mkExpandMasks 184 20 11 1)
    (catTree (20 * 8) (mapU1Rows12 (repW 4 NROW 1) (repW 8 NROW 3) (repW 16 NROW 15)
      (mkExpandMasks 20 4 15 1) (mkExpandMasks 20 8 15 1) (mkExpandMasks 20 16 15 1)
      (mkFoldMasks 20 15 12) 0 rows9)).2 = _
  rw [hcat.2, hg0l, hlen]
  let fp := fun s => if s < 234 * 8 then countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s) else 0
  have hpad : ∀ w, word (2 ^ w) (234 * 8) (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s)) =
      word (2 ^ w) (2 ^ 11) fp := fun w => by
    rw [word_split (2 ^ w) (2 ^ 11) (234 * 8) (by decide) fp]
    have hz : word (2 ^ w) (2 ^ 11 - 234 * 8) (fun j => fp (234 * 8 + j)) = 0 := by
      unfold word; exact Finset.sum_eq_zero fun j _ => by simp [fp]
    rw [hz, mul_zero, add_zero]; exact word_congr fun s hs => by simp [fp, hs]
  rw [hpad 20, expandWithMasks_eq]
  change expandN 184 20 11 (word (2 ^ 20) (2 ^ 11) fp) = _
  rw [expandN_word (S := 184) (w := 20) (d := 11) (by decide) (by decide) fp (fun s _ => by
        dsimp [fp]; split_ifs with hs
        · have := (hrow_eq (s / 8) (by omega)).2 (s % 8) (Nat.mod_lt _ (by decide))
          rwa [show s / 8 * 8 + s % 8 = s by omega] at this
        · decide),
      ← hpad 184]
  have hlen12 : lenK 12 1 = 234 * 8 := by decide
  rw [hlen12]; exact word_congr fun s _ => by simp


end
end UBound
end EvenEightA524

namespace EvenEightA524
namespace UBound
open Finset PackedWord HistSieve RowSieve
noncomputable section
theorem checkAllU_sound {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    (hrun : checkAllU rows9 = true) :
    ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k := by
  unfold checkAllU at hrun
  simp only [Bool.and_eq_true] at hrun
  obtain ⟨⟨⟨⟨hc12, hc3⟩, hc2⟩, hc1⟩, hc0⟩ := hrun
  -- Level 12: U_k(12, s) < 2^32 for all k = 1..7 and all i <= jhiQ 12
  have hb12_all : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i ≤ jhiQ 12,
      countQ 1 BCUT (MicroGrid.binQ 12) k 0 i < 2 ^ 32 := by
    have hu1 := buildU1Coarse12_eq hmono hlen hrows
    have hms : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 ≤ 7 →
        truncW 184 (lenK 12 (k1 + k2))
          (word (2 ^ 184) (lenK 12 k1) (fun s => countQ 1 BCUT (MicroGrid.binQ 12) k1 0 (k1 * origQ 12 + s)) *
           word (2 ^ 184) (lenK 12 k2) (fun s => countQ 1 BCUT (MicroGrid.binQ 12) k2 0 (k2 * origQ 12 + s))) =
        word (2 ^ 184) (lenK 12 (k1 + k2))
          (fun s => countQ 1 BCUT (MicroGrid.binQ 12) (k1 + k2) 0 ((k1 + k2) * origQ 12 + s)) := by
      intro k1 k2 h1 h2 h12
      rw [truncW_mul_eq (fun s hs => by
        rw [← countQ1_conv (by decide) h1 h2 hs]; exact countQ_trivial_lt184 h12)]
      exact word_congr fun s hs => (countQ1_conv (by decide) h1 h2 hs).symm
    let f12 := fun k s => countQ 1 BCUT (MicroGrid.binQ 12) k 0 (k * origQ 12 + s)
    unfold checkCoarse12 at hc12
    set u1 := buildU1Coarse12 rows9
    have e1 : u1 = word (2 ^ 184) (lenK 12 1) (f12 1) := hu1
    set u2 := truncW 184 (lenK 12 2) (u1 * u1)
    have e2 : u2 = word (2 ^ 184) (lenK 12 2) (f12 2) := by
      dsimp only [u2]; rw [e1]; exact hms 1 1 (by decide) (by decide) (by decide)
    set u3 := truncW 184 (lenK 12 3) (u2 * u1)
    have e3 : u3 = word (2 ^ 184) (lenK 12 3) (f12 3) := by
      dsimp only [u3]; rw [e2, e1]; exact hms 2 1 (by decide) (by decide) (by decide)
    set u4 := truncW 184 (lenK 12 4) (u2 * u2)
    have e4 : u4 = word (2 ^ 184) (lenK 12 4) (f12 4) := by
      dsimp only [u4]; rw [e2]; exact hms 2 2 (by decide) (by decide) (by decide)
    set u5 := truncW 184 (lenK 12 5) (u4 * u1)
    have e5 : u5 = word (2 ^ 184) (lenK 12 5) (f12 5) := by
      dsimp only [u5]; rw [e4, e1]; exact hms 4 1 (by decide) (by decide) (by decide)
    set u6 := truncW 184 (lenK 12 6) (u4 * u2)
    have e6 : u6 = word (2 ^ 184) (lenK 12 6) (f12 6) := by
      dsimp only [u6]; rw [e4, e2]; exact hms 4 2 (by decide) (by decide) (by decide)
    set u7 := truncW 184 (lenK 12 7) (u4 * u3)
    have e7 : u7 = word (2 ^ 184) (lenK 12 7) (f12 7) := by
      dsimp only [u7]; rw [e4, e3]; exact hms 4 3 (by decide) (by decide) (by decide)
    have hpack : ∀ {a1 a2 a3 a4 a5 a6 a7 : ℕ},
        (checkLanesLt 184 (lenK 12 1) 32 a1 &&
         checkLanesLt 184 (lenK 12 2) 32 a2 &&
         checkLanesLt 184 (lenK 12 3) 32 a3 &&
         checkLanesLt 184 (lenK 12 4) 32 a4 &&
         checkLanesLt 184 (lenK 12 5) 32 a5 &&
         checkLanesLt 184 (lenK 12 6) 32 a6 &&
         checkLanesLt 184 (lenK 12 7) 32 a7) = true →
        a1 = word (2 ^ 184) (lenK 12 1) (f12 1) →
        a2 = word (2 ^ 184) (lenK 12 2) (f12 2) →
        a3 = word (2 ^ 184) (lenK 12 3) (f12 3) →
        a4 = word (2 ^ 184) (lenK 12 4) (f12 4) →
        a5 = word (2 ^ 184) (lenK 12 5) (f12 5) →
        a6 = word (2 ^ 184) (lenK 12 6) (f12 6) →
        a7 = word (2 ^ 184) (lenK 12 7) (f12 7) →
        (∀ s < lenK 12 1, f12 1 s < 2 ^ 32) ∧ (∀ s < lenK 12 2, f12 2 s < 2 ^ 32) ∧
        (∀ s < lenK 12 3, f12 3 s < 2 ^ 32) ∧ (∀ s < lenK 12 4, f12 4 s < 2 ^ 32) ∧
        (∀ s < lenK 12 5, f12 5 s < 2 ^ 32) ∧ (∀ s < lenK 12 6, f12 6 s < 2 ^ 32) ∧
        (∀ s < lenK 12 7, f12 7 s < 2 ^ 32) := by
      intro a1 a2 a3 a4 a5 a6 a7 h q1 q2 q3 q4 q5 q6 q7
      clear u1 u2 u3 u4 u5 u6 u7 e1 e2 e3 e4 e5 e6 e7 hc12 hu1 hms hc3 hc2 hc1 hc0 hrows hmono
      rw [q1, q2, q3, q4, q5, q6, q7] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := h
      exact ⟨checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b1,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b2,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b3,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b4,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b5,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b6,
             checkLanesLt_sound (fun _ _ => countQ_trivial_lt184 (by decide)) b7⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpack hc12 e1 e2 e3 e4 e5 e6 e7
    intro k hk1 hk7 i hi
    by_cases hlow : i < k * origQ 12
    · rw [countQ_zero_below_orig hlow]; decide
    · have his : i = k * origQ 12 + (i - k * origQ 12) := by omega
      rw [his]
      interval_cases k
      · by_cases h1lt : i - 1 * origQ 12 < lenK 12 1
        · exact h1 _ h1lt
        · have hz : countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (1 * origQ 12 + (i - 1 * origQ 12)) = 0 := by
            unfold countQ; exact Finset.sum_eq_zero fun t _ => ite_eq_right (by
              rintro ⟨he, _⟩; simp only [tindex, Fin.sum_univ_one] at he
              have := MicroGrid.bin0_le_last0 (aval_le (t 0))
              unfold MicroGrid.binQ at he; rw [Nat.shiftRight_eq_div_pow] at he
              have : origQ 12 + lenK 12 1 = 2303 := by decide
              have : MicroGrid.last0 / 2 ^ 12 = 2300 := by decide
              omega)
          rw [hz]; decide
      · exact h2 _ (by unfold lenK at *; simp only [show ¬(2 = 1) by decide, ↓reduceIte] at *; omega)
      · exact h3 _ (by unfold lenK at *; simp only [show ¬(3 = 1) by decide, ↓reduceIte] at *; omega)
      · exact h4 _ (by unfold lenK at *; simp only [show ¬(4 = 1) by decide, ↓reduceIte] at *; omega)
      · exact h5 _ (by unfold lenK at *; simp only [show ¬(5 = 1) by decide, ↓reduceIte] at *; omega)
      · exact h6 _ (by unfold lenK at *; simp only [show ¬(6 = 1) by decide, ↓reduceIte] at *; omega)
      · exact h7 _ (by unfold lenK at *; simp only [show ¬(7 = 1) by decide, ↓reduceIte] at *; omega)
  -- Helper lifting s < lenK sh k bound to all i <= jhiQ sh
  have liftAll : ∀ sh k B, sh ≤ 3 → 1 ≤ k → k ≤ 7 → 0 < B →
      (∀ s < lenK sh k, countQ 1 BCUT (MicroGrid.binQ sh) k 0 (k * origQ sh + s) < B) →
      ∀ i ≤ jhiQ sh, countQ 1 BCUT (MicroGrid.binQ sh) k 0 i < B := by
    intro sh k B hsh hk1 hk7 hBp hs i hi
    by_cases hlow : i < k * origQ sh
    · rw [countQ_zero_below_orig hlow]; exact hBp
    · rw [show i = k * origQ sh + (i - k * origQ sh) by omega]
      by_cases hk1e : k = 1
      · subst hk1e; by_cases h1lt : i - 1 * origQ sh < lenK sh 1
        · exact hs _ h1lt
        · have hz : countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (1 * origQ sh + (i - 1 * origQ sh)) = 0 := by
            unfold countQ; exact Finset.sum_eq_zero fun t _ => ite_eq_right (by
              rintro ⟨he, _⟩; simp only [tindex, Fin.sum_univ_one] at he
              have hle := MicroGrid.bin0_le_last0 (aval_le (t 0))
              unfold MicroGrid.binQ at he; rw [Nat.shiftRight_eq_div_pow] at he
              have hfit : MicroGrid.last0 / 2 ^ sh < origQ sh + lenK sh 1 := by
                clear hb12_all hc12 hc3 hc2 hc1 hc0 hs hrows hmono
                interval_cases sh <;> decide
              have hdiv_le : MicroGrid.bin0 (aval (t 0)) / 2 ^ sh ≤ MicroGrid.last0 / 2 ^ sh :=
                Nat.div_le_div_right hle
              omega)
          rw [hz]; exact hBp
      · exact hs _ (by unfold lenK; rw [ite_eq_right hk1e]; omega)
  have hle_jhi : ∀ sh k s, sh ≤ 3 → 1 ≤ k → k ≤ 7 → s < lenK sh k → k * origQ sh + s ≤ jhiQ sh := by
    intro sh k s hsh hk1 hk7 hs
    by_cases hk1e : k = 1
    · subst hk1e
      have hfit : origQ sh + lenK sh 1 ≤ jhiQ sh := by
        clear hb12_all hc12 hc3 hc2 hc1 hc0 hrows hmono liftAll
        interval_cases sh <;> decide
      omega
    · have hk_le : k * origQ sh ≤ jhiQ sh := by
        have h7 : 7 * origQ sh ≤ jhiQ sh := by
          clear hb12_all hc12 hc3 hc2 hc1 hc0 hrows hmono liftAll
          interval_cases sh <;> decide
        exact (Nat.mul_le_mul_right _ hk7).trans h7
      unfold lenK at hs; rw [ite_eq_right hk1e] at hs; omega
  have hb3 := checkShiftU_sound hmono hlen hrows (sh := 3) (w := 35) (kMax := 7)
    (by decide) (by decide) (Or.inr rfl)
    (fun k hk1 hk7 s hs => (countQ_coarse_le (by decide : 3 ≤ 12) hk1
      (hle_jhi 3 k s (by decide) hk1 hk7 hs) (hb12_all k hk1 hk7)).trans_le (by
      calc k * 2 ^ 32 ≤ 7 * 2 ^ 32 := Nat.mul_le_mul_right _ hk7
        _ ≤ 2 ^ 35 := by decide)) hc3
  have hb2 := checkShiftU_sound hmono hlen hrows (sh := 2) (w := 23) (kMax := 7)
    (by decide) (by decide) (Or.inr rfl)
    (fun k hk1 hk7 s hs => (countQ_coarse_le (by decide : 2 ≤ 3) hk1
      (hle_jhi 2 k s (by decide) hk1 hk7 hs)
      (liftAll 3 k (2 ^ ub 3 k) (by decide) hk1 hk7 (Nat.two_pow_pos _) (hb3 k hk1 hk7))).trans_le (by
        interval_cases k <;> decide)) hc2
  have hb1 := checkShiftU_sound hmono hlen hrows (sh := 1) (w := 22) (kMax := 7)
    (by decide) (by decide) (Or.inr rfl)
    (fun k hk1 hk7 s hs => (countQ_coarse_le (by decide : 1 ≤ 2) hk1
      (hle_jhi 1 k s (by decide) hk1 hk7 hs)
      (liftAll 2 k (2 ^ ub 2 k) (by decide) hk1 hk7 (Nat.two_pow_pos _) (hb2 k hk1 hk7))).trans_le (by
        interval_cases k <;> decide)) hc1
  have hb0 := checkShiftU_sound hmono hlen hrows (sh := 0) (w := 21) (kMax := 4)
    (by decide) (by decide) (Or.inl rfl)
    (fun k hk1 hk4 s hs => (countQ_coarse_le (by decide : 0 ≤ 1) hk1
      (hle_jhi 0 k s (by decide) hk1 (by omega) hs)
      (liftAll 1 k (2 ^ ub 1 k) (by decide) hk1 (by omega) (Nat.two_pow_pos _) (hb1 k hk1 (by omega)))).trans_le (by
        interval_cases k <;> decide)) hc0
  intro q a sh k hsh hk1 hkmax s hs
  refine lt_of_le_of_lt (countQ_le_one q sh k a (k * origQ sh + s)) ?_
  interval_cases sh
  · exact hb0 k hk1 (by simpa using hkmax) s hs
  · exact hb1 k hk1 (by simpa using hkmax) s hs
  · exact hb2 k hk1 (by simpa using hkmax) s hs
  · exact hb3 k hk1 (by simpa using hkmax) s hs

end
end UBound
end EvenEightA524

namespace EvenEightA524
namespace FastUnpack
open Finset PackedWord HistSieve RowSieve UBound
noncomputable section
theorem word_pad_zeros_fu (B n M : ℕ) (h : n ≤ M) (f : ℕ → ℕ) :
    word B n f = word B M (fun i => if i < n then f i else 0) := by
  rw [word_split B M n h]
  have hz : word B (M - n) (fun j => if n + j < n then f (n + j) else 0) = 0 := by
    unfold word; exact Finset.sum_eq_zero fun j _ => by simp
  rw [hz, mul_zero, add_zero]
  exact word_congr fun i hi => by simp [hi]

theorem word_cat3 (w a b c : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) a f + (word (2 ^ w) b (fun i => f (a + i)) <<< (w * a)) +
      (word (2 ^ w) c (fun i => f (a + b + i)) <<< (w * (a + b))) =
      word (2 ^ w) (a + b + c) f := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul, pow_mul,
      mul_comm (word (2 ^ w) b _), mul_comm (word (2 ^ w) c _)]
  symm
  rw [word_split (2 ^ w) (a + b + c) (a + b) (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      word_split (2 ^ w) (a + b) a (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem word_pair_group (w M : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) (2 * M) f =
      word (2 ^ (2 * w)) M (fun j => f (2 * j) + 2 ^ w * f (2 * j + 1)) := by
  induction M with
  | zero => simp [word]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 2 by ring, word_split (2 ^ w) (2 * M + 2) (2 * M) (by omega),
        ih, Nat.add_sub_cancel_left]
    rw [word_split (2 ^ (2 * w)) (M + 1) M (by omega), Nat.add_sub_cancel_left]
    refine congrArg (_ + ·) ?_
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, add_zero, ← pow_mul]
    rw [show w * (2 * M) = 2 * w * M by ring]; ring

theorem expandFast_aux {S w : ℕ} (hw : 0 < w) (hS : w ≤ S) :
    ∀ d G (f : ℕ → ℕ), (∀ i < G * 2 ^ d, f i < 2 ^ w) →
      expandFast S w d (mkExpandMasks S w d G)
        (word (2 ^ (S * 2 ^ d)) G (fun g => word (2 ^ w) (2 ^ d) (fun i => f (g * 2 ^ d + i)))) =
      word (2 ^ S) (G * 2 ^ d) f := by
  intro d; induction d with
  | zero =>
    intro G f _
    simp only [mkExpandMasks, expandFast, pow_zero, mul_one]
    exact word_congr fun g _ => by simp [word]
  | succ d ih =>
    intro G f hf
    unfold mkExpandMasks expandFast
    set h := 2 ^ d
    have hh_pos : 0 < h := Nat.two_pow_pos d
    have hpow : 2 ^ (d + 1) = 2 * h := by rw [pow_succ']
    have hS2 : S * 2 ^ (d + 1) = 2 * S * h := by rw [hpow]; ring
    have h1sh : (1 : ℕ) <<< d = h := Nat.one_shiftLeft d
    have h1m : (1 : ℕ) <<< (w * h) = 2 ^ (w * h) := Nat.one_shiftLeft _
    dsimp only; rw [h1sh, h1m, hS2]
    let loF := fun g => word (2 ^ w) h (fun i => f (g * (2 * h) + i))
    let hiF := fun g => word (2 ^ w) h (fun i => f (g * (2 * h) + h + i))
    have hlo_lt : ∀ g < G, loF g < 2 ^ (w * h) := fun g hg => by
      rw [pow_mul]; exact word_bound (2 ^ w) h _ (Nat.two_pow_pos w) (fun i hi =>
        hf _ (by rw [hpow]; nlinarith))
    have hhi_lt : ∀ g < G, hiF g < 2 ^ (w * h) := fun g hg => by
      rw [pow_mul]; exact word_bound (2 ^ w) h _ (Nat.two_pow_pos w) (fun i hi =>
        hf _ (by rw [hpow]; nlinarith))
    have hgrp_eq : ∀ g < G, word (2 ^ w) (2 ^ (d + 1)) (fun i => f (g * 2 ^ (d + 1) + i)) =
        loF g + 2 ^ (w * h) * hiF g := fun g _ => by
      rw [hpow, word_split (2 ^ w) (2 * h) h (by omega), show 2 * h - h = h by omega, pow_mul]
      refine congrArg₂ (· + ·) rfl (congrArg _ (word_congr fun i _ => congrArg f (by ring)))
    have hgrp_lt : ∀ g < G, loF g + 2 ^ (w * h) * hiF g < 2 ^ (2 * S * h) := fun g hg => by
      have h1 := hlo_lt g hg; have h2 := hhi_lt g hg
      have h2w : 2 ^ (w * h) * 2 ^ (w * h) = 2 ^ (2 * w * h) := by rw [← pow_add]; congr 1; ring
      have hle : 2 ^ (2 * w * h) ≤ 2 ^ (2 * S * h) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      nlinarith
    have hx_eq : word (2 ^ (2 * S * h)) G (fun g => word (2 ^ w) (2 ^ (d + 1)) (fun i => f (g * 2 ^ (d + 1) + i))) =
        word (2 ^ (2 * S * h)) G (fun g => loF g + 2 ^ (w * h) * hiF g) := word_congr hgrp_eq
    have hm_lt : 2 ^ (w * h) - 1 < 2 ^ (2 * S * h) := by
      have : 2 ^ (w * h) ≤ 2 ^ (2 * S * h) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have := Nat.two_pow_pos (w * h); omega
    have hmask : repW (2 * S * h) G (2 ^ (w * h) - 1) = word (2 ^ (2 * S * h)) G (fun _ => 2 ^ (w * h) - 1) :=
      repW_eq (2 * S * h) G _ (by nlinarith)
    have hlo_w : word (2 ^ (2 * S * h)) G (fun g => loF g + 2 ^ (w * h) * hiF g) &&&
        repW (2 * S * h) G (2 ^ (w * h) - 1) = word (2 ^ (2 * S * h)) G loF := by
      rw [hmask, word_and _ _ hgrp_lt (fun _ _ => hm_lt)]
      exact word_congr fun g hg => by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlo_lt g hg)]
    have hsub_w : word (2 ^ (2 * S * h)) G (fun g => loF g + 2 ^ (w * h) * hiF g) -
        word (2 ^ (2 * S * h)) G loF = word (2 ^ (2 * S * h)) G (fun g => 2 ^ (w * h) * hiF g) := by
      rw [word_sub _ _ _ _ (fun g _ => Nat.le_add_right ..)]
      exact word_congr fun g _ => Nat.add_sub_cancel_left ..
    have hsh_w : word (2 ^ (2 * S * h)) G (fun g => 2 ^ (w * h) * hiF g) <<< ((S - w) * h) =
        word (2 ^ (2 * S * h)) G (fun g => 2 ^ (S * h) * hiF g) := by
      rw [Nat.shiftLeft_eq, word_scale]
      refine word_congr fun g _ => ?_
      rw [mul_right_comm, ← pow_add, ← add_mul, Nat.add_sub_of_le hS]
    have hstep : word (2 ^ (2 * S * h)) G loF +
        (word (2 ^ (2 * S * h)) G (fun g => 2 ^ (w * h) * hiF g) <<< ((S - w) * h)) =
        word (2 ^ (S * h)) (2 * G) (fun g' => word (2 ^ w) h (fun i => f (g' * h + i))) := by
      rw [hsh_w, word_add, show 2 * S * h = 2 * (S * h) by ring, word_pair_group (S * h) G]
      refine word_congr fun g _ => ?_
      refine congrArg₂ (· + ·) (word_congr fun i _ => congrArg f (by ring))
        (congrArg _ (word_congr fun i _ => congrArg f (by ring)))
    rw [hx_eq, hlo_w, hsub_w, hstep]
    have hres := ih (2 * G) f (fun i hi => hf i (by rw [hpow]; nlinarith))
    rwa [show 2 * G * h = G * 2 ^ (d + 1) by rw [hpow]; ring] at hres

theorem expandFast_word {S w d : ℕ} (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    expandFast S w d (mkExpandMasks S w d 1) (word (2 ^ w) (2 ^ d) f) = word (2 ^ S) (2 ^ d) f := by
  have h := expandFast_aux (S := S) (w := w) hw hS d 1 f (by simpa using hf)
  have h1 : word (2 ^ (S * 2 ^ d)) 1 (fun g => word (2 ^ w) (2 ^ d) (fun i => f (g * 2 ^ d + i))) =
      word (2 ^ w) (2 ^ d) f := by
    simp only [word, range_one, sum_singleton, pow_zero, mul_one, zero_mul, zero_add]
  rwa [h1, one_mul] at h

theorem foldInPlace_word : ∀ (k S0 M : ℕ) (f : ℕ → ℕ), 0 < S0 →
    (∀ i < M * 2 ^ k, f i < 2 ^ S0) →
    foldInPlace S0 (M * 2 ^ k) k (word (2 ^ S0) (M * 2 ^ k) f) =
      word (2 ^ (S0 * 2 ^ k)) M (fun j => ∑ u ∈ range (2 ^ k), f (j * 2 ^ k + u)) := by
  intro k; induction k with
  | zero =>
    intro S0 M f _ _
    simp only [foldInPlace, pow_zero, mul_one, range_one, sum_singleton, add_zero]
  | succ k ih =>
    intro S0 M f hS0 hf
    unfold foldInPlace
    have hlen : M * 2 ^ (k + 1) = 2 * (M * 2 ^ k) := by rw [pow_succ']; ring
    have hhalf : M * 2 ^ (k + 1) / 2 = M * 2 ^ k := by rw [hlen]; exact Nat.mul_div_right _ (by decide)
    have h1m : (1 : ℕ) <<< S0 = 2 ^ S0 := Nat.one_shiftLeft S0
    dsimp only; rw [hhalf, h1m, hlen, word_pair_group S0 (M * 2 ^ k) f]
    have hp_lt : ∀ j < M * 2 ^ k, f (2 * j) + 2 ^ S0 * f (2 * j + 1) < 2 ^ (2 * S0) := fun j hj => by
      have h0 := hf (2 * j) (by rw [hlen]; omega)
      have h1 := hf (2 * j + 1) (by rw [hlen]; omega)
      rw [show 2 * S0 = S0 + S0 by ring, pow_add]; nlinarith
    have hm_lt : 2 ^ S0 - 1 < 2 ^ (2 * S0) := by
      have : 2 ^ S0 ≤ 2 ^ (2 * S0) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos S0; omega
    have hmk : repW (2 * S0) (M * 2 ^ k) (2 ^ S0 - 1) =
        word (2 ^ (2 * S0)) (M * 2 ^ k) (fun _ => 2 ^ S0 - 1) :=
      repW_eq (2 * S0) (M * 2 ^ k) _ (by omega)
    have hev : word (2 ^ (2 * S0)) (M * 2 ^ k) (fun j => f (2 * j) + 2 ^ S0 * f (2 * j + 1)) &&&
        repW (2 * S0) (M * 2 ^ k) (2 ^ S0 - 1) =
        word (2 ^ (2 * S0)) (M * 2 ^ k) (fun j => f (2 * j)) := by
      rw [hmk, word_and _ _ hp_lt (fun _ _ => hm_lt)]
      exact word_congr fun j hj => by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hf (2 * j) (by rw [hlen]; omega))]
    have hod : (word (2 ^ (2 * S0)) (M * 2 ^ k) (fun j => f (2 * j) + 2 ^ S0 * f (2 * j + 1)) >>> S0) &&&
        repW (2 * S0) (M * 2 ^ k) (2 ^ S0 - 1) =
        word (2 ^ (2 * S0)) (M * 2 ^ k) (fun j => f (2 * j + 1)) := by
      rw [hmk, word_shift_mask (w := 2 * S0) (s := S0) (k := S0) _ hp_lt (by omega)]
      exact word_congr fun j hj => by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos S0),
            Nat.div_eq_of_lt (hf (2 * j) (by rw [hlen]; omega)), zero_add,
            Nat.mod_eq_of_lt (hf (2 * j + 1) (by rw [hlen]; omega))]
    rw [hev, hod, word_add]
    have hsum_lt : ∀ j < M * 2 ^ k, f (2 * j) + f (2 * j + 1) < 2 ^ (2 * S0) := fun j hj => by
      have h0 := hf (2 * j) (by rw [hlen]; omega)
      have h1 := hf (2 * j + 1) (by rw [hlen]; omega)
      have h2 : 2 * 2 ^ S0 ≤ 2 ^ (2 * S0) := by
        rw [show 2 * S0 = S0 + S0 by ring, pow_add]; exact Nat.mul_le_mul_right _ (by have : 2 ^ 1 ≤ 2 ^ S0 := Nat.pow_le_pow_right (by decide) hS0; omega)
      omega
    have hrec := ih (2 * S0) M (fun j => f (2 * j) + f (2 * j + 1)) (by omega) hsum_lt
    rw [hrec, show 2 * S0 * 2 ^ k = S0 * 2 ^ (k + 1) by rw [pow_succ']; ring]
    refine word_congr fun j _ => ?_
    rw [pow_succ']
    have hpair : ∀ m (g : ℕ → ℕ), (∑ u ∈ range m, (g (2 * u) + g (2 * u + 1))) = ∑ v ∈ range (2 * m), g v := fun m g => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, show 2 * (m + 1) = 2 * m + 2 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hp := hpair (2 ^ k) (fun v => f (j * (2 * 2 ^ k) + v))
    rw [← hp]; refine Finset.sum_congr rfl fun u _ => by congr 1 <;> congr 1 <;> ring

theorem resizeLanes_word {S1 w d : ℕ} (hS1 : 0 < S1) (hw : 0 < w) (hd : 0 < d) (f : ℕ → ℕ)
    (hfS : ∀ i < 2 ^ d, f i < 2 ^ S1) (hfw : ∀ i < 2 ^ d, f i < 2 ^ w) :
    resizeLanes S1 w d
      (if S1 < w then mkExpandMasks w S1 d 1 else [])
      (if w < S1 then mkCompactMasks S1 w (1 <<< d) 0 d else [])
      (word (2 ^ S1) (2 ^ d) f) = word (2 ^ w) (2 ^ d) f := by
  unfold resizeLanes
  by_cases heq : S1 = w
  · subst heq; simp
  · rw [ite_eq_right heq]
    by_cases hlt : S1 < w
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact expandFast_word hS1 hlt.le f hfS
    · have hgt : w < S1 := by omega
      rw [ite_eq_right hlt, ite_eq_left hgt, Nat.one_shiftLeft, compactWithMasks_zero]
      exact compactN_word hw hgt.le hd f hfw

theorem chunksOf_flatten {α : Type} (k : ℕ) (hk : 0 < k) :
    ∀ (f : ℕ) (xs : List α), xs.length ≤ k * f →
      (chunksOf k f xs).flatten = xs ∧ ∀ sl ∈ chunksOf k f xs, sl.length ≤ k := by
  intro f; induction f with
  | zero =>
    intro xs hx
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chunksOf]
  | succ f ih =>
    intro xs hx
    cases xs with
    | nil => simp [chunksOf]
    | cons a tl =>
      unfold chunksOf
      have hdrop : ((a :: tl).drop k).length ≤ k * f := by
        simp only [List.length_drop, List.length_cons] at hx ⊢
        rw [Nat.mul_succ] at hx; omega
      obtain ⟨hfl, hle⟩ := ih ((a :: tl).drop k) hdrop
      refine ⟨by simp [hfl], fun sl hsl => ?_⟩
      rcases List.mem_cons.mp hsl with rfl | hmem
      · exact List.length_take_le _ _
      · exact hle sl hmem

theorem catVar_spec (w B : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (f : ℕ → ℕ),
      (∀ t (ht : t < ps.length),
        let off := (ps.take t).foldl (fun acc p => acc + p.1) 0
        (ps[t]'ht).2 = word (2 ^ w) ((ps[t]'ht).1 * B) (fun i => f (off * B + i))) →
      (catVar (w * B) ps).1 = ps.foldl (fun acc p => acc + p.1) 0 ∧
      (catVar (w * B) ps).2 = word (2 ^ w) ((ps.foldl (fun acc p => acc + p.1) 0) * B) f := by
  have hfold_shift : ∀ (xs : List (ℕ × ℕ)) (a : ℕ),
      xs.foldl (fun acc p => acc + p.1) a = a + xs.foldl (fun acc p => acc + p.1) 0 := by
    intro xs; induction xs with
    | nil => intro a; simp
    | cons p tl ih =>
      intro a; simp only [List.foldl_cons, zero_add]
      rw [ih (a + p.1), ih p.1, add_assoc]
  intro ps; induction ps with
  | nil => intro f _; simp [catVar, word]
  | cons p tl ih =>
    intro f hps
    have hp0 := hps 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, zero_mul, zero_add, List.getElem_cons_zero] at hp0
    have hrec := ih (fun i => f (p.1 * B + i)) (fun t ht => by
      have h := hps (t + 1) (by simp; exact ht)
      simp only [List.take_succ_cons, List.foldl_cons, zero_add, List.getElem_cons_succ] at h
      rw [hfold_shift (tl.take t) p.1, add_mul] at h; simpa only [add_assoc] using h)
    simp only [catVar, List.foldl_cons, zero_add]
    rw [hfold_shift tl p.1]
    refine ⟨by rw [hrec.1], ?_⟩
    rw [hp0, hrec.2, Nat.shiftLeft_eq, show w * B * p.1 = w * (p.1 * B) by ring, pow_mul, mul_comm (word (2 ^ w) _ _)]
    symm; rw [add_mul, word_split (2 ^ w) _ (p.1 * B) (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem catVar_append (B : ℕ) (xs ys : List (ℕ × ℕ)) :
    catVar B (xs ++ ys) =
      ((catVar B xs).1 + (catVar B ys).1,
       (catVar B xs).2 + ((catVar B ys).2 <<< (B * (catVar B xs).1))) := by
  induction xs with
  | nil => simp [catVar]
  | cons p tl ih =>
    simp only [List.cons_append, catVar, ih]
    refine Prod.ext (by omega) ?_
    simp only [Nat.shiftLeft_eq, mul_add, pow_add]
    ring

theorem catVarTree_eq (B fuel : ℕ) (ps : List (ℕ × ℕ)) :
    catVarTree B fuel ps = catVar B ps := by
  induction fuel generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons p tl => cases tl <;> simp [catVarTree, catVar]
  | succ fuel ih =>
    cases ps with
    | nil => rfl
    | cons p tl =>
      cases tl with
      | nil => simp [catVarTree, catVar]
      | cons q rest =>
        simp only [catVarTree, ih]
        rw [← catVar_append, List.take_append_drop]

theorem extract_pack4_slot_w {w b t n : ℕ} (hb : 0 < b) (ht : t < 4) (hbw : 4 * b ≤ w)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < n, f0 i < 2 ^ b ∧ f1 i < 2 ^ b ∧ f2 i < 2 ^ b ∧ f3 i < 2 ^ b) :
    (word (2 ^ w) n (pack4Fn b f0 f1 f2 f3) >>> (t * b)) &&& repW w n (2 ^ b - 1) =
      word (2 ^ w) n (fun i => if t = 0 then f0 i else if t = 1 then f1 i else if t = 2 then f2 i else f3 i) := by
  have hpv : ∀ i < n, pack4Fn b f0 f1 f2 f3 i < 2 ^ w := fun i hi => by
    obtain ⟨h0, h1, h2, h3⟩ := hf i hi; unfold pack4Fn
    have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    have h3b : 2 ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b := by rw [show 3 * b = 2 * b + b by omega, pow_add]
    have h4b : 2 ^ (4 * b) = 2 ^ (3 * b) * 2 ^ b := by rw [show 4 * b = 3 * b + b by omega, pow_add]
    have hle : 2 ^ (4 * b) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hbw
    nlinarith [Nat.two_pow_pos b, Nat.two_pow_pos (2 * b), Nat.two_pow_pos (3 * b)]
  rw [repW_eq w n (2 ^ b - 1) (by omega),
      word_shift_mask (w := w) (s := t * b) (k := b) _ hpv (by nlinarith)]
  refine word_congr fun i hi => ?_
  obtain ⟨h0, h1, h2, h3⟩ := hf i hi
  unfold pack4Fn; rw [Nat.shiftRight_eq_div_pow]
  have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
  have h3b : 2 ^ (3 * b) = 2 ^ b * (2 ^ b * 2 ^ b) := by rw [show 3 * b = b + (b + b) by omega, pow_add, pow_add]
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  interval_cases t <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, zero_mul, one_mul, pow_zero, Nat.div_one]
  · rw [show f0 i + 2 ^ b * f1 i + 2 ^ (2 * b) * f2 i + 2 ^ (3 * b) * f3 i =
        f0 i + 2 ^ b * (f1 i + 2 ^ b * f2 i + 2 ^ (2 * b) * f3 i) by rw [h2b, h3b]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [show f0 i + 2 ^ b * f1 i + 2 ^ (2 * b) * f2 i + 2 ^ (3 * b) * f3 i =
        f0 i + 2 ^ b * (f1 i + 2 ^ b * (f2 i + 2 ^ b * f3 i)) by rw [h2b, h3b]; ring,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h0, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [show f0 i + 2 ^ b * f1 i + 2 ^ (2 * b) * f2 i + 2 ^ (3 * b) * f3 i =
        (f0 i + 2 ^ b * f1 i) + 2 ^ (2 * b) * (f2 i + 2 ^ b * f3 i) by rw [h2b, h3b]; ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos (2 * b)),
        Nat.div_eq_of_lt (by rw [h2b]; nlinarith), zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (3 * b)),
        Nat.div_eq_of_lt (by rw [h3b, h2b]; nlinarith), zero_add,
        Nat.mod_eq_of_lt h3]

theorem extract_pack4_slot {b t n : ℕ} (hb : 0 < b) (ht : t < 4)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < n, f0 i < 2 ^ b ∧ f1 i < 2 ^ b ∧ f2 i < 2 ^ b ∧ f3 i < 2 ^ b) :
    (word (2 ^ (4 * b)) n (pack4Fn b f0 f1 f2 f3) >>> (t * b)) &&& repW (4 * b) n (2 ^ b - 1) =
      word (2 ^ (4 * b)) n (fun i => if t = 0 then f0 i else if t = 1 then f1 i else if t = 2 then f2 i else f3 i) :=
  extract_pack4_slot_w hb ht le_rfl hf

theorem extract_pack4_pair {b p0 n : ℕ} (hb : 0 < b) (hp0 : p0 < 2)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < n, f0 i < 2 ^ b ∧ f1 i < 2 ^ b ∧ f2 i < 2 ^ b ∧ f3 i < 2 ^ b) :
    (word (2 ^ (4 * b)) n (pack4Fn b f0 f1 f2 f3) >>> (p0 * b)) &&& repW (2 * b) (2 * n) (2 ^ b - 1) =
      word (2 ^ (4 * b)) n (fun i =>
        (if p0 = 0 then f0 i else f1 i) + 2 ^ (2 * b) * (if p0 = 0 then f2 i else f3 i)) := by
  let hfn := fun j =>
    if j % 2 = 0 then f0 (j / 2) + 2 ^ b * f1 (j / 2) else f2 (j / 2) + 2 ^ b * f3 (j / 2)
  have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
  have h3b : 2 ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b := by rw [show 3 * b = 2 * b + b by omega, pow_add]
  have hgp : word (2 ^ (4 * b)) n (pack4Fn b f0 f1 f2 f3) = word (2 ^ (2 * b)) (2 * n) hfn := by
    rw [show 4 * b = 2 * (2 * b) by ring, word_pair_group (2 * b) n hfn]
    refine word_congr fun i _ => ?_
    unfold pack4Fn hfn
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
      show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, Nat.one_ne_zero]
    rw [h3b]; ring
  have hfn_lt : ∀ j < 2 * n, hfn j < 2 ^ (2 * b) := fun j hj => by
    obtain ⟨h0, h1, h2, h3⟩ := hf (j / 2) (by omega)
    dsimp only [hfn]; split_ifs <;> nlinarith [Nat.two_pow_pos b]
  rw [hgp, repW_eq (2 * b) (2 * n) (2 ^ b - 1) (by omega),
      word_shift_mask (w := 2 * b) (s := p0 * b) (k := b) _ hfn_lt (by nlinarith),
      show 4 * b = 2 * (2 * b) by ring, word_pair_group (2 * b) n]
  refine word_congr fun i hi => ?_
  obtain ⟨h0, h1, h2, h3⟩ := hf i hi
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  dsimp only [hfn]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, Nat.one_ne_zero,
    Nat.shiftRight_eq_div_pow]
  interval_cases p0 <;> simp only [↓reduceIte, zero_mul, one_mul, pow_zero, Nat.div_one, Nat.one_ne_zero]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2, zero_add, Nat.mod_eq_of_lt h3]

theorem extract_pair_slot_w {w b hi n : ℕ} (hb : 0 < b) (hhi : hi < 2) (hbw : 4 * b ≤ w)
    {g0 g1 : ℕ → ℕ} (hg : ∀ i < n, g0 i < 2 ^ (2 * b) ∧ g1 i < 2 ^ (2 * b)) :
    (word (2 ^ w) n (fun i => g0 i + 2 ^ (2 * b) * g1 i) >>> (2 * b * hi)) &&& repW w n (2 ^ (2 * b) - 1) =
      word (2 ^ w) n (fun i => if hi = 0 then g0 i else g1 i) := by
  have hlt : ∀ i < n, g0 i + 2 ^ (2 * b) * g1 i < 2 ^ w := fun i hi_ => by
    obtain ⟨h0, h1⟩ := hg i hi_
    have h4b : 2 ^ (4 * b) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [show 4 * b = 2 * b + 2 * b by omega, pow_add]
    have hle : 2 ^ (4 * b) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hbw
    nlinarith [Nat.two_pow_pos (2 * b)]
  rw [repW_eq w n (2 ^ (2 * b) - 1) (by omega),
      word_shift_mask (w := w) (s := 2 * b * hi) (k := 2 * b) _ hlt (by nlinarith)]
  refine word_congr fun i hi_ => ?_
  obtain ⟨h0, h1⟩ := hg i hi_
  rw [Nat.shiftRight_eq_div_pow]
  interval_cases hi <;> simp only [↓reduceIte, mul_zero, mul_one, pow_zero, Nat.div_one, Nat.one_ne_zero]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (2 * b)), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1]

theorem nest_sum_pow (a b : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    (∑ u ∈ range (2 ^ b), ∑ v ∈ range (2 ^ a), g ((j * 2 ^ b + u) * 2 ^ a + v)) =
      ∑ t ∈ range (2 ^ (a + b)), g (j * 2 ^ (a + b) + t) := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    have h1 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ', two_mul]
    have h2 : 2 ^ (a + (b + 1)) = 2 ^ (a + b) + 2 ^ (a + b) := by rw [← add_assoc, pow_succ', two_mul]
    rw [h1, Finset.sum_range_add, h2, Finset.sum_range_add]
    have hL : (∑ u ∈ range (2 ^ b), ∑ v ∈ range (2 ^ a), g ((j * (2 ^ b + 2 ^ b) + u) * 2 ^ a + v)) =
        ∑ t ∈ range (2 ^ (a + b)), g (j * (2 ^ (a + b) + 2 ^ (a + b)) + t) := by
      have := ih (2 * j)
      refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg g (by ring)).trans
        (this.trans (Finset.sum_congr rfl fun t _ => congrArg g (by ring)))
    have hR : (∑ u ∈ range (2 ^ b), ∑ v ∈ range (2 ^ a), g ((j * (2 ^ b + 2 ^ b) + (2 ^ b + u)) * 2 ^ a + v)) =
        ∑ t ∈ range (2 ^ (a + b)), g (j * (2 ^ (a + b) + 2 ^ (a + b)) + (2 ^ (a + b) + t)) := by
      have := ih (2 * j + 1)
      refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg g (by ring)).trans
        (this.trans (Finset.sum_congr rfl fun t _ => congrArg g (by ring)))
    rw [hL, hR]

theorem sum_cntW9_eq_countQ1 {q a sh : ℕ}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (ha : a < q) (hsh : sh ≤ 12) (s : ℕ) (hs : s < totalLenQ sh) :
    (∑ t ∈ range (2 ^ sh),
      cntW9 q (MicroGrid.left0 (baseOrigin + (s * 2 ^ sh + t)))
        (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ sh + t))) a) =
    countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) := by
  have horig_mul : origQ sh * 2 ^ sh = baseOrigin := by
    unfold origQ baseOrigin; interval_cases sh <;> decide
  have hrow_mul : rowLenQ sh * 2 ^ sh = NROW := by
    unfold rowLenQ NROW; interval_cases sh <;> decide
  have htot_mul : totalLenQ sh * 2 ^ sh = 234 * NROW := by
    unfold totalLenQ; rw [mul_assoc, hrow_mul]
  have hstep : ∀ t ∈ range (2 ^ sh),
      cntW9 q (MicroGrid.left0 (baseOrigin + (s * 2 ^ sh + t)))
        (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ sh + t))) a =
      countQ q BCUT MicroGrid.bin0 1 a ((origQ sh + s) * 2 ^ sh + t) := fun t ht => by
    have ht' := mem_range.mp ht
    have hlt : s * 2 ^ sh + t < 234 * NROW := by
      have : (s + 1) * 2 ^ sh ≤ totalLenQ sh * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
      rw [htot_mul, add_mul, one_mul] at this; omega
    rw [cntW9_eq_countQ1 hmono ha (by omega) (by omega), add_mul, horig_mul, add_assoc]
  rw [Finset.sum_congr rfl hstep]
  unfold countQ; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tp _ => ?_
  have htidx : tindex (MicroGrid.binQ sh) tp = tindex MicroGrid.bin0 tp / 2 ^ sh := by
    simp only [tindex, Fin.sum_univ_one, MicroGrid.binQ, Nat.shiftRight_eq_div_pow]
  rw [htidx]
  by_cases hcond : tindex MicroGrid.bin0 tp / 2 ^ sh = origQ sh + s ∧ Nat.mod (tprod tp) q = Nat.mod a q
  · rw [ite_eq_left hcond]
    have hmod_lt : tindex MicroGrid.bin0 tp % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    rw [Finset.sum_eq_single_of_mem (tindex MicroGrid.bin0 tp % 2 ^ sh) (mem_range.mpr hmod_lt)]
    · rw [ite_eq_left ⟨by have := Nat.div_add_mod (tindex MicroGrid.bin0 tp) (2 ^ sh); rw [hcond.1, mul_comm] at this; omega, hcond.2⟩]
    · intro t _ hne; apply ite_eq_right; rintro ⟨he, _⟩; apply hne
      have : (origQ sh + s) * 2 ^ sh + t = tindex MicroGrid.bin0 tp := he.symm
      rw [← this, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ‹_›)]
  · rw [ite_eq_right hcond]
    exact Finset.sum_eq_zero fun t ht => ite_eq_right (by
      rintro ⟨he, hmd⟩; apply hcond; refine ⟨?_, hmd⟩
      rw [he, mul_comm, Nat.mul_add_div (Nat.two_pow_pos sh), Nat.div_eq_of_lt (mem_range.mp ht), add_zero])


end
end FastUnpack
end EvenEightA524

namespace EvenEightA524
namespace FastUnpack
open Finset PackedWord HistSieve RowSieve UBound
noncomputable section
theorem buildAllH1Fast_dsh1_quad {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)}
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    {sh w c r0 cnt b : ℕ} {sub : List (List ℕ)}
    (hsh1 : sp.shMin ≤ sh) (hsh2 : sh ≤ 3) (hd1 : sh - sp.shMin = 1) (hw : 16 ≤ w)
    (hc : c < sp.phi) (hr0c : r0 + cnt ≤ 234) (hsubl : sub.length = cnt) (hb : b = 1 ∨ b = 2)
    (hsub_eq : ∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) :
    let d0 := 15 - sp.shMin
    let rlen0 := 1 <<< d0
    let rlen := rlen0 >>> (sh - sp.shMin)
    let dOut := d0 + 4 - (sh - sp.shMin)
    let g := c / 4; let t := c % 4; let p0 := t % 2; let hi := t / 2
    let S := 8 * b
    let pm := repW (2 * b) (2 * (16 * rlen0)) (2 ^ b - 1)
    let em := if S < w then mkExpandMasks w S dOut 1 else []
    let cm := if w < S then mkCompactMasks S w (1 <<< dOut) 0 dOut else []
    (((catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub g).map fun p =>
        (p.1, resizeLanes S w dOut em cm
          (foldInPlace (4 * b) (16 * rlen0) 1 (p.2 &&& pm) +
            (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> b) &&& pm) <<< (4 * b)))))).2 >>>
        (4 * b * p0 + 2 * b * hi)) &&&
      repW w (cnt * rlen) (2 ^ (2 * b) - 1)) =
    word (2 ^ w) (cnt * rlen) (fun s =>
      countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r0 * rlen + s))) := by
  intro d0 rlen0 rlen dOut g t p0 hi S pm em cm
  have hshMin3 : sp.shMin ≤ 3 := hsv.2.2.2.2.1
  have hphi_lt : ∀ c' < sp.phi, elemIdx sp c' < sp.q := fun c' hc' => (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c' hc').2.1
  have hg_lt : g < (sp.phi + 3) / 4 := by dsimp [g]; omega
  have hrlen0_eq : rlen0 = 2 ^ d0 := Nat.one_shiftLeft d0
  have hrlen0_row : rlen0 = rowLenQ sp.shMin := by
    dsimp only [rlen0, d0]; unfold rowLenQ NROW; interval_cases sp.shMin <;> decide
  have hrlen_row : rlen = rowLenQ sh := by
    dsimp only [rlen, rlen0, d0]; unfold rowLenQ NROW
    interval_cases sp.shMin <;> interval_cases sh <;> first | omega | decide
  have hrlen_pow : rlen = 2 ^ (d0 - (sh - sp.shMin)) := by
    dsimp only [rlen, rlen0, d0]
    interval_cases sp.shMin <;> interval_cases sh <;> first | omega | decide
  have hrlen_mul1 : 2 * rlen = rlen0 := by
    rw [hrlen_pow, hrlen0_eq, hd1, ← pow_succ', Nat.sub_add_cancel (by dsimp [d0]; omega)]
  have hrow_mul : rlen * 2 ^ sh = NROW := by
    rw [hrlen_row]; unfold rowLenQ NROW; interval_cases sh <;> decide
  have hdOut_eq : 16 * rlen = 2 ^ dOut := by
    rw [hrlen_pow, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; dsimp [dOut, d0]; omega
  have hb_pos : 0 < b := by rcases hb with rfl | rfl <;> decide
  have h8bw : 8 * b ≤ w := by rcases hb with rfl | rfl <;> omega
  have ht4 : t < 4 := Nat.mod_lt c (by decide)
  have hp02 : p0 < 2 := Nat.mod_lt t (by decide)
  have hhi2 : hi < 2 := by dsimp [hi]; omega
  have hrp : 0 < rlen0 := by rw [hrlen0_eq]; exact Nat.two_pow_pos _
  have hrp' : 0 < rlen := by rw [hrlen_pow]; exact Nat.two_pow_pos _
  let getA := fun c' => if c' < sp.phi then elemIdx sp c' else 1
  let Gslot := fun slot j =>
    if j / rlen0 < cnt then
      ∑ v ∈ range (2 ^ sp.shMin),
        cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + j / rlen0) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
          (MicroGrid.endpoint0 (baseOrigin + (r0 + j / rlen0) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
          (getA (4 * g + slot))
    else 0
  have hG_bd : ∀ j < cnt * rlen0,
      Gslot 0 j < 2 ^ b ∧ Gslot 1 j < 2 ^ b ∧ Gslot 2 j < 2 ^ b ∧ Gslot 3 j < 2 ^ b := fun j hj => by
    have hq : j / rlen0 < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hrb := (hsub_eq (j / rlen0) hq).2
    have hrm := (hrows (r0 + j / rlen0) (by omega)).2 g hg_lt
    have h4 := hrm.2 (j % rlen0) (by rw [← hrlen0_row]; exact Nat.mod_lt j hrp)
    rw [hrb] at h4; dsimp only [Gslot]; simp only [hq, ↓reduceIte, getA, add_zero]; exact h4
  let Gf := fun slot s => Gslot slot (2 * s) + Gslot slot (2 * s + 1)
  have h2b_ge : 2 * 2 ^ b ≤ 2 ^ (2 * b) := by
    rw [show 2 * b = b + b by omega, pow_add]
    exact Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb_pos; simpa using this)
  have hGf_bd : ∀ s < cnt * rlen,
      Gf 0 s < 2 ^ (2 * b) ∧ Gf 2 s < 2 ^ (2 * b) ∧ Gf 1 s < 2 ^ (2 * b) ∧ Gf 3 s < 2 ^ (2 * b) := fun s hs => by
    have h0 := hG_bd (2 * s) (by rw [← hrlen_mul1]; nlinarith only [hs])
    have h1 := hG_bd (2 * s + 1) (by rw [← hrlen_mul1]; nlinarith only [hs])
    dsimp only [Gf]; omega
  have hcf := chunksOf_flatten 16 (by decide) 256 sub (by omega)
  set cls := chunksOf 16 256 sub
  have hfold_map : ∀ {β : Type} (xs : List (List (List ℕ))) (fn : List (List ℕ) → β),
      (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
    intro β xs fn
    have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
      induction xs with
      | nil => intro v; simp
      | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
    simpa using hgen 0
  have hslab_get : ∀ s (hs : s < cls.length) i (hi_ : i < (cls[s]'hs).length),
      let off := (cls.take s).flatten.length
      ∃ (hlt : off + i < cnt), (cls[s]'hs)[i]'hi_ = sub[off + i]'(hsubl.symm ▸ hlt) := by
    intro s hs i hi_ off
    have hfl : cls.flatten = sub := hcf.1
    have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
      have := List.take_append_drop s cls; rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
    have hfl2 : sub = (cls.take s).flatten ++ (cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
      rw [← hfl]; conv_lhs => rw [hspl]; rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
      have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
    refine ⟨by omega, ?_⟩
    have heq : sub[off + i]'(by rw [hsubl]; omega) =
        (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by congr 1
    rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega : off ≤ off + i)]
    congr 1; omega
  let ps := (catGroupSlabs 4 b rlen0 sub g).map fun p =>
    (p.1, resizeLanes S w dOut em cm
      (foldInPlace (4 * b) (16 * rlen0) 1 (p.2 &&& pm) +
        (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> b) &&& pm) <<< (4 * b))))
  have hps_eq : ps = cls.map fun sl =>
      (sl.length, resizeLanes S w dOut em cm
        (foldInPlace (4 * b) (16 * rlen0) 1 ((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 &&& pm) +
          (foldInPlace (4 * b) (16 * rlen0) 1 (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> b) &&& pm) <<< (4 * b)))) := by
    dsimp only [ps, catGroupSlabs]; rw [List.map_map]; rfl
  have hcv := catVar_spec w rlen ps (pack4Fn (2 * b) (Gf 0) (Gf 2) (Gf 1) (Gf 3)) (fun idx hidx => by
    have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
    have htake_fold : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
      rw [hps_eq, ← List.map_take]; exact hfold_map (cls.take idx) _
    dsimp only; rw [htake_fold]
    set sl := cls[idx]'hidx'
    set off := (cls.take idx).flatten.length
    have hsl_le : sl.length ≤ 16 := hcf.2 sl (List.getElem_mem hidx')
    have hp_get : (ps[idx]'hidx) = (sl.length, resizeLanes S w dOut em cm
        (foldInPlace (4 * b) (16 * rlen0) 1 ((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 &&& pm) +
          (foldInPlace (4 * b) (16 * rlen0) 1 (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> b) &&& pm) <<< (4 * b)))) := by
      simp [hps_eq, sl]
    rw [hp_get]; dsimp only
    let fs := fun slot j => if j < sl.length * rlen0 then Gslot slot (off * rlen0 + j) else 0
    have hfs_bd : ∀ j < 16 * rlen0, fs 0 j < 2 ^ b ∧ fs 1 j < 2 ^ b ∧ fs 2 j < 2 ^ b ∧ fs 3 j < 2 ^ b := fun j _ => by
      dsimp only [fs]; split_ifs with hj
      · have hq : j / rlen0 < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have h_lt := (hslab_get idx hidx' (j / rlen0) hq).1
        have htot : off * rlen0 + j < cnt * rlen0 := by
          have h1 : (off + j / rlen0 + 1) * rlen0 ≤ cnt * rlen0 := Nat.mul_le_mul_right _ (by omega)
          have h2 : j / rlen0 * rlen0 + j % rlen0 = j := by rw [mul_comm]; exact Nat.div_add_mod j rlen0
          have h3 : j % rlen0 < rlen0 := Nat.mod_lt j hrp
          rw [show (off + j / rlen0 + 1) * rlen0 = off * rlen0 + j / rlen0 * rlen0 + rlen0 by ring] at h1; omega
        exact hG_bd _ htot
      · exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b⟩
    have hcat_sl : (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 =
        word (2 ^ (4 * b)) (16 * rlen0) (pack4Fn b (fs 0) (fs 1) (fs 2) (fs 3)) := by
      have hc_ := catTree_spec (4 * b) rlen0 (sl.map fun rgs => rgs.getD g 0)
        (fun j => pack4Fn b (Gslot 0) (Gslot 1) (Gslot 2) (Gslot 3) (off * rlen0 + j)) (fun i hi_ => by
          have hi' : i < sl.length := by simpa using hi_
          simp only [List.getElem_map]
          obtain ⟨h_lt, h_eq⟩ := hslab_get idx hidx' i hi'
          have ⟨hs_r, hs_b⟩ := hsub_eq (off + i) h_lt
          rw [h_eq, hs_r]
          have hrm := (hrows (r0 + (off + i)) (by omega)).2 g hg_lt
          have hw0 := hrm.1; rw [hs_b, ← hrlen0_row] at hw0; rw [hw0]
          refine word_congr fun j hj => ?_
          have hsum_eq : off * rlen0 + (i * rlen0 + j) = rlen0 * (off + i) + j := by ring
          have hdiv : (off * rlen0 + (i * rlen0 + j)) / rlen0 = off + i := by
            rw [hsum_eq, Nat.mul_add_div hrp, Nat.div_eq_of_lt hj, add_zero]
          have hmod : (off * rlen0 + (i * rlen0 + j)) % rlen0 = j := by
            rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          have h_lt' : off + i < cnt := h_lt
          simp only [pack4Fn, Gslot, getA, hdiv, hmod, h_lt', ↓reduceIte, add_zero])
      rw [hc_.2, List.length_map, word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * rlen0) (16 * rlen0)
          (Nat.mul_le_mul_right _ hsl_le)]
      refine word_congr fun j _ => ?_
      dsimp only [pack4Fn, fs]; split_ifs <;> simp
    have h16n : 16 * rlen0 = 2 ^ dOut * 2 ^ 1 := by rw [← hdOut_eq, pow_one, ← hrlen_mul1]; ring
    have hS8 : 4 * b * 2 ^ 1 = S := by dsimp [S]; ring
    have hpair_eq : ∀ q0 (hq0 : q0 < 2),
        foldInPlace (4 * b) (16 * rlen0) 1 (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> (q0 * b)) &&& pm) =
        word (2 ^ S) (2 ^ dOut) (fun s =>
          if s < sl.length * rlen then
            (if q0 = 0 then Gf 0 (off * rlen + s) else Gf 1 (off * rlen + s)) +
            2 ^ (2 * b) * (if q0 = 0 then Gf 2 (off * rlen + s) else Gf 3 (off * rlen + s))
          else 0) := by
      intro q0 hq0
      have hlt_q : ∀ j < 16 * rlen0,
          (if q0 = 0 then fs 0 j else fs 1 j) + 2 ^ (2 * b) * (if q0 = 0 then fs 2 j else fs 3 j) < 2 ^ (4 * b) := fun j hj => by
        obtain ⟨h0, h1, h2, h3⟩ := hfs_bd j hj
        have h4b : 2 ^ (4 * b) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [show 4 * b = 2 * b + 2 * b by omega, pow_add]
        have hle_b : 2 ^ b ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp2b := Nat.two_pow_pos (2 * b)
        split_ifs <;> nlinarith only [h0, h1, h2, h3, h4b, hle_b, hp2b]
      rw [hcat_sl, extract_pack4_pair hb_pos hq0 hfs_bd, h16n,
          foldInPlace_word 1 (4 * b) (2 ^ dOut) _ (by omega) (fun j hj => hlt_q j (by rw [h16n]; exact hj)), hS8]
      refine word_congr fun s _ => ?_
      rw [show range (2 ^ 1) = range 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [fs, Gf]
      have hlt_iff : 2 * s < sl.length * rlen0 ↔ s < sl.length * rlen := by
        rw [← hrlen_mul1, show sl.length * (2 * rlen) = 2 * (sl.length * rlen) by ring]; omega
      have hlt_iff1 : 2 * s + 1 < sl.length * rlen0 ↔ s < sl.length * rlen := by
        rw [← hrlen_mul1, show sl.length * (2 * rlen) = 2 * (sl.length * rlen) by ring]; omega
      have h0e : s * 2 ^ 1 + 0 = 2 * s := by ring
      have h1e : s * 2 ^ 1 + 1 = 2 * s + 1 := by ring
      have ha0 : off * rlen0 + 2 * s = 2 * (off * rlen + s) := by rw [← hrlen_mul1]; ring
      have ha1 : off * rlen0 + (2 * s + 1) = 2 * (off * rlen + s) + 1 := by rw [← hrlen_mul1]; ring
      rw [h0e, h1e]; by_cases hs : s < sl.length * rlen
      · simp only [hs, hlt_iff.mpr hs, hlt_iff1.mpr hs, ↓reduceIte, ha0, ha1]; split_ifs <;> ring
      · simp only [hs, show ¬(2 * s < sl.length * rlen0) by omega,
          show ¬(2 * s + 1 < sl.length * rlen0) by omega, ↓reduceIte]; split_ifs <;> simp
    have hp0 := hpair_eq 0 (by decide)
    have hp1 := hpair_eq 1 (by decide)
    simp only [zero_mul, Nat.shiftRight_zero, one_mul, ↓reduceIte, OfNat.one_ne_ofNat] at hp0 hp1
    let Hq := fun s => if s < sl.length * rlen then pack4Fn (2 * b) (Gf 0) (Gf 2) (Gf 1) (Gf 3) (off * rlen + s) else 0
    have hcomb : foldInPlace (4 * b) (16 * rlen0) 1 ((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 &&& pm) +
        (foldInPlace (4 * b) (16 * rlen0) 1 (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> b) &&& pm) <<< (4 * b)) =
        word (2 ^ S) (2 ^ dOut) Hq := by
      rw [hp0, hp1, Nat.shiftLeft_eq, mul_comm _ (2 ^ (4 * b)), word_mul_left, word_add]
      refine word_congr fun s _ => ?_
      dsimp only [Hq, pack4Fn]
      by_cases hs : s < sl.length * rlen
      · simp only [hs, Nat.one_ne_zero, ↓reduceIte]
        have h4b : 2 ^ (2 * (2 * b)) = 2 ^ (4 * b) := by congr 1; ring
        have h6b : 2 ^ (3 * (2 * b)) = 2 ^ (4 * b) * 2 ^ (2 * b) := by rw [show 3 * (2 * b) = 4 * b + 2 * b by ring, pow_add]
        rw [h4b, h6b]; ring
      · simp only [hs, ↓reduceIte, mul_zero, add_zero]
    have hHq_lt : ∀ s < 2 ^ dOut, Hq s < 2 ^ S := fun s _ => by
      dsimp only [Hq]; split_ifs with hs
      · have hq : s / rlen < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have h_lt := (hslab_get idx hidx' (s / rlen) hq).1
        have htot : off * rlen + s < cnt * rlen := by
          have h1 : (off + s / rlen + 1) * rlen ≤ cnt * rlen := Nat.mul_le_mul_right _ (by omega)
          have h2 : s / rlen * rlen + s % rlen = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen
          have h3 : s % rlen < rlen := Nat.mod_lt s hrp'
          rw [show (off + s / rlen + 1) * rlen = off * rlen + s / rlen * rlen + rlen by ring] at h1; omega
        obtain ⟨ha0, ha2, ha1, ha3⟩ := hGf_bd _ htot
        unfold pack4Fn
        have h4b : 2 ^ (2 * (2 * b)) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [show 2 * (2 * b) = 2 * b + 2 * b by ring, pow_add]
        have h6b : 2 ^ (3 * (2 * b)) = 2 ^ (2 * (2 * b)) * 2 ^ (2 * b) := by rw [show 3 * (2 * b) = 2 * (2 * b) + 2 * b by ring, pow_add]
        have h8b : 2 ^ S = 2 ^ (3 * (2 * b)) * 2 ^ (2 * b) := by dsimp [S]; rw [show 8 * b = 3 * (2 * b) + 2 * b by ring, pow_add]
        have hp1_ := Nat.two_pow_pos (2 * b)
        have hp2_ := Nat.two_pow_pos (2 * (2 * b))
        have hp3_ := Nat.two_pow_pos (3 * (2 * b))
        nlinarith only [ha0, ha2, ha1, ha3, h4b, h6b, h8b, hp1_, hp2_, hp3_]
      · exact Nat.two_pow_pos _
    rw [hcomb, resizeLanes_word (by dsimp [S]; omega) (by omega) (by dsimp [dOut, d0]; omega) Hq
        hHq_lt (fun s hs => (hHq_lt s hs).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; exact h8bw))),
        word_pad_zeros_fu (2 ^ w) (sl.length * rlen) (2 ^ dOut) (by rw [← hdOut_eq]; exact Nat.mul_le_mul_right _ hsl_le)])
  change ((catVar (w * rlen) ps).2 >>> (4 * b * p0 + 2 * b * hi)) &&& repW w (cnt * rlen) (2 ^ (2 * b) - 1) = _
  have hsh_eq : 4 * b * p0 + 2 * b * hi = (2 * p0 + hi) * (2 * b) := by ring
  rw [hcv.2, hps_eq, hfold_map, hcf.1, hsubl, hsh_eq,
      extract_pack4_slot_w (b := 2 * b) (t := 2 * p0 + hi) (by omega) (by omega) (by omega) hGf_bd]
  refine word_congr fun s hs => ?_
  have hq : s / rlen < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hsdm : s / rlen * rlen + s % rlen = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen
  have hslot : 4 * g + (2 * hi + p0) = c := by dsimp [g, t, p0, hi]; omega
  have hdiv0 : (2 * s) / rlen0 = s / rlen ∧ (2 * s) % rlen0 = 2 * (s % rlen) := by
    have hr_lt : 2 * (s % rlen) < rlen0 := by rw [← hrlen_mul1]; have := Nat.mod_lt s hrp'; omega
    have he : 2 * s = rlen0 * (s / rlen) + 2 * (s % rlen) := by
      rw [← hrlen_mul1]; (conv_lhs => rw [← hsdm]); ring
    exact ⟨by rw [he, Nat.mul_add_div hrp, Nat.div_eq_of_lt hr_lt, add_zero],
           by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]⟩
  have hdiv1 : (2 * s + 1) / rlen0 = s / rlen ∧ (2 * s + 1) % rlen0 = 2 * (s % rlen) + 1 := by
    have hr_lt : 2 * (s % rlen) + 1 < rlen0 := by rw [← hrlen_mul1]; have := Nat.mod_lt s hrp'; omega
    have he : 2 * s + 1 = rlen0 * (s / rlen) + (2 * (s % rlen) + 1) := by
      rw [← hrlen_mul1]; (conv_lhs => rw [← hsdm]); ring
    exact ⟨by rw [he, Nat.mul_add_div hrp, Nat.div_eq_of_lt hr_lt, add_zero],
           by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]⟩
  have hsel_eq : (if 2 * p0 + hi = 0 then Gf 0 s else if 2 * p0 + hi = 1 then Gf 2 s else if 2 * p0 + hi = 2 then Gf 1 s else Gf 3 s) =
      ∑ u ∈ range (2 ^ 1), ∑ v ∈ range (2 ^ sp.shMin),
        cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + s / rlen) * NROW + (((s % rlen) * 2 ^ 1 + u) * 2 ^ sp.shMin + v)))
          (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen) * NROW + (((s % rlen) * 2 ^ 1 + u) * 2 ^ sp.shMin + v)))
          (elemIdx sp c) := by
    rw [show range (2 ^ 1) = range 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [Gf, Gslot, getA]
    have he0 : (s % rlen) * 2 ^ 1 + 0 = 2 * (s % rlen) := by ring
    have he1 : (s % rlen) * 2 ^ 1 + 1 = 2 * (s % rlen) + 1 := by ring
    rw [he0, he1, hdiv0.1, hdiv0.2, hdiv1.1, hdiv1.2]
    interval_cases p0 <;> interval_cases hi <;>
      simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, hq, show 4 * g + 0 = 4 * g by ring] <;>
      first | (rw [show 4 * g = c by omega]; simp [hc])
            | (rw [show 4 * g + 1 = c by omega]; simp [hc])
            | (rw [show 4 * g + 2 = c by omega]; simp [hc])
            | (rw [show 4 * g + 3 = c by omega]; simp [hc])
  rw [hsel_eq, nest_sum_pow sp.shMin 1 (fun x => cntW9 sp.q
    (MicroGrid.left0 (baseOrigin + (r0 + s / rlen) * NROW + x))
    (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen) * NROW + x)) (elemIdx sp c)) (s % rlen),
    show sp.shMin + 1 = sh by omega]
  have hs_tot : r0 * rlen + s < totalLenQ sh := by
    unfold totalLenQ; rw [← hrlen_row]
    have h1 : (r0 + cnt) * rlen ≤ 234 * rlen := Nat.mul_le_mul_right _ hr0c
    rw [add_mul] at h1; omega
  rw [← sum_cntW9_eq_countQ1 hmono (hphi_lt c hc) (by omega) _ hs_tot]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hidx : baseOrigin + (r0 + s / rlen) * NROW + (s % rlen * 2 ^ sh + v) =
      baseOrigin + ((r0 * rlen + s) * 2 ^ sh + v) := by
    rw [← hrow_mul]; (conv_rhs => rw [← hsdm]); ring
  rw [hidx]


end
end FastUnpack
end EvenEightA524
