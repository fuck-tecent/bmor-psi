import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA4

noncomputable section
namespace Ap2PowScalarChain
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowSignedOps Ap2PowHistBank Ap2PowLogShort
open Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowResolvedCoarse

theorem pair_proj_sum {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({5, 6, 7, 8} : Finset ℕ))
    (P Q : Tuple capB 4 × Tuple capB (p - 4) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ab, P ab → Q ab)
    (hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a))
    (m : ℕ) :
    let s := stageStride p
    (∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
        if index (logBin (4194304 / 2 ^ k)) a / s + index (logBin (4194304 / 2 ^ k)) b / s =
            (p * jBase k) / s + m ∧ P (a, b) then 1 else 0) ≤
      ∑ r' ∈ range 3, if r' ≤ m / 2 ^ (4 - k) then
        (∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
          if index (logBin (4194304 / 2 ^ 4)) a / s + index (logBin (4194304 / 2 ^ 4)) b / s =
              (p * jBase 4) / s + (m / 2 ^ (4 - k) - r') ∧ Q (a, b) then 1 else 0)
      else 0 := by
  let D := 2 ^ (4 - k)
  let s := stageStride p
  let r := p - 4
  let bk := logBin (4194304 / 2 ^ k)
  let b4 := logBin (4194304 / 2 ^ 4)
  have hD : 0 < D := Nat.two_pow_pos _
  have hs_pos : 0 < s := by
    have : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by simp only [mem_insert, mem_singleton] at hp; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hs256 : s ∣ 256 := by
    have : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by simp only [mem_insert, mem_singleton] at hp; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsj4 : s ∣ jBase 4 := hs256.trans (by decide)
  have hpr : 4 + r = p := by
    have : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by simp only [mem_insert, mem_singleton] at hp; omega
    dsimp [r]; omega
  have hjb_split : (p * jBase 4) / s = (4 * jBase 4) / s + (r * jBase 4) / s := by
    rw [← hpr, Nat.add_mul, Nat.add_div_of_dvd_right (dvd_mul_of_dvd_right hsj4 4)]
  have hjb_mul : (p * jBase k) / s = D * ((p * jBase 4) / s) := div_mul_jBase_top4 hk hs256 p
  have hdiv_bound : ∀ {q : ℕ} (t : Tuple capB q),
      D * (index b4 t / s) ≤ index bk t / s ∧
      index bk t / s ≤ D * (index b4 t / s) + (D * (s - 1) + q * (D - 1)) / s := by
    intro q t
    have hidx_lo : D * index b4 t ≤ index bk t := by
      unfold index; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [b4, bk]; rw [logBin_top4 hk]; exact Nat.mul_div_le _ _
    have hidx_hi : index bk t ≤ D * index b4 t + q * (D - 1) := by
      unfold index
      calc ∑ j : Fin q, bk (value (t j))
          ≤ ∑ j : Fin q, (D * b4 (value (t j)) + (D - 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hdv : b4 (value (t j)) = bk (value (t j)) / D := logBin_top4 hk (value (t j))
            have hm := Nat.mod_lt (bk (value (t j))) hD
            have hd := Nat.div_add_mod (bk (value (t j))) D
            rw [← hdv] at hd
            calc bk (value (t j)) = D * b4 (value (t j)) + bk (value (t j)) % D := hd.symm
              _ ≤ D * b4 (value (t j)) + (D - 1) := Nat.add_le_add_left (Nat.le_pred_of_lt hm) _
        _ = D * (∑ j : Fin q, b4 (value (t j))) + q * (D - 1) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
    have hmod_s := Nat.mod_lt (index b4 t) hs_pos
    have hdiv_s := Nat.div_add_mod (index b4 t) s
    constructor
    · have h1 : D * (s * (index b4 t / s)) ≤ index bk t :=
        (Nat.mul_le_mul_left D (Nat.mul_div_le _ _)).trans hidx_lo
      rw [mul_left_comm] at h1
      have h2 := Nat.div_le_div_right (c := s) h1
      rwa [Nat.mul_div_right _ hs_pos] at h2
    · have h1 : index bk t ≤ s * (D * (index b4 t / s)) + (D * (s - 1) + q * (D - 1)) := by
        have hle_b : index b4 t ≤ s * (index b4 t / s) + (s - 1) := by omega
        calc index bk t ≤ D * index b4 t + q * (D - 1) := hidx_hi
          _ ≤ D * (s * (index b4 t / s) + (s - 1)) + q * (D - 1) := by nlinarith
          _ = s * (D * (index b4 t / s)) + (D * (s - 1) + q * (D - 1)) := by ring
      calc index bk t / s ≤ (s * (D * (index b4 t / s)) + (D * (s - 1) + q * (D - 1))) / s := Nat.div_le_div_right h1
        _ = D * (index b4 t / s) + (D * (s - 1) + q * (D - 1)) / s := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs_pos, Nat.add_comm]
  have hswap : (∑ r' ∈ range 3, if r' ≤ m / D then
        ∑ a : Tuple capB 4, ∑ b : Tuple capB r,
          if index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') ∧ Q (a, b) then 1 else 0 else 0) =
      ∑ a : Tuple capB 4, ∑ b : Tuple capB r, ∑ r' ∈ range 3,
        if r' ≤ m / D ∧ index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') ∧ Q (a, b) then 1 else 0 := by
    trans (∑ r' ∈ range 3, ∑ a : Tuple capB 4, ∑ b : Tuple capB r,
        if r' ≤ m / D ∧ index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') ∧ Q (a, b) then 1 else 0)
    · refine Finset.sum_congr rfl fun r' _ => ?_
      split_ifs with hr'
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; simp [hr']
      · simp [hr']
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  change _ ≤ ∑ r' ∈ range 3, if r' ≤ m / D then
      (∑ a : Tuple capB 4, ∑ b : Tuple capB r,
        if index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') ∧ Q (a, b) then 1 else 0)
    else 0
  rw [hswap]
  change (∑ a : Tuple capB 4, ∑ b : Tuple capB r,
      if index bk a / s + index bk b / s = (p * jBase k) / s + m ∧ P (a, b) then 1 else 0) ≤ _
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases hab : index bk a / s + index bk b / s = (p * jBase k) / s + m ∧ P (a, b)
  · rw [if_pos hab]
    have ha4 : (4 * jBase 4) / s ≤ index b4 a / s := by
      refine Nat.div_le_div_right ?_
      unfold index
      calc 4 * jBase 4 = ∑ _j : Fin 4, jBase 4 := by simp
        _ ≤ ∑ j : Fin 4, b4 (value (a j)) := Finset.sum_le_sum fun j _ => hSupp4 (a j)
    have hb4 : (r * jBase 4) / s ≤ index b4 b / s := by
      refine Nat.div_le_div_right ?_
      unfold index
      calc r * jBase 4 = ∑ _j : Fin r, jBase 4 := by simp
        _ ≤ ∑ j : Fin r, b4 (value (b j)) := Finset.sum_le_sum fun j _ => hSupp4 (b j)
    have hlo_sum : (p * jBase 4) / s ≤ index b4 a / s + index b4 b / s := by
      rw [hjb_split]; exact Nat.add_le_add ha4 hb4
    let idx4 := index b4 a / s + index b4 b / s - (p * jBase 4) / s
    have hidx4_eq : index b4 a / s + index b4 b / s = (p * jBase 4) / s + idx4 := (Nat.add_sub_of_le hlo_sum).symm
    obtain ⟨ha_lo, ha_hi⟩ := hdiv_bound a
    obtain ⟨hb_lo, hb_hi⟩ := hdiv_bound b
    have hshift_lt := pair_shift_lt3 k hk p hp
    have hqm1 : D * idx4 ≤ m := by
      have : D * (index b4 a / s + index b4 b / s) ≤ D * ((p * jBase 4) / s) + m := by
        rw [Nat.mul_add, ← hjb_mul, ← hab.1]; exact Nat.add_le_add ha_lo hb_lo
      rw [hidx4_eq, Nat.mul_add] at this; omega
    have hqm2 : m < D * idx4 + 3 * D := by
      have h1 : D * ((p * jBase 4) / s) + m ≤ D * (index b4 a / s + index b4 b / s) +
          ((D * (s - 1) + 4 * (D - 1)) / s + (D * (s - 1) + r * (D - 1)) / s) := by
        rw [← hjb_mul, ← hab.1, Nat.mul_add]
        have := Nat.add_le_add ha_hi hb_hi
        omega
      rw [hidx4_eq, Nat.mul_add] at h1
      have h1' : m ≤ D * idx4 + ((D * (s - 1) + 4 * (D - 1)) / s + (D * (s - 1) + r * (D - 1)) / s) := by omega
      have hlt : (D * (s - 1) + 4 * (D - 1)) / s + (D * (s - 1) + r * (D - 1)) / s < 3 * D := hshift_lt
      omega
    have hq_le_div : idx4 ≤ m / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact hqm1)
    have hdiv_lt : m / D < idx4 + 3 := (Nat.div_lt_iff_lt_mul hD).mpr (by
      calc m < D * idx4 + 3 * D := hqm2
        _ = (idx4 + 3) * D := by ring)
    let r' := m / D - idx4
    have hr'_lt : r' < 3 := by omega
    have hr'_le : r' ≤ m / D := Nat.sub_le _ _
    have hidx_r' : index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') := by
      rw [hidx4_eq]
      exact congrArg _ (Nat.sub_sub_self hq_le_div).symm
    have hterm : (if r' ≤ m / D ∧ index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r') ∧ Q (a, b) then 1 else 0) = 1 :=
      if_pos ⟨hr'_le, hidx_r', hPQ (a, b) hab.2⟩
    have hsum_ge := Finset.single_le_sum
      (f := fun r'' => if r'' ≤ m / D ∧ index b4 a / s + index b4 b / s = (p * jBase 4) / s + (m / D - r'') ∧ Q (a, b) then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr'_lt)
    exact hterm.symm.trans_le hsum_ge
  · rw [if_neg hab]; exact Nat.zero_le _

def tupleSplitEquiv (B p r : ℕ) : Tuple B (p + r) ≃ Tuple B p × Tuple B r where
  toFun t := (splitL t, splitR t)
  invFun ab := Fin.append ab.1 ab.2
  left_inv t := by
    funext k
    by_cases h : k.val < p
    · simp [splitL, Fin.append, Fin.addCases, h]
    · simp [splitR, Fin.append, Fin.addCases, h]
  right_inv ab := Prod.ext
    (by funext i; simp [splitL, Fin.append_left])
    (by funext j; simp [splitR, Fin.append_right])

private theorem tupleSplitEquiv_symmL {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitL (Fin.append a b) = a := by funext i; simp [splitL, Fin.append_left]

private theorem tupleSplitEquiv_symmR {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitR (Fin.append a b) = b := by funext j; simp [splitR, Fin.append_right]

private theorem tupleSplitEquiv_symm_apply {B p r : ℕ} (ab : Tuple B p × Tuple B r) :
    (tupleSplitEquiv B p r).symm ab = Fin.append ab.1 ab.2 := rfl

theorem fullConvN_trunc_tuple_sum {k a b : ℕ}
    (hSupp : ∀ c : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value c))
    (limA limB m : ℕ) :
    let bin := logBin (4194304 / 2 ^ k)
    fullConvN (truncFn limA (fun x => count 1 capB bin a 0 (a * jBase k + x)))
              (truncFn limB (fun y => count 1 capB bin b 0 (b * jBase k + y))) m =
      ∑ t : Tuple capB (a + b),
        if index bin t = (a + b) * jBase k + m ∧
            index bin (splitL t) < a * jBase k + limA ∧
            index bin (splitR t) < b * jBase k + limB then 1 else 0 := by
  classical
  intro bin
  have hSupp_a : ∀ t1 : Tuple capB a, a * jBase k ≤ index bin t1 := fun t1 => by
    unfold index
    calc a * jBase k = ∑ _j : Fin a, jBase k := by simp
      _ ≤ ∑ j : Fin a, bin (value (t1 j)) := Finset.sum_le_sum fun j _ => hSupp (t1 j)
  have hSupp_b : ∀ t2 : Tuple capB b, b * jBase k ≤ index bin t2 := fun t2 => by
    unfold index
    calc b * jBase k = ∑ _j : Fin b, jBase k := by simp
      _ ≤ ∑ j : Fin b, bin (value (t2 j)) := Finset.sum_le_sum fun j _ => hSupp (t2 j)
  have hsplitEq :
      (∑ t : Tuple capB (a + b),
        if index bin t = (a + b) * jBase k + m ∧
            index bin (splitL t) < a * jBase k + limA ∧
            index bin (splitR t) < b * jBase k + limB then 1 else 0) =
      ∑ t1 : Tuple capB a, ∑ t2 : Tuple capB b,
        if index bin t1 + index bin t2 = (a + b) * jBase k + m ∧
            index bin t1 < a * jBase k + limA ∧
            index bin t2 < b * jBase k + limB then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (tupleSplitEquiv capB a b) _ _ fun t => ?_
    dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
    have hidx : index bin t = index bin (splitL t) + index bin (splitR t) := by
      simp [index, splitL, splitR, Fin.sum_univ_add]
    rw [hidx]
  rw [hsplitEq]
  unfold fullConvN truncFn
  simp_rw [count_tuples, Nat.mod_one, and_true]
  have expand_prod : ∀ x,
      (if x < limA then ∑ t1 : Tuple capB a, if index bin t1 = a * jBase k + x then (1 : ℕ) else 0 else 0) *
      (if m - x < limB then ∑ t2 : Tuple capB b, if index bin t2 = b * jBase k + (m - x) then 1 else 0 else 0) =
      ∑ t1 : Tuple capB a, ∑ t2 : Tuple capB b,
        if x < limA ∧ m - x < limB ∧ index bin t1 = a * jBase k + x ∧
            index bin t2 = b * jBase k + (m - x) then 1 else 0 := by
    intro x
    by_cases h1 : x < limA <;> by_cases h2 : m - x < limB
    · simp only [h1, h2, ↓reduceIte, true_and]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      by_cases ht1 : index bin t1 = a * jBase k + x <;> by_cases ht2 : index bin t2 = b * jBase k + (m - x) <;>
        simp [ht1, ht2]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
  simp_rw [expand_prod]
  rw [Finset.sum_comm]
  trans ∑ t1 : Tuple capB a, ∑ t2 : Tuple capB b, ∑ x ∈ range (m + 1),
      if x < limA ∧ m - x < limB ∧ index bin t1 = a * jBase k + x ∧
          index bin t2 = b * jBase k + (m - x) then 1 else 0
  · refine Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    have ha1 := hSupp_a t1
    have hb1 := hSupp_b t2
    by_cases hcond : index bin t1 + index bin t2 = (a + b) * jBase k + m ∧
        index bin t1 < a * jBase k + limA ∧ index bin t2 < b * jBase k + limB
    · rw [if_pos hcond]
      let x0 := index bin t1 - a * jBase k
      have hx0_mem : x0 ∈ range (m + 1) := mem_range.mpr (by
        have : index bin t1 ≤ (a + b) * jBase k + m - index bin t2 := by omega
        have : (a + b) * jBase k = a * jBase k + b * jBase k := Nat.add_mul ..
        omega)
      rw [Finset.sum_eq_single x0]
      · exact if_pos ⟨by omega, by have := Nat.add_mul a b (jBase k); omega, by omega, by have := Nat.add_mul a b (jBase k); omega⟩
      · intro x _ hne; exact if_neg (by intro ⟨_, _, h1, _⟩; exact hne (by omega))
      · intro hnot; exact absurd hx0_mem hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_le := Nat.lt_succ_iff.mp (mem_range.mp hx)
      exact if_neg (by
        intro ⟨hA, hB, h1, h2⟩
        apply hcond
        refine ⟨?_, by omega, by omega⟩
        have hadd := Nat.add_mul a b (jBase k)
        omega)

theorem pair_trunc_tuple_sum {k s p : ℕ} (hk : k ≤ 4) (hp5 : 5 ≤ p) (hp7 : p ≤ 7)
    (hs : s = stageStride p) (hs_pos : 0 < s) (hs_dvd : s ∣ jBase k)
    (hSupp : ∀ c : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value c))
    (lim4 limR limOut m : ℕ) (hl4 : limOut * s ≤ lim4) (hlR : limOut * s ≤ limR) :
    let bin := logBin (4194304 / 2 ^ k)
    let r := p - 4
    fullConvN (truncFn limOut (coarsenFn s lim4 (stageFn k 4)))
              (truncFn limOut (coarsenFn s limR (stageFn k r))) m =
      ∑ a : Tuple capB 4, ∑ b : Tuple capB r,
        if index bin a / s + index bin b / s = (p * jBase k) / s + m ∧
            index bin a / s < (4 * jBase k) / s + limOut ∧
            index bin b / s < (r * jBase k) / s + limOut then 1 else 0 := by
  classical
  intro bin r
  have hr1 : 1 ≤ r := by omega
  have hr4 : r ≤ 4 := by omega
  have hp_eq : p = 4 + r := by omega
  have hSupp_a : ∀ a : Tuple capB 4, (4 * jBase k) / s ≤ index bin a / s := fun a => by
    refine Nat.div_le_div_right ?_
    unfold index
    calc 4 * jBase k = ∑ _j : Fin 4, jBase k := by simp
      _ ≤ ∑ j : Fin 4, bin (value (a j)) := Finset.sum_le_sum fun j _ => hSupp (a j)
  have hSupp_b : ∀ b : Tuple capB r, (r * jBase k) / s ≤ index bin b / s := fun b => by
    refine Nat.div_le_div_right ?_
    unfold index
    calc r * jBase k = ∑ _j : Fin r, jBase k := by simp
      _ ≤ ∑ j : Fin r, bin (value (b j)) := Finset.sum_le_sum fun j _ => hSupp (b j)
  have hj_add : (4 * jBase k) / s + (r * jBase k) / s = (p * jBase k) / s := by
    have h4 : s ∣ 4 * jBase k := dvd_mul_of_dvd_right hs_dvd 4
    have hr : s ∣ r * jBase k := dvd_mul_of_dvd_right hs_dvd r
    rw [← Nat.add_div_of_dvd_right h4, hp_eq, Nat.add_mul]
  have hL_eq : ∀ x, truncFn limOut (coarsenFn s lim4 (stageFn k 4)) x =
      if x < limOut then ∑ a : Tuple capB 4, if index bin a / s = (4 * jBase k) / s + x then (1 : ℕ) else 0 else 0 := by
    intro x
    unfold truncFn
    split_ifs with hx
    · rw [coarsenStage_trunc_eq hk (by decide) (by decide) hs_dvd hl4 x hx, coarsenCount_tuples hs_pos]
      simp only [Nat.mod_one, and_true]; rfl
    · rfl
  have hR_eq : ∀ y, truncFn limOut (coarsenFn s limR (stageFn k r)) y =
      if y < limOut then ∑ b : Tuple capB r, if index bin b / s = (r * jBase k) / s + y then (1 : ℕ) else 0 else 0 := by
    intro y
    unfold truncFn
    split_ifs with hy
    · rw [coarsenStage_trunc_eq hk hr1 hr4 hs_dvd hlR y hy, coarsenCount_tuples hs_pos]
      simp only [Nat.mod_one, and_true]; rfl
    · rfl
  unfold fullConvN
  simp_rw [hL_eq, hR_eq]
  have expand_prod : ∀ x,
      (if x < limOut then ∑ a : Tuple capB 4, if index bin a / s = (4 * jBase k) / s + x then (1 : ℕ) else 0 else 0) *
      (if m - x < limOut then ∑ b : Tuple capB r, if index bin b / s = (r * jBase k) / s + (m - x) then 1 else 0 else 0) =
      ∑ a : Tuple capB 4, ∑ b : Tuple capB r,
        if x < limOut ∧ m - x < limOut ∧ index bin a / s = (4 * jBase k) / s + x ∧
            index bin b / s = (r * jBase k) / s + (m - x) then 1 else 0 := by
    intro x
    by_cases h1 : x < limOut <;> by_cases h2 : m - x < limOut
    · simp only [h1, h2, ↓reduceIte, true_and]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : index bin a / s = (4 * jBase k) / s + x <;>
        by_cases hb : index bin b / s = (r * jBase k) / s + (m - x) <;>
        simp [ha, hb]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
    · simp only [h1, h2, ↓reduceIte, true_and, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero]
  simp_rw [expand_prod]
  rw [Finset.sum_comm]
  trans ∑ a : Tuple capB 4, ∑ b : Tuple capB r, ∑ x ∈ range (m + 1),
      if x < limOut ∧ m - x < limOut ∧ index bin a / s = (4 * jBase k) / s + x ∧
          index bin b / s = (r * jBase k) / s + (m - x) then 1 else 0
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have ha1 := hSupp_a a
    have hb1 := hSupp_b b
    by_cases hcond : index bin a / s + index bin b / s = (p * jBase k) / s + m ∧
        index bin a / s < (4 * jBase k) / s + limOut ∧ index bin b / s < (r * jBase k) / s + limOut
    · rw [if_pos hcond]
      let x0 := index bin a / s - (4 * jBase k) / s
      have hx0_mem : x0 ∈ range (m + 1) := mem_range.mpr (by omega)
      rw [Finset.sum_eq_single x0]
      · exact if_pos ⟨by omega, by omega, by omega, by omega⟩
      · intro x _ hne; exact if_neg (by intro ⟨_, _, h1, _⟩; exact hne (by omega))
      · intro hnot; exact absurd hx0_mem hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_le := Nat.lt_succ_iff.mp (mem_range.mp hx)
      exact if_neg (by intro ⟨hA, hB, h1, h2⟩; apply hcond; refine ⟨?_, by omega, by omega⟩; rw [h1, h2, ← hj_add]; omega)

def top4OutBits (p : ℕ) : ℕ :=
  match p with
  | 1 => 10 | 2 => 24 | 3 => 26 | 4 => 25 | 5 => 26 | 6 => 25 | 7 => 22 | _ => 15

def top4RawBits (p : ℕ) : ℕ :=
  match p with
  | 2 => 34 | 3 => 34 | 4 => 39 | 5 => 37 | 6 => 37 | _ => 30

private theorem s1Chunks_sound_bits {k bOut : ℕ} (hk : k ≤ 4) (hbOut : bOut ≤ 96)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
          (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hok : (s1Chunks k c1).all (checkHighZeroFast 96 bOut (Kchunk k)) = true) :
    (s1Chunks k c1).length = c1NumChunks k ∧
    (∀ c < c1NumChunks k, (s1Chunks k c1).getD c 0 = packed 96 (Kchunk k) (fun i => truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (c * Kchunk k + i))) ∧
    (∀ m < c1NumChunks k * Kchunk k, stageFn k 1 m < 2 ^ bOut) ∧
    (∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0) ∧
    (∀ x, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = stageFn k 1 x) := by
  have hp1 := scalar_params_ok k hk
  rcases hp1 with ⟨hK1_pos, hK1_le, _⟩
  have hK1_28 : Kchunk k < 2 ^ 28 := hK1_le.trans_lt (by decide)
  have h132_le : 132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k := by
    unfold Kchunk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hSuppK : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k := fun a =>
    ⟨(hSupp a).1, (hSupp a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hk_tail_eq : ∀ c < c1NumChunks k, ∀ i < Kchunk k,
      c1ChunkTiles k c * 2 ^ (19 - k) ≤ i → 132 * 2 ^ (19 - k) ≤ c * Kchunk k + i := by
    intro c hc i hiK hi
    by_cases hct : c + 1 < c1NumChunks k
    · have hblk : c1ChunkTiles k c = c1ChunkBlks k := by unfold c1ChunkTiles; exact if_pos hct
      rw [hblk] at hi; exact absurd (show Kchunk k ≤ i from hi) (not_le.mpr hiK)
    · have hc_eq : c = c1NumChunks k - 1 := by omega
      subst hc_eq
      have hsum_t : (c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1) = 132 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      calc 132 * 2 ^ (19 - k)
          = ((c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1)) * 2 ^ (19 - k) := by rw [hsum_t]
        _ = (c1NumChunks k - 1) * Kchunk k + c1ChunkTiles k (c1NumChunks k - 1) * 2 ^ (19 - k) := by unfold Kchunk; ring
        _ ≤ (c1NumChunks k - 1) * Kchunk k + i := Nat.add_le_add_left hi _
  have hs1_len : (s1Chunks k c1).length = c1NumChunks k := by simp [s1Chunks]
  have hs1_get : ∀ c < c1NumChunks k, (s1Chunks k c1).getD c 0 = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
    intro c hc
    rw [s1Chunks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
      Option.map_some, Option.getD_some]
    exact s1Chunk_eq_packed hk hc hSupp (hc1_row c hc) (hc1_get c hc)
  have hs1_fit : ∀ c < c1NumChunks k, Fits 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
    intro c hc i hiK
    dsimp only
    have hst : stageFn k 1 (c * Kchunk k + i) = ∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i) := by
      simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul]; rw [← Nat.add_assoc, ← sum_oddResidues_count hk]
    rw [hst]
    calc (∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))
        ≤ ∑ _u ∈ range (2 * 2 ^ k), 2 ^ 8 := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hi : i < c1ChunkTiles k c * 2 ^ (19 - k)
          · exact (hc1_fit c hc u (mem_range.mp hu) i hi).le
          · have hge := hk_tail_eq c hc i hiK (by omega); rw [Nat.add_assoc, count_hi_zero (fun a => (hSupp a).2) (by omega)]; exact Nat.zero_le _
      _ = (2 * 2 ^ k) * 2 ^ 8 := by simp
      _ ≤ 32 * 2 ^ 8 := Nat.mul_le_mul_right _ (by rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)
      _ < 2 ^ 96 := by norm_num
  have hs1_lt : ∀ m < c1NumChunks k * Kchunk k, stageFn k 1 m < 2 ^ bOut :=
    all_checkHighZero_sound hbOut hK1_pos hK1_28 hs1_len hs1_get hs1_fit hok
  have hs1_trunc_get : ∀ c < c1NumChunks k,
      (s1Chunks k c1).getD c 0 = packed 96 (Kchunk k) (fun i => truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (c * Kchunk k + i)) := by
    intro c hc
    rw [hs1_get c hc]
    refine pack_congr 96 (Kchunk k) fun i hi => ?_
    have hcm : (c + 1) * Kchunk k ≤ c1NumChunks k * Kchunk k := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hcm; unfold truncFn; rw [if_pos (by omega)]
  have hs1_eq_all : ∀ x, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = stageFn k 1 x := by
    intro x; unfold truncFn; split_ifs with hx
    · rfl
    · simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte]; exact (count_hi_zero (fun a => (hSuppK a).2) (by omega)).symm
  have hs1_zero : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 := by
    intro x hx; unfold truncFn; rw [if_neg (by omega)]
  exact ⟨hs1_len, hs1_trunc_get, hs1_lt, hs1_zero, hs1_eq_all⟩

private theorem runScalarChainTop4_elim (c1 : List (List ℕ)) (P : ScalarOut → Prop)
    (h : ∀ (s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 : List ℕ) (s8_0 : ℕ),
      s1 = s1Chunks 4 c1 →
      s2Raw = chunkSqN 96 (Kchunk 4) (nOutTop4 2 + 1) s1 →
      s2 = truncChunksN 96 (Kchunk 4) (limTop4 2) s2Raw →
      s3Raw = chunkMulN 96 (Kchunk 4) (nOutTop4 3 + 1)
        (truncChunksN 96 (Kchunk 4) (limTop4 3) s2) s1 →
      s3 = truncChunksN 96 (Kchunk 4) (limTop4 3) s3Raw →
      s4Raw = chunkSqN 96 (Kchunk 4) (nOutTop4 4 + 1)
        (truncChunksN 96 (Kchunk 4) (limTop4 4) s2) →
      s4 = truncChunksN 96 (Kchunk 4) (limTop4 4) s4Raw →
      let s4_4 := s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))
      let s4_16 := s4_4.map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))
      let s4_64 := s4_16.map (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))
      let s4_256 := s4_64.map (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
      s5Raw = chunkMulN 96 (Kchunk 4 / 4) (nOutTop4 5 + 1)
        (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) s4_4)
        (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) (coarsenListN 4 (d1Chunk 4) (Kchunk 4) s1)) →
      s5 = truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) s5Raw →
      s6Raw = chunkMulN 96 (Kchunk 4 / 16) (nOutTop4 6 + 1)
        (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) s4_16)
        (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) (coarsenListN 16 (d1Chunk 4) (Kchunk 4) (s2.take 1))) →
      s6 = truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) s6Raw →
      s7Raw = chunkMulN 96 (Kchunk 4 / 64) (nOutTop4 7 + 1)
        (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) s4_64)
        (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) (coarsenListN 64 (d1Chunk 4) (Kchunk 4) s3)) →
      s7 = truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) s7Raw →
      s8_0 = (if nOutTop4 8 = 1 then
          (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8)
            (chunkSqN 96 (Kchunk 4 / 256) (nOutTop4 8)
              (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8) s4_256))).getD 0 0
        else
          (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8)
            (chunkSqN 96 (Kchunk 4 / 256) (nOutTop4 8)
              (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8) s4_256))).getD 0 0 +
          ((truncChunksN 96 (Kchunk 4 / 256) (limTop4 8)
            (chunkSqN 96 (Kchunk 4 / 256) (nOutTop4 8)
              (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8) s4_256))).getD 1 0 <<< (96 * (Kchunk 4 / 256)))) →
      P ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩) :
    P (runScalarChainTop4 c1) := by
  unfold runScalarChainTop4
  dsimp only
  refine bindL_apply _ _ P fun s1 hs1 => ?_
  refine bindL_apply _ _ P fun s2Raw hs2R => ?_
  refine bindL_apply _ _ P fun s2 hs2 => ?_
  refine bindL_apply _ _ P fun s2_3 hs2_3 => ?_
  refine bindL_apply _ _ P fun s3Raw hs3R => ?_
  refine bindL_apply _ _ P fun s3 hs3 => ?_
  refine bindL_apply _ _ P fun s2_4 hs2_4 => ?_
  refine bindL_apply _ _ P fun s4Raw hs4R => ?_
  refine bindL_apply _ _ P fun s4 hs4 => ?_
  refine bindL_apply _ _ P fun s4_4 hs4_4 => ?_
  refine bindL_apply _ _ P fun s4_16 hs4_16 => ?_
  refine bindL_apply _ _ P fun s4_64 hs4_64 => ?_
  refine bindL_apply _ _ P fun s4_256 hs4_256 => ?_
  refine bindL_apply _ _ P fun s5Raw hs5R => ?_
  refine bindL_apply _ _ P fun s5 hs5 => ?_
  refine bindL_apply _ _ P fun s6Raw hs6R => ?_
  refine bindL_apply _ _ P fun s6 hs6 => ?_
  refine bindL_apply _ _ P fun s7Raw hs7R => ?_
  refine bindL_apply _ _ P fun s7 hs7 => ?_
  refine bindL_apply _ _ P fun s8_0 hs8 => ?_
  subst hs2_3 hs2_4 hs4_4 hs4_16 hs4_64 hs4_256
  exact h s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 s8_0
    hs1 hs2R hs2 hs3R hs3 hs4R hs4 hs5R hs5 hs6R hs6 hs7R hs7 hs8

private theorem checkScalarTop4_s14
    (hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + 132 * 2 ^ (19 - 4))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks 4, (c1.getD c []).length = 2 * 2 ^ 4)
    (hc1_fit : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      Fits 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
        (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
          ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    (hc1_get : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
          (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
            ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    {s1 s2Raw s2 s3Raw s3 s4Raw s4 : List ℕ}
    (hs1 : s1 = s1Chunks 4 c1)
    (hs2R : s2Raw = chunkSqN 96 (Kchunk 4) (nOutTop4 2 + 1) s1)
    (hs2 : s2 = truncChunksN 96 (Kchunk 4) (limTop4 2) s2Raw)
    (hs3R : s3Raw = chunkMulN 96 (Kchunk 4) (nOutTop4 3 + 1)
      (truncChunksN 96 (Kchunk 4) (limTop4 3) s2) s1)
    (hs3 : s3 = truncChunksN 96 (Kchunk 4) (limTop4 3) s3Raw)
    (hs4R : s4Raw = chunkSqN 96 (Kchunk 4) (nOutTop4 4 + 1)
      (truncChunksN 96 (Kchunk 4) (limTop4 4) s2))
    (hs4 : s4 = truncChunksN 96 (Kchunk 4) (limTop4 4) s4Raw)
    (hs1_chk : (s1Chunks 4 c1).all (checkHighZeroFast 96 10 (Kchunk 4)) = true)
    (hs2_chk : s2.all (checkHighZeroFast 96 24 (Kchunk 4)) = true)
    (hs2R_chk : s2Raw.all (checkHighZeroFast 96 34 (Kchunk 4)) = true)
    (hs3_chk : s3.all (checkHighZeroFast 96 26 (Kchunk 4)) = true)
    (hs3R_chk : (truncChunksN 96 (Kchunk 4) (limTop4Raw 3) s3Raw).all (checkHighZeroFast 96 34 (Kchunk 4)) = true)
    (hs4_chk : s4.all (checkHighZeroFast 96 25 (Kchunk 4)) = true)
    (hs4R_chk : (truncChunksN 96 (Kchunk 4) (limTop4Raw 4) s4Raw).all (checkHighZeroFast 96 39 (Kchunk 4)) = true) :
    (s1.length = c1NumChunks 4 ∧
     (∀ c < c1NumChunks 4, s1.getD c 0 = packed 96 (Kchunk 4) (fun i => truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) (c * Kchunk 4 + i))) ∧
     (∀ m < c1NumChunks 4 * Kchunk 4, stageFn 4 1 m < 2 ^ 10) ∧
     (∀ x, c1NumChunks 4 * Kchunk 4 ≤ x → truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x = 0) ∧
     (∀ x, truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x = stageFn 4 1 x)) ∧
    (s2.length = nOutTop4 2 ∧
     (∀ c < nOutTop4 2, s2.getD c 0 = packed 96 (KStage 4 2) (fun i => truncFn (limTop4 2) (stageFn 4 2) (c * KStage 4 2 + i))) ∧
     (∀ m < limTop4 2, stageFn 4 2 m < 2 ^ 24) ∧
     (∀ m < (nOutTop4 2 + 1) * KStage 4 2, top4RawFn 2 m < 2 ^ 34)) ∧
    (s3.length = nOutTop4 3 ∧
     (∀ c < nOutTop4 3, s3.getD c 0 = packed 96 (KStage 4 3) (fun i => truncFn (limTop4 3) (stageFn 4 3) (c * KStage 4 3 + i))) ∧
     (∀ m < limTop4 3, stageFn 4 3 m < 2 ^ 26) ∧
     (∀ m < limTop4Raw 3, top4RawFn 3 m < 2 ^ 34)) ∧
    (s4.length = nOutTop4 4 ∧
     (∀ c < nOutTop4 4, s4.getD c 0 = packed 96 (KStage 4 4) (fun i => truncFn (limTop4 4) (stageFn 4 4) (c * KStage 4 4 + i))) ∧
     (∀ m < limTop4 4, stageFn 4 4 m < 2 ^ 25) ∧
     (∀ m < limTop4Raw 4, top4RawFn 4 m < 2 ^ 39)) := by
  have hp1 := scalar_params_ok 4 (by decide)
  have ht4 := top4_params_ok
  rcases hp1 with ⟨hK1_pos, hK1_le, _⟩
  rcases ht4 with ⟨hl32, hl4, _, _, _, _, _, _, _, hcap2, hcap3, hcap4, _, _, _, _,
    _, _, _, hno32, hno42, _, _, _, _, _, _, _, hrl2, hrl3, hrl4, _⟩
  have h132_le : 132 * 2 ^ (19 - 4) ≤ c1NumChunks 4 * Kchunk 4 := by decide
  have hSuppK : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + c1NumChunks 4 * Kchunk 4 := fun a =>
    ⟨(hSupp4 a).1, (hSupp4 a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hn_le_mul : ∀ {K : ℕ}, 0 < K → ∀ lim, lim ≤ nChunks K lim * K := by
    intro K hKp lim
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hKp
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hK2 : KStage 4 2 = Kchunk 4 := Nat.div_one _
  have hK3 : KStage 4 3 = Kchunk 4 := Nat.div_one _
  have hK4 : KStage 4 4 = Kchunk 4 := Nat.div_one _
  have hK1_28 : Kchunk 4 < 2 ^ 28 := hK1_le.trans_lt (by decide)
  have hK2_pos : 0 < KStage 4 2 := hK2.symm ▸ hK1_pos
  have hK3_pos : 0 < KStage 4 3 := hK3.symm ▸ hK1_pos
  have hK4_pos : 0 < KStage 4 4 := hK4.symm ▸ hK1_pos
  have hK2_28 : KStage 4 2 < 2 ^ 28 := hK2.symm ▸ hK1_28
  have hK3_28 : KStage 4 3 < 2 ^ 28 := hK3.symm ▸ hK1_28
  have hK4_28 : KStage 4 4 < 2 ^ 28 := hK4.symm ▸ hK1_28
  -- Stage 1
  have hs1m := s1Chunks_sound_bits (k := 4) (bOut := 10) (by decide) (by decide) hSupp4 hc1_row hc1_fit hc1_get (hs1 ▸ hs1_chk)
  rw [← hs1] at hs1m
  rcases hs1m with ⟨hs1_len, hs1_get, hs1_lt, hs1_zero, hs1_eq_all⟩
  -- Stage 2
  have hn2_eq : nOutTop4 2 = nChunks (KStage 4 2) (limTop4 2) := rfl
  have hs1_get2 : ∀ c < s1.length, s1.getD c 0 = packed 96 (KStage 4 2) (fun i => truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) (c * KStage 4 2 + i)) :=
    fun c hc => by rw [hK2]; exact hs1_get c (hs1_len ▸ hc)
  have hs1_zero2 : ∀ x, s1.length * KStage 4 2 ≤ x → truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x = 0 :=
    fun x hx => hs1_zero x (by rw [hs1_len, hK2] at hx; exact hx)
  have hs1_lt2 : ∀ x < s1.length * KStage 4 2, truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x < 2 ^ 10 := fun x hx => by
    rw [hs1_len, hK2] at hx; dsimp only [truncFn]; rw [if_pos hx]; exact hs1_lt x hx
  have hs2R_len : s2Raw.length = nChunks (KStage 4 2) (limTop4 2) + 1 := by
    rw [hs2R, chunkSqN_len, hn2_eq]
  have hs2R_get : ∀ c < nChunks (KStage 4 2) (limTop4 2) + 1,
      s2Raw.getD c 0 = packed 96 (KStage 4 2) (fun i => fullConvN
        (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1))
        (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1)) (c * KStage 4 2 + i)) := by
    intro c hc
    rw [hs2R, chunkSqN_eq_chunkMulN, ← hK2]
    exact chunkMulN_eq (bf := 10) (bg := 10) (by decide) hK2_pos
      hs1_get2 hs1_get2 hs1_zero2 hs1_zero2 hs1_lt2 hs1_lt2
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn2_eq ▸ hcap2)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn2_eq ▸ hc)
  have hs2m := stageMul_chunks_sound_full (K := KStage 4 2) (lim := limTop4 2) (bf := 10) (bg := 10) (bOut := 24) (bRaw := 34)
    (H := stageFn 4 2)
    hK2_pos hK2_28 (by decide) (by decide) (by decide) (by decide)
    hs1_get2 hs1_get2 hs1_zero2 hs1_zero2 hs1_lt2 hs1_lt2
    (hn2_eq ▸ hcap2)
    (fun m _ => by
      have hfn : truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) = stageFn 4 1 := funext hs1_eq_all
      rw [hfn]
      exact stageFn_add_conv (p := 1) (r := 1) (by decide) hSuppK (by decide) (by decide) (by decide) m)
    hs2R_len hs2R_get (by rw [hK2]; exact hs2R_chk) (by rw [hK2, ← hs2]; exact hs2_chk)
  have hs2' : truncChunksN 96 (KStage 4 2) (limTop4 2) s2Raw = s2 := by rw [hK2, ← hs2]
  rw [← hn2_eq, hs2'] at hs2m
  rcases hs2m with ⟨hs2_get, hs2_lt, hs2_raw_lt⟩
  have hs2_len : s2.length = nOutTop4 2 := by
    rw [hs2, ← hK2, truncChunksN_len, hs2R_len, ← hn2_eq]; exact Nat.min_eq_right (Nat.le_succ _)
  -- Stage 3
  have hn3_eq : nOutTop4 3 = nChunks (KStage 4 3) (limTop4 3) := rfl
  let s2_3 := truncChunksN 96 (KStage 4 3) (limTop4 3) s2
  have hs2_3 := preTrunc_sound (K := KStage 4 3) (limPrev := limTop4 2) (lim := limTop4 3) (bf := 24)
    hK3_pos (by rw [← hn3_eq, hK3, ← hK2]; exact hno32) hl32
    (by rw [hs2_len]; rfl) (by rw [hK3, ← hK2]; exact hs2_get) hs2_lt (by decide)
  have hs1_get3 : ∀ c < s1.length, s1.getD c 0 = packed 96 (KStage 4 3) (fun i => truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) (c * KStage 4 3 + i)) :=
    fun c hc => by rw [hK3]; exact hs1_get c (hs1_len ▸ hc)
  have hs1_zero3 : ∀ x, s1.length * KStage 4 3 ≤ x → truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x = 0 :=
    fun x hx => hs1_zero x (by rw [hs1_len, hK3] at hx; exact hx)
  have hs1_lt3 : ∀ x < s1.length * KStage 4 3, truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) x < 2 ^ 10 := fun x hx => by
    rw [hs1_len, hK3] at hx; dsimp only [truncFn]; rw [if_pos hx]; exact hs1_lt x hx
  have hs3R_len : s3Raw.length = nChunks (KStage 4 3) (limTop4 3) + 1 := by
    rw [hs3R, chunkMulN_len, hn3_eq]
  have hs3R_get : ∀ c < nChunks (KStage 4 3) (limTop4 3) + 1,
      s3Raw.getD c 0 = packed 96 (KStage 4 3) (fun i => fullConvN
        (truncFn (limTop4 3) (stageFn 4 2))
        (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1)) (c * KStage 4 3 + i)) := by
    intro c hc
    rw [hs3R, ← hK3]
    exact chunkMulN_eq (bf := 24) (bg := 10) (by decide) hK3_pos
      (fun c' hc' => hs2_3.2.1 c' (hs2_3.1 ▸ hc')) hs1_get3
      (fun x hx => hs2_3.2.2.1 x (hs2_3.1 ▸ hx)) hs1_zero3
      (fun x hx => hs2_3.2.2.2 x (hs2_3.1 ▸ hx)) hs1_lt3
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn3_eq ▸ hcap3)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn3_eq ▸ hc)
  have hs3m := stageMul_chunks_sound_trunc (K := KStage 4 3) (lim := limTop4 3) (bf := 24) (bg := 10) (bOut := 26) (bRaw := 34)
    (H := stageFn 4 3) (limRaw := limTop4Raw 3)
    hK3_pos hK3_28 (by decide) (by decide) (by decide) (by decide)
    (fun c' hc' => hs2_3.2.1 c' (hs2_3.1 ▸ hc')) hs1_get3
    (fun x hx => hs2_3.2.2.1 x (hs2_3.1 ▸ hx)) hs1_zero3
    (fun x hx => hs2_3.2.2.2 x (hs2_3.1 ▸ hx)) hs1_lt3
    (hn3_eq ▸ hcap3)
    (fun m hm => by
      rw [stageFn_add_conv (p := 2) (r := 1) (by decide) hSuppK (by decide) (by decide) (by decide)]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y _ => hs1_eq_all y) hm (Nat.lt_succ_self m)).symm)
    (hn3_eq ▸ hrl3) hs3R_len hs3R_get (by rw [hK3]; exact hs3R_chk) (by rw [hK3, ← hs3]; exact hs3_chk)
  have hs3' : truncChunksN 96 (KStage 4 3) (limTop4 3) s3Raw = s3 := by rw [hK3, ← hs3]
  rw [← hn3_eq, hs3'] at hs3m
  rcases hs3m with ⟨hs3_get, hs3_lt, hs3_raw_lt⟩
  have hs3_len : s3.length = nOutTop4 3 := by
    rw [hs3, ← hK3, truncChunksN_len, hs3R_len, ← hn3_eq]; exact Nat.min_eq_right (Nat.le_succ _)
  -- Stage 4
  have hn4_eq : nOutTop4 4 = nChunks (KStage 4 4) (limTop4 4) := rfl
  let s2_4 := truncChunksN 96 (KStage 4 4) (limTop4 4) s2
  have hs2_4 := preTrunc_sound (K := KStage 4 4) (limPrev := limTop4 2) (lim := limTop4 4) (bf := 24)
    hK4_pos (by rw [← hn4_eq, hK4, ← hK2]; exact hno42) hl4
    (by rw [hs2_len]; rfl) (by rw [hK4, ← hK2]; exact hs2_get) hs2_lt (by decide)
  have hs4R_len : s4Raw.length = nChunks (KStage 4 4) (limTop4 4) + 1 := by
    rw [hs4R, chunkSqN_len, hn4_eq]
  have hs4R_get : ∀ c < nChunks (KStage 4 4) (limTop4 4) + 1,
      s4Raw.getD c 0 = packed 96 (KStage 4 4) (fun i => fullConvN
        (truncFn (limTop4 4) (stageFn 4 2))
        (truncFn (limTop4 4) (stageFn 4 2)) (c * KStage 4 4 + i)) := by
    intro c hc
    rw [hs4R, chunkSqN_eq_chunkMulN, ← hK4]
    exact chunkMulN_eq (bf := 24) (bg := 24) (by decide) hK4_pos
      (fun c' hc' => hs2_4.2.1 c' (hs2_4.1 ▸ hc'))
      (fun c' hc' => hs2_4.2.1 c' (hs2_4.1 ▸ hc'))
      (fun x hx => hs2_4.2.2.1 x (hs2_4.1 ▸ hx))
      (fun x hx => hs2_4.2.2.1 x (hs2_4.1 ▸ hx))
      (fun x hx => hs2_4.2.2.2 x (hs2_4.1 ▸ hx))
      (fun x hx => hs2_4.2.2.2 x (hs2_4.1 ▸ hx))
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn4_eq ▸ hcap4)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn4_eq ▸ hc)
  have hs4m := stageMul_chunks_sound_trunc (K := KStage 4 4) (lim := limTop4 4) (bf := 24) (bg := 24) (bOut := 25) (bRaw := 39)
    (H := stageFn 4 4) (limRaw := limTop4Raw 4)
    hK4_pos hK4_28 (by decide) (by decide) (by decide) (by decide)
    (fun c' hc' => hs2_4.2.1 c' (hs2_4.1 ▸ hc'))
    (fun c' hc' => hs2_4.2.1 c' (hs2_4.1 ▸ hc'))
    (fun x hx => hs2_4.2.2.1 x (hs2_4.1 ▸ hx))
    (fun x hx => hs2_4.2.2.1 x (hs2_4.1 ▸ hx))
    (fun x hx => hs2_4.2.2.2 x (hs2_4.1 ▸ hx))
    (fun x hx => hs2_4.2.2.2 x (hs2_4.1 ▸ hx))
    (hn4_eq ▸ hcap4)
    (fun m hm => by
      rw [stageFn_add_conv (p := 2) (r := 2) (by decide) hSuppK (by decide) (by decide) (by decide)]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    (hn4_eq ▸ hrl4) hs4R_len hs4R_get (by rw [hK4]; exact hs4R_chk) (by rw [hK4, ← hs4]; exact hs4_chk)
  have hs4' : truncChunksN 96 (KStage 4 4) (limTop4 4) s4Raw = s4 := by rw [hK4, ← hs4]
  rw [← hn4_eq, hs4'] at hs4m
  rcases hs4m with ⟨hs4_get, hs4_lt, hs4_raw_lt⟩
  have hs4_len : s4.length = nOutTop4 4 := by
    rw [hs4, ← hK4, truncChunksN_len, hs4R_len, ← hn4_eq]; exact Nat.min_eq_right (Nat.le_succ _)
  exact ⟨⟨hs1_len, hs1_get, hs1_lt, hs1_zero, hs1_eq_all⟩,
         ⟨hs2_len, hs2_get, hs2_lt, hs2_raw_lt⟩,
         ⟨hs3_len, hs3_get, hs3_lt, hs3_raw_lt⟩,
         ⟨hs4_len, hs4_get, hs4_lt, hs4_raw_lt⟩⟩

private theorem checkScalarTop4_s57
    (hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + 132 * 2 ^ (19 - 4))
    {s1 s2 s3 s4 s5Raw s5 s6Raw s6 s7Raw s7 : List ℕ}
    (hs1_len : s1.length = c1NumChunks 4)
    (hs1_get : ∀ c < c1NumChunks 4, s1.getD c 0 = packed 96 (Kchunk 4) (fun i => truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1) (c * Kchunk 4 + i)))
    (hs1_lt : ∀ m < c1NumChunks 4 * Kchunk 4, stageFn 4 1 m < 2 ^ 10)
    (hs2_len : s2.length = nOutTop4 2)
    (hs2_get : ∀ c < nOutTop4 2, s2.getD c 0 = packed 96 (KStage 4 2) (fun i => truncFn (limTop4 2) (stageFn 4 2) (c * KStage 4 2 + i)))
    (hs2_lt : ∀ m < limTop4 2, stageFn 4 2 m < 2 ^ 24)
    (hs3_len : s3.length = nOutTop4 3)
    (hs3_get : ∀ c < nOutTop4 3, s3.getD c 0 = packed 96 (KStage 4 3) (fun i => truncFn (limTop4 3) (stageFn 4 3) (c * KStage 4 3 + i)))
    (hs3_lt : ∀ m < limTop4 3, stageFn 4 3 m < 2 ^ 26)
    (hs4_len : s4.length = nOutTop4 4)
    (hs4_get : ∀ c < nOutTop4 4, s4.getD c 0 = packed 96 (KStage 4 4) (fun i => truncFn (limTop4 4) (stageFn 4 4) (c * KStage 4 4 + i)))
    (hs4_lt : ∀ m < limTop4 4, stageFn 4 4 m < 2 ^ 25)
    (hs5R : s5Raw = chunkMulN 96 (Kchunk 4 / 4) (nOutTop4 5 + 1)
      (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) (s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))))
      (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) (coarsenListN 4 (d1Chunk 4) (Kchunk 4) s1)))
    (hs5 : s5 = truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) s5Raw)
    (hs6R : s6Raw = chunkMulN 96 (Kchunk 4 / 16) (nOutTop4 6 + 1)
      (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) ((s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))).map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))))
      (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) (coarsenListN 16 (d1Chunk 4) (Kchunk 4) (s2.take 1))))
    (hs6 : s6 = truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) s6Raw)
    (hs7R : s7Raw = chunkMulN 96 (Kchunk 4 / 64) (nOutTop4 7 + 1)
      (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) (((s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))).map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))).map (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))))
      (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) (coarsenListN 64 (d1Chunk 4) (Kchunk 4) s3)))
    (hs7 : s7 = truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) s7Raw)
    (hs5_chk : s5.all (checkHighZeroFast 96 26 (Kchunk 4 / 4)) = true)
    (hs5R_chk : (truncChunksN 96 (Kchunk 4 / 4) (limTop4Raw 5) s5Raw).all (checkHighZeroFast 96 37 (Kchunk 4 / 4)) = true)
    (hs6_chk : s6.all (checkHighZeroFast 96 25 (Kchunk 4 / 16)) = true)
    (hs6R_chk : s6Raw.all (checkHighZeroFast 96 37 (Kchunk 4 / 16)) = true)
    (hs7_chk : s7.all (checkHighZeroFast 96 22 (Kchunk 4 / 64)) = true)
    (hs7R_chk : s7Raw.all (checkHighZeroFast 96 30 (Kchunk 4 / 64)) = true) :
    let s4_256 := (((s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))).map
      (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))).map
      (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))).map
      (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
    (s4_256.length = nOutTop4 4 ∧
     (∀ c < nOutTop4 4, s4_256.getD c 0 = packed 96 (KStage 4 8) (fun i => coarsenFn 256 (limTop4 4) (stageFn 4 4) (c * KStage 4 8 + i))) ∧
     (∀ x < nOutTop4 4 * KStage 4 8, coarsenFn 256 (limTop4 4) (stageFn 4 4) x < 2 ^ 33)) ∧
    ((∀ m < limTop4 5, stageFn 4 5 m < 2 ^ 26) ∧ (∀ m < limTop4Raw 5, top4RawFn 5 m < 2 ^ 37)) ∧
    ((∀ m < limTop4 6, stageFn 4 6 m < 2 ^ 25) ∧ (∀ m < (nChunks (KStage 4 6) (limTop4 6) + 1) * KStage 4 6, top4RawFn 6 m < 2 ^ 37)) ∧
    ((∀ m < limTop4 7, stageFn 4 7 m < 2 ^ 22) ∧ (∀ m < (nChunks (KStage 4 7) (limTop4 7) + 1) * KStage 4 7, top4RawFn 7 m < 2 ^ 30)) := by
  have hp1 := scalar_params_ok 4 (by decide)
  have hp2 := scalar_params_ok2 4 (by decide)
  have ht4 := top4_params_ok
  rcases hp1 with ⟨hK1_pos, hK1_le, _, _, _, _, hjB256, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK5_d, hK6_d, hK7_d, hK8_d, _⟩
  rcases ht4 with ⟨_, _, hl54, hl51, hl64, hl62, hl74, hl73, _,
    _, _, _, hcap5, hcap6, hcap7, _, _, _, _, _, _, hno54, hno51, hno64, hno62, hno74, hno73, _,
    _, _, _, hrl5, _⟩
  have h132_le : 132 * 2 ^ (19 - 4) ≤ c1NumChunks 4 * Kchunk 4 := by decide
  have hSuppK : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + c1NumChunks 4 * Kchunk 4 := fun a =>
    ⟨(hSupp4 a).1, (hSupp4 a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hn_le_mul : ∀ {K : ℕ}, 0 < K → ∀ lim, lim ≤ nChunks K lim * K := by
    intro K hKp lim
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hKp
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hK2 : KStage 4 2 = Kchunk 4 := Nat.div_one _
  have hK3 : KStage 4 3 = Kchunk 4 := Nat.div_one _
  have hK4 : KStage 4 4 = Kchunk 4 := Nat.div_one _
  have hK5 : KStage 4 5 = Kchunk 4 / 4 := rfl
  have hK6 : KStage 4 6 = Kchunk 4 / 16 := rfl
  have hK7 : KStage 4 7 = Kchunk 4 / 64 := rfl
  have hK8 : KStage 4 8 = Kchunk 4 / 256 := rfl
  have hK1_28 : Kchunk 4 < 2 ^ 28 := hK1_le.trans_lt (by decide)
  have hK2_pos : 0 < KStage 4 2 := hK2.symm ▸ hK1_pos
  have hK3_pos : 0 < KStage 4 3 := hK3.symm ▸ hK1_pos
  have hK4_pos : 0 < KStage 4 4 := hK4.symm ▸ hK1_pos
  have hK5_pos : 0 < KStage 4 5 := by rw [hK5]; decide
  have hK6_pos : 0 < KStage 4 6 := by rw [hK6]; decide
  have hK7_pos : 0 < KStage 4 7 := by rw [hK7]; decide
  have hK8_pos : 0 < KStage 4 8 := by rw [hK8]; decide
  have hK5_28 : KStage 4 5 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK6_28 : KStage 4 6 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK7_28 : KStage 4 7 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have h4K5 : 4 * KStage 4 5 = Kchunk 4 := by rw [hK5]; decide
  have h16K6 : 16 * KStage 4 6 = Kchunk 4 := by rw [hK6]; decide
  have h64K7 : 64 * KStage 4 7 = Kchunk 4 := by rw [hK7]; decide
  have h4K6 : 4 * KStage 4 6 = KStage 4 5 := by rw [hK6, hK5]; decide
  have h4K7 : 4 * KStage 4 7 = KStage 4 6 := by rw [hK7, hK6]; decide
  have h4K8 : 4 * KStage 4 8 = KStage 4 7 := by rw [hK8, hK7]; decide
  have hn2_eq : nOutTop4 2 = nChunks (KStage 4 2) (limTop4 2) := rfl
  have hn3_eq : nOutTop4 3 = nChunks (KStage 4 3) (limTop4 3) := rfl
  have hn4_eq : nOutTop4 4 = nChunks (KStage 4 4) (limTop4 4) := rfl
  let s4_4 := s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))
  let s4_16 := s4_4.map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))
  let s4_64 := s4_16.map (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))
  let s4_256 := s4_64.map (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
  have hs4_4_step := coarsenList_step (s := 4) (K := KStage 4 5) (len := nOutTop4 4) (bIn := 25) (bOut := 27)
    (by decide) hK5_pos (by norm_num)
    (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))
    (fun {f} hf => coarsen4N_eq (by decide) hK5_d (by decide) (by norm_num) hf)
    hs4_len (fun c hc => by rw [h4K5, ← hK4]; exact hs4_get c hc)
    (fun x hx => by
      have hl : limTop4 4 ≤ x := by
        calc limTop4 4 ≤ nOutTop4 4 * KStage 4 4 := hn4_eq ▸ hn_le_mul hK4_pos _
          _ = nOutTop4 4 * (4 * KStage 4 5) := by rw [hK4, h4K5]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs4_lt _ hm; exact Nat.two_pow_pos 25)
  have hs4_4_len : s4_4.length = nOutTop4 4 := hs4_4_step.1
  have hs4_4_get : ∀ c < nOutTop4 4,
      s4_4.getD c 0 = packed 96 (KStage 4 5) (fun i => coarsenFn 4 (limTop4 4) (stageFn 4 4) (c * KStage 4 5 + i)) :=
    hs4_4_step.2.1
  have hs4_4_zero : ∀ x, nOutTop4 4 * KStage 4 5 ≤ x → coarsenFn 4 (limTop4 4) (stageFn 4 4) x = 0 := hs4_4_step.2.2.1
  have hs4_4_lt : ∀ x < nOutTop4 4 * KStage 4 5, coarsenFn 4 (limTop4 4) (stageFn 4 4) x < 2 ^ 27 := hs4_4_step.2.2.2
  have hs4_16_step := coarsenList_step (s := 4) (K := KStage 4 6) (len := nOutTop4 4) (bIn := 27) (bOut := 29)
    (by decide) hK6_pos (by norm_num)
    (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))
    (fun {f} hf => coarsen4N_eq (by decide) hK6_d (by decide) (by norm_num) hf)
    hs4_4_len (fun c hc => by rw [h4K6]; exact hs4_4_get c hc)
    (by rw [h4K6]; exact hs4_4_zero) (by rw [h4K6]; exact hs4_4_lt)
  have hs4_16_len : s4_16.length = nOutTop4 4 := hs4_16_step.1
  have hs4_16_get : ∀ c < nOutTop4 4,
      s4_16.getD c 0 = packed 96 (KStage 4 6) (fun i => coarsenFn 16 (limTop4 4) (stageFn 4 4) (c * KStage 4 6 + i)) := by
    intro c hc; rw [hs4_16_step.2.1 c hc]; exact pack_congr 96 (KStage 4 6) fun i _ => coarsenFn_step 4 4 (limTop4 4) (stageFn 4 4) _
  have hs4_16_zero : ∀ x, nOutTop4 4 * KStage 4 6 ≤ x → coarsenFn 16 (limTop4 4) (stageFn 4 4) x = 0 := fun x hx => by
    have h := hs4_16_step.2.2.1 x hx; rwa [coarsenFn_step] at h
  have hs4_16_lt : ∀ x < nOutTop4 4 * KStage 4 6, coarsenFn 16 (limTop4 4) (stageFn 4 4) x < 2 ^ 29 := fun x hx => by
    have h := hs4_16_step.2.2.2 x hx; rwa [coarsenFn_step] at h
  have hs4_64_step := coarsenList_step (s := 4) (K := KStage 4 7) (len := nOutTop4 4) (bIn := 29) (bOut := 31)
    (by decide) hK7_pos (by norm_num)
    (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))
    (fun {f} hf => coarsen4N_eq (by decide) hK7_d (by decide) (by norm_num) hf)
    hs4_16_len (fun c hc => by rw [h4K7]; exact hs4_16_get c hc)
    (by rw [h4K7]; exact hs4_16_zero) (by rw [h4K7]; exact hs4_16_lt)
  have hs4_64_len : s4_64.length = nOutTop4 4 := hs4_64_step.1
  have hs4_64_get : ∀ c < nOutTop4 4,
      s4_64.getD c 0 = packed 96 (KStage 4 7) (fun i => coarsenFn 64 (limTop4 4) (stageFn 4 4) (c * KStage 4 7 + i)) := by
    intro c hc; rw [hs4_64_step.2.1 c hc]; exact pack_congr 96 (KStage 4 7) fun i _ => coarsenFn_step 4 16 (limTop4 4) (stageFn 4 4) _
  have hs4_64_zero : ∀ x, nOutTop4 4 * KStage 4 7 ≤ x → coarsenFn 64 (limTop4 4) (stageFn 4 4) x = 0 := fun x hx => by
    have h := hs4_64_step.2.2.1 x hx; rwa [coarsenFn_step] at h
  have hs4_64_lt : ∀ x < nOutTop4 4 * KStage 4 7, coarsenFn 64 (limTop4 4) (stageFn 4 4) x < 2 ^ 31 := fun x hx => by
    have h := hs4_64_step.2.2.2 x hx; rwa [coarsenFn_step] at h
  have hs4_256_step := coarsenList_step (s := 4) (K := KStage 4 8) (len := nOutTop4 4) (bIn := 31) (bOut := 33)
    (by decide) hK8_pos (by norm_num)
    (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
    (fun {f} hf => coarsen4N_eq (by decide) hK8_d (by decide) (by norm_num) hf)
    hs4_64_len (fun c hc => by rw [h4K8]; exact hs4_64_get c hc)
    (by rw [h4K8]; exact hs4_64_zero) (by rw [h4K8]; exact hs4_64_lt)
  have hs4_256_len : s4_256.length = nOutTop4 4 := hs4_256_step.1
  have hs4_256_get : ∀ c < nOutTop4 4,
      s4_256.getD c 0 = packed 96 (KStage 4 8) (fun i => coarsenFn 256 (limTop4 4) (stageFn 4 4) (c * KStage 4 8 + i)) := by
    intro c hc; rw [hs4_256_step.2.1 c hc]; exact pack_congr 96 (KStage 4 8) fun i _ => coarsenFn_step 4 64 (limTop4 4) (stageFn 4 4) _
  have hs4_256_lt : ∀ x < nOutTop4 4 * KStage 4 8, coarsenFn 256 (limTop4 4) (stageFn 4 4) x < 2 ^ 33 := fun x hx => by
    have h := hs4_256_step.2.2.2 x hx; rwa [coarsenFn_step] at h
  have hs1_4 := coarsenList_step (s := 4) (K := KStage 4 5) (len := c1NumChunks 4) (bIn := 10) (bOut := 12)
    (by decide) hK5_pos (by norm_num)
    (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))
    (fun {f} hf => coarsen4N_eq (by decide) hK5_d (by decide) (by norm_num) hf)
    hs1_len (fun c hc => by rw [h4K5]; exact hs1_get c hc)
    (fun x hx => by rw [h4K5] at hx; unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs1_lt x hm; exact Nat.two_pow_pos 10)
  have hs2_16 := coarsenList_step (s := 16) (K := KStage 4 6) (len := nOutTop4 2) (bIn := 24) (bOut := 28)
    (by decide) hK6_pos (by norm_num)
    (coarsen16N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))
    (fun {f} hf => coarsen16N_eq (by decide) hK6_d (by decide) (by norm_num) hf)
    hs2_len (fun c hc => by rw [h16K6, ← hK2]; exact hs2_get c hc)
    (fun x hx => by
      have hl : limTop4 2 ≤ x := by
        calc limTop4 2 ≤ nOutTop4 2 * KStage 4 2 := hn2_eq ▸ hn_le_mul hK2_pos _
          _ = nOutTop4 2 * (16 * KStage 4 6) := by rw [hK2, h16K6]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs2_lt x hm; exact Nat.two_pow_pos 24)
  have hs3_64 := coarsenList_step (s := 64) (K := KStage 4 7) (len := nOutTop4 3) (bIn := 26) (bOut := 32)
    (by decide) hK7_pos (by norm_num)
    (coarsen64N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))
    (fun {f} hf => coarsen64N_eq (by decide) hK7_d (by decide) (by norm_num) hf)
    hs3_len (fun c hc => by rw [h64K7, ← hK3]; exact hs3_get c hc)
    (fun x hx => by
      have hl : limTop4 3 ≤ x := by
        calc limTop4 3 ≤ nOutTop4 3 * KStage 4 3 := hn3_eq ▸ hn_le_mul hK3_pos _
          _ = nOutTop4 3 * (64 * KStage 4 7) := by rw [hK3, h64K7]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs3_lt x hm; exact Nat.two_pow_pos 26)
  -- Stage 5
  have hn5_eq : nOutTop4 5 = nChunks (KStage 4 5) (limTop4 5) := rfl
  have hs4_4_pt := preTrunc_coarsen_sound (s := 4) (K := KStage 4 5) (len := nOutTop4 4)
    (limPrev := limTop4 4) (lim := limTop4 5) (bf := 27) hK5_pos (by rw [← hn5_eq]; exact hno54)
    (by calc limTop4 5 ≤ nOutTop4 5 * KStage 4 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ nOutTop4 4 * KStage 4 5 := Nat.mul_le_mul_right _ hno54)
    (fun m hm => hs4_4_lt m (by calc m < limTop4 5 := hm
          _ ≤ nOutTop4 5 * KStage 4 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ nOutTop4 4 * KStage 4 5 := Nat.mul_le_mul_right _ hno54))
    (by decide) hs4_4_len hs4_4_get hs4_4_lt
  have hs1_4_pt := preTrunc_coarsen_sound (s := 4) (K := KStage 4 5) (len := c1NumChunks 4)
    (limPrev := c1NumChunks 4 * Kchunk 4) (lim := limTop4 5) (bf := 12) hK5_pos (by rw [← hn5_eq]; exact hno51)
    (by calc limTop4 5 ≤ nOutTop4 5 * KStage 4 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ c1NumChunks 4 * KStage 4 5 := Nat.mul_le_mul_right _ hno51)
    (fun m hm => hs1_4.2.2.2 m (by calc m < limTop4 5 := hm
          _ ≤ nOutTop4 5 * KStage 4 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ c1NumChunks 4 * KStage 4 5 := Nat.mul_le_mul_right _ hno51))
    (by decide) hs1_4.1 hs1_4.2.1 hs1_4.2.2.2
  have hs5R_len : s5Raw.length = nChunks (KStage 4 5) (limTop4 5) + 1 := by
    rw [hs5R, chunkMulN_len, hn5_eq]
  have hs5R_get : ∀ c < nChunks (KStage 4 5) (limTop4 5) + 1,
      s5Raw.getD c 0 = packed 96 (KStage 4 5) (fun i => fullConvN
        (truncFn (limTop4 5) (coarsenFn 4 (limTop4 4) (stageFn 4 4)))
        (truncFn (limTop4 5) (coarsenFn 4 (c1NumChunks 4 * Kchunk 4) (stageFn 4 1))) (c * KStage 4 5 + i)) := by
    intro c hc
    rw [hs5R, ← hK5]
    exact chunkMulN_eq (bf := 27) (bg := 12) (by decide) hK5_pos
      (fun c' hc' => hs4_4_pt.2.1 c' (hs4_4_pt.1 ▸ hc'))
      (fun c' hc' => hs1_4_pt.2.1 c' (hs1_4_pt.1 ▸ hc'))
      (fun x hx => hs4_4_pt.2.2.1 x (hs4_4_pt.1 ▸ hx))
      (fun x hx => hs1_4_pt.2.2.1 x (hs1_4_pt.1 ▸ hx))
      (fun x hx => hs4_4_pt.2.2.2 x (hs4_4_pt.1 ▸ hx))
      (fun x hx => hs1_4_pt.2.2.2 x (hs1_4_pt.1 ▸ hx))
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn5_eq ▸ hcap5)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn5_eq ▸ hc)
  have hs5m := stageMul_chunks_sound_trunc (K := KStage 4 5) (lim := limTop4 5) (bf := 27) (bg := 12) (bOut := 26) (bRaw := 37)
    (H := stageFn 4 5) (limRaw := limTop4Raw 5)
    hK5_pos hK5_28 (by decide) (by decide) (by decide) (by decide)
    (fun c' hc' => hs4_4_pt.2.1 c' (hs4_4_pt.1 ▸ hc'))
    (fun c' hc' => hs1_4_pt.2.1 c' (hs1_4_pt.1 ▸ hc'))
    (fun x hx => hs4_4_pt.2.2.1 x (hs4_4_pt.1 ▸ hx))
    (fun x hx => hs1_4_pt.2.2.1 x (hs1_4_pt.1 ▸ hx))
    (fun x hx => hs4_4_pt.2.2.2 x (hs4_4_pt.1 ▸ hx))
    (fun x hx => hs1_4_pt.2.2.2 x (hs1_4_pt.1 ▸ hx))
    (hn5_eq ▸ hcap5)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 1) (by decide) hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 256) hjB256)
        (limTop4 4) (c1NumChunks 4 * Kchunk 4) (limTop4 5) hl54 hl51 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    (hn5_eq ▸ hrl5) hs5R_len hs5R_get (by rw [hK5]; exact hs5R_chk) (by rw [hK5, ← hs5]; exact hs5_chk)
  have hs5' : truncChunksN 96 (KStage 4 5) (limTop4 5) s5Raw = s5 := by rw [hK5, ← hs5]
  rw [← hn5_eq, hs5'] at hs5m
  rcases hs5m with ⟨_, hs5_lt, hs5_raw_lt⟩
  -- Stage 6
  have hn6_eq : nOutTop4 6 = nChunks (KStage 4 6) (limTop4 6) := rfl
  have hs4_16_pt := preTrunc_coarsen_sound (s := 16) (K := KStage 4 6) (len := nOutTop4 4)
    (limPrev := limTop4 4) (lim := limTop4 6) (bf := 29) hK6_pos (by rw [← hn6_eq]; exact hno64)
    (by calc limTop4 6 ≤ nOutTop4 6 * KStage 4 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutTop4 4 * KStage 4 6 := Nat.mul_le_mul_right _ hno64)
    (fun m hm => hs4_16_lt m (by calc m < limTop4 6 := hm
          _ ≤ nOutTop4 6 * KStage 4 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutTop4 4 * KStage 4 6 := Nat.mul_le_mul_right _ hno64))
    (by decide) hs4_16_len hs4_16_get hs4_16_lt
  have hs2_16_pt := preTrunc_coarsen_sound (s := 16) (K := KStage 4 6) (len := nOutTop4 2)
    (limPrev := limTop4 2) (lim := limTop4 6) (bf := 28) hK6_pos (by rw [← hn6_eq]; exact hno62)
    (by calc limTop4 6 ≤ nOutTop4 6 * KStage 4 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutTop4 2 * KStage 4 6 := Nat.mul_le_mul_right _ hno62)
    (fun m hm => hs2_16.2.2.2 m (by calc m < limTop4 6 := hm
          _ ≤ nOutTop4 6 * KStage 4 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutTop4 2 * KStage 4 6 := Nat.mul_le_mul_right _ hno62))
    (by decide) hs2_16.1 hs2_16.2.1 hs2_16.2.2.2
  have hs6R' : s6Raw = chunkMulN 96 (Kchunk 4 / 16) (nOutTop4 6 + 1)
      (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) ((s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))).map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))))
      (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) (coarsenListN 16 (d1Chunk 4) (Kchunk 4) s2)) := by
    rw [hs6R, truncChunksN_coarsenList16_take_one (by decide : 0 < Kchunk 4 / 16) (by decide : limTop4 6 ≤ Kchunk 4 / 16) s2]
  have hs6R_len : s6Raw.length = nChunks (KStage 4 6) (limTop4 6) + 1 := by
    rw [hs6R', chunkMulN_len, hn6_eq]
  have hs6R_get : ∀ c < nChunks (KStage 4 6) (limTop4 6) + 1,
      s6Raw.getD c 0 = packed 96 (KStage 4 6) (fun i => fullConvN
        (truncFn (limTop4 6) (coarsenFn 16 (limTop4 4) (stageFn 4 4)))
        (truncFn (limTop4 6) (coarsenFn 16 (limTop4 2) (stageFn 4 2))) (c * KStage 4 6 + i)) := by
    intro c hc
    rw [hs6R', ← hK6]
    exact chunkMulN_eq (bf := 29) (bg := 28) (by decide) hK6_pos
      (fun c' hc' => hs4_16_pt.2.1 c' (hs4_16_pt.1 ▸ hc'))
      (fun c' hc' => hs2_16_pt.2.1 c' (hs2_16_pt.1 ▸ hc'))
      (fun x hx => hs4_16_pt.2.2.1 x (hs4_16_pt.1 ▸ hx))
      (fun x hx => hs2_16_pt.2.2.1 x (hs2_16_pt.1 ▸ hx))
      (fun x hx => hs4_16_pt.2.2.2 x (hs4_16_pt.1 ▸ hx))
      (fun x hx => hs2_16_pt.2.2.2 x (hs2_16_pt.1 ▸ hx))
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn6_eq ▸ hcap6)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn6_eq ▸ hc)
  have hs6m := stageMul_chunks_sound_full (K := KStage 4 6) (lim := limTop4 6) (bf := 29) (bg := 28) (bOut := 25) (bRaw := 37)
    (H := stageFn 4 6)
    hK6_pos hK6_28 (by decide) (by decide) (by decide) (by decide)
    (fun c' hc' => hs4_16_pt.2.1 c' (hs4_16_pt.1 ▸ hc'))
    (fun c' hc' => hs2_16_pt.2.1 c' (hs2_16_pt.1 ▸ hc'))
    (fun x hx => hs4_16_pt.2.2.1 x (hs4_16_pt.1 ▸ hx))
    (fun x hx => hs2_16_pt.2.2.1 x (hs2_16_pt.1 ▸ hx))
    (fun x hx => hs4_16_pt.2.2.2 x (hs4_16_pt.1 ▸ hx))
    (fun x hx => hs2_16_pt.2.2.2 x (hs2_16_pt.1 ▸ hx))
    (hn6_eq ▸ hcap6)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 2) (by decide) hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 16 ∣ 256) hjB256)
        (limTop4 4) (limTop4 2) (limTop4 6) hl64 hl62 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    hs6R_len hs6R_get (by rw [hK6]; exact hs6R_chk) (by rw [hK6, ← hs6]; exact hs6_chk)
  have hs6' : truncChunksN 96 (KStage 4 6) (limTop4 6) s6Raw = s6 := by rw [hK6, ← hs6]
  rw [← hn6_eq, hs6'] at hs6m
  rcases hs6m with ⟨_, hs6_lt, hs6_raw_lt⟩
  -- Stage 7
  have hn7_eq : nOutTop4 7 = nChunks (KStage 4 7) (limTop4 7) := rfl
  have hs4_64_pt := preTrunc_coarsen_sound (s := 64) (K := KStage 4 7) (len := nOutTop4 4)
    (limPrev := limTop4 4) (lim := limTop4 7) (bf := 31) hK7_pos (by rw [← hn7_eq]; exact hno74)
    (by calc limTop4 7 ≤ nOutTop4 7 * KStage 4 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutTop4 4 * KStage 4 7 := Nat.mul_le_mul_right _ hno74)
    (fun m hm => hs4_64_lt m (by calc m < limTop4 7 := hm
          _ ≤ nOutTop4 7 * KStage 4 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutTop4 4 * KStage 4 7 := Nat.mul_le_mul_right _ hno74))
    (by decide) hs4_64_len hs4_64_get hs4_64_lt
  have hs3_64_pt := preTrunc_coarsen_sound (s := 64) (K := KStage 4 7) (len := nOutTop4 3)
    (limPrev := limTop4 3) (lim := limTop4 7) (bf := 32) hK7_pos (by rw [← hn7_eq]; exact hno73)
    (by calc limTop4 7 ≤ nOutTop4 7 * KStage 4 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutTop4 3 * KStage 4 7 := Nat.mul_le_mul_right _ hno73)
    (fun m hm => hs3_64.2.2.2 m (by calc m < limTop4 7 := hm
          _ ≤ nOutTop4 7 * KStage 4 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutTop4 3 * KStage 4 7 := Nat.mul_le_mul_right _ hno73))
    (by decide) hs3_64.1 hs3_64.2.1 hs3_64.2.2.2
  have hs7R_len : s7Raw.length = nChunks (KStage 4 7) (limTop4 7) + 1 := by
    rw [hs7R, chunkMulN_len, hn7_eq]
  have hs7R_get : ∀ c < nChunks (KStage 4 7) (limTop4 7) + 1,
      s7Raw.getD c 0 = packed 96 (KStage 4 7) (fun i => fullConvN
        (truncFn (limTop4 7) (coarsenFn 64 (limTop4 4) (stageFn 4 4)))
        (truncFn (limTop4 7) (coarsenFn 64 (limTop4 3) (stageFn 4 3))) (c * KStage 4 7 + i)) := by
    intro c hc
    rw [hs7R, ← hK7]
    exact chunkMulN_eq (bf := 31) (bg := 32) (by decide) hK7_pos
      (fun c' hc' => hs4_64_pt.2.1 c' (hs4_64_pt.1 ▸ hc'))
      (fun c' hc' => hs3_64_pt.2.1 c' (hs3_64_pt.1 ▸ hc'))
      (fun x hx => hs4_64_pt.2.2.1 x (hs4_64_pt.1 ▸ hx))
      (fun x hx => hs3_64_pt.2.2.1 x (hs3_64_pt.1 ▸ hx))
      (fun x hx => hs4_64_pt.2.2.2 x (hs4_64_pt.1 ▸ hx))
      (fun x hx => hs3_64_pt.2.2.2 x (hs3_64_pt.1 ▸ hx))
      (by decide) (by decide) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hn7_eq ▸ hcap7)
        exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      c (hn7_eq ▸ hc)
  have hs7m := stageMul_chunks_sound_full (K := KStage 4 7) (lim := limTop4 7) (bf := 31) (bg := 32) (bOut := 22) (bRaw := 30)
    (H := stageFn 4 7)
    hK7_pos hK7_28 (by decide) (by decide) (by decide) (by decide)
    (fun c' hc' => hs4_64_pt.2.1 c' (hs4_64_pt.1 ▸ hc'))
    (fun c' hc' => hs3_64_pt.2.1 c' (hs3_64_pt.1 ▸ hc'))
    (fun x hx => hs4_64_pt.2.2.1 x (hs4_64_pt.1 ▸ hx))
    (fun x hx => hs3_64_pt.2.2.1 x (hs3_64_pt.1 ▸ hx))
    (fun x hx => hs4_64_pt.2.2.2 x (hs4_64_pt.1 ▸ hx))
    (fun x hx => hs3_64_pt.2.2.2 x (hs3_64_pt.1 ▸ hx))
    (hn7_eq ▸ hcap7)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 3) (by decide) hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 64 ∣ 256) hjB256)
        (limTop4 4) (limTop4 3) (limTop4 7) hl74 hl73 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    hs7R_len hs7R_get (by rw [hK7]; exact hs7R_chk) (by rw [hK7, ← hs7]; exact hs7_chk)
  have hs7' : truncChunksN 96 (KStage 4 7) (limTop4 7) s7Raw = s7 := by rw [hK7, ← hs7]
  rw [← hn7_eq, hs7'] at hs7m
  rcases hs7m with ⟨_, hs7_lt, hs7_raw_lt⟩
  exact ⟨⟨hs4_256_len, hs4_256_get, hs4_256_lt⟩,
    ⟨hs5_lt, fun m hm => by dsimp only [top4RawFn]; exact hs5_raw_lt m hm⟩,
    ⟨hs6_lt, fun m hm => by dsimp only [top4RawFn]; exact hs6_raw_lt m hm⟩,
    ⟨hs7_lt, fun m hm => by dsimp only [top4RawFn]; exact hs7_raw_lt m hm⟩⟩

theorem checkScalarTop4_sound
    (hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + 132 * 2 ^ (19 - 4))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks 4, (c1.getD c []).length = 2 * 2 ^ 4)
    (hc1_fit : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      Fits 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
        (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
          ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    (hc1_get : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
          (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
            ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    (hok : checkScalarTop4 (runScalarChainTop4 c1) = true) :
    (∀ p ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      ∀ m < (if p = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 p),
        stageFn 4 p m < 2 ^ top4OutBits p) ∧
    (∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∀ m < limTop4Raw p, top4RawFn p m < 2 ^ top4RawBits p) ∧
    (truncScalarTop4To4 (runScalarChainTop4 c1)).s8_0 =
      packed 96 (nOutStage 4 8 * KStage 4 8) (fun i => truncFn (limStage 4 8) (stageFn 4 8) i) := by
  have hp1 := scalar_params_ok 4 (by decide)
  have hp2 := scalar_params_ok2 4 (by decide)
  have ht4 := top4_params_ok
  rcases hp1 with ⟨hK1_pos, hK1_le, hK4_le, hK16_le, hK64_le, hK256_le, hjB256, hK256, _, _, _, _, hlim8_pos, hlim8_le, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK8_le16, hK5_d, hK6_d, hK7_d, hK8_d, _⟩
  rcases ht4 with ⟨hl32, hl4, hl54, hl51, hl64, hl62, hl74, hl73, hl84,
    hcap2, hcap3, hcap4, hcap5, hcap6, hcap7, hcap8, hno8_1, hlim8t_pos, hlim8t_le,
    hno32, hno42, hno54, hno51, hno64, hno62, hno74, hno73, hno84,
    hrl2, hrl3, hrl4, hrl5, hrl6, hrl7, ht_lim, ht_raw, hno8_all⟩
  have h132_le : 132 * 2 ^ (19 - 4) ≤ c1NumChunks 4 * Kchunk 4 := by decide
  have hSuppK : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) ∧
      logBin (4194304 / 2 ^ 4) (value a) < jBase 4 + c1NumChunks 4 * Kchunk 4 := fun a =>
    ⟨(hSupp4 a).1, (hSupp4 a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hn_le_mul : ∀ {K : ℕ}, 0 < K → ∀ lim, lim ≤ nChunks K lim * K := by
    intro K hKp lim
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hKp
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hK2 : KStage 4 2 = Kchunk 4 := Nat.div_one _
  have hK3 : KStage 4 3 = Kchunk 4 := Nat.div_one _
  have hK4 : KStage 4 4 = Kchunk 4 := Nat.div_one _
  have hK5 : KStage 4 5 = Kchunk 4 / 4 := rfl
  have hK6 : KStage 4 6 = Kchunk 4 / 16 := rfl
  have hK7 : KStage 4 7 = Kchunk 4 / 64 := rfl
  have hK8 : KStage 4 8 = Kchunk 4 / 256 := rfl
  have hK1_28 : Kchunk 4 < 2 ^ 28 := hK1_le.trans_lt (by decide)
  have hK2_pos : 0 < KStage 4 2 := hK2.symm ▸ hK1_pos
  have hK3_pos : 0 < KStage 4 3 := hK3.symm ▸ hK1_pos
  have hK4_pos : 0 < KStage 4 4 := hK4.symm ▸ hK1_pos
  have hK5_pos : 0 < KStage 4 5 := by rw [hK5]; decide
  have hK6_pos : 0 < KStage 4 6 := by rw [hK6]; decide
  have hK7_pos : 0 < KStage 4 7 := by rw [hK7]; decide
  have hK8_pos : 0 < KStage 4 8 := by rw [hK8]; decide
  have hK2_28 : KStage 4 2 < 2 ^ 28 := hK2.symm ▸ hK1_28
  have hK3_28 : KStage 4 3 < 2 ^ 28 := hK3.symm ▸ hK1_28
  have hK4_28 : KStage 4 4 < 2 ^ 28 := hK4.symm ▸ hK1_28
  have hK5_28 : KStage 4 5 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK6_28 : KStage 4 6 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK7_28 : KStage 4 7 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have h4K5 : 4 * KStage 4 5 = Kchunk 4 := by rw [hK5]; decide
  have h16K6 : 16 * KStage 4 6 = Kchunk 4 := by rw [hK6]; decide
  have h64K7 : 64 * KStage 4 7 = Kchunk 4 := by rw [hK7]; decide
  have h256K8 : 256 * KStage 4 8 = Kchunk 4 := by rw [hK8]; decide
  have h4K6 : 4 * KStage 4 6 = KStage 4 5 := by rw [hK6, hK5]; decide
  have h4K7 : 4 * KStage 4 7 = KStage 4 6 := by rw [hK7, hK6]; decide
  have h4K8 : 4 * KStage 4 8 = KStage 4 7 := by rw [hK8, hK7]; decide
  refine runScalarChainTop4_elim c1 (fun o => checkScalarTop4 o = true →
      (∀ p ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        ∀ m < (if p = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 p),
          stageFn 4 p m < 2 ^ top4OutBits p) ∧
      (∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ),
        ∀ m < limTop4Raw p, top4RawFn p m < 2 ^ top4RawBits p) ∧
      (truncScalarTop4To4 o).s8_0 =
        packed 96 (nOutStage 4 8 * KStage 4 8) (fun i => truncFn (limStage 4 8) (stageFn 4 8) i))
    (fun s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 s8_0
      hs1 hs2R hs2 hs3R hs3 hs4R hs4 hs5R hs5 hs6R hs6 hs7R hs7 hs8 hchk => ?_) hok
  simp only [checkScalarTop4, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_chk, hs2_chk⟩, hs2R_chk⟩, hs3_chk⟩, hs3R_chk⟩,
    hs4_chk⟩, hs4R_chk⟩, hs5_chk⟩, hs5R_chk⟩, hs6_chk⟩, hs6R_chk⟩, hs7_chk⟩, hs7R_chk⟩, hs8_chk⟩
  rcases checkScalarTop4_s14 hSupp4 hc1_row hc1_fit hc1_get hs1 hs2R hs2 hs3R hs3 hs4R hs4
      (hs1 ▸ hs1_chk) hs2_chk hs2R_chk hs3_chk hs3R_chk hs4_chk hs4R_chk with
    ⟨⟨hs1_len, hs1_get, hs1_lt, hs1_zero, hs1_eq_all⟩,
     ⟨hs2_len, hs2_get, hs2_lt, hs2_raw_lt⟩,
     ⟨hs3_len, hs3_get, hs3_lt, hs3_raw_lt⟩,
     ⟨hs4_len, hs4_get, hs4_lt, hs4_raw_lt⟩⟩
  have hn2_eq : nOutTop4 2 = nChunks (KStage 4 2) (limTop4 2) := rfl
  have hn3_eq : nOutTop4 3 = nChunks (KStage 4 3) (limTop4 3) := rfl
  have hn4_eq : nOutTop4 4 = nChunks (KStage 4 4) (limTop4 4) := rfl
  rcases checkScalarTop4_s57 hSupp4 hs1_len hs1_get hs1_lt hs2_len hs2_get hs2_lt
      hs3_len hs3_get hs3_lt hs4_len hs4_get hs4_lt hs5R hs5 hs6R hs6 hs7R hs7
      hs5_chk hs5R_chk hs6_chk hs6R_chk hs7_chk hs7R_chk with
    ⟨⟨hs4_256_len, hs4_256_get, hs4_256_lt⟩,
     ⟨hs5_lt, hs5_raw_lt⟩,
     ⟨hs6_lt, hs6_raw_lt⟩,
     ⟨hs7_lt, hs7_raw_lt⟩⟩
  let s4_256 := (((s4.map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))).map
    (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))).map
    (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))).map
    (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
  -- Stage 8
  have hn8_chunks : nChunks (KStage 4 8) (limTop4 8) = nOutTop4 8 := rfl
  let s4_256_t := truncChunksN 96 (KStage 4 8) (limTop4 8) s4_256
  have hs4_256_pt := preTrunc_coarsen_sound (s := 256) (K := KStage 4 8) (len := nOutTop4 4)
    (limPrev := limTop4 4) (lim := limTop4 8) (bf := 33) hK8_pos
    (by rw [hn8_chunks]; exact hno84)
    (hlim8t_le.trans (Nat.mul_le_mul_right _ hno84))
    (fun m hm => hs4_256_lt m (hm.trans_le (hlim8t_le.trans (Nat.mul_le_mul_right _ hno84))))
    (by decide) hs4_256_len hs4_256_get hs4_256_lt
  have hK8_cap : KStage 4 8 * (2 ^ 33 * 2 ^ 33) < 2 ^ 96 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hcap8
    calc KStage 4 8 = nOutTop4 8 * KStage 4 8 := by rw [hno8_1, Nat.one_mul]
      _ ≤ nOutTop4 8 * KStage 4 8 + 1 := Nat.le_succ _
  have hs8_raw_get : ∀ c < nOutTop4 8,
      (chunkSqN 96 (KStage 4 8) (nOutTop4 8) s4_256_t).getD c 0 =
        packed 96 (KStage 4 8) (fun i => fullConvN
          (truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4)))
          (truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4))) (c * KStage 4 8 + i)) := by
    intro c hc
    rw [chunkSqN_eq_chunkMulN]
    exact chunkMulN_eq (bf := 33) (bg := 33) (by decide) hK8_pos
      (fun c' hc' => hs4_256_pt.2.1 c' (hs4_256_pt.1 ▸ hc'))
      (fun c' hc' => hs4_256_pt.2.1 c' (hs4_256_pt.1 ▸ hc'))
      (fun x hx => hs4_256_pt.2.2.1 x (hs4_256_pt.1 ▸ hx))
      (fun x hx => hs4_256_pt.2.2.1 x (hs4_256_pt.1 ▸ hx))
      (fun x hx => hs4_256_pt.2.2.2 x (hs4_256_pt.1 ▸ hx))
      (fun x hx => hs4_256_pt.2.2.2 x (hs4_256_pt.1 ▸ hx))
      (by decide) (by decide) hK8_cap c hc
  have hs8_fit_raw : ∀ c < nOutTop4 8, Fits 96 (KStage 4 8) (fun i => fullConvN
      (truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4)))
      (truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4))) (c * KStage 4 8 + i)) := by
    intro c hc i hi
    dsimp only; unfold fullConvN
    calc ∑ x ∈ range (c * KStage 4 8 + i + 1), _ ≤ ∑ _x ∈ range (c * KStage 4 8 + i + 1), (2 ^ 33 * 2 ^ 33) := by
          refine Finset.sum_le_sum fun x _ => Nat.mul_le_mul ?_ ?_
          · by_cases hxa : x < s4_256_t.length * KStage 4 8
            · exact (hs4_256_pt.2.2.2 x (hs4_256_pt.1 ▸ hxa)).le
            · rw [hs4_256_pt.2.2.1 x (hs4_256_pt.1 ▸ not_lt.mp hxa)]; exact Nat.zero_le _
          · by_cases hyb : c * KStage 4 8 + i - x < s4_256_t.length * KStage 4 8
            · exact (hs4_256_pt.2.2.2 (c * KStage 4 8 + i - x) (hs4_256_pt.1 ▸ hyb)).le
            · rw [hs4_256_pt.2.2.1 (c * KStage 4 8 + i - x) (hs4_256_pt.1 ▸ not_lt.mp hyb)]; exact Nat.zero_le _
      _ = (c * KStage 4 8 + i + 1) * (2 ^ 33 * 2 ^ 33) := by simp
      _ ≤ (nOutTop4 8 * KStage 4 8 + 1) * (2 ^ 33 * 2 ^ 33) := by
          refine Nat.mul_le_mul_right _ ?_
          calc c * KStage 4 8 + i + 1 ≤ c * KStage 4 8 + KStage 4 8 := by omega
            _ = (c + 1) * KStage 4 8 := by ring
            _ ≤ nOutTop4 8 * KStage 4 8 := Nat.mul_le_mul_right _ hc
            _ ≤ nOutTop4 8 * KStage 4 8 + 1 := Nat.le_succ _
      _ < 2 ^ 96 := hcap8
  have hs8_tr := truncList_eq (by decide : 0 < 96) hK8_pos (lim := limTop4 8)
    (xs := chunkSqN 96 (KStage 4 8) (nOutTop4 8) s4_256_t)
    (by rw [chunkSqN_len, hn8_chunks])
    (fun c hc => hs8_raw_get c (by rw [chunkSqN_len] at hc; exact hc))
    (fun c hc => hs8_fit_raw c (by rw [chunkSqN_len] at hc; exact hc))
  have hs8_fit_one : ∀ i < nOutTop4 8 * KStage 4 8, truncFn (limTop4 8) (stageFn 4 8) i < 2 ^ 96 := by
    intro i hi
    by_cases hm : i < limTop4 8
    · rw [truncFn, if_pos hm, pairStage_conv_eq (r := 4) (by decide) hSuppK (by decide) (by decide) (by decide) hjB256
        (limTop4 4) (limTop4 4) (limTop4 8) hl84 hl84 rfl i hm]
      have hdiv : i / KStage 4 8 < nOutTop4 8 := (Nat.div_lt_iff_lt_mul hK8_pos).mpr hi
      have hmod : i % KStage 4 8 < KStage 4 8 := Nat.mod_lt i hK8_pos
      have heq := hs8_fit_raw (i / KStage 4 8) hdiv (i % KStage 4 8) hmod
      dsimp only at heq; rw [Nat.div_add_mod' i (KStage 4 8)] at heq
      have hfeq := fullConvN_trunc_eq
        (F := coarsenFn 256 (limTop4 4) (stageFn 4 4))
        (G := coarsenFn 256 (limTop4 4) (stageFn 4 4))
        (F' := truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4)))
        (G' := truncFn (limTop4 8) (coarsenFn 256 (limTop4 4) (stageFn 4 4)))
        (fun x hx => by simp only [truncFn, hx, ↓reduceIte])
        (fun y hy => by simp only [truncFn, hy, ↓reduceIte]) hm hm
      rwa [← hfeq]
    · rw [truncFn, if_neg hm]; exact Nat.two_pow_pos 96
  have hs8_eq_top4 : s8_0 = packed 96 (nOutTop4 8 * KStage 4 8) (fun i => truncFn (limTop4 8) (stageFn 4 8) i) := by
    have hk8_1 : truncChunksN 96 (Kchunk 4 / 256) = truncChunksN 96 (KStage 4 8) :=
      congrArg (truncChunksN 96) hK8.symm
    have hk8_2 : chunkSqN 96 (Kchunk 4 / 256) = chunkSqN 96 (KStage 4 8) :=
      congrArg (chunkSqN 96) hK8.symm
    have htr0 := hs8_tr.2 0 (by rw [hn8_chunks, hno8_1]; decide)
    rw [hs8, if_pos hno8_1, hk8_1, hk8_2, htr0, hno8_1, Nat.one_mul]
    refine pack_congr 96 (KStage 4 8) fun i _ => ?_
    rw [Nat.zero_mul, Nat.zero_add]
    unfold truncFn; split_ifs with hm
    · rw [pairStage_conv_eq (r := 4) (by decide) hSuppK (by decide) (by decide) (by decide) hjB256
        (limTop4 4) (limTop4 4) (limTop4 8) hl84 hl84 rfl i hm]
      exact fullConvN_trunc_eq
        (fun x hx => by simp only [truncFn, hx, ↓reduceIte])
        (fun y hy => by simp only [truncFn, hy, ↓reduceIte]) hm hm
    · rfl
  have hs8_lt : ∀ m < limTop4 8, stageFn 4 8 m < 2 ^ 15 := by
    intro m hm
    have hno8_28 : nOutTop4 8 * KStage 4 8 < 2 ^ 28 := by
      rw [hno8_1, Nat.one_mul, hK8]; exact hK256_le.trans_lt (by decide)
    have hb := of_checkHighZeroFast (by decide : 15 ≤ 96) (by decide) hno8_28 hs8_fit_one
      (by rw [← hs8_eq_top4, hK8]; exact hs8_chk) m (hm.trans_le hlim8t_le)
    simpa [truncFn, hm] using hb
  have hs8_trunc_4 : (truncScalarTop4To4 ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩).s8_0 =
      packed 96 (nOutStage 4 8 * KStage 4 8) (fun i => truncFn (limStage 4 8) (stageFn 4 8) i) := by
    dsimp only [truncScalarTop4To4]
    have hno48_1 : nOutStage 4 8 = 1 := hno8_all 4 (by decide)
    have hlim48_le_top : limStage 4 8 ≤ limTop4 8 := by decide
    have hs8_fit_K8 : Fits 96 (KStage 4 8) (fun i => truncFn (limTop4 8) (stageFn 4 8) i) :=
      fun i hi => hs8_fit_one i (by rw [hno8_1, Nat.one_mul]; exact hi)
    rw [hno48_1, Nat.one_mul, ← hK8, hs8_eq_top4, hno8_1, Nat.one_mul,
      truncChunkN_eq (by decide) hs8_fit_K8]
    refine pack_congr 96 (KStage 4 8) fun i _ => ?_
    rw [Nat.zero_mul, Nat.zero_add]
    unfold truncFn; split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h2 (h1.trans_le hlim48_le_top))
  refine ⟨?_, ?_, hs8_trunc_4⟩
  · intro p hp m hm
    rcases Finset.mem_insert.mp hp with rfl | h
    · rw [if_pos rfl] at hm; exact hs1_lt m hm
    · rcases Finset.mem_insert.mp h with rfl | h
      · rw [if_neg (by decide)] at hm; exact hs2_lt m hm
      · rcases Finset.mem_insert.mp h with rfl | h
        · rw [if_neg (by decide)] at hm; exact hs3_lt m hm
        · rcases Finset.mem_insert.mp h with rfl | h
          · rw [if_neg (by decide)] at hm; exact hs4_lt m hm
          · rcases Finset.mem_insert.mp h with rfl | h
            · rw [if_neg (by decide)] at hm; exact hs5_lt m hm
            · rcases Finset.mem_insert.mp h with rfl | h
              · rw [if_neg (by decide)] at hm; exact hs6_lt m hm
              · rcases Finset.mem_insert.mp h with rfl | h
                · rw [if_neg (by decide)] at hm; exact hs7_lt m hm
                · rcases Finset.mem_singleton.mp h with rfl
                  rw [if_neg (by decide)] at hm; exact hs8_lt m hm
  · intro p hp m hm
    rcases Finset.mem_insert.mp hp with rfl | h
    · dsimp only [limTop4Raw] at hm; dsimp only [top4RawBits]; exact hs2_raw_lt m hm
    · rcases Finset.mem_insert.mp h with rfl | h
      · dsimp only [top4RawBits]; exact hs3_raw_lt m hm
      · rcases Finset.mem_insert.mp h with rfl | h
        · dsimp only [top4RawBits]; exact hs4_raw_lt m hm
        · rcases Finset.mem_insert.mp h with rfl | h
          · dsimp only [top4RawBits]; exact hs5_raw_lt m hm
          · rcases Finset.mem_insert.mp h with rfl | h
            · have hn6_eq : nOutTop4 6 = nChunks (KStage 4 6) (limTop4 6) := rfl
              dsimp only [limTop4Raw] at hm; dsimp only [top4RawBits]; exact hs6_raw_lt m (hn6_eq ▸ hm)
            · rcases Finset.mem_singleton.mp h with rfl
              have hn7_eq : nOutTop4 7 = nChunks (KStage 4 7) (limTop4 7) := rfl
              dsimp only [limTop4Raw] at hm; dsimp only [top4RawBits]; exact hs7_raw_lt m (hn7_eq ▸ hm)


end Ap2PowScalarChain
end
