import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseA2Core1

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt transpose_eq)
private theorem orbitReadyGo_eq {f n : ℕ} (hf : 0 < f) (rem : ℕ → ℕ) (hrem : ∀ i < n, rem i < f) :
    ∀ k, (k = 0 ∨ 2 ^ (k - 1) ≤ f) →
      ∀ (v : ℕ → ℕ → ℕ), (∀ i < n, Fits 8 f (v i)) →
      orbitReadyGo (8 * f) (ones (8 * f) n) (packed (8 * f) n rem)
        (mkOrbitTopMasks (8 * f) (ones (8 * f) n) k) k
        (packed (8 * f) n (fun i => packed 8 f (v i))) =
      packed (8 * f) n (fun i => packed 8 f (fun r => v i ((r + f - (rem i % 2 ^ k) % f) % f)))
  | 0, _, v, _ => by
    simp only [mkOrbitTopMasks, orbitReadyGo, pow_zero, Nat.mod_one, Nat.zero_mod, Nat.sub_zero]
    refine pack_congr (8 * f) n fun i _ => pack_congr 8 f fun r hr => ?_
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  | k + 1, hk, v, hv => by
    have hk_le : 2 ^ k ≤ f := by rcases hk with h | h <;> [omega; exact h]
    have hp_pos : 0 < 8 * f := by omega
    have hrem_fit : Fits (8 * f) n rem := fun i hi =>
      (hrem i hi).trans (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have hx_fit : Fits (8 * f) n (fun i => packed 8 f (v i)) := fun i hi => packed_lt 8 f (v i) (hv i hi)
    simp only [mkOrbitTopMasks, orbitReadyGo, force_eq, Nat.add_sub_cancel, Nat.one_shiftLeft]
    let b : ℕ → ℕ := fun i => (rem i >>> k) % 2
    have hb_lt : ∀ i, b i < 2 := fun _ => Nat.mod_lt _ (by decide)
    have htag : (packed (8 * f) n rem >>> k) &&& ones (8 * f) n = packed (8 * f) n b := by
      have h1 : ones (8 * f) n = Low43.HistLanes.mask (8 * f) n 1 := by
        rw [← low_ones_eq, Low43.HistLanes.mask]; simp
      have hk_lt_p : k + 1 ≤ 8 * f := by
        have := Nat.lt_two_pow_self (n := k); omega
      rw [h1]
      have hs := Low43.HistLanes.slice_eq hp_pos k 1 rem hrem_fit (by omega)
      rw [Low43.HistLanes.slice, low_packed_eq, low_packed_eq] at hs
      exact hs
    have hact_mask : (packed (8 * f) n b <<< (8 * f)) - packed (8 * f) n b =
        packed (8 * f) n (fun i => b i * (2 ^ (8 * f) - 1)) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack,
        pack_sub (8 * f) n _ _ (fun i _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))]
      refine pack_congr (8 * f) n fun i _ => by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    let actFn : ℕ → ℕ := fun i => if b i = 1 then packed 8 f (v i) else 0
    have hact_fit : Fits (8 * f) n actFn := fun i hi => by
      dsimp only [actFn]; split_ifs; exact hx_fit i hi; exact Nat.two_pow_pos _
    have hact : packed (8 * f) n (fun i => packed 8 f (v i)) &&&
        ((packed (8 * f) n b <<< (8 * f)) - packed (8 * f) n b) = packed (8 * f) n actFn := by
      rw [hact_mask]
      have hmf : Fits (8 * f) n (fun i => b i * (2 ^ (8 * f) - 1)) := fun i _ => by
        have := hb_lt i
        rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
        · simp [h0, Nat.two_pow_pos]
        · simp [h1, Nat.two_pow_pos]
      rw [packed_and hp_pos _ _ hx_fit hmf]
      refine pack_congr (8 * f) n fun i hi => ?_
      have := hb_lt i
      rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
      · simp [actFn, h0]
      · simp only [actFn, h1, ite_true, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (hx_fit i hi)
    set s := 8 * 2 ^ k
    have hs_le : s ≤ 8 * f := Nat.mul_le_mul_left 8 hk_le
    have htopM : ((ones (8 * f) n <<< s) - ones (8 * f) n) <<< (8 * f - s) =
        packed (8 * f) n (fun _ => (2 ^ s - 1) <<< (8 * f - s)) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ones_eq (8 * f) n hp_pos, Nat.mul_comm _ (2 ^ s), scale_pack,
        pack_sub (8 * f) n _ _ (fun _ _ => by rw [Nat.mul_one]; exact Nat.one_le_pow _ _ (by decide)),
        Nat.mul_comm, scale_pack]
      refine pack_congr (8 * f) n fun _ _ => by rw [Nat.mul_one, Nat.shiftLeft_eq, Nat.mul_comm]
    let topFn : ℕ → ℕ := fun i => actFn i &&& ((2 ^ s - 1) <<< (8 * f - s))
    have htopM_fit : Fits (8 * f) n (fun _ => (2 ^ s - 1) <<< (8 * f - s)) := fun _ _ => by
      dsimp only
      rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← pow_add, show s + (8 * f - s) = 8 * f by omega]
      exact Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have htop : packed (8 * f) n actFn &&& (((ones (8 * f) n <<< s) - ones (8 * f) n) <<< (8 * f - s)) =
        packed (8 * f) n topFn := by
      rw [htopM, packed_and hp_pos _ _ hact_fit htopM_fit]
    have htop_le : ∀ i < n, topFn i ≤ actFn i := fun i _ => Nat.and_le_left
    have hact_le : ∀ i < n, actFn i ≤ packed 8 f (v i) := fun i _ => by
      dsimp only [actFn]; split_ifs <;> omega
    have hsub1 : packed (8 * f) n (fun i => packed 8 f (v i)) - packed (8 * f) n actFn =
        packed (8 * f) n (fun i => packed 8 f (v i) - actFn i) := pack_sub (8 * f) n _ _ hact_le
    have hsub2 : packed (8 * f) n actFn - packed (8 * f) n topFn =
        packed (8 * f) n (fun i => actFn i - topFn i) := pack_sub (8 * f) n _ _ htop_le
    have hshL : packed (8 * f) n (fun i => actFn i - topFn i) <<< s =
        packed (8 * f) n (fun i => (actFn i - topFn i) <<< s) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]
      exact pack_congr (8 * f) n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hshR : packed (8 * f) n topFn >>> (8 * f - s) =
        packed (8 * f) n (fun i => topFn i >>> (8 * f - s)) := by
      have htf : Fits (8 * f) n topFn := fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hact_fit i hi)
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_shiftRight, packed_testBit hp_pos topFn htf (8 * f - s + j),
        packed_testBit hp_pos _ (fun i hi => (Nat.shiftRight_le _ _).trans_lt (htf i hi)) j]
      by_cases hj : j / (8 * f) < n
      · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
        by_cases hjm : j % (8 * f) < s
        · have hdiv_e : (8 * f - s + j) / (8 * f) = j / (8 * f) := by
            have hdm := Nat.div_add_mod j (8 * f)
            have hlt_rem : 8 * f - s + j % (8 * f) < 8 * f := by omega
            have : 8 * f - s + j = (8 * f) * (j / (8 * f)) + (8 * f - s + j % (8 * f)) := by omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
          have hmod_e : (8 * f - s + j) % (8 * f) = 8 * f - s + j % (8 * f) := by
            have hdm := Nat.div_add_mod j (8 * f)
            have hlt_rem : 8 * f - s + j % (8 * f) < 8 * f := by omega
            have : 8 * f - s + j = (8 * f) * (j / (8 * f)) + (8 * f - s + j % (8 * f)) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
          rw [hdiv_e, hmod_e, decide_eq_true hj, Bool.true_and]
        · have hge : s ≤ j % (8 * f) := Nat.le_of_not_lt hjm
          have hr_zero : (topFn (j / (8 * f))).testBit (8 * f - s + j % (8 * f)) = false :=
            Nat.testBit_lt_two_pow ((htf (j / (8 * f)) hj).trans_le
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hr_zero]
          have hmod_lt : (8 * f - s + j) % (8 * f) < 8 * f - s := by
            have hdm := Nat.div_add_mod j (8 * f)
            have hrm := Nat.mod_lt j hp_pos
            have : 8 * f - s + j = (8 * f) * (j / (8 * f) + 1) + (j % (8 * f) - s) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hl_zero : ∀ q, (topFn q).testBit ((8 * f - s + j) % (8 * f)) = false := fun q => by
            dsimp only [topFn]
            rw [Nat.testBit_and, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.and_false]
          rw [hl_zero, Bool.and_false]
      · rw [decide_eq_false hj, Bool.false_and]
        have hge : n ≤ (8 * f - s + j) / (8 * f) :=
          (Nat.le_of_not_lt hj).trans (Nat.div_le_div_right (Nat.le_add_left j _))
        rw [decide_eq_false (by omega), Bool.false_and]
    let v' : ℕ → ℕ → ℕ := fun i r => if b i = 1 then v i ((r + f - 2 ^ k) % f) else v i r
    have hv'_fit : ∀ i < n, Fits 8 f (v' i) := fun i hi r _ => by
      dsimp only [v']; split_ifs; exact hv i hi _ (Nat.mod_lt _ hf); exact hv i hi r (by assumption)
    have hstep : packed (8 * f) n (fun i => packed 8 f (v i) - actFn i) +
        packed (8 * f) n (fun i => (actFn i - topFn i) <<< s) +
        packed (8 * f) n (fun i => topFn i >>> (8 * f - s)) =
        packed (8 * f) n (fun i => packed 8 f (v' i)) := by
      rw [pack_add, pack_add]
      refine pack_congr (8 * f) n fun i hi => ?_
      have := hb_lt i
      rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
      · simp [actFn, topFn, v', h0]
      · simp only [actFn, topFn, v', h1, ite_true, Nat.sub_self, Nat.zero_add]
        exact rot_lane_eq hk_le (v i) (hv i hi)
    rw [htag, hact, htop, hsub1, hsub2, hshL, hshR, hstep]
    have hk_prev : k = 0 ∨ 2 ^ (k - 1) ≤ f := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 1 ≤ k)).trans hk_le)
    rw [orbitReadyGo_eq hf rem hrem k hk_prev v' hv'_fit]
    refine pack_congr (8 * f) n fun i hi => pack_congr 8 f fun r hr => ?_
    have hsplit : rem i % 2 ^ (k + 1) = rem i % 2 ^ k + 2 ^ k * b i := by
      dsimp only [b]; rw [Nat.shiftRight_eq_div_pow, pow_succ]; exact Nat.mod_mul
    dsimp only [v']
    have := hb_lt i
    rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
    · rw [if_neg (by omega), hsplit, h0, Nat.mul_zero, Nat.add_zero]
    · rw [if_pos h1, hsplit, h1, Nat.mul_one]
      congr 1
      have h1' : ((r + f - (rem i % 2 ^ k) % f) % f + f - 2 ^ k) % f =
          (r + 2 * f - ((rem i % 2 ^ k) % f + 2 ^ k)) % f := by
        set a := (rem i % 2 ^ k) % f
        have ha : a < f := Nat.mod_lt _ hf
        by_cases hge : a ≤ r
        · have e1 : (r + f - a) % f = r - a := by
            rw [show r + f - a = (r - a) + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e1]
          have e2 : r - a + f - 2 ^ k = r + 2 * f - (a + 2 ^ k) - f := by omega
          by_cases hge2 : a + 2 ^ k ≤ r + f
          · have : r + 2 * f - (a + 2 ^ k) = (r - a + f - 2 ^ k) + f := by omega
            rw [this, Nat.add_mod_right]
          · omega
        · have e1 : (r + f - a) % f = r + f - a := Nat.mod_eq_of_lt (by omega)
          rw [e1]
          congr 1; omega
      rw [h1']
      set a := (rem i % 2 ^ k) % f
      have ha : a < f := Nat.mod_lt _ hf
      have hmod2 : (rem i % 2 ^ k + 2 ^ k) % f = (a + 2 ^ k) % f := by
        simp only [a, Nat.add_mod, Nat.mod_mod]
      rw [hmod2]
      by_cases hlt2 : a + 2 ^ k < f
      · rw [Nat.mod_eq_of_lt hlt2, show r + 2 * f - (a + 2 ^ k) = (r + f - (a + 2 ^ k)) + f by omega,
          Nat.add_mod_right]
      · have hge2f : f ≤ a + 2 ^ k := by omega
        have hlt2f : a + 2 ^ k - f < f := by omega
        rw [Nat.mod_eq_sub_mod hge2f, Nat.mod_eq_of_lt hlt2f]
        congr 1; omega
theorem orbitReady_eq {f n : ℕ} (hf : 0 < f) (rem : ℕ → ℕ) (hrem : ∀ i < n, rem i < f)
    (v : ℕ → ℕ → ℕ) (hv : ∀ i < n, Fits 8 f (v i)) :
    let k := Nat.log2 f + 1
    orbitReadyGo (8 * f) (ones (8 * f) n) (packed (8 * f) n rem)
      (mkOrbitTopMasks (8 * f) (ones (8 * f) n) k) k
      (packed (8 * f) n (fun i => packed 8 f (v i))) =
    packed (8 * f) n (fun i => packed 8 f (fun r => v i ((r + f - rem i) % f))) := by
  dsimp only
  have hpow : 2 ^ Nat.log2 f ≤ f := Nat.log2_self_le hf.ne'
  rw [orbitReadyGo_eq hf rem hrem (Nat.log2 f + 1) (Or.inr hpow) v hv]
  refine pack_congr (8 * f) n fun i hi => pack_congr 8 f fun r _ => ?_
  have h1 : rem i % 2 ^ (Nat.log2 f + 1) = rem i :=
    Nat.mod_eq_of_lt ((hrem i hi).trans Nat.lt_log2_self)
  rw [h1, Nat.mod_eq_of_lt (hrem i hi)]
def expandBits1to8 (tk opF x : ℕ) : ℕ :=
  force (if 3 ≤ tk then (x ||| (x <<< 28)) &&& (opF * 0x0000000f0000000f) else x) fun x1 =>
  force (if 2 ≤ tk then (x1 ||| (x1 <<< 14)) &&& (opF * 0x0003000300030003) else x1) fun x2 =>
    if 1 ≤ tk then (x2 ||| (x2 <<< 7)) &&& (opF * 0x0101010101010101) else x2
private def expandLane (tk v : ℕ) : ℕ :=
  let x1 := if 3 ≤ tk then (v ||| (v <<< 28)) &&& 0x0000000f0000000f else v
  let x2 := if 2 ≤ tk then (x1 ||| (x1 <<< 14)) &&& 0x0003000300030003 else x1
  if 1 ≤ tk then (x2 ||| (x2 <<< 7)) &&& 0x0101010101010101 else x2
private def expandSpec (tk v : ℕ) : ℕ :=
  (List.range (1 <<< tk)).foldl (fun acc j => acc + (if v.testBit j then 1 <<< (8 * j) else 0)) 0
private theorem expandLane_check :
    (List.range 4).all (fun tk =>
      (List.range (1 <<< (1 <<< tk))).all (fun v =>
        decide (expandLane tk v = expandSpec tk v))) = true := by decide +kernel
private theorem expandSpec_eq (tk v : ℕ) :
    expandSpec tk v = packed 8 (2 ^ tk) (fun j => if v.testBit j then 1 else 0) := by
  have aux : ∀ m acc, (List.range m).foldl
      (fun a j => a + (if v.testBit j then 1 <<< (8 * j) else 0)) acc =
      acc + packed 8 m (fun j => if v.testBit j then 1 else 0) := by
    intro m
    induction m with
    | zero => intro acc; simp [packed, word]
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      unfold packed word
      rw [Finset.sum_range_succ, Nat.one_shiftLeft, pow_mul]
      cases h : v.testBit m <;> simp [h, Nat.add_assoc]
  unfold expandSpec
  rw [aux, Nat.zero_add, Nat.one_shiftLeft]
private theorem expandStep_packed {p n s m : ℕ} (hp : 0 < p) (hm : m < 2 ^ p) (hsp : s < p)
    (v : ℕ → ℕ) (hv : ∀ i < n, v i < 2 ^ (p - s)) :
    ((packed p n v ||| (packed p n v <<< s)) &&& (ones p n * m)) =
      packed p n (fun i => (v i ||| (v i <<< s)) &&& m) := by
  have hv_fit : Fits p n v := fun i hi =>
    (hv i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le p s))
  have hsh : packed p n v <<< s = packed p n (fun i => v i <<< s) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]
    exact pack_congr p n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have hsh_fit : Fits p n (fun i => v i <<< s) := fun i hi => by
    dsimp only
    rw [Nat.shiftLeft_eq]
    calc v i * 2 ^ s < 2 ^ (p - s) * 2 ^ s := Nat.mul_lt_mul_of_pos_right (hv i hi) (Nat.two_pow_pos s)
      _ = 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hsp.le]
  rw [hsh, packed_or' hp hv_fit hsh_fit, constant_eq p n m hp,
    packed_and hp _ _ (fun i hi => Nat.or_lt_two_pow (hv_fit i hi) (hsh_fit i hi)) (fun _ _ => hm)]
theorem expandBits1to8_eq {tk f n : ℕ} (htk : tk < 4) (hf : 9 ≤ f)
    (v : ℕ → ℕ) (hv : ∀ i < n, v i < 2 ^ (2 ^ tk)) :
    expandBits1to8 tk (ones (8 * f) n) (packed (8 * f) n v) =
      packed (8 * f) n (fun i => packed 8 (2 ^ tk) (fun j => if (v i).testBit j then 1 else 0)) := by
  have hp : 72 ≤ 8 * f := by omega
  have hp0 : 0 < 8 * f := by omega
  have hlt_lane : ∀ i < n, v i < 2 ^ 8 := fun i hi =>
    (hv i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by interval_cases tk <;> decide))
  have hstep1 : (if 3 ≤ tk then (packed (8 * f) n v ||| (packed (8 * f) n v <<< 28)) &&&
        (ones (8 * f) n * 0x0000000f0000000f) else packed (8 * f) n v) =
      packed (8 * f) n (fun i => if 3 ≤ tk then (v i ||| (v i <<< 28)) &&& 0x0000000f0000000f else v i) := by
    by_cases h3 : 3 ≤ tk
    · rw [if_pos h3]
      rw [expandStep_packed hp0
        ((by decide : 0x0000000f0000000f < 2 ^ 72).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hp))
        (by omega) v (fun i hi => (hlt_lane i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
      exact pack_congr (8 * f) n fun i _ => by simp [h3]
    · rw [if_neg h3]; exact pack_congr (8 * f) n fun i _ => by simp [h3]
  let w1 : ℕ → ℕ := fun i => if 3 ≤ tk then (v i ||| (v i <<< 28)) &&& 0x0000000f0000000f else v i
  have hw1_lt : ∀ i < n, w1 i < 2 ^ 36 := fun i hi => by
    dsimp only [w1]; split_ifs
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact (hlt_lane i hi).trans (by decide)
  have hstep2 : (if 2 ≤ tk then (packed (8 * f) n w1 ||| (packed (8 * f) n w1 <<< 14)) &&&
        (ones (8 * f) n * 0x0003000300030003) else packed (8 * f) n w1) =
      packed (8 * f) n (fun i => if 2 ≤ tk then (w1 i ||| (w1 i <<< 14)) &&& 0x0003000300030003 else w1 i) := by
    by_cases h2 : 2 ≤ tk
    · rw [if_pos h2]
      rw [expandStep_packed hp0
        ((by decide : 0x0003000300030003 < 2 ^ 72).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hp))
        (by omega) w1 (fun i hi => (hw1_lt i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
      exact pack_congr (8 * f) n fun i _ => by simp [h2]
    · rw [if_neg h2]; exact pack_congr (8 * f) n fun i _ => by simp [h2]
  let w2 : ℕ → ℕ := fun i => if 2 ≤ tk then (w1 i ||| (w1 i <<< 14)) &&& 0x0003000300030003 else w1 i
  have hw2_lt : ∀ i < n, w2 i < 2 ^ 50 := fun i hi => by
    dsimp only [w2]; split_ifs
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact (hw1_lt i hi).trans (by decide)
  unfold expandBits1to8
  rw [force_eq, force_eq, hstep1, hstep2]
  have hstep3 : (if 1 ≤ tk then ((packed (8 * f) n w2 ||| (packed (8 * f) n w2 <<< 7)) &&&
        (ones (8 * f) n * 0x0101010101010101)) else packed (8 * f) n w2) =
      packed (8 * f) n (fun i => expandLane tk (v i)) := by
    by_cases h1 : 1 ≤ tk
    · rw [if_pos h1, expandStep_packed hp0
        ((by decide : 0x0101010101010101 < 2 ^ 72).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hp))
        (by omega) w2 (fun i hi => (hw2_lt i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
      exact pack_congr (8 * f) n fun i _ => by simp [expandLane, w2, w1, h1]
    · rw [if_neg h1]; exact pack_congr (8 * f) n fun i _ => by simp [expandLane, w2, w1, h1]
  rw [hstep3]
  refine pack_congr (8 * f) n fun i hi => ?_
  have hchk1 := List.all_eq_true.mp expandLane_check tk (List.mem_range.mpr htk)
  have hchk2 := List.all_eq_true.mp hchk1 (v i) (List.mem_range.mpr (by simpa only [Nat.one_shiftLeft] using hv i hi))
  exact (of_decide_eq_true hchk2).trans (expandSpec_eq tk (v i))
def sKeep3 : ℕ := (1 <<< 64) - 1
def sMove3 : ℕ := ((1 <<< 64) - 1) <<< 64
def sKeep2 : ℕ := ((1 <<< 32) - 1) * (1 + (1 <<< 512))
def sMove2 : ℕ := (((1 <<< 32) - 1) <<< 32) * (1 + (1 <<< 512))
def sKeep1 : ℕ := ((1 <<< 16) - 1) * (1 + (1 <<< 256) + (1 <<< 512) + (1 <<< 768))
def sMove1 : ℕ := (((1 <<< 16) - 1) <<< 16) * (1 + (1 <<< 256) + (1 <<< 512) + (1 <<< 768))
def sKeep0 : ℕ := 0xff * pat1 128 3
def sMove0 : ℕ := (0xff <<< 8) * pat1 128 3
def scatter8Pre (K k3 m3 k2 m2 k1 m1 k0 m0 x : ℕ) : ℕ :=
  force (if 8 < K then (x &&& k3) ||| ((x &&& m3) <<< 448) else x) fun y1 =>
  force (if 4 < K then (y1 &&& k2) ||| ((y1 &&& m2) <<< 224) else y1) fun y2 =>
  force (if 2 < K then (y2 &&& k1) ||| ((y2 &&& m1) <<< 112) else y2) fun y3 =>
    if 1 < K then (y3 &&& k0) ||| ((y3 &&& m0) <<< 56) else y3
private def scatLane (K v : ℕ) : ℕ :=
  let y1 := if 8 < K then (v &&& sKeep3) ||| ((v &&& sMove3) <<< 448) else v
  let y2 := if 4 < K then (y1 &&& sKeep2) ||| ((y1 &&& sMove2) <<< 224) else y1
  let y3 := if 2 < K then (y2 &&& sKeep1) ||| ((y2 &&& sMove1) <<< 112) else y2
  if 1 < K then (y3 &&& sKeep0) ||| ((y3 &&& sMove0) <<< 56) else y3
private theorem scatLane_bit_check :
    (List.range 14).all (fun K =>
      (List.range K).all (fun m =>
        (List.range 8).all (fun u =>
          decide (scatLane K (1 <<< (8 * m + u)) = 1 <<< (64 * m + u))))) = true := by decide +kernel
private theorem scatLane_zero (K : ℕ) : scatLane K 0 = 0 := by
  unfold scatLane; split_ifs <;> simp
private theorem scatLane_or (K a b : ℕ) : scatLane K (a ||| b) = scatLane K a ||| scatLane K b := by
  have step_or : ∀ (s km mm x y : ℕ), (((x ||| y) &&& km) ||| (((x ||| y) &&& mm) <<< s)) =
      (((x &&& km) ||| ((x &&& mm) <<< s)) ||| ((y &&& km) ||| ((y &&& mm) <<< s))) := fun s km mm x y => by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases x.testBit k <;> cases y.testBit k <;> cases km.testBit k <;> cases decide (s ≤ k) <;>
      cases x.testBit (k - s) <;> cases y.testBit (k - s) <;> cases mm.testBit (k - s) <;> rfl
  unfold scatLane
  by_cases h8 : 8 < K <;> by_cases h4 : 4 < K <;> by_cases h2 : 2 < K <;> by_cases h1 : 1 < K <;>
    simp [h8, h4, h2, h1, step_or]
private theorem scatLane_packed {K : ℕ} (hK : K ≤ 13) (v : ℕ → ℕ) (hv : Fits 8 K v) :
    scatLane K (packed 8 K v) = packed 64 K v := by
  have hbit : ∀ j < 8 * K, scatLane K (2 ^ j) = 2 ^ (64 * (j / 8) + j % 8) := fun j hj => by
    have hm : j / 8 < K := by omega
    have hu : j % 8 < 8 := Nat.mod_lt j (by decide)
    have h1 := List.all_eq_true.mp scatLane_bit_check K (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (j / 8) (List.mem_range.mpr hm)
    have h3 := List.all_eq_true.mp h2 (j % 8) (List.mem_range.mpr hu)
    have h4 := of_decide_eq_true h3
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.div_add_mod] at h4
    exact h4
  have hgen : ∀ N, N ≤ 8 * K → ∀ x < 2 ^ N,
      scatLane K x = ∑ j ∈ range N, if x.testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0 := by
    intro N
    induction N with
    | zero =>
      intro _ x hx
      have hx0 : x = 0 := by omega
      subst hx0; simp [scatLane_zero]
    | succ N ih =>
      intro hN x hx
      set lo := x % 2 ^ N
      have hlo : lo < 2 ^ N := Nat.mod_lt x (Nat.two_pow_pos N)
      have hbitN : x = lo ||| (if x.testBit N then 2 ^ N else 0) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
        by_cases hk : k < N
        · rw [decide_eq_true hk, Bool.true_and]
          split_ifs <;> simp [Nat.testBit_two_pow, show N ≠ k by omega]
        · rw [decide_eq_false hk, Bool.false_and, Bool.false_or]
          by_cases hkN : k = N
          · subst hkN; cases h : x.testBit k <;> simp [h]
          · have hz : x.testBit k = false :=
              Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
            rw [hz]; split_ifs <;> simp [Nat.testBit_two_pow, show N ≠ k by omega]
      conv_lhs => rw [hbitN]
      rw [scatLane_or, ih (by omega) lo hlo, Finset.sum_range_succ]
      have hsum_eq : (∑ j ∈ range N, if lo.testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0) =
          ∑ j ∈ range N, if x.testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < N := mem_range.mp hj
        rw [Nat.testBit_mod_two_pow, decide_eq_true hjlt, Bool.true_and]
      rw [hsum_eq]
      have htop : scatLane K (if x.testBit N then 2 ^ N else 0) =
          if x.testBit N then 2 ^ (64 * (N / 8) + N % 8) else 0 := by
        split_ifs
        · exact hbit N (by omega)
        · exact scatLane_zero K
      rw [htop]
      have hdisj : ∀ (a b : ℕ), (∀ k, a.testBit k = true → b.testBit k = false) → a ||| b = a + b := fun a b h => by
        apply or_eq_add_of_and_zero
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases ha : a.testBit k
        · simp
        · rw [h k ha]; rfl
      apply hdisj
      intro k hk
      split_ifs with htb
      · rw [Nat.testBit_two_pow]
        have hlt_k : k < 64 * (N / 8) + N % 8 := by
          by_contra hge
          have hsum_lt : (∑ j ∈ range N, if x.testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0) <
              2 ^ (64 * (N / 8) + N % 8) := by
            have aux2 : ∀ M, (∑ j ∈ range M, if x.testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0) <
                2 ^ (64 * (M / 8) + M % 8) ∨ M = 0 := by
              intro M
              induction M with
              | zero => exact Or.inr rfl
              | succ M ih2 =>
                left
                rw [Finset.sum_range_succ]
                have hmono_idx : 64 * (M / 8) + M % 8 < 64 * ((M + 1) / 8) + (M + 1) % 8 := by omega
                have h2lt : 2 ^ (64 * (M / 8) + M % 8) + 2 ^ (64 * (M / 8) + M % 8) ≤
                    2 ^ (64 * ((M + 1) / 8) + (M + 1) % 8) := by
                  rw [← Nat.two_mul, ← pow_succ']
                  exact Nat.pow_le_pow_right (by decide : 0 < 2) hmono_idx
                rcases ih2 with hlt | rfl
                · split_ifs <;> omega
                · simp; split_ifs <;> decide
            rcases aux2 N with hlt | rfl
            · exact hlt
            · simp
          have hfalse := Nat.testBit_lt_two_pow (hsum_lt.trans_le
            (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hge)))
          rw [hk] at hfalse; exact Bool.noConfusion hfalse
        have : 64 * (N / 8) + N % 8 ≠ k := by omega
        simp [this]
      · simp
  have hlt_x : packed 8 K v < 2 ^ (8 * K) := packed_lt 8 K v hv
  rw [hgen (8 * K) le_rfl (packed 8 K v) hlt_x]
  have hsum_K : ∀ M ≤ K, (∑ j ∈ range (8 * M), if (packed 8 K v).testBit j then 2 ^ (64 * (j / 8) + j % 8) else 0) =
      packed 64 M v := by
    intro M
    induction M with
    | zero => intro _; simp [packed, word]
    | succ M ih =>
      intro hM
      rw [show 8 * (M + 1) = 8 * M + 8 by omega, Finset.sum_range_add, ih (by omega)]
      conv_rhs => unfold packed word; rw [Finset.sum_range_succ]
      congr 1
      have hstep : ∀ u ∈ range 8, (if (packed 8 K v).testBit (8 * M + u) then
          2 ^ (64 * ((8 * M + u) / 8) + (8 * M + u) % 8) else 0) =
          (if (v M).testBit u then 2 ^ u else 0) * (2 ^ 64) ^ M := fun u hu => by
        have hu' : u < 8 := mem_range.mp hu
        rw [packed_testBit (by decide) v hv (8 * M + u),
          show (8 * M + u) / 8 = M by omega, show (8 * M + u) % 8 = u by omega,
          decide_eq_true (by omega : M < K), Bool.true_and, pow_add, ← pow_mul, Nat.mul_comm 64 M]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
      congr 1
      have hrec : ∀ B (z : ℕ), z < 2 ^ B → (∑ u ∈ range B, if z.testBit u then 2 ^ u else 0) = z := by
        intro B; induction B with
        | zero => intro z hz; simp; omega
        | succ B ihB =>
          intro z hz
          rw [Finset.sum_range_succ]
          have hlo : z % 2 ^ B < 2 ^ B := Nat.mod_lt z (Nat.two_pow_pos B)
          have heq : (∑ u ∈ range B, if z.testBit u then 2 ^ u else 0) =
              ∑ u ∈ range B, if (z % 2 ^ B).testBit u then 2 ^ u else 0 :=
            sum_congr rfl fun u hu => by rw [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hu), Bool.true_and]
          rw [heq, ihB _ hlo]
          by_cases hge : 2 ^ B ≤ z
          · have htb : z.testBit B = true :=
              Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge (by rw [pow_succ'] at hz; omega)
            have hmod : z % 2 ^ B = z - 2 ^ B := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [pow_succ'] at hz; omega)]
            rw [htb, hmod]; simp only [ite_true]; omega
          · have hlt : z < 2 ^ B := by omega
            have htb : z.testBit B = false := Nat.testBit_lt_two_pow hlt
            rw [htb, Nat.mod_eq_of_lt hlt]; simp
      exact hrec 8 (v M) (hv M (by omega))
  exact hsum_K K le_rfl
private theorem scatStep_packed {W n s km mm : ℕ} (hW : 0 < W)
    (v : ℕ → ℕ) (hv : Fits W n v)
    (hkm : km < 2 ^ W) (hmm : mm < 2 ^ W)
    (hfit : ∀ i < n, (v i &&& mm) <<< s < 2 ^ W) :
    ((packed W n v &&& (ones W n * km)) ||| ((packed W n v &&& (ones W n * mm)) <<< s)) =
      packed W n (fun i => (v i &&& km) ||| ((v i &&& mm) <<< s)) := by
  rw [constant_eq W n km hW, constant_eq W n mm hW,
    packed_and hW _ _ hv (fun _ _ => hkm),
    packed_and hW _ _ hv (fun _ _ => hmm)]
  have hsh : packed W n (fun i => v i &&& mm) <<< s = packed W n (fun i => (v i &&& mm) <<< s) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]
    exact pack_congr W n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hsh, packed_or' hW (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hv i hi)) hfit]
private theorem scat_bounds_check :
    (List.range 14).all (fun K =>
      let w := 64 * K
      let lim := 1 <<< w
      let y1_ok := !(8 < K) || (
        (∀ m : Fin 14, m.val < K → ((1 <<< (8 * m.val + 8)) - 1 &&& sMove3) <<< 448 < lim) ∧
        sKeep3 % lim = sKeep3 &&& (lim - 1))
      true) = true := rfl
private theorem scat_stage_chk :
    (List.range 14).all (fun K =>
      (List.range (8 * K)).all (fun j =>
        let z := 1 <<< j
        let y1 := if 8 < K then (z &&& sKeep3) ||| ((z &&& sMove3) <<< 448) else z
        let y2 := if 4 < K then (y1 &&& sKeep2) ||| ((y1 &&& sMove2) <<< 224) else y1
        let y3 := if 2 < K then (y2 &&& sKeep1) ||| ((y2 &&& sMove1) <<< 112) else y2
        let lim := 1 <<< (64 * K)
        decide ((!(8 < K) || ((z &&& sMove3) <<< 448 < lim)) ∧
                (!(4 < K) || ((y1 &&& sMove2) <<< 224 < lim)) ∧
                (!(2 < K) || ((y2 &&& sMove1) <<< 112 < lim)) ∧
                (!(1 < K) || ((y3 &&& sMove0) <<< 56 < lim))))) = true := by decide +kernel
private theorem scat_stage_bounds {K x : ℕ} (hK : K ≤ 13) (hx : x < 2 ^ (8 * K)) :
    let y1 := if 8 < K then (x &&& sKeep3) ||| ((x &&& sMove3) <<< 448) else x
    let y2 := if 4 < K then (y1 &&& sKeep2) ||| ((y1 &&& sMove2) <<< 224) else y1
    let y3 := if 2 < K then (y2 &&& sKeep1) ||| ((y2 &&& sMove1) <<< 112) else y2
    (8 < K → (x &&& sMove3) <<< 448 < 2 ^ (64 * K)) ∧
    (4 < K → (y1 &&& sMove2) <<< 224 < 2 ^ (64 * K)) ∧
    (2 < K → (y2 &&& sMove1) <<< 112 < 2 ^ (64 * K)) ∧
    (1 < K → (y3 &&& sMove0) <<< 56 < 2 ^ (64 * K)) := by
  dsimp only
  have hchk := scat_stage_chk
  have hlin : ∀ (F : ℕ → ℕ), F 0 = 0 → (∀ a b, F (a ||| b) = F a ||| F b) →
      (∀ j < 8 * K, F (1 <<< j) < 2 ^ (64 * K)) → F x < 2 ^ (64 * K) := by
    intro F hF0 hFor hFb
    have aux : ∀ N, N ≤ 8 * K → ∀ z < 2 ^ N, F z < 2 ^ (64 * K) := by
      intro N
      induction N with
      | zero =>
        intro _ z hz
        rw [pow_zero] at hz
        have h0 : z = 0 := by omega
        rw [h0, hF0]
        exact Nat.two_pow_pos _
      | succ N ih =>
        intro hN z hz
        set lo := z % 2 ^ N
        have hlo : lo < 2 ^ N := Nat.mod_lt z (Nat.two_pow_pos N)
        have hsplit : z = lo ||| (if z.testBit N then 1 <<< N else 0) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
          by_cases hk : k < N
          · rw [decide_eq_true hk, Bool.true_and]
            split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ k by omega]
          · rw [decide_eq_false hk, Bool.false_and, Bool.false_or]
            by_cases hkN : k = N
            · subst hkN; cases h : z.testBit k <;> simp [h, Nat.one_shiftLeft]
            · have hz0 : z.testBit k = false :=
                Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              rw [hz0]; split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ k by omega]
        rw [hsplit, hFor]
        apply Nat.or_lt_two_pow (ih (by omega) lo hlo)
        split_ifs
        · exact hFb N (by omega)
        · rw [hF0]; exact Nat.two_pow_pos _
    exact aux (8 * K) le_rfl x hx
  have hstep_or : ∀ (F : ℕ → ℕ) (km mm s : ℕ), (∀ a b, F (a ||| b) = F a ||| F b) →
      ∀ a b, ((F (a ||| b) &&& km) ||| ((F (a ||| b) &&& mm) <<< s)) =
             ((F a &&& km) ||| ((F a &&& mm) <<< s)) ||| ((F b &&& km) ||| ((F b &&& mm) <<< s)) := by
    intro F km mm s hF a b; rw [hF]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases (F a).testBit k <;> cases (F b).testBit k <;> cases km.testBit k <;>
      cases decide (s ≤ k) <;> cases (F a).testBit (k - s) <;> cases (F b).testBit (k - s) <;> cases mm.testBit (k - s) <;> rfl
  have hmv_or : ∀ (F : ℕ → ℕ) (mm s : ℕ), (∀ a b, F (a ||| b) = F a ||| F b) →
      ∀ a b, ((F (a ||| b) &&& mm) <<< s) = ((F a &&& mm) <<< s) ||| ((F b &&& mm) <<< s) := by
    intro F mm s hF a b; rw [hF]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases decide (s ≤ k) <;> cases (F a).testBit (k - s) <;> cases (F b).testBit (k - s) <;> cases mm.testBit (k - s) <;> rfl
  let F1 : ℕ → ℕ := fun z => if 8 < K then (z &&& sKeep3) ||| ((z &&& sMove3) <<< 448) else z
  let F2 : ℕ → ℕ := fun z => if 4 < K then (F1 z &&& sKeep2) ||| ((F1 z &&& sMove2) <<< 224) else F1 z
  let F3 : ℕ → ℕ := fun z => if 2 < K then (F2 z &&& sKeep1) ||| ((F2 z &&& sMove1) <<< 112) else F2 z
  have hF1_or : ∀ a b, F1 (a ||| b) = F1 a ||| F1 b := fun a b => by
    dsimp only [F1]; split_ifs; exact hstep_or id sKeep3 sMove3 448 (fun _ _ => rfl) a b; rfl
  have hF2_or : ∀ a b, F2 (a ||| b) = F2 a ||| F2 b := fun a b => by
    dsimp only [F2]; split_ifs; exact hstep_or F1 sKeep2 sMove2 224 hF1_or a b; exact hF1_or a b
  have hF3_or : ∀ a b, F3 (a ||| b) = F3 a ||| F3 b := fun a b => by
    dsimp only [F3]; split_ifs; exact hstep_or F2 sKeep1 sMove1 112 hF2_or a b; exact hF2_or a b
  have hKmem : K ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hKall := List.all_eq_true.mp hchk K hKmem
  refine ⟨fun h8 => ?_, fun h4 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · apply hlin (fun z => (z &&& sMove3) <<< 448) (by simp) (hmv_or id sMove3 448 (fun _ _ => rfl))
    intro j hj
    have hjc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj))
    simpa [h8, Nat.one_shiftLeft] using hjc.1
  · apply hlin (fun z => (F1 z &&& sMove2) <<< 224)
      (by dsimp only [F1]; split_ifs <;> simp) (hmv_or F1 sMove2 224 hF1_or)
    intro j hj
    have hjc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj))
    simpa [F1, h4, Nat.one_shiftLeft] using hjc.2.1
  · apply hlin (fun z => (F2 z &&& sMove1) <<< 112)
      (by dsimp only [F2, F1]; split_ifs <;> simp) (hmv_or F2 sMove1 112 hF2_or)
    intro j hj
    have hjc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj))
    simpa [F2, F1, h2, Nat.one_shiftLeft] using hjc.2.2.1
  · apply hlin (fun z => (F3 z &&& sMove0) <<< 56)
      (by dsimp only [F3, F2, F1]; split_ifs <;> simp) (hmv_or F3 sMove0 56 hF3_or)
    intro j hj
    have hjc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj))
    simpa [F3, F2, F1, h1, Nat.one_shiftLeft] using hjc.2.2.2
private theorem and_trunc_eq {a m W : ℕ} (ha : a < 2 ^ W) :
    a &&& (m &&& ((1 <<< W) - 1)) = a &&& m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < W
  · simp [hk]
  · have hz := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)))
    simp [hz]
theorem scatter8Pre_eq {W K n : ℕ} (hWpos : 0 < W) (hK : K ≤ 13) (hW : 64 * K ≤ W)
    (v : ℕ → ℕ → ℕ) (hv : ∀ i < n, Fits 8 K (v i)) :
    let opW := ones W n
    let trunc := (1 <<< W) - 1
    scatter8Pre K (opW * (sKeep3 &&& trunc)) (opW * (sMove3 &&& trunc))
      (opW * (sKeep2 &&& trunc)) (opW * (sMove2 &&& trunc))
      (opW * (sKeep1 &&& trunc)) (opW * (sMove1 &&& trunc))
      (opW * (sKeep0 &&& trunc)) (opW * (sMove0 &&& trunc))
      (packed W n (fun i => packed 8 K (v i))) =
      packed W n (fun i => packed 64 K (v i)) := by
  dsimp only
  set trunc := (1 <<< W) - 1
  have htr_lt : ∀ m, m &&& trunc < 2 ^ W := fun m =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by dsimp only [trunc]; rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide))
  have hpow64 : 2 ^ (64 * K) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide : 0 < 2) hW
  have h0_lt : ∀ i < n, packed 8 K (v i) < 2 ^ (8 * K) := fun i hi => packed_lt 8 K (v i) (hv i hi)
  have h0_fit : Fits W n (fun i => packed 8 K (v i)) := fun i hi =>
    (h0_lt i hi).trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 * K ≤ 64 * K)).trans hpow64)
  let f1 : ℕ → ℕ := fun i =>
    if 8 < K then (packed 8 K (v i) &&& sKeep3) ||| ((packed 8 K (v i) &&& sMove3) <<< 448)
    else packed 8 K (v i)
  have hf1_fit : Fits W n f1 := fun i hi => by
    dsimp only [f1]; split_ifs with h8
    · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (h0_fit i hi))
        (((scat_stage_bounds hK (h0_lt i hi)).1 h8).trans_le hpow64)
    · exact h0_fit i hi
  have hs1 : (if 8 < K then (packed W n (fun i => packed 8 K (v i)) &&& (ones W n * (sKeep3 &&& trunc))) |||
        ((packed W n (fun i => packed 8 K (v i)) &&& (ones W n * (sMove3 &&& trunc))) <<< 448)
      else packed W n (fun i => packed 8 K (v i))) = packed W n f1 := by
    by_cases h8 : 8 < K
    · rw [if_pos h8]
      rw [scatStep_packed hWpos _ h0_fit (htr_lt _) (htr_lt _) (fun i hi => by
        rw [and_trunc_eq (h0_fit i hi)]; exact ((scat_stage_bounds hK (h0_lt i hi)).1 h8).trans_le hpow64)]
      refine pack_congr W n fun i hi => by
        dsimp only [f1]; rw [if_pos h8, and_trunc_eq (h0_fit i hi), and_trunc_eq (h0_fit i hi)]
    · rw [if_neg h8]; exact pack_congr W n fun i _ => by simp [f1, h8]
  let f2 : ℕ → ℕ := fun i => if 4 < K then (f1 i &&& sKeep2) ||| ((f1 i &&& sMove2) <<< 224) else f1 i
  have hf2_fit : Fits W n f2 := fun i hi => by
    dsimp only [f2]; split_ifs with h4
    · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (hf1_fit i hi))
        (((scat_stage_bounds hK (h0_lt i hi)).2.1 h4).trans_le hpow64)
    · exact hf1_fit i hi
  have hs2 : (if 4 < K then (packed W n f1 &&& (ones W n * (sKeep2 &&& trunc))) |||
        ((packed W n f1 &&& (ones W n * (sMove2 &&& trunc))) <<< 224)
      else packed W n f1) = packed W n f2 := by
    by_cases h4 : 4 < K
    · rw [if_pos h4]
      rw [scatStep_packed hWpos _ hf1_fit (htr_lt _) (htr_lt _) (fun i hi => by
        rw [and_trunc_eq (hf1_fit i hi)]; exact ((scat_stage_bounds hK (h0_lt i hi)).2.1 h4).trans_le hpow64)]
      refine pack_congr W n fun i hi => by
        dsimp only [f2]; rw [if_pos h4, and_trunc_eq (hf1_fit i hi), and_trunc_eq (hf1_fit i hi)]
    · rw [if_neg h4]; exact pack_congr W n fun i _ => by simp [f2, h4]
  let f3 : ℕ → ℕ := fun i => if 2 < K then (f2 i &&& sKeep1) ||| ((f2 i &&& sMove1) <<< 112) else f2 i
  have hf3_fit : Fits W n f3 := fun i hi => by
    dsimp only [f3]; split_ifs with h2
    · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (hf2_fit i hi))
        (((scat_stage_bounds hK (h0_lt i hi)).2.2.1 h2).trans_le hpow64)
    · exact hf2_fit i hi
  have hs3 : (if 2 < K then (packed W n f2 &&& (ones W n * (sKeep1 &&& trunc))) |||
        ((packed W n f2 &&& (ones W n * (sMove1 &&& trunc))) <<< 112)
      else packed W n f2) = packed W n f3 := by
    by_cases h2 : 2 < K
    · rw [if_pos h2]
      rw [scatStep_packed hWpos _ hf2_fit (htr_lt _) (htr_lt _) (fun i hi => by
        rw [and_trunc_eq (hf2_fit i hi)]; exact ((scat_stage_bounds hK (h0_lt i hi)).2.2.1 h2).trans_le hpow64)]
      refine pack_congr W n fun i hi => by
        dsimp only [f3]; rw [if_pos h2, and_trunc_eq (hf2_fit i hi), and_trunc_eq (hf2_fit i hi)]
    · rw [if_neg h2]; exact pack_congr W n fun i _ => by simp [f3, h2]
  unfold scatter8Pre
  rw [force_eq, force_eq, force_eq, hs1, hs2, hs3]
  have hs4 : (if 1 < K then (packed W n f3 &&& (ones W n * (sKeep0 &&& trunc))) |||
        ((packed W n f3 &&& (ones W n * (sMove0 &&& trunc))) <<< 56)
      else packed W n f3) = packed W n (fun i => scatLane K (packed 8 K (v i))) := by
    by_cases h1 : 1 < K
    · rw [if_pos h1]
      rw [scatStep_packed hWpos _ hf3_fit (htr_lt _) (htr_lt _) (fun i hi => by
        rw [and_trunc_eq (hf3_fit i hi)]; exact ((scat_stage_bounds hK (h0_lt i hi)).2.2.2 h1).trans_le hpow64)]
      refine pack_congr W n fun i hi => by
        dsimp only [scatLane, f3, f2, f1]
        rw [if_pos h1, and_trunc_eq (hf3_fit i hi), and_trunc_eq (hf3_fit i hi)]
    · rw [if_neg h1]; exact pack_congr W n fun i _ => by simp [scatLane, f3, f2, f1, h1]
  rw [hs4]
  exact pack_congr W n fun i hi => scatLane_packed hK (v i) (hv i hi)
def groupGMP (f b hits out x r : ℕ) : ℕ :=
  force ((x >>> r) &&& hits) fun sel =>
    (repeatBits f b sel >>> (f * b - f)) &&& out
def localCount (f u len r : ℕ) : ℕ :=
  ((range len).filter (fun t => oddLive (u + t) && decide (t % f = r))).card
theorem localCount_le {f u len r : ℕ} (hf : 0 < f) : localCount f u len r ≤ (len + f - 1) / f := by
  unfold localCount
  set S := (range len).filter (fun t => oddLive (u + t) && decide (t % f = r))
  set Q := (len + f - 1) / f
  have hle : S.card ≤ (range Q).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / f)
    · intro t ht
      have htl : t < len := mem_range.mp (mem_filter.mp ht).1
      refine mem_range.mpr ((Nat.div_lt_iff_lt_mul hf).mpr ?_)
      have hdm := Nat.div_add_mod (len + f - 1) f
      have hrm := Nat.mod_lt (len + f - 1) hf
      rw [Nat.mul_comm f] at hdm
      dsimp only [Q]; omega
    · intro x hx y hy hdiv
      have hx' := of_decide_eq_true (Bool.and_eq_true_iff.mp (mem_filter.mp hx).2).2
      have hy' := of_decide_eq_true (Bool.and_eq_true_iff.mp (mem_filter.mp hy).2).2
      have dx := Nat.div_add_mod x f
      have dy := Nat.div_add_mod y f
      dsimp only at hdiv
      rw [hdiv, hx', ← hy'] at dx
      omega
  rwa [Finset.card_range] at hle
theorem localCount_rot_eq {f u len r : ℕ} (hf : 0 < f) (hr : r < f) :
    localCount f u len ((r + f - u % f) % f) = oddCellCount f u len r := by
  unfold localCount oddCellCount
  congr 1
  ext t
  simp only [mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hu : u % f < f := Nat.mod_lt u hf
  have ht : t % f < f := Nat.mod_lt t hf
  rw [Nat.add_mod]
  constructor
  · intro h
    rw [h]
    have h1 : (u % f + (r + f - u % f) % f) % f = (u % f + (r + f - u % f)) % f := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, show u % f + (r + f - u % f) = r + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro h
    have h1 : (t % f + u % f) % f = r := by rwa [Nat.add_comm] at h
    by_cases hle : u % f ≤ r
    · have e : (r + f - u % f) % f = r - u % f := by
        rw [show r + f - u % f = (r - u % f) + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e]
      by_cases hs : t % f + u % f < f
      · rw [Nat.mod_eq_of_lt hs] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · have e : (r + f - u % f) % f = r + f - u % f := Nat.mod_eq_of_lt (by omega)
      rw [e]
      by_cases hs : t % f + u % f < f
      · rw [Nat.mod_eq_of_lt hs] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
theorem groupGMP_eq {W f b K n r : ℕ} (hf : 3 ≤ f) (hb : 0 < b) (hKpos : 0 < K)
    (h8K : 8 * K < f) (hlast : 8 * (K - 1) + r < f) (hW : f * b ≤ W) (hb128 : b < 128)
    (u len : ℕ → ℕ) (hlen : ∀ i < n, len i ≤ f * b) :
    let opW := ones W n
    let pat := repeatBits f b opW
    let hits := pat * ones 8 K
    let out := opW * ((1 <<< (8 * K)) - 1)
    groupGMP f b hits out (packed W n (fun i => oddPayload (u i) (len i))) r =
      packed W n (fun i => packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r))) := by
  dsimp only
  unfold groupGMP
  rw [force_eq]
  have hf_pos : 0 < f := by omega
  have hW_pos : 0 < W := by nlinarith
  have hfb_pos : 0 < f * b := Nat.mul_pos hf_pos hb
  have hpat_eq : repeatBits f b (ones W n) = packed W n (fun _ => ones f b) := by
    rw [Low43.CommonBands.repeat_eq f b _ hf_pos, low_ones_eq, constant_eq W n (ones f b) hW_pos]
  have hones8K_lt : ones 8 K < 2 ^ (8 * K) := by
    rw [ones_eq 8 K (by decide)]
    exact packed_lt 8 K _ (fun _ _ => by decide)
  have hhits_pack : ones f b * ones 8 K = packed f b (fun _ => packed 8 K (fun _ => 1)) := by
    rw [ones_eq f b hf_pos, ones_eq 8 K (by decide), Nat.mul_comm, scale_pack]
    exact pack_congr f b fun _ _ => Nat.mul_one _
  have hhits_lane_lt : ones f b * ones 8 K < 2 ^ (f * b) := by
    rw [hhits_pack]
    exact packed_lt f b _ (fun _ _ =>
      (packed_lt 8 K _ (fun _ _ => by decide)).trans (Nat.pow_lt_pow_right (by decide) h8K))
  have hhits_eq : repeatBits f b (ones W n) * ones 8 K = packed W n (fun _ => ones f b * ones 8 K) := by
    rw [hpat_eq, Nat.mul_comm, scale_pack]
    exact pack_congr W n fun _ _ => Nat.mul_comm _ _
  have hpay_fit : Fits W n (fun i => oddPayload (u i) (len i)) := fun i hi =>
    (oddPayload_lt (u i) (len i)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ((hlen i hi).trans hW))
  let selFn : ℕ → ℕ := fun i => (oddPayload (u i) (len i) >>> r) &&& (ones f b * ones 8 K)
  have hsel_eq : (packed W n (fun i => oddPayload (u i) (len i)) >>> r) &&&
      (repeatBits f b (ones W n) * ones 8 K) = packed W n selFn := by
    rw [hhits_eq]
    have hhf : Fits W n (fun _ => ones f b * ones 8 K) := fun _ _ =>
      hhits_lane_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
    have hsf : Fits W n selFn := fun i hi => Nat.lt_of_le_of_lt Nat.and_le_right (hhf i hi)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, packed_testBit hW_pos _ hpay_fit (r + k),
      packed_testBit hW_pos _ hhf k, packed_testBit hW_pos _ hsf k]
    by_cases hi : k / W < n
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
      dsimp only [selFn]
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases htb : (ones f b * ones 8 K).testBit (k % W) = true
      · rw [htb, Bool.and_true, Bool.and_true]
        have htb' := htb
        rw [hhits_pack, packed_testBit hf_pos _ (fun _ _ =>
          (packed_lt 8 K _ (fun _ _ => by decide)).trans (Nat.pow_lt_pow_right (by decide) h8K)) (k % W),
          packed_testBit (by decide) _ (fun _ _ => by decide) ((k % W) % f)] at htb'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb'
        obtain ⟨hq_lt, hm_lt, hu_tb⟩ := htb'
        have hu0 : ((k % W) % f) % 8 = 0 := by
          by_contra hne
          have hfalse : (1 : ℕ).testBit (((k % W) % f) % 8) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr hne)
          rw [hu_tb] at hfalse; exact Bool.noConfusion hfalse
        have hmod_le : (k % W) % f ≤ 8 * (K - 1) := by
          have d2 := Nat.div_add_mod ((k % W) % f) 8
          omega
        have hkw_le : k % W ≤ f * (b - 1) + 8 * (K - 1) := by
          have d1 := Nat.div_add_mod (k % W) f
          have hq_le : (k % W) / f ≤ b - 1 := by omega
          have hmul : f * ((k % W) / f) ≤ f * (b - 1) := Nat.mul_le_mul_left f hq_le
          omega
        have hrk_lt : r + k % W < W := by
          have h1 : f * (b - 1) + f = f * b := by
            have := (Nat.mul_add f (b - 1) 1).symm
            rw [Nat.mul_one, Nat.sub_add_cancel hb] at this; exact this
          omega
        have hdiv_eq : (r + k) / W = k / W := by
          have hdm := Nat.div_add_mod k W
          have : r + k = W * (k / W) + (r + k % W) := by omega
          rw [this, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hrk_lt, Nat.add_zero]
        have hmod_eq : (r + k) % W = r + k % W := by
          have hdm := Nat.div_add_mod k W
          have : r + k = W * (k / W) + (r + k % W) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk_lt]
        rw [hdiv_eq, hmod_eq, decide_eq_true hi, Bool.true_and]
      · simp [htb]
    · simp [hi]
  rw [hsel_eq, Low43.CommonBands.repeat_eq f b _ hf_pos, low_ones_eq]
  have hsel_form : ∀ i, selFn i =
      packed f b (fun t => packed 8 K (fun m =>
        if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0)) := by
    intro i
    have hfit_in : ∀ t, Fits 8 K (fun m =>
        if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0) :=
      fun _ _ _ => by dsimp; split <;> decide
    have hfit_out : Fits f b (fun t => packed 8 K (fun m =>
        if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0)) := fun t _ =>
      (packed_lt 8 K _ (hfit_in t)).trans (Nat.pow_lt_pow_right (by decide) h8K)
    apply Nat.eq_of_testBit_eq
    intro j
    dsimp only [selFn]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, oddPayload_testBit, hhits_pack,
      packed_testBit hf_pos _ (fun _ _ => (packed_lt 8 K _ (fun _ _ => by decide)).trans
        (Nat.pow_lt_pow_right (by decide) h8K)) j,
      packed_testBit hf_pos _ hfit_out j]
    by_cases ht : j / f < b
    · rw [decide_eq_true ht, Bool.true_and, Bool.true_and,
        packed_testBit (by decide) _ (fun _ _ => by decide) (j % f),
        packed_testBit (by decide) _ (hfit_in (j / f)) (j % f)]
      by_cases hm : (j % f) / 8 < K
      · rw [decide_eq_true hm, Bool.true_and, Bool.true_and]
        by_cases hu : (j % f) % 8 = 0
        · rw [hu, show (1 : ℕ).testBit 0 = true by decide, Bool.and_true]
          have hj_eq : r + j = (j / f) * f + (8 * ((j % f) / 8) + r) := by
            have d1 := Nat.div_add_mod j f
            have d2 := Nat.div_add_mod (j % f) 8
            rw [Nat.mul_comm (j / f) f]
            omega
          rw [hj_eq]
          by_cases hcond : (j / f) * f + (8 * ((j % f) / 8) + r) < len i ∧
              oddLive (u i + ((j / f) * f + (8 * ((j % f) / 8) + r))) = true
          · rw [if_pos hcond, decide_eq_true hcond.1, hcond.2]; rfl
          · rw [if_neg hcond]
            by_cases hlt : (j / f) * f + (8 * ((j % f) / 8) + r) < len i
            · have hfl : oddLive (u i + ((j / f) * f + (8 * ((j % f) / 8) + r))) = false := by
                cases hv : oddLive (u i + ((j / f) * f + (8 * ((j % f) / 8) + r)))
                · rfl
                · exact absurd ⟨hlt, hv⟩ hcond
              simp [hlt, hfl]
            · simp [hlt]
        · have hz1 : (1 : ℕ).testBit ((j % f) % 8) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr hu)
          have hz2 : (if (j / f) * f + (8 * ((j % f) / 8) + r) < len i ∧
              oddLive (u i + ((j / f) * f + (8 * ((j % f) / 8) + r))) = true then 1 else 0).testBit ((j % f) % 8) = false := by
            split_ifs
            · exact hz1
            · simp
          rw [hz1, hz2, Bool.and_false]
      · simp [hm]
    · simp [ht]
  have hpacked_quarter : ∀ (M : ℕ) (c : ℕ → ℕ), 0 < M → (∀ d < M, c d < 2 ^ (f - 2)) →
      4 * packed f M c < 2 ^ (f * M) := by
    intro M c hM hc
    have hf2 : 2 ≤ f := by omega
    have hsplit : packed f M c = packed f (M - 1) c + c (M - 1) * (2 ^ f) ^ (M - 1) := by
      unfold packed word
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
    have hfit_prev : Fits f (M - 1) c := fun d hd =>
      (hc d (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hlo : packed f (M - 1) c < 2 ^ (f * (M - 1)) := packed_lt f (M - 1) c hfit_prev
    have htop : c (M - 1) + 1 ≤ 2 ^ (f - 2) := hc (M - 1) (by omega)
    have hpow_eq : (2 ^ f) ^ (M - 1) = 2 ^ (f * (M - 1)) := by rw [← pow_mul]
    have hsum_lt : packed f M c < 2 ^ (f - 2) * 2 ^ (f * (M - 1)) := by
      rw [hsplit, hpow_eq]
      calc packed f (M - 1) c + c (M - 1) * 2 ^ (f * (M - 1))
          < 2 ^ (f * (M - 1)) + c (M - 1) * 2 ^ (f * (M - 1)) := Nat.add_lt_add_right hlo _
        _ = (c (M - 1) + 1) * 2 ^ (f * (M - 1)) := by ring
        _ ≤ 2 ^ (f - 2) * 2 ^ (f * (M - 1)) := Nat.mul_le_mul_right _ htop
    have h4eq : 4 * (2 ^ (f - 2) * 2 ^ (f * (M - 1))) = 2 ^ (f * M) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.mul_assoc, ← pow_add, ← pow_add,
        show 2 + (f - 2) + f * (M - 1) = f * M by
          have hfm : f + f * (M - 1) = f * M := by
            have := (Nat.mul_add f 1 (M - 1)).symm
            rw [Nat.mul_one, show 1 + (M - 1) = M by omega] at this
            exact this
          omega]
    nlinarith
  have hlane_decomp : ∀ i < n,
      4 * (selFn i * ones f b) < 2 ^ (W + (f * b - f)) ∧
      ∃ L H : ℕ,
        selFn i * ones f b = L + packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r)) * 2 ^ (f * b - f) +
          H * 2 ^ (f * b) ∧
        2 * L < 2 ^ (f * b - f) ∧
        packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r)) < 2 ^ (8 * K) := by
    intro i hi
    let g : ℕ → ℕ := fun t => packed 8 K (fun m =>
      if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0)
    have hsel_i : selFn i = packed f b g := hsel_form i
    let c : ℕ → ℕ := fun d => ∑ t ∈ (range b).filter (fun t => t ≤ d ∧ d - t < b), g t
    have hprod_expand : packed f b g * ones f b = packed f (2 * b - 1) c := by
      rw [ones_eq f b hf_pos]
      unfold packed word
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ t ∈ range b, ∑ s ∈ range b, (g t * (2 ^ f) ^ t) * (1 * (2 ^ f) ^ s) =
          ∑ s ∈ range b, g t * (2 ^ f) ^ (t + s) := fun t _ =>
        sum_congr rfl fun s _ => by rw [Nat.one_mul, pow_add]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
      have hmaps : ∀ x ∈ range b ×ˢ range b, x.1 + x.2 ∈ range (2 * b - 1) := by
        rintro ⟨t, s⟩ hts
        obtain ⟨ht, hs⟩ := Finset.mem_product.mp hts
        rw [mem_range] at ht hs ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun d _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      apply Finset.sum_bij (fun x _ => x.1)
      · rintro ⟨t, s⟩ hx
        obtain ⟨hpr, hsum⟩ := mem_filter.mp hx
        obtain ⟨ht, hs⟩ := Finset.mem_product.mp hpr
        rw [mem_range] at ht hs
        exact mem_filter.mpr ⟨mem_range.mpr ht, by omega, by omega⟩
      · rintro ⟨t1, s1⟩ hx1 ⟨t2, s2⟩ hx2 heq
        have h1' := (mem_filter.mp hx1).2
        have h2' := (mem_filter.mp hx2).2
        dsimp only at heq h1' h2'
        exact Prod.ext heq (by omega)
      · intro t ht
        obtain ⟨htr, hle, hlt⟩ := mem_filter.mp ht
        refine ⟨(t, d - t), mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htr, mem_range.mpr hlt⟩, by omega⟩, rfl⟩
      · rintro ⟨t, s⟩ hx
        have hsum := (mem_filter.mp hx).2
        dsimp only at hsum
        rw [hsum]
    have hg_sum_lt : ∀ (S : Finset ℕ), S ⊆ range b → (∑ t ∈ S, g t) < 2 ^ (f - 2) := by
      intro S hS
      let cnt : ℕ → ℕ := fun m =>
        ∑ t ∈ S, if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0
      have hpack_sum : ∑ t ∈ S, g t = packed 8 K cnt := by
        classical
        induction S using Finset.induction_on with
        | empty => simp [packed, word, cnt]
        | insert a S' ha ih =>
          rw [Finset.sum_insert ha, ih (Finset.Subset.trans (Finset.subset_insert _ _) hS), pack_add]
          refine pack_congr 8 K fun m _ => by simp only [cnt, Finset.sum_insert ha]
      rw [hpack_sum]
      have hcnt_lt128 : ∀ m, cnt m < 128 := fun m => by
        have hle : cnt m ≤ S.card := by
          calc cnt m ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
            _ = S.card := by simp
        have hcard : S.card ≤ b := by simpa using Finset.card_le_card hS
        omega
      have hsplitK : packed 8 K cnt = packed 8 (K - 1) cnt + cnt (K - 1) * (2 ^ 8) ^ (K - 1) := by
        unfold packed word
        conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
      have hloK : packed 8 (K - 1) cnt < 2 ^ (8 * (K - 1)) :=
        packed_lt 8 (K - 1) cnt (fun m _ => (hcnt_lt128 m).trans (by decide))
      have hpowK : (2 ^ 8) ^ (K - 1) = 2 ^ (8 * (K - 1)) := by rw [← pow_mul]
      have hlt8K1 : packed 8 K cnt < 2 ^ (8 * K - 1) := by
        rw [hsplitK, hpowK]
        have h1 : cnt (K - 1) + 1 ≤ 2 ^ 7 := hcnt_lt128 (K - 1)
        calc packed 8 (K - 1) cnt + cnt (K - 1) * 2 ^ (8 * (K - 1))
            < 2 ^ (8 * (K - 1)) + cnt (K - 1) * 2 ^ (8 * (K - 1)) := Nat.add_lt_add_right hloK _
          _ = (cnt (K - 1) + 1) * 2 ^ (8 * (K - 1)) := by ring
          _ ≤ 2 ^ 7 * 2 ^ (8 * (K - 1)) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (8 * K - 1) := by rw [← pow_add]; congr 1; omega
      exact hlt8K1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hc_lt : ∀ d < 2 * b - 1, c d < 2 ^ (f - 2) := fun d _ => hg_sum_lt _ (Finset.filter_subset _ _)
    have h4prod : 4 * (selFn i * ones f b) < 2 ^ (W + (f * b - f)) := by
      rw [hsel_i, hprod_expand]
      have h1 := hpacked_quarter (2 * b - 1) c (by omega) hc_lt
      refine h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
      have : f * (2 * b - 1) = f * b + (f * b - f) := by
        have e : 2 * b - 1 = b + (b - 1) := by omega
        rw [e, Nat.mul_add, Nat.mul_sub, Nat.mul_one]
      omega
    have hcb1 : c (b - 1) = packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r)) := by
      dsimp only [c]
      have hfilt : (range b).filter (fun t => t ≤ b - 1 ∧ b - 1 - t < b) = range b := by
        ext t; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      have hps : ∀ M, ∑ t ∈ range M, g t = packed 8 K (fun m =>
          ∑ t ∈ range M, if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0) := by
        intro M; induction M with
        | zero => simp [packed, word]
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, pack_add]
          exact pack_congr 8 K fun m _ => by rw [Finset.sum_range_succ]
      rw [hps b]
      refine pack_congr 8 K fun m hm => ?_
      unfold localCount
      rw [Finset.card_filter]
      have hmr_lt : 8 * m + r < f := by omega
      have hsum_card : (∑ t ∈ range b, if t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))) then 1 else 0) =
          ((range b).filter (fun t => t * f + (8 * m + r) < len i ∧ oddLive (u i + (t * f + (8 * m + r))))).card := by
        rw [Finset.card_filter]
      have hcard_rhs : (∑ s ∈ range (len i), if (oddLive (u i + s) && decide (s % f = 8 * m + r)) = true then 1 else 0) =
          ((range (len i)).filter (fun s => oddLive (u i + s) && decide (s % f = 8 * m + r))).card := by
        rw [Finset.card_filter]
      rw [hsum_card, hcard_rhs]
      apply Finset.card_bij (fun t _ => t * f + (8 * m + r))
      · intro t ht
        obtain ⟨_, hlt, hlv⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlv, by rw [Nat.mul_comm t f, Nat.mul_add_mod, Nat.mod_eq_of_lt hmr_lt]⟩
      · intro t1 _ t2 _ heq
        have hmul : t1 * f = t2 * f := by omega
        exact Nat.eq_of_mul_eq_mul_right hf_pos hmul
      · intro s hs
        obtain ⟨hsl, hpr⟩ := mem_filter.mp hs
        have hsl' : s < len i := mem_range.mp hsl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        have hsb : s / f < b := (Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [Nat.mul_comm]; exact hsl'.trans_le (hlen i hi))
        have hs_eq : (s / f) * f + (8 * m + r) = s := by
          have d := Nat.div_add_mod s f
          rw [hpr.2] at d; linarith
        refine ⟨s / f, mem_filter.mpr ⟨mem_range.mpr hsb, ?_, ?_⟩, hs_eq⟩
        · rw [hs_eq]; exact hsl'
        · rw [hs_eq]; exact hpr.1
    have hcnt_fit : Fits 8 K (fun m => localCount f (u i) (len i) (8 * m + r)) := fun m _ => by
      have hle := localCount_le (f := f) (u := u i) (len := len i) (r := 8 * m + r) hf_pos
      have hdiv : (len i + f - 1) / f ≤ b := by
        have hli := hlen i hi
        have hmul_eq : b * f = f * b := Nat.mul_comm b f
        exact (Nat.div_le_iff_le_mul_add_pred hf_pos).mpr (by omega)
      calc localCount f (u i) (len i) (8 * m + r) ≤ (len i + f - 1) / f := hle
        _ ≤ b := hdiv
        _ < 2 ^ 8 := by omega
    refine ⟨h4prod, packed f (b - 1) c, packed f (b - 1) (fun d => c (b + d)), ?_, ?_, packed_lt 8 K _ hcnt_fit⟩
    · rw [hsel_i, hprod_expand, ← hcb1]
      have hsplit_any : ∀ (q : ℕ → ℕ), packed f (2 * b - 1) q =
          packed f (b - 1) q + q (b - 1) * 2 ^ (f * b - f) +
          packed f (b - 1) (fun d => q (b + d)) * 2 ^ (f * b) := by
        intro q
        have hsp1 : 2 * b - 1 = b + (b - 1) := by omega
        have hsp2 : b = (b - 1) + 1 := by omega
        have hfb1 : f * (b - 1) = f * b - f := by rw [Nat.mul_sub, Nat.mul_one]
        have h1 : packed f (2 * b - 1) q =
            packed f b q + (2 ^ f) ^ b * packed f (b - 1) (fun d => q (b + d)) := by
          conv_lhs => rw [hsp1]
          exact Cyclo43.Words.split (2 ^ f) b (b - 1) q
        have h2 : packed f b q =
            packed f (b - 1) q + (2 ^ f) ^ (b - 1) * packed f 1 (fun d => q ((b - 1) + d)) := by
          conv_lhs => rw [hsp2]
          exact Cyclo43.Words.split (2 ^ f) (b - 1) 1 q
        have h3 : packed f 1 (fun d => q ((b - 1) + d)) = q (b - 1) := by simp [packed, word]
        rw [h1, h2, h3, ← pow_mul, ← pow_mul, hfb1]; ring
      exact hsplit_any c
    · by_cases hb1 : b = 1
      · subst hb1; simp [packed, word]
      · have hq := hpacked_quarter (b - 1) c (by omega) (fun d hd => hc_lt d (by omega))
        rw [show f * (b - 1) = f * b - f by rw [Nat.mul_sub, Nat.mul_one]] at hq
        omega
  have hplo_lt : ∀ i ≤ n, 2 * (∑ j ∈ range i, (selFn j * ones f b) * (2 ^ W) ^ j) < 2 ^ (W * i + (f * b - f)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hprev := ih (by omega)
      have hcur := (hlane_decomp i (by omega)).1
      have hterm : 2 * ((selFn i * ones f b) * (2 ^ W) ^ i) < 2 ^ (W * (i + 1) + (f * b - f) - 1) := by
        rw [← pow_mul]
        have h4 : 4 * ((selFn i * ones f b) * 2 ^ (W * i)) < 2 ^ (W * (i + 1) + (f * b - f)) := by
          have : 2 ^ (W * (i + 1) + (f * b - f)) = 2 ^ (W + (f * b - f)) * 2 ^ (W * i) := by
            rw [← pow_add]; congr 1; rw [Nat.mul_succ]; omega
          rw [this, ← Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hcur (Nat.two_pow_pos _)
        have hpos_exp : 1 ≤ W * (i + 1) + (f * b - f) := by
          have : W ≤ W * (i + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos i)
          omega
        have h2pow : 2 * 2 ^ (W * (i + 1) + (f * b - f) - 1) = 2 ^ (W * (i + 1) + (f * b - f)) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_exp]
        omega
      have hprev_le : 2 ^ (W * i + (f * b - f)) ≤ 2 ^ (W * (i + 1) + (f * b - f) - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [Nat.mul_succ]; omega)
      have hpos_exp : 1 ≤ W * (i + 1) + (f * b - f) := by
        have : W ≤ W * (i + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos i)
        omega
      have h2pow : 2 ^ (W * (i + 1) + (f * b - f) - 1) + 2 ^ (W * (i + 1) + (f * b - f) - 1) =
          2 ^ (W * (i + 1) + (f * b - f)) := by
        rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hpos_exp]
      omega
  have hf_le_W : f ≤ W := (Nat.le_mul_of_pos_right f hb).trans hW
  have hout_eq : ones W n * ((1 <<< (8 * K)) - 1) = mask W n (8 * K) := by
    rw [mask, Nat.one_shiftLeft, Nat.mul_comm]
  rw [hout_eq]
  have hres_fit : Fits W n (fun i => packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r))) := fun i hi => by
    obtain ⟨_, _, _, _, _, hC⟩ := hlane_decomp i hi
    exact hC.trans (Nat.pow_lt_pow_right (by decide) (by omega : 8 * K < W))
  have hmask_lt : mask W n (8 * K) < (2 ^ W) ^ n := by
    rw [mask_eq W n (8 * K) hW_pos]
    exact word_bound (2 ^ W) n _ (Nat.two_pow_pos W) (fun _ _ =>
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  apply extWord hW_pos (Nat.lt_of_le_of_lt Nat.and_le_right hmask_lt) hres_fit
  intro i hi
  have hml : lane W i (mask W n (8 * K)) = 2 ^ (8 * K) - 1 := by
    rw [mask_eq W n (8 * K) hW_pos]
    exact lane_word W n _ (fun _ _ =>
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by omega))) hi
  have hl_mask := lane_shift_mask (w := W) (i := i) (k := 8 * K) (s := 0)
    (x := (packed W n selFn * ones f b) >>> (f * b - f)) (mask := mask W n (8 * K)) (by omega) hml
  simp only [Nat.shiftRight_zero] at hl_mask
  rw [hl_mask]
  obtain ⟨_, L, H, hdecomp, h2L, hC_lt⟩ := hlane_decomp i hi
  set C := packed 8 K (fun m => localCount f (u i) (len i) (8 * m + r))
  set P_lo := ∑ j ∈ range i, (selFn j * ones f b) * (2 ^ W) ^ j
  set P_hi := ∑ j ∈ range (n - (i + 1)), (selFn (i + 1 + j) * ones f b) * (2 ^ W) ^ j
  have hP_split : packed W n selFn * ones f b =
      P_lo + (selFn i * ones f b) * 2 ^ (W * i) + P_hi * 2 ^ (W * (i + 1)) := by
    dsimp only [P_lo, P_hi]
    unfold packed word
    rw [Finset.sum_mul]
    have h1 : ∀ j, selFn j * (2 ^ W) ^ j * ones f b = (selFn j * ones f b) * (2 ^ W) ^ j := fun j => by ring
    simp_rw [h1]
    have hn_eq : n = (i + 1) + (n - (i + 1)) := by omega
    conv_lhs => rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) rfl
      rw [← pow_mul]
    · rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_mul, Nat.mul_assoc (selFn (i + 1 + j) * ones f b), ← pow_add]
      congr 2; ring
  set E := W * i + (f * b - f)
  have hlow_lt : P_lo + L * 2 ^ (W * i) < 2 ^ E := by
    have h1 : 2 * P_lo < 2 ^ E := hplo_lt i (by omega)
    have h2 : 2 * (L * 2 ^ (W * i)) < 2 ^ E := by
      have : 2 ^ E = 2 ^ (f * b - f) * 2 ^ (W * i) := by rw [← pow_add]; congr 1; omega
      rw [this, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right h2L (Nat.two_pow_pos _)
    omega
  have hP_form : packed W n selFn * ones f b =
      (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E +
      (H * 2 ^ (f - 8 * K) + P_hi * 2 ^ (W - (f * b - f) - 8 * K)) * 2 ^ (E + 8 * K) := by
    rw [hP_split, hdecomp]
    have hE1 : 2 ^ (f * b - f) * 2 ^ (W * i) = 2 ^ E := by rw [← pow_add]; congr 1; omega
    have hE2 : 2 ^ (f * b) * 2 ^ (W * i) = 2 ^ (f - 8 * K) * 2 ^ (E + 8 * K) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : f * b - f + f = f * b := Nat.sub_add_cancel (Nat.le_mul_of_pos_right f hb)
      omega
    have hE3 : 2 ^ (W * (i + 1)) = 2 ^ (W - (f * b - f) - 8 * K) * 2 ^ (E + 8 * K) := by
      rw [← pow_add]; congr 1
      have : f * b - f + 8 * K < f * b := by
        have : f * b - f + f = f * b := Nat.sub_add_cancel (Nat.le_mul_of_pos_right f hb)
        omega
      rw [Nat.mul_succ]; omega
    calc P_lo + (L + C * 2 ^ (f * b - f) + H * 2 ^ (f * b)) * 2 ^ (W * i) + P_hi * 2 ^ (W * (i + 1))
        = (P_lo + L * 2 ^ (W * i)) + C * (2 ^ (f * b - f) * 2 ^ (W * i)) +
            H * (2 ^ (f * b) * 2 ^ (W * i)) + P_hi * 2 ^ (W * (i + 1)) := by ring
      _ = (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E +
            H * (2 ^ (f - 8 * K) * 2 ^ (E + 8 * K)) +
            P_hi * (2 ^ (W - (f * b - f) - 8 * K) * 2 ^ (E + 8 * K)) := by rw [hE1, hE2, hE3]
      _ = _ := by ring
  unfold lane
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 * K ≤ W)),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
    show (f * b - f) + W * i = E by omega, hP_form, pow_add 2 E (8 * K)]
  set U := H * 2 ^ (f - 8 * K) + P_hi * 2 ^ (W - (f * b - f) - 8 * K)
  have hform2 : (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E + U * (2 ^ E * 2 ^ (8 * K)) =
      (P_lo + L * 2 ^ (W * i)) + (C + U * 2 ^ (8 * K)) * 2 ^ E := by ring
  rw [hform2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos E), Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC_lt]
end Task4791Tiers
