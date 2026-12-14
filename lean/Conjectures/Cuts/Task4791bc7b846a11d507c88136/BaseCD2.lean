import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCD1

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
theorem scatter4L_eq {W K n : ℕ} (hWpos : 0 < W) (hK : K ≤ 26) (hW : 16 * K ≤ W)
    (v : ℕ → ℕ → ℕ) (hv : ∀ i < n, Fits 4 K (v i)) :
    let opW := ones W n; let tr := (1 <<< W) - 1
    scatter4L K (opW * (nKeep4 &&& tr)) (opW * (nMove4 &&& tr))
      (opW * (nKeep3 &&& tr)) (opW * (nMove3 &&& tr))
      (opW * (nKeep2 &&& tr)) (opW * (nMove2 &&& tr))
      (opW * (nKeep1 &&& tr)) (opW * (nMove1 &&& tr))
      (opW * (nKeep0 &&& tr)) (opW * (nMove0 &&& tr))
      (packed W n (fun i => packed 4 K (v i))) =
      packed W n (fun i => packed 16 K (v i)) := by
  dsimp only
  have htr_lt : ∀ m, m &&& ((1 <<< W) - 1) < 2 ^ W := fun m =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide))
  have hpow16 : 2 ^ (16 * K) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
  let F0 : ℕ → ℕ := fun z => if 16 < K then (z &&& nKeep4) ||| ((z &&& nMove4) <<< 192) else z
  let F1 : ℕ → ℕ := fun z => if 8 < K then (F0 z &&& nKeep3) ||| ((F0 z &&& nMove3) <<< 96) else F0 z
  let F2 : ℕ → ℕ := fun z => if 4 < K then (F1 z &&& nKeep2) ||| ((F1 z &&& nMove2) <<< 48) else F1 z
  let F3 : ℕ → ℕ := fun z => if 2 < K then (F2 z &&& nKeep1) ||| ((F2 z &&& nMove1) <<< 24) else F2 z
  have hF0_0 : F0 0 = 0 := by dsimp only [F0]; split_ifs <;> simp
  have hF1_0 : F1 0 = 0 := by dsimp only [F1]; split_ifs <;> simp [hF0_0]
  have hF2_0 : F2 0 = 0 := by dsimp only [F2]; split_ifs <;> simp [hF1_0]
  have hF3_0 : F3 0 = 0 := by dsimp only [F3]; split_ifs <;> simp [hF2_0]
  have hF0_or : ∀ a b, F0 (a ||| b) = F0 a ||| F0 b := fun a b => by dsimp only [F0]; split_ifs; exact scat4Step_or id _ _ _ (fun _ _ => rfl) a b; rfl
  have hF1_or : ∀ a b, F1 (a ||| b) = F1 a ||| F1 b := fun a b => by dsimp only [F1]; split_ifs; exact scat4Step_or F0 _ _ _ hF0_or a b; exact hF0_or a b
  have hF2_or : ∀ a b, F2 (a ||| b) = F2 a ||| F2 b := fun a b => by dsimp only [F2]; split_ifs; exact scat4Step_or F1 _ _ _ hF1_or a b; exact hF1_or a b
  have hF3_or : ∀ a b, F3 (a ||| b) = F3 a ||| F3 b := fun a b => by dsimp only [F3]; split_ifs; exact scat4Step_or F2 _ _ _ hF2_or a b; exact hF2_or a b
  have hKall := List.all_eq_true.mp scat4_stage_chk K (List.mem_range.mpr (by omega))
  have hb0 : ∀ x < 2 ^ (4 * K), 16 < K → (x &&& nMove4) <<< 192 < 2 ^ (16 * K) := fun x hx h =>
    or_linear_bound (fun z => (z &&& nMove4) <<< 192) (by simp) (scat4Move_or id _ _ (fun _ _ => rfl))
      (fun j hj => by have hc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj)); simpa [h, Nat.one_shiftLeft] using hc.1) x hx
  have hb1 : ∀ x < 2 ^ (4 * K), 8 < K → (F0 x &&& nMove3) <<< 96 < 2 ^ (16 * K) := fun x hx h =>
    or_linear_bound (fun z => (F0 z &&& nMove3) <<< 96) (by simp [hF0_0]) (scat4Move_or F0 _ _ hF0_or)
      (fun j hj => by have hc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj)); simpa [F0, h, Nat.one_shiftLeft] using hc.2.1) x hx
  have hb2 : ∀ x < 2 ^ (4 * K), 4 < K → (F1 x &&& nMove2) <<< 48 < 2 ^ (16 * K) := fun x hx h =>
    or_linear_bound (fun z => (F1 z &&& nMove2) <<< 48) (by simp [hF1_0]) (scat4Move_or F1 _ _ hF1_or)
      (fun j hj => by have hc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj)); simpa [F1, F0, h, Nat.one_shiftLeft] using hc.2.2.1) x hx
  have hb3 : ∀ x < 2 ^ (4 * K), 2 < K → (F2 x &&& nMove1) <<< 24 < 2 ^ (16 * K) := fun x hx h =>
    or_linear_bound (fun z => (F2 z &&& nMove1) <<< 24) (by simp [hF2_0]) (scat4Move_or F2 _ _ hF2_or)
      (fun j hj => by have hc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj)); simpa [F2, F1, F0, h, Nat.one_shiftLeft] using hc.2.2.2.1) x hx
  have hb4 : ∀ x < 2 ^ (4 * K), 1 < K → (F3 x &&& nMove0) <<< 12 < 2 ^ (16 * K) := fun x hx h =>
    or_linear_bound (fun z => (F3 z &&& nMove0) <<< 12) (by simp [hF3_0]) (scat4Move_or F3 _ _ hF3_or)
      (fun j hj => by have hc := of_decide_eq_true (List.all_eq_true.mp hKall j (List.mem_range.mpr hj)); simpa [F3, F2, F1, F0, h, Nat.one_shiftLeft] using hc.2.2.2.2) x hx
  have h0_lt : ∀ i < n, packed 4 K (v i) < 2 ^ (4 * K) := fun i hi => packed_lt 4 K (v i) (hv i hi)
  have h0_fit : Fits W n (fun i => packed 4 K (v i)) := fun i hi =>
    (h0_lt i hi).trans_le ((Nat.pow_le_pow_right (by decide) (by omega : 4 * K ≤ 16 * K)).trans hpow16)
  have hF0_fit : Fits W n (fun i => F0 (packed 4 K (v i))) := fun i hi => by
    dsimp only [F0]; split_ifs with h; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (h0_fit i hi)) ((hb0 _ (h0_lt i hi) h).trans_le hpow16); exact h0_fit i hi
  have hF1_fit : Fits W n (fun i => F1 (packed 4 K (v i))) := fun i hi => by
    dsimp only [F1]; split_ifs with h; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (hF0_fit i hi)) ((hb1 _ (h0_lt i hi) h).trans_le hpow16); exact hF0_fit i hi
  have hF2_fit : Fits W n (fun i => F2 (packed 4 K (v i))) := fun i hi => by
    dsimp only [F2]; split_ifs with h; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (hF1_fit i hi)) ((hb2 _ (h0_lt i hi) h).trans_le hpow16); exact hF1_fit i hi
  have hF3_fit : Fits W n (fun i => F3 (packed 4 K (v i))) := fun i hi => by
    dsimp only [F3]; split_ifs with h; exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (hF2_fit i hi)) ((hb3 _ (h0_lt i hi) h).trans_le hpow16); exact hF2_fit i hi
  have hs0 : (if 16 < K then (packed W n (fun i => packed 4 K (v i)) &&& (ones W n * (nKeep4 &&& ((1 <<< W) - 1)))) |||
      ((packed W n (fun i => packed 4 K (v i)) &&& (ones W n * (nMove4 &&& ((1 <<< W) - 1)))) <<< 192) else packed W n (fun i => packed 4 K (v i))) =
      packed W n (fun i => F0 (packed 4 K (v i))) := by
    by_cases h : 16 < K
    · rw [if_pos h, scat4Step_packed hWpos _ h0_fit (htr_lt _) (htr_lt _) (fun i hi => by rw [and_trunc_f (h0_fit i hi)]; exact (hb0 _ (h0_lt i hi) h).trans_le hpow16)]
      exact pack_congr W n fun i hi => by dsimp only [F0]; rw [if_pos h, and_trunc_f (h0_fit i hi), and_trunc_f (h0_fit i hi)]
    · rw [if_neg h]; exact pack_congr W n fun i _ => by simp [F0, h]
  have hs1 : (if 8 < K then (packed W n (fun i => F0 (packed 4 K (v i))) &&& (ones W n * (nKeep3 &&& ((1 <<< W) - 1)))) |||
      ((packed W n (fun i => F0 (packed 4 K (v i))) &&& (ones W n * (nMove3 &&& ((1 <<< W) - 1)))) <<< 96) else packed W n (fun i => F0 (packed 4 K (v i)))) =
      packed W n (fun i => F1 (packed 4 K (v i))) := by
    by_cases h : 8 < K
    · rw [if_pos h, scat4Step_packed hWpos _ hF0_fit (htr_lt _) (htr_lt _) (fun i hi => by rw [and_trunc_f (hF0_fit i hi)]; exact (hb1 _ (h0_lt i hi) h).trans_le hpow16)]
      exact pack_congr W n fun i hi => by dsimp only [F1]; rw [if_pos h, and_trunc_f (hF0_fit i hi), and_trunc_f (hF0_fit i hi)]
    · rw [if_neg h]; exact pack_congr W n fun i _ => by simp [F1, h]
  have hs2 : (if 4 < K then (packed W n (fun i => F1 (packed 4 K (v i))) &&& (ones W n * (nKeep2 &&& ((1 <<< W) - 1)))) |||
      ((packed W n (fun i => F1 (packed 4 K (v i))) &&& (ones W n * (nMove2 &&& ((1 <<< W) - 1)))) <<< 48) else packed W n (fun i => F1 (packed 4 K (v i)))) =
      packed W n (fun i => F2 (packed 4 K (v i))) := by
    by_cases h : 4 < K
    · rw [if_pos h, scat4Step_packed hWpos _ hF1_fit (htr_lt _) (htr_lt _) (fun i hi => by rw [and_trunc_f (hF1_fit i hi)]; exact (hb2 _ (h0_lt i hi) h).trans_le hpow16)]
      exact pack_congr W n fun i hi => by dsimp only [F2]; rw [if_pos h, and_trunc_f (hF1_fit i hi), and_trunc_f (hF1_fit i hi)]
    · rw [if_neg h]; exact pack_congr W n fun i _ => by simp [F2, h]
  have hs3 : (if 2 < K then (packed W n (fun i => F2 (packed 4 K (v i))) &&& (ones W n * (nKeep1 &&& ((1 <<< W) - 1)))) |||
      ((packed W n (fun i => F2 (packed 4 K (v i))) &&& (ones W n * (nMove1 &&& ((1 <<< W) - 1)))) <<< 24) else packed W n (fun i => F2 (packed 4 K (v i)))) =
      packed W n (fun i => F3 (packed 4 K (v i))) := by
    by_cases h : 2 < K
    · rw [if_pos h, scat4Step_packed hWpos _ hF2_fit (htr_lt _) (htr_lt _) (fun i hi => by rw [and_trunc_f (hF2_fit i hi)]; exact (hb3 _ (h0_lt i hi) h).trans_le hpow16)]
      exact pack_congr W n fun i hi => by dsimp only [F3]; rw [if_pos h, and_trunc_f (hF2_fit i hi), and_trunc_f (hF2_fit i hi)]
    · rw [if_neg h]; exact pack_congr W n fun i _ => by simp [F3, h]
  unfold scatter4L; rw [load_eq, load_eq, load_eq, load_eq, hs0, hs1, hs2, hs3]
  have hs4 : (if 1 < K then (packed W n (fun i => F3 (packed 4 K (v i))) &&& (ones W n * (nKeep0 &&& ((1 <<< W) - 1)))) |||
      ((packed W n (fun i => F3 (packed 4 K (v i))) &&& (ones W n * (nMove0 &&& ((1 <<< W) - 1)))) <<< 12) else packed W n (fun i => F3 (packed 4 K (v i)))) =
      packed W n (fun i => scat4Lane K (packed 4 K (v i))) := by
    by_cases h : 1 < K
    · rw [if_pos h, scat4Step_packed hWpos _ hF3_fit (htr_lt _) (htr_lt _) (fun i hi => by rw [and_trunc_f (hF3_fit i hi)]; exact (hb4 _ (h0_lt i hi) h).trans_le hpow16)]
      exact pack_congr W n fun i hi => by dsimp only [scat4Lane, F3, F2, F1, F0]; rw [if_pos h, and_trunc_f (hF3_fit i hi), and_trunc_f (hF3_fit i hi)]
    · rw [if_neg h]; exact pack_congr W n fun i _ => by simp [scat4Lane, F3, F2, F1, F0, h]
  rw [hs4]; exact pack_congr W n fun i hi => scat4Lane_packed hK (v i) (hv i hi)
def groupGMPL (f b hits out x r : ℕ) : ℕ :=
  load ((x >>> r) &&& hits) fun sel => (repeatBits f b sel >>> (f * b - f)) &&& out
theorem groupGMPL_eq {W f b sBit K n r : ℕ} (hs : 2 ≤ sBit) (hf : 3 ≤ f) (hb : 0 < b) (hKpos : 0 < K)
    (hsK : sBit * K < f) (hlast : sBit * (K - 1) + r < f) (hW : f * b ≤ W) (hblt : b < 2 ^ sBit)
    (u len : ℕ → ℕ) (hlen : ∀ i < n, len i ≤ f * b) :
    let opW := ones W n; let pat := repeatBits f b opW
    let hits := pat * ones sBit K; let out := opW * ((1 <<< (sBit * K)) - 1)
    groupGMPL f b hits out (packed W n (fun i => oddPayload (u i) (len i))) r =
      packed W n (fun i => packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r))) := by
  dsimp only; unfold groupGMPL; rw [load_eq]
  have hs_pos : 0 < sBit := by omega
  have hf_pos : 0 < f := by omega
  have hW_pos : 0 < W := by nlinarith
  have hbitP : ∀ (w m : ℕ) (g : ℕ → ℕ), 0 < w → Fits w m g → ∀ k,
      (packed w m g).testBit k = (decide (k / w < m) && (g (k / w)).testBit (k % w)) := fun w m g hw hfg k =>
    packed_testBit_cd hw g hfg k
  have hpat_eq : repeatBits f b (ones W n) = packed W n (fun _ => ones f b) := by
    rw [Low43.CommonBands.repeat_eq f b _ hf_pos]; change _ * ones f b = _; rw [constant_eq W n (ones f b) hW_pos]
  have hhits_pack : ones f b * ones sBit K = packed f b (fun _ => packed sBit K (fun _ => 1)) := by
    rw [ones_eq f b hf_pos, ones_eq sBit K hs_pos, Nat.mul_comm, scale_pack]
    exact pack_congr f b fun _ _ => Nat.mul_one _
  have h1_lt : (1 : ℕ) < 2 ^ sBit := Nat.one_lt_two_pow_iff.mpr hs_pos.ne'
  have hhits_lane_lt : ones f b * ones sBit K < 2 ^ (f * b) := by
    rw [hhits_pack]; exact packed_lt f b _ (fun _ _ => (packed_lt sBit K _ (fun _ _ => h1_lt)).trans (Nat.pow_lt_pow_right (by decide) hsK))
  have hhits_eq : repeatBits f b (ones W n) * ones sBit K = packed W n (fun _ => ones f b * ones sBit K) := by
    rw [hpat_eq, Nat.mul_comm, scale_pack]; exact pack_congr W n fun _ _ => Nat.mul_comm _ _
  have hpay_fit : Fits W n (fun i => oddPayload (u i) (len i)) := fun i hi =>
    (oddPayload_lt (u i) (len i)).trans_le (Nat.pow_le_pow_right (by decide) ((hlen i hi).trans hW))
  let selFn : ℕ → ℕ := fun i => (oddPayload (u i) (len i) >>> r) &&& (ones f b * ones sBit K)
  have hsel_eq : (packed W n (fun i => oddPayload (u i) (len i)) >>> r) &&& (repeatBits f b (ones W n) * ones sBit K) =
      packed W n selFn := by
    rw [hhits_eq]
    have hhf : Fits W n (fun _ => ones f b * ones sBit K) := fun _ _ => hhits_lane_lt.trans_le (Nat.pow_le_pow_right (by decide) hW)
    have hsf : Fits W n selFn := fun i hi => Nat.lt_of_le_of_lt Nat.and_le_right (hhf i hi)
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hbitP W n _ hW_pos hpay_fit (r + k), hbitP W n _ hW_pos hhf k, hbitP W n _ hW_pos hsf k]
    by_cases hi : k / W < n
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]; dsimp only [selFn]; rw [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases htb : (ones f b * ones sBit K).testBit (k % W) = true
      · rw [htb, Bool.and_true, Bool.and_true]
        have htb' := htb
        rw [hhits_pack, hbitP f b _ hf_pos (fun _ _ => (packed_lt sBit K _ (fun _ _ => h1_lt)).trans (Nat.pow_lt_pow_right (by decide) hsK)),
          hbitP sBit K _ hs_pos (fun _ _ => h1_lt)] at htb'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb'
        obtain ⟨hq_lt, hm_lt, hu_tb⟩ := htb'
        have hu0 : ((k % W) % f) % sBit = 0 := by
          by_contra hne; have hf0 : (1 : ℕ).testBit (((k % W) % f) % sBit) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr hne)
          rw [hu_tb] at hf0; exact Bool.noConfusion hf0
        have hmod_le : (k % W) % f ≤ sBit * (K - 1) := by
          have d2 := Nat.div_add_mod ((k % W) % f) sBit
          have : sBit * (((k % W) % f) / sBit) ≤ sBit * (K - 1) := Nat.mul_le_mul_left sBit (by omega)
          omega
        have hkw_le : k % W ≤ f * (b - 1) + sBit * (K - 1) := by
          have d1 := Nat.div_add_mod (k % W) f
          have : f * ((k % W) / f) ≤ f * (b - 1) := Nat.mul_le_mul_left f (by omega)
          omega
        have hrk_lt : r + k % W < W := by
          have h1 : f * (b - 1) + f = f * b := by rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right f hb)]
          omega
        have hdm := Nat.div_add_mod k W
        have he : r + k = W * (k / W) + (r + k % W) := by omega
        rw [he, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hrk_lt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk_lt, decide_eq_true hi, Bool.true_and]
      · simp [htb]
    · simp [hi]
  rw [hsel_eq, Low43.CommonBands.repeat_eq f b _ hf_pos]
  change ((packed W n selFn * ones f b) >>> (f * b - f)) &&& _ = _
  have hsel_form : ∀ i, selFn i = packed f b (fun t => packed sBit K (fun m =>
      if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0)) := fun i => by
    have hfin : ∀ t, Fits sBit K (fun m => if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0) :=
      fun _ _ _ => by dsimp; split_ifs; exact h1_lt; exact Nat.two_pow_pos _
    have hfout : Fits f b (fun t => packed sBit K (fun m => if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0)) :=
      fun t _ => (packed_lt sBit K _ (hfin t)).trans (Nat.pow_lt_pow_right (by decide) hsK)
    apply Nat.eq_of_testBit_eq; intro j; dsimp only [selFn]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, oddPayload_testBit, hhits_pack,
      hbitP f b _ hf_pos (fun _ _ => (packed_lt sBit K _ (fun _ _ => h1_lt)).trans (Nat.pow_lt_pow_right (by decide) hsK)) j,
      hbitP f b _ hf_pos hfout j]
    by_cases ht : j / f < b
    · rw [decide_eq_true ht, Bool.true_and, Bool.true_and, hbitP sBit K _ hs_pos (fun _ _ => h1_lt) (j % f), hbitP sBit K _ hs_pos (hfin _) (j % f)]
      by_cases hm : (j % f) / sBit < K
      · rw [decide_eq_true hm, Bool.true_and, Bool.true_and]
        by_cases hu0 : (j % f) % sBit = 0
        · rw [hu0]; simp only [Nat.testBit_zero, Nat.mod_two_of_bodd, Nat.bodd_one, Bool.and_true]
          have hj_eq : r + j = (j / f) * f + (sBit * ((j % f) / sBit) + r) := by
            have d1 := Nat.div_add_mod j f; have d2 := Nat.div_add_mod (j % f) sBit; rw [Nat.mul_comm (j / f) f]; omega
          rw [hj_eq]; by_cases h1 : (j / f) * f + (sBit * ((j % f) / sBit) + r) < len i <;>
            cases h2 : oddLive (u i + ((j / f) * f + (sBit * ((j % f) / sBit) + r))) <;> simp [h1, h2]
        · have hf1 : (1 : ℕ).testBit ((j % f) % sBit) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr hu0)
          rw [hf1, Bool.and_false]; split_ifs; exact hf1.symm; simp
      · simp [hm]
    · simp [ht]
  have hpacked_slack : ∀ (mBits M : ℕ) (c : ℕ → ℕ), mBits ≤ f → 0 < M →
      (∀ d < M - 1, c d < 2 ^ f) → c (M - 1) < 2 ^ (f - mBits) →
      2 ^ mBits * packed f M c < 2 ^ (f * M) := by
    intro mBits M c hmf hM hlo_c htop_c
    have hsplit : packed f M c = packed f (M - 1) c + c (M - 1) * (2 ^ f) ^ (M - 1) := by
      unfold packed word; conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
    have hlo : packed f (M - 1) c < 2 ^ (f * (M - 1)) := packed_lt f (M - 1) c hlo_c
    have hpow_eq : (2 ^ f) ^ (M - 1) = 2 ^ (f * (M - 1)) := (pow_mul 2 f (M - 1)).symm
    have hsum_lt : packed f M c < 2 ^ (f - mBits) * 2 ^ (f * (M - 1)) := by
      rw [hsplit, hpow_eq]
      calc packed f (M - 1) c + c (M - 1) * 2 ^ (f * (M - 1))
          < 2 ^ (f * (M - 1)) + c (M - 1) * 2 ^ (f * (M - 1)) := Nat.add_lt_add_right hlo _
        _ = (c (M - 1) + 1) * 2 ^ (f * (M - 1)) := by ring
        _ ≤ 2 ^ (f - mBits) * 2 ^ (f * (M - 1)) := Nat.mul_le_mul_right _ htop_c
    have hmul_eq : 2 ^ mBits * (2 ^ (f - mBits) * 2 ^ (f * (M - 1))) = 2 ^ (f * M) := by
      rw [← Nat.mul_assoc, ← pow_add, ← pow_add, show mBits + (f - mBits) + f * (M - 1) = f * M by
        have hfm : f + f * (M - 1) = f * M := by
          have := (Nat.mul_add f 1 (M - 1)).symm; rw [Nat.mul_one, show 1 + (M - 1) = M by omega] at this; exact this
        omega]
    exact (Nat.mul_lt_mul_of_pos_left hsum_lt (Nat.two_pow_pos mBits)).trans_eq hmul_eq
  have hlane_decomp : ∀ i < n,
      4 * (selFn i * ones f b) < 2 ^ (W + (f * b - f)) ∧
      ∃ L H : ℕ,
        selFn i * ones f b = L + packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (f * b - f) +
          H * 2 ^ (f * b) ∧
        2 * L < 2 ^ (f * b - f) ∧
        packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r)) < 2 ^ (sBit * K) := by
    intro i hi
    let g : ℕ → ℕ := fun t => packed sBit K (fun m =>
      if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0)
    have hsel_i : selFn i = packed f b g := hsel_form i
    let c : ℕ → ℕ := fun d => ∑ t ∈ (range b).filter (fun t => t ≤ d ∧ d - t < b), g t
    have hprod_expand : packed f b g * ones f b = packed f (2 * b - 1) c := by
      rw [ones_eq f b hf_pos]; unfold packed word; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have h1 : ∀ t ∈ range b, ∑ s ∈ range b, (g t * (2 ^ f) ^ t) * (1 * (2 ^ f) ^ s) =
          ∑ s ∈ range b, g t * (2 ^ f) ^ (t + s) := fun t _ =>
        sum_congr rfl fun s _ => by rw [Nat.one_mul, pow_add]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
      have hmaps : ∀ x ∈ range b ×ˢ range b, x.1 + x.2 ∈ range (2 * b - 1) := by
        rintro ⟨t, s⟩ hts; obtain ⟨ht, hs⟩ := Finset.mem_product.mp hts; rw [mem_range] at ht hs ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun d _ => ?_
      dsimp only [c]; rw [Finset.sum_mul]
      apply Finset.sum_bij (fun x _ => x.1)
      · rintro ⟨t, s⟩ hx; obtain ⟨hpr, hsum⟩ := mem_filter.mp hx
        obtain ⟨ht, hs⟩ := Finset.mem_product.mp hpr; rw [mem_range] at ht hs
        exact mem_filter.mpr ⟨mem_range.mpr ht, by omega, by omega⟩
      · rintro ⟨t1, s1⟩ hx1 ⟨t2, s2⟩ hx2 heq
        have h1' := (mem_filter.mp hx1).2; have h2' := (mem_filter.mp hx2).2
        dsimp only at heq h1' h2'; exact Prod.ext heq (by omega)
      · intro t ht; obtain ⟨htr, hle, hlt⟩ := mem_filter.mp ht
        refine ⟨(t, d - t), mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htr, mem_range.mpr hlt⟩, by omega⟩, rfl⟩
      · rintro ⟨t, s⟩ hx; have hsum := (mem_filter.mp hx).2; dsimp only at hsum; rw [hsum]
    have hg_sum_lt : ∀ (S : Finset ℕ), S ⊆ range b → (∑ t ∈ S, g t) < 2 ^ (f - 1) := by
      intro S hS
      let cnt : ℕ → ℕ := fun m =>
        ∑ t ∈ S, if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0
      have hpack_sum : ∑ t ∈ S, g t = packed sBit K cnt := by
        classical
        induction S using Finset.induction_on with
        | empty => simp [packed, word, cnt]
        | insert a S' ha ih =>
          rw [Finset.sum_insert ha, ih (Finset.Subset.trans (Finset.subset_insert _ _) hS), pack_add]
          exact pack_congr sBit K fun m _ => by simp only [cnt, Finset.sum_insert ha]
      rw [hpack_sum]
      have hcnt_fit : Fits sBit K cnt := fun m _ => by
        have hle : cnt m ≤ S.card := calc cnt m ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = S.card := by simp
        have hcard : S.card ≤ b := by simpa using Finset.card_le_card hS
        omega
      exact (packed_lt sBit K cnt hcnt_fit).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hc_lt1 : ∀ d < 2 * b - 1, c d < 2 ^ (f - 1) := fun d _ => hg_sum_lt _ (Finset.filter_subset _ _)
    have hc_top : c (2 * b - 2) < 2 ^ (f - 2) := by
      have hfilt : (range b).filter (fun t => t ≤ 2 * b - 2 ∧ 2 * b - 2 - t < b) = {b - 1} := by
        ext t; simp only [mem_filter, mem_range, mem_singleton]; omega
      have hct : c (2 * b - 2) = g (b - 1) := by dsimp only [c]; rw [hfilt, Finset.sum_singleton]
      rw [hct]; dsimp only [g]
      let hfn : ℕ → ℕ := fun m => if (b - 1) * f + (sBit * m + r) < len i ∧ oddLive (u i + ((b - 1) * f + (sBit * m + r))) then 1 else 0
      have hsplitK : packed sBit K hfn = packed sBit (K - 1) hfn + hfn (K - 1) * (2 ^ sBit) ^ (K - 1) := by
        unfold packed word; conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
      have hloK : packed sBit (K - 1) hfn < 2 ^ (sBit * (K - 1)) :=
        packed_lt sBit (K - 1) hfn (fun m _ => by dsimp only [hfn]; split_ifs; exact h1_lt; exact Nat.two_pow_pos _)
      have htop1 : hfn (K - 1) ≤ 1 := by dsimp only [hfn]; split_ifs <;> omega
      have hpowK : (2 ^ sBit) ^ (K - 1) = 2 ^ (sBit * (K - 1)) := (pow_mul 2 sBit (K - 1)).symm
      have hlt_top : packed sBit K hfn < 2 ^ (sBit * (K - 1) + 1) := by
        rw [hsplitK, hpowK, pow_succ']
        have : hfn (K - 1) * 2 ^ (sBit * (K - 1)) ≤ 1 * 2 ^ (sBit * (K - 1)) := Nat.mul_le_mul_right _ htop1
        omega
      have hexp_le : sBit * (K - 1) + 1 ≤ f - 2 := by
        have : sBit * (K - 1) + sBit = sBit * K := by rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right sBit hKpos)]
        omega
      exact hlt_top.trans_le (Nat.pow_le_pow_right (by decide) hexp_le)
    have h4prod : 4 * (selFn i * ones f b) < 2 ^ (W + (f * b - f)) := by
      rw [hsel_i, hprod_expand]
      have h1 := hpacked_slack 2 (2 * b - 1) c (by omega) (by omega)
        (fun d hd => (hc_lt1 d (by omega)).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
        (by rw [show 2 * b - 1 - 1 = 2 * b - 2 by omega]; exact hc_top)
      refine h1.trans_le (Nat.pow_le_pow_right (by decide) ?_)
      have : f * (2 * b - 1) = f * b + (f * b - f) := by
        have e : 2 * b - 1 = b + (b - 1) := by omega
        rw [e, Nat.mul_add, Nat.mul_sub, Nat.mul_one]
      omega
    have hcb1 : c (b - 1) = packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r)) := by
      dsimp only [c]
      have hfilt : (range b).filter (fun t => t ≤ b - 1 ∧ b - 1 - t < b) = range b := by
        ext t; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      have hps : ∀ M, ∑ t ∈ range M, g t = packed sBit K (fun m =>
          ∑ t ∈ range M, if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0) := by
        intro M; induction M with
        | zero => simp [packed, word]
        | succ M ih => rw [Finset.sum_range_succ, ih, pack_add]; exact pack_congr sBit K fun m _ => by rw [Finset.sum_range_succ]
      rw [hps b]; refine pack_congr sBit K fun m hm => ?_
      have hmr_lt : sBit * m + r < f := by
        have : sBit * m ≤ sBit * (K - 1) := Nat.mul_le_mul_left sBit (by omega); omega
      unfold localCount; rw [Finset.card_filter]
      have hsum_card : (∑ t ∈ range b, if t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))) then 1 else 0) =
          ((range b).filter (fun t => t * f + (sBit * m + r) < len i ∧ oddLive (u i + (t * f + (sBit * m + r))))).card :=
        (Finset.card_filter ..).symm
      have hcard_rhs : (∑ s ∈ range (len i), if (oddLive (u i + s) && decide (s % f = sBit * m + r)) = true then 1 else 0) =
          ((range (len i)).filter (fun s => oddLive (u i + s) && decide (s % f = sBit * m + r))).card :=
        (Finset.card_filter ..).symm
      rw [hsum_card, hcard_rhs]
      apply Finset.card_bij (fun t _ => t * f + (sBit * m + r))
      · intro t ht; obtain ⟨_, hlt, hlv⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlv, by rw [Nat.mul_comm t f, Nat.mul_add_mod, Nat.mod_eq_of_lt hmr_lt]⟩
      · intro t1 _ t2 _ heq; exact Nat.eq_of_mul_eq_mul_right hf_pos (by omega)
      · intro s hs; obtain ⟨hsl, hpr⟩ := mem_filter.mp hs; have hsl' : s < len i := mem_range.mp hsl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        have hsb : s / f < b := (Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [Nat.mul_comm]; exact hsl'.trans_le (hlen i hi))
        have hs_eq : (s / f) * f + (sBit * m + r) = s := by have d := Nat.div_add_mod s f; rw [hpr.2] at d; linarith
        exact ⟨s / f, mem_filter.mpr ⟨mem_range.mpr hsb, hs_eq.symm ▸ hsl', hs_eq.symm ▸ hpr.1⟩, hs_eq⟩
    have hcnt_fit : Fits sBit K (fun m => localCount f (u i) (len i) (sBit * m + r)) := fun m _ => by
      have hle := localCount_le (f := f) (u := u i) (len := len i) (r := sBit * m + r) hf_pos
      have hdiv : (len i + f - 1) / f ≤ b := by
        have hli := hlen i hi; have : b * f = f * b := Nat.mul_comm b f
        exact (Nat.div_le_iff_le_mul_add_pred hf_pos).mpr (by omega)
      exact (hle.trans hdiv).trans_lt hblt
    refine ⟨h4prod, packed f (b - 1) c, packed f (b - 1) (fun d => c (b + d)), ?_, ?_, packed_lt sBit K _ hcnt_fit⟩
    · rw [hsel_i, hprod_expand, ← hcb1]
      have hsp1 : 2 * b - 1 = b + (b - 1) := by omega
      have hsp2 : b = (b - 1) + 1 := by omega
      have hfb1 : f * (b - 1) = f * b - f := by rw [Nat.mul_sub, Nat.mul_one]
      have h1 : packed f (2 * b - 1) c = packed f b c + (2 ^ f) ^ b * packed f (b - 1) (fun d => c (b + d)) := by
        conv_lhs => rw [hsp1]; exact Cyclo43.Words.split (2 ^ f) b (b - 1) c
      have h2 : packed f b c = packed f (b - 1) c + (2 ^ f) ^ (b - 1) * packed f 1 (fun d => c ((b - 1) + d)) := by
        conv_lhs => rw [hsp2]; exact Cyclo43.Words.split (2 ^ f) (b - 1) 1 c
      have h3 : packed f 1 (fun d => c ((b - 1) + d)) = c (b - 1) := by simp [packed, word]
      rw [h1, h2, h3, ← pow_mul, ← pow_mul, hfb1]; ring
    · by_cases hb1 : b = 1
      · subst hb1; simp [packed, word]
      · have hq := hpacked_slack 1 (b - 1) c (by omega) (by omega)
          (fun d hd => (hc_lt1 d (by omega)).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
          (hc_lt1 (b - 1 - 1) (by omega))
        rw [pow_one, show f * (b - 1) = f * b - f by rw [Nat.mul_sub, Nat.mul_one]] at hq; exact hq
  have hplo_lt : ∀ i ≤ n, 2 * (∑ j ∈ range i, (selFn j * ones f b) * (2 ^ W) ^ j) < 2 ^ (W * i + (f * b - f)) := by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi; rw [Finset.sum_range_succ, Nat.mul_add]
      have hprev := ih (by omega); have hcur := (hlane_decomp i (by omega)).1
      have hpos_exp : 1 ≤ W * (i + 1) + (f * b - f) := by have : W ≤ W * (i + 1) := Nat.le_mul_of_pos_right W (Nat.succ_pos i); omega
      have h2pow : 2 * 2 ^ (W * (i + 1) + (f * b - f) - 1) = 2 ^ (W * (i + 1) + (f * b - f)) := by rw [← pow_succ', Nat.sub_add_cancel hpos_exp]
      have hterm : 2 * ((selFn i * ones f b) * (2 ^ W) ^ i) < 2 ^ (W * (i + 1) + (f * b - f) - 1) := by
        rw [← pow_mul]
        have h4 : 4 * ((selFn i * ones f b) * 2 ^ (W * i)) < 2 ^ (W * (i + 1) + (f * b - f)) := by
          have : 2 ^ (W * (i + 1) + (f * b - f)) = 2 ^ (W + (f * b - f)) * 2 ^ (W * i) := by rw [← pow_add]; congr 1; rw [Nat.mul_succ]; omega
          rw [this, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hcur (Nat.two_pow_pos _)
        omega
      have hprev_le : 2 ^ (W * i + (f * b - f)) ≤ 2 ^ (W * (i + 1) + (f * b - f) - 1) :=
        Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
      omega
  have hf_le_W : f ≤ W := (Nat.le_mul_of_pos_right f hb).trans hW
  have hout_eq : ones W n * ((1 <<< (sBit * K)) - 1) = mask W n (sBit * K) := by rw [mask, Nat.one_shiftLeft, Nat.mul_comm]
  rw [hout_eq]
  have hres_fit : Fits W n (fun i => packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r))) := fun i hi => by
    obtain ⟨_, _, _, _, _, hC⟩ := hlane_decomp i hi; exact hC.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmask_lt : mask W n (sBit * K) < (2 ^ W) ^ n := by
    rw [mask_eq W n (sBit * K) hW_pos]
    exact word_bound (2 ^ W) n _ (Nat.two_pow_pos W) (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  apply extWord hW_pos (Nat.lt_of_le_of_lt Nat.and_le_right hmask_lt) hres_fit
  intro i hi
  have hml : lane W i (mask W n (sBit * K)) = 2 ^ (sBit * K) - 1 := by
    rw [mask_eq W n (sBit * K) hW_pos]
    exact lane_word W n _ (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by omega))) hi
  have hl_mask := lane_shift_mask (w := W) (i := i) (k := sBit * K) (s := 0)
    (x := (packed W n selFn * ones f b) >>> (f * b - f)) (mask := mask W n (sBit * K)) (by omega) hml
  simp only [Nat.shiftRight_zero] at hl_mask; rw [hl_mask]
  obtain ⟨_, L, H, hdecomp, h2L, hC_lt⟩ := hlane_decomp i hi
  set C := packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r))
  set P_lo := ∑ j ∈ range i, (selFn j * ones f b) * (2 ^ W) ^ j
  set P_hi := ∑ j ∈ range (n - (i + 1)), (selFn (i + 1 + j) * ones f b) * (2 ^ W) ^ j
  have hP_split : packed W n selFn * ones f b =
      P_lo + (selFn i * ones f b) * 2 ^ (W * i) + P_hi * 2 ^ (W * (i + 1)) := by
    dsimp only [P_lo, P_hi]; unfold packed word; rw [Finset.sum_mul]
    have h1 : ∀ j, selFn j * (2 ^ W) ^ j * ones f b = (selFn j * ones f b) * (2 ^ W) ^ j := fun j => by ring
    simp_rw [h1]
    conv_lhs => rw [show n = (i + 1) + (n - (i + 1)) by omega, Finset.sum_range_add, Finset.sum_range_succ]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) rfl; rw [← pow_mul]
    · rw [Finset.sum_mul]; refine sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_mul, Nat.mul_assoc (selFn (i + 1 + j) * ones f b), ← pow_add]; congr 2; ring
  set E := W * i + (f * b - f)
  have hlow_lt : P_lo + L * 2 ^ (W * i) < 2 ^ E := by
    have h1 : 2 * P_lo < 2 ^ E := hplo_lt i (by omega)
    have h2 : 2 * (L * 2 ^ (W * i)) < 2 ^ E := by
      have : 2 ^ E = 2 ^ (f * b - f) * 2 ^ (W * i) := by rw [← pow_add]; congr 1; omega
      rw [this, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h2L (Nat.two_pow_pos _)
    omega
  have hP_form : packed W n selFn * ones f b =
      (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E +
      (H * 2 ^ (f - sBit * K) + P_hi * 2 ^ (W - (f * b - f) - sBit * K)) * 2 ^ (E + sBit * K) := by
    rw [hP_split, hdecomp]
    have hfb_id : f * b - f + f = f * b := Nat.sub_add_cancel (Nat.le_mul_of_pos_right f hb)
    have hE1 : 2 ^ (f * b - f) * 2 ^ (W * i) = 2 ^ E := by rw [← pow_add]; congr 1; omega
    have hE2 : 2 ^ (f * b) * 2 ^ (W * i) = 2 ^ (f - sBit * K) * 2 ^ (E + sBit * K) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hE3 : 2 ^ (W * (i + 1)) = 2 ^ (W - (f * b - f) - sBit * K) * 2 ^ (E + sBit * K) := by rw [← pow_add]; congr 1; rw [Nat.mul_succ]; omega
    calc P_lo + (L + C * 2 ^ (f * b - f) + H * 2 ^ (f * b)) * 2 ^ (W * i) + P_hi * 2 ^ (W * (i + 1))
        = (P_lo + L * 2 ^ (W * i)) + C * (2 ^ (f * b - f) * 2 ^ (W * i)) + H * (2 ^ (f * b) * 2 ^ (W * i)) + P_hi * 2 ^ (W * (i + 1)) := by ring
      _ = (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E + H * (2 ^ (f - sBit * K) * 2 ^ (E + sBit * K)) +
            P_hi * (2 ^ (W - (f * b - f) - sBit * K) * 2 ^ (E + sBit * K)) := by rw [hE1, hE2, hE3]
      _ = _ := by ring
  unfold lane
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : sBit * K ≤ W)),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
    show (f * b - f) + W * i = E by omega, hP_form, pow_add 2 E (sBit * K)]
  set U := H * 2 ^ (f - sBit * K) + P_hi * 2 ^ (W - (f * b - f) - sBit * K)
  have hform2 : (P_lo + L * 2 ^ (W * i)) + C * 2 ^ E + U * (2 ^ E * 2 ^ (sBit * K)) =
      (P_lo + L * 2 ^ (W * i)) + (C + U * 2 ^ (sBit * K)) * 2 ^ E := by ring
  rw [hform2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos E), Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC_lt]
def scatter8L (K k3 m3 k2 m2 k1 m1 k0 m0 x : ℕ) : ℕ :=
  load (if 8 < K then (x &&& k3) ||| ((x &&& m3) <<< 448) else x) fun y0 =>
  load (if 4 < K then (y0 &&& k2) ||| ((y0 &&& m2) <<< 224) else y0) fun y1 =>
  load (if 2 < K then (y1 &&& k1) ||| ((y1 &&& m1) <<< 112) else y1) fun y2 =>
    if 1 < K then (y2 &&& k0) ||| ((y2 &&& m0) <<< 56) else y2
theorem scatter8L_eq (K k3 m3 k2 m2 k1 m1 k0 m0 x : ℕ) :
    scatter8L K k3 m3 k2 m2 k1 m1 k0 m0 x = scatter8Pre K k3 m3 k2 m2 k1 m1 k0 m0 x := by
  unfold scatter8L scatter8Pre; simp only [load_eq, force_eq]
def remToPL (f p m28 : ℕ) (cm64toP : List (ℕ × ℕ × ℕ)) (sm64toP : List (ℕ × ℕ)) (e64 : ℕ) : ℕ :=
  load (rem64 f m28 e64) fun r64 =>
    if p < 64 then applyCompactL cm64toP r64
    else if p = 64 then r64
    else applySpreadL sm64toP r64
theorem remToPL_eq {f p g : ℕ} (hf : 9 ≤ f) (hf105 : f ≤ 105) (hfp : f ≤ p)
    (u : ℕ → ℕ) (hu : ∀ i < 2 ^ g, u i ≤ 500000000) :
    remToPL f p (pat1 64 g * ((1 <<< 28) - 1))
      (if p < 64 then mkCompactMasks g 64 p else [])
      (if 64 < p then mkSpreadMasks g 64 p else [])
      (packed 64 (2 ^ g) u) = packed p (2 ^ g) (fun i => u i % f) := by
  unfold remToPL; rw [load_eq, pat1_eq 64 g (by decide), rem64_eq hf hf105 u hu]
  have hf_pos : 0 < f := by omega
  have hp_pos : 0 < p := by omega
  have hfit64 : Fits 64 (2 ^ g) (fun i => u i % f) := fun i _ => (Nat.mod_lt (u i) hf_pos).trans (by omega)
  have hfitP : Fits p (2 ^ g) (fun i => u i % f) := fun i _ =>
    (Nat.mod_lt (u i) hf_pos).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hfp))
  by_cases hlt : p < 64
  · rw [ite_eq_left hlt, ite_eq_left hlt, applyCompactL_eq]; exact applyCompactMasks_eq g 64 p hp_pos hlt.le _ hfitP
  · rw [ite_eq_right hlt]
    by_cases heq : p = 64
    · subst heq; simp
    · rw [ite_eq_right heq, ite_eq_left (by omega : 64 < p), applySpreadL_eq]
      exact applySpreadMasks_eq g 64 p (by decide) (by omega) _ hfit64
private theorem shl_packedL {w n s : ℕ} (f : ℕ → ℕ) :
    packed w n f <<< s = packed w n (fun i => f i <<< s) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]; exact pack_congr w n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
def packMainL (f b sBit K hitsM outM x' : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    load acc fun acc =>
    load (groupGMPL f b hitsM outM x' r) fun c =>
      packMainL f b sBit K hitsM outM x' r (acc + (c <<< (r * (sBit * K))))
def packTailL (f b sBit baseR pat outT x' : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc =>
    load acc fun acc =>
    load (groupGMPL f b pat outT x' (baseR + t)) fun c =>
      packTailL f b sBit baseR pat outT x' t (acc + (c <<< (sBit * (baseR + t))))
def unPackScatterL (sBit K maskMainP pk : ℕ) (scat : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    load acc fun acc =>
    load ((pk >>> (r * (sBit * K))) &&& maskMainP) fun c =>
    load (scat c) fun s =>
      unPackScatterL sBit K maskMainP pk scat r (acc + (s <<< (sBit * r)))
private theorem packMainL_eq {W' f b sBit K g : ℕ} (hs : 2 ≤ sBit) (hf : 3 ≤ f) (hb : 0 < b)
    (hKpos : 0 < K) (hsK : sBit * K < f) (hWfb : f * b ≤ W') (hblt : b < 2 ^ sBit)
    (hlastAll : sBit * (K - 1) + (sBit - 1) < f)
    (u len : ℕ → ℕ) (hlen : ∀ i < 2 ^ g, len i ≤ f * b) :
    let opW' := ones W' (2 ^ g); let pat := repeatBits f b opW'
    let hitsM := pat * ones sBit K; let outM := opW' * ((1 <<< (sBit * K)) - 1)
    let x' := packed W' (2 ^ g) (fun i => oddPayload (u i) (len i))
    ∀ R ≤ sBit, ∀ acc : ℕ → ℕ,
      packMainL f b sBit K hitsM outM x' R (packed W' (2 ^ g) acc) =
      packed W' (2 ^ g) (fun i => acc i +
        ∑ r ∈ range R, packed sBit K (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * K))) := by
  dsimp only; intro R; induction R with
  | zero => intro _ acc; simp [packMainL]
  | succ R ih =>
    intro hR acc; unfold packMainL; rw [load_eq, load_eq]
    rw [groupGMPL_eq hs hf hb hKpos hsK (by omega) hWfb hblt u len hlen, shl_packedL, pack_add, ih (by omega)]
    refine pack_congr W' (2 ^ g) fun i _ => by rw [Finset.sum_range_succ, Nat.shiftLeft_eq]; ring
private theorem packTailL_eq {W' f b sBit K g : ℕ} (hs : 2 ≤ sBit) (hf : 3 ≤ f) (hb : 0 < b)
    (hs1 : sBit < f) (hsK : sBit * K < f) (hWfb : f * b ≤ W') (hblt : b < 2 ^ sBit)
    (u len : ℕ → ℕ) (hlen : ∀ i < 2 ^ g, len i ≤ f * b) :
    let opW' := ones W' (2 ^ g); let pat := repeatBits f b opW'
    let outT := opW' * ((1 <<< sBit) - 1)
    let x' := packed W' (2 ^ g) (fun i => oddPayload (u i) (len i))
    ∀ T, sBit * K + T ≤ f → ∀ acc : ℕ → ℕ,
      packTailL f b sBit (sBit * K) pat outT x' T (packed W' (2 ^ g) acc) =
      packed W' (2 ^ g) (fun i => acc i +
        ∑ t ∈ range T, localCount f (u i) (len i) (sBit * K + t) * (2 ^ sBit) ^ (sBit * K + t)) := by
  dsimp only; intro T; induction T with
  | zero => intro _ acc; simp [packTailL]
  | succ T ih =>
    intro hT acc; unfold packTailL; rw [load_eq, load_eq]
    have hpat1 : repeatBits f b (ones W' (2 ^ g)) = repeatBits f b (ones W' (2 ^ g)) * ones sBit 1 := by
      have : ones sBit 1 = 1 := by simp [ones_eq sBit 1 (by omega), packed, word]
      rw [this, Nat.mul_one]
    have hout1 : ones W' (2 ^ g) * ((1 <<< sBit) - 1) = ones W' (2 ^ g) * ((1 <<< (sBit * 1)) - 1) := by rw [Nat.mul_one]
    have hgrp := groupGMPL_eq (W := W') (f := f) (b := b) (sBit := sBit) (K := 1) (n := 2 ^ g) (r := sBit * K + T)
      hs hf hb (by decide) (by omega) (by omega) hWfb hblt u len hlen
    dsimp only at hgrp; rw [← hpat1, ← hout1] at hgrp; rw [hgrp]
    have h1 : ∀ i, packed sBit 1 (fun m => localCount f (u i) (len i) (sBit * m + (sBit * K + T))) =
        localCount f (u i) (len i) (sBit * K + T) := fun i => by simp [packed, word]
    simp_rw [h1]; rw [shl_packedL, pack_add, ih (by omega)]
    refine pack_congr W' (2 ^ g) fun i _ => by rw [Finset.sum_range_succ, Nat.shiftLeft_eq, ← pow_mul]; ring
private theorem sum_scatterS_eq (sBit K : ℕ) (v : ℕ → ℕ) :
    (∑ r ∈ range sBit, packed (sBit * sBit) K (fun m => v (sBit * m + r)) * 2 ^ (sBit * r)) =
      packed sBit (sBit * K) v := by
  induction K with
  | zero => simp [packed, word]
  | succ K ih =>
    have hstep : ∀ r ∈ range sBit,
        packed (sBit * sBit) (K + 1) (fun m => v (sBit * m + r)) * 2 ^ (sBit * r) =
        packed (sBit * sBit) K (fun m => v (sBit * m + r)) * 2 ^ (sBit * r) +
        v (sBit * K + r) * (2 ^ sBit) ^ (sBit * K + r) := fun r _ => by
      unfold packed word; rw [Finset.sum_range_succ, Nat.add_mul, Nat.mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; congr 1; congr 1; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, show sBit * (K + 1) = sBit * K + sBit by ring]
    unfold packed word; rw [Finset.sum_range_add]
private theorem packed_slice_lane_eq {p n s k : ℕ} (hp : 0 < p) (hsk : s + k ≤ p)
    (v : ℕ → ℕ) (hv : Fits p n v) :
    (packed p n v >>> s) &&& (ones p n * ((1 <<< k) - 1)) = packed p n (fun i => (v i >>> s) % 2 ^ k) := by
  have h1 : ones p n * ((1 <<< k) - 1) = Low43.HistLanes.mask p n k := by rw [Low43.HistLanes.mask]; rfl
  rw [h1]; have hs := Low43.HistLanes.slice_eq hp s k v hv (by omega); rw [Low43.HistLanes.slice] at hs; exact hs
private theorem packed_and_tail_eq {p n B T : ℕ} (hp : 0 < p) (hBT : B + T ≤ p)
    (lo hi : ℕ → ℕ) (hlo : ∀ i < n, lo i < 2 ^ B) (hhi : ∀ i < n, hi i < 2 ^ T) :
    packed p n (fun i => lo i + hi i * 2 ^ B) &&& (ones p n * (((1 <<< T) - 1) <<< B)) =
      packed p n (fun i => hi i * 2 ^ B) := by
  have hmlt : (((1 <<< T) - 1) <<< B) < 2 ^ p := by
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← pow_add]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hvfit : Fits p n (fun i => lo i + hi i * 2 ^ B) := fun i hi' => by
    have h1 := hlo i hi'; have h2 := hhi i hi'
    have : lo i + hi i * 2 ^ B < 2 ^ (B + T) := by rw [pow_add]; nlinarith
    exact this.trans_le (Nat.pow_le_pow_right (by decide) hBT)
  rw [constant_eq p n _ hp, packed_andL hp _ _ hvfit (fun _ _ => hmlt)]
  refine pack_congr p n fun i hi' => ?_
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.mul_comm (hi i) (2 ^ B), Nat.add_comm (lo i), Nat.testBit_two_pow_mul_add _ (hlo i hi'), Nat.testBit_two_pow_mul]
  by_cases hk : B ≤ k
  · simp only [hk, decide_true, Bool.true_and, show ¬ k < B by omega, if_false]
    by_cases hk2 : k - B < T
    · simp [hk2]
    · rw [decide_eq_false hk2, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hhi i hi').trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · simp [hk, show k < B by omega]
private theorem extract_packed_chunk {sBit K : ℕ} (v : ℕ → ℕ)
    (hv : ∀ r < sBit, v r < 2 ^ (sBit * K)) (tail : ℕ) {r : ℕ} (hr : r < sBit) :
    (((∑ j ∈ range sBit, v j * 2 ^ (j * (sBit * K))) + tail * 2 ^ (sBit * (sBit * K))) >>> (r * (sBit * K))) % 2 ^ (sBit * K) = v r := by
  have hsp : packed (sBit * K) sBit v = ∑ j ∈ range sBit, v j * 2 ^ (j * (sBit * K)) := by
    unfold packed word; refine sum_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm (sBit * K) j]
  rw [← hsp]
  have h1 : (packed (sBit * K) sBit v + tail * 2 ^ (sBit * (sBit * K))) =
      packed (sBit * K) sBit v + (tail * 2 ^ ((sBit - r) * (sBit * K))) * 2 ^ (r * (sBit * K)) := by
    rw [Nat.mul_assoc, ← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hdv : 2 ^ (sBit * K) ∣ 2 ^ ((sBit - r) * (sBit * K)) :=
    Nat.pow_dvd_pow 2 (by have h1 : 1 ≤ sBit - r := (by omega); exact Nat.le_mul_of_pos_left (sBit * K) h1)
  obtain ⟨q2, hq2⟩ := hdv
  rw [Nat.shiftRight_eq_div_pow, h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), hq2,
    show tail * (2 ^ (sBit * K) * q2) = (tail * q2) * 2 ^ (sBit * K) by ring, Nat.add_mul_mod_self_right]
  have hl := lane_word (sBit * K) sBit v hv hr
  unfold lane at hl; rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (sBit * K) r] at hl; exact hl
private theorem unPackScatterL_eq {p sBit K n : ℕ} (hs : 0 < sBit) (hK : 0 < K) (hsp : sBit * (sBit * K) ≤ p)
    (v : ℕ → ℕ → ℕ → ℕ) (hv : ∀ i < n, ∀ r < sBit, Fits sBit K (v i r))
    (tail : ℕ → ℕ) (htail : ∀ i < n, tail i * 2 ^ (sBit * (sBit * K)) < 2 ^ p)
    (scat : ℕ → ℕ) (hscat : ∀ (w : ℕ → ℕ → ℕ), (∀ i < n, Fits sBit K (w i)) →
      scat (packed p n (fun i => packed sBit K (w i))) = packed p n (fun i => packed (sBit * sBit) K (w i))) :
    let pk := packed p n (fun i =>
      (∑ r ∈ range sBit, packed sBit K (v i r) * 2 ^ (r * (sBit * K))) + tail i * 2 ^ (sBit * (sBit * K)))
    ∀ R ≤ sBit, ∀ acc : ℕ → ℕ,
      unPackScatterL sBit K (ones p n * ((1 <<< (sBit * K)) - 1)) pk scat R (packed p n acc) =
      packed p n (fun i => acc i + ∑ r ∈ range R, packed (sBit * sBit) K (v i r) * 2 ^ (sBit * r)) := by
  dsimp only
  have hp_pos : 0 < p := by have : 0 < sBit * (sBit * K) := Nat.mul_pos hs (Nat.mul_pos hs hK); omega
  have hpk_fit : Fits p n (fun i =>
      (∑ r ∈ range sBit, packed sBit K (v i r) * 2 ^ (r * (sBit * K))) + tail i * 2 ^ (sBit * (sBit * K))) := fun i hi => by
    have hsum_lt : ∑ r ∈ range sBit, packed sBit K (v i r) * 2 ^ (r * (sBit * K)) < 2 ^ (sBit * (sBit * K)) := by
      have : ∑ r ∈ range sBit, packed sBit K (v i r) * 2 ^ (r * (sBit * K)) = packed (sBit * K) sBit (fun r => packed sBit K (v i r)) := by
        unfold packed word; refine sum_congr rfl fun r _ => by rw [← pow_mul, Nat.mul_comm (sBit * K) r]
      rw [this, Nat.mul_comm sBit (sBit * K)]
      exact packed_lt (sBit * K) sBit _ (fun r hr => packed_lt sBit K _ (hv i hi r hr))
    have ht := htail i hi
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hsp
    have htl : tail i < q := by rw [hq, Nat.mul_comm] at ht; exact Nat.lt_of_mul_lt_mul_left ht
    rw [hq]; nlinarith [Nat.two_pow_pos (sBit * (sBit * K))]
  intro R; induction R with
  | zero => intro _ acc; simp [unPackScatterL]
  | succ R ih =>
    intro hR acc; unfold unPackScatterL; rw [load_eq, load_eq, load_eq]
    have hsk_le : R * (sBit * K) + sBit * K ≤ p := by
      have : R * (sBit * K) + sBit * K = (R + 1) * (sBit * K) := by ring
      rw [this]; exact (Nat.mul_le_mul_right _ hR).trans hsp
    rw [packed_slice_lane_eq hp_pos hsk_le _ hpk_fit]
    have hex : packed p n (fun i => (((∑ r ∈ range sBit, packed sBit K (v i r) * 2 ^ (r * (sBit * K))) +
        tail i * 2 ^ (sBit * (sBit * K))) >>> (R * (sBit * K))) % 2 ^ (sBit * K)) =
        packed p n (fun i => packed sBit K (v i R)) :=
      pack_congr p n fun i hi => extract_packed_chunk (fun r => packed sBit K (v i r))
        (fun r hr => packed_lt sBit K _ (hv i hi r hr)) (tail i) (by omega)
    rw [hex, hscat (fun i => v i R) (fun i hi => hv i hi R (by omega)), shl_packedL, pack_add, ih (by omega)]
    refine pack_congr p n fun i _ => by rw [Finset.sum_range_succ, Nat.shiftLeft_eq]; ring
def projR2NS_SBL (W W' f b sBit K pat hitsM outM outT maskMainP tailMaskP : ℕ)
    (smWtoW' : List (ℕ × ℕ)) (cmW'toP : List (ℕ × ℕ × ℕ)) (scat : ℕ → ℕ) (x : ℕ) : ℕ :=
  let p := sBit * f
  load (if W = W' then x else applySpreadL smWtoW' x) fun x' =>
  load (packMainL f b sBit K hitsM outM x' sBit 0) fun mAcc =>
  load (packTailL f b sBit (sBit * K) pat outT x' (f - sBit * K) mAcc) fun tot =>
  load (if W' = p then tot else applyCompactL cmW'toP tot) fun pk =>
  load (pk &&& tailMaskP) fun tailPart =>
    unPackScatterL sBit K maskMainP pk scat sBit tailPart
theorem projR2NS_SBL_eq {W W' f b sBit g : ℕ} (hW : 0 < W) (hWW' : W ≤ W')
    (hs : sBit = 4 ∨ sBit = 8) (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hb : 0 < b) (hblt : b < 2 ^ sBit) (hWfb : f * b ≤ W') (hWp : sBit * f ≤ W')
    (u len : ℕ → ℕ) (hlenW : ∀ i < 2 ^ g, len i ≤ W) (hlenFB : ∀ i < 2 ^ g, len i ≤ f * b)
    (scat : ℕ → ℕ) (hscat : ∀ (w : ℕ → ℕ → ℕ), (∀ i < 2 ^ g, Fits sBit (f / sBit) (w i)) →
      scat (packed (sBit * f) (2 ^ g) (fun i => packed sBit (f / sBit) (w i))) =
      packed (sBit * f) (2 ^ g) (fun i => packed (sBit * sBit) (f / sBit) (w i))) :
    let K := f / sBit; let p := sBit * f; let opW' := pat1 W' g; let opP := pat1 p g
    let pat := repeatBits f b opW'
    let hitsM := pat * repeatBitsBin 5 sBit K 1
    let outM := opW' * ((1 <<< (sBit * K)) - 1)
    let outT := opW' * ((1 <<< sBit) - 1)
    let maskMainP := opP * ((1 <<< (sBit * K)) - 1)
    let tailMaskP := opP * (((1 <<< (sBit * (f - sBit * K))) - 1) <<< (sBit * (sBit * K)))
    projR2NS_SBL W W' f b sBit K pat hitsM outM outT maskMainP tailMaskP
      (if W = W' then [] else mkSpreadMasks g W W')
      (if W' = p then [] else mkCompactMasks g W' p) scat
      (packed W (2 ^ g) (fun i => oddPayload (u i) (len i))) =
      packed p (2 ^ g) (fun i => packed sBit f (fun r => localCount f (u i) (len i) r)) := by
  dsimp only; unfold projR2NS_SBL; dsimp only
  rw [load_eq, load_eq, load_eq, load_eq, load_eq]
  have hs2 : 2 ≤ sBit := by rcases hs with rfl | rfl <;> omega
  have hs_pos : 0 < sBit := by omega
  have hW'pos : 0 < W' := by omega
  have hp_pos : 0 < sBit * f := Nat.mul_pos hs_pos (by omega)
  have hKpos : 0 < f / sBit := by rcases hs with rfl | rfl <;> omega
  have hsK_lt : sBit * (f / sBit) < f := by rcases hs with rfl | rfl <;> omega
  have hlastAll : sBit * (f / sBit - 1) + (sBit - 1) < f := by rcases hs with rfl | rfl <;> omega
  have hK32 : f / sBit < 2 ^ 5 := by rcases hs with rfl | rfl <;> omega
  have hs1 : sBit < f := by rcases hs with rfl | rfl <;> omega
  rw [pat1_eq W' g hW'pos, pat1_eq (sBit * f) g hp_pos,
    repeatBitsBin_eq 5 sBit (f / sBit) 1 hs_pos (Nat.one_lt_two_pow_iff.mpr hs_pos.ne') hK32,
    ← ones_eq sBit (f / sBit) hs_pos]
  have hpay_fit : Fits W (2 ^ g) (fun i => oddPayload (u i) (len i)) := fun i hi =>
    (oddPayload_lt (u i) (len i)).trans_le (Nat.pow_le_pow_right (by decide) (hlenW i hi))
  have hx' : (if W = W' then packed W (2 ^ g) (fun i => oddPayload (u i) (len i))
      else applySpreadL (if W = W' then [] else mkSpreadMasks g W W') (packed W (2 ^ g) (fun i => oddPayload (u i) (len i)))) =
      packed W' (2 ^ g) (fun i => oddPayload (u i) (len i)) := by
    by_cases h : W = W'
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right h, applySpreadL_eq]; exact applySpreadMasks_eq g W W' hW hWW' _ hpay_fit
  rw [hx']
  have h0 : (0 : ℕ) = packed W' (2 ^ g) (fun _ => 0) := by simp [packed, word]
  rw [h0, packMainL_eq hs2 (by omega) hb hKpos hsK_lt hWfb hblt hlastAll u len hlenFB sBit le_rfl _]
  simp only [Nat.zero_add]
  rw [packTailL_eq hs2 (by omega) hb hs1 hsK_lt hWfb hblt u len hlenFB (f - sBit * (f / sBit)) (by omega) _]
  let tailVal : ℕ → ℕ := fun i => packed sBit (f - sBit * (f / sBit)) (fun t => localCount f (u i) (len i) (sBit * (f / sBit) + t))
  have hcnt_lt : ∀ i < 2 ^ g, ∀ r, localCount f (u i) (len i) r < 2 ^ sBit := fun i hi r => by
    have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
    have hdiv : (len i + f - 1) / f ≤ b := by
      have hli := hlenFB i hi; have : b * f = f * b := Nat.mul_comm b f
      exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
    omega
  have htail_rew : ∀ i, ∑ t ∈ range (f - sBit * (f / sBit)),
      localCount f (u i) (len i) (sBit * (f / sBit) + t) * (2 ^ sBit) ^ (sBit * (f / sBit) + t) =
      tailVal i * 2 ^ (sBit * (sBit * (f / sBit))) := fun i => by
    dsimp only [tailVal]; unfold packed word; rw [Finset.sum_mul]
    refine sum_congr rfl fun t _ => by rw [Nat.mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_comm t]
  simp_rw [htail_rew]
  have hBT : sBit * (sBit * (f / sBit)) + sBit * (f - sBit * (f / sBit)) = sBit * f := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hsK_lt.le]
  have hlo_lt : ∀ i < 2 ^ g, ∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit))) <
      2 ^ (sBit * (sBit * (f / sBit))) := fun i hi => by
    have heq : ∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit))) =
        packed (sBit * (f / sBit)) sBit (fun r => packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r))) := by
      unfold packed word; refine sum_congr rfl fun r _ => by rw [← pow_mul, Nat.mul_comm (sBit * (f / sBit)) r]
    rw [heq, Nat.mul_comm sBit (sBit * (f / sBit))]
    exact packed_lt _ _ _ (fun r _ => packed_lt sBit (f / sBit) _ (fun m _ => hcnt_lt i hi _))
  have htail_lt : ∀ i < 2 ^ g, tailVal i < 2 ^ (sBit * (f - sBit * (f / sBit))) := fun i hi =>
    packed_lt sBit _ _ (fun t _ => hcnt_lt i hi _)
  have hpk_fit : Fits (sBit * f) (2 ^ g) (fun i =>
      (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
      tailVal i * 2 ^ (sBit * (sBit * (f / sBit)))) := fun i hi => by
    dsimp only; have h1 := hlo_lt i hi; have h2 := htail_lt i hi
    have h3 : (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
        tailVal i * 2 ^ (sBit * (sBit * (f / sBit))) < 2 ^ (sBit * (sBit * (f / sBit)) + sBit * (f - sBit * (f / sBit))) := by
      rw [pow_add]
      calc (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
            tailVal i * 2 ^ (sBit * (sBit * (f / sBit)))
          < 2 ^ (sBit * (sBit * (f / sBit))) + tailVal i * 2 ^ (sBit * (sBit * (f / sBit))) := Nat.add_lt_add_right h1 _
        _ = (tailVal i + 1) * 2 ^ (sBit * (sBit * (f / sBit))) := by ring
        _ ≤ 2 ^ (sBit * (f - sBit * (f / sBit))) * 2 ^ (sBit * (sBit * (f / sBit))) := Nat.mul_le_mul_right _ h2
        _ = _ := Nat.mul_comm _ _
    rwa [hBT] at h3
  have hpk : (if W' = sBit * f then packed W' (2 ^ g) (fun i =>
        (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
        tailVal i * 2 ^ (sBit * (sBit * (f / sBit))))
      else applyCompactL (if W' = sBit * f then [] else mkCompactMasks g W' (sBit * f)) (packed W' (2 ^ g) (fun i =>
        (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
        tailVal i * 2 ^ (sBit * (sBit * (f / sBit)))))) =
      packed (sBit * f) (2 ^ g) (fun i =>
        (∑ r ∈ range sBit, packed sBit (f / sBit) (fun m => localCount f (u i) (len i) (sBit * m + r)) * 2 ^ (r * (sBit * (f / sBit)))) +
        tailVal i * 2 ^ (sBit * (sBit * (f / sBit)))) := by
    by_cases h : W' = sBit * f
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right h, applyCompactL_eq]; exact applyCompactMasks_eq g W' (sBit * f) hp_pos hWp _ hpk_fit
  rw [hpk, packed_and_tail_eq hp_pos hBT.le _ tailVal hlo_lt htail_lt]
  have htail_mul_lt : ∀ i < 2 ^ g, tailVal i * 2 ^ (sBit * (sBit * (f / sBit))) < 2 ^ (sBit * f) := fun i hi => by
    have h2 := htail_lt i hi
    have : tailVal i * 2 ^ (sBit * (sBit * (f / sBit))) < 2 ^ (sBit * (sBit * (f / sBit)) + sBit * (f - sBit * (f / sBit))) := by
      rw [pow_add, Nat.mul_comm (2 ^ (sBit * (sBit * (f / sBit))))]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
    rwa [hBT] at this
  rw [unPackScatterL_eq hs_pos hKpos (by have := Nat.mul_le_mul_left sBit hsK_lt.le; omega)
    (fun i r m => localCount f (u i) (len i) (sBit * m + r)) (fun i hi _ _ m _ => hcnt_lt i hi _)
    tailVal htail_mul_lt scat hscat sBit le_rfl _]
  refine pack_congr (sBit * f) (2 ^ g) fun i _ => ?_
  rw [sum_scatterS_eq sBit (f / sBit) (fun r => localCount f (u i) (len i) r), Nat.add_comm, ← htail_rew i]
  unfold packed word
  have hf_eq : f = sBit * (f / sBit) + (f - sBit * (f / sBit)) := by omega
  conv_rhs => arg 1; rw [hf_eq]
  rw [Finset.sum_range_add]
def projBandPairTreeL (sbBits eBits rowSB : ℕ) (leaf : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, cnt, x, e =>
    if cnt = 0 then []
    else if cnt = 1 then leaf x e
    else
      let mid := cnt / 2
      load (x &&& ((1 <<< (sbBits * mid)) - 1)) fun xL =>
      load (x >>> (sbBits * mid)) fun xR =>
      load (e &&& ((1 <<< (eBits * mid)) - 1)) fun eL =>
      load (e >>> (eBits * mid)) fun eR =>
      loadList (projBandPairTreeL sbBits eBits rowSB leaf fuel mid xL eL) fun rL =>
      loadList (projBandPairTreeL sbBits eBits rowSB leaf fuel (cnt - mid) xR eR) fun rR =>
        concatRowLists (rowSB * mid) rL rR
theorem projBandPairTreeL_spec (sbBits eBits sBit g nRows : ℕ) (hsb : 0 < sbBits) (heb : 0 < eBits)
    (leaf : ℕ → ℕ → List ℕ) (sbFn eFn : ℕ → ℕ) (rowFn : ℕ → ℕ → ℕ) :
    ∀ fuel start cnt, 0 < cnt → cnt ≤ fuel →
      (∀ k < cnt, sbFn (start + k) < 2 ^ sbBits) →
      (∀ k < cnt, eFn (start + k) < 2 ^ eBits) →
      (∀ k < cnt, (leaf (sbFn (start + k)) (eFn (start + k))).length = nRows ∧
        ∀ j < nRows, (leaf (sbFn (start + k)) (eFn (start + k))).getD j 0 =
          packed sBit (2 ^ g) (fun i => rowFn j (2 ^ g * (start + k) + i))) →
      let res := projBandPairTreeL sbBits eBits (sBit * 2 ^ g) leaf fuel cnt
        (packed sbBits cnt (fun k => sbFn (start + k))) (packed eBits cnt (fun k => eFn (start + k)))
      res.length = nRows ∧
      ∀ j < nRows, res.getD j 0 = packed sBit (2 ^ g * cnt) (fun i => rowFn j (2 ^ g * start + i)) := by
  intro fuel; induction fuel with
  | zero => intro _ cnt hpos hle _ _ _; omega
  | succ fuel ih =>
    intro start cnt hpos hle hfitS hfitE hleaf; dsimp only; unfold projBandPairTreeL
    rw [ite_eq_right (by omega : cnt ≠ 0)]
    by_cases h1 : cnt = 1
    · subst h1; rw [ite_eq_left rfl]
      have h1s : packed sbBits 1 (fun k => sbFn (start + k)) = sbFn start := by simp [packed, word]
      have h1e : packed eBits 1 (fun k => eFn (start + k)) = eFn start := by simp [packed, word]
      rw [h1s, h1e, Nat.mul_one]; simpa only [Nat.add_zero] using hleaf 0 hpos
    · rw [ite_eq_right h1, load_eq, load_eq, load_eq, load_eq, loadList_eq, loadList_eq]
      set mid := cnt / 2
      have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
      have hrmpos : 0 < cnt - mid := by have := Nat.div_lt_self hpos (by decide : 1 < 2); omega
      have hslice : ∀ (w : ℕ) (fn : ℕ → ℕ), 0 < w → (∀ k < cnt, fn (start + k) < 2 ^ w) →
          (packed w cnt (fun k => fn (start + k)) &&& ((1 <<< (w * mid)) - 1) = packed w mid (fun k => fn (start + k))) ∧
          (packed w cnt (fun k => fn (start + k)) >>> (w * mid) = packed w (cnt - mid) (fun k => fn (start + mid + k))) := by
        intro w fn hw hfn
        refine ⟨?_, ?_⟩
        · simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
            packed_slice_range (w := w) (N := cnt) (off := 0) (len := mid) hw (by omega) _ hfn
        · have hs := packed_slice_range (w := w) (N := cnt) (off := mid) (len := cnt - mid) hw (by omega) _ hfn
          have hlt : packed w cnt (fun k => fn (start + k)) >>> (w * mid) < 2 ^ (w * (cnt - mid)) := by
            rw [Nat.shiftRight_eq_div_pow]; apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
            rw [← pow_add, show w * (cnt - mid) + w * mid = w * cnt by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
            exact packed_lt _ _ _ hfn
          rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
          exact pack_congr _ _ fun k _ => by congr 1; omega
      obtain ⟨hSlo, hShi⟩ := hslice sbBits sbFn hsb hfitS
      obtain ⟨hElo, hEhi⟩ := hslice eBits eFn heb hfitE
      rw [hSlo, hShi, hElo, hEhi]
      obtain ⟨hLlen, hLget⟩ := ih start mid hmpos (by omega) (fun k hk => hfitS k (by omega))
        (fun k hk => hfitE k (by omega)) (fun k hk => hleaf k (by omega))
      obtain ⟨hRlen, hRget⟩ := ih (start + mid) (cnt - mid) hrmpos (by omega)
        (fun k hk => by rw [Nat.add_assoc]; exact hfitS (mid + k) (by omega))
        (fun k hk => by rw [Nat.add_assoc]; exact hfitE (mid + k) (by omega))
        (fun k hk => by rw [Nat.add_assoc]; exact hleaf (mid + k) (by omega))
      refine ⟨by rw [concatRowLists_length _ _ _ (hLlen.trans hRlen.symm), hLlen], fun j hj => ?_⟩
      rw [concatRowLists_getD _ _ _ j (hLlen.trans hRlen.symm) (hLlen.symm ▸ hj), hLget j hj, hRget j hj]
      have hR' : packed sBit (2 ^ g * (cnt - mid)) (fun i => rowFn j (2 ^ g * (start + mid) + i)) =
          packed sBit (2 ^ g * (cnt - mid)) (fun i => rowFn j (2 ^ g * start + (2 ^ g * mid + i))) :=
        pack_congr sBit _ fun i _ => by congr 1; ring
      rw [hR', show sBit * 2 ^ g * mid = sBit * (2 ^ g * mid) by ring]
      exact packed_concat_f sBit (2 ^ g * mid) (2 ^ g * (cnt - mid)) (2 ^ g * cnt)
        (by rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]) (fun i => rowFn j (2 ^ g * start + i))
def expandRowsL (sBit len : ℕ) (rows : List ℕ) : List ℕ :=
  if sBit = 8 then rows
  else
    let nc := (len + 131071) / 131072
    loadPairList (mkSpreadMasksL 17 sBit 8) fun sm =>
      loadList (rows.map fun r => spreadTreeL 17 sBit 8 sm nc nc r) fun res => res
theorem expandRowsL_spec {sBit len nRows : ℕ} (hs : 0 < sBit) (hs8 : sBit ≤ 8)
    (rows : List ℕ) (rowFn : ℕ → ℕ → ℕ)
    (hlen : rows.length = nRows)
    (hrows : ∀ j < nRows, rows.getD j 0 = packed sBit len (rowFn j))
    (hfit : ∀ j < nRows, Fits sBit len (rowFn j)) :
    (expandRowsL sBit len rows).length = nRows ∧
    ∀ j < nRows, (expandRowsL sBit len rows).getD j 0 = packed 8 len (rowFn j) := by
  unfold expandRowsL; by_cases h8 : sBit = 8
  · subst h8; simp only [ite_true]; exact ⟨hlen, hrows⟩
  · rw [ite_eq_right h8]; dsimp only; rw [loadPairList_eq, mkSpreadMasksL_eq, loadList_eq]
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hj]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 (hlen.symm ▸ hj), hrows j hj]
    have hbd : len ≤ 2 ^ 17 * ((len + 131071) / 131072) := by
      have hdm := Nat.div_add_mod (len + 131071) 131072
      have hlt := Nat.mod_lt (len + 131071) (by decide : 0 < 131072)
      have : (2 : ℕ) ^ 17 = 131072 := by decide
      omega
    exact spreadTreeL_eq 17 hs hs8 _ _ len (rowFn j) le_rfl hbd (hfit j hj)
def packRowWordsTreeL (rowW : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | _, [w] => w
  | fuel + 1, rows =>
    let mid := rows.length / 2
    load (packRowWordsTreeL rowW fuel (rows.take mid)) fun lo =>
    load (packRowWordsTreeL rowW fuel (rows.drop mid)) fun hi =>
      lo + (hi <<< (rowW * mid))
theorem packRowWordsTreeL_eq (rowW : ℕ) : ∀ fuel (L : List ℕ), L.length ≤ fuel →
    packRowWordsTreeL rowW fuel L = packed rowW L.length (fun j => L.getD j 0)
  | 0, L, h => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [packRowWordsTreeL, packed, word]
  | fuel + 1, [], _ => by simp [packRowWordsTreeL, packed, word]
  | fuel + 1, [w], _ => by simp [packRowWordsTreeL, packed, word, List.getD]
  | fuel + 1, a :: b :: rest, h => by
    set L := a :: b :: rest
    have hlen2 : 2 ≤ L.length := by simp [L]
    unfold packRowWordsTreeL; rw [load_eq, load_eq]
    set mid := L.length / 2
    have hmlt : mid < L.length := Nat.div_lt_self (by omega) (by decide)
    have hmpos : 0 < mid := Nat.div_pos hlen2 (by decide)
    have htk : (L.take mid).length = mid := by rw [List.length_take]; omega
    have hdr : (L.drop mid).length = L.length - mid := List.length_drop
    rw [packRowWordsTreeL_eq rowW fuel (L.take mid) (by omega),
      packRowWordsTreeL_eq rowW fuel (L.drop mid) (by omega), htk, hdr]
    have h1 : packed rowW mid (fun j => (L.take mid).getD j 0) = packed rowW mid (fun j => L.getD j 0) :=
      pack_congr rowW mid fun j hj => by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
    have h2 : packed rowW (L.length - mid) (fun j => (L.drop mid).getD j 0) =
        packed rowW (L.length - mid) (fun j => L.getD (mid + j) 0) :=
      pack_congr rowW (L.length - mid) fun j hj => by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
    rw [h1, h2]
    exact packed_concat_f rowW mid (L.length - mid) L.length (by omega) (fun j => L.getD j 0)
def trimAndPackRowsL (tk : ℕ) (rows : List ℕ) : ℕ :=
  let skipBits := 8 * tierSkip tk
  let n1Bits := 8 * tierN1 tk
  load ((1 <<< n1Bits) - 1) fun maskN1 =>
  loadList (rows.map fun r => (r >>> skipBits) &&& maskN1) fun trimmed =>
    packRowWordsTreeL n1Bits trimmed.length trimmed
theorem trimAndPackRowsL_extract {tk nRows : ℕ} (htk : tk < 4)
    (rows : List ℕ) (f : ℕ → ℕ → ℕ)
    (hlen : rows.length = nRows)
    (hrows : ∀ j < nRows, rows.getD j 0 = packed 8 (2 ^ (14 - tk) * 541) (f j))
    (hfit : ∀ j < nRows, Fits 8 (2 ^ (14 - tk) * 541) (f j))
    {j : ℕ} (hj : j < nRows) :
    ((trimAndPackRowsL tk rows >>> (8 * tierN1 tk * j)) &&& ((1 <<< (8 * tierN1 tk)) - 1)) =
      packed 8 (tierN1 tk) (fun i => f j (tierSkip tk + i)) := by
  unfold trimAndPackRowsL; dsimp only; rw [load_eq, loadList_eq, packRowWordsTreeL_eq _ _ _ le_rfl]
  set mapped := rows.map fun r => (r >>> (8 * tierSkip tk)) &&& ((1 <<< (8 * tierN1 tk)) - 1)
  have hml : mapped.length = nRows := by simp [mapped, hlen]
  have hfm : Fits (8 * tierN1 tk) mapped.length (fun k => mapped.getD k 0) := fun k _ => by
    dsimp only; by_cases hkl : k < mapped.length
    · rw [List.getD_eq_getElem _ _ hkl]; dsimp only [mapped]; rw [List.getElem_map]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)]; exact Nat.two_pow_pos _
  rw [packed_extract_lane_f _ hfm (hml.symm ▸ hj), List.getD_eq_getElem _ _ (hml.symm ▸ hj)]
  dsimp only [mapped]; rw [List.getElem_map, ← List.getD_eq_getElem _ 0 (hlen.symm ▸ hj), hrows j hj]
  have hskip2 := (tierSkip_spec htk).2
  exact packed_slice_range (w := 8) (N := 2 ^ (14 - tk) * 541) (off := tierSkip tk) (len := tierN1 tk)
    (by decide) (by rw [Nat.mul_comm]; exact hskip2) (f j) (hfit j hj)
def catRowsL (shiftBits : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => load (a + (b <<< shiftBits)) fun ab => ab :: catRowsL shiftBits as bs
theorem catRowsL_eq (s : ℕ) : ∀ L R, catRowsL s L R = concatRowLists s L R
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by unfold catRowsL concatRowLists; rw [load_eq, catRowsL_eq]
def projR1RawSlice (tk f cnt bSlice eSlice : ℕ) : List ℕ :=
  let g := 14 - tk; let rBits := rBitsOf f; let rW1 := 1 <<< rBits
  let rowBits1 := 1 <<< g; let wR1 := 1 <<< tk; let eBits := 64 * (1 <<< g)
  load (pat1L 64 g * ((1 <<< 28) - 1)) fun m28 =>
  load (pat1L f g) fun opF =>
  load ((1 <<< rowBits1) - 1) fun rowMask1 =>
  loadTripleList (if f < 64 then mkCompactMasksL g 64 f else []) fun cm64toF =>
  loadPairList (if 64 < f then mkSpreadMasksL g 64 f else []) fun sm64toF =>
  loadPairList (mkOrbitSMasks 1 f opF (Nat.log2 f + 1)) fun tm1 =>
  loadPairList (if f = rW1 then [] else mkSpreadMasksL g f rW1) fun smFtoR =>
  loadPairList (preSwaps (rBits + g) (swapsC 0 rBits g)) fun ps1 =>
  loadPairList (mkSpreadMasksL g wR1 f) fun smR1toF =>
  let leaf (x e64 : ℕ) : List ℕ :=
    load (applySpreadL smR1toF x) fun locF =>
    load (remToPL f f m28 cm64toF sm64toF e64) fun remF =>
      finishSBToRowsC 0 f rBits g opF rowMask1 tm1 smFtoR ps1 remF locF
  projBandPairTreeL 16384 eBits rowBits1 leaf cnt cnt bSlice eSlice
theorem projR1RawSlice_spec {tk f start cnt : ℕ} (htk : tk < 4) (hf : 9 ≤ f) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hpos : 0 < cnt) (hbd : start + cnt ≤ 320) :
    let g := 14 - tk
    let res := projR1RawSlice tk f cnt
      (packed 16384 cnt (fun k => sbWord tk (1 * 2 ^ tk) (start + k)))
      (packed (64 * 2 ^ g) cnt (fun k => sbEdge64 tk (start + k)))
    res.length = (copRes f).length ∧
    ∀ j < (copRes f).length, res.getD j 0 =
      packed 1 (2 ^ g * cnt) (fun i =>
        let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * start + i))
        let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * start + i + 1))
        oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))) := by
  dsimp only; unfold projR1RawSlice; dsimp only
  simp only [load_eq, loadTripleList_eq, loadPairList_eq, pat1L_eq, mkCompactMasksL_eq, mkSpreadMasksL_eq, Nat.one_shiftLeft]
  set g := 14 - tk; set rBits := rBitsOf f
  obtain ⟨hrBits_ge, _, _⟩ := rBitsOf_spec hf hf105
  let rowFn : ℕ → ℕ → ℕ := fun j binOff =>
    let u := oddEdgeC (16384 * 123 + 2 ^ tk * binOff)
    let v := oddEdgeC (16384 * 123 + 2 ^ tk * (binOff + 1))
    oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))
  have hrowFn_shift : ∀ j idx i,
      rowFn j (2 ^ g * idx + i) =
        oddCellCount f (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
          (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
           oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
          (oddIdx f ((copRes f).getD j 0)) := fun j idx i => by
    have hp : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
    dsimp only [rowFn]
    rw [show 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i) = 16384 * (123 + idx) + 2 ^ tk * i by
          calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * i := by ring
            _ = 16384 * 123 + 16384 * idx + 2 ^ tk * i := by rw [hp]
            _ = _ := by ring,
        show 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (i + 1) by
          calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * (i + 1) := by ring
            _ = 16384 * 123 + 16384 * idx + 2 ^ tk * (i + 1) := by rw [hp]
            _ = _ := by ring]
  have htree := projBandPairTreeL_spec 16384 (64 * 2 ^ g) 1 g (copRes f).length (by decide) (by positivity)
    (fun x e64 =>
      finishSBToRowsC 0 f rBits g (pat1 f g) (2 ^ 2 ^ g - 1)
        (mkOrbitSMasks 1 f (pat1 f g) (Nat.log2 f + 1))
        (if f = 2 ^ rBits then [] else mkSpreadMasks g f (2 ^ rBits))
        (preSwaps (rBits + g) (swapsC 0 rBits g))
        (remToPL f f (pat1 64 g * (2 ^ 28 - 1)) (if f < 64 then mkCompactMasks g 64 f else [])
          (if 64 < f then mkSpreadMasks g 64 f else []) e64)
        (applySpreadL (mkSpreadMasks g (2 ^ tk) f) x))
    (fun idx => sbWord tk (1 * 2 ^ tk) idx) (fun idx => sbEdge64 tk idx) rowFn cnt start cnt hpos le_rfl
  simp only [Nat.one_mul, Nat.zero_add] at htree ⊢
  have h1 : ∀ k < cnt, sbWord tk (2 ^ tk) (start + k) < 2 ^ 16384 := fun k hk => by
    unfold sbWord
    have hbits : 2 ^ tk * 2 ^ (14 - tk) = 16384 := by rw [← pow_add, show tk + (14 - tk) = 14 by omega]; decide
    conv_rhs => rw [← hbits]
    exact packed_lt _ _ _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (r1_gap_le_pow htk (by omega) hi)))
  have h2 : ∀ k < cnt, sbEdge64 tk (start + k) < 2 ^ (64 * 2 ^ g) := fun k _ => by
    unfold sbEdge64; exact packed_lt 64 (2 ^ g) _ (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))
  have h3 : ∀ k < cnt,
      (finishSBToRowsC 0 f rBits g (pat1 f g) (2 ^ 2 ^ g - 1)
        (mkOrbitSMasks 1 f (pat1 f g) (Nat.log2 f + 1))
        (if f = 2 ^ rBits then [] else mkSpreadMasks g f (2 ^ rBits))
        (preSwaps (rBits + g) (swapsC 0 rBits g))
        (remToPL f f (pat1 64 g * (2 ^ 28 - 1)) (if f < 64 then mkCompactMasks g 64 f else [])
          (if 64 < f then mkSpreadMasks g 64 f else []) (sbEdge64 tk (start + k)))
        (applySpreadL (mkSpreadMasks g (2 ^ tk) f) (sbWord tk (2 ^ tk) (start + k)))).length = (copRes f).length ∧
      ∀ j < (copRes f).length,
        (finishSBToRowsC 0 f rBits g (pat1 f g) (2 ^ 2 ^ g - 1)
          (mkOrbitSMasks 1 f (pat1 f g) (Nat.log2 f + 1))
          (if f = 2 ^ rBits then [] else mkSpreadMasks g f (2 ^ rBits))
          (preSwaps (rBits + g) (swapsC 0 rBits g))
          (remToPL f f (pat1 64 g * (2 ^ 28 - 1)) (if f < 64 then mkCompactMasks g 64 f else [])
            (if 64 < f then mkSpreadMasks g 64 f else []) (sbEdge64 tk (start + k)))
          (applySpreadL (mkSpreadMasks g (2 ^ tk) f) (sbWord tk (2 ^ tk) (start + k)))).getD j 0 =
          packed 1 (2 ^ g) (fun i => rowFn j (2 ^ g * (start + k) + i)) := fun k hk => by
    let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * i)
    let len : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * (i + 1)) - u i
    have hlen_le : ∀ i < 2 ^ g, len i ≤ 2 ^ tk := fun i hi => r1_gap_le_pow htk (by omega) hi
    have hpow8 : 2 ^ tk ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : tk ≤ 3)
    have hrem : remToPL f f (pat1 64 g * (2 ^ 28 - 1)) (if f < 64 then mkCompactMasks g 64 f else [])
        (if 64 < f then mkSpreadMasks g 64 f else []) (sbEdge64 tk (start + k)) = packed f (2 ^ g) (fun i => u i % f) := by
      unfold sbEdge64; simpa only [Nat.one_shiftLeft] using remToPL_eq hf hf105 le_rfl u (fun i _ => oddEdgeC_le_500M _)
    have hloc : applySpreadL (mkSpreadMasks g (2 ^ tk) f) (sbWord tk (2 ^ tk) (start + k)) =
        packed f (2 ^ g) (fun i => packed 1 f (fun r => localCount f (u i) (len i) r)) := by
      rw [applySpreadL_eq]; unfold sbWord
      rw [applySpreadMasks_eq g (2 ^ tk) f (Nat.two_pow_pos tk) (by omega) _
        (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (hlen_le i hi)))]
      exact pack_congr f (2 ^ g) fun i hi => oddPayload_eq_packed1_localCount (by omega) ((hlen_le i hi).trans (by omega))
    rw [hrem, hloc]
    have hcnt2 : ∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 2 ^ (2 ^ 0) := fun i hi r _ => by
      have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
      have hdiv : (len i + f - 1) / f ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by have := hlen_le i hi; omega)
      omega
    have hfin := finishSBToRowsC_getD (cBits := 0) (f := f) (rBits := rBits) (bBits := g)
      (by simp) (by omega) hrBits_ge hswap u len hcnt2
    simp only [pow_zero, Nat.one_mul, Nat.zero_add, Nat.one_shiftLeft] at hfin
    obtain ⟨hl, hg⟩ := hfin
    refine ⟨hl, fun j hj => ?_⟩
    rw [hg j hj]; exact pack_congr 1 (2 ^ g) fun i _ => (hrowFn_shift j (start + k) i).symm
  exact htree h1 h2 h3
def bandSBit (tk f bi : ℕ) : ℕ :=
  if (bandMaxGap tk bi + f - 1) / f < 16 then 4 else 8
def projR2RawSlice (tk f bi cnt bSlice eSlice : ℕ) : List ℕ :=
  let g := 14 - tk; let rBits := rBitsOf f; let W0 := bandW0 bi
  let W := W0 * (1 <<< tk); let mg := bandMaxGap tk bi; let b := (mg + f - 1) / f
  let eBits := 64 * (1 <<< g)
  load (pat1L 64 g * ((1 <<< 28) - 1)) fun m28 =>
  if b < 16 then
    let K := f / 4; let p := 4 * f; let W' := max W (max (f * b) p)
    let rW4 := 1 <<< (2 + rBits); let rowBits4 := 1 <<< (2 + g)
    load (pat1L W' g) fun opW' => load (pat1L p g) fun opP => load ((1 <<< p) - 1) fun trP =>
    load (repeatBits f b opW') fun pat =>
    load (pat * repeatBitsBin 5 4 K 1) fun hitsM =>
    load (opW' * ((1 <<< (4 * K)) - 1)) fun outM => load (opW' * 15) fun outT =>
    load (opP * ((1 <<< (4 * K)) - 1)) fun maskMainP =>
    load (opP * (((1 <<< (4 * (f - 4 * K))) - 1) <<< (16 * K))) fun tailMaskP =>
    load (opP * (nKeep4 &&& trP)) fun k4 => load (opP * (nMove4 &&& trP)) fun m4 =>
    load (opP * (nKeep3 &&& trP)) fun k3 => load (opP * (nMove3 &&& trP)) fun m3 =>
    load (opP * (nKeep2 &&& trP)) fun k2 => load (opP * (nMove2 &&& trP)) fun m2 =>
    load (opP * (nKeep1 &&& trP)) fun k1 => load (opP * (nMove1 &&& trP)) fun m1 =>
    load (opP * (nKeep0 &&& trP)) fun k0 => load (opP * (nMove0 &&& trP)) fun m0 =>
    load ((1 <<< rowBits4) - 1) fun rowMask4 =>
    loadPairList (if W = W' then [] else mkSpreadMasksL g W W') fun smWtoW' =>
    loadTripleList (if W' = p then [] else mkCompactMasksL g W' p) fun cmW'toP =>
    loadTripleList (if p < 64 then mkCompactMasksL g 64 p else []) fun cm64toP =>
    loadPairList (if 64 < p then mkSpreadMasksL g 64 p else []) fun sm64toP =>
    loadPairList (mkOrbitSMasks 4 f opP (Nat.log2 f + 1)) fun tm4 =>
    loadPairList (if p = rW4 then [] else mkSpreadMasksL g p rW4) fun smPtoR =>
    loadPairList (preSwaps (2 + rBits + g) (swapsC 2 rBits g)) fun ps4 =>
    let leaf (x e64 : ℕ) : List ℕ :=
      load (projR2NS_SBL W W' f b 4 K pat hitsM outM outT maskMainP tailMaskP smWtoW' cmW'toP
        (scatter4L K k4 m4 k3 m3 k2 m2 k1 m1 k0 m0) x) fun loc =>
      load (remToPL f p m28 cm64toP sm64toP e64) fun rem =>
        finishSBToRowsC 2 f rBits g opP rowMask4 tm4 smPtoR ps4 rem loc
    projBandPairTreeL (16384 * W0) eBits rowBits4 leaf cnt cnt bSlice eSlice
  else
    let K := f / 8; let p := 8 * f; let W' := max W (max (f * b) p)
    let rW8 := 1 <<< (3 + rBits); let rowBits8 := 1 <<< (3 + g)
    load (pat1L W' g) fun opW' => load (pat1L p g) fun opP => load ((1 <<< p) - 1) fun trP =>
    load (repeatBits f b opW') fun pat =>
    load (pat * repeatBitsBin 5 8 K 1) fun hitsM =>
    load (opW' * ((1 <<< (8 * K)) - 1)) fun outM => load (opW' * 255) fun outT =>
    load (opP * ((1 <<< (8 * K)) - 1)) fun maskMainP =>
    load (opP * (((1 <<< (8 * (f - 8 * K))) - 1) <<< (64 * K))) fun tailMaskP =>
    load (opP * (sKeep3 &&& trP)) fun k3 => load (opP * (sMove3 &&& trP)) fun m3 =>
    load (opP * (sKeep2 &&& trP)) fun k2 => load (opP * (sMove2 &&& trP)) fun m2 =>
    load (opP * (sKeep1 &&& trP)) fun k1 => load (opP * (sMove1 &&& trP)) fun m1 =>
    load (opP * (sKeep0 &&& trP)) fun k0 => load (opP * (sMove0 &&& trP)) fun m0 =>
    load ((1 <<< rowBits8) - 1) fun rowMask8 =>
    loadPairList (if W = W' then [] else mkSpreadMasksL g W W') fun smWtoW' =>
    loadTripleList (if W' = p then [] else mkCompactMasksL g W' p) fun cmW'toP =>
    loadTripleList (if p < 64 then mkCompactMasksL g 64 p else []) fun cm64toP =>
    loadPairList (if 64 < p then mkSpreadMasksL g 64 p else []) fun sm64toP =>
    loadPairList (mkOrbitSMasks 8 f opP (Nat.log2 f + 1)) fun tm8 =>
    loadPairList (if p = rW8 then [] else mkSpreadMasksL g p rW8) fun smPtoR =>
    loadPairList (preSwaps (3 + rBits + g) (swapsC 3 rBits g)) fun ps8 =>
    let leaf (x e64 : ℕ) : List ℕ :=
      load (projR2NS_SBL W W' f b 8 K pat hitsM outM outT maskMainP tailMaskP smWtoW' cmW'toP
        (scatter8L K k3 m3 k2 m2 k1 m1 k0 m0) x) fun loc =>
      load (remToPL f p m28 cm64toP sm64toP e64) fun rem =>
        finishSBToRowsC 3 f rBits g opP rowMask8 tm8 smPtoR ps8 rem loc
    projBandPairTreeL (16384 * W0) eBits rowBits8 leaf cnt cnt bSlice eSlice
end Task4791Tiers
