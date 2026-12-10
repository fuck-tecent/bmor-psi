import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistCode

noncomputable section

namespace Ap2PowHistBank
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowHistLanes Ap2PowHistSwap Ap2PowHistTile

def joinTilesQ (k : ℕ) : ℕ → ℕ → ℕ
  | 0, t => rawQ k t
  | m + 1, t =>
    Nat.add (joinTilesQ k m t) (Nat.shiftLeft (joinTilesQ k m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m)))

theorem joinTilesQ_eq {k : ℕ} (hk : k ≤ 4) (m t : ℕ) :
    joinTilesQ k m t = packed (8 * (4 * 2 ^ k)) (2 ^ m * (512 / 2 ^ k))
      (fun i => packed 8 (4 * 2 ^ k) (fun r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))) := by
  have hw_eq : (8 * (4 * 2 ^ k)) * (512 / 2 ^ k) = 16384 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  induction m generalizing t with
  | zero => simpa only [joinTilesQ, pow_zero, Nat.one_mul] using rawQ_eq hk t
  | succ m ih =>
    have hsh : Nat.shiftLeft 1 (14 + m) = (8 * (4 * 2 ^ k)) * (2 ^ m * (512 / 2 ^ k)) := by
      change 1 <<< (14 + m) = _
      rw [Nat.one_shiftLeft, pow_add, show (2 : ℕ) ^ 14 = 16384 by decide, ← hw_eq]
      ring
    rw [joinTilesQ]
    change joinTilesQ k m t + (joinTilesQ k m (t + 2 ^ m) <<< Nat.shiftLeft 1 (14 + m)) = _
    rw [ih t, ih (t + 2 ^ m), hsh]
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ (8 * (4 * 2 ^ k))) ^ (2 ^ m * (512 / 2 ^ k)))]
    have hd : 2 ^ (m + 1) * (512 / 2 ^ k) = 2 ^ m * (512 / 2 ^ k) + 2 ^ m * (512 / 2 ^ k) := by
      rw [pow_succ]; ring
    rw [hd]
    simp only [packed]
    rw [Ap2PowWords.split]
    have hpow_eq : (2 ^ (8 * (4 * 2 ^ k))) ^ (2 ^ m * (512 / 2 ^ k)) =
        2 ^ ((8 * (4 * 2 ^ k)) * (2 ^ m * (512 / 2 ^ k))) := (pow_mul _ _ _).symm
    rw [hpow_eq]
    congr 1
    apply congrArg
    apply congrArg (word _ _)
    funext j
    apply pack_congr
    intro r _
    have hmul : (512 / 2 ^ k) * (t + 2 ^ m) + j = (512 / 2 ^ k) * t + (2 ^ m * (512 / 2 ^ k) + j) := by ring
    rw [hmul]

theorem joinTilesQ_zero_out {k m t : ℕ} (hk : k ≤ 4) (hout : 164086 < t ∨ t + 2 ^ m ≤ 29580) :
    joinTilesQ k m t = 0 := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero] at hout
    rw [joinTilesQ]
    have hout1 : t < 29580 ∨ 164086 < t := by omega
    have hb : (Nat.blt t 29580 || Nat.blt 164086 t) = true := by
      rcases hout1 with h1 | h2
      · simp [Nat.blt_eq.mpr h1]
      · simp [Nat.blt_eq.mpr h2]
    unfold rawQ
    rw [if_pos hb]
  | succ m ih =>
    rw [joinTilesQ]
    have hl : joinTilesQ k m t = 0 := ih (by
      rcases hout with h1 | h2
      · exact Or.inl h1
      · have hp : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
        exact Or.inr (by omega))
    have hr : joinTilesQ k m (Nat.add t (2 ^ m)) = 0 := ih (by
      rcases hout with h1 | h2
      · exact Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
      · exact Or.inr (by change t + 2 ^ m + 2 ^ m ≤ 29580; rw [pow_succ, Nat.mul_two] at h2; omega))
    rw [hl, hr]
    change 0 + (0 <<< _) = 0
    simp

def joinZAll : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, t, s, z =>
    match Nat.beq z 0 with
    | true => (0, 0, 0, 0, 0)
    | false => sh9_m s (ends32 t) z
  | m + 1, t, s, z =>
    match Nat.beq z 0 with
    | true => (0, 0, 0, 0, 0)
    | false =>
      let tMid := Nat.add t (Nat.shiftLeft 1 m)
      let mid := Nat.add (startEdge tMid) 1
      let b := Nat.mul 8 (Nat.sub mid s)
      let zR := Nat.shiftRight z b
      let zL := Nat.sub z (Nat.shiftLeft zR b)
      let sh := Nat.shiftLeft 1 (14 + m)
      let L := joinZAll m t s zL
      let R := joinZAll m tMid mid zR
      (Nat.add L.1 (Nat.shiftLeft R.1 sh),
       Nat.add L.2.1 (Nat.shiftLeft R.2.1 sh),
       Nat.add L.2.2.1 (Nat.shiftLeft R.2.2.1 sh),
       Nat.add L.2.2.2.1 (Nat.shiftLeft R.2.2.2.1 sh),
       Nat.add L.2.2.2.2 (Nat.shiftLeft R.2.2.2.2 sh))

theorem joinZAll_zero (m t s : ℕ) : joinZAll m t s 0 = (0, 0, 0, 0, 0) := by
  cases m <;> rfl

private theorem joinTiles5_split (m t : ℕ) :
    (joinTilesQ 0 (m + 1) t, joinTilesQ 1 (m + 1) t, joinTilesQ 2 (m + 1) t,
     joinTilesQ 3 (m + 1) t, joinTilesQ 4 (m + 1) t) =
    (Nat.add (joinTilesQ 0 m t) (Nat.shiftLeft (joinTilesQ 0 m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m))),
     Nat.add (joinTilesQ 1 m t) (Nat.shiftLeft (joinTilesQ 1 m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m))),
     Nat.add (joinTilesQ 2 m t) (Nat.shiftLeft (joinTilesQ 2 m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m))),
     Nat.add (joinTilesQ 3 m t) (Nat.shiftLeft (joinTilesQ 3 m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m))),
     Nat.add (joinTilesQ 4 m t) (Nat.shiftLeft (joinTilesQ 4 m (Nat.add t (2 ^ m))) (Nat.shiftLeft 1 (14 + m)))) := by
  simp only [joinTilesQ]

theorem joinZAll_eq : ∀ m t, 29580 ≤ t → t + 2 ^ m ≤ 164087 →
    joinZAll m t (startEdge t + 1) (sieved (startEdge t + 1) (startEdge (t + 2 ^ m) - startEdge t)) =
      (joinTilesQ 0 m t, joinTilesQ 1 m t, joinTilesQ 2 m t, joinTilesQ 3 m t, joinTilesQ 4 m t) := by
  intro m
  induction m with
  | zero =>
    intro t ht hu
    rw [pow_zero] at hu ⊢
    have ht_bool : (Nat.blt t 29580 || Nat.blt 164086 t) = false := by
      have h1 : Nat.blt t 29580 = false := by
        cases hc : Nat.blt t 29580; rfl; exfalso; have := Nat.blt_eq.mp hc; omega
      have h2 : Nat.blt 164086 t = false := by
        cases hc : Nat.blt 164086 t; rfl; exfalso; have := Nat.blt_eq.mp hc; omega
      simp [h1, h2]
    have hmono : startEdge t ≤ startEdge (t + 1) := by
      rw [startEdge_eq, startEdge_eq]
      exact mono (by omega) (by omega) (by omega)
    have ht1 : Nat.add t 1 = t + 1 := rfl
    rw [joinTilesQ, joinTilesQ, joinTilesQ, joinTilesQ, joinTilesQ, ← rawAll_eq t]
    unfold rawAll
    rw [ht_bool, if_neg Bool.false_ne_true]
    dsimp only
    rw [ht1]
    generalize startEdge t = x0 at hmono ⊢
    generalize startEdge (t + 1) = x1 at hmono ⊢
    have hs1 : Nat.add x0 1 = x0 + 1 := rfl
    have hu1 : Nat.add x1 1 = x1 + 1 := rfl
    rw [hs1, hu1]
    have hsub : Nat.sub (x1 + 1) (x0 + 1) = x1 - x0 := Nat.add_sub_add_right x1 1 x0
    by_cases hbl : Nat.blt x1 (x0 + 1) = true
    · rw [if_pos hbl]
      have hlt : x1 < x0 + 1 := Nat.blt_eq.mp hbl
      have hz : x1 - x0 = 0 := by omega
      rw [hz, sieved_eq]
      have hpe : packed 8 0 (countBit (x0 + 1)) = 0 := by simp [packed, word]
      rw [hpe, joinZAll_zero]
    · have hblf : Nat.blt x1 (x0 + 1) = false := Bool.eq_false_iff.mpr hbl
      rw [hblf, if_neg Bool.false_ne_true, hsub]
      generalize sieved (x0 + 1) (x1 - x0) = Z
      rw [joinZAll]
      rfl
  | succ m ih =>
    intro t ht hu
    have hpow : t + 2 ^ m + 2 ^ m ≤ 164087 := by rw [pow_succ] at hu; omega
    have h512_t : 15144960 ≤ 512 * t := by omega
    have h512_m : 512 * t ≤ 512 * (t + 2 ^ m) := Nat.mul_le_mul_left 512 (Nat.le_add_right _ _)
    have h512_hi : 512 * (t + 2 ^ m) ≤ 512 * (t + 2 ^ (m + 1)) := by
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      exact Nat.mul_le_mul_left 512 (Nat.add_le_add_left this t)
    have h512_top : 512 * (t + 2 ^ (m + 1)) ≤ 84013567 := by omega
    have hm1 : startEdge t ≤ startEdge (t + 2 ^ m) := by
      rw [startEdge_eq, startEdge_eq]; exact mono h512_t h512_m (by omega)
    have hm2 : startEdge (t + 2 ^ m) ≤ startEdge (t + 2 ^ (m + 1)) := by
      rw [startEdge_eq, startEdge_eq]; exact mono (Nat.le_trans h512_t h512_m) h512_hi h512_top
    have hcb : ∀ j, countBit (startEdge t + 1) j < 2 ^ 8 := fun j => by
      unfold countBit; split_ifs <;> decide
    generalize hsieved : sieved (startEdge t + 1) (startEdge (t + 2 ^ (m + 1)) - startEdge t) = Z
    by_cases hz : Z = 0
    · rw [hz, joinZAll_zero]
      have h0 : packed 8 (startEdge (t + 2 ^ (m + 1)) - startEdge t) (countBit (startEdge t + 1)) = 0 := by
        rw [← sieved_eq, hsieved, hz]
      have ha : ∀ j < startEdge (t + 2 ^ (m + 1)) - startEdge t, countBit (startEdge t + 1) j = 0 := by
        intro j hj
        have hl := lane_word 8 (startEdge (t + 2 ^ (m + 1)) - startEdge t) _ (fun i _ => hcb i) hj
        change lane 8 j (packed 8 _ _) = _ at hl
        rw [h0] at hl
        have hz8 : lane 8 j 0 = 0 := by unfold lane; simp
        rw [hz8] at hl; exact hl.symm
      have hsplit : startEdge (t + 2 ^ (m + 1)) - startEdge t =
          (startEdge (t + 2 ^ m) - startEdge t) + (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)) := by omega
      have hzL : sieved (startEdge t + 1) (startEdge (t + 2 ^ m) - startEdge t) = 0 := by
        rw [sieved_eq]; change word _ _ _ = 0
        apply Finset.sum_eq_zero; intro j hj
        have hj' := Finset.mem_range.mp hj
        change countBit (startEdge t + 1) j * _ = 0
        rw [ha j (by omega), Nat.zero_mul]
      have hzR : sieved (startEdge (t + 2 ^ m) + 1) (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)) = 0 := by
        rw [sieved_eq]; change word _ _ _ = 0
        apply Finset.sum_eq_zero; intro j hj
        have hj' := Finset.mem_range.mp hj
        have heq_bit : countBit (startEdge (t + 2 ^ m) + 1) j =
            countBit (startEdge t + 1) ((startEdge (t + 2 ^ m) - startEdge t) + j) := by
          unfold countBit
          have : startEdge (t + 2 ^ m) + 1 + j = startEdge t + 1 + ((startEdge (t + 2 ^ m) - startEdge t) + j) := by omega
          rw [this]
        change countBit _ j * _ = 0
        rw [heq_bit, ha _ (by omega), Nat.zero_mul]
      have huL : t + 2 ^ m ≤ 164087 := by omega
      have huR : t + 2 ^ m + 2 ^ m ≤ 164087 := by rw [pow_succ] at hu; omega
      have htR : 29580 ≤ t + 2 ^ m := Nat.le_trans ht (Nat.le_add_right _ _)
      have ihL := ih t ht huL
      have ihR := ih (t + 2 ^ m) htR huR
      have hpow2 : (t + 2 ^ m) + 2 ^ m = t + 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [hpow2] at ihR
      rw [hzL, joinZAll_zero] at ihL
      rw [hzR, joinZAll_zero] at ihR
      have hL1 : joinTilesQ 0 m t = 0 := (congrArg (fun p => p.1) ihL).symm
      have hL2 : joinTilesQ 1 m t = 0 := (congrArg (fun p => p.2.1) ihL).symm
      have hL3 : joinTilesQ 2 m t = 0 := (congrArg (fun p => p.2.2.1) ihL).symm
      have hL4 : joinTilesQ 3 m t = 0 := (congrArg (fun p => p.2.2.2.1) ihL).symm
      have hL5 : joinTilesQ 4 m t = 0 := (congrArg (fun p => p.2.2.2.2) ihL).symm
      have hR1 : joinTilesQ 0 m (t + 2 ^ m) = 0 := (congrArg (fun p => p.1) ihR).symm
      have hR2 : joinTilesQ 1 m (t + 2 ^ m) = 0 := (congrArg (fun p => p.2.1) ihR).symm
      have hR3 : joinTilesQ 2 m (t + 2 ^ m) = 0 := (congrArg (fun p => p.2.2.1) ihR).symm
      have hR4 : joinTilesQ 3 m (t + 2 ^ m) = 0 := (congrArg (fun p => p.2.2.2.1) ihR).symm
      have hR5 : joinTilesQ 4 m (t + 2 ^ m) = 0 := (congrArg (fun p => p.2.2.2.2) ihR).symm
      rw [joinTiles5_split]
      have hadd : Nat.add t (2 ^ m) = t + 2 ^ m := rfl
      rw [hadd, hL1, hL2, hL3, hL4, hL5, hR1, hR2, hR3, hR4, hR5]
      change (0, 0, 0, 0, 0) = (0 + (0 <<< _), 0 + (0 <<< _), 0 + (0 <<< _), 0 + (0 <<< _), 0 + (0 <<< _))
      simp
    · rw [joinZAll, beq_zero_false hz]
      dsimp only
      have htMid : Nat.add t (Nat.shiftLeft 1 m) = t + 2 ^ m := by
        change t + (1 <<< m) = _; rw [Nat.one_shiftLeft]
      have hmid_add : Nat.add (startEdge (t + 2 ^ m)) 1 = startEdge (t + 2 ^ m) + 1 := rfl
      have hsub_add : Nat.sub (startEdge (t + 2 ^ m) + 1) (startEdge t + 1) =
          startEdge (t + 2 ^ m) - startEdge t := Nat.add_sub_add_right _ 1 _
      have hmul_b : Nat.mul 8 (startEdge (t + 2 ^ m) - startEdge t) =
          8 * (startEdge (t + 2 ^ m) - startEdge t) := rfl
      rw [htMid, hmid_add, hsub_add, hmul_b]
      have hsplit : startEdge (t + 2 ^ (m + 1)) - startEdge t =
          (startEdge (t + 2 ^ m) - startEdge t) + (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)) := by omega
      have hze : Z = packed 8 ((startEdge (t + 2 ^ m) - startEdge t) + (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)))
          (countBit (startEdge t + 1)) := by
        rw [← hsieved, sieved_eq, hsplit]
      have hzR_eq : Nat.shiftRight Z (8 * (startEdge (t + 2 ^ m) - startEdge t)) =
          sieved (startEdge (t + 2 ^ m) + 1) (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)) := by
        rw [hze]
        change word (2 ^ 8) _ _ >>> _ = _
        rw [Ap2PowWords.split]
        have hlt : packed 8 (startEdge (t + 2 ^ m) - startEdge t) (countBit (startEdge t + 1)) <
            2 ^ (8 * (startEdge (t + 2 ^ m) - startEdge t)) :=
          packed_lt 8 _ _ (fun j _ => hcb j)
        have hpow_w : (2 ^ 8) ^ (startEdge (t + 2 ^ m) - startEdge t) =
            2 ^ (8 * (startEdge (t + 2 ^ m) - startEdge t)) := (pow_mul _ _ _).symm
        change (packed 8 _ _ + (2 ^ 8) ^ _ * word _ _ _) >>> _ = _
        rw [hpow_w, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlt, Nat.add_zero, sieved_eq]
        apply pack_congr
        intro j _
        unfold countBit
        have : startEdge t + 1 + ((startEdge (t + 2 ^ m) - startEdge t) + j) = startEdge (t + 2 ^ m) + 1 + j := by omega
        rw [this]
      have hzL_eq : Nat.sub Z (Nat.shiftLeft (Nat.shiftRight Z (8 * (startEdge (t + 2 ^ m) - startEdge t)))
          (8 * (startEdge (t + 2 ^ m) - startEdge t))) =
          sieved (startEdge t + 1) (startEdge (t + 2 ^ m) - startEdge t) := by
        rw [hzR_eq]
        have hsub : ∀ A B : ℕ, Nat.sub A (Nat.shiftLeft B (8 * (startEdge (t + 2 ^ m) - startEdge t))) =
            A - B * 2 ^ (8 * (startEdge (t + 2 ^ m) - startEdge t)) := fun A B => by
          change A - (B <<< _) = _; rw [Nat.shiftLeft_eq]
        rw [hsub, hze]
        simp only [packed]
        rw [Ap2PowWords.split]
        have hR : word (2 ^ 8) (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m))
            (fun i => countBit (startEdge t + 1) ((startEdge (t + 2 ^ m) - startEdge t) + i)) =
            sieved (startEdge (t + 2 ^ m) + 1) (startEdge (t + 2 ^ (m + 1)) - startEdge (t + 2 ^ m)) := by
          rw [sieved_eq]; apply pack_congr; intro j _
          unfold countBit
          have : startEdge t + 1 + ((startEdge (t + 2 ^ m) - startEdge t) + j) = startEdge (t + 2 ^ m) + 1 + j := by omega
          rw [this]
        have hpow_w : (2 ^ 8) ^ (startEdge (t + 2 ^ m) - startEdge t) =
            2 ^ (8 * (startEdge (t + 2 ^ m) - startEdge t)) := (pow_mul _ _ _).symm
        rw [hR, hpow_w, Nat.mul_comm (2 ^ (8 * (startEdge (t + 2 ^ m) - startEdge t))), Nat.add_sub_cancel]
        exact (sieved_eq _ _).symm
      rw [hzL_eq, hzR_eq]
      have huL : t + 2 ^ m ≤ 164087 := by omega
      have huR : t + 2 ^ m + 2 ^ m ≤ 164087 := by rw [pow_succ] at hu; omega
      have htR : 29580 ≤ t + 2 ^ m := Nat.le_trans ht (Nat.le_add_right _ _)
      have ihL := ih t ht huL
      have ihR := ih (t + 2 ^ m) htR huR
      have hpow2 : (t + 2 ^ m) + 2 ^ m = t + 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [hpow2] at ihR
      rw [ihL, ihR, joinTiles5_split]
      rfl

def blockSieveAll (m t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s := Nat.add (startEdge t) 1
  let u := startEdge (Nat.add t (Nat.shiftLeft 1 m))
  if Nat.blt u s then (0, 0, 0, 0, 0)
  else joinZAll m t s (sieved s (Nat.sub (Nat.add u 1) s))

theorem blockSieveAll_eq {m t : ℕ} (ht : 29580 ≤ t) (hu : t + 2 ^ m ≤ 164087) :
    blockSieveAll m t =
      (joinTilesQ 0 m t, joinTilesQ 1 m t, joinTilesQ 2 m t, joinTilesQ 3 m t, joinTilesQ 4 m t) := by
  have h512_t : 15144960 ≤ 512 * t := by omega
  have h512_le : 512 * t ≤ 512 * (t + 2 ^ m) := Nat.mul_le_mul_left 512 (Nat.le_add_right _ _)
  have h512_hi : 512 * (t + 2 ^ m) ≤ 84013567 := by omega
  have hmono : startEdge t ≤ startEdge (t + 2 ^ m) := by
    rw [startEdge_eq, startEdge_eq]
    exact mono h512_t h512_le h512_hi
  have hus : Nat.add t (Nat.shiftLeft 1 m) = t + 2 ^ m := by
    change t + (1 <<< m) = t + 2 ^ m; rw [Nat.one_shiftLeft]
  unfold blockSieveAll
  dsimp only
  rw [hus]
  have hs1 : Nat.add (startEdge t) 1 = startEdge t + 1 := rfl
  have hu1 : Nat.add (startEdge (t + 2 ^ m)) 1 = startEdge (t + 2 ^ m) + 1 := rfl
  rw [hs1, hu1]
  by_cases hbl : Nat.blt (startEdge (t + 2 ^ m)) (startEdge t + 1) = true
  · rw [if_pos hbl]
    have hlt : startEdge (t + 2 ^ m) < startEdge t + 1 := Nat.blt_eq.mp hbl
    have hz : startEdge (t + 2 ^ m) - startEdge t = 0 := by
      generalize startEdge t = x at hmono hlt ⊢
      generalize startEdge (t + 2 ^ m) = y at hmono hlt ⊢
      omega
    have hjz := joinZAll_eq m t ht hu
    rw [hz, sieved_eq] at hjz
    have hpe : packed 8 0 (countBit (startEdge t + 1)) = 0 := by simp [packed, word]
    rw [hpe, joinZAll_zero] at hjz
    exact hjz
  · have hblf : Nat.blt (startEdge (t + 2 ^ m)) (startEdge t + 1) = false := Bool.eq_false_iff.mpr hbl
    rw [hblf, if_neg Bool.false_ne_true]
    have hsub : Nat.sub (startEdge (t + 2 ^ m) + 1) (startEdge t + 1) =
        startEdge (t + 2 ^ m) - startEdge t := Nat.add_sub_add_right _ 1 _
    rw [hsub]
    exact joinZAll_eq m t ht hu

def blockByChunkAll (cm : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, t =>
    if Nat.blt t 29580 || Nat.blt 164086 t then (0, 0, 0, 0, 0)
    else blockSieveAll 0 t
  | m + 1, t =>
    let len := Nat.shiftLeft 1 (m + 1)
    let hi := Nat.add t len
    if Nat.blt 164086 t || Nat.blt hi 29581 then (0, 0, 0, 0, 0)
    else if Nat.blt t 29580 || Nat.blt 164087 hi || Nat.blt cm (m + 1) then
      let h := Nat.shiftLeft 1 m
      let sh := Nat.shiftLeft 1 (14 + m)
      let L := blockByChunkAll cm m t
      let R := blockByChunkAll cm m (Nat.add t h)
      (Nat.add L.1 (Nat.shiftLeft R.1 sh),
       Nat.add L.2.1 (Nat.shiftLeft R.2.1 sh),
       Nat.add L.2.2.1 (Nat.shiftLeft R.2.2.1 sh),
       Nat.add L.2.2.2.1 (Nat.shiftLeft R.2.2.2.1 sh),
       Nat.add L.2.2.2.2 (Nat.shiftLeft R.2.2.2.2 sh))
    else
      blockSieveAll (m + 1) t

theorem blockByChunkAll_eq (cm m t : ℕ) :
    blockByChunkAll cm m t =
      (joinTilesQ 0 m t, joinTilesQ 1 m t, joinTilesQ 2 m t, joinTilesQ 3 m t, joinTilesQ 4 m t) := by
  induction m generalizing t with
  | zero =>
    rw [blockByChunkAll]
    by_cases hout : t < 29580 ∨ 164086 < t
    · have hb : (Nat.blt t 29580 || Nat.blt 164086 t) = true := by
        rcases hout with h1 | h2
        · simp [Nat.blt_eq.mpr h1]
        · simp [Nat.blt_eq.mpr h2]
      rw [if_pos hb]
      have hout' : 164086 < t ∨ t + 2 ^ 0 ≤ 29580 := by rw [pow_zero]; omega
      rw [joinTilesQ_zero_out (by decide) hout', joinTilesQ_zero_out (by decide) hout',
          joinTilesQ_zero_out (by decide) hout', joinTilesQ_zero_out (by decide) hout',
          joinTilesQ_zero_out (by decide) hout']
    · have ht : 29580 ≤ t := by omega
      have hu : t + 2 ^ 0 ≤ 164087 := by rw [pow_zero]; omega
      have hb : (Nat.blt t 29580 || Nat.blt 164086 t) = false := by
        have h1 : Nat.blt t 29580 = false := by
          cases hc : Nat.blt t 29580; rfl; exfalso; have := Nat.blt_eq.mp hc; omega
        have h2 : Nat.blt 164086 t = false := by
          cases hc : Nat.blt 164086 t; rfl; exfalso; have := Nat.blt_eq.mp hc; omega
        simp [h1, h2]
      rw [hb, if_neg Bool.false_ne_true]
      exact blockSieveAll_eq ht hu
  | succ m ih =>
    rw [blockByChunkAll]
    dsimp only
    have hlen : Nat.shiftLeft 1 (m + 1) = 2 ^ (m + 1) := by
      change 1 <<< (m + 1) = _; exact Nat.one_shiftLeft (m + 1)
    have hadd_hi : Nat.add t (Nat.shiftLeft 1 (m + 1)) = t + 2 ^ (m + 1) := by
      change t + Nat.shiftLeft 1 (m + 1) = _; rw [hlen]
    rw [hadd_hi]
    split_ifs with hb hsplit
    · have h1 : 164086 < t ∨ t + 2 ^ (m + 1) ≤ 29580 := by
        rcases Bool.or_eq_true_iff.mp hb with ha | ha
        · exact Or.inl (Nat.blt_eq.mp ha)
        · exact Or.inr (Nat.le_of_lt_succ (Nat.blt_eq.mp ha))
      rw [joinTilesQ_zero_out (by decide) h1, joinTilesQ_zero_out (by decide) h1,
          joinTilesQ_zero_out (by decide) h1, joinTilesQ_zero_out (by decide) h1,
          joinTilesQ_zero_out (by decide) h1]
    · have hh : Nat.shiftLeft 1 m = 2 ^ m := by
        change 1 <<< m = _; exact Nat.one_shiftLeft m
      rw [hh, ih t, ih (Nat.add t (2 ^ m)), joinTiles5_split]
    · have hsf : (Nat.blt t 29580 || Nat.blt 164087 (t + 2 ^ (m + 1)) || Nat.blt cm (m + 1)) = false :=
        Bool.eq_false_iff.mpr hsplit
      have ht : 29580 ≤ t := by
        by_contra hc
        have hb1 : Nat.blt t 29580 = true := Nat.blt_eq.mpr (by omega)
        simp [hb1] at hsf
      have hu : t + 2 ^ (m + 1) ≤ 164087 := by
        by_contra hc
        have hb2 : Nat.blt 164087 (t + 2 ^ (m + 1)) = true := Nat.blt_eq.mpr (by omega)
        simp [hb2] at hsf
      exact blockSieveAll_eq ht hu

def swapsQM (m k : ℕ) : List (ℕ × ℕ) :=
  match m, k with
  | 7, 0 => [(5, 3), (7, 5), (9, 7), (11, 9), (13, 11), (15, 13), (17, 15), (19, 17), (6, 4), (8, 6), (10, 8), (12, 10), (14, 12), (16, 14), (18, 16), (20, 18)]
  | 7, 1 => [(6, 3), (9, 6), (12, 9), (15, 12), (18, 15), (7, 4), (10, 7), (13, 10), (16, 13), (19, 16), (8, 5), (11, 8), (14, 11), (17, 14), (20, 17)]
  | 7, 2 => [(7, 3), (11, 7), (15, 11), (19, 15), (19, 5), (9, 5), (13, 9), (17, 13), (8, 4), (12, 8), (16, 12), (20, 16), (20, 6), (10, 6), (14, 10), (18, 14)]
  | 7, 3 => [(8, 3), (13, 8), (18, 13), (18, 5), (10, 5), (15, 10), (20, 15), (20, 7), (12, 7), (17, 12), (17, 4), (9, 4), (14, 9), (19, 14), (19, 6), (11, 6), (16, 11)]
  | 7, 4 => [(9, 3), (15, 9), (10, 4), (16, 10), (11, 5), (17, 11), (12, 6), (18, 12), (13, 7), (19, 13), (14, 8), (20, 14)]
  | 8, 0 => [(5, 3), (7, 5), (9, 7), (11, 9), (13, 11), (15, 13), (17, 15), (19, 17), (21, 19), (21, 4), (6, 4), (8, 6), (10, 8), (12, 10), (14, 12), (16, 14), (18, 16), (20, 18)]
  | 8, 1 => [(6, 3), (9, 6), (12, 9), (15, 12), (18, 15), (21, 18), (21, 5), (8, 5), (11, 8), (14, 11), (17, 14), (20, 17), (20, 4), (7, 4), (10, 7), (13, 10), (16, 13), (19, 16)]
  | 8, 2 => [(7, 3), (11, 7), (15, 11), (19, 15), (19, 4), (8, 4), (12, 8), (16, 12), (20, 16), (20, 5), (9, 5), (13, 9), (17, 13), (21, 17), (21, 6), (10, 6), (14, 10), (18, 14)]
  | 8, 3 => [(8, 3), (13, 8), (18, 13), (18, 4), (9, 4), (14, 9), (19, 14), (19, 5), (10, 5), (15, 10), (20, 15), (20, 6), (11, 6), (16, 11), (21, 16), (21, 7), (12, 7), (17, 12)]
  | 8, 4 => [(9, 3), (15, 9), (21, 15), (21, 8), (14, 8), (20, 14), (20, 7), (13, 7), (19, 13), (19, 6), (12, 6), (18, 12), (18, 5), (11, 5), (17, 11), (17, 4), (10, 4), (16, 10)]
  | 9, 0 => [(5, 3), (7, 5), (9, 7), (11, 9), (13, 11), (15, 13), (17, 15), (19, 17), (21, 19), (6, 4), (8, 6), (10, 8), (12, 10), (14, 12), (16, 14), (18, 16), (20, 18), (22, 20)]
  | 9, 1 => [(6, 3), (9, 6), (12, 9), (15, 12), (18, 15), (21, 18), (21, 4), (7, 4), (10, 7), (13, 10), (16, 13), (19, 16), (22, 19), (22, 5), (8, 5), (11, 8), (14, 11), (17, 14), (20, 17)]
  | 9, 2 => [(7, 3), (11, 7), (15, 11), (19, 15), (8, 4), (12, 8), (16, 12), (20, 16), (9, 5), (13, 9), (17, 13), (21, 17), (10, 6), (14, 10), (18, 14), (22, 18)]
  | 9, 3 => [(8, 3), (13, 8), (18, 13), (9, 4), (14, 9), (19, 14), (10, 5), (15, 10), (20, 15), (11, 6), (16, 11), (21, 16), (12, 7), (17, 12), (22, 17)]
  | 9, 4 => [(9, 3), (15, 9), (21, 15), (21, 7), (13, 7), (19, 13), (19, 5), (11, 5), (17, 11), (10, 4), (16, 10), (22, 16), (22, 8), (14, 8), (20, 14), (20, 6), (12, 6), (18, 12)]
  | 10, 0 => [(5, 3), (7, 5), (9, 7), (11, 9), (13, 11), (15, 13), (17, 15), (19, 17), (21, 19), (23, 21), (23, 4), (6, 4), (8, 6), (10, 8), (12, 10), (14, 12), (16, 14), (18, 16), (20, 18), (22, 20)]
  | 10, 1 => [(6, 3), (9, 6), (12, 9), (15, 12), (18, 15), (21, 18), (7, 4), (10, 7), (13, 10), (16, 13), (19, 16), (22, 19), (8, 5), (11, 8), (14, 11), (17, 14), (20, 17), (23, 20)]
  | 10, 2 => [(7, 3), (11, 7), (15, 11), (19, 15), (23, 19), (23, 6), (10, 6), (14, 10), (18, 14), (22, 18), (22, 5), (9, 5), (13, 9), (17, 13), (21, 17), (21, 4), (8, 4), (12, 8), (16, 12), (20, 16)]
  | 10, 3 => [(8, 3), (13, 8), (18, 13), (23, 18), (23, 7), (12, 7), (17, 12), (22, 17), (22, 6), (11, 6), (16, 11), (21, 16), (21, 5), (10, 5), (15, 10), (20, 15), (20, 4), (9, 4), (14, 9), (19, 14)]
  | 10, 4 => [(9, 3), (15, 9), (21, 15), (21, 6), (12, 6), (18, 12), (10, 4), (16, 10), (22, 16), (22, 7), (13, 7), (19, 13), (11, 5), (17, 11), (23, 17), (23, 8), (14, 8), (20, 14)]
  | _, _ => []

theorem swapsQM_valid {m k : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10) (hk : k ≤ 4) :
    ValidL (3 + (2 + k) + (9 + m - k)) (swapsQM m k) ∧
      ∀ i < 3 + (2 + k) + (9 + m - k), rho (swapsQM m k) i = tgtK (2 + k) (9 + m - k) i := by
  have check : ([7, 8, 9, 10] : List ℕ).all (fun m' =>
      (List.range 5).all (fun k' =>
        ((swapsQM m' k').all (fun p => decide (p.2 < p.1 ∧ p.1 < 14 + m')) &&
         (List.range (14 + m')).all (fun i => decide (rho (swapsQM m' k') i = tgtK (2 + k') (9 + m' - k') i))))) = true := by
    decide
  have hm_mem : m ∈ ([7, 8, 9, 10] : List ℕ) := by
    rcases hm with rfl | rfl | rfl | rfl <;> simp
  have hmk := List.all_eq_true.mp (List.all_eq_true.mp check m hm_mem) k (List.mem_range.mpr (by omega))
  have h1 := (Bool.and_eq_true_iff.mp hmk).1
  have h2 := (Bool.and_eq_true_iff.mp hmk).2
  have hlen : 3 + (2 + k) + (9 + m - k) = 14 + m := by omega
  rw [hlen]
  constructor
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h1 p hp)
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h2 i (List.mem_range.mpr hi))

def swapsToMasks (n : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (2 ^ p.1 - 2 ^ p.2, swapMask n p.1 p.2))

def applyMasks : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | m :: M, x => applyMasks M (dswap m.1 m.2 x)

theorem applyMasks_eq (n : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    applyMasks (swapsToMasks n L) x = applySwaps n L x := by
  induction L generalizing x with
  | nil => rfl
  | cons p L ih =>
    change applyMasks (swapsToMasks n L) (dswap (2 ^ p.1 - 2 ^ p.2) (swapMask n p.1 p.2) x) =
      applySwaps n L (swapAB n p.1 p.2 x)
    exact ih _

private noncomputable def m_7_0_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 21 (swapsQM 7 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_7_1_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 21 (swapsQM 7 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_7_2_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 21 (swapsQM 7 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_7_3_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 21 (swapsQM 7 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_7_4_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 21 (swapsQM 7 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_8_0_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 22 (swapsQM 8 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_8_1_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 22 (swapsQM 8 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_8_2_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 22 (swapsQM 8 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_8_3_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 22 (swapsQM 8 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_8_4_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 22 (swapsQM 8 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_9_0_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 23 (swapsQM 9 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_9_1_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 23 (swapsQM 9 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_9_2_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 23 (swapsQM 9 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_9_3_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 23 (swapsQM 9 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_9_4_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 23 (swapsQM 9 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_10_0_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 24 (swapsQM 10 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_10_1_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 24 (swapsQM 10 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_10_2_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 24 (swapsQM 10 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_10_3_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 24 (swapsQM 10 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
private noncomputable def m_10_4_c : {xs : List (ℕ × ℕ) // xs = swapsToMasks 24 (swapsQM 10 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def masksQM (m k : ℕ) : List (ℕ × ℕ) :=
  match m, k with
  | 7, 0 => m_7_0_c.1
  | 7, 1 => m_7_1_c.1
  | 7, 2 => m_7_2_c.1
  | 7, 3 => m_7_3_c.1
  | 7, 4 => m_7_4_c.1
  | 8, 0 => m_8_0_c.1
  | 8, 1 => m_8_1_c.1
  | 8, 2 => m_8_2_c.1
  | 8, 3 => m_8_3_c.1
  | 8, 4 => m_8_4_c.1
  | 9, 0 => m_9_0_c.1
  | 9, 1 => m_9_1_c.1
  | 9, 2 => m_9_2_c.1
  | 9, 3 => m_9_3_c.1
  | 9, 4 => m_9_4_c.1
  | 10, 0 => m_10_0_c.1
  | 10, 1 => m_10_1_c.1
  | 10, 2 => m_10_2_c.1
  | 10, 3 => m_10_3_c.1
  | 10, 4 => m_10_4_c.1
  | _, _ => []

theorem masksQM_eq {m k : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10) (hk : k ≤ 4) :
    masksQM m k = swapsToMasks (14 + m) (swapsQM m k) := by
  rcases hm with rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact m_7_0_c.2
  · exact m_7_1_c.2
  · exact m_7_2_c.2
  · exact m_7_3_c.2
  · exact m_7_4_c.2
  · exact m_8_0_c.2
  · exact m_8_1_c.2
  · exact m_8_2_c.2
  · exact m_8_3_c.2
  · exact m_8_4_c.2
  · exact m_9_0_c.2
  · exact m_9_1_c.2
  · exact m_9_2_c.2
  · exact m_9_3_c.2
  · exact m_9_4_c.2
  · exact m_10_0_c.2
  · exact m_10_1_c.2
  · exact m_10_2_c.2
  · exact m_10_3_c.2
  · exact m_10_4_c.2

def oddResidues : ℕ → List ℕ
  | 0 => [1, 3]
  | 1 => [1, 5, 7, 3]
  | 2 => [1, 5, 9, 13, 15, 11, 7, 3]
  | 3 => [1, 5, 25, 29, 17, 21, 9, 13, 31, 27, 7, 3, 15, 11, 23, 19]
  | _ => [1, 5, 25, 61, 49, 53, 9, 45, 33, 37, 57, 29, 17, 21, 41, 13, 63, 59, 39, 3, 15, 11, 55, 19, 31, 27, 7, 35, 47, 43, 23, 51]

theorem oddResidues_len {k : ℕ} (hk : k ≤ 4) : (oddResidues k).length = 2 * 2 ^ k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem oddResidues_lt {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) :
    (oddResidues k).getD u 0 < 4 * 2 ^ k := by
  have h : ∀ k' ≤ 4, (oddResidues k').all (fun r => decide (r < 4 * 2 ^ k')) = true := by decide
  have hk' := h k hk
  have hu' : u < (oddResidues k).length := by rw [oddResidues_len hk]; exact hu
  have hmem : (oddResidues k)[u] ∈ oddResidues k := List.getElem_mem hu'
  have hget : (oddResidues k).getD u 0 = (oddResidues k)[u] := by simp [List.getD_eq_getElem?_getD, hu']
  rw [hget]
  exact of_decide_eq_true (List.all_eq_true.mp hk' _ hmem)

noncomputable def extractRowsM (m k B : ℕ) : List ℕ :=
  let M := applyMasks (masksQM m k) B
  let sh := Nat.shiftLeft 1 (Nat.sub (Nat.add 12 m) k)
  let rowMask := Nat.sub (Nat.shiftLeft 1 sh) 1
  (oddResidues k).map (fun r => Nat.xor (Nat.land (Nat.shiftRight M (Nat.mul sh r)) rowMask) 0)

theorem extractRowsM_len {m k : ℕ} (hk : k ≤ 4) (B : ℕ) :
    (extractRowsM m k B).length = 2 * 2 ^ k := by
  unfold extractRowsM
  simp [oddResidues_len hk]

theorem extractRowsM_get {m k u t : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10) (hk : k ≤ 4)
    (hu : u < 2 * 2 ^ k) :
    (extractRowsM m k (joinTilesQ k m t)).getD u 0 =
      packed 8 (2 ^ (9 + m - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * t + i)) := by
  have hm_le : m ≤ 10 := by rcases hm with rfl | rfl | rfl | rfl <;> omega
  have hm_ge : 7 ≤ m := by rcases hm with rfl | rfl | rfl | rfl <;> omega
  have hu' : u < (oddResidues k).length := by rw [oddResidues_len hk]; exact hu
  have hsh : Nat.shiftLeft 1 (Nat.sub (Nat.add 12 m) k) = 2 ^ (12 + m - k) := by
    change 1 <<< (12 + m - k) = _; rw [Nat.one_shiftLeft]
  have hrm : Nat.sub (Nat.shiftLeft 1 (2 ^ (12 + m - k))) 1 = 2 ^ (2 ^ (12 + m - k)) - 1 := by
    change (1 <<< 2 ^ (12 + m - k)) - 1 = _; rw [Nat.one_shiftLeft]
  have hw_eq : 8 * 2 ^ (9 + m - k) = 2 ^ (12 + m - k) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    congr 1; omega
  have ek : 4 * 2 ^ k = 2 ^ (2 + k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  have ebm : 2 ^ m * (512 / 2 ^ k) = 2 ^ (9 + m - k) := by
    have h512 : 512 / 2 ^ k = 2 ^ (9 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h512, ← pow_add]; congr 1; omega
  have ew : 8 * (4 * 2 ^ k) = 8 * 2 ^ (2 + k) := by rw [ek]
  have e3 : 3 + (9 + m - k) = 12 + m - k := by omega
  have h14 : 3 + (2 + k) + (9 + m - k) = 14 + m := by omega
  obtain ⟨hv, hr⟩ := swapsQM_valid hm hk
  have hM : applyMasks (masksQM m k) (joinTilesQ k m t) =
      packed (2 ^ (12 + m - k)) (4 * 2 ^ k)
        (fun r => packed 8 (2 ^ (9 + m - k)) (fun i => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))) := by
    rw [masksQM_eq hm hk, applyMasks_eq, joinTilesQ_eq hk m t]
    have htr := transposeK_eq (2 + k) (9 + m - k) (swapsQM m k) hv hr
      (fun i r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))
      (fun b r => cntQ_lt_any k r _ hk)
    rw [h14, ← ew, ← ek, e3] at htr
    rw [ebm]
    exact htr
  have rfit : Fits (2 ^ (12 + m - k)) (4 * 2 ^ k)
      (fun r => packed 8 (2 ^ (9 + m - k)) (fun i => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))) := by
    intro r _
    rw [← hw_eq]
    exact packed_lt _ _ _ (fun i _ => cntQ_lt_any k r _ hk)
  unfold extractRowsM
  dsimp only
  rw [hsh, List.getD_eq_getElem?_getD, List.getElem?_map]
  have hget : (oddResidues k)[u]? = some ((oddResidues k).getD u 0) := by
    simp [List.getD_eq_getElem?_getD, hu']
  rw [hget]
  dsimp only [Option.map_some, Option.getD_some]
  have hx : ∀ a : ℕ, Nat.xor a 0 = a := fun a => Nat.xor_zero a
  rw [hx, hM]
  exact lane_of_packed _ rfit (oddResidues_lt hk hu)

noncomputable def bankRowsAll (m t : ℕ) : List ℕ :=
  let res := blockByChunkAll 10 m t
  extractRowsM m 0 res.1 ++ extractRowsM m 1 res.2.1 ++
  extractRowsM m 2 res.2.2.1 ++ extractRowsM m 3 res.2.2.2.1 ++
  extractRowsM m 4 res.2.2.2.2

def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun x _ ih n => Nat.casesOn (motive := fun _ => ℕ) n x (fun k => ih k)) l

theorem nth_eq (l : List ℕ) (c : ℕ) : nth l c = (l[c]?).getD 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih => cases c with
    | zero => rfl
    | succ c =>
      rw [show nth (x :: xs) (c + 1) = nth xs c from rfl, ih]
      simp

def rowOff (k : ℕ) : ℕ := 2 * 2 ^ k - 2

private theorem getElem?_append_left' {α : Type*} {xs ys : List α} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := List.getElem?_append_left hi

private theorem getElem?_append_right' {α : Type*} {xs ys : List α} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := List.getElem?_append_right hi

theorem bankRowsAll_get {m k u t : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10)
    (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) :
    nth (bankRowsAll m t) (rowOff k + u) =
      packed 8 (2 ^ (9 + m - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * t + i)) := by
  rw [nth_eq, bankRowsAll, blockByChunkAll_eq 10 m t]
  have l0 : (extractRowsM m 0 (joinTilesQ 0 m t)).length = 2 := extractRowsM_len (by decide) _
  have l1 : (extractRowsM m 1 (joinTilesQ 1 m t)).length = 4 := extractRowsM_len (by decide) _
  have l2 : (extractRowsM m 2 (joinTilesQ 2 m t)).length = 8 := extractRowsM_len (by decide) _
  have l3 : (extractRowsM m 3 (joinTilesQ 3 m t)).length = 16 := extractRowsM_len (by decide) _
  rw [← extractRowsM_get hm hk hu]
  simp only [List.getD_eq_getElem?_getD]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp only [rowOff] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc, getElem?_append_left' (by omega)]
    congr 2; omega
  · simp only [rowOff] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getElem?_append_right' (by omega), getElem?_append_left' (by omega)]
    congr 2; omega
  · simp only [rowOff] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getElem?_append_right' (by omega), getElem?_append_right' (by omega),
        getElem?_append_left' (by omega)]
    congr 2; omega
  · simp only [rowOff] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getElem?_append_right' (by omega), getElem?_append_right' (by omega),
        getElem?_append_right' (by omega), getElem?_append_left' (by omega)]
    congr 2; omega
  · simp only [rowOff] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        getElem?_append_right' (by omega), getElem?_append_right' (by omega),
        getElem?_append_right' (by omega), getElem?_append_right' (by omega)]
    congr 2; omega

def bankM (b : ℕ) : ℕ :=
  if b < 84 then 10 else if b < 116 then 9 else if b < 180 then 8 else 7

def bankT (b : ℕ) : ℕ :=
  if b < 84 then 29576 + 1024 * b
  else if b < 116 then 115592 + 512 * (b - 84)
  else if b < 180 then 131976 + 256 * (b - 116)
  else 148360 + 128 * (b - 180)

theorem bankM_valid (b : ℕ) : bankM b = 7 ∨ bankM b = 8 ∨ bankM b = 9 ∨ bankM b = 10 := by
  unfold bankM
  split_ifs <;> simp

abbrev VAll (b : ℕ) := {xs : List ℕ // xs = bankRowsAll (bankM b) (bankT b)}

noncomputable def asAtAll (i : ℕ) (v : VAll i) (b : ℕ) : VAll b :=
  if h : i = b then h ▸ v else ⟨_, rfl⟩

noncomputable def bankRow (E : ∀ b, VAll b) (k u b : ℕ) : ℕ :=
  if b < 303 then nth (E b).1 (rowOff k + u) else 0

theorem bankRow_eq (E : ∀ b, VAll b) {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (b : ℕ) :
    bankRow E k u b =
      packed 8 (2 ^ (9 + bankM b - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * bankT b + i)) := by
  unfold bankRow
  split_ifs with hb
  · rw [(E b).2]
    exact bankRowsAll_get (bankM_valid b) hk hu
  · have hb_ge : 303 ≤ b := by omega
    have hm7 : bankM b = 7 := by
      unfold bankM; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have ht_hi : 164104 ≤ bankT b := by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    symm
    change word _ _ _ = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hip := Finset.mem_range.mp hi
    have hm7_len : 2 ^ (9 + bankM b - k) = (512 / 2 ^ k) * 128 := by
      rw [hm7]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have hbi : i < (512 / 2 ^ k) * 128 := hm7_len ▸ hip
    have hd0 : 0 < 512 / 2 ^ k := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    let q0 := i / (512 / 2 ^ k)
    let i0 := i % (512 / 2 ^ k)
    have hi0 : i0 < 512 / 2 ^ k := Nat.mod_lt _ hd0
    have heq : (512 / 2 ^ k) * bankT b + i = (512 / 2 ^ k) * (bankT b + q0) + i0 := by
      have hdm : (512 / 2 ^ k) * q0 + i0 = i := Nat.div_add_mod i (512 / 2 ^ k)
      rw [Nat.mul_add, Nat.add_assoc, hdm]
    change cntQ _ _ _ _ * _ = 0
    rw [heq, cntQ_zero_out hk hi0 (Or.inr (Nat.lt_of_lt_of_le (by omega : 164086 < bankT b) (Nat.le_add_right _ _))), Nat.zero_mul]

noncomputable def superRow (E : ∀ b, VAll b) (k s u : ℕ) : ℕ :=
  if s < 84 then bankRow E k u s
  else if s < 100 then
    let b0 := 84 + 2 * (s - 84)
    let w := Nat.shiftLeft 1 (21 - k)
    Nat.add (bankRow E k u b0) (Nat.shiftLeft (bankRow E k u (b0 + 1)) w)
  else if s < 116 then
    let b0 := 116 + 4 * (s - 100)
    let w1 := Nat.shiftLeft 1 (20 - k)
    let w2 := Nat.shiftLeft 1 (21 - k)
    let l := Nat.add (bankRow E k u b0) (Nat.shiftLeft (bankRow E k u (b0 + 1)) w1)
    let r := Nat.add (bankRow E k u (b0 + 2)) (Nat.shiftLeft (bankRow E k u (b0 + 3)) w1)
    Nat.add l (Nat.shiftLeft r w2)
  else if s < 132 then
    let b0 := 180 + 8 * (s - 116)
    let w1 := Nat.shiftLeft 1 (19 - k)
    let w2 := Nat.shiftLeft 1 (20 - k)
    let w4 := Nat.shiftLeft 1 (21 - k)
    let p0 := Nat.add (bankRow E k u b0) (Nat.shiftLeft (bankRow E k u (b0 + 1)) w1)
    let p1 := Nat.add (bankRow E k u (b0 + 2)) (Nat.shiftLeft (bankRow E k u (b0 + 3)) w1)
    let p2 := Nat.add (bankRow E k u (b0 + 4)) (Nat.shiftLeft (bankRow E k u (b0 + 5)) w1)
    let p3 := Nat.add (bankRow E k u (b0 + 6)) (Nat.shiftLeft (bankRow E k u (b0 + 7)) w1)
    let q0 := Nat.add p0 (Nat.shiftLeft p1 w2)
    let q1 := Nat.add p2 (Nat.shiftLeft p3 w2)
    Nat.add q0 (Nat.shiftLeft q1 w4)
  else 0

theorem superRow_eq (E : ∀ b, VAll b) {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (s : ℕ) :
    superRow E k s u =
      packed 8 (2 ^ (19 - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * (29576 + 1024 * s) + i)) := by
  have hmerge : ∀ (d1 d2 tA tB sft nA nB : ℕ),
      d1 = 2 ^ nA → d2 = 2 ^ nB → sft = 8 * d1 → tB = tA + d1 →
      ∀ r,
        Nat.add (packed 8 d1 (fun i => cntQ (4 * 2 ^ k) (2 ^ k) r (tA + i)))
                (Nat.shiftLeft (packed 8 d2 (fun i => cntQ (4 * 2 ^ k) (2 ^ k) r (tB + i))) sft) =
        packed 8 (d1 + d2) (fun i => cntQ (4 * 2 ^ k) (2 ^ k) r (tA + i)) := by
    intro d1 d2 tA tB sft nA nB _ _ hsft htB r
    change packed 8 d1 _ + ((packed 8 d2 _) <<< sft) = _
    rw [hsft, htB, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 8) ^ d1)]
    simp only [packed]
    rw [Ap2PowWords.split, ← pow_mul]
    congr 1; apply congrArg; apply congrArg (word _ _); funext i; congr 1
    exact Nat.add_assoc tA d1 i
  unfold superRow
  split_ifs with hs1 hs2 hs3 hs4
  · rw [bankRow_eq E hk hu s]
    have hm : bankM s = 10 := by unfold bankM; rw [if_pos hs1]
    have ht : bankT s = 29576 + 1024 * s := by unfold bankT; rw [if_pos hs1]
    rw [hm, ht, show 9 + 10 - k = 19 - k by omega]
  · dsimp only
    rw [bankRow_eq E hk hu, bankRow_eq E hk hu]
    have hm0 : bankM (84 + 2 * (s - 84)) = 9 := by
      unfold bankM; rw [if_neg (by omega), if_pos (by omega)]
    have hm1 : bankM (84 + 2 * (s - 84) + 1) = 9 := by
      unfold bankM; rw [if_neg (by omega), if_pos (by omega)]
    have ht0 : bankT (84 + 2 * (s - 84)) = 29576 + 1024 * s := by
      unfold bankT; rw [if_neg (by omega), if_pos (by omega)]; omega
    have ht1 : bankT (84 + 2 * (s - 84) + 1) = 29576 + 1024 * s + 512 := by
      unfold bankT; rw [if_neg (by omega), if_pos (by omega)]; omega
    rw [hm0, hm1, ht0, ht1]
    have hw : Nat.shiftLeft 1 (21 - k) = 8 * 2 ^ (9 + 9 - k) := by
      change 1 <<< (21 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have e2 : 2 ^ (9 + 9 - k) + 2 ^ (9 + 9 - k) = 2 ^ (19 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have hidx : (512 / 2 ^ k) * (29576 + 1024 * s + 512) =
        (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (9 + 9 - k) := by
      have e512 : (512 / 2 ^ k) * 512 = 2 ^ (9 + 9 - k) := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [Nat.mul_add, e512]
    rw [hmerge (2 ^ (9 + 9 - k)) (2 ^ (9 + 9 - k)) _ _ _ (9 + 9 - k) (9 + 9 - k) rfl rfl hw hidx, e2]
  · dsimp only
    rw [bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu]
    have hm_j : ∀ j ≤ 3, bankM (116 + 4 * (s - 100) + j) = 8 := fun j hj => by
      unfold bankM; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hm0 : bankM (116 + 4 * (s - 100)) = 8 := hm_j 0 (by decide)
    have ht0 : bankT (116 + 4 * (s - 100)) = 29576 + 1024 * s := by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    have ht1 : bankT (116 + 4 * (s - 100) + 1) = 29576 + 1024 * s + 256 := by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    have ht2 : bankT (116 + 4 * (s - 100) + 2) = 29576 + 1024 * s + 512 := by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    have ht3 : bankT (116 + 4 * (s - 100) + 3) = 29576 + 1024 * s + 768 := by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    rw [hm0, hm_j 1 (by decide), hm_j 2 (by decide), hm_j 3 (by decide), ht0, ht1, ht2, ht3]
    have hw1 : Nat.shiftLeft 1 (20 - k) = 8 * 2 ^ (9 + 8 - k) := by
      change 1 <<< (20 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have hw2 : Nat.shiftLeft 1 (21 - k) = 8 * 2 ^ (18 - k) := by
      change 1 <<< (21 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have e2 : 2 ^ (9 + 8 - k) + 2 ^ (9 + 8 - k) = 2 ^ (18 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have e4 : 2 ^ (18 - k) + 2 ^ (18 - k) = 2 ^ (19 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have d256 : (512 / 2 ^ k) * 256 = 2 ^ (9 + 8 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have d512 : (512 / 2 ^ k) * 512 = 2 ^ (18 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have i1 : (512 / 2 ^ k) * (29576 + 1024 * s + 256) = (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (9 + 8 - k) := by
      rw [Nat.mul_add, d256]
    have i2 : (512 / 2 ^ k) * (29576 + 1024 * s + 512) = (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (18 - k) := by
      rw [Nat.mul_add, d512]
    have i3 : (512 / 2 ^ k) * (29576 + 1024 * s + 768) =
        (512 / 2 ^ k) * (29576 + 1024 * s + 512) + 2 ^ (9 + 8 - k) := by
      rw [Nat.mul_add, Nat.mul_add, ← d256]; ring
    rw [hmerge (2 ^ (9 + 8 - k)) (2 ^ (9 + 8 - k)) _ _ _ (9 + 8 - k) (9 + 8 - k) rfl rfl hw1 i1,
        hmerge (2 ^ (9 + 8 - k)) (2 ^ (9 + 8 - k)) _ _ _ (9 + 8 - k) (9 + 8 - k) rfl rfl hw1 i3,
        e2, hmerge (2 ^ (18 - k)) (2 ^ (18 - k)) _ _ _ (18 - k) (18 - k) rfl rfl hw2 i2, e4]
  · dsimp only
    rw [bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu,
        bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu, bankRow_eq E hk hu]
    have hms : ∀ j ≤ 7, bankM (180 + 8 * (s - 116) + j) = 7 := fun j hj => by
      unfold bankM; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hms0 : bankM (180 + 8 * (s - 116)) = 7 := hms 0 (by decide)
    have hts : ∀ j ≤ 7, bankT (180 + 8 * (s - 116) + j) = 29576 + 1024 * s + 128 * j := fun j hj => by
      unfold bankT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    have hts0 : bankT (180 + 8 * (s - 116)) = 29576 + 1024 * s := hts 0 (by decide)
    rw [hms0, hms 1 (by decide), hms 2 (by decide), hms 3 (by decide),
        hms 4 (by decide), hms 5 (by decide), hms 6 (by decide), hms 7 (by decide),
        hts0, hts 1 (by decide), hts 2 (by decide), hts 3 (by decide),
        hts 4 (by decide), hts 5 (by decide), hts 6 (by decide), hts 7 (by decide)]
    have hw1 : Nat.shiftLeft 1 (19 - k) = 8 * 2 ^ (9 + 7 - k) := by
      change 1 <<< (19 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have hw2 : Nat.shiftLeft 1 (20 - k) = 8 * 2 ^ (17 - k) := by
      change 1 <<< (20 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have hw4 : Nat.shiftLeft 1 (21 - k) = 8 * 2 ^ (18 - k) := by
      change 1 <<< (21 - k) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have e2 : 2 ^ (9 + 7 - k) + 2 ^ (9 + 7 - k) = 2 ^ (17 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have e4 : 2 ^ (17 - k) + 2 ^ (17 - k) = 2 ^ (18 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have e8 : 2 ^ (18 - k) + 2 ^ (18 - k) = 2 ^ (19 - k) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have d128 : (512 / 2 ^ k) * 128 = 2 ^ (9 + 7 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have d256 : (512 / 2 ^ k) * 256 = 2 ^ (17 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have d512 : (512 / 2 ^ k) * 512 = 2 ^ (18 - k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have i1 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 1) =
        (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (9 + 7 - k) := by rw [← d128]; ring
    have i2 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 2) =
        (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (17 - k) := by rw [← d256]; ring
    have i3 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 3) =
        (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 2) + 2 ^ (9 + 7 - k) := by rw [← d128]; ring
    have i4 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 4) =
        (512 / 2 ^ k) * (29576 + 1024 * s) + 2 ^ (18 - k) := by rw [← d512]; ring
    have i5 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 5) =
        (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 4) + 2 ^ (9 + 7 - k) := by rw [← d128]; ring
    have i6 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 6) =
        (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 4) + 2 ^ (17 - k) := by rw [← d256]; ring
    have i7 : (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 7) =
        (512 / 2 ^ k) * (29576 + 1024 * s + 128 * 6) + 2 ^ (9 + 7 - k) := by rw [← d128]; ring
    rw [hmerge (2 ^ (9 + 7 - k)) (2 ^ (9 + 7 - k)) _ _ _ (9 + 7 - k) (9 + 7 - k) rfl rfl hw1 i1,
        hmerge (2 ^ (9 + 7 - k)) (2 ^ (9 + 7 - k)) _ _ _ (9 + 7 - k) (9 + 7 - k) rfl rfl hw1 i3,
        hmerge (2 ^ (9 + 7 - k)) (2 ^ (9 + 7 - k)) _ _ _ (9 + 7 - k) (9 + 7 - k) rfl rfl hw1 i5,
        hmerge (2 ^ (9 + 7 - k)) (2 ^ (9 + 7 - k)) _ _ _ (9 + 7 - k) (9 + 7 - k) rfl rfl hw1 i7,
        e2,
        hmerge (2 ^ (17 - k)) (2 ^ (17 - k)) _ _ _ (17 - k) (17 - k) rfl rfl hw2 i2,
        hmerge (2 ^ (17 - k)) (2 ^ (17 - k)) _ _ _ (17 - k) (17 - k) rfl rfl hw2 i6,
        e4,
        hmerge (2 ^ (18 - k)) (2 ^ (18 - k)) _ _ _ (18 - k) (18 - k) rfl rfl hw4 i4,
        e8]
  · have hs_ge : 132 ≤ s := by omega
    have ht_hi : 164086 < 29576 + 1024 * s := by omega
    symm; change word _ _ _ = 0
    apply Finset.sum_eq_zero; intro i hi
    have hip := Finset.mem_range.mp hi
    have ebm : 2 ^ (19 - k) = (512 / 2 ^ k) * 1024 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have hbi : i < (512 / 2 ^ k) * 1024 := ebm ▸ hip
    have hd0 : 0 < 512 / 2 ^ k := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    let q0 := i / (512 / 2 ^ k)
    let i0 := i % (512 / 2 ^ k)
    have hi0 : i0 < 512 / 2 ^ k := Nat.mod_lt _ hd0
    have heq : (512 / 2 ^ k) * (29576 + 1024 * s) + i =
        (512 / 2 ^ k) * ((29576 + 1024 * s) + q0) + i0 := by
      have hdm : (512 / 2 ^ k) * q0 + i0 = i := Nat.div_add_mod i (512 / 2 ^ k)
      rw [← hdm]; ring
    change cntQ _ _ _ _ * _ = 0
    rw [heq, cntQ_zero_out hk hi0 (Or.inr (Nat.lt_of_lt_of_le ht_hi (Nat.le_add_right _ _))), Nat.zero_mul]

def c1Tile0 (_k : ℕ) : ℕ := 29576

def c1ChunkBlks (k : ℕ) : ℕ :=
  match k with
  | 0 => 20
  | 1 => 40
  | 2 => 80
  | 3 => 160
  | _ => 160

def c1NumChunks (k : ℕ) : ℕ :=
  match k with
  | 0 => 7
  | 1 => 4
  | 2 => 2
  | 3 => 1
  | _ => 1

def c1ChunkTiles (k c : ℕ) : ℕ :=
  let b := c1ChunkBlks k
  if c + 1 < c1NumChunks k then b else 132 - (c1NumChunks k - 1) * b

noncomputable def pow2Super (E : ∀ b, VAll b) (k u : ℕ) : ℕ → ℕ → ℕ
  | 0, s0 => superRow E k s0 u
  | d + 1, s0 =>
    let n := Nat.shiftLeft 1 d
    let sft := Nat.shiftLeft 1 (22 - k + d)
    Nat.add (pow2Super E k u d s0) (Nat.shiftLeft (pow2Super E k u d (Nat.add s0 n)) sft)

theorem pow2Super_eq (E : ∀ b, VAll b) {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (d s0 : ℕ) :
    pow2Super E k u d s0 =
      packed 8 (2 ^ d * 2 ^ (19 - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * (29576 + 1024 * s0) + i)) := by
  induction d generalizing s0 with
  | zero =>
    simpa only [pow2Super, pow_zero, Nat.one_mul] using superRow_eq E hk hu s0
  | succ d ih =>
    rw [pow2Super]
    have hn : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; exact Nat.one_shiftLeft d
    have hsft : Nat.shiftLeft 1 (22 - k + d) = 8 * (2 ^ d * 2 ^ (19 - k)) := by
      change 1 <<< (22 - k + d) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      congr 1; omega
    have ebm : 2 ^ d * 2 ^ (19 - k) = (512 / 2 ^ k) * (1024 * 2 ^ d) := by
      have e512 : (512 / 2 ^ k) * 1024 = 2 ^ (19 - k) := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [← e512]; ring
    rw [hn, ih s0, ih (Nat.add s0 (2 ^ d)), hsft]
    change packed 8 _ _ + ((packed 8 _ _) <<< _) = _
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 8) ^ (2 ^ d * 2 ^ (19 - k)))]
    have hlen : 2 ^ (d + 1) * 2 ^ (19 - k) = 2 ^ d * 2 ^ (19 - k) + 2 ^ d * 2 ^ (19 - k) := by
      rw [pow_succ]; ring
    rw [hlen]
    simp only [packed]
    rw [Ap2PowWords.split, ← pow_mul]
    congr 1; apply congrArg; apply congrArg (word _ _); funext i; congr 1
    change (512 / 2 ^ k) * (29576 + 1024 * (s0 + 2 ^ d)) + i = _
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ebm]; ring

def listPowSum : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2 ^ d + listPowSum ds

noncomputable def joinSuperList (E : ∀ b, VAll b) (k u : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, s0 =>
    let n := Nat.shiftLeft 1 d
    let sft := Nat.shiftLeft 1 (22 - k + d)
    Nat.add (pow2Super E k u d s0) (Nat.shiftLeft (joinSuperList E k u ds (Nat.add s0 n)) sft)

theorem joinSuperList_eq (E : ∀ b, VAll b) {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k)
    (ds : List ℕ) (s0 : ℕ) :
    joinSuperList E k u ds s0 =
      packed 8 (listPowSum ds * 2 ^ (19 - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0) ((512 / 2 ^ k) * (29576 + 1024 * s0) + i)) := by
  induction ds generalizing s0 with
  | nil => simp [joinSuperList, listPowSum, packed, word]
  | cons d ds ih =>
    rw [joinSuperList]
    have hn : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; exact Nat.one_shiftLeft d
    have hsft : Nat.shiftLeft 1 (22 - k + d) = 8 * (2 ^ d * 2 ^ (19 - k)) := by
      change 1 <<< (22 - k + d) = _; rw [Nat.one_shiftLeft]
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      congr 1; omega
    have ebm : 2 ^ d * 2 ^ (19 - k) = (512 / 2 ^ k) * (1024 * 2 ^ d) := by
      have e512 : (512 / 2 ^ k) * 1024 = 2 ^ (19 - k) := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [← e512]; ring
    rw [hn, pow2Super_eq E hk hu d s0, ih (Nat.add s0 (2 ^ d)), hsft]
    change packed 8 _ _ + ((packed 8 _ _) <<< _) = _
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 8) ^ (2 ^ d * 2 ^ (19 - k)))]
    have hlen : listPowSum (d :: ds) * 2 ^ (19 - k) =
        2 ^ d * 2 ^ (19 - k) + listPowSum ds * 2 ^ (19 - k) := by
      simp [listPowSum, Nat.add_mul]
    rw [hlen]
    simp only [packed]
    rw [Ap2PowWords.split, ← pow_mul]
    congr 1; apply congrArg; apply congrArg (word _ _); funext i; congr 1
    change (512 / 2 ^ k) * (29576 + 1024 * (s0 + 2 ^ d)) + i = _
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ebm]; ring

noncomputable def chunkRowFromBanks (E : ∀ b, VAll b) (k c u : ℕ) : ℕ :=
  let b := c1ChunkTiles k c
  let s0 := c1ChunkBlks k * c
  let ds :=
    if b = 160 then [7, 5]
    else if b = 132 then [7, 2]
    else if b = 80 then [6, 4]
    else if b = 52 then [5, 4, 2]
    else if b = 40 then [5, 3]
    else if b = 20 then [4, 2]
    else [3, 2]
  joinSuperList E k u ds s0

theorem chunkRowFromBanks_eq (E : ∀ b, VAll b) {k c u : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (hu : u < 2 * 2 ^ k) :
    chunkRowFromBanks E k c u =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0)
          ((512 / 2 ^ k) * (c1Tile0 k + 1024 * c1ChunkBlks k * c) + i)) := by
  have helper : ∀ (tiles blks : ℕ) (ds : List ℕ),
      c1ChunkTiles k c = tiles → c1ChunkBlks k = blks →
      tiles = listPowSum ds →
      (if tiles = 160 then [7, 5] else if tiles = 132 then [7, 2] else if tiles = 80 then [6, 4]
        else if tiles = 52 then [5, 4, 2] else if tiles = 40 then [5, 3]
        else if tiles = 20 then [4, 2] else [3, 2]) = ds →
      chunkRowFromBanks E k c u =
        packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
          (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0)
            ((512 / 2 ^ k) * (c1Tile0 k + 1024 * c1ChunkBlks k * c) + i)) := by
    intro tiles blks ds htiles hblks hsum hds
    dsimp only [chunkRowFromBanks]
    rw [htiles, hds, joinSuperList_eq E hk hu ds (c1ChunkBlks k * c), ← hsum]
    dsimp only [c1Tile0]
    congr 1
    funext i
    congr 1
    ring
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · by_cases hc1 : c + 1 < c1NumChunks 0
    · exact helper 20 20 [4, 2] (by rw [c1ChunkTiles, if_pos hc1]; rfl) rfl (by decide) (by decide)
    · have hce : c = 6 := by have : c1NumChunks 0 = 7 := rfl; omega
      subst hce
      exact helper 12 20 [3, 2] (by decide) rfl (by decide) (by decide)
  · by_cases hc1 : c + 1 < c1NumChunks 1
    · exact helper 40 40 [5, 3] (by rw [c1ChunkTiles, if_pos hc1]; rfl) rfl (by decide) (by decide)
    · have hce : c = 3 := by have : c1NumChunks 1 = 4 := rfl; omega
      subst hce
      exact helper 12 40 [3, 2] (by decide) rfl (by decide) (by decide)
  · by_cases hc1 : c + 1 < c1NumChunks 2
    · exact helper 80 80 [6, 4] (by rw [c1ChunkTiles, if_pos hc1]; rfl) rfl (by decide) (by decide)
    · have hce : c = 1 := by have : c1NumChunks 2 = 2 := rfl; omega
      subst hce
      exact helper 52 80 [5, 4, 2] (by decide) rfl (by decide) (by decide)
  · have hce : c = 0 := by have : c1NumChunks 3 = 1 := rfl; omega
    subst hce
    exact helper 132 160 [7, 2] (by decide) rfl (by decide) (by decide)
  · have hce : c = 0 := by have : c1NumChunks 4 = 1 := rfl; omega
    subst hce
    exact helper 132 160 [7, 2] (by decide) rfl (by decide) (by decide)

noncomputable def c1ChunksFromBanks (E : ∀ b, VAll b) (k : ℕ) : List (List ℕ) :=
  (List.range (c1NumChunks k)).map (fun c =>
    (List.range (2 * 2 ^ k)).map (fun u => chunkRowFromBanks E k c u))

theorem c1ChunksFromBanks_len (E : ∀ b, VAll b) (k : ℕ) :
    (c1ChunksFromBanks E k).length = c1NumChunks k := by
  simp [c1ChunksFromBanks]

theorem c1ChunksFromBanks_row_len (E : ∀ b, VAll b) {k c : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k) :
    ((c1ChunksFromBanks E k).getD c []).length = 2 * 2 ^ k := by
  unfold c1ChunksFromBanks
  simp [List.getD_eq_getElem?_getD, hc]

theorem c1ChunksFromBanks_get (E : ∀ b, VAll b) {k c u : ℕ} (hk : k ≤ 4)
    (hc : c < c1NumChunks k) (hu : u < 2 * 2 ^ k) :
    ((c1ChunksFromBanks E k).getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => cntQ (4 * 2 ^ k) (2 ^ k) ((oddResidues k).getD u 0)
          ((512 / 2 ^ k) * (c1Tile0 k + 1024 * c1ChunkBlks k * c) + i)) := by
  unfold c1ChunksFromBanks
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  exact chunkRowFromBanks_eq E hk hc hu

end Ap2PowHistBank
end
