import Conjectures.MolsTen.UuTargetKleinFour.PlaneDefs

namespace KTen.Front

namespace MaskProof

theorem byte_mod (a i : Nat) :
    codeAt a i = Nat.mod (a >>> (8*i)) 256 :=
  Nat.and_two_pow_sub_one_eq_mod _ 8

theorem byte_bit (a i r : Nat) :
    (codeAt a i).testBit r = (decide (r < 8) && a.testBit (8*i+r)) := by
  rw [byte_mod]
  change ((a >>> (8*i)) % (2^8)).testBit r = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem byte_xor (a b i : Nat) :
    codeAt (a ^^^ b) i = codeAt a i ^^^ codeAt b i := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [byte_bit,Nat.testBit_xor,Nat.testBit_xor,byte_bit,byte_bit]
  by_cases h : r < 8 <;> simp [h]

theorem byte_const (i : Nat) (hi : i < 224) :
    codeAt (127 * Gate.rep 8 224) i = 127 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [byte_bit,Nat.mul_comm 8 i]
  by_cases h : r < 8
  · rw [Gate.bit_mulrep 8 224 127 (by decide) i r hi h]
    simp [h]
  · have hl : (127:Nat) < 2^r :=
      Nat.lt_of_lt_of_le (by decide : (127:Nat) < 2^8)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,Nat.testBit_lt_two_pow hl]

theorem byte_add (a b i : Nat)
    (h : ∀ j, j ≤ i → codeAt a j + codeAt b j < 256) :
    codeAt (a+b) i = codeAt a i + codeAt b i := by
  have hshift : ∀ n, n ≤ i → (a+b) >>> (8*n) = (a >>> (8*n)) + (b >>> (8*n)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_add,Nat.shiftRight_add,
        ih (by omega)]
      have hc := h n (by omega)
      rw [byte_mod,byte_mod] at hc
      rw [Nat.shiftRight_eq_div_pow _ 8,Nat.shiftRight_eq_div_pow _ 8,
        Nat.shiftRight_eq_div_pow _ 8]
      change ((a >>> (8*n)) + (b >>> (8*n))) / 256 = (a >>> (8*n))/256 + (b >>> (8*n))/256
      change ((a >>> (8*n)) % 256) + ((b >>> (8*n)) % 256) < 256 at hc
      omega
  have hc := h i (Nat.le_refl _)
  rw [byte_mod,byte_mod] at hc
  rw [byte_mod,hshift i (Nat.le_refl _),byte_mod,byte_mod]
  exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt hc)

theorem diff_bit (a b i : Nat) (hi : i < 224)
    (ha : ∀ j < 224, codeAt a j < 82) (hb : ∀ j < 224, codeAt b j < 82)
    (hne : codeAt a i ≠ codeAt b i) :
    (diff a b).testBit (8*i+7) = true := by
  have hsum : ∀ j, j ≤ i → codeAt (a ^^^ b) j + codeAt (127 * Gate.rep 8 224) j < 256 := by
    intro j hj
    have hlt := Nat.lt_of_le_of_lt hj hi
    rw [byte_xor,byte_const j hlt]
    have hu := ha j hlt
    have hv := hb j hlt
    have hx : codeAt a j ^^^ codeAt b j < 2^7 := Nat.xor_lt_two_pow (by omega) (by omega)
    omega
  have hpos : 0 < codeAt a i ^^^ codeAt b i :=
    Nat.pos_of_ne_zero (fun h => hne (Nat.xor_eq_zero_iff.mp h))
  have hval : codeAt (diff a b) i = (codeAt a i ^^^ codeAt b i) + 127 := by
    change codeAt ((a ^^^ b) + 127 * Gate.rep 8 224) i = _
    rw [byte_add _ _ _ hsum,byte_xor,byte_const i hi]
  have hup := hsum i (Nat.le_refl _)
  rw [byte_xor,byte_const i hi] at hup
  have hbit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (n := codeAt (diff a b) i) (i := 7) (by omega) (by omega)
  simpa only [byte_bit,show (7:Nat) < 8 by decide,decide_true,Bool.true_and] using hbit

theorem marker (i : Nat) (hi : i < 224) (r : Nat) (hr : r < 8) :
    (Gate.rep 8 224).testBit (8*i+r) = decide (r = 0) := by
  rw [Nat.mul_comm 8 i, ← Nat.one_mul (Gate.rep 8 224),
    Gate.bit_mulrep 8 224 1 (by decide) i r hi hr]
  change ((2:Nat)^0).testBit r = _
  simp only [Nat.testBit_two_pow,eq_comm]

theorem marker_self (i : Nat) (hi : i < 224) :
    ((Gate.rep 8 224) <<< 7).testBit (8*i+7) = true := by
  rw [Nat.testBit_shiftLeft, show 8*i+7-7 = 8*i+0 by omega,marker i hi 0 (by decide)]
  simp

theorem marker_only (j : Nat) (hj : j < 8*224)
    (h : ((Gate.rep 8 224) <<< 7).testBit j = true) :
    ∃ u, j = 8*u + 7 := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff] at h
  obtain ⟨hg,hb⟩ := h
  have hg' := of_decide_eq_true hg
  let i := (j-7) / 8
  let r := (j-7) % 8
  have he : j-7 = 8*i+r := by dsimp only [i,r]; omega
  have hi : i < 224 := by dsimp only [i]; omega
  have hr : r < 8 := by dsimp only [r]; omega
  rw [he,marker _ hi _ hr] at hb
  have hz := of_decide_eq_true hb
  exact ⟨i,by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem power_locate : ∀ i : Fin 224, locate (1 <<< (8*i.val+7)) = i.val := by decide

theorem peel (z k : Nat) (hk : z.testBit k = true)
    (hlo : ∀ j, j < k → z.testBit j ≠ true) :
    (∀ j, (z &&& (z-1)).testBit j = (decide (k < j) && z.testBit j)) ∧
    z ^^^ (z &&& (z-1)) = 2^k := by
  have hmod : z % (2^(k+1)) = 2^k := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy j k with h | rfl | h
    · simp [hlo _ h,show k ≠ j by omega]
    · simp [hk]
    · simp [show ¬ j < k+1 by omega,show k ≠ j by omega]
  have he : z = 2^(k+1) * (z / 2^(k+1)) + 2^k := by
    rw [← hmod,Nat.div_add_mod]
  have hp := Nat.two_pow_pos k
  have hlt : (2:Nat)^k < 2^(k+1) := by rw [Nat.pow_succ]; omega
  have hr : ∀ j, (z &&& (z-1)).testBit j = (decide (k < j) && z.testBit j) := by
    intro j
    rw [Nat.testBit_and,he,Nat.add_sub_assoc (show 1 ≤ (2:Nat)^k from hp),
      Nat.testBit_two_pow_mul_add _ hlt,
      Nat.testBit_two_pow_mul_add _ (show (2:Nat)^k-1 < 2^(k+1) by omega)]
    by_cases hj : j < k+1
    · rw [ite_eq_left hj,ite_eq_left hj,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
      by_cases h : k = j
      · subst j; simp
      · simp [h,show ¬ k < j by omega]
    · simp [hj,show k < j by omega]
  refine ⟨hr,Nat.eq_of_testBit_eq ?_⟩
  intro j
  rw [Nat.testBit_xor,hr,Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · simp [hlo _ h,show k ≠ j by omega]
  · simp [hk]
  · simp [h,show k ≠ j by omega]

theorem pick (gas z i : Nat) (hi : i < 224)
    (ht : z.testBit (8*i+7) = true)
    (hs : ∀ j, j ≤ 8*i+7 → z.testBit j = true →
       ∃ u, 224 ≤ u+gas ∧ j = 8*u+7) :
    i ∈ indices gas z := by
  induction gas generalizing z with
  | zero =>
    obtain ⟨u,hu,he⟩ := hs _ (Nat.le_refl _) ht
    omega
  | succ n ih =>
    have hn : z ≠ 0 := by intro e; simp [e] at ht
    have hbe : Nat.beq z 0 = false := by
      cases z with
      | zero => contradiction
      | succ z => rfl
    have hex : ∃ k, z.testBit k = true := ⟨8*i+7,ht⟩
    let k := Nat.find hex
    have hk : z.testBit k = true := Nat.find_spec hex
    have hki : k ≤ 8*i+7 := Nat.find_min' hex ht
    obtain ⟨u,hu,hku⟩ := hs k hki hk
    obtain ⟨hr,hq⟩ := peel z k hk (fun _ h => Nat.find_min hex h)
    rw [indices,hbe,Bool.cond_false]
    change i ∈ locate (z ^^^ (z &&& (z-1))) :: indices n (z &&& (z-1))
    rw [List.mem_cons]
    by_cases h : k = 8*i+7
    · left
      rw [hq,h]
      have hloc : locate (1 <<< (8*i+7)) = i := power_locate ⟨i,hi⟩
      rw [Nat.shiftLeft_eq,Nat.one_mul] at hloc
      exact hloc.symm
    · right
      apply ih
      · rw [hr,ht]
        simp [show k < 8*i+7 by omega]
      · intro j hj hv
        rw [hr,Bool.and_eq_true_iff] at hv
        have hkj := of_decide_eq_true hv.1
        obtain ⟨v,_,he⟩ := hs j hj hv.2
        exact ⟨v,by omega,he⟩

end MaskProof

theorem indices_mem (a b c d i : Nat) (hi : i < 224)
    (ha : ∀ j < 224, codeAt a j < 82) (hb : ∀ j < 224, codeAt b j < 82)
    (hc : ∀ j < 224, codeAt c j < 82) (hd : ∀ j < 224, codeAt d j < 82)
    (hab : codeAt a i ≠ codeAt b i) (hac : codeAt a i ≠ codeAt c i)
    (had : codeAt a i ≠ codeAt d i) (hbc : codeAt b i ≠ codeAt c i)
    (hbd : codeAt b i ≠ codeAt d i) (hcd : codeAt c i ≠ codeAt d i) :
    i ∈ indices 224 (compat a b c d) := by
  apply MaskProof.pick _ _ _ hi
  · simp only [compat,Nat.land_eq,Nat.shiftLeft_eq',Nat.testBit_and,Bool.and_eq_true_iff]
    exact ⟨⟨⟨MaskProof.diff_bit a b i hi ha hb hab,MaskProof.diff_bit a c i hi ha hc hac⟩,
              MaskProof.diff_bit a d i hi ha hd had,MaskProof.diff_bit b c i hi hb hc hbc⟩,
            ⟨MaskProof.diff_bit b d i hi hb hd hbd,MaskProof.diff_bit c d i hi hc hd hcd⟩,
            MaskProof.marker_self i hi⟩
  · intro j hj h
    simp only [compat,Nat.land_eq,Nat.shiftLeft_eq',Nat.testBit_and,Bool.and_eq_true_iff] at h
    obtain ⟨u,he⟩ := MaskProof.marker_only j (by omega) h.2.2
    exact ⟨u,by omega,he⟩

end KTen.Front
