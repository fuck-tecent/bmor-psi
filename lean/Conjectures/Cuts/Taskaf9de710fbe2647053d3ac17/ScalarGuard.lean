import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ReqVecs
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried13

noncomputable section

namespace ScalarGuard64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.Edges B6f45.LogShort B6f45.Center
open B6f45.AtomTuples B6f45.BinTransfer B6f45.CoarseShort B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker

noncomputable def zo64 (s k : ℕ) : ℕ :=
  if k = 1 then zw / s else (1366080 - k * origin) / s + 1

noncomputable def zp64 (s k : ℕ) : ℕ :=
  if k = 1 then zw / s else (1366014 - k * origin) / s + 1

noncomputable def L_c64 (s k c : ℕ) : ℕ :=
  (zp64 s k + c - 1) / c

noncomputable def Y2_64 (s k : ℕ) : ℕ :=
  match s, k with
  | 1, 1 => 4095  | 1, 2 => 8388607  | 1, 3 => 33554431  | 1, 4 => 10000000 | 1, 5 => 2600000  | 1, 6 => 260000 | 1, 7 => 20000
  | 2, 1 => 8191  | 2, 2 => 16777215 | 2, 3 => 67108863  | 2, 4 => 20000000 | 2, 5 => 5000000  | 2, 6 => 500000 | 2, 7 => 20000
  | 3, 1 => 16383 | 3, 2 => 33554431 | 3, 3 => 67108863  | 3, 4 => 30000000 | 3, 5 => 7500000  | 3, 6 => 650000 | 3, 7 => 20000
  | 4, 1 => 16383 | 4, 2 => 33554431 | 4, 3 => 134217727 | 4, 4 => 40000000 | 4, 5 => 10000000 | 4, 6 => 850000 | 4, 7 => 20000
  | _, _ => 134217727

noncomputable def F6_64 (s c1 c2 c3 c4 c5 c6 c7 : ℕ) (f1 : ℕ) : Bool :=
  zb f1 fun f1 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 2))) 1) fun m2 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 3))) 1) fun m3 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 4))) 1) fun m4 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 5))) 1) fun m5 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 6))) 1) fun m6 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 7))) 1) fun m7 =>
  zb (Nat.land (Nat.mul f1 f1) m2) fun f2 =>
  zb (Nat.land (Nat.mul f1 (Nat.land f2 m3)) m3) fun f3 =>
  zb (Nat.land f2 m4) fun UW =>
  zb (Nat.land (Nat.mul UW UW) m4) fun f4 =>
  zb (Nat.land f4 m5) fun Iu =>
  zb (Nat.land (Nat.mul (Nat.land f1 m5) Iu) m5) fun f5 =>
  zb (Nat.land f3 m6) fun UX =>
  zb (Nat.land (Nat.mul UX UX) m6) fun f6 =>
  zb (Nat.land (Nat.mul (Nat.land f1 m7) (Nat.land f6 m7)) m7) fun f7 =>
  Jy (zo64 s 1) c1 f1 &&
  Jy (zo64 s 2) c2 f2 &&
  Jy (zo64 s 3) c3 f3 &&
  Jy (zo64 s 4) c4 f4 &&
  Jy (zo64 s 5) c5 f5 &&
  Jy (zo64 s 6) c6 f6 &&
  Jy (zo64 s 7) c7 f7 &&
  Jy (zo64 s 4) 32767 UW &&
  Jy (zo64 s 6) 1023 UX &&
  Jy (zo64 s 5) 524287 Iu

noncomputable def zc8_64 : Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Q8 20 16 80) fun ED =>
  zb (VI 16 80 ED zcv) fun s1 =>
  F6_64 1 4095 8388607 33554431 10000000 2600000 260000 20000 s1

noncomputable def zc9_64 : Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Vn 19 32 16) fun sh19 =>
  zb (Yj 19 32 16) fun ev19 =>
  zb (Ea sh19 ev19 zcv) fun zfP =>
  zd (Q8 19 16 80) fun ED =>
  zb (VI 16 80 ED zfP) fun s2 =>
  F6_64 2 8191 16777215 67108863 20000000 5000000 500000 20000 s2

noncomputable def zda_64 : Bool :=
  zd (Q8 18 8 16) fun EE =>
  zb (Ij EE 49 (JV 49) 0) fun zs8 =>
  zd (Q8 18 16 80) fun ED =>
  zb (VI 16 80 ED zs8) fun s3 =>
  F6_64 3 16383 33554431 67108863 30000000 7500000 650000 20000 s3

noncomputable def zev_64 : Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Vn 19 32 16) fun sh19 =>
  zb (Yj 19 32 16) fun ev19 =>
  zb (Ea sh19 ev19 zcv) fun zfP =>
  zd (Vn 18 32 16) fun sh18 =>
  zb (Yj 18 32 16) fun ev18 =>
  zb (Ea sh18 ev18 zfP) fun zs9 =>
  zd (Q8 18 16 80) fun ED =>
  zb (VI 16 80 ED zs9) fun s4 =>
  F6_64 4 16383 33554431 134217727 40000000 10000000 850000 20000 s4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfT64 : {_u : PUnit // zev_64 = true} := ⟨(), by decide +kernel⟩
theorem zte64 : zev_64 = true := zfT64.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfS64 : {_u : PUnit // zd6 zfT64.val zda_64 = true} := ⟨(), by decide +kernel⟩
theorem ztd64 : zda_64 = true := (zfU zfT64.val zda_64).symm.trans zfS64.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfR64 : {_u : PUnit // zd6 zfS64.val zc9_64 = true} := ⟨(), by decide +kernel⟩
theorem ztc64 : zc9_64 = true := (zfU zfS64.val zc9_64).symm.trans zfR64.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zk0_64 : {_u : PUnit // zd6 zfR64.val zc8_64 = true} := ⟨(), by decide +kernel⟩
theorem ztb64 : zc8_64 = true := (zfU zfR64.val zc8_64).symm.trans zk0_64.property

theorem zk9_64 {d q : ℕ} (hq : B6f45.ScanData.EffMod q) (hdvd : q ∣ zh ^ 6)
    (VD : zw / scaleOf q ≤ 2 ^ d) :
    Ij (Q8 d 8 16) q (JV q) 0 =
      word (2 ^ 16) (zw / scaleOf q) (count 1 B (zc (scaleOf q)) 1 0) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ → ℕ),
      (∀ a ∈ l, a < q ∧ a.Coprime q) →
      Ij (Q8 d 8 16) q l (word (2 ^ 16) (zw / scaleOf q) acc) =
        word (2 ^ 16) (zw / scaleOf q) (fun i => acc i + (l.map (fun a => count q B (zc (scaleOf q)) 1 a i)).sum) := by
    intro l
    induction l with
    | nil => intro acc _; simp [Ij]
    | cons a t ih =>
      intro acc hmem
      have ha := hmem a (List.mem_cons_self ..)
      have hbw := IS hq ha.1 ha.2
      have hfit8 : ∀ i < 2 ^ d, (if i < zw / scaleOf q then count q B (zc (scaleOf q)) 1 a i else 0) < 2 ^ 8 := by
        intro i _; split_ifs with hi
        · exact Pf hq ha.1 hi
        · decide
      have hexp : VI 8 16 (Q8 d 8 16) (JK q a) =
          word (2 ^ 16) (zw / scaleOf q) (count q B (zc (scaleOf q)) 1 a) := by
        rw [hbw, Z9 VD, zeF d 8 16 (by decide) (by decide) _ hfit8, ← Z9 VD]
      unfold Ij
      rw [bindN_eq, Zg, hexp, Z2, ih _ (fun b hb => hmem b (List.mem_cons_of_mem a hb))]
      refine zT fun i _ => ?_
      simp [Nat.add_assoc]
  have JD : word (2 ^ 16) (zw / scaleOf q) (fun _ => 0) = 0 := by simp [word]
  have hu_mem : ∀ a ∈ JV q, a < q ∧ a.Coprime q := by
    intro a ha; unfold JV at ha
    rw [List.mem_filter, List.mem_range] at ha
    exact ⟨ha.1, Nat.eq_of_beq_eq_true ha.2⟩
  conv_lhs => rw [← JD]
  rw [hgen (JV q) (fun _ => 0) hu_mem]
  refine zT fun i _ => ?_
  rw [Nat.zero_add, ← zf6 (B6f45.Center.effMod_props hq).1 hdvd]
  have hnodup : (JV q).Nodup := (List.nodup_range).filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [List.mem_toFinset, JV, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]
  simp [Nat.Coprime, Nat.beq_eq_true_eq]

theorem zgY_64 {d L : ℕ} (h2L : 2 * L ≤ 2 ^ (d + 1)) (f : ℕ → ℕ)
    (hf : ∀ i < L, f (2 * i) + f (2 * i + 1) < 2 ^ 16)
    (hf0 : ∀ i, 2 * L ≤ i → f i = 0) :
    Ea (Vn d 32 16) (Yj d 32 16) (word (2 ^ 16) (2 * L) f) =
      word (2 ^ 16) L (fun i => f (2 * i) + f (2 * i + 1)) := by
  have zfb : L ≤ 2 ^ d := by rw [pow_succ'] at h2L; omega
  have YX : ∀ i < 2 ^ d, (if i < L then f (2 * i) else 0) < 2 ^ 16 ∧
      (if i < L then f (2 * i + 1) else 0) < 2 ^ 16 := fun i _ => by
    split_ifs with hi
    · have := hf i hi; omega
    · exact ⟨Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩
  have zb1 : word (2 ^ 16) (2 * L) f =
      word (2 ^ 32) (2 ^ d) (fun i => (if i < L then f (2 * i) else 0) + (if i < L then f (2 * i + 1) else 0) * 2 ^ 16) := by
    rw [Z9 h2L, show 2 ^ (d + 1) = 2 ^ d * 2 by rw [pow_succ], BitCore.word_pair_group]
    refine zT fun i hi => ?_
    by_cases h : i < L
    · rw [if_pos h, if_pos h, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg h, if_neg h, Nat.zero_mul, Nat.add_zero]
      split_ifs <;> first | omega | simp [hf0 _ (by omega)]
  have hpair_fit : ∀ i < 2 ^ d,
      (if i < L then f (2 * i) else 0) + (if i < L then f (2 * i + 1) else 0) * 2 ^ 16 < 2 ^ 32 := fun i hi => by
    have h1 := (YX i hi).1; have h2 := (YX i hi).2
    have hmul : ((if i < L then f (2 * i + 1) else 0) + 1) * 2 ^ 16 ≤ 2 ^ 16 * 2 ^ 16 :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have h32 : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by decide +kernel
    omega
  unfold Ea
  simp only [bindN_eq, Zg, Qy, Qv]
  rw [zb1, Kz,
    show word (2 ^ 32) (2 ^ d) (fun i => (if i < L then f (2 * i) else 0) + (if i < L then f (2 * i + 1) else 0) * 2 ^ 16) &&&
      word (2 ^ 32) (2 ^ d) (fun _ => 2 ^ 16 - 1) = word (2 ^ 32) (2 ^ d) (fun i => if i < L then f (2 * i) else 0) by
      have h := VT (w := 32) (n := 2 ^ d) (s := 0) (k := 16) (by decide) (by decide) _ hpair_fit
      simp only [Nat.shiftRight_zero] at h
      refine h.trans (zT fun i hi => ?_)
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (YX i hi).1],
    show (word (2 ^ 32) (2 ^ d) (fun i => (if i < L then f (2 * i) else 0) + (if i < L then f (2 * i + 1) else 0) * 2 ^ 16) >>> 16) &&&
      word (2 ^ 32) (2 ^ d) (fun _ => 2 ^ 16 - 1) = word (2 ^ 32) (2 ^ d) (fun i => if i < L then f (2 * i + 1) else 0) by
      have h := VT (w := 32) (n := 2 ^ d) (s := 16) (k := 16) (by decide) (by decide) _ hpair_fit
      refine h.trans (zT fun i hi => ?_)
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 16),
        Nat.div_eq_of_lt (YX i hi).1, Nat.zero_add, Nat.mod_eq_of_lt (YX i hi).2],
    Z2, zfZ, Pd d 32 16 (by decide) (by decide) _ (fun i hi => by
      split_ifs with h; exact hf i h; exact Nat.two_pow_pos 16)]
  rw [Z9 zfb]
  refine zT fun i _ => by split_ifs <;> simp

theorem zmz_64 {s c1 c2 c3 c4 c5 c6 c7 f1 : ℕ}
    (hok : F6_64 s c1 c2 c3 c4 c5 c6 c7 f1 = true) :
    ∃ m2 m3 m4 m5 m6 m7 f2 f3 UW f4 Iu f5 UX f6 f7,
      m2 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 2))) 1 ∧
      m3 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 3))) 1 ∧
      m4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 4))) 1 ∧
      m5 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 5))) 1 ∧
      m6 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 6))) 1 ∧
      m7 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 7))) 1 ∧
      f2 = Nat.land (Nat.mul f1 f1) m2 ∧
      f3 = Nat.land (Nat.mul f1 (Nat.land f2 m3)) m3 ∧
      UW = Nat.land f2 m4 ∧
      f4 = Nat.land (Nat.mul UW UW) m4 ∧
      Iu = Nat.land f4 m5 ∧
      f5 = Nat.land (Nat.mul (Nat.land f1 m5) Iu) m5 ∧
      UX = Nat.land f3 m6 ∧
      f6 = Nat.land (Nat.mul UX UX) m6 ∧
      f7 = Nat.land (Nat.mul (Nat.land f1 m7) (Nat.land f6 m7)) m7 ∧
      Jy (zo64 s 1) c1 f1 = true ∧
      Jy (zo64 s 2) c2 f2 = true ∧
      Jy (zo64 s 3) c3 f3 = true ∧
      Jy (zo64 s 4) c4 f4 = true ∧
      Jy (zo64 s 5) c5 f5 = true ∧
      Jy (zo64 s 6) c6 f6 = true ∧
      Jy (zo64 s 7) c7 f7 = true ∧
      Jy (zo64 s 4) 32767 UW = true ∧
      Jy (zo64 s 6) 1023 UX = true ∧
      Jy (zo64 s 5) 524287 Iu = true := by
  have step : ∀ {x : ℕ} {g : ℕ → Bool} {Q : Prop},
      zb x g = true → (∀ y, y = x → g y = true → Q) → Q := by
    intro x g Q h cont; rw [bindN_eq] at h; exact cont x rfl h
  unfold F6_64 at hok
  apply step hok; clear hok; intro f1' hf1 h0; subst hf1
  apply step h0; clear h0; intro m2 hm2 h1
  apply step h1; clear h1; intro m3 hm3 h2
  apply step h2; clear h2; intro m4 hm4 h3
  apply step h3; clear h3; intro m5 hm5 h4
  apply step h4; clear h4; intro m6 hm6 h5
  apply step h5; clear h5; intro m7 hm7 h6
  apply step h6; clear h6; intro f2 hf2 h7
  apply step h7; clear h7; intro f3 hf3 h8
  apply step h8; clear h8; intro UW zp5 h9
  apply step h9; clear h9; intro f4 hf4 h10
  apply step h10; clear h10; intro Iu zp7 h10b
  apply step h10b; clear h10b; intro f5 hf5 h11
  apply step h11; clear h11; intro UX zp6 h12
  apply step h12; clear h12; intro f6 hf6 h13
  apply step h13; clear h13; intro f7 hf7 h14
  simp only [Bool.and_eq_true] at h14
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc24⟩, hc36⟩, hc45⟩ := h14
  exact ⟨m2, m3, m4, m5, m6, m7, f2, f3, UW, f4, Iu, f5, UX, f6, f7,
    hm2, hm3, hm4, hm5, hm6, hm7, hf2, hf3, zp5, hf4, zp7, hf5, zp6, hf6, hf7,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc24, hc36, hc45⟩

theorem zmB_64 (B : ℕ) (bin : ℕ → ℕ) (i : ℕ) :
    count 1 B bin 1 0 i ≤ B + 1 := by
  have h1 : count 1 B bin 1 0 i ≤ Fintype.card (zf B 1) := by
    rw [Pg]
    exact (Finset.sum_le_sum (g := fun _ => 1) fun _ _ => by split_ifs <;> decide).trans (by simp)
  have h2 : Fintype.card (KM B) ≤ B + 1 := (Fintype.card_subtype_le _).trans (by simp)
  have h3 : Fintype.card (zf B 1) ≤ B + 1 := by simpa [zf] using h2
  exact h1.trans h3

theorem zdb_64 {s c1 c2 c3 c4 c5 c6 c7 : ℕ}
    (hs : 0 < s) (hs4 : s ≤ 4) (YW : s ∣ zw)
    (hc1 : c1 < 2 ^ 28) (hc2 : c2 < 2 ^ 28) (hc3 : c3 < 2 ^ 28) (hc4 : c4 < 2 ^ 28)
    (hc5 : c5 < 2 ^ 28) (hc6 : c6 < 2 ^ 28) (hc7 : c7 < 2 ^ 28)
    (hok : F6_64 s c1 c2 c3 c4 c5 c6 c7 (word (2 ^ 80) (zo64 s 1) (count 1 B (zc s) 1 0)) = true) :
    (∀ i < zo64 s 1, count 1 B (zc s) 1 0 i ≤ c1) ∧
    (∀ i < zo64 s 2, count 1 B (zc s) 2 0 i ≤ c2) ∧
    (∀ i < zo64 s 3, count 1 B (zc s) 3 0 i ≤ c3) ∧
    (∀ i < zo64 s 4, count 1 B (zc s) 4 0 i ≤ c4) ∧
    (∀ i < zo64 s 5, count 1 B (zc s) 5 0 i ≤ c5) ∧
    (∀ i < zo64 s 6, count 1 B (zc s) 6 0 i ≤ c6) ∧
    (∀ i < zo64 s 7, count 1 B (zc s) 7 0 i ≤ c7) ∧
    (∀ i < zo64 s 4, count 1 B (zc s) 2 0 i ≤ 32767) ∧
    (∀ i < zo64 s 6, count 1 B (zc s) 3 0 i ≤ 1023) ∧
    (∀ i < zo64 s 5, count 1 B (zc s) 4 0 i ≤ 524287) := by
  have zaI : 2 ^ 79 < 2 ^ 80 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zoV : 2 ^ 28 < 2 ^ 79 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hcheck_lane : ∀ L cap w f, cap < 2 ^ 28 → (∀ i < L, f i < 2 ^ 79) →
      w = word (2 ^ 80) L f → Jy L cap w = true → ∀ i < L, f i ≤ cap := by
    intro L cap w f Vs hf hw hck
    unfold Jy at hck; simp only [bindN_eq, Zh, ZP] at hck
    have hcapW : zm 80 L * cap = word (2 ^ 80) L (fun _ => cap) := by
      rw [QG 80 L (by decide), ZQ]; exact zT fun _ _ => Nat.one_mul _
    have htopW : zm 80 L <<< 79 = zm 80 L * 2 ^ 79 := by rw [Nat.shiftLeft_eq]
    rw [hw, hcapW, htopW] at hck
    exact KZ (w := 80) (by decide) hf (fun _ _ => Vs.trans zoV) hck
  have U3 : ∀ k, 1 ≤ k → k ≤ 7 → zo64 s k ≤ 1023593 := fun k hk1 hk7 => by
    unfold zo64; split_ifs
    · exact Nat.div_le_self _ _ |>.trans (by decide +kernel)
    · exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (by dsimp only [origin]; omega)
  have hconv_step : ∀ (ka kb : ℕ) (fa fb : ℕ → ℕ) (La Lb Lc ca cb : ℕ),
      Lc ≤ La → Lc ≤ Lb → ca < 2 ^ 28 → cb < 2 ^ 28 →
      (∀ i < La, fa i = count 1 B (zc s) ka 0 i) →
      (∀ i < Lb, fb i = count 1 B (zc s) kb 0 i) →
      (∀ i < La, fa i ≤ ca) → (∀ i < Lb, fb i ≤ cb) →
      Lc ≤ 1023593 →
      Nat.land (Nat.mul (word (2 ^ 80) La fa) (word (2 ^ 80) Lb fb)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 Lc)) 1) =
        word (2 ^ 80) Lc (count 1 B (zc s) (ka + kb) 0) := by
    intro ka kb fa fb La Lb Lc ca cb hLa hLb hca_lt hcb_lt hfa hfb hca hcb zxg
    have YX : ∀ k < Lc,
        (∑ i ∈ range (k + 1), (if i < La then fa i else 0) * (if k - i < Lb then fb (k - i) else 0)) < 2 ^ 80 := by
      intro k hk
      calc ∑ i ∈ range (k + 1), (if i < La then fa i else 0) * (if k - i < Lb then fb (k - i) else 0)
          ≤ ∑ _i ∈ range (k + 1), ca * cb := by
            apply Finset.sum_le_sum; intro i hi
            have hilt := Finset.mem_range.mp hi
            rw [if_pos (by omega), if_pos (by omega)]; exact Nat.mul_le_mul (hca i (by omega)) (hcb (k - i) (by omega))
        _ = (k + 1) * (ca * cb) := by simp
        _ < 2 ^ 80 := by
            have h1 : k + 1 ≤ 1023593 := by omega
            have h2 : ca * cb < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' hca_lt hcb_lt
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei fa fb YX]
    refine zT fun k hk => ?_
    rw [zbq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt := Finset.mem_range.mp hi
    rw [if_pos (by omega), if_pos (by omega), hfa i (by omega), hfb (k - i) (by omega)]
  have hconv_k2 : (∀ i < zo64 s 1, count 1 B (zc s) 1 0 i ≤ c1) →
      Nat.land (Nat.mul (word (2 ^ 80) (zo64 s 1) (count 1 B (zc s) 1 0))
                        (word (2 ^ 80) (zo64 s 1) (count 1 B (zc s) 1 0)))
               (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 2))) 1) =
        word (2 ^ 80) (zo64 s 2) (count 1 B (zc s) 2 0) := by
    intro hb1
    have zxe := U3 2 (by decide) (by decide)
    have YX : ∀ k < zo64 s 2,
        (∑ i ∈ range (k + 1), (if i < zo64 s 1 then count 1 B (zc s) 1 0 i else 0) *
                              (if k - i < zo64 s 1 then count 1 B (zc s) 1 0 (k - i) else 0)) < 2 ^ 80 := by
      intro k hk
      calc _ ≤ ∑ _i ∈ range (k + 1), c1 * c1 := by
            apply Finset.sum_le_sum; intro i _
            split_ifs with h1 h2
            · exact Nat.mul_le_mul (hb1 i h1) (hb1 (k - i) h2)
            · simp
            · simp
            · simp
        _ = (k + 1) * (c1 * c1) := by simp
        _ < 2 ^ 80 := by
            have h1 : k + 1 ≤ 1023593 := by omega
            have h2 : c1 * c1 < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' hc1 hc1
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei _ _ YX]
    refine zT fun k _ => ?_
    rw [show (2 : ℕ) = 1 + 1 from rfl, zbq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ∀ m, (if m < zo64 s 1 then count 1 B (zc s) 1 0 m else 0) = count 1 B (zc s) 1 0 m := fun m => by
      split_ifs with h
      · rfl
      · unfold zo64 at h; simp only [↓reduceIte] at h
        exact (IU hs YW (by omega)).symm
    rw [h0 i, h0 (k - i)]
  have hconv_k3 : (∀ i < zo64 s 1, count 1 B (zc s) 1 0 i ≤ c1) →
      (∀ i < zo64 s 3, count 1 B (zc s) 2 0 i ≤ c2) →
      Nat.land (Nat.mul (word (2 ^ 80) (zo64 s 1) (count 1 B (zc s) 1 0))
                        (word (2 ^ 80) (zo64 s 3) (count 1 B (zc s) 2 0)))
               (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo64 s 3))) 1) =
        word (2 ^ 80) (zo64 s 3) (count 1 B (zc s) 3 0) := by
    intro hb1 hb2
    have zxf := U3 3 (by decide) (by decide)
    have YX : ∀ k < zo64 s 3,
        (∑ i ∈ range (k + 1), (if i < zo64 s 1 then count 1 B (zc s) 1 0 i else 0) *
                              (if k - i < zo64 s 3 then count 1 B (zc s) 2 0 (k - i) else 0)) < 2 ^ 80 := by
      intro k hk
      calc _ ≤ ∑ _i ∈ range (k + 1), c1 * c2 := by
            apply Finset.sum_le_sum; intro i hi
            have hilt := Finset.mem_range.mp hi
            rw [if_pos (by omega : k - i < zo64 s 3)]
            split_ifs with h1
            · exact Nat.mul_le_mul (hb1 i h1) (hb2 (k - i) (by omega))
            · simp
        _ = (k + 1) * (c1 * c2) := by simp
        _ < 2 ^ 80 := by
            have h1 : k + 1 ≤ 1023593 := by omega
            have h2 : c1 * c2 < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' hc1 hc2
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei _ _ YX]
    refine zT fun k hk => ?_
    rw [show (3 : ℕ) = 1 + 2 from rfl, zbq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt := Finset.mem_range.mp hi
    rw [if_pos (by omega : k - i < zo64 s 3)]
    have h0 : (if i < zo64 s 1 then count 1 B (zc s) 1 0 i else 0) = count 1 B (zc s) 1 0 i := by
      split_ifs with h
      · rfl
      · unfold zo64 at h; simp only [↓reduceIte] at h
        exact (IU hs YW (by omega)).symm
    rw [h0]
  have Eu : ∀ (L1 L2 : ℕ) (f : ℕ → ℕ), L2 ≤ L1 → (∀ i < L1, f i < 2 ^ 80) →
      Nat.land (word (2 ^ 80) L1 f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 L2)) 1) = word (2 ^ 80) L2 f := by
    intro L1 L2 f hle hf
    rw [Qy, ZN, ZP, Zh, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul]
    rw [show L1 = L2 + (L1 - L2) by omega, Words.split (2 ^ 80) L2 (L1 - L2),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (QD (2 ^ 80) L2 f (Nat.two_pow_pos 80) (fun i hi => hf i (by omega)))]
  obtain ⟨m2, m3, m4, m5, m6, m7, f2, f3, UW, f4, Iu, f5, UX, f6, f7,
    hm2, hm3, hm4, hm5, hm6, hm7, hf2_d, hf3_d, hf2_4_d, hf4_d, hf4_5_d, hf5_d, hf3_6_d, hf6_d, hf7_d,
    hc1_ok, hc2_ok, hc3_ok, hc4_ok, hc5_ok, hc6_ok, hc7_ok, hc24_ok, hc36_ok, hc45_ok⟩ := zmz_64 hok
  have zfk : ∀ i < zo64 s 1, count 1 B (zc s) 1 0 i < 2 ^ 79 := fun i _ =>
    (zmB_64 B (zc s) i).trans_lt (by decide +kernel)
  have hb1 : ∀ i < zo64 s 1, count 1 B (zc s) 1 0 i ≤ c1 := hcheck_lane _ _ _ _ hc1 zfk rfl hc1_ok
  have hf2_eq : f2 = word (2 ^ 80) (zo64 s 2) (count 1 B (zc s) 2 0) := by
    rw [hf2_d, hm2]; exact hconv_k2 hb1
  have zfl : ∀ i < zo64 s 2, count 1 B (zc s) 2 0 i < 2 ^ 79 := fun i hi => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, zbq]
    have hL2 := U3 2 (by decide) (by decide)
    calc _ ≤ ∑ _j ∈ range (i + 1), c1 * c1 := by
          apply Finset.sum_le_sum; intro j _
          have h1 : ∀ m, count 1 B (zc s) 1 0 m ≤ c1 := fun m => by
            by_cases hm : m < zo64 s 1
            · exact hb1 m hm
            · unfold zo64 at hm; simp only [↓reduceIte] at hm
              rw [IU hs YW (by omega)]; exact Nat.zero_le _
          exact Nat.mul_le_mul (h1 j) (h1 (i - j))
      _ = (i + 1) * (c1 * c1) := by simp
      _ < 2 ^ 79 := by
          have h1 : i + 1 ≤ 1023593 := by omega
          have h2 : c1 * c1 < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' hc1 hc1
          exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
  have hb2 : ∀ i < zo64 s 2, count 1 B (zc s) 2 0 i ≤ c2 := hcheck_lane _ _ _ _ hc2 zfl hf2_eq hc2_ok
  have ze7 : zo64 s 3 ≤ zo64 s 2 := by unfold zo64; simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have zaJ : zo64 s 4 ≤ zo64 s 2 := by unfold zo64; simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ze8 : zo64 s 5 ≤ zo64 s 1 := by
    unfold zo64; simp only [↓reduceIte, OfNat.ofNat_ne_one]
    have : 1366080 - 5 * origin + s ≤ zw := by dsimp only [origin, zw]; omega
    rw [← Nat.add_div_right _ hs]; exact Nat.div_le_div_right this
  have zdy : zo64 s 5 ≤ zo64 s 4 := by unfold zo64; simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have zaK : zo64 s 6 ≤ zo64 s 3 := by unfold zo64; simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ze9 : zo64 s 7 ≤ zo64 s 1 := by
    unfold zo64; simp only [↓reduceIte, OfNat.ofNat_ne_one]
    have : 1366080 - 7 * origin + s ≤ zw := by dsimp only [origin, zw]; omega
    rw [← Nat.add_div_right _ hs]; exact Nat.div_le_div_right this
  have zfa : zo64 s 7 ≤ zo64 s 6 := by unfold zo64; simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ziT : ∀ i < zo64 s 2, count 1 B (zc s) 2 0 i < 2 ^ 80 := fun i hi => (zfl i hi).trans zaI
  have hf2_tr3 := Eu _ _ _ ze7 ziT
  have hf3_eq : f3 = word (2 ^ 80) (zo64 s 3) (count 1 B (zc s) 3 0) := by
    rw [hf3_d, hf2_eq, hm3, hf2_tr3]
    exact hconv_k3 hb1 (fun i hi => hb2 i (hi.trans_le ze7))
  have hconv_79 : ∀ ka kb Lc ca cb, Lc ≤ 1023593 → ca < 2 ^ 28 → cb < 2 ^ 28 →
      (∀ i < Lc, count 1 B (zc s) ka 0 i ≤ ca) →
      (∀ i < Lc, count 1 B (zc s) kb 0 i ≤ cb) → ∀ i < Lc, count 1 B (zc s) (ka + kb) 0 i < 2 ^ 79 := by
    intro ka kb Lc ca cb hLc hca_lt hcb_lt ha hb i hi
    rw [zbq]
    calc _ ≤ ∑ _j ∈ range (i + 1), ca * cb :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul (ha j (by have := Finset.mem_range.mp hj; omega)) (hb (i - j) (by omega))
      _ = (i + 1) * (ca * cb) := by simp
      _ < 2 ^ 79 := by
          have h1 : i + 1 ≤ 1023593 := by omega
          have h2 : ca * cb < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' hca_lt hcb_lt
          exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
  have zfm : ∀ i < zo64 s 3, count 1 B (zc s) 3 0 i < 2 ^ 79 :=
    hconv_79 1 2 _ c1 c2 (U3 3 (by decide) (by decide)) hc1 hc2
      (fun i hi => by by_cases h : i < zo64 s 1; exact hb1 i h; unfold zo64 at h; simp at h; rw [IU hs YW (by omega)]; exact Nat.zero_le _)
      (fun i hi => hb2 i (hi.trans_le ze7))
  have hb3 : ∀ i < zo64 s 3, count 1 B (zc s) 3 0 i ≤ c3 := hcheck_lane _ _ _ _ hc3 zfm hf3_eq hc3_ok
  have hf2_tr4 := Eu _ _ _ zaJ ziT
  have hf4_eq : f4 = word (2 ^ 80) (zo64 s 4) (count 1 B (zc s) 4 0) := by
    rw [hf4_d, hf2_4_d, hf2_eq, hm4, hf2_tr4]
    exact hconv_step 2 2 _ _ _ _ _ c2 c2 le_rfl le_rfl hc2 hc2 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => hb2 i (hi.trans_le zaJ)) (fun i hi => hb2 i (hi.trans_le zaJ)) (U3 4 (by decide) (by decide))
  have zfn : ∀ i < zo64 s 4, count 1 B (zc s) 4 0 i < 2 ^ 79 :=
    hconv_79 2 2 _ c2 c2 (U3 4 (by decide) (by decide)) hc2 hc2
      (fun i hi => hb2 i (hi.trans_le zaJ)) (fun i hi => hb2 i (hi.trans_le zaJ))
  have hb4 : ∀ i < zo64 s 4, count 1 B (zc s) 4 0 i ≤ c4 := hcheck_lane _ _ _ _ hc4 zfn hf4_eq hc4_ok
  have hf1_tr5 := Eu _ _ _ ze8 (fun i hi => (zfk i hi).trans zaI)
  have hf4_tr5 := Eu _ _ _ zdy (fun i hi => (zfn i hi).trans zaI)
  have hf5_eq : f5 = word (2 ^ 80) (zo64 s 5) (count 1 B (zc s) 5 0) := by
    rw [hf5_d, hf4_5_d, hf4_eq, hm5, hf1_tr5, hf4_tr5]
    exact hconv_step 1 4 _ _ _ _ _ c1 c4 le_rfl le_rfl hc1 hc4 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => hb1 i (hi.trans_le ze8)) (fun i hi => hb4 i (hi.trans_le zdy)) (U3 5 (by decide) (by decide))
  have zp9 : ∀ i < zo64 s 5, count 1 B (zc s) 5 0 i < 2 ^ 79 :=
    hconv_79 1 4 _ c1 c4 (U3 5 (by decide) (by decide)) hc1 hc4
      (fun i hi => hb1 i (hi.trans_le ze8)) (fun i hi => hb4 i (hi.trans_le zdy))
  have hb5 : ∀ i < zo64 s 5, count 1 B (zc s) 5 0 i ≤ c5 := hcheck_lane _ _ _ _ hc5 zp9 hf5_eq hc5_ok
  have hf3_tr6 := Eu _ _ _ zaK (fun i hi => (zfm i hi).trans zaI)
  have hf6_eq : f6 = word (2 ^ 80) (zo64 s 6) (count 1 B (zc s) 6 0) := by
    rw [hf6_d, hf3_6_d, hf3_eq, hm6, hf3_tr6]
    exact hconv_step 3 3 _ _ _ _ _ c3 c3 le_rfl le_rfl hc3 hc3 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => hb3 i (hi.trans_le zaK)) (fun i hi => hb3 i (hi.trans_le zaK)) (U3 6 (by decide) (by decide))
  have ziU : ∀ i < zo64 s 6, count 1 B (zc s) 6 0 i < 2 ^ 79 :=
    hconv_79 3 3 _ c3 c3 (U3 6 (by decide) (by decide)) hc3 hc3
      (fun i hi => hb3 i (hi.trans_le zaK)) (fun i hi => hb3 i (hi.trans_le zaK))
  have hb6 : ∀ i < zo64 s 6, count 1 B (zc s) 6 0 i ≤ c6 := hcheck_lane _ _ _ _ hc6 ziU hf6_eq hc6_ok
  have hf1_tr7 := Eu _ _ _ ze9 (fun i hi => (zfk i hi).trans zaI)
  have hf6_tr7 := Eu _ _ _ zfa (fun i hi => (ziU i hi).trans zaI)
  have hf7_eq : f7 = word (2 ^ 80) (zo64 s 7) (count 1 B (zc s) 7 0) := by
    rw [hf7_d, hf6_eq, hm7, hf1_tr7, hf6_tr7]
    exact hconv_step 1 6 _ _ _ _ _ c1 c6 le_rfl le_rfl hc1 hc6 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => hb1 i (hi.trans_le ze9)) (fun i hi => hb6 i (hi.trans_le zfa)) (U3 7 (by decide) (by decide))
  have zqa : ∀ i < zo64 s 7, count 1 B (zc s) 7 0 i < 2 ^ 79 :=
    hconv_79 1 6 _ c1 c6 (U3 7 (by decide) (by decide)) hc1 hc6
      (fun i hi => hb1 i (hi.trans_le ze9)) (fun i hi => hb6 i (hi.trans_le zfa))
  have hb7 : ∀ i < zo64 s 7, count 1 B (zc s) 7 0 i ≤ c7 := hcheck_lane _ _ _ _ hc7 zqa hf7_eq hc7_ok
  have hf2_4_eq : UW = word (2 ^ 80) (zo64 s 4) (count 1 B (zc s) 2 0) := by rw [hf2_4_d, hf2_eq, hm4, hf2_tr4]
  have hf3_6_eq : UX = word (2 ^ 80) (zo64 s 6) (count 1 B (zc s) 3 0) := by rw [hf3_6_d, hf3_eq, hm6, hf3_tr6]
  have hf4_5_eq : Iu = word (2 ^ 80) (zo64 s 5) (count 1 B (zc s) 4 0) := by rw [hf4_5_d, hf4_eq, hm5, hf4_tr5]
  have zpY : ∀ i < zo64 s 4, count 1 B (zc s) 2 0 i ≤ 32767 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi => zfl i (hi.trans_le zaJ)) hf2_4_eq hc24_ok
  have zpZ : ∀ i < zo64 s 6, count 1 B (zc s) 3 0 i ≤ 1023 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi => zfm i (hi.trans_le zaK)) hf3_6_eq hc36_ok
  have zp0 : ∀ i < zo64 s 5, count 1 B (zc s) 4 0 i ≤ 524287 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi => zfn i (hi.trans_le zdy)) hf4_5_eq hc45_ok
  exact ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, zpY, zpZ, zp0⟩

theorem UM_64 (i : ℕ) (hi : i < zo64 1 1) :
    count 1 B (zc 1) 1 0 i < 3072 := by
  have hq : B6f45.ScanData.EffMod 21 := by unfold B6f45.ScanData.EffMod; decide
  have ZM := zf6 (q := 21) (B := B) (by decide) (by decide +kernel) (zc 1) i
  rw [← ZM]
  have hcard : ((range 21).filter (·.Coprime 21)).card = 12 := by decide
  calc ∑ a ∈ (range 21).filter (·.Coprime 21), count 21 B (zc 1) 1 a i
      ≤ ∑ _a ∈ (range 21).filter (·.Coprime 21), 255 := by
        apply Finset.sum_le_sum; intro a ha
        have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hlt := Pf hq halt (by simpa [zo64, scaleOf] using hi)
        simp only [scaleOf] at hlt; omega
    _ = 12 * 255 := by rw [Finset.sum_const, hcard]; rfl
    _ < 3072 := by decide

theorem zta_64 (i : ℕ) (hi : i < zo64 3 1) :
    count 1 B (zc 3) 1 0 i < 16384 := by
  have hq : B6f45.ScanData.EffMod 49 := by unfold B6f45.ScanData.EffMod; decide
  have ZM := zf6 (q := 49) (B := B) (by decide) (by decide +kernel) (zc 3) i
  rw [← ZM]
  have hcard : ((range 49).filter (·.Coprime 49)).card = 42 := by decide
  calc ∑ a ∈ (range 49).filter (·.Coprime 49), count 49 B (zc 3) 1 a i
      ≤ ∑ _a ∈ (range 49).filter (·.Coprime 49), 255 := by
        apply Finset.sum_le_sum; intro a ha
        have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hlt := Pf hq halt (by simpa [zo64, scaleOf] using hi)
        simp only [scaleOf] at hlt; omega
    _ = 42 * 255 := by rw [Finset.sum_const, hcard]; rfl
    _ < 16384 := by decide

theorem zd5_64 {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    (∀ k, 1 ≤ k → k ≤ 7 → ∀ i < zo64 s k, count 1 B (zc s) k 0 i ≤ Y2_64 s k) ∧
    (∀ i < zo64 s 4, count 1 B (zc s) 2 0 i ≤ 32767) ∧
    (∀ i < zo64 s 6, count 1 B (zc s) 3 0 i ≤ 1023) ∧
    (∀ i < zo64 s 5, count 1 B (zc s) 4 0 i ≤ 524287) := by
  have zu : ∀ {x : ℕ} {g : ℕ → Bool} {Q : Prop},
      zb x g = true → (∀ y, y = x → g y = true → Q) → Q := by
    intro x g Q h cont; rw [bindN_eq] at h; exact cont x rfl h
  have Vo : ∀ {x : List ℕ} {g : List ℕ → Bool} {Q : Prop},
      zd x g = true → (∀ y, y = x → g y = true → Q) → Q := by
    intro x g Q h cont; rw [zbk] at h; exact cont x rfl h
  have zfq : Ij (Q8 20 8 16) 21 (JV 21) 0 =
      word (2 ^ 16) (zo64 1 1) (count 1 B (zc 1) 1 0) :=
    zk9_64 (by unfold B6f45.ScanData.EffMod; decide) (by decide +kernel) (by decide +kernel)
  have ziW : Ea (Vn 19 32 16) (Yj 19 32 16)
      (word (2 ^ 16) (zo64 1 1) (count 1 B (zc 1) 1 0)) =
      word (2 ^ 16) (zo64 2 1) (count 1 B (zc 2) 1 0) := by
    have h2L : zo64 1 1 = 2 * zo64 2 1 := by decide
    rw [h2L]
    have hf := zgY_64 (d := 19) (L := zo64 2 1) (by decide +kernel) (count 1 B (zc 1) 1 0)
      (fun j hj => by
        have h1 := UM_64 (2 * j) (by rw [h2L]; omega)
        have h2 := UM_64 (2 * j + 1) (by rw [h2L]; omega)
        omega)
      (fun j hj => IU (s := 1) (by decide) (by decide) (by simp only [zo64, zw, ↓reduceIte] at *; omega))
    exact hf.trans (zT fun j _ => (Fz (s := 1)).symm)
  have zqo : Ea (Vn 18 32 16) (Yj 18 32 16)
      (word (2 ^ 16) (zo64 2 1) (count 1 B (zc 2) 1 0)) =
      word (2 ^ 16) (zo64 4 1) (count 1 B (zc 4) 1 0) := by
    have h2L : zo64 2 1 = 2 * zo64 4 1 := by decide
    have h2L1 : zo64 1 1 = 2 * zo64 2 1 := by decide
    rw [h2L]
    have hf := zgY_64 (d := 18) (L := zo64 4 1) (by decide +kernel) (count 1 B (zc 2) 1 0)
      (fun j hj => by
        rw [show (2 : ℕ) = 2 * 1 from rfl, Fz, Fz]
        simp only [Nat.mul_one]
        have h1 := UM_64 (2 * (2 * j)) (by rw [h2L1, h2L]; omega)
        have h2 := UM_64 (2 * (2 * j) + 1) (by rw [h2L1, h2L]; omega)
        have h3 := UM_64 (2 * (2 * j + 1)) (by rw [h2L1, h2L]; omega)
        have h4 := UM_64 (2 * (2 * j + 1) + 1) (by rw [h2L1, h2L]; omega)
        omega)
      (fun j hj => IU (s := 2) (by decide) (by decide) (by simp only [zo64, zw, ↓reduceIte] at *; omega))
    exact hf.trans (zT fun j _ => (Fz (s := 2)).symm)
  have zqn : Ij (Q8 18 8 16) 49 (JV 49) 0 =
      word (2 ^ 16) (zo64 3 1) (count 1 B (zc 3) 1 0) :=
    zk9_64 (by unfold B6f45.ScanData.EffMod; decide) (by decide +kernel) (by decide +kernel)
  have hexp16 : ∀ d L f, L ≤ 2 ^ d → (∀ j < L, f j < 2 ^ 16) →
      VI 16 80 (Q8 d 16 80) (word (2 ^ 16) L f) = word (2 ^ 80) L f := by
    intro d L f hL hf
    rw [Z9 hL, zeF d 16 80 (by decide) (by decide) _ (fun j _ => by
      split_ifs with h; exact hf j h; exact Nat.two_pow_pos 16), ← Z9 hL]
  interval_cases s
  · have hok := ztb64; unfold zc8_64 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s16 hs16 hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq : s80 = word (2 ^ 80) (zo64 1 1) (count 1 B (zc 1) 1 0) := by
      rw [hs80, hms16, hs16, hms8, zfq]
      exact hexp16 20 _ _ (by decide +kernel) (fun j hj => (UM_64 j hj).trans (by decide))
    rw [hs80_eq] at hok
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b24, b36, b45⟩ := zdb_64 (s := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi => by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi], b24, b36, b45⟩
  · have hok := ztc64; unfold zc9_64 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro zxk hs1d hok
    apply Vo hok; intro sh19 hsh19 hok; apply zu hok; intro ev19 hev19 hok
    apply zu hok; intro zxl hs2d hok; apply Vo hok; intro ms16 hms16 hok
    apply zu hok; intro s80 hs80 hok
    have hs80_eq : s80 = word (2 ^ 80) (zo64 2 1) (count 1 B (zc 2) 1 0) := by
      rw [hs80, hms16, hs2d, hsh19, hev19, hs1d, hms8, zfq, ziW]
      have h2L : zo64 1 1 = 2 * zo64 2 1 := by decide
      exact hexp16 19 _ _ (by decide +kernel) (fun j hj => by
        rw [show (2 : ℕ) = 2 * 1 from rfl, Fz]
        have h1 := UM_64 (2 * j) (by rw [h2L]; omega)
        have h2 := UM_64 (2 * j + 1) (by rw [h2L]; omega)
        omega)
    rw [hs80_eq] at hok
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b24, b36, b45⟩ := zdb_64 (s := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi => by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi], b24, b36, b45⟩
  · have hok := ztd64; unfold zda_64 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s3d hs3d hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq : s80 = word (2 ^ 80) (zo64 3 1) (count 1 B (zc 3) 1 0) := by
      rw [hs80, hms16, hs3d, hms8, zqn]
      exact hexp16 18 _ _ (by decide +kernel) (fun j hj => (zta_64 j hj).trans (by decide))
    rw [hs80_eq] at hok
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b24, b36, b45⟩ := zdb_64 (s := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi => by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi], b24, b36, b45⟩
  · have hok := zte64; unfold zev_64 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s1d hs1d hok
    apply Vo hok; intro sh19 hsh19 hok; apply zu hok; intro ev19 hev19 hok
    apply zu hok; intro s2d hs2d hok; apply Vo hok; intro sh18 hsh18 hok
    apply zu hok; intro ev18 hev18 hok; apply zu hok; intro s4d hs4d hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq : s80 = word (2 ^ 80) (zo64 4 1) (count 1 B (zc 4) 1 0) := by
      rw [hs80, hms16, hs4d, hsh18, hev18, hs2d, hsh19, hev19, hs1d, hms8, zfq, ziW, zqo]
      have h2L : zo64 2 1 = 2 * zo64 4 1 := by decide
      have h2L1 : zo64 1 1 = 2 * zo64 2 1 := by decide
      exact hexp16 18 _ _ (by decide +kernel) (fun j hj => by
        rw [show (4 : ℕ) = 2 * 2 from rfl, Fz,
          show (2 : ℕ) = 2 * 1 from rfl, Fz, Fz]
        simp only [Nat.mul_one]
        have h1 := UM_64 (2 * (2 * j)) (by rw [h2L1, h2L]; omega)
        have h2 := UM_64 (2 * (2 * j) + 1) (by rw [h2L1, h2L]; omega)
        have h3 := UM_64 (2 * (2 * j + 1)) (by rw [h2L1, h2L]; omega)
        have h4 := UM_64 (2 * (2 * j + 1) + 1) (by rw [h2L1, h2L]; omega)
        omega)
    rw [hs80_eq] at hok
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b24, b36, b45⟩ := zdb_64 (s := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi => by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi], b24, b36, b45⟩

theorem FY64 {s k i : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hi : i < zo64 s k) : count 1 B (zc s) k 0 i ≤ Y2_64 s k :=
  (zd5_64 hs1 hs4).1 k hk1 hk7 i hi

theorem ztf64 {s i : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hi : i < zo64 s 4) :
    count 1 B (zc s) 2 0 i ≤ 32767 :=
  (zd5_64 hs1 hs4).2.1 i hi

theorem ztg64 {s i : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hi : i < zo64 s 6) :
    count 1 B (zc s) 3 0 i ≤ 1023 :=
  (zd5_64 hs1 hs4).2.2.1 i hi

theorem zth64 {s i : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hi : i < zo64 s 5) :
    count 1 B (zc s) 4 0 i ≤ 524287 :=
  (zd5_64 hs1 hs4).2.2.2 i hi

theorem UT64 {q s c sl k Lc a i : ℕ} {idx : zf B k → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hc1 : 1 ≤ c)
    (hb : zH s c sl idx) (hi : i < c * Lc) (hL : c * Lc + sl ≤ zo64 s k) :
    zi q B (B6f45.GridCheck.zq c idx) a i ≤ (sl + 1) * Y2_64 s k := by
  rw [B6f45.GridCheck.KA hc1]; split_ifs with Ye
  · have ht : i / c < Lc := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm])
    have hct : c * (i / c) = i := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero Ye)
    calc zi q B idx a (i / c)
        ≤ ∑ r ∈ range (sl + 1), count 1 B (zc s) k 0 (c * (i / c) + r) := B6f45.OuterKronecker.zgE hb a (i / c)
      _ ≤ ∑ _r ∈ range (sl + 1), Y2_64 s k := Finset.sum_le_sum fun r hr =>
            FY64 hs1 hs4 hk1 hk7 (by have := Finset.mem_range.mp hr; omega)
      _ = (sl + 1) * Y2_64 s k := by simp
  · exact Nat.zero_le _

end ScalarGuard64

end
