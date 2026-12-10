import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine5

open scoped BigOperators

namespace TA31D

/-! ### Part 6A: Strided `Cubic64KCtx` and `leafCubic64KRW_sound` -/

theorem shift_scaled_bounds {rl v : ℕ} {y : ℝ} (hrl : rl ≤ 18)
    (hlo : (v : ℝ) ≤ (logScale : ℝ) * y) (hhi : (logScale : ℝ) * y ≤ (v : ℝ) + 16000000) :
    ((v >>> (48 - rl) : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * y ∧
    ((2 ^ rl : ℕ) : ℝ) * y < ((v >>> (48 - rl) : ℕ) : ℝ) + 1 + 1 / 64 := by
  set sh := 48 - rl
  have hsh30 : 30 ≤ sh := by omega
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + sh = 48 by omega]; norm_num
  have h2sh_pos : (0 : ℝ) < ((2 ^ sh : ℕ) : ℝ) := by positivity
  have h2sh_ge : ((2 ^ 30 : ℕ) : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hsh30
  have hdiv_le : ((v >>> sh : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) ≤ (v : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self v (2 ^ sh)
  have hdiv_gt : (v : ℝ) < (((v >>> sh : ℕ) : ℝ) + 1) * ((2 ^ sh : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul v (2 ^ sh) (by positivity)
  rw [hls] at hlo hhi
  constructor
  · nlinarith [h2sh_pos]
  · have h16 : (16000000 : ℝ) < ((2 ^ 30 : ℕ) : ℝ) / 64 := by norm_num
    have hle1 : (16000000 : ℝ) < ((2 ^ sh : ℕ) : ℝ) / 64 :=
      lt_of_lt_of_le h16 (div_le_div_of_nonneg_right h2sh_ge (by norm_num : (0 : ℝ) ≤ 64))
    nlinarith [h2sh_pos, hle1]


structure Cubic64KCtx where
  d : ℕ
  kShift : ℕ
  L : ℕ
  s2 : ℕ
  s3 : ℕ
  rl : ℕ
  sh : ℕ
  bOff : ℕ
  q : ℕ
  ones64 : ℕ
  onesOut64 : ℕ
  mask24_64 : ℕ
  eVec64 : ℕ
  e2Vec64 : ℕ
  e3Vec64 : ℕ
  idxK64 : ℕ
  sp1to64 : List (ℕ × ℕ × ℕ)
  sp64toK : List (ℕ × ℕ × ℕ)
  maskL64 : ℕ

noncomputable def mkCubic64KCtx (d kShift s2 s3 rl bOff q : ℕ) : Cubic64KCtx :=
  let L := Nat.shiftLeft 1 d
  let K := Nat.shiftLeft 1 kShift
  let sh := Nat.sub 48 rl
  let s2p := Nat.shiftLeft 1 s2
  let s3p := Nat.shiftLeft 1 s3
  { d, kShift, L, s2, s3, rl, sh, bOff, q,
    ones64 := repK d 1 64,
    onesOut64 := repK (Nat.add d kShift) 1 64,
    mask24_64 := repK d 16777215 64,
    eVec64 := packVec2PowGo 64 (fun i => 3 * i + 1 + i % 2) d 0,
    e2Vec64 := packVec2PowGo 64 (fun i => ((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) + s2p - 1) / s2p) d 0,
    e3Vec64 := packVec2PowGo 64 (fun i => ((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) * (3 * i + 1 + i % 2)) / s3p) d 0,
    idxK64 := packVec2PowGo 64 (fun i => K * i) d 0,
    sp1to64 := mkSpreadList 1 64 d d,
    sp64toK := if Nat.beq kShift 0 then [] else mkSpreadList 64 (Nat.mul 64 K) d d,
    maskL64 := allBitsRaw (Nat.mul 64 L) }

noncomputable def forceCubic64KCtx (c : Cubic64KCtx) (k : Cubic64KCtx → ℕ) : ℕ :=
  forceNat c.ones64 fun f1 =>
  forceNat c.onesOut64 fun f1o =>
  forceNat c.mask24_64 fun f2 =>
  forceNat c.eVec64 fun f3 =>
  forceNat c.e2Vec64 fun f4 =>
  forceNat c.e3Vec64 fun f5 =>
  forceNat c.idxK64 fun f6 =>
  forceNat c.maskL64 fun f7 =>
  forceList3 c.sp1to64 fun l1 =>
  forceList3 c.sp64toK fun l2 =>
    k { c with ones64 := f1, onesOut64 := f1o, mask24_64 := f2, eVec64 := f3, e2Vec64 := f4,
               e3Vec64 := f5, idxK64 := f6, maskL64 := f7, sp1to64 := l1, sp64toK := l2 }

theorem forceCubic64KCtx_eq (c : Cubic64KCtx) (k : Cubic64KCtx → ℕ) :
    forceCubic64KCtx c k = k c := by
  unfold forceCubic64KCtx; simp only [forceNat_eq, forceList3_eq]

noncomputable def leafCubic64KRW (ctx : Cubic64KCtx) (mTab tagVec64 : ℕ) (w bits : ℕ) : ℕ :=
  if Nat.beq bits 0 then 0
  else
    let s0 := Nat.mul ctx.L w
    let p0 := Nat.mul 3 s0
    let l := (fastLogWith mTab p0).1
    let c1 := Nat.div (Nat.shiftLeft 1 48) p0
    let c2 := Nat.div (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.add 47 ctx.s2)) (Nat.mul p0 p0)) 1) (Nat.mul p0 p0)
    let c3 := Nat.div (Nat.shiftLeft 1 (Nat.add 48 ctx.s3)) (Nat.mul (Nat.mul (Nat.mul 3 p0) p0) p0)
    let o := Nat.shiftRight (laneValCubic ctx.s2 ctx.s3 l p0 1) ctx.sh
    forceNat (Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul l ctx.ones64) (Nat.mul c1 ctx.eVec64)) (Nat.mul c3 ctx.e3Vec64))
      (Nat.mul c2 ctx.e2Vec64)) (Nat.mul 4194304 ctx.ones64)) fun v64 =>
    forceNat (Nat.land (Nat.shiftRight v64 ctx.sh) ctx.mask24_64) fun b64 =>
    forceNat (Nat.sub b64 (Nat.mul o ctx.ones64)) fun d64 =>
    forceNat (Nat.sub ctx.idxK64 d64) fun M64 =>
    forceNat (Nat.mul (spreadList ctx.sp1to64 bits) 0xffffffffffffffff) fun mask64 =>
    let rShift := Nat.mul 64 (Nat.mod s0 (Nat.mul 2 ctx.q))
    forceNat (Nat.land mask64 (Nat.land (Nat.shiftRight tagVec64 rShift) ctx.maskL64)) fun X64 =>
    let Xk := if Nat.beq ctx.kShift 0 then X64 else spreadList ctx.sp64toK X64
    let Mk := if Nat.beq ctx.kShift 0 then M64 else spreadList ctx.sp64toK M64
    forceNat Xk fun Xk' =>
    forceNat Mk fun Mk' =>
    forceNat (roundsW 64 0xffffffffffffffff ctx.onesOut64 (Nat.add ctx.d ctx.kShift) 0 Xk' Mk') fun y =>
      Nat.add (Nat.shiftLeft y 32) (Nat.sub o ctx.bOff)

noncomputable def leafCubic64KRW2 (ctx : Cubic64KCtx) (mTab tv0 tv1 : ℕ) (w bits : ℕ) : List ℕ :=
  if Nat.beq bits 0 then [0, 0]
  else
    let s0 := Nat.mul ctx.L w
    let p0 := Nat.mul 3 s0
    let l := (fastLogWith mTab p0).1
    let c1 := Nat.div (Nat.shiftLeft 1 48) p0
    let c2 := Nat.div (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.add 47 ctx.s2)) (Nat.mul p0 p0)) 1) (Nat.mul p0 p0)
    let c3 := Nat.div (Nat.shiftLeft 1 (Nat.add 48 ctx.s3)) (Nat.mul (Nat.mul (Nat.mul 3 p0) p0) p0)
    let o := Nat.shiftRight (laneValCubic ctx.s2 ctx.s3 l p0 1) ctx.sh
    forceNat (Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul l ctx.ones64) (Nat.mul c1 ctx.eVec64)) (Nat.mul c3 ctx.e3Vec64))
      (Nat.mul c2 ctx.e2Vec64)) (Nat.mul 4194304 ctx.ones64)) fun v64 =>
    forceNat (Nat.land (Nat.shiftRight v64 ctx.sh) ctx.mask24_64) fun b64 =>
    forceNat (Nat.sub b64 (Nat.mul o ctx.ones64)) fun d64 =>
    forceNat (Nat.sub ctx.idxK64 d64) fun M64 =>
    forceNat (Nat.mul (spreadList ctx.sp1to64 bits) 0xffffffffffffffff) fun mask64 =>
    let rShift := Nat.mul 64 (Nat.mod s0 (Nat.mul 2 ctx.q))
    let X0 := Nat.land mask64 (Nat.land (Nat.shiftRight tv0 rShift) ctx.maskL64)
    let X1 := Nat.land mask64 (Nat.land (Nat.shiftRight tv1 rShift) ctx.maskL64)
    let Xk0 := if Nat.beq ctx.kShift 0 then X0 else spreadList ctx.sp64toK X0
    let Xk1 := if Nat.beq ctx.kShift 0 then X1 else spreadList ctx.sp64toK X1
    let Mk := if Nat.beq ctx.kShift 0 then M64 else spreadList ctx.sp64toK M64
    forceNat Xk0 fun Xk0' => forceNat Xk1 fun Xk1' => forceNat Mk fun Mk' =>
    forceList (roundsWList 64 0xffffffffffffffff ctx.onesOut64 (Nat.add ctx.d ctx.kShift) 0 [Xk0', Xk1'] Mk') fun Ys =>
      let off := Nat.sub o ctx.bOff
      Ys.map fun y => Nat.add (Nat.shiftLeft y 32) off

theorem leafCubic64KRW2_eq (ctx : Cubic64KCtx) (mTab tv0 tv1 w bits : ℕ) :
    leafCubic64KRW2 ctx mTab tv0 tv1 w bits =
      [leafCubic64KRW ctx mTab tv0 w bits, leafCubic64KRW ctx mTab tv1 w bits] := by
  unfold leafCubic64KRW2 leafCubic64KRW
  by_cases hb0 : bits = 0
  · subst hb0; simp
  · have hbf : Nat.beq bits 0 = false := by
      cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, forceList_eq, roundsWList_eq, List.map_cons, List.map_nil]

/-- Unified bin function for `buildHlo32Stride`: exact on `s < 16384`, cubic `L=256` on `[16384, 65536)`, cubic `L=1024` on `[65536, splitSlot)`. -/
def binHloStride (rl u : ℕ) : ℕ :=
  let s := (u - 1) / 3
  if s < 16384 then (fastLog u).1 >>> (48 - rl)
  else if s < 65536 then
    let w := s / 256; let i := s % 256; let p0 := 3 * 256 * w
    (laneValCubic 2 10 (fastLog p0).1 p0 (3 * i + 1 + i % 2)) >>> (48 - rl)
  else
    let w := s / 1024; let i := s % 1024; let p0 := 3 * 1024 * w
    (laneValCubic 4 16 (fastLog p0).1 p0 (3 * i + 1 + i % 2)) >>> (48 - rl)

theorem val6_slot_recover (s : ℕ) : (val6 0 s - 1) / 3 = s := by unfold val6; omega

theorem cubic_hlo_lane_props {d s2 s3 w rl : ℕ}
    (hd1 : 1 ≤ d) (hd10 : d ≤ 10) (hrl18 : rl ≤ 18)
    (hp0_lo : 49152 ≤ 3 * 2 ^ d * w) (hp0_hi : 3 * 2 ^ d * w ≤ 320000)
    (he64 : 64 * (3 * 2 ^ d) ≤ 3 * 2 ^ d * w)
    (hc2_hi : (2 ^ (47 + s2) + (3 * 2 ^ d * w) * (3 * 2 ^ d * w) - 1) / ((3 * 2 ^ d * w) * (3 * 2 ^ d * w)) ≤ 400000)
    (hc3_hi : 2 ^ (48 + s3) / (3 * (3 * 2 ^ d * w) * (3 * 2 ^ d * w) * (3 * 2 ^ d * w)) ≤ 500000)
    (he2_max : ((3 * 2 ^ d) * (3 * 2 ^ d) + 2 ^ s2 - 1) / 2 ^ s2 ≤ 700000)
    (he3_max : ((3 * 2 ^ d) * (3 * 2 ^ d) * (3 * 2 ^ d)) / 2 ^ s3 ≤ 500000)
    (hstep_lim : 2 ^ 48 * 4 / (3 * 2 ^ d * w) + 17000000 ≤ 2 ^ (48 - rl + (if d = 8 then rl - 13 else rl - 15))) :
    let L := 2 ^ d; let p0 := 3 * L * w; let l := (fastLog p0).1
    let c1 := 2 ^ 48 / p0; let c2 := (2 ^ (47 + s2) + p0 * p0 - 1) / (p0 * p0); let c3 := 2 ^ (48 + s3) / (3 * p0 * p0 * p0)
    let v := fun i => laneValCubic s2 s3 l p0 (3 * i + 1 + i % 2)
    (∀ i < L,
      let e := 3 * i + 1 + i % 2
      let e2 := (e * e + 2 ^ s2 - 1) / 2 ^ s2
      let e3 := (e * e * e) / 2 ^ s3
      c2 * e2 + 4194304 ≤ l + c1 * e + c3 * e3 ∧
      l + c1 * e + c3 * e3 < 2 ^ 54 ∧
      (v i : ℝ) ≤ (logScale : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ∧
      (logScale : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ≤ (v i : ℝ) + 16000000 ∧
      (((v i >>> (48 - rl) : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ∧
       ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) < (((v i >>> (48 - rl) : ℕ) : ℝ) + 1 + 1 / 64))) ∧
    (∀ i, i + 1 < L → v i ≤ v (i + 1) ∧
      (v (i + 1) >>> (48 - rl)) ≤ (v i >>> (48 - rl)) + 2 ^ (if d = 8 then rl - 13 else rl - 15)) := by
  intro L p0 l c1 c2 c3 v
  have hp0_eq : p0 = 3 * 2 ^ d * w := rfl
  have hL_eq' : L = 2 ^ d := rfl
  rw [← hp0_eq] at hp0_lo hp0_hi he64 hc2_hi hc3_hi hstep_lim
  rw [← hL_eq'] at he64 he2_max he3_max
  have hL_le : L ≤ 1024 := Nat.pow_le_pow_right (by decide) hd10
  have hLeven : L % 2 = 0 := by
    have : L = 2 * 2 ^ (d - 1) := by dsimp [L]; rw [← pow_succ', show d - 1 + 1 = d by omega]
    omega
  have hval_eq : ∀ i, p0 + (3 * i + 1 + i % 2) = val6 0 (L * w + i) := fun i => by
    dsimp [p0]; unfold val6
    have hm : (L * w + i) % 2 = i % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hLeven, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    rw [hm]; ring
  have hls : (logScale : ℝ) = 281474976710656 := by unfold logScale; norm_num
  have hl_lo : 2000000000000000 ≤ l := by
    have hfl := (fastLog_gap (by omega : 1 ≤ p0) (le_trans hp0_hi (by unfold upper; decide))).2
    have h215 : (32768 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast (show 32768 ≤ p0 by omega)
    have hlog := Real.log_le_log (by norm_num) h215
    have hlog32 : Real.log (32768 : ℝ) = 15 * Real.log 2 := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlt2 := Real.log_two_gt_d9
    rw [hls] at hfl
    have hR : (2000000000000000 : ℝ) ≤ (l : ℝ) := by linarith
    exact_mod_cast hR
  have hl_hi : l ≤ 4503599627370496 := by
    have hfl := (fastLog_gap (by omega : 1 ≤ p0) (le_trans hp0_hi (by unfold upper; decide))).1
    have h219 : (p0 : ℝ) ≤ (524288 : ℝ) := by exact_mod_cast (show p0 ≤ 524288 by omega)
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < p0 by omega)) h219
    have hlog52 : Real.log (524288 : ℝ) = 19 * Real.log 2 := by
      rw [show (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [hls] at hfl
    have hR : (l : ℝ) ≤ 4503599627370496 := by linarith
    exact_mod_cast hR
  have h1 : ∀ i < L,
      let e := 3 * i + 1 + i % 2
      let e2 := (e * e + 2 ^ s2 - 1) / 2 ^ s2
      let e3 := (e * e * e) / 2 ^ s3
      c2 * e2 + 4194304 ≤ l + c1 * e + c3 * e3 ∧
      l + c1 * e + c3 * e3 < 2 ^ 54 ∧
      (v i : ℝ) ≤ (logScale : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ∧
      (logScale : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ≤ (v i : ℝ) + 16000000 ∧
      (((v i >>> (48 - rl) : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) ∧
       ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 (L * w + i) : ℕ) : ℝ) < (((v i >>> (48 - rl) : ℕ) : ℝ) + 1 + 1 / 64)) := by
    intro i hi e e2 e3
    have he_le : e ≤ 3 * L := by dsimp [e]; omega
    have he_e2 : e * e ≤ (3 * L) * (3 * L) := Nat.mul_le_mul he_le he_le
    have he_e3 : e * e * e ≤ (3 * L) * (3 * L) * (3 * L) := Nat.mul_le_mul he_e2 he_le
    have he2_le : e2 ≤ 700000 := le_trans (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right he_e2 _) 1)) he2_max
    have he3_le : e3 ≤ 500000 := le_trans (Nat.div_le_div_right he_e3) he3_max
    have hc1_le : c1 ≤ 6000000000 := by dsimp [c1]; exact Nat.div_le_of_le_mul (by omega)
    have hce2 : c2 * e2 ≤ 400000 * 700000 := Nat.mul_le_mul hc2_hi he2_le
    have hce3 : c3 * e3 ≤ 500000 * 500000 := Nat.mul_le_mul hc3_hi he3_le
    have hce1 : c1 * e ≤ 6000000000 * 3072 := Nat.mul_le_mul hc1_le (by omega)
    have hlb := laneValCubic_bounds (s2 := s2) (s3 := s3) (p0 := p0) (e := e)
      (by omega) (le_trans hp0_hi (by unfold upper; decide)) (le_trans (Nat.mul_le_mul_left 64 he_le) he64) (by omega)
      (by omega) (by omega)
    rw [hval_eq i] at hlb
    have hsh := shift_scaled_bounds hrl18 hlb.1 (by linarith [hlb.2])
    have h254 : 4503599627370496 + 6000000000 * 3072 + 500000 * 500000 < 2 ^ 54 := by decide
    have hsub_ok : 400000 * 700000 + 4194304 ≤ 2000000000000000 := by decide
    exact ⟨by omega, by omega, hlb.1, hlb.2, hsh⟩
  refine ⟨h1, fun i hi => ?_⟩
  have ha := h1 i (by omega)
  have hb := h1 (i + 1) hi
  set u0 := val6 0 (L * w + i); set u1 := val6 0 (L * w + (i + 1))
  have hu_step : u0 + 2 ≤ u1 ∧ u1 ≤ u0 + 4 := by dsimp [u0, u1]; unfold val6; omega
  have hu0_pos : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast (show 0 < u0 by dsimp [u0]; unfold val6; omega)
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by exact_mod_cast (show 0 < u1 by omega)
  have hu0_ge : p0 ≤ u0 := by
    have : 3 * (L * w + i) = p0 + 3 * i := by dsimp [p0]; ring
    dsimp [u0]; unfold val6; omega
  have hu1_le : u1 ≤ 330000 := by
    have : 3 * (L * w + (i + 1)) = p0 + 3 * (i + 1) := by dsimp [p0]; ring
    dsimp [u1]; unfold val6; omega
  have hdiff_lo : (2 : ℝ) / (u1 : ℝ) ≤ Real.log (u1 : ℝ) - Real.log (u0 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hu0_pos hu1_pos)
    rw [Real.log_div hu0_pos.ne' hu1_pos.ne'] at hsub
    have h2 : (2 : ℝ) ≤ (u1 : ℝ) - (u0 : ℝ) := by
      have : ((u0 + 2 : ℕ) : ℝ) ≤ (u1 : ℝ) := by exact_mod_cast hu_step.1
      push_cast at this; linarith
    have h3 : (2 : ℝ) / (u1 : ℝ) ≤ 1 - (u0 : ℝ) / (u1 : ℝ) := by
      rw [show 1 - (u0 : ℝ) / (u1 : ℝ) = ((u1 : ℝ) - (u0 : ℝ)) / (u1 : ℝ) by field_simp [hu1_pos.ne']]
      exact div_le_div_of_nonneg_right h2 hu1_pos.le
    linarith
  have hdiff_hi : Real.log (u1 : ℝ) - Real.log (u0 : ℝ) ≤ (4 : ℝ) / (p0 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hu1_pos hu0_pos)
    rw [Real.log_div hu1_pos.ne' hu0_pos.ne'] at hsub
    have h4 : (u1 : ℝ) - (u0 : ℝ) ≤ 4 := by
      have : (u1 : ℝ) ≤ ((u0 + 4 : ℕ) : ℝ) := by exact_mod_cast hu_step.2
      push_cast at this; linarith
    have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
    have h3 : (u1 : ℝ) / (u0 : ℝ) - 1 ≤ (4 : ℝ) / (p0 : ℝ) := by
      rw [show (u1 : ℝ) / (u0 : ℝ) - 1 = ((u1 : ℝ) - (u0 : ℝ)) / (u0 : ℝ) by field_simp [hu0_pos.ne']]
      exact le_trans (div_le_div_of_nonneg_right h4 hu0_pos.le) (div_le_div_of_nonneg_left (by norm_num) hp0_pos (by exact_mod_cast hu0_ge))
    linarith
  have hmono : v i ≤ v (i + 1) := by
    have h1R : (16000000 : ℝ) < 281474976710656 * ((2 : ℝ) / (u1 : ℝ)) := by
      have : (u1 : ℝ) ≤ 330000 := by exact_mod_cast hu1_le
      rw [mul_div_assoc', lt_div_iff₀ hu1_pos]; linarith
    have hR : (v i : ℝ) ≤ (v (i + 1) : ℝ) := by
      rw [hls] at ha hb; linarith [ha.2.2.1, hb.2.2.2.1, mul_le_mul_of_nonneg_left hdiff_lo (by norm_num : (0 : ℝ) ≤ 281474976710656), h1R]
    exact_mod_cast hR
  have hstep : (v (i + 1) >>> (48 - rl)) ≤ (v i >>> (48 - rl)) + 2 ^ (if d = 8 then rl - 13 else rl - 15) := by
    set ks := if d = 8 then rl - 13 else rl - 15
    have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
    have hdiv_le : 281474976710656 * ((4 : ℝ) / (p0 : ℝ)) < ((2 ^ 48 * 4 / p0 + 1 : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hp0_pos]
      have hnt := nat_lt_succ_div_mul (2 ^ 48 * 4) p0 (by omega)
      have hntR : ((2 ^ 48 * 4 : ℕ) : ℝ) < (((2 ^ 48 * 4 / p0 + 1) * p0 : ℕ) : ℝ) := by exact_mod_cast hnt
      push_cast at hntR ⊢; norm_num at hntR ⊢; linarith
    have hgapR : (v (i + 1) : ℝ) ≤ (v i : ℝ) + ((2 ^ (48 - rl + ks) : ℕ) : ℝ) := by
      have hlimR : ((2 ^ 48 * 4 / p0 + 17000000 : ℕ) : ℝ) ≤ ((2 ^ (48 - rl + ks) : ℕ) : ℝ) := by exact_mod_cast hstep_lim
      rw [hls] at ha hb
      have hmul := mul_le_mul_of_nonneg_left hdiff_hi (by norm_num : (0 : ℝ) ≤ 281474976710656)
      dsimp only [u0, u1] at hmul; rw [mul_sub] at hmul
      push_cast at hdiv_le hlimR ⊢; linarith [ha.2.2.2.1, hb.2.2.1, hmul, hdiv_le, hlimR]
    have hgapN : v (i + 1) ≤ v i + 2 ^ (48 - rl) * 2 ^ ks := by
      rw [← pow_add]; exact_mod_cast hgapR
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpos2 : 0 < 2 ^ (48 - rl) := by positivity
    have hdm := Nat.div_add_mod (v i) (2 ^ (48 - rl))
    have hmlt := Nat.mod_lt (v i) hpos2
    have hlt : v (i + 1) < (v i / 2 ^ (48 - rl) + 2 ^ ks + 1) * 2 ^ (48 - rl) := by
      calc v (i + 1) ≤ v i + 2 ^ (48 - rl) * 2 ^ ks := hgapN
        _ = 2 ^ (48 - rl) * (v i / 2 ^ (48 - rl)) + v i % 2 ^ (48 - rl) + 2 ^ (48 - rl) * 2 ^ ks := by rw [hdm]
        _ < 2 ^ (48 - rl) * (v i / 2 ^ (48 - rl)) + 2 ^ (48 - rl) + 2 ^ (48 - rl) * 2 ^ ks := by omega
        _ = (v i / 2 ^ (48 - rl) + 2 ^ ks + 1) * 2 ^ (48 - rl) := by ring
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  exact ⟨hmono, hstep⟩

theorem tier8_props {w rl : ℕ} (hrl18 : rl ≤ 18) (hw1 : 64 ≤ w) (hw2 : w < 256) :
    let p0 := 3 * 256 * w
    49152 ≤ p0 ∧ p0 ≤ 320000 ∧ 64 * (3 * 256) ≤ p0 ∧
    (2 ^ (47 + 2) + p0 * p0 - 1) / (p0 * p0) ≤ 400000 ∧
    2 ^ (48 + 10) / (3 * p0 * p0 * p0) ≤ 500000 ∧
    ((3 * 256) * (3 * 256) + 2 ^ 2 - 1) / 2 ^ 2 ≤ 700000 ∧
    ((3 * 256) * (3 * 256) * (3 * 256)) / 2 ^ 10 ≤ 500000 ∧
    2 ^ 48 * 4 / p0 + 17000000 ≤ 2 ^ (48 - rl + (rl - 13)) := by
  intro p0
  have hlo : 49152 ≤ p0 := by dsimp [p0]; omega
  refine ⟨hlo, by dsimp [p0]; omega, by dsimp [p0]; omega, ?_, ?_, by decide, by decide, ?_⟩
  · have h1 : 49152 * 49152 ≤ p0 * p0 := Nat.mul_le_mul hlo hlo
    have hd : 0 < p0 * p0 := by dsimp [p0]; positivity
    have hadd : (2 ^ 49 + p0 * p0 - 1) / (p0 * p0) ≤ 2 ^ 49 / (p0 * p0) + 1 := by
      rw [← Nat.add_div_right _ hd]; exact Nat.div_le_div_right (by omega)
    exact le_trans hadd (le_trans (Nat.add_le_add_right (Nat.div_le_div_left h1 (by decide)) 1) (by decide))
  · have hp2 : 49152 * 49152 ≤ p0 * p0 := Nat.mul_le_mul hlo hlo
    have h1 : 3 * 49152 * 49152 * 49152 ≤ 3 * p0 * p0 * p0 := by
      calc 3 * 49152 * 49152 * 49152 = 3 * (49152 * (49152 * 49152)) := by ring
        _ ≤ 3 * (p0 * (p0 * p0)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hlo hp2)
        _ = 3 * p0 * p0 * p0 := by ring
    exact le_trans (Nat.div_le_div_left h1 (by decide)) (by decide)
  · have h1 : 2 ^ 48 * 4 / p0 ≤ 2 ^ 48 * 4 / 49152 := Nat.div_le_div_left hlo (by decide)
    have h2 : 2 ^ 35 ≤ 2 ^ (48 - rl + (rl - 13)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (Nat.add_le_add_right h1 _) (le_trans (by decide) h2)

theorem tier10_props {w rl : ℕ} (hrl18 : rl ≤ 18) (hw1 : 64 ≤ w) (hw2 : w < 103) :
    let p0 := 3 * 1024 * w
    49152 ≤ p0 ∧ p0 ≤ 320000 ∧ 64 * (3 * 1024) ≤ p0 ∧
    (2 ^ (47 + 4) + p0 * p0 - 1) / (p0 * p0) ≤ 400000 ∧
    2 ^ (48 + 16) / (3 * p0 * p0 * p0) ≤ 500000 ∧
    ((3 * 1024) * (3 * 1024) + 2 ^ 4 - 1) / 2 ^ 4 ≤ 700000 ∧
    ((3 * 1024) * (3 * 1024) * (3 * 1024)) / 2 ^ 16 ≤ 500000 ∧
    2 ^ 48 * 4 / p0 + 17000000 ≤ 2 ^ (48 - rl + (rl - 15)) := by
  intro p0
  have hlo : 196608 ≤ p0 := by dsimp [p0]; omega
  refine ⟨by omega, by dsimp [p0]; omega, by dsimp [p0]; omega, ?_, ?_, by decide, by decide, ?_⟩
  · have h1 : 196608 * 196608 ≤ p0 * p0 := Nat.mul_le_mul hlo hlo
    have hd : 0 < p0 * p0 := by dsimp [p0]; positivity
    have hadd : (2 ^ 51 + p0 * p0 - 1) / (p0 * p0) ≤ 2 ^ 51 / (p0 * p0) + 1 := by
      rw [← Nat.add_div_right _ hd]; exact Nat.div_le_div_right (by omega)
    exact le_trans hadd (le_trans (Nat.add_le_add_right (Nat.div_le_div_left h1 (by decide)) 1) (by decide))
  · have hp2 : 196608 * 196608 ≤ p0 * p0 := Nat.mul_le_mul hlo hlo
    have h1 : 3 * 196608 * 196608 * 196608 ≤ 3 * p0 * p0 * p0 := by
      calc 3 * 196608 * 196608 * 196608 = 3 * (196608 * (196608 * 196608)) := by ring
        _ ≤ 3 * (p0 * (p0 * p0)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hlo hp2)
        _ = 3 * p0 * p0 * p0 := by ring
    exact le_trans (Nat.div_le_div_left h1 (by decide)) (by decide)
  · have h1 : 2 ^ 48 * 4 / p0 ≤ 2 ^ 48 * 4 / 196608 := Nat.div_le_div_left hlo (by decide)
    have h2 : 2 ^ 33 ≤ 2 ^ (48 - rl + (rl - 15)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (Nat.add_le_add_right h1 _) (le_trans (by decide) h2)

theorem binHloStride_valid64 {rl : ℕ} (hrl18 : rl ≤ 18) :
    ValidBinFn64 (2 ^ rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) (binHloStride rl) := by
  intro u hu
  obtain ⟨hu_r, hru⟩ := Finset.mem_filter.mp hu
  obtain ⟨s, rfl⟩ := rough_is_val6 hru
  have hs_lt : s < splitSlot := by
    have := Finset.mem_range.mp hu_r; unfold val6 splitMax at this; unfold splitSlot; omega
  unfold binHloStride; rw [val6_slot_recover s]
  by_cases h16 : s < 16384
  · rw [if_pos h16]
    have hfl := fastLog_gap (by unfold val6; omega : 1 ≤ val6 0 s)
      (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hu_r)) (by unfold splitMax upper; decide))
    exact shift_scaled_bounds hrl18 hfl.1 (by linarith [hfl.2])
  · rw [if_neg h16]
    by_cases h65 : s < 65536
    · rw [if_pos h65]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tier8_props hrl18 (w := s / 256) (by omega) (by omega)
      have hpr := cubic_hlo_lane_props (d := 8) (s2 := 2) (s3 := 10) (w := s / 256) (rl := rl)
        (by decide) (by decide) hrl18 (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (by simpa using h4) (by simpa using h5) (by simpa using h6) (by simpa using h7) (by simpa using h8)
      simpa [show 256 * (s / 256) + s % 256 = s by omega] using (hpr.1 (s % 256) (Nat.mod_lt s (by decide))).2.2.2.2
    · rw [if_neg h65]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tier10_props hrl18 (w := s / 1024) (by omega) (by unfold splitSlot at hs_lt; omega)
      have hpr := cubic_hlo_lane_props (d := 10) (s2 := 4) (s3 := 16) (w := s / 1024) (rl := rl)
        (by decide) (by decide) hrl18 (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (by simpa using h4) (by simpa using h5) (by simpa using h6) (by simpa using h7) (by simpa using h8)
      simpa [show 1024 * (s / 1024) + s % 1024 = s by omega] using (hpr.1 (s % 1024) (Nat.mod_lt s (by decide))).2.2.2.2

theorem binHloStride_bounds {rl b0 nTilesLo u : ℕ} (hrl18 : rl ≤ 18)
    (hb0_le : b0 ≤ (fastLog 563).1 >>> (48 - rl))
    (hb0_hi : (fastLog splitMax).1 >>> (48 - rl) + 1 - b0 < 512 * nTilesLo)
    (hu : u ∈ Finset.range (splitMax + 1)) (hru : cutoff < u.minFac) :
    b0 ≤ binHloStride rl u ∧ binHloStride rl u < b0 + 512 * nTilesLo := by
  have hu563 := rough_ge_563 hru
  have hu_le : u ≤ splitMax := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  have hV := binHloStride_valid64 hrl18 u (Finset.mem_filter.mpr ⟨hu, hru⟩)
  have hlog_hi := logBin_hlo_bounds hrl18 hb0_le hb0_hi hu hru
  have hle_lb : binHloStride rl u ≤ logBin (2 ^ rl) u := Nat.le_floor hV.1
  constructor
  · obtain ⟨s, rfl⟩ := rough_is_val6 hru
    unfold binHloStride; rw [val6_slot_recover s]
    by_cases h16 : s < 16384
    · rw [if_pos h16]
      by_cases heq : val6 0 s = 563
      · rw [heq]; exact hb0_le
      · have h564 : 564 ≤ val6 0 s := by omega
        have hf563 := (fastLog_gap (by decide : 1 ≤ 563) (by unfold upper; decide)).1
        have hfu := (fastLog_gap (by omega : 1 ≤ val6 0 s) (le_trans hu_le (by unfold splitMax upper; decide))).2
        have hvpos : (0 : ℝ) < (val6 0 s : ℝ) := by exact_mod_cast (show 0 < val6 0 s by omega)
        have hsub := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 563) hvpos)
        rw [Real.log_div (by norm_num) hvpos.ne'] at hsub
        have hgap : (1 : ℝ) / 564 ≤ Real.log ((val6 0 s : ℕ) : ℝ) - Real.log (563 : ℝ) := by
          have h564R : (564 : ℝ) ≤ ((val6 0 s : ℕ) : ℝ) := by exact_mod_cast h564
          have h1 : (563 : ℝ) / ((val6 0 s : ℕ) : ℝ) ≤ (563 : ℝ) / 564 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h564R
          linarith
        have hls : (logScale : ℝ) = 281474976710656 := by unfold logScale; norm_num
        have h419 : (4194304 : ℝ) ≤ 281474976710656 * ((1 : ℝ) / 564) := by norm_num
        have hcmp : ((fastLog 563).1 : ℝ) ≤ ((fastLog (val6 0 s)).1 : ℝ) := by
          rw [hls] at hf563 hfu; push_cast at hf563
          linarith [hf563, hfu, mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 281474976710656), h419]
        have hcmpN : (fastLog 563).1 ≤ (fastLog (val6 0 s)).1 := by exact_mod_cast hcmp
        exact le_trans hb0_le (by rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hcmpN)
    · have hlb_ge : b0 + 2 ≤ logBin (2 ^ rl) (val6 0 s) := by
        have h49 : 49153 ≤ val6 0 s := by unfold val6; omega
        have hfl563 := (fastLog_gap (by decide : 1 ≤ 563) (by unfold upper; decide)).1
        have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
          unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
        have hlog2 : Real.log (563 : ℝ) + 4 ≤ Real.log ((val6 0 s : ℕ) : ℝ) := by
          have : (563 : ℝ) * Real.exp 4 ≤ ((val6 0 s : ℕ) : ℝ) := by
            have he4 : Real.exp 4 ≤ 55 := by
              have h1 : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              have h2 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
              rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]; linarith [show (2.72 : ℝ) ^ 4 ≤ 55 by norm_num]
            have h49R : (49153 : ℝ) ≤ ((val6 0 s : ℕ) : ℝ) := by exact_mod_cast h49
            linarith [mul_le_mul_of_nonneg_left he4 (by norm_num : (0 : ℝ) ≤ 563)]
          have hl := Real.log_le_log (by positivity) this
          rw [Real.log_mul (by norm_num) (Real.exp_pos 4).ne', Real.log_exp] at hl; linarith
        have hb0R : ((b0 : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (563 : ℝ) := by
          have h1 : ((b0 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤ ((fastLog 563).1 : ℝ) := by
            have : b0 * 2 ^ (48 - rl) ≤ (fastLog 563).1 := le_trans (Nat.mul_le_mul_right _ hb0_le)
              (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _)
            exact_mod_cast this
          have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
          rw [hls] at hfl563; push_cast at h1 h2p hfl563
          have h3 : ((b0 : ℕ) : ℝ) * (2 : ℝ) ^ (48 - rl) ≤ (2 : ℝ) ^ rl * Real.log (563 : ℝ) * (2 : ℝ) ^ (48 - rl) := by
            rw [mul_right_comm]; linarith
          exact le_of_mul_le_mul_right (by push_cast; exact h3) (by push_cast; exact h2p)
        have hR : ((b0 + 2 : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow rl 2 (by decide))
          have hmul := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ))
          rw [mul_add] at hmul; push_cast at h1 hmul hb0R ⊢; linarith
        exact Nat.le_floor hR
      have hnn : 0 ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ val6 0 s by omega)))
      have hfl_le : (logBin (2 ^ rl) (val6 0 s) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) := Nat.floor_le hnn
      have hltN : logBin (2 ^ rl) (val6 0 s) < binHloStride rl (val6 0 s) + 2 := by
        have : ((logBin (2 ^ rl) (val6 0 s) : ℕ) : ℝ) < ((binHloStride rl (val6 0 s) + 2 : ℕ) : ℝ) := by push_cast; linarith [hV.2]
        exact_mod_cast this
      unfold binHloStride at hltN; rw [val6_slot_recover s] at hltN; omega
  · exact lt_of_le_of_lt hle_lb hlog_hi.2

set_option maxHeartbeats 800000 in
theorem leafCubic64KRW_sound {d kShift s2 s3 rl bOff q w bits : ℕ} {tagFn : ℕ → ℕ}
    (hd1 : 1 ≤ d) (hd10 : d ≤ 10) (hk5 : kShift ≤ 5) (hq : 0 < q) (hrl12 : 12 ≤ rl) (hrl18 : rl ≤ 18)
    (hk_eq : kShift = if d = 8 then rl - 13 else rl - 15)
    (hp0_lo : 49152 ≤ 3 * 2 ^ d * w) (hp0_hi : 3 * 2 ^ d * w ≤ 320000)
    (he64 : 64 * (3 * 2 ^ d) ≤ 3 * 2 ^ d * w)
    (hc2_hi : (2 ^ (47 + s2) + (3 * 2 ^ d * w) * (3 * 2 ^ d * w) - 1) / ((3 * 2 ^ d * w) * (3 * 2 ^ d * w)) ≤ 400000)
    (hc3_hi : 2 ^ (48 + s3) / (3 * (3 * 2 ^ d * w) * (3 * 2 ^ d * w) * (3 * 2 ^ d * w)) ≤ 500000)
    (he2_max : ((3 * 2 ^ d) * (3 * 2 ^ d) + 2 ^ s2 - 1) / 2 ^ s2 ≤ 700000)
    (he3_max : ((3 * 2 ^ d) * (3 * 2 ^ d) * (3 * 2 ^ d)) / 2 ^ s3 ≤ 500000)
    (hstep_lim : 2 ^ 48 * 4 / (3 * 2 ^ d * w) + 17000000 ≤ 2 ^ (48 - rl + kShift))
    (hbits : bits < 2 ^ (2 ^ d))
    (hboff : bOff ≤ (laneValCubic s2 s3 (fastLog (3 * 2 ^ d * w)).1 (3 * 2 ^ d * w) 1) >>> (48 - rl))
    (htag_lt : ∀ r < q, tagFn r < 2 ^ 64)
    (hsum_lt : ∀ b < 2 ^ (d + kShift),
      (∑ i ∈ Finset.range (2 ^ d),
        if (laneValCubic s2 s3 (fastLog (3 * 2 ^ d * w)).1 (3 * 2 ^ d * w) (3 * i + 1 + i % 2)) >>> (48 - rl) =
           (laneValCubic s2 s3 (fastLog (3 * 2 ^ d * w)).1 (3 * 2 ^ d * w) 1) >>> (48 - rl) + b then
          if bits.testBit i = true then tagFn (val6 0 (2 ^ d * w + i) % q) else 0
        else 0) < 2 ^ 64) :
    let ctx := mkCubic64KCtx d kShift s2 s3 rl bOff q
    let tv := mkTagVecW 64 q (2 ^ d) tagFn
    spanValW 64 (leafCubic64KRW ctx mantissaPacked tv w bits) =
      ∑ i ∈ Finset.range (2 ^ d), if bits.testBit i = true then
        tagFn (val6 0 (2 ^ d * w + i) % q) *
          (2 ^ 64) ^ ((laneValCubic s2 s3 (fastLog (3 * 2 ^ d * w)).1 (3 * 2 ^ d * w) (3 * i + 1 + i % 2)) >>> (48 - rl) - bOff)
      else 0 := by
  intro ctx tv
  set L := 2 ^ d; set K := 2 ^ kShift; set sh := 48 - rl; set p0 := 3 * L * w; set l := (fastLog p0).1
  set c1 := 2 ^ 48 / p0; set c2 := (2 ^ (47 + s2) + p0 * p0 - 1) / (p0 * p0); set c3 := 2 ^ (48 + s3) / (3 * p0 * p0 * p0)
  unfold leafCubic64KRW
  by_cases hb0 : bits = 0
  · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
    symm; apply Finset.sum_eq_zero; intro i _; simp [Nat.zero_testBit]
  · have hbf : Nat.beq bits 0 = false := by
      cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, fastLogWith_eq]
    have hpr := cubic_hlo_lane_props hd1 hd10 hrl18 hp0_lo hp0_hi he64 hc2_hi hc3_hi he2_max he3_max (by rwa [← hk_eq])
    set fV := fun i => laneValCubic s2 s3 l p0 (3 * i + 1 + i % 2)
    set fB := fun i => fV i >>> sh
    set o := fB 0
    set fD := fun i => fB i - o
    have hfB_mono : ∀ i, i + 1 < L → fB i ≤ fB (i + 1) ∧ fB (i + 1) ≤ fB i + K := fun i hi => by
      have hp := hpr.2 i hi; rw [← hk_eq] at hp
      refine ⟨?_, hp.2⟩
      dsimp [fB]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hp.1
    have hfB_ge_o : ∀ i < L, o ≤ fB i := by
      intro i; induction i with
      | zero => intro _; exact le_rfl
      | succ i ih => intro hi; exact le_trans (ih (by omega)) (hfB_mono i hi).1
    have hfD_step : ∀ i, i + 1 < L → fD i ≤ fD (i + 1) ∧ fD (i + 1) ≤ fD i + K := fun i hi => by
      have hm := hfB_mono i hi; have h1 := hfB_ge_o i (by omega); have h2 := hfB_ge_o (i + 1) hi
      dsimp [fD]; omega
    have hfD_le_Ki : ∀ i < L, fD i ≤ K * i := by
      intro i; induction i with
      | zero => intro _; dsimp [fD, o]; omega
      | succ i ih => intro hi; have := ih (by omega); have := (hfD_step i hi).2; rw [Nat.mul_succ]; omega
    have hfV_lt54 : ∀ i < L, fV i < 2 ^ 54 := fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _) (hpr.1 i hi).2.1)
    have hfB_lt24 : ∀ i < L, fB i < 2 ^ 24 := fun i hi => by
      dsimp [fB]; rw [Nat.shiftRight_eq_div_pow]
      have h2p : 2 ^ 54 ≤ 2 ^ sh * 2 ^ 24 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (hfV_lt54 i hi) h2p)
    have hK_le : K ≤ 32 := Nat.pow_le_pow_right (by decide) hk5
    have hL_le : L ≤ 1024 := Nat.pow_le_pow_right (by decide) hd10
    have hones64 : ctx.ones64 = packW 64 L (fun _ => 1) := by dsimp [ctx, mkCubic64KCtx, L]; exact repK_eq_packW (by decide) (by decide)
    have honesOut : ctx.onesOut64 = packW 64 (K * L) (fun _ => 1) := by
      dsimp [ctx, mkCubic64KCtx, L, K]; rw [repK_eq_packW (by decide) (by decide), pow_add, Nat.mul_comm]
    have hmask24 : ctx.mask24_64 = packW 64 L (fun _ => 2 ^ 24 - 1) := by
      dsimp [ctx, mkCubic64KCtx, L]; exact repK_eq_packW (by decide) (by decide)
    have heVec : ctx.eVec64 = packW 64 L (fun i => 3 * i + 1 + i % 2) := by
      dsimp [ctx, mkCubic64KCtx, L]; rw [packVec2PowGo_eq]; simp
    have he2Vec : ctx.e2Vec64 = packW 64 L (fun i => ((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) + 2 ^ s2 - 1) / 2 ^ s2) := by
      dsimp [ctx, mkCubic64KCtx, L]; rw [packVec2PowGo_eq]; simp [Nat.shiftLeft_eq]
    have he3Vec : ctx.e3Vec64 = packW 64 L (fun i => ((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) * (3 * i + 1 + i % 2)) / 2 ^ s3) := by
      dsimp [ctx, mkCubic64KCtx, L]; rw [packVec2PowGo_eq]; simp [Nat.shiftLeft_eq]
    have hidxK : ctx.idxK64 = packW 64 L (fun i => K * i) := by
      dsimp [ctx, mkCubic64KCtx, L, K]; rw [packVec2PowGo_eq]; simp [Nat.shiftLeft_eq]
    have hv64 : (((l * ctx.ones64 + c1 * ctx.eVec64 + c3 * ctx.e3Vec64) - c2 * ctx.e2Vec64) - 4194304 * ctx.ones64) = packW 64 L fV := by
      have hm1 : l * ctx.ones64 = packW 64 L (fun _ => l) := by rw [hones64, Nat.mul_comm, packW_mul_const_lane]; simp
      have hm2 : c1 * ctx.eVec64 = packW 64 L (fun i => c1 * (3 * i + 1 + i % 2)) := by
        rw [heVec, Nat.mul_comm, packW_mul_const_lane]; unfold packW; refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (Nat.mul_comm _ _)
      have hm3 : c3 * ctx.e3Vec64 = packW 64 L (fun i => c3 * (((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) * (3 * i + 1 + i % 2)) / 2 ^ s3)) := by
        rw [he3Vec, Nat.mul_comm, packW_mul_const_lane]; unfold packW; refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (Nat.mul_comm _ _)
      have hm4 : c2 * ctx.e2Vec64 = packW 64 L (fun i => c2 * (((3 * i + 1 + i % 2) * (3 * i + 1 + i % 2) + 2 ^ s2 - 1) / 2 ^ s2)) := by
        rw [he2Vec, Nat.mul_comm, packW_mul_const_lane]; unfold packW; refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (Nat.mul_comm _ _)
      have hm5 : 4194304 * ctx.ones64 = packW 64 L (fun _ => 4194304) := by rw [hones64, Nat.mul_comm, packW_mul_const_lane]
      rw [hm1, hm2, hm3, hm4, hm5, packW_add, packW_add]
      rw [packW_sub_packW (fun i hi => le_trans (Nat.le_add_right _ _) (hpr.1 i hi).1)]
      rw [packW_sub_packW (fun i hi => Nat.le_sub_of_add_le' (hpr.1 i hi).1)]
      rfl
    have hb64 : (packW 64 L fV >>> sh &&& ctx.mask24_64) = packW 64 L fB := by
      rw [hmask24]
      have hsh_lt : ∀ i < L, fV i < 2 ^ 64 := fun i hi => (hfV_lt54 i hi).trans (by decide)
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hslot : k / 64 < L
      · have htb_pk : ∀ (g : ℕ → ℕ), (∀ i < L, g i < 2 ^ 64) →
            (packW 64 L g).testBit k = (g (k / 64)).testBit (k % 64) := fun g hg => by
          rw [← packW_get (w := 64) (L := L) hslot hg, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one, Nat.div_add_mod k 64]; simp [Nat.mod_lt k (by decide : 0 < 64)]
        rw [htb_pk _ (fun _ _ => by decide), htb_pk _ (fun i hi => (hfB_lt24 i hi).trans (by decide)), Nat.testBit_two_pow_sub_one]
        by_cases hrem : k % 64 < 24
        · simp only [decide_eq_true hrem, Bool.and_true]
          have hsh_idx : sh + k = 64 * (k / 64) + (sh + k % 64) := by have := Nat.div_add_mod k 64; omega
          have hrem_lt64 : sh + k % 64 < 64 := by dsimp [sh]; omega
          have hg := packW_get (w := 64) (L := L) hslot hsh_lt
          have hbit := congrArg (fun n => n.testBit (sh + k % 64)) hg
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hrem_lt64, Bool.and_true] at hbit
          rw [hsh_idx, hbit]; dsimp [fB]; rw [Nat.testBit_shiftRight]
        · simp only [decide_eq_false hrem, Bool.and_false]
          exact (Nat.testBit_lt_two_pow ((hfB_lt24 (k / 64) hslot).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · have hge : 64 * L ≤ k := by
          have := Nat.div_add_mod k 64; have := Nat.mul_le_mul_left 64 (show L ≤ k / 64 by omega); omega
        rw [Nat.testBit_lt_two_pow ((packW_lt (w := 64) (L := L) (fun _ _ => by decide)).trans_le (Nat.pow_le_pow_right (by decide) hge)),
          Nat.testBit_lt_two_pow ((packW_lt (w := 64) (L := L) (fun i hi => (hfB_lt24 i hi).trans (by decide))).trans_le
            (Nat.pow_le_pow_right (by decide) hge)), Bool.and_false]
    have hd64 : packW 64 L fB - o * ctx.ones64 = packW 64 L fD := by
      rw [hones64, Nat.mul_comm o, packW_mul_const_lane]; simp only [Nat.one_mul]
      exact packW_sub_packW hfB_ge_o
    have hM64 : ctx.idxK64 - packW 64 L fD = packW 64 L (fun i => K * i - fD i) := by
      rw [hidxK]; exact packW_sub_packW hfD_le_Ki
    have hmask64 : spreadList ctx.sp1to64 bits * (2 ^ 64 - 1) = packW 64 L (fun i => if bits.testBit i = true then 2 ^ 64 - 1 else 0) := by
      dsimp [ctx, mkCubic64KCtx, L]
      rw [spreadList_bits_eq (W := 64) (k := d) (by decide) bits hbits, packW_mul_const_lane]
      unfold packW; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only; by_cases h : bits.testBit i = true <;> simp [h]
    have hml : ctx.maskL64 = 2 ^ (64 * L) - 1 := by
      dsimp [ctx, mkCubic64KCtx]; rw [allBitsRaw_eq, allBits_eq]
      rw [show 64 * (1 <<< d) = 64 * L by dsimp [L]; rw [Nat.shiftLeft_eq, Nat.one_mul]]
    have hX64 : (packW 64 L (fun i => if bits.testBit i = true then 2 ^ 64 - 1 else 0) &&&
        ((tv >>> (64 * ((L * w) % (2 * q)))) &&& ctx.maskL64)) =
        packW 64 L (fun i => if bits.testBit i = true then tagFn (val6 0 (L * w + i) % q) else 0) := by
      rw [hml, mkTagVecW_lane (W := 64) (q := q) (L := L) (tagFn := tagFn) (by decide) hq htag_lt (L * w)]
      rw [packW_and_packW (fun i _ => by split_ifs <;> decide) (fun i _ => htag_lt _ (Nat.mod_lt _ hq))]
      unfold packW; refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      by_cases h : bits.testBit i = true
      · simp only [h, ite_true, Nat.and_comm (2 ^ 64 - 1), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (htag_lt _ (Nat.mod_lt _ hq))]
      · simp [h]
    set fX := fun i => if bits.testBit i = true then tagFn (val6 0 (L * w + i) % q) else 0
    set fM := fun i => K * i - fD i
    set xS : ℕ → ℕ := fun j => if j % K = 0 then fX (j / K) else 0
    set aS : ℕ → ℕ := fun j => if j % K = 0 then fM (j / K) else 0
    have hKpos : 0 < K := by positivity
    have hspread : ∀ (g : ℕ → ℕ), (∀ i < L, g i < 2 ^ 64) →
        (if Nat.beq kShift 0 = true then packW 64 L g else spreadList ctx.sp64toK (packW 64 L g)) =
          packW 64 (K * L) (fun j => if j % K = 0 then g (j / K) else 0) := by
      intro g hg
      by_cases hk0 : kShift = 0
      · subst hk0; simp [K, Nat.mod_one, Nat.div_one]
      · have hkf : Nat.beq kShift 0 = false := by cases h : Nat.beq kShift 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hk0
        simp only [hkf, Bool.false_eq_true, ite_false]
        have hsp_eq : ctx.sp64toK = mkSpreadList 64 (64 * K) d d := by
          dsimp [ctx, mkCubic64KCtx, K]; simp only [hkf, Bool.false_eq_true, ite_false]
          rw [show (1 <<< kShift) = 2 ^ kShift from by rw [Nat.shiftLeft_eq, Nat.one_mul]]
        rw [hsp_eq]
        have hsp := spreadList_eq (w := 64) (S := 64 * K) (D := d) (f := g) (by decide) (Nat.mul_le_mul_left 64 hKpos) hg
        rw [hsp]; unfold packW
        have hsum_eq : ∑ j ∈ Finset.range (K * L), (if j % K = 0 then g (j / K) else 0) * (2 ^ 64) ^ j =
            ∑ i ∈ Finset.range L, g i * (2 ^ (64 * K)) ^ i := by
          simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
          have hbij : (Finset.range (K * L)).filter (fun j => j % K = 0) = (Finset.range L).image (fun i => K * i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨hj, hmod⟩; refine ⟨j / K, Nat.div_lt_of_lt_mul hj, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left hi hKpos, Nat.mul_mod_right K i⟩
          rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hKpos h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.mul_div_right i hKpos, ← pow_mul, ← pow_mul]; congr 1; congr 1; ring
        exact hsum_eq.symm
    have hmoves : MovesWSparse aS K (K * L) := by
      refine ⟨fun j hj hjk => ?_, fun j1 j2 h12 hj2 hj1k hj2k => ?_, fun j _ hjk => by simp [aS, hjk]⟩
      · simp only [aS, hjk, ite_true, fM]
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjk)]; exact Nat.sub_le _ _
      · simp only [aS, hj1k, hj2k, ite_true, fM]
        set i1 := j1 / K; set i2 := j2 / K
        have hj1_eq : K * i1 = j1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj1k)
        have hj2_eq : K * i2 = j2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj2k)
        have hi12 : i1 ≤ i2 := Nat.div_le_div_right h12
        have hi2_lt : i2 < L := Nat.div_lt_of_lt_mul hj2
        have hd_mono : fD i1 ≤ fD i2 ∧ fD i2 - fD i1 ≤ K * (i2 - i1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi12
          rw [hm]; rw [hm] at hi2_lt; clear hm
          induction m with
          | zero => simp
          | succ m ih =>
            obtain ⟨h1a, h1b⟩ := ih (by omega)
            obtain ⟨h2a, h2b⟩ := hfD_step (i1 + m) (by omega)
            rw [← Nat.add_assoc i1 m 1, show i1 + m + 1 - i1 = (i1 + m - i1) + 1 by omega, Nat.mul_succ]; omega
        have hle1 := hfD_le_Ki i1 (by omega); have hle2 := hfD_le_Ki i2 hi2_lt
        rw [hj1_eq, hj2_eq]; rw [hj1_eq] at hle1; rw [hj2_eq] at hle2
        have hKdiff : K * (i2 - i1) = j2 - j1 := by rw [Nat.mul_sub_left_distrib, hj1_eq, hj2_eq]
        rw [hKdiff] at hd_mono; omega
    have hsum_sp : ∀ b < K * L, (∑ j ∈ Finset.range (K * L), if j % K = 0 ∧ j - aS j = b then xS j else 0) < 2 ^ 64 := by
      intro b hb
      have hKL : K * L = 2 ^ (d + kShift) := by dsimp [K, L]; rw [pow_add, Nat.mul_comm]
      have hsub : (∑ j ∈ Finset.range (K * L), if j % K = 0 ∧ j - aS j = b then xS j else 0) =
          ∑ i ∈ Finset.range L, if fB i = o + b then fX i else 0 := by
        rw [← Finset.sum_filter]
        have hbij : (Finset.range (K * L)).filter (fun j => j % K = 0 ∧ j - aS j = b) =
            ((Finset.range L).filter (fun i => fB i = o + b)).image (fun i => K * i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hj, hjk, hsub_eq⟩
            have hi : j / K < L := Nat.div_lt_of_lt_mul hj
            have hjeq : K * (j / K) = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjk)
            have ha_eq : aS j = j - fD (j / K) := by
              show (if j % K = 0 then K * (j / K) - fD (j / K) else 0) = j - fD (j / K)
              rw [if_pos hjk, hjeq]
            have hd_le : fD (j / K) ≤ j := (hfD_le_Ki (j / K) hi).trans_eq hjeq
            have hsub_fd : j - aS j = fD (j / K) := by rw [ha_eq]; exact Nat.sub_sub_self hd_le
            have hge := hfB_ge_o (j / K) hi
            refine ⟨j / K, ⟨hi, by rw [hsub_fd] at hsub_eq; dsimp [fD] at hsub_eq; omega⟩, hjeq⟩
          · rintro ⟨i, ⟨hi, hdb⟩, rfl⟩
            have hmod : (K * i) % K = 0 := Nat.mul_mod_right K i
            have ha_eq : aS (K * i) = K * i - fD i := by simp [aS, hmod, fM, Nat.mul_div_right i hKpos]
            have hd_le : fD i ≤ K * i := hfD_le_Ki i hi
            have hsub_fd : K * i - aS (K * i) = fD i := by rw [ha_eq, Nat.sub_sub_self hd_le]
            exact ⟨Nat.mul_lt_mul_of_pos_left hi hKpos, hmod, by rw [hsub_fd]; dsimp [fD]; omega⟩
        rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hKpos h), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [xS, Nat.mul_mod_right, Nat.mul_div_right i hKpos]
      rw [hsub]; exact hsum_lt b (by rwa [← hKL])
    have hrw := roundsW_val_sparse (W := 64) (k := d + kShift) (K := K) (x := xS) (a := aS) (n := K * L)
      (by omega) (by dsimp [K, L]; rw [pow_add, Nat.mul_comm]) hmoves (fun j _ hjk => by simp [xS, hjk]) hsum_sp
    have hrw_eq : (∑ j ∈ Finset.range (K * L), if j % K = 0 then xS j * (2 ^ 64) ^ (j - aS j) else 0) =
        ∑ i ∈ Finset.range L, fX i * (2 ^ 64) ^ fD i := by
      rw [← Finset.sum_filter]
      have hbij : (Finset.range (K * L)).filter (fun j => j % K = 0) = (Finset.range L).image (fun i => K * i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hj, hjk⟩; exact ⟨j / K, Nat.div_lt_of_lt_mul hj, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hjk)⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left hi hKpos, Nat.mul_mod_right K i⟩
      rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hKpos h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hmod : (K * i) % K = 0 := Nat.mul_mod_right K i
      have ha_eq : aS (K * i) = K * i - fD i := by simp [aS, hmod, fM, Nat.mul_div_right i hKpos]
      have hd_le : fD i ≤ K * i := hfD_le_Ki i hi'
      simp only [xS, hmod, ite_true, Nat.mul_div_right i hKpos, ha_eq, Nat.sub_sub_self hd_le]
    have hX_lt64 : ∀ i < L, fX i < 2 ^ 64 := fun i _ => by dsimp [fX]; split_ifs; exact htag_lt _ (Nat.mod_lt _ hq); positivity
    have hM_lt64 : ∀ i < L, fM i < 2 ^ 64 := fun i hi => by
      calc K * i - fD i ≤ K * i := Nat.sub_le _ _
        _ ≤ 32 * 1024 := Nat.mul_le_mul hK_le (by omega)
        _ < 2 ^ 64 := by decide
    have hL_eq : ctx.L = L := by dsimp [ctx, mkCubic64KCtx, L]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsh_eq : ctx.sh = sh := rfl
    have hctx_d : ctx.d = d := rfl; have hctx_ks : ctx.kShift = kShift := rfl
    have hctx_s2 : ctx.s2 = s2 := rfl; have hctx_s3 : ctx.s3 = s3 := rfl
    have hctx_q : ctx.q = q := rfl; have hctx_bOff : ctx.bOff = bOff := rfl
    have h48 : Nat.shiftLeft 1 48 = 2 ^ 48 := by decide
    have h47s2 : Nat.shiftLeft 1 (Nat.add 47 s2) = 2 ^ (47 + s2) := by change 1 <<< (47 + s2) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h48s3 : Nat.shiftLeft 1 (Nat.add 48 s3) = 2 ^ (48 + s3) := by change 1 <<< (48 + s3) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hL_eq, hsh_eq, hctx_d, hctx_ks, hctx_s2, hctx_s3, hctx_q, hctx_bOff, h48, h47s2, h48s3]
    have hmul3 : Nat.mul 3 (Nat.mul L w) = p0 := by dsimp [p0]; change 3 * (L * w) = _; ring
    rw [hmul3]
    have hc1_eq : Nat.div (2 ^ 48) p0 = c1 := rfl
    have hc2_eq : Nat.div (Nat.sub (Nat.add (2 ^ (47 + s2)) (Nat.mul p0 p0)) 1) (Nat.mul p0 p0) = c2 := rfl
    have hc3_eq : Nat.div (2 ^ (48 + s3)) (Nat.mul (Nat.mul (Nat.mul 3 p0) p0) p0) = c3 := rfl
    have ho_eq : Nat.shiftRight (laneValCubic s2 s3 l p0 1) sh = o := rfl
    have hv64' : Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul l ctx.ones64) (Nat.mul c1 ctx.eVec64)) (Nat.mul c3 ctx.e3Vec64))
      (Nat.mul c2 ctx.e2Vec64)) (Nat.mul 4194304 ctx.ones64) = packW 64 L fV := hv64
    have hb64' : Nat.land (Nat.shiftRight (packW 64 L fV) sh) ctx.mask24_64 = packW 64 L fB := hb64
    have hd64' : Nat.sub (packW 64 L fB) (Nat.mul o ctx.ones64) = packW 64 L fD := hd64
    have hM64' : Nat.sub ctx.idxK64 (packW 64 L fD) = packW 64 L fM := hM64
    have hmask64' : Nat.mul (spreadList ctx.sp1to64 bits) 0xffffffffffffffff = packW 64 L (fun i => if bits.testBit i = true then 2 ^ 64 - 1 else 0) := hmask64
    have hX64' : Nat.land (packW 64 L (fun i => if bits.testBit i = true then 2 ^ 64 - 1 else 0))
        (Nat.land (Nat.shiftRight tv (Nat.mul 64 (Nat.mod (Nat.mul L w) (Nat.mul 2 q)))) ctx.maskL64) = packW 64 L fX := hX64
    rw [hc1_eq, hc2_eq, hc3_eq, ho_eq, hv64', hb64', hd64', hM64', hmask64', hX64']
    rw [hspread fX hX_lt64, hspread fM hM_lt64, honesOut]
    have hff : (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 := by decide
    have hadd_dk : Nat.add d kShift = d + kShift := rfl
    rw [hff, hadd_dk, hrw, hrw_eq]
    have hoff_lt : o - bOff < 4294967296 := by have := hfB_lt24 0 (by positivity); omega
    change spanValW 64 (((∑ i ∈ Finset.range L, fX i * (2 ^ 64) ^ fD i) <<< 32) + (o - bOff)) = _
    rw [spanValW_mk 64 _ (o - bOff) hoff_lt, Nat.shiftLeft_eq, pow_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    dsimp [fX]; by_cases hti : bits.testBit i = true
    · simp only [hti, ite_true, Nat.mul_assoc, ← pow_add]
      congr 2; have hge := hfB_ge_o i hi'; dsimp [fD, fB, fV, o] at hge hboff ⊢; omega
    · simp [hti]



/-! ### Part 6B: `sum_ico_to_packW_grp` and `buildHlo32StrideGrp` -/

def grpKIdxLt128 (G : GrpDesc) : Bool :=
  natEvery (fun j => Nat.blt (grpKIdx G j) 128) G.phi 0

theorem grpKIdxLt128_spec {G : GrpDesc} (h : grpKIdxLt128 G = true) :
    ∀ j < G.phi, grpKIdx G j < 128 := fun j hj => by
  have h1 := natEvery_cover _ G.phi 0 h j (Nat.zero_le _) (by omega)
  exact Nat.blt_eq.mp h1

theorem grpIsCanon_false_of_ge128 {G : GrpDesc} (hG : GrpOK G)
    (hk128 : ∀ j < G.phi, grpKIdx G j < 128) {k : ℕ} (hk : 128 ≤ k) :
    grpIsCanon G k = false := by
  cases hc : grpIsCanon G k with
  | false => rfl
  | true =>
    have he := (grpKIdx_grpJOfK hG hc).1
    have hj := (grpKIdx_grpJOfK hG hc).2
    have hlt := hk128 _ hj
    omega

theorem sum_ico_to_packW_grp {a b bOff nBins W wLane kOff m : ℕ} {G : GrpDesc} {binFn tagFn : ℕ → ℕ}
    (htag : ∀ s ∈ Finset.Ico a b, cutoff < (val6 0 s).minFac →
      tagFn (val6 0 s % G.q) = ∑ k ∈ Finset.range m,
        if grpIsCanon G (kOff + k) = true ∧ val6 0 s % G.q = grpRes G (grpJOfK G (kOff + k)) then (2 ^ wLane) ^ k else 0)
    (hbd : ∀ s ∈ Finset.Ico a b, cutoff < (val6 0 s).minFac → bOff ≤ binFn (val6 0 s) ∧ binFn (val6 0 s) - bOff < nBins) :
    (∑ s ∈ (Finset.Ico a b).filter (fun s => cutoff < (val6 0 s).minFac),
      tagFn (val6 0 s % G.q) * (2 ^ W) ^ (binFn (val6 0 s) - bOff)) =
    packW W nBins (fun t => packW wLane m (fun k =>
      liftGrp G (aBinCountRangeGrp a b bOff G binFn) t (kOff + k))) := by
  symm; unfold packW
  have hrhs : ∀ t, (∑ k ∈ Finset.range m, liftGrp G (aBinCountRangeGrp a b bOff G binFn) t (kOff + k) * (2 ^ wLane) ^ k) =
      ∑ s ∈ (Finset.Ico a b).filter (fun s => cutoff < (val6 0 s).minFac ∧ binFn (val6 0 s) = bOff + t),
        ∑ k ∈ Finset.range m,
          if grpIsCanon G (kOff + k) = true ∧ val6 0 s % G.q = grpRes G (grpJOfK G (kOff + k)) then (2 ^ wLane) ^ k else 0 := fun t => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 1
    unfold liftGrp
    by_cases hc : grpIsCanon G (kOff + k) = true
    · simp only [hc, ite_true, true_and]; unfold aBinCountRangeGrp; congr 1; ext s; simp [and_assoc]
    · simp [hc]
  have h1 : (∑ t ∈ Finset.range nBins,
      (∑ k ∈ Finset.range m, liftGrp G (aBinCountRangeGrp a b bOff G binFn) t (kOff + k) * (2 ^ wLane) ^ k) * (2 ^ W) ^ t) =
      ∑ t ∈ Finset.range nBins,
        ∑ s ∈ (Finset.Ico a b).filter (fun s => cutoff < (val6 0 s).minFac ∧ binFn (val6 0 s) = bOff + t),
          tagFn (val6 0 s % G.q) * (2 ^ W) ^ (binFn (val6 0 s) - bOff) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hrhs t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hsi, hru, hbk⟩ := Finset.mem_filter.mp hs
    rw [htag s hsi hru, hbk, Nat.add_sub_cancel_left]
  rw [h1, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨t, _, hsi, hru, _⟩; exact ⟨hsi, hru⟩
    · rintro ⟨hsi, hru⟩; obtain ⟨hge, hlt⟩ := hbd s hsi hru
      exact ⟨binFn (val6 0 s) - bOff, hlt, hsi, hru, by omega⟩
  · intro t1 _ t2 _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro s h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2; omega

theorem packW_packW_eq {w n m : ℕ} {f : ℕ → ℕ → ℕ} :
    packW (w * m) n (fun t => packW w m (f t)) = packW w (n * m) (fun i => f (i / m) (i % m)) := by
  by_cases hm : m = 0
  · subst hm; simp [packW]
  · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    unfold packW
    have hlhs : (∑ t ∈ Finset.range n, (∑ k ∈ Finset.range m, f t k * (2 ^ w) ^ k) * (2 ^ (w * m)) ^ t) =
        ∑ p ∈ Finset.range n ×ˢ Finset.range m, f p.1 p.2 * (2 ^ w) ^ (p.1 * m + p.2) := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.mul_assoc]; congr 1
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
    rw [hlhs]
    refine Finset.sum_bij (fun p _ => p.1 * m + p.2) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have h1' := Finset.mem_range.mp h1; have h2' := Finset.mem_range.mp h2
      rw [Finset.mem_range]; nlinarith
    · intro p1 hp1 p2 hp2 heq
      have h1b := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
      have h2b := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
      have hdiv : p1.1 = p2.1 := by
        have e1 := Nat.mul_add_div hm0 p1.1 p1.2; rw [Nat.div_eq_of_lt h1b, Nat.add_zero] at e1
        have e2 := Nat.mul_add_div hm0 p2.1 p2.2; rw [Nat.div_eq_of_lt h2b, Nat.add_zero] at e2
        rw [Nat.mul_comm p1.1 m, Nat.mul_comm p2.1 m] at heq
        rw [← e1, ← e2, heq]
      have hmod : p1.2 = p2.2 := by rw [hdiv] at heq; omega
      exact Prod.ext hdiv hmod
    · intro i hi
      refine ⟨(i / m, i % m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Finset.mem_range.mp hi)),
        Finset.mem_range.mpr (Nat.mod_lt i hm0)⟩, ?_⟩
      dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod i m
    · intro p hp
      have h2b := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hd : (p.1 * m + p.2) / m = p.1 := by rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt h2b, Nat.add_zero]
      have hmo : (p.1 * m + p.2) % m = p.2 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2b]
      dsimp only; rw [hd, hmo]

noncomputable def expFastTile (sp1 sp2 : List (ℕ × ℕ × ℕ)) (tile64 : ℕ) : ℕ :=
  if Nat.beq tile64 0 then 0
  else forceNat (spreadList sp1 tile64) fun t32 => spreadList sp2 t32

noncomputable def expFastRange (S : ℕ) (sp1 sp2 : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, x => expFastTile sp1 sp2 (Nat.land x (allBitsRaw 32768))
  | n + 2, fuel, x =>
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if Nat.beq x 0 then 0
      else
        let m := Nat.div (n + 2) 2
        let r := Nat.sub (n + 2) m
        let shIn := Nat.mul 32768 m
        forceNat (Nat.land x (allBitsRaw shIn)) fun xL =>
        forceNat (Nat.shiftRight x shIn) fun xR =>
        forceNat (expFastRange S sp1 sp2 m fuel' xL) fun yL =>
        forceNat (expFastRange S sp1 sp2 r fuel' xR) fun yR =>
          Nat.add yL (Nat.shiftLeft yR (Nat.mul S (Nat.mul 512 m)))

theorem expFastTile_eq {S : ℕ} {f : ℕ → ℕ → ℕ} (hS : 2048 ≤ S)
    (hf : ∀ t < 512, ∀ k < 64, f t k < 2) :
    expFastTile (mkSpreadList 1 32 15 15) (mkSpreadList 2048 S 9 9)
      (packW 64 512 (fun t => packW 1 64 (f t))) =
      packW S 512 (fun t => packW 32 64 (f t)) := by
  unfold expFastTile
  by_cases hz : packW 64 512 (fun t => packW 1 64 (f t)) = 0
  · simp only [hz, show Nat.beq 0 0 = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
    have ht' := Finset.mem_range.mp ht
    have hbin0 : packW 1 64 (f t) = 0 := by
      have hg := packW_get (w := 64) (L := 512) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf k hk))
      rw [hz] at hg; simpa using hg.symm
    have hin0 : packW 32 64 (f t) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro k hk
      have hgk := packW_get (w := 1) (L := 64) (Finset.mem_range.mp hk) (hf t ht')
      rw [hbin0] at hgk; have : f t k = 0 := by simpa using hgk.symm
      simp [this]
    change packW 32 64 (f t) * _ = 0; simp [hin0]
  · have hbf : Nat.beq (packW 64 512 (fun t => packW 1 64 (f t))) 0 = false := by
      cases h : Nat.beq (packW 64 512 (fun t => packW 1 64 (f t))) 0 with
      | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    rw [hbf]; simp only [Bool.false_eq_true, ite_false, forceNat_eq]
    have h1 : packW 64 512 (fun t => packW 1 64 (f t)) = packW 1 (2 ^ 15) (fun i => f (i / 64) (i % 64)) := by
      simpa [show (1 : ℕ) * 64 = 64 by decide, show (512 : ℕ) * 64 = 2 ^ 15 by decide] using
        (packW_packW_eq (w := 1) (n := 512) (m := 64) (f := f))
    rw [h1, spreadList_eq (by decide : 0 < 1) (by decide : 1 ≤ 32)
      (fun i hi => hf (i / 64) (by omega) (i % 64) (Nat.mod_lt i (by decide)))]
    have h2 : packW 32 (2 ^ 15) (fun i => f (i / 64) (i % 64)) = packW 2048 512 (fun t => packW 32 64 (f t)) := by
      simpa [show (32 : ℕ) * 64 = 2048 by decide, show (512 : ℕ) * 64 = 2 ^ 15 by decide] using
        (packW_packW_eq (w := 32) (n := 512) (m := 64) (f := f)).symm
    rw [h2]
    exact spreadList_eq (by decide : 0 < 2048) hS (fun t ht =>
      packW_lt (w := 32) (L := 64) (fun k hk => (hf t ht k hk).trans (by decide)))

theorem expFastRange_eq {S : ℕ} (hS : 2048 ≤ S) :
    ∀ fuel n (f : ℕ → ℕ → ℕ), n ≤ 2 ^ fuel → (∀ t < 512 * n, ∀ k < 64, f t k < 2) →
      expFastRange S (mkSpreadList 1 32 15 15) (mkSpreadList 2048 S 9 9) n fuel
        (packW 64 (512 * n) (fun t => packW 1 64 (f t))) =
      packW S (512 * n) (fun t => packW 32 64 (f t)) := by
  intro fuel; induction fuel with
  | zero =>
    intro n f hn hf
    match n with
    | 0 => simp [expFastRange, packW]
    | 1 =>
      simp only [expFastRange, Nat.mul_one, allBitsRaw_eq]
      have hlt : packW 64 512 (fun t => packW 1 64 (f t)) < 2 ^ 32768 :=
        packW_lt (w := 64) (L := 512) (fun t ht => packW_lt (w := 1) (L := 64) (hf t ht))
      rw [show (Nat.land (packW 64 512 fun t => packW 1 64 (f t)) (allBits 32768)) =
          packW 64 512 (fun t => packW 1 64 (f t)) by
        change (_ &&& allBits 32768) = _; rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]]
      exact expFastTile_eq hS hf
    | n + 2 => omega
  | succ fuel ih =>
    intro n f hn hf
    match n with
    | 0 => simp [expFastRange, packW]
    | 1 =>
      simp only [expFastRange, Nat.mul_one, allBitsRaw_eq]
      have hlt : packW 64 512 (fun t => packW 1 64 (f t)) < 2 ^ 32768 :=
        packW_lt (w := 64) (L := 512) (fun t ht => packW_lt (w := 1) (L := 64) (hf t ht))
      rw [show (Nat.land (packW 64 512 fun t => packW 1 64 (f t)) (allBits 32768)) =
          packW 64 512 (fun t => packW 1 64 (f t)) by
        change (_ &&& allBits 32768) = _; rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]]
      exact expFastTile_eq hS hf
    | n + 2 =>
      unfold expFastRange; dsimp only
      by_cases hz : packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t)) = 0
      · simp only [hz, show Nat.beq 0 0 = true from rfl, ite_true]
        symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hbin0 : packW 1 64 (f t) = 0 := by
          have hg := packW_get (w := 64) (L := 512 * (n + 2)) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf k hk))
          rw [hz] at hg; simpa using hg.symm
        have hin0 : packW 32 64 (f t) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro k hk
          have hgk := packW_get (w := 1) (L := 64) (Finset.mem_range.mp hk) (hf t ht')
          rw [hbin0] at hgk; have : f t k = 0 := by simpa using hgk.symm
          simp [this]
        change packW 32 64 (f t) * _ = 0; simp [hin0]
      · have hbf : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) 0 = false := by
          cases h : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        rw [hbf]; simp only [Bool.false_eq_true, ite_false, forceNat_eq, allBitsRaw_eq]
        set m := (n + 2) / 2; set r := (n + 2) - m
        have hmr : m + r = n + 2 := by dsimp [m, r]; omega
        have h2f : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
        have hm_le : m ≤ 2 ^ fuel := by dsimp [m]; omega
        have hr_le : r ≤ 2 ^ fuel := by dsimp [m, r]; omega
        have hsplit : packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t)) =
            packW 64 (512 * m) (fun t => packW 1 64 (f t)) +
            packW 64 (512 * r) (fun t => packW 1 64 (f (512 * m + t))) * 2 ^ (32768 * m) := by
          rw [← hmr, Nat.mul_add, ← Nat.shiftLeft_eq, show 32768 * m = 64 * (512 * m) by ring, packW_append]
          unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t < 512 * m
          · simp [ht]
          · simp [ht, show 512 * m + (t - 512 * m) = t by omega]
        have hltL : packW 64 (512 * m) (fun t => packW 1 64 (f t)) < 2 ^ (32768 * m) := by
          rw [show 32768 * m = 64 * (512 * m) by ring]
          exact packW_lt (fun t ht => packW_lt (hf t (by omega)))
        have hxL : Nat.land (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) (allBits (Nat.mul 32768 m)) =
            packW 64 (512 * m) (fun t => packW 1 64 (f t)) := by
          change (_ &&& allBits (32768 * m)) = _
          rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltL]
        have hxR : Nat.shiftRight (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) (Nat.mul 32768 m) =
            packW 64 (512 * r) (fun t => packW 1 64 (f (512 * m + t))) := by
          change (_ >>> (32768 * m)) = _
          rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltL, Nat.zero_add]
        have hm_eq : Nat.div (n + 2) 2 = m := rfl
        have hr_eq : Nat.sub (n + 2) m = r := rfl
        rw [hm_eq, hr_eq, hxL, hxR]
        rw [ih m f hm_le (fun t ht => hf t (by omega)), ih r (fun t => f (512 * m + t)) hr_le (fun t ht => hf (512 * m + t) (by omega))]
        change packW S (512 * m) _ + (packW S (512 * r) _ <<< (S * (512 * m))) = _
        rw [packW_append, ← Nat.mul_add, hmr]
        unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t < 512 * m
        · simp [ht]
        · simp [ht, show 512 * m + (t - 512 * m) = t by omega]

noncomputable def leafExactDirect64Go (sh off q mTab : ℕ) (tagFn : ℕ → ℕ) (sBase off0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, i, bits, acc =>
    if Nat.beq bits 0 then acc
    else
      let acc' :=
        if Nat.beq (Nat.land bits 1) 1 then
          let s := Nat.add sBase i; let u := val6 0 s; let tag := tagFn (Nat.mod u q)
          if Nat.beq tag 0 then acc
          else
            let b := Nat.shiftRight (fastLogWith mTab u).1 sh
            let d := Nat.sub (Nat.sub b off) off0
            Nat.add acc (Nat.shiftLeft tag (Nat.mul 64 d))
        else acc
      forceNat acc' fun acc'' =>
        leafExactDirect64Go sh off q mTab tagFn sBase off0 n (Nat.add i 1) (Nat.shiftRight bits 1) acc''

noncomputable def leafExactDirect64 (sh off q mTab : ℕ) (tagFn : ℕ → ℕ) (w bits : ℕ) : ℕ :=
  if Nat.beq bits 0 then 0
  else
    let sBase := Nat.mul 64 w; let u0 := val6 0 sBase
    let b0 := Nat.shiftRight (fastLogWith mTab u0).1 sh; let off0 := Nat.sub (Nat.sub b0 off) 1
    forceNat (leafExactDirect64Go sh off q mTab tagFn sBase off0 64 0 bits 0) fun poly =>
      Nat.add (Nat.shiftLeft poly 32) off0

private theorem leafExactDirect64Go_eq (sh off q : ℕ) (tagFn : ℕ → ℕ) (sBase off0 : ℕ) :
    ∀ n i bits acc,
      leafExactDirect64Go sh off q mantissaPacked tagFn sBase off0 n i bits acc =
        acc + ∑ k ∈ Finset.range n,
          if bits.testBit k = true then
            tagFn (val6 0 (sBase + (i + k)) % q) * (2 ^ 64) ^ (((fastLog (val6 0 (sBase + (i + k)))).1 >>> sh - off) - off0)
          else 0 := by
  intro n; induction n with
  | zero => intro i bits acc; simp [leafExactDirect64Go]
  | succ n ih =>
    intro i bits acc; unfold leafExactDirect64Go
    by_cases hb0 : bits = 0
    · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, Nat.zero_testBit, Bool.false_eq_true, ite_false, Finset.sum_const_zero, Nat.add_zero]
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      rw [hbf]; simp only [Bool.false_eq_true, ite_false, forceNat_eq]
      rw [ih (Nat.add i 1) (Nat.shiftRight bits 1)]
      have hsum : (∑ k ∈ Finset.range (n + 1),
          if bits.testBit k = true then tagFn (val6 0 (sBase + (i + k)) % q) * (2 ^ 64) ^ (((fastLog (val6 0 (sBase + (i + k)))).1 >>> sh - off) - off0) else 0) =
          (if bits.testBit 0 = true then tagFn (val6 0 (sBase + i) % q) * (2 ^ 64) ^ (((fastLog (val6 0 (sBase + i))).1 >>> sh - off) - off0) else 0) +
          ∑ k ∈ Finset.range n, if (bits >>> 1).testBit k = true then
            tagFn (val6 0 (sBase + (i + 1 + k)) % q) * (2 ^ 64) ^ (((fastLog (val6 0 (sBase + (i + 1 + k)))).1 >>> sh - off) - off0) else 0 := by
        rw [Finset.sum_range_succ', Nat.add_comm]
        simp only [Nat.add_zero]; congr 1
        refine Finset.sum_congr rfl fun k _ => by
          rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega, show i + (k + 1) = i + 1 + k by omega]
      rw [hsum, ← Nat.add_assoc]; congr 1
      have htb0 : Nat.beq (Nat.land bits 1) 1 = bits.testBit 0 := by
        change Nat.beq (bits &&& 1) 1 = _
        rw [Nat.testBit_zero, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one bits with h | h <;> rw [h] <;> rfl
      rw [htb0]; by_cases h0 : bits.testBit 0 = true
      · rw [if_pos h0, if_pos h0]
        set tg := tagFn (val6 0 (sBase + i) % q)
        change (if Nat.beq tg 0 = true then acc else acc.add (tg.shiftLeft _)) = _
        by_cases htg : tg = 0
        · simp only [htg, show Nat.beq 0 0 = true from rfl, ite_true, Nat.zero_mul, Nat.add_zero]
        · have htgf : Nat.beq tg 0 = false := by
            cases h : Nat.beq tg 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) htg
          rw [htgf]; simp only [Bool.false_eq_true, ite_false]
          change acc + (tg <<< (64 * ((fastLogWith mantissaPacked (val6 0 (sBase + i))).1 >>> sh - off - off0))) = _
          rw [fastLogWith_eq, Nat.shiftLeft_eq, ← pow_mul]
      · rw [if_neg h0, if_neg h0, Nat.add_zero]

theorem leafExactDirect64_sound {sh off q w bits : ℕ} {tagFn : ℕ → ℕ}
    (hsh30 : 30 ≤ sh) (hw : w < 256)
    (hge : ∀ k < 64, bits.testBit k = true → off ≤ (fastLog (val6 0 (64 * w + k))).1 >>> sh) :
    spanValW 64 (leafExactDirect64 sh off q mantissaPacked tagFn w bits) =
      ∑ k ∈ Finset.range 64,
        if bits.testBit k = true then tagFn (val6 0 (64 * w + k) % q) * (2 ^ 64) ^ ((fastLog (val6 0 (64 * w + k))).1 >>> sh - off) else 0 := by
  unfold leafExactDirect64
  by_cases hb0 : bits = 0
  · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
    symm; apply Finset.sum_eq_zero; intro k _; simp [Nat.zero_testBit]
  · have hbf : Nat.beq bits 0 = false := by
      cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, fastLogWith_eq]
    set sBase := 64 * w; set b0 := (fastLog (val6 0 sBase)).1 >>> sh; set off0 := (b0 - off) - 1
    have hgo := leafExactDirect64Go_eq sh off q tagFn sBase off0 64 0 bits 0
    have hoff0_lt : off0 < 4294967296 := by
      dsimp [off0, b0]; rw [Nat.shiftRight_eq_div_pow]
      have hfl := (fastLog_bounds (by unfold val6; omega : 1 ≤ val6 0 sBase)).1
      have h2_54 : (fastLog (val6 0 sBase)).1 < 2 ^ 54 := by
        have hlog : Real.log ((val6 0 sBase : ℕ) : ℝ) ≤ 26 := by
          have : ((val6 0 sBase : ℕ) : ℝ) ≤ Real.exp 26 := by
            have h1 : (val6 0 sBase : ℕ) ≤ 65536 := by unfold val6 sBase; omega
            have h2 : (65536 : ℝ) ≤ (2 : ℝ) ^ 26 := by norm_num
            have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h4 : (2 : ℝ) ^ 26 ≤ Real.exp 26 := by
              rw [show Real.exp 26 = (Real.exp 1) ^ 26 by rw [← Real.exp_nat_mul]; norm_num]
              exact pow_le_pow_left₀ (by norm_num) h3 26
            exact le_trans (by exact_mod_cast h1) (le_trans h2 h4)
          exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < val6 0 sBase by unfold val6; omega))).mpr this
        have hls : (logScale : ℝ) = (2 ^ 48 : ℝ) := by unfold logScale; norm_num
        have hR : ((fastLog (val6 0 sBase)).1 : ℝ) < (2 ^ 54 : ℝ) := by rw [hls] at hfl; nlinarith
        exact_mod_cast hR
      have : (fastLog (val6 0 sBase)).1 / 2 ^ sh < 2 ^ 24 := by
        apply Nat.div_lt_of_lt_mul
        calc (fastLog (val6 0 sBase)).1 < 2 ^ 54 := h2_54
          _ ≤ 2 ^ sh * 2 ^ 24 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    change spanValW 64 ((leafExactDirect64Go sh off q mantissaPacked tagFn sBase off0 64 0 bits 0 <<< 32) + off0) = _
    rw [hgo, Nat.zero_add, spanValW_mk 64 _ off0 hoff0_lt, Nat.shiftLeft_eq, pow_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    by_cases htk : bits.testBit k = true
    · simp only [htk, ite_true, Nat.zero_add, Nat.mul_assoc, ← pow_add]; congr 2
      have hle : off0 ≤ (fastLog (val6 0 (sBase + k))).1 >>> sh - off := by
        have hfl0 := (fastLog_gap (by unfold val6; omega : 1 ≤ val6 0 sBase) (by unfold val6 upper sBase; omega)).1
        have hflk := (fastLog_gap (by unfold val6; omega : 1 ≤ val6 0 (sBase + k)) (by unfold val6 upper sBase; omega)).2
        have hmono : Real.log ((val6 0 sBase : ℕ) : ℝ) ≤ Real.log ((val6 0 (sBase + k) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < val6 0 sBase by unfold val6; omega))
            (by exact_mod_cast (show val6 0 sBase ≤ val6 0 (sBase + k) by unfold val6; omega))
        have hls : (logScale : ℝ) = (2 ^ 48 : ℝ) := by unfold logScale; norm_num
        have h2sh : (4195000 : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
          have : 4195000 ≤ 2 ^ sh := le_trans (by decide : 4195000 ≤ 2 ^ 30) (Nat.pow_le_pow_right (by decide) hsh30)
          exact_mod_cast this
        have hcmpR : ((fastLog (val6 0 sBase)).1 : ℝ) ≤ ((fastLog (val6 0 (sBase + k))).1 : ℝ) + ((2 ^ sh : ℕ) : ℝ) := by
          rw [hls] at hfl0 hflk; nlinarith
        have hcmpN : (fastLog (val6 0 sBase)).1 ≤ (fastLog (val6 0 (sBase + k))).1 + 2 ^ sh := by exact_mod_cast hcmpR
        have hb_le : b0 ≤ (fastLog (val6 0 (sBase + k))).1 >>> sh + 1 := by
          dsimp [b0]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have h1 := Nat.div_le_div_right (c := 2 ^ sh) hcmpN
          rwa [Nat.add_div_right _ (by positivity)] at h1
        have hge_k := hge k hk' htk
        dsimp [off0, sBase] at hb_le ⊢; omega
      exact Nat.sub_add_cancel hle
    · simp [htk]



/-! ### Part 7B: `ChunkSplData`, `ChunkSplCacheGrpOK`, `loadChunkSplGrpGo`, `refreshChunkSplGrp`, `evalActiveSplSum`, `loadActiveChunksGrp`, and `ChunkSplOKGrp` -/

structure ChunkSplData where
  splY : ℕ
  splO : ℕ
  s0 : ℕ
  bY : ℕ
  shP : ℕ
  shVal : ℕ

def chunkY (cs : ChunkSplData) (phi p j : ℕ) : ℕ :=
  (cs.splY >>> (cs.bY * (p * phi + j))) &&& (2 ^ cs.bY - 1)

def chunkNegLo (cs : ChunkSplData) (a : ℕ) : ℕ :=
  (cs.splO >>> (40 * a)) &&& (2 ^ 20 - 1)

def chunkPosHi (cs : ChunkSplData) (a : ℕ) : ℕ :=
  (cs.splO >>> (40 * a + 20)) &&& (2 ^ 20 - 1)

def chunkSplVal (cs : ChunkSplData) (phi ki j : ℕ) : ℕ :=
  let s := ki >>> cs.shP
  let r := ki &&& (2 ^ cs.shP - 1)
  if s < cs.s0 then 0
  else
    let a := s - cs.s0
    let y0 := chunkY cs phi a j
    let y1 := chunkY cs phi (a + 1) j
    (y0 + (((y1 - y0) * r) >>> cs.shP)) <<< cs.shVal

def chunkSplLo (cs : ChunkSplData) (phi ki j : ℕ) : ℕ :=
  let s := ki >>> cs.shP
  if s < cs.s0 then 0 else chunkSplVal cs phi ki j - chunkNegLo cs (s - cs.s0)

def chunkSplHi (cs : ChunkSplData) (phi ki j : ℕ) : ℕ :=
  let s := ki >>> cs.shP
  if s < cs.s0 then 0 else chunkSplVal cs phi ki j + chunkPosHi cs (s - cs.s0)

structure ChunkSplCache where
  a : ℕ
  y0 : ℕ
  dy : ℕ
  negLo : ℕ
  posHi : ℕ

def ChunkSplCacheGrpOK (G : GrpDesc) (cs : ChunkSplData) (cc : ChunkSplCache) : Prop :=
  cc.a = 999999 ∨
  (cc.y0 = packW 64 (grpM G) (liftGrp G (fun _ j => chunkY cs G.phi cc.a j) 0) ∧
   cc.dy = packW 64 (grpM G) (liftGrp G (fun _ j => chunkY cs G.phi (cc.a + 1) j - chunkY cs G.phi cc.a j) 0) ∧
   cc.negLo = chunkNegLo cs cc.a ∧
   cc.posHi = chunkPosHi cs cc.a ∧
   (∀ j < G.phi, chunkY cs G.phi cc.a j ≤ chunkY cs G.phi (cc.a + 1) j) ∧
   (∀ j < G.phi, chunkY cs G.phi (cc.a + 1) j < 2 ^ 30))

def ChunkSplOKGrp (G : GrpDesc) (first step nKnots : ℕ) (cs : ChunkSplData) (U : Finset ℕ) : Prop :=
  ∀ ki < nKnots, ∀ j < G.phi,
    (chunkSplLo cs G.phi ki j : ℝ) ≤
      ∑ p ∈ chunkPairs G.q ((first + ki) * step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
    ∑ p ∈ chunkPairs G.q ((first + ki) * step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      (chunkSplHi cs G.phi ki j : ℝ)

theorem sum_phi_grpKIdx_eq_packW_liftGrp {G : GrpDesc} (hG : GrpOK G) (w : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range G.phi, f j * (2 ^ w) ^ (grpKIdx G j)) =
    packW w (grpM G) (liftGrp G (fun _ j => f j) 0) := by
  unfold packW
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (grpM G)) (fun k => grpIsCanon G k = true)]
  have hz : (∑ k ∈ (Finset.range (grpM G)).filter (fun k => ¬ grpIsCanon G k = true),
      liftGrp G (fun _ j => f j) 0 k * (2 ^ w) ^ k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hnc : grpIsCanon G k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
      unfold liftGrp; simp [hnc]
  rw [hz, Nat.add_zero]
  refine Finset.sum_bij (fun j _ => grpKIdx G j) ?_ ?_ ?_ ?_
  · intro j hj; have hj' := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (grpKIdx_lt hG hj'), grpIsCanon_grpKIdx hG hj'⟩
  · intro j1 hj1 j2 hj2 heq
    rw [← grpJOfK_grpKIdx hG (Finset.mem_range.mp hj1), ← grpJOfK_grpKIdx hG (Finset.mem_range.mp hj2), heq]
  · intro k hk; obtain ⟨_, hc⟩ := Finset.mem_filter.mp hk
    exact ⟨grpJOfK G k, Finset.mem_range.mpr (grpKIdx_grpJOfK hG hc).2, (grpKIdx_grpJOfK hG hc).1⟩
  · intro j hj; have hj' := Finset.mem_range.mp hj
    unfold liftGrp; rw [if_pos (grpIsCanon_grpKIdx hG hj'), grpJOfK_grpKIdx hG hj']

noncomputable def loadChunkSplGrpGo (G : GrpDesc) (splY bY maskY base0 base1 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, acc0, accD => some (acc0, accD)
  | n + 1, j, acc0, accD =>
    forceNat (Nat.land (Nat.shiftRight splY (Nat.mul bY (Nat.add base0 j))) maskY) fun v0 =>
    forceNat (Nat.land (Nat.shiftRight splY (Nat.mul bY (Nat.add base1 j))) maskY) fun v1 =>
    if Nat.blt v1 (Nat.shiftLeft 1 30) && Nat.ble v0 v1 then
      let sh := Nat.mul 64 (grpKIdx G j)
      forceNat (Nat.add acc0 (Nat.shiftLeft v0 sh)) fun acc0' =>
      forceNat (Nat.add accD (Nat.shiftLeft (Nat.sub v1 v0) sh)) fun accD' =>
        loadChunkSplGrpGo G splY bY maskY base0 base1 n (Nat.add j 1) acc0' accD'
    else none

noncomputable def refreshChunkSplGrp (G : GrpDesc) (cs : ChunkSplData) (a : ℕ) (cc : ChunkSplCache) :
    Option ChunkSplCache :=
  if Nat.beq a cc.a then some cc
  else
    let maskY := allBits cs.bY
    match loadChunkSplGrpGo G cs.splY cs.bY maskY (Nat.mul a G.phi) (Nat.mul (Nat.add a 1) G.phi) G.phi 0 0 0 with
    | none => none
    | some (y0, dy) =>
      let o40 := Nat.shiftRight cs.splO (Nat.mul 40 a)
      let negLo := Nat.land o40 1048575
      let posHi := Nat.land (Nat.shiftRight o40 20) 1048575
      some ⟨a, y0, dy, negLo, posHi⟩

theorem loadChunkSplGrpGo_sound (G : GrpDesc) (cs : ChunkSplData) (a : ℕ) :
    ∀ n j0 acc0 accD y0 dy,
      loadChunkSplGrpGo G cs.splY cs.bY (allBits cs.bY) (a * G.phi) ((a + 1) * G.phi) n j0 acc0 accD = some (y0, dy) →
      y0 = acc0 + ∑ k ∈ Finset.range n, chunkY cs G.phi a (j0 + k) * (2 ^ 64) ^ (grpKIdx G (j0 + k)) ∧
      dy = accD + ∑ k ∈ Finset.range n, (chunkY cs G.phi (a + 1) (j0 + k) - chunkY cs G.phi a (j0 + k)) * (2 ^ 64) ^ (grpKIdx G (j0 + k)) ∧
      (∀ k < n, chunkY cs G.phi a (j0 + k) ≤ chunkY cs G.phi (a + 1) (j0 + k) ∧ chunkY cs G.phi (a + 1) (j0 + k) < 2 ^ 30) := by
  intro n; induction n with
  | zero =>
    intro j0 acc0 accD y0 dy hok
    unfold loadChunkSplGrpGo at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok; exact ⟨by simp, by simp, fun _ h => by omega⟩
  | succ n ih =>
    intro j0 acc0 accD y0 dy hok
    unfold loadChunkSplGrpGo at hok; simp only [forceNat_eq, allBits_eq] at hok
    set v0 := chunkY cs G.phi a j0
    set v1 := chunkY cs G.phi (a + 1) j0
    cases hc : (Nat.blt v1 (Nat.shiftLeft 1 30) && Nat.ble v0 v1) with
    | false =>
      change (if (Nat.blt v1 (Nat.shiftLeft 1 30) && Nat.ble v0 v1) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; cases hok
    | true =>
      change (if (Nat.blt v1 (Nat.shiftLeft 1 30) && Nat.ble v0 v1) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; simp only [ite_true] at hok
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
      have h30 : v1 < 2 ^ 30 := by have := hc.1; rwa [show Nat.shiftLeft 1 30 = 2 ^ 30 by decide] at this
      obtain ⟨h1, h2, h3⟩ := ih (j0 + 1) _ _ y0 dy (by simpa only [allBits_eq] using hok)
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · rw [h1, Finset.sum_range_succ', Nat.add_zero]
        change acc0 + (v0 <<< (64 * grpKIdx G j0)) + _ = _
        rw [Nat.shiftLeft_eq, pow_mul, Nat.add_assoc]; congr 1; rw [Nat.add_comm]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [show j0 + 1 + k = j0 + (k + 1) by omega]
      · rw [h2, Finset.sum_range_succ', Nat.add_zero]
        change accD + ((v1 - v0) <<< (64 * grpKIdx G j0)) + _ = _
        rw [Nat.shiftLeft_eq, pow_mul, Nat.add_assoc]; congr 1; rw [Nat.add_comm]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [show j0 + 1 + k = j0 + (k + 1) by omega]
      · cases k with
        | zero => exact ⟨hc.2, h30⟩
        | succ k' => simpa [show j0 + 1 + k' = j0 + (k' + 1) by omega] using h3 k' (by omega)

theorem refreshChunkSplGrp_sound {G : GrpDesc} (hG : GrpOK G) {cs : ChunkSplData} {a : ℕ}
    {cc cc' : ChunkSplCache} (ha : a < 999999) (hCC : ChunkSplCacheGrpOK G cs cc)
    (hok : refreshChunkSplGrp G cs a cc = some cc') :
    ChunkSplCacheGrpOK G cs cc' ∧ cc'.a = a := by
  unfold refreshChunkSplGrp at hok
  by_cases heq : a = cc.a
  · rw [Nat.beq_eq.mpr heq] at hok; simp only [ite_true, Option.some.injEq] at hok
    subst hok; exact ⟨hCC, heq.symm⟩
  · have hbf : Nat.beq a cc.a = false := by
      cases h : Nat.beq a cc.a with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    have hm1 : a.mul G.phi = a * G.phi := rfl
    have hm2 : (a.add 1).mul G.phi = (a + 1) * G.phi := rfl
    rw [hm1, hm2] at hok
    cases hl : loadChunkSplGrpGo G cs.splY cs.bY (allBits cs.bY) (a * G.phi) ((a + 1) * G.phi) G.phi 0 0 0 with
    | none => rw [hl] at hok; cases hok
    | some p =>
      rcases p with ⟨y0, dy⟩; rw [hl] at hok; simp only [Option.some.injEq] at hok; subst hok
      obtain ⟨h1, h2, h3⟩ := loadChunkSplGrpGo_sound G cs a G.phi 0 0 0 y0 dy hl
      have hsr : ((cs.splO >>> (40 * a)) >>> 20) &&& 1048575 = chunkPosHi cs a := by
        unfold chunkPosHi; rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by decide]; congr 1
      unfold ChunkSplCacheGrpOK; dsimp only
      refine ⟨Or.inr ⟨?_, ?_, ?_, hsr, fun j hj => by simpa using (h3 j hj).1, fun j hj => by simpa using (h3 j hj).2⟩, rfl⟩
      · rw [h1, Nat.zero_add, ← sum_phi_grpKIdx_eq_packW_liftGrp hG 64]
        refine Finset.sum_congr rfl fun j _ => by simp
      · rw [h2, Nat.zero_add, ← sum_phi_grpKIdx_eq_packW_liftGrp hG 64]
        refine Finset.sum_congr rfl fun j _ => by simp
      · unfold chunkNegLo; rfl

noncomputable def evalActiveSplSum (shP shVal m32_64 r : ℕ) : List ChunkSplCache → ℕ → ℕ
  | [], acc => acc
  | cc :: rest, acc =>
    forceNat (Nat.shiftLeft (Nat.add cc.y0 (Nat.land (Nat.shiftRight (Nat.mul cc.dy r) shP) m32_64)) shVal) fun v =>
      evalActiveSplSum shP shVal m32_64 r rest (Nat.add acc v)

noncomputable def loadActiveChunksGrp (G : GrpDesc) (s : ℕ) :
    List (ChunkSplData × ChunkSplCache) → List ChunkSplCache → ℕ → ℕ →
    Option (List (ChunkSplData × ChunkSplCache) × List ChunkSplCache × ℕ × ℕ)
  | [], act, nLo, pHi => some ([], act, nLo, pHi)
  | (cs, cc) :: rest, act, nLo, pHi =>
    if Nat.blt s cs.s0 then
      match loadActiveChunksGrp G s rest act nLo pHi with
      | none => none
      | some (pairs', act', nLo', pHi') => some ((cs, cc) :: pairs', act', nLo', pHi')
    else
      match refreshChunkSplGrp G cs (Nat.sub s cs.s0) cc with
      | none => none
      | some cc' =>
        match loadActiveChunksGrp G s rest (cc' :: act) (Nat.add nLo cc'.negLo) (Nat.add pHi cc'.posHi) with
        | none => none
        | some (pairs', act', nLo', pHi') => some ((cs, cc') :: pairs', act', nLo', pHi')

theorem evalActiveSplSum_grp_eq {G : GrpDesc} (hG : GrpOK G) {shP shVal r : ℕ} (hshP : shP ≤ 10) (hr : r < 2 ^ shP) :
    ∀ (act : List ChunkSplCache) (fns : List (ℕ → ℕ)) (accF : ℕ → ℕ) (hlen : act.length = fns.length),
      (∀ i (hi : i < act.length),
        let cc := act[i]
        let f := fns[i]'(hlen ▸ hi)
        cc.a ≠ 999999 ∧
        (∃ cs : ChunkSplData, cs.shP = shP ∧ cs.shVal = shVal ∧
          ChunkSplCacheGrpOK G cs cc ∧
          ∀ k < grpM G, f k = liftGrp G (fun _ j => chunkSplVal cs G.phi ((cs.s0 + cc.a) * 2 ^ shP + r) j) 0 k)) →
      evalActiveSplSum shP shVal (packW 64 (grpM G) (fun _ => 2 ^ 32 - 1)) r act
        (packW 64 (grpM G) accF) =
      packW 64 (grpM G) (fun k => accF k + (fns.map (fun f => f k)).sum) := by
  intro act; induction act with
  | nil =>
    intro fns accF hlen _
    cases fns with
    | nil => simp [evalActiveSplSum]
    | cons _ _ => simp at hlen
  | cons cc rest ih =>
    intro fns accF hlen hall
    cases fns with
    | nil => simp at hlen
    | cons f restF =>
      have hlen' : rest.length = restF.length := by simpa using hlen
      have h0 := hall 0 (by simp)
      dsimp only [List.getElem_cons_zero] at h0
      obtain ⟨hna, cs, hcsP, hcsV, hcc, hf⟩ := h0
      rcases hcc with ha999 | ⟨hy0, hdy, _, _, hle, h30⟩
      · exact absurd ha999 hna
      have hdy_r : ((cc.dy * r) >>> shP) &&& packW 64 (grpM G) (fun _ => 2 ^ 32 - 1) =
          packW 64 (grpM G) (liftGrp G (fun _ j => ((chunkY cs G.phi (cc.a + 1) j - chunkY cs G.phi cc.a j) * r) >>> shP) 0) := by
        rw [hdy, packW64_mul_const]
        have hlt32 : ∀ k < grpM G, liftGrp G (fun _ j => chunkY cs G.phi (cc.a + 1) j - chunkY cs G.phi cc.a j) 0 k * r < 2 ^ (32 + shP) := fun k _ => by
          unfold liftGrp; split_ifs with hc
          · have h1 : chunkY cs G.phi (cc.a + 1) (grpJOfK G k) - chunkY cs G.phi cc.a (grpJOfK G k) < 2 ^ 30 :=
              lt_of_le_of_lt (Nat.sub_le _ _) (h30 _ (grpKIdx_grpJOfK hG hc).2)
            calc (chunkY cs G.phi (cc.a + 1) (grpJOfK G k) - chunkY cs G.phi cc.a (grpJOfK G k)) * r
                < 2 ^ 30 * 2 ^ shP := Nat.mul_lt_mul'' h1 hr
              _ = 2 ^ (30 + shP) := (pow_add 2 30 shP).symm
              _ ≤ 2 ^ (32 + shP) := Nat.pow_le_pow_right (by decide) (by omega)
          · simp
        rw [packW64_shiftRight_and_mask (by omega) hlt32]
        unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
        unfold liftGrp; split_ifs with hc <;> simp [hc]
      have hv : (cc.y0 + (((cc.dy * r) >>> shP) &&& packW 64 (grpM G) (fun _ => 2 ^ 32 - 1))) <<< shVal =
          packW 64 (grpM G) f := by
        rw [hy0, hdy_r, packW_add, Nat.shiftLeft_eq, packW64_mul_const]
        unfold packW; refine Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_
        rw [hf k (Finset.mem_range.mp hk)]
        unfold liftGrp; split_ifs with hc
        · simp only [chunkSplVal, hc, ite_true, hcsP, hcsV]
          have hki_s : ((cs.s0 + cc.a) * 2 ^ shP + r) >>> shP = cs.s0 + cc.a := by
            rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (cs.s0 + cc.a), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
          have hki_r : ((cs.s0 + cc.a) * 2 ^ shP + r) &&& (2 ^ shP - 1) = r := by
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (cs.s0 + cc.a), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          simp only [hki_s, hki_r, show ¬ (cs.s0 + cc.a < cs.s0) by omega, ite_false, Nat.add_sub_cancel_left, Nat.shiftLeft_eq]
        · simp [hc]
      unfold evalActiveSplSum
      simp only [forceNat_eq,
        show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl,
        show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl,
        show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl,
        show ∀ a b, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl,
        show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl]
      rw [hv, packW_add]
      rw [ih restF (fun k => accF k + f k) hlen' (fun i hi => by
        have h1 := hall (i + 1) (by simp; omega)
        dsimp only [List.getElem_cons_succ] at h1; exact h1)]
      unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      simp [Nat.add_assoc]

private theorem evalActiveSplSum_cons (shP shVal m r : ℕ) (cc : ChunkSplCache) (rest : List ChunkSplCache) (acc : ℕ) :
    evalActiveSplSum shP shVal m r (cc :: rest) acc =
      evalActiveSplSum shP shVal m r rest (evalActiveSplSum shP shVal m r [cc] acc) := by
  conv_lhs => unfold evalActiveSplSum; simp only [forceNat_eq]
  conv_rhs => arg 6; unfold evalActiveSplSum; simp only [forceNat_eq]
  rfl

theorem loadActiveChunksGrp_sound {G : GrpDesc} (hG : GrpOK G) {shP shVal s : ℕ}
    (hshP : shP ≤ 10) (hs : s < 999999) :
    ∀ (pairs : List (ChunkSplData × ChunkSplCache))
      (act0 : List ChunkSplCache) (nLo0 pHi0 : ℕ)
      (pairs' : List (ChunkSplData × ChunkSplCache)) (act' : List ChunkSplCache) (nLo' pHi' : ℕ),
      (∀ p ∈ pairs, p.1.shP = shP ∧ p.1.shVal = shVal ∧ ChunkSplCacheGrpOK G p.1 p.2) →
      (∀ cc ∈ act0, cc.a ≠ 999999 ∧ ∃ cs : ChunkSplData, cs.shP = shP ∧ cs.shVal = shVal ∧
        ChunkSplCacheGrpOK G cs cc ∧ cs.s0 + cc.a = s) →
      loadActiveChunksGrp G s pairs act0 nLo0 pHi0 = some (pairs', act', nLo', pHi') →
      pairs'.map Prod.fst = pairs.map Prod.fst ∧
      (∀ p ∈ pairs', p.1.shP = shP ∧ p.1.shVal = shVal ∧ ChunkSplCacheGrpOK G p.1 p.2) ∧
      nLo' = nLo0 + (pairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum ∧
      pHi' = pHi0 + (pairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum ∧
      (∀ r < 2 ^ shP, ∀ (accF : ℕ → ℕ),
        evalActiveSplSum shP shVal (packW 64 (grpM G) (fun _ => 2 ^ 32 - 1)) r act' (packW 64 (grpM G) accF) =
        evalActiveSplSum shP shVal (packW 64 (grpM G) (fun _ => 2 ^ 32 - 1)) r act0
          (packW 64 (grpM G) (fun k => accF k +
            (pairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 G.phi (s * 2 ^ shP + r) j) 0 k).sum))) := by
  intro pairs; induction pairs with
  | nil =>
    intro act0 nLo0 pHi0 pairs' act' nLo' pHi' _ _ hok
    unfold loadActiveChunksGrp at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
    exact ⟨rfl, (fun _ h => by cases h), by simp, by simp, fun _ _ _ => by simp⟩
  | cons p rest ih =>
    rcases p with ⟨cs, cc⟩
    intro act0 nLo0 pHi0 pairs' act' nLo' pHi' hp hact0 hok
    obtain ⟨hcsP, hcsV, hcc⟩ := hp (cs, cc) List.mem_cons_self
    dsimp only at hcsP hcsV hcc
    have hrest : ∀ q ∈ rest, q.1.shP = shP ∧ q.1.shVal = shVal ∧ ChunkSplCacheGrpOK G q.1 q.2 :=
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    unfold loadActiveChunksGrp at hok
    by_cases hlt : s < cs.s0
    · rw [Nat.blt_eq.mpr hlt] at hok; simp only [ite_true] at hok
      cases hl : loadActiveChunksGrp G s rest act0 nLo0 pHi0 with
      | none => rw [hl] at hok; cases hok
      | some res =>
        rcases res with ⟨p1, a1, nl1, ph1⟩; rw [hl] at hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
        obtain ⟨hmap, hpok, hnl, hph, hev⟩ := ih act0 nLo0 pHi0 p1 a1 nl1 ph1 hrest hact0 hl
        refine ⟨by simp [hmap], fun q hq => ?_, by simp [hnl, hlt], by simp [hph, hlt], fun r hr accF => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hcsP, hcsV, hcc⟩
          · exact hpok q hq'
        · rw [hev r hr accF]; congr 2; funext k
          have hz : liftGrp G (fun _ j => chunkSplVal cs G.phi (s * 2 ^ shP + r) j) 0 k = 0 := by
            unfold liftGrp; split_ifs with hc
            · unfold chunkSplVal; dsimp only
              have hdiv : (s * 2 ^ shP + r) >>> cs.shP = s := by
                rw [hcsP, Nat.shiftRight_eq_div_pow, Nat.mul_comm s, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
              rw [hdiv, if_pos hlt]
            · rfl
          simp [hz]
    · have hbf : Nat.blt s cs.s0 = false := by
        cases h : Nat.blt s cs.s0 with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) hlt
      rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false,
        show ∀ a b, Nat.sub a b = a - b from fun _ _ => rfl,
        show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl] at hok
      cases href : refreshChunkSplGrp G cs (s - cs.s0) cc with
      | none => rw [href] at hok; cases hok
      | some cc' =>
        rw [href] at hok; dsimp only at hok
        obtain ⟨hcc', ha'⟩ := refreshChunkSplGrp_sound hG (by omega) hcc href
        have hneg' : cc'.negLo = chunkNegLo cs (s - cs.s0) := by
          rcases hcc' with h9 | ⟨_, _, hn, _, _, _⟩
          · exact absurd (ha'.symm.trans h9) (by omega)
          · rw [hn, ha']
        have hpos' : cc'.posHi = chunkPosHi cs (s - cs.s0) := by
          rcases hcc' with h9 | ⟨_, _, _, hp', _, _⟩
          · exact absurd (ha'.symm.trans h9) (by omega)
          · rw [hp', ha']
        have hact1 : ∀ c ∈ cc' :: act0, c.a ≠ 999999 ∧ ∃ cs1 : ChunkSplData, cs1.shP = shP ∧ cs1.shVal = shVal ∧
            ChunkSplCacheGrpOK G cs1 c ∧ cs1.s0 + c.a = s := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨by omega, cs, hcsP, hcsV, hcc', by omega⟩
          · exact hact0 c hc'
        cases hl : loadActiveChunksGrp G s rest (cc' :: act0) (nLo0 + cc'.negLo) (pHi0 + cc'.posHi) with
        | none => rw [hl] at hok; cases hok
        | some res =>
          rcases res with ⟨p1, a1, nl1, ph1⟩; rw [hl] at hok
          simp only [Option.some.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
          obtain ⟨hmap, hpok, hnl, hph, hev⟩ := ih (cc' :: act0) (nLo0 + cc'.negLo) (pHi0 + cc'.posHi) p1 a1 nl1 ph1 hrest hact1 hl
          refine ⟨by simp [hmap], fun q hq => ?_, by simp [hnl, hlt, hneg', Nat.add_assoc], by simp [hph, hlt, hpos', Nat.add_assoc], fun r hr accF => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨hcsP, hcsV, hcc'⟩
            · exact hpok q hq'
          · rw [hev r hr accF, evalActiveSplSum_cons]
            have hstep := evalActiveSplSum_grp_eq hG hshP hr [cc']
              [fun k => liftGrp G (fun _ j => chunkSplVal cs G.phi (s * 2 ^ shP + r) j) 0 k]
              (fun k => accF k + (rest.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 G.phi (s * 2 ^ shP + r) j) 0 k).sum)
              rfl (fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; dsimp only [List.getElem_cons_zero]
                exact ⟨by omega, cs, hcsP, hcsV, hcc', fun k _ => by rw [show cs.s0 + cc'.a = s by omega]⟩)
            rw [hstep]; congr 1; unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega


/-! ### Part 6C: Fast Unrolled `Option`-Free `fTreeFast` and Binary-Tree Sliced `buildRangeFast` -/

noncomputable def forceList2 {α : Sort*} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: rest, k => forceNat a fun a' => forceNat b fun b' => forceList2 rest fun rest' => k ((a', b') :: rest')

theorem forceList2_eq {α : Sort*} : ∀ (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α), forceList2 l k = k l
  | [], _ => rfl
  | (_, _) :: rest, k => by unfold forceList2; simp only [forceNat_eq]; exact forceList2_eq rest _

noncomputable def forceList3P {α : Sort*} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b, c) :: rest, k =>
    forceNat a fun a' => forceNat b fun b' => forceNat c fun c' =>
      forceList3P rest fun rest' => k ((a', b', c') :: rest')

theorem forceList3P_eq {α : Sort*} : ∀ (l : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α), forceList3P l k = k l
  | [], _ => rfl
  | (_, _, _) :: rest, k => by unfold forceList3P; simp only [forceNat_eq]; exact forceList3P_eq rest _

noncomputable def forceExpCtx {α : Sort*} (c : Exp16to32Ctx) (k : Exp16to32Ctx → α) : α :=
  match c with
  | ⟨s16, s32, bs, sp⟩ =>
    forceList3P bs fun l1 => forceList3P sp fun l2 =>
      k ⟨s16, s32, l1, l2⟩

theorem forceExpCtx_eq {α : Sort*} (c : Exp16to32Ctx) (k : Exp16to32Ctx → α) : forceExpCtx c k = k c := by
  cases c; unfold forceExpCtx; simp only [forceList3P_eq]

noncomputable def forceFoldGrpMasks {α : Sort*} (fm : FoldGrpMasks) (k : FoldGrpMasks → α) : α :=
  match fm with
  | ⟨do1, sh1, m1Lo, m1Hi, do2, sh2, m2Lo, m2Hi⟩ =>
    forceNat m1Lo fun f1 => forceNat m1Hi fun f2 =>
    forceNat m2Lo fun f3 => forceNat m2Hi fun f4 =>
      k ⟨do1, sh1, f1, f2, do2, sh2, f3, f4⟩

theorem forceFoldGrpMasks_eq {α : Sort*} (fm : FoldGrpMasks) (k : FoldGrpMasks → α) : forceFoldGrpMasks fm k = k fm := by
  cases fm; unfold forceFoldGrpMasks; simp only [forceNat_eq]

noncomputable def forceExp64Ctx32 (c : Exp64Ctx32) (k : Exp64Ctx32 → ℕ) : ℕ :=
  match c with
  | ⟨phi, S, binSpread, sp12, sp24, sp48, sp816, sp1632⟩ =>
    forceList3 binSpread fun l0 => forceList3 sp12 fun l1 =>
    forceList3 sp24 fun l2 => forceList3 sp48 fun l3 =>
    forceList3 sp816 fun l4 => forceList3 sp1632 fun l5 =>
      k ⟨phi, S, l0, l1, l2, l3, l4, l5⟩

theorem forceExp64Ctx32_eq (c : Exp64Ctx32) (k : Exp64Ctx32 → ℕ) : forceExp64Ctx32 c k = k c := by
  cases c; unfold forceExp64Ctx32; simp only [forceList3_eq]

structure RcmFastParams where
  qEff : ℕ
  dLane : ℕ
  kMain : ℕ
  remCnt : ℕ
  nRep : ℕ
  dlogP : List (ℕ × ℕ)

noncomputable def foldMainFast (dLane comb modP wPass bAl : ℕ) : ℕ :=
  match dLane with
  | 6 =>
    Nat.add (Nat.mod (Nat.land bAl comb) modP)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 1) comb) modP) wPass)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 2) comb) modP) (Nat.mul 2 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 3) comb) modP) (Nat.mul 3 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 4) comb) modP) (Nat.mul 4 wPass))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 5) comb) modP) (Nat.mul 5 wPass))))))
  | 7 =>
    Nat.add (Nat.mod (Nat.land bAl comb) modP)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 1) comb) modP) wPass)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 2) comb) modP) (Nat.mul 2 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 3) comb) modP) (Nat.mul 3 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 4) comb) modP) (Nat.mul 4 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 5) comb) modP) (Nat.mul 5 wPass))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 6) comb) modP) (Nat.mul 6 wPass)))))))
  | 8 =>
    Nat.add (Nat.mod (Nat.land bAl comb) modP)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 1) comb) modP) wPass)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 2) comb) modP) (Nat.mul 2 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 3) comb) modP) (Nat.mul 3 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 4) comb) modP) (Nat.mul 4 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 5) comb) modP) (Nat.mul 5 wPass))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 6) comb) modP) (Nat.mul 6 wPass))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl 7) comb) modP) (Nat.mul 7 wPass))))))))
  | n => foldRcmMain comb modP wPass n 0 bAl 0

theorem foldMainFast_eq (dLane comb modP wPass bAl : ℕ) :
    foldMainFast dLane comb modP wPass bAl = foldRcmMain comb modP wPass dLane 0 bAl 0 := by
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hSR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  match dLane with
  | 6 =>
    unfold foldMainFast
    simp only [foldRcmMain, forceNat_eq, hNA, hNM, hSR, hSL, Nat.shiftRight_zero, Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_one,
      show wPass * 2 = 2 * wPass by ring, show wPass * 3 = 3 * wPass by ring, show wPass * 4 = 4 * wPass by ring,
      show wPass * 5 = 5 * wPass by ring, Nat.add_assoc]
  | 7 =>
    unfold foldMainFast
    simp only [foldRcmMain, forceNat_eq, hNA, hNM, hSR, hSL, Nat.shiftRight_zero, Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_one,
      show wPass * 2 = 2 * wPass by ring, show wPass * 3 = 3 * wPass by ring, show wPass * 4 = 4 * wPass by ring,
      show wPass * 5 = 5 * wPass by ring, show wPass * 6 = 6 * wPass by ring, Nat.add_assoc]
  | 8 =>
    unfold foldMainFast
    simp only [foldRcmMain, forceNat_eq, hNA, hNM, hSR, hSL, Nat.shiftRight_zero, Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_one,
      show wPass * 2 = 2 * wPass by ring, show wPass * 3 = 3 * wPass by ring, show wPass * 4 = 4 * wPass by ring,
      show wPass * 5 = 5 * wPass by ring, show wPass * 6 = 6 * wPass by ring, show wPass * 7 = 7 * wPass by ring, Nat.add_assoc]
  | 0 | 1 | 2 | 3 | 4 | 5 | n + 9 => rfl

noncomputable def foldTailFast (remCnt comb1 modP dLane baseOff baseBit bAl acc : ℕ) : ℕ :=
  match remCnt with
  | 0 => acc
  | 1 => Nat.add acc (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
  | 2 =>
    Nat.add acc
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 1)) comb1) modP) (Nat.add baseBit dLane)))
  | 3 =>
    Nat.add acc
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 1)) comb1) modP) (Nat.add baseBit dLane))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 2)) comb1) modP) (Nat.add baseBit (Nat.mul 2 dLane)))))
  | 4 =>
    Nat.add acc
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 1)) comb1) modP) (Nat.add baseBit dLane))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 2)) comb1) modP) (Nat.add baseBit (Nat.mul 2 dLane)))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 3)) comb1) modP) (Nat.add baseBit (Nat.mul 3 dLane))))))
  | 5 =>
    Nat.add acc
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 1)) comb1) modP) (Nat.add baseBit dLane))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 2)) comb1) modP) (Nat.add baseBit (Nat.mul 2 dLane)))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 3)) comb1) modP) (Nat.add baseBit (Nat.mul 3 dLane)))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 4)) comb1) modP) (Nat.add baseBit (Nat.mul 4 dLane)))))))
  | 6 =>
    Nat.add acc
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl baseOff) comb1) modP) baseBit)
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 1)) comb1) modP) (Nat.add baseBit dLane))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 2)) comb1) modP) (Nat.add baseBit (Nat.mul 2 dLane)))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 3)) comb1) modP) (Nat.add baseBit (Nat.mul 3 dLane)))
    (Nat.add (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 4)) comb1) modP) (Nat.add baseBit (Nat.mul 4 dLane)))
             (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff 5)) comb1) modP) (Nat.add baseBit (Nat.mul 5 dLane))))))))
  | n => foldRcmTail comb1 modP dLane baseOff baseBit n 0 bAl acc

theorem foldTailFast_eq (remCnt comb1 modP dLane baseOff baseBit bAl acc : ℕ) :
    foldTailFast remCnt comb1 modP dLane baseOff baseBit bAl acc =
      foldRcmTail comb1 modP dLane baseOff baseBit remCnt 0 bAl acc := by
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  match remCnt with
  | 0 => rfl
  | 1 => unfold foldTailFast; simp [foldRcmTail, forceNat_eq, hNA, hNM]
  | 2 =>
    unfold foldTailFast
    simp only [foldRcmTail, forceNat_eq, hNA, hNM, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.add_assoc]
  | 3 =>
    unfold foldTailFast
    simp only [foldRcmTail, forceNat_eq, hNA, hNM, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      show dLane * 2 = 2 * dLane by ring, show (1 : ℕ) + 1 = 2 by rfl, Nat.add_assoc]
  | 4 =>
    unfold foldTailFast
    simp only [foldRcmTail, forceNat_eq, hNA, hNM, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      show dLane * 2 = 2 * dLane by ring, show dLane * 3 = 3 * dLane by ring,
      show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, Nat.add_assoc]
  | 5 =>
    unfold foldTailFast
    simp only [foldRcmTail, forceNat_eq, hNA, hNM, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      show dLane * 2 = 2 * dLane by ring, show dLane * 3 = 3 * dLane by ring,
      show dLane * 4 = 4 * dLane by ring, show (1 : ℕ) + 1 = 2 by rfl,
      show (1 : ℕ) + 2 = 3 by rfl, show (1 : ℕ) + 3 = 4 by rfl, Nat.add_assoc]
  | 6 =>
    unfold foldTailFast
    simp only [foldRcmTail, forceNat_eq, hNA, hNM, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      show dLane * 2 = 2 * dLane by ring, show dLane * 3 = 3 * dLane by ring,
      show dLane * 4 = 4 * dLane by ring, show dLane * 5 = 5 * dLane by ring,
      show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl,
      show (1 : ℕ) + 3 = 4 by rfl, show (1 : ℕ) + 4 = 5 by rfl, Nat.add_assoc]
  | n + 7 => rfl

noncomputable def mkTreeParams (wBin : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | d + 1 =>
    let half := Nat.shiftLeft 1 d
    let bBits := Nat.mul 320 half
    (bBits, allBitsRaw bBits, Nat.mul wBin half) :: mkTreeParams wBin d

noncomputable def fTreeFast (P dLane remCnt wPass comb comb1 modP sMin sCap : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, sStart, bits =>
    if Nat.beq bits 0 then 0
    else
      forceNat (Nat.shiftLeft bits (Nat.mod sStart P)) fun bAl =>
        foldTailFast remCnt comb1 modP dLane wPass (Nat.mul dLane wPass) bAl (foldMainFast dLane comb modP wPass bAl)
  | (bBits, bMask, wHalf) :: rest, B, sStart, bits =>
    if Nat.beq bits 0 then 0
    else
      forceNat (Nat.land B bMask) fun BL =>
      forceNat (Nat.max sMin (minRaw (slotOfRaw (Nat.shiftRight BL (Nat.sub bBits 320))) sCap)) fun sMid =>
      let nL := Nat.sub sMid sStart
      let rL := fTreeFast P dLane remCnt wPass comb comb1 modP sMin sCap rest BL sStart (Nat.land bits (allBitsRaw nL))
      let rR := fTreeFast P dLane remCnt wPass comb comb1 modP sMin sCap rest (Nat.shiftRight B bBits) sMid (Nat.shiftRight bits nL)
      Nat.add rL (Nat.shiftLeft rR wHalf)

theorem fTreeFast_eq {qEff dLane kMain remCnt nRep wBin sMin sCap : ℕ}
    (hq : 0 < qEff) (hd2 : 2 ≤ dLane) (hk0 : 0 < kMain)
    (hrem : dLane * kMain + remCnt = 2 * qEff)
    (hwBin : dLane * (2 * qEff) ≤ wBin)
    (hrep : (2 ^ dLane - 2) * (2 * qEff) + 2 * qEff ≤ 2 * qEff * 2 ^ nRep)
    {E : ℕ → ℕ} (hE64 : ∀ k < 512, E k < 2 ^ 64)
    (hE_mono : ∀ k1 k2, k1 ≤ k2 → k2 < 512 → E k1 ≤ E k2) :
    let P := 2 * qEff
    let wPass := dLane * kMain
    let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
    let comb1 := repK nRep 1 P
    let clamp := fun e => max sMin (min (slotOf e) sCap)
    ∀ (d k0 sStart bits : ℕ), k0 + 2 ^ d ≤ 512 → sStart ≤ clamp (E k0) →
      (∀ k < 2 ^ d, clamp (E (k0 + k)) - (if k = 0 then sStart else clamp (E (k0 + k - 1))) < (2 ^ dLane - 2) * P) →
      bits < 2 ^ (clamp (E (k0 + 2 ^ d - 1)) - sStart) →
      (∀ i < clamp (E (k0 + 2 ^ d - 1)) - sStart, bits.testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac) →
      fTreeFast P dLane remCnt wPass comb comb1 (2 ^ P - 1) sMin sCap (mkTreeParams wBin d)
        (packW 320 (2 ^ d) (fun k => E (k0 + k))) sStart bits =
      packW wBin (2 ^ d) (fun k =>
        packW dLane P (fun slot =>
          binSlotModCount (if k = 0 then sStart else clamp (E (k0 + k - 1)))
            (clamp (E (k0 + k))) qEff (rcmInv dLane kMain slot))) := by
  intro P wPass comb comb1 clamp d
  induction d with
  | zero =>
    intro k0 sStart bits _ hle hlen hbits_lt hbits_tb
    have hpk1 : packW 320 1 (fun k => E (k0 + k)) = E k0 := by simp [packW]
    simp only [Nat.pow_zero, Nat.add_sub_cancel, hpk1, mkTreeParams, fTreeFast] at hbits_lt hbits_tb ⊢
    by_cases hb0 : bits = 0
    · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
      symm; simp only [packW, Finset.sum_range_one, pow_zero, Nat.mul_one, ite_true]
      apply Finset.sum_eq_zero; intro slot _
      have hz : binSlotModCount sStart (clamp (E k0)) qEff (rcmInv dLane kMain slot) = 0 := by
        unfold binSlotModCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hpair; obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
        have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge]; exact hpair.1)
        rw [Nat.zero_testBit] at htb; exact Bool.noConfusion htb
      simp [hz]
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
      rw [foldMainFast_eq, foldTailFast_eq]
      have hlen0 := hlen 0 (by decide); simp only [ite_true, Nat.add_zero] at hlen0
      have hfr := foldRcm_eq (nRep := nRep) hq rfl hd2 hk0 hrem hle hlen0 (by dsimp [P] at hlen0 ⊢; omega) hbits_lt hbits_tb
      simpa [packW, comb, comb1, wPass, P, show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl,
        show ∀ a b, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl,
        show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl] using hfr
  | succ r ih =>
    intro k0 sStart bits hk0 hle0 hlen hbits_lt hbits_tb
    have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    have hE320 : ∀ k < 2 ^ (r + 1), E (k0 + k) < 2 ^ 320 := fun k hk =>
      (hE64 (k0 + k) (by omega)).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    unfold mkTreeParams fTreeFast
    by_cases hb0 : bits = 0
    · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
      symm; unfold packW; apply Finset.sum_eq_zero; intro k hk; rw [Nat.mul_eq_zero]; left
      apply Finset.sum_eq_zero; intro slot _; rw [Nat.mul_eq_zero]; left
      have hk' := Finset.mem_range.mp hk
      unfold binSlotModCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hpair; obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
      have hge_s : sStart ≤ m := by
        by_cases hk0' : k = 0
        · simpa [hk0'] using hge
        · simp only [hk0', ite_false] at hge
          have hsm := slotOf_mono (hE_mono k0 (k0 + k - 1) (by omega) (by omega))
          dsimp [clamp] at hle0 hge; omega
      have hlt_e : m < clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
        have hsm := slotOf_mono (hE_mono (k0 + k) (k0 + 2 ^ (r + 1) - 1) (by omega) (by omega))
        dsimp [clamp] at hlt ⊢; omega
      have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge_s]; exact hpair.1)
      rw [Nat.zero_testBit] at htb; exact Bool.noConfusion htb
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
      have hSR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hLA : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      have hhalf : (1 : ℕ) <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      simp only [hNM, hNS, hSL, hSR, hLA, hhalf]
      have hsp := packW_split (w := 320) (A := 2 ^ r) (B := 2 ^ r) (f := fun k => E (k0 + k))
        (fun k hk => hE320 k (by omega))
      rw [← hpow2] at hsp
      have hBL : packW 320 (2 ^ (r + 1)) (fun k => E (k0 + k)) &&& allBitsRaw (320 * 2 ^ r) =
          packW 320 (2 ^ r) (fun k => E (k0 + k)) := by
        rw [allBitsRaw_eq, allBits_eq]; exact hsp.1
      have hBR : packW 320 (2 ^ (r + 1)) (fun k => E (k0 + k)) >>> (320 * 2 ^ r) =
          packW 320 (2 ^ r) (fun k => E (k0 + 2 ^ r + k)) := by
        rw [hsp.2]; unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [Nat.add_assoc]
      have hlastL : packW 320 (2 ^ r) (fun k => E (k0 + k)) >>> (320 * 2 ^ r - 320) =
          E (k0 + 2 ^ r - 1) := by
        have hsub : 320 * 2 ^ r - 320 = 320 * (2 ^ r - 1) := by rw [Nat.mul_sub, Nat.mul_one]
        rw [hsub]
        set N0 := packW 320 (2 ^ r) (fun k => E (k0 + k))
        have hN0_lt : N0 < 2 ^ (320 * (2 ^ r - 1) + 320) := by
          have h1 : N0 < 2 ^ (320 * 2 ^ r) := packW_lt (w := 320) (L := 2 ^ r) (f := fun k => E (k0 + k)) (fun k hk => hE320 k (by omega))
          have h2 : 320 * (2 ^ r - 1) + 320 = 320 * 2 ^ r := by rw [Nat.mul_sub, Nat.mul_one]; omega
          rwa [h2]
        have hshr_lt : N0 >>> (320 * (2 ^ r - 1)) < 2 ^ 320 := by
          rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hN0_lt
        rw [← Nat.mod_eq_of_lt hshr_lt, ← Nat.and_two_pow_sub_one_eq_mod]
        rw [show k0 + 2 ^ r - 1 = k0 + (2 ^ r - 1) by omega]
        exact packW_get (w := 320) (L := 2 ^ r) (i := 2 ^ r - 1) (by omega) (fun k hk => hE320 k (by omega))
      rw [hBL, hBR, hlastL, slotOfRaw_eq, minRaw_eq]
      set sMid := clamp (E (k0 + 2 ^ r - 1))
      have hsMid_ge : sStart ≤ sMid := by
        have hsm := slotOf_mono (hE_mono k0 (k0 + 2 ^ r - 1) (by omega) (by omega))
        dsimp [sMid, clamp] at hle0 ⊢; omega
      have hsMid_le : sMid ≤ clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
        have hsm := slotOf_mono (hE_mono (k0 + 2 ^ r - 1) (k0 + 2 ^ (r + 1) - 1) (by omega) (by omega))
        dsimp [sMid, clamp]; omega
      have hsMid_leR : sMid ≤ clamp (E (k0 + 2 ^ r)) := by
        have hsm := slotOf_mono (hE_mono (k0 + 2 ^ r - 1) (k0 + 2 ^ r) (by omega) (by omega))
        dsimp [sMid, clamp]; omega
      have hbL_lt : bits &&& allBitsRaw (sMid - sStart) < 2 ^ (sMid - sStart) := by
        rw [allBitsRaw_eq]; exact subF_lt
      have hbL_tb : ∀ i < sMid - sStart, (bits &&& allBitsRaw (sMid - sStart)).testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac := fun i hi => by
        rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
        exact hbits_tb i (by omega)
      have hbR_lt : bits >>> (sMid - sStart) < 2 ^ (clamp (E (k0 + 2 ^ r + 2 ^ r - 1)) - sMid) := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
        rw [← pow_add, Nat.add_comm (sMid - sStart), show clamp (E (k0 + 2 ^ r + 2 ^ r - 1)) - sMid + (sMid - sStart) = clamp (E (k0 + 2 ^ (r + 1) - 1)) - sStart by rw [show k0 + 2 ^ r + 2 ^ r - 1 = k0 + 2 ^ (r + 1) - 1 by omega]; omega]
        exact hbits_lt
      have hbR_tb : ∀ i < clamp (E (k0 + 2 ^ r + 2 ^ r - 1)) - sMid, (bits >>> (sMid - sStart)).testBit i = true ↔ cutoff < (val6 0 (sMid + i)).minFac := fun i hi => by
        rw [Nat.testBit_shiftRight, hbits_tb (sMid - sStart + i) (by rw [show k0 + 2 ^ (r + 1) - 1 = k0 + 2 ^ r + 2 ^ r - 1 by omega]; omega),
          show sStart + (sMid - sStart + i) = sMid + i by omega]
      have hihL := ih k0 sStart (bits &&& allBitsRaw (sMid - sStart)) (by omega) hle0
        (fun k hk => hlen k (by omega)) hbL_lt hbL_tb
      have hihR := ih (k0 + 2 ^ r) sMid (bits >>> (sMid - sStart)) (by omega) hsMid_leR
        (fun k hk => by
          have h := hlen (2 ^ r + k) (by omega)
          by_cases hk0' : k = 0
          · subst hk0'; simp only [ite_true, Nat.add_zero] at h ⊢
            have hne : 2 ^ r ≠ 0 := by omega
            simp only [hne, ite_false] at h
            exact h
          · simp only [hk0', ite_false]
            have hne : 2 ^ r + k ≠ 0 := by omega
            simp only [hne, ite_false] at h
            rwa [show k0 + (2 ^ r + k) = k0 + 2 ^ r + k by omega] at h)
        hbR_lt hbR_tb
      rw [hihL, hihR]
      change packW wBin (2 ^ r) _ + (packW wBin (2 ^ r) _ <<< (wBin * 2 ^ r)) = _
      rw [packW_append, ← hpow2]
      unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      dsimp only; by_cases hkr : k < 2 ^ r
      · rw [if_pos hkr]
      · rw [if_neg hkr]; refine Finset.sum_congr rfl fun slot _ => congrArg (· * _) ?_
        by_cases hkeq : k - 2 ^ r = 0
        · have hkne : k ≠ 0 := by omega
          simp only [hkeq, hkne, ite_true, ite_false, Nat.add_zero]
          have : k = 2 ^ r := by omega
          subst this; rfl
        · have hkne : k ≠ 0 := by omega
          simp only [hkeq, hkne, ite_false]
          rw [show k0 + 2 ^ r + (k - 2 ^ r) = k0 + k by omega]



end TA31D
