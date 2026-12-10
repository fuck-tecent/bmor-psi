import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.ModCommon2

namespace O08DModCommon
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile

noncomputable section

/-! ### 1. Zero-`V-1` strict binders and `natOpsZ` -/

def bindZ {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (Nat.land n 0) (f n) fun _ => f n

theorem bindZ_eq {α : Type} (n : ℕ) (f : ℕ → α) : bindZ n f = f n := by
  unfold bindZ; change Nat.casesOn (n &&& 0) (f n) _ = f n; rw [Nat.and_zero]; rfl

def bindPZ {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  match p with | (a, b) => bindZ a fun a => bindZ b fun b => k (a, b)

theorem bindPZ_eq {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : bindPZ p k = k p := by
  cases p; unfold bindPZ; simp only [bindZ_eq]

def bindT3Z {α : Type} (t : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  match t with | (a, b, c) => bindZ a fun a => bindZ b fun b => bindZ c fun c => k a b c

theorem bindT3Z_eq {α : Type} (t : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) :
    bindT3Z t k = k t.1 t.2.1 t.2.2 := by
  rcases t with ⟨a, b, c⟩; unfold bindT3Z; simp only [bindZ_eq]

def natOpsZ (N : ℕ) : Ops ℕ where
  add a b := Nat.add a b
  neg a := sb N 0 a
  sub a b := sb N a b
  mul a b := md N (Nat.mul (md N a) (md N b))
  sq a := bindZ (md N a) fun z => md N (Nat.mul z z)
  red a := md N a
  bind x f := bindZ x f

theorem natGoodZ {N M : ℕ} (hM : M ∣ 2 ^ N) : Good (natOpsZ N) (fun x : ℕ => (x : ZMod M)) where
  add x y := by change ((x + y : ℕ) : ZMod M) = _; simp
  neg x := by simp [natOpsZ, sb_cast hM]
  sub x y := by simp [natOpsZ, sb_cast hM]
  mul x y := by simp only [natOpsZ]; change ((md N (md N x * md N y) : ℕ) : ZMod M) = _; simp [md_cast hM]
  sq x := by simp only [natOpsZ, bindZ_eq]; change ((md N (md N x * md N x) : ℕ) : ZMod M) = _; simp [md_cast hM]
  red x := by simp [natOpsZ, md_cast hM]
  bind x f := bindZ_eq x f

/-! ### 2. Chunked `fastLetZ` / `fastLetChunks` (zero `fastMasksAux`!) and split Lo/Hi finish -/

def fastLetZ (w x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, stripe, acc =>
    let wk := Nat.shiftLeft w k
    bindZ (Nat.shiftLeft stripe wk) fun sw =>
    bindZ (Nat.shiftLeft (Nat.land (Nat.shiftRight x wk) (Nat.sub sw stripe)) wk) fun u =>
    bindZ (Nat.add stripe sw) fun stripe' =>
    bindZ (Nat.add (Nat.shiftLeft acc 1) u) fun acc' =>
    fastLetZ w x k stripe' acc'

theorem fastLetZ_eq (w x : ℕ) : ∀ k stripe acc,
    fastLetZ w x k stripe acc = O08DStride4Fast.fastLet w x k stripe acc
  | 0, _, _ => rfl
  | k + 1, stripe, acc => by
    unfold fastLetZ O08DStride4Fast.fastLet
    simp only [bindZ_eq, bindN_eq]
    have hmul : acc <<< 1 = 2 * acc := by rw [Nat.shiftLeft_eq]; ring
    change fastLetZ w x k (stripe + (stripe <<< (w <<< k)))
      ((acc <<< 1) + (((x >>> (w <<< k)) &&& ((stripe <<< (w <<< k)) - stripe)) <<< (w <<< k))) = _
    rw [hmul]
    exact fastLetZ_eq w x k _ _

def fastLetChunks (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, off, x =>
    bindZ (fastLetZ 96 x d 1 0) fun r =>
    if off = 0 then r else Nat.add (Nat.mul off x) r
  | k + 2, off, x =>
    let n0 := Nat.shiftLeft 1 d
    let H := Nat.mul 96 n0
    bindZ (Nat.sub (Nat.shiftLeft 1 H) 1) fun M =>
    bindZ (Nat.land x M) fun x0 =>
    bindZ (fastLetZ 96 x0 d 1 0) fun r0 =>
    bindZ (if off = 0 then r0 else Nat.add (Nat.mul off x0) r0) fun s0 =>
    bindZ (fastLetChunks d (k + 1) (Nat.add off n0) (Nat.shiftRight x H)) fun sRest =>
    Nat.add s0 (Nat.shiftLeft sRest H)

private theorem land_mask96 (z s m : ℕ) :
    Nat.land (Nat.shiftRight z (96 * s)) (Nat.sub (Nat.shiftLeft 1 (96 * m)) 1) =
      packed 96 m (fun i => lane 96 (s + i) z) := by
  change (z >>> (96 * s)) &&& ((1 <<< (96 * m)) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
  exact extracted 96 s m z (by decide)

private theorem packed_of_lt96 {n x : ℕ} (hx : x < 2 ^ (96 * n)) :
    x = packed 96 n (fun i => lane 96 i x) := by
  have hx' : x < (2 ^ 96) ^ n := by rwa [← pow_mul]
  have hfit : Fits 96 n (fun i => lane 96 i x) := fun _ _ => Nat.mod_lt _ (by decide)
  apply extWord (by decide) hx' hfit
  intro i _; rfl

private theorem split_shl96 (a b : ℕ) (f : ℕ → ℕ) :
    Nat.add (packed 96 a f) (Nat.shiftLeft (packed 96 b (fun i => f (a + i))) (96 * a)) =
      packed 96 (a + b) f := by
  change _ + (_ <<< (96 * a)) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ (96 * a)), pow_mul]
  exact (O08DWords.split (2 ^ 96) a b f).symm

private theorem fastLet_packed96 (d n : ℕ) (hn : n ≤ 2 ^ d) (g : ℕ → ℕ) (hg : Fits 96 n g) :
    O08DStride4Fast.fastLet 96 (packed 96 n g) d 1 0 = packed 96 n (fun i => i * g i) := by
  rw [O08DStride4Fast.fastLet_eq 96 _ d (by decide), O08DIndexed.fast_eq d 96 _ (by decide)]
  exact O08DIndexed.weighted_length d 96 n (by decide) hn g hg

private theorem add_off_packed96 (n off : ℕ) (g : ℕ → ℕ) :
    (if off = 0 then packed 96 n (fun i => i * g i)
     else Nat.add (Nat.mul off (packed 96 n g)) (packed 96 n (fun i => i * g i))) =
      packed 96 n (fun i => (off + i) * g i) := by
  by_cases h0 : off = 0
  · subst h0; simp only [ite_true, Nat.zero_add]
  · rw [ite_eq_right h0]
    change off * packed 96 n g + packed 96 n (fun i => i * g i) = _
    rw [Nat.mul_comm off, pack_scale, pack_add]
    apply same_pack; intro i _; ring

private theorem fastLetChunks_packed (d : ℕ) : ∀ (c off x : ℕ),
    x < 2 ^ (96 * (c * 2 ^ d)) →
    fastLetChunks d c off x = packed 96 (c * 2 ^ d) (fun i => (off + i) * lane 96 i x)
  | 0, _, _, _ => by simp [fastLetChunks, packed, word]
  | 1, off, x, hx => by
    unfold fastLetChunks; simp only [bindZ_eq, fastLetZ_eq]
    have hx1 : x < 2 ^ (96 * 2 ^ d) := by simpa using hx
    have hxp : x = packed 96 (2 ^ d) (fun i => lane 96 i x) := packed_of_lt96 hx1
    have hfl : O08DStride4Fast.fastLet 96 x d 1 0 = packed 96 (2 ^ d) (fun i => i * lane 96 i x) := by
      conv_lhs => rw [hxp]
      exact fastLet_packed96 d (2 ^ d) le_rfl (fun i => lane 96 i x) (fun _ _ => Nat.mod_lt _ (by decide))
    rw [hfl]
    have ha := add_off_packed96 (2 ^ d) off (fun i => lane 96 i x)
    rw [← hxp] at ha
    simpa only [Nat.one_mul] using ha
  | k + 2, off, x, hx => by
    unfold fastLetChunks; simp only [bindZ_eq, fastLetZ_eq]
    have hn0 : Nat.shiftLeft 1 d = 2 ^ d := Nat.one_shiftLeft d
    have hmul_eq : Nat.mul 96 (Nat.shiftLeft 1 d) = 96 * 2 ^ d := by rw [hn0]; rfl
    have hx_split : x < 2 ^ (96 * (2 ^ d + (k + 1) * 2 ^ d)) := by
      simpa [Nat.succ_mul, Nat.add_comm] using hx
    have hx0 : Nat.land x (Nat.sub (Nat.shiftLeft 1 (96 * 2 ^ d)) 1) =
        packed 96 (2 ^ d) (fun i => lane 96 i x) := by
      have h := land_mask96 x 0 (2 ^ d)
      have hs : Nat.shiftRight x (96 * 0) = x := by change x >>> (96 * 0) = x; simp
      rw [hs] at h; simpa only [Nat.zero_add] using h
    have hxRest : Nat.shiftRight x (96 * 2 ^ d) < 2 ^ (96 * ((k + 1) * 2 ^ d)) := by
      change x >>> (96 * 2 ^ d) < _
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
          show 96 * ((k + 1) * 2 ^ d) + 96 * 2 ^ d = 96 * (2 ^ d + (k + 1) * 2 ^ d) by ring]
      exact hx_split
    have hlane_rest : ∀ i, lane 96 i (Nat.shiftRight x (96 * 2 ^ d)) = lane 96 (2 ^ d + i) x := fun i => by
      change lane 96 i (x >>> (96 * 2 ^ d)) = _
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show 96 * 2 ^ d + 96 * i = 96 * (2 ^ d + i) by ring]
    rw [hmul_eq, hn0, hx0]
    have hfl0 : O08DStride4Fast.fastLet 96 (packed 96 (2 ^ d) (fun i => lane 96 i x)) d 1 0 =
        packed 96 (2 ^ d) (fun i => i * lane 96 i x) :=
      fastLet_packed96 d (2 ^ d) le_rfl _ (fun _ _ => Nat.mod_lt _ (by decide))
    rw [hfl0, add_off_packed96 (2 ^ d) off (fun i => lane 96 i x)]
    have ih := fastLetChunks_packed d (k + 1) (Nat.add off (2 ^ d)) (Nat.shiftRight x (96 * 2 ^ d)) hxRest
    rw [ih]
    have hrest_eq : packed 96 ((k + 1) * 2 ^ d) (fun i => (Nat.add off (2 ^ d) + i) * lane 96 i (Nat.shiftRight x (96 * 2 ^ d))) =
        packed 96 ((k + 1) * 2 ^ d) (fun i => (off + (2 ^ d + i)) * lane 96 (2 ^ d + i) x) := by
      apply same_pack; intro i _
      rw [hlane_rest i]; change (off + 2 ^ d + i) * _ = _; rw [Nat.add_assoc]
    rw [hrest_eq, split_shl96 (2 ^ d) ((k + 1) * 2 ^ d) (fun i => (off + i) * lane 96 i x)]
    have hcnt : 2 ^ d + (k + 1) * 2 ^ d = (k + 2) * 2 ^ d := by ring
    rw [hcnt]

theorem fastLetChunks_eq {d c D x : ℕ} (hcd : c * 2 ^ d ≤ 2 ^ D) (hx : x < 2 ^ (96 * (c * 2 ^ d))) :
    fastLetChunks d c 0 x = O08DStride4Fast.fastLet 96 x D 1 0 := by
  rw [fastLetChunks_packed d c 0 x hx]
  have hxp : x = packed 96 (c * 2 ^ d) (fun i => lane 96 i x) := packed_of_lt96 hx
  conv_rhs => rw [hxp]
  rw [fastLet_packed96 D (c * 2 ^ d) hcd (fun i => lane 96 i x) (fun _ _ => Nat.mod_lt _ (by decide))]
  apply same_pack; intro i _; simp

private theorem cut_lt_pow (nd z : ℕ) : O08DStride4.cut 0 nd z < 2 ^ (96 * nd) := by
  rw [O08DStride4.cut_ok, pow_mul]
  exact O08DWords.word_bound (2 ^ 96) nd _ (by decide) (fun _ _ => Nat.mod_lt _ (by decide))

theorem sub_cut_ones_lt {nd M : ℕ} (hnd : nd + 1 ≤ M) (z cn : ℕ) :
    (O08DStride4.cut 0 nd z + Nat.shiftLeft (ones 96 nd) 56) - cn < 2 ^ (96 * M) := by
  have hc : O08DStride4.cut 0 nd z < 2 ^ (96 * nd) := cut_lt_pow nd z
  have ho : Nat.shiftLeft (ones 96 nd) 56 < 2 ^ (96 * nd + 56) := by
    change (ones 96 nd <<< 56) < _
    rw [Nat.shiftLeft_eq, ones_eq 96 nd (by decide), pow_add, pow_mul]
    exact Nat.mul_lt_mul_of_pos_right
      (O08DWords.word_bound (2 ^ 96) nd (fun _ => 1) (by decide) (fun _ _ => (by decide : 1 < 2 ^ 96))) (by decide)
  have hsum : 2 ^ (96 * nd) + 2 ^ (96 * nd + 56) ≤ 2 ^ (96 * (nd + 1)) := by
    rw [show 96 * (nd + 1) = 96 * nd + 96 by ring, pow_add, pow_add]
    have h56 : 1 + 2 ^ 56 ≤ 2 ^ 96 := by decide
    have hpos : 0 < 2 ^ (96 * nd) := Nat.two_pow_pos _
    nlinarith
  have hle : 2 ^ (96 * (nd + 1)) ≤ 2 ^ (96 * M) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 96 hnd)
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.add_lt_add hc ho).trans_le (hsum.trans hle))

def unpackWinZ (m offHi shR w : ℕ) : ℕ × ℕ × ℕ :=
  bindZ (Nat.shiftRight w (Nat.mul 24 shR)) fun r =>
  bindZ (Nat.shiftLeft r (Nat.mul 24 offHi)) fun z =>
  bindZ (Nat.land z m) fun f0 =>
  bindZ (Nat.land (Nat.shiftRight z 24) m) fun f1 =>
  bindZ (Nat.land (Nat.shiftRight z 48) m) fun f2 =>
  bindZ (Nat.land (Nat.shiftRight z 72) m) fun f3 =>
  (f0, Nat.add (Nat.add f0 f1) (Nat.add f2 f3), Nat.add f1 (Nat.add (Nat.mul 2 f2) (Nat.mul 3 f3)))

theorem unpackWinZ_eq (m offHi shR w : ℕ) : unpackWinZ m offHi shR w = unpackWin m offHi shR w := by
  unfold unpackWinZ unpackWin; simp only [bindZ_eq, bindN_eq]

def winPartsZ (nd f0 sv delta : ℕ) : ℕ × ℕ × ℕ :=
  let blks := nd + 1
  bindZ (O08DStride4Fast.prefixLet blks sv) fun p =>
  bindZ (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft p 96) f0)) fun c =>
  bindZ (O08DStride4.cut 0 nd (Nat.shiftLeft (O08DStride4Fast.prefixLet blks delta) 96)) fun off =>
  bindZ (O08DStride4.cut 0 nd (Nat.shiftLeft (O08DStride4Fast.prefixLet blks p) 96)) fun sec =>
  (c, off, sec)

theorem winPartsZ_eq (nd f0 sv delta : ℕ) : winPartsZ nd f0 sv delta = winParts nd f0 sv delta := by
  unfold winPartsZ winParts; simp only [bindZ_eq, bindN_eq]

def finishLeafWinLoG (nd b0 orig l2 l4 l6 biasLo m96 ones96 ramp96 : ℕ) (flFn : ℕ → ℕ) (lw : LeafWin) : ℕ :=
  let B56 := Nat.shiftLeft ones96 56
  bindT3Z (unpackWinZ m96 ((2 * orig + 0) - b0) (min l2 (b0 - (2 * orig + 0)) - min l2 (b0 - (2 * orig + 2))) lw.w2) fun fU2 sU2 dU2 =>
  bindT3Z (unpackWinZ m96 ((3 * orig + 3) - b0) 0 lw.w3) fun fL3 sL3 dL3 =>
  bindT3Z (unpackWinZ m96 ((4 * orig + 0) - b0) (min l4 (b0 - (4 * orig + 0)) - min l4 (b0 - (4 * orig + 4))) lw.w4) fun fU4 sU4 dU4 =>
  bindT3Z (unpackWinZ m96 ((5 * orig + 5) - b0) 0 lw.w5) fun fL5 sL5 dL5 =>
  bindT3Z (unpackWinZ m96 ((6 * orig + 0) - b0) (min l6 (b0 - (6 * orig + 0)) - min l6 (b0 - (6 * orig + 6))) lw.w6) fun fU6 sU6 dU6 =>
  bindT3Z (unpackWinZ m96 ((7 * orig + 7) - b0) 0 lw.w7) fun fL7 sL7 dL7 =>
  bindT3Z (winPartsZ nd (140 * fL3 + 84 * fL5 + 60 * fL7) (140 * sL3 + 84 * sL5 + 60 * sL7) (140 * dL3 + 84 * dL5 + 60 * dL7)) fun cpLo opLo spLo =>
  bindT3Z (winPartsZ nd (210 * fU2 + 105 * fU4 + 70 * fU6) (210 * sU2 + 105 * sU4 + 70 * sU6) (210 * dU2 + 105 * dU4 + 70 * dU6)) fun cnLo onLo snLo =>
  bindZ (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) (sL3 + sL5 + sL7 + sU2 + sU4 + sU6)) 96) (fL3 + fL5 + fL7 + fU2 + fU4 + fU6))) fun cExLo =>
  bindZ (flFn ((cpLo + B56) - cnLo)) fun flLo =>
  let N := 96 * nd
  let loP := lw.scLoP * ones96 + b0 * cpLo + 4 * flLo + opLo + 4 * snLo
  let loN := lw.scLoN * ones96 + b0 * cnLo + (Nat.shiftLeft ramp96 58) + onLo + 4 * spLo + 420 * cExLo
  md N (sb N (sb N loP loN) biasLo)

def finishLeafWinHiG (nd b0 orig l3 l5 l7 biasHi m96 ones96 ramp96 : ℕ) (flFn : ℕ → ℕ) (lw : LeafWin) : ℕ :=
  let B56 := Nat.shiftLeft ones96 56
  bindT3Z (unpackWinZ m96 ((2 * orig + 2) - b0) 0 lw.w2) fun fL2 sL2 dL2 =>
  bindT3Z (unpackWinZ m96 ((3 * orig + 0) - b0) (min l3 (b0 - (3 * orig + 0)) - min l3 (b0 - (3 * orig + 3))) lw.w3) fun fU3 sU3 dU3 =>
  bindT3Z (unpackWinZ m96 ((4 * orig + 4) - b0) 0 lw.w4) fun fL4 sL4 dL4 =>
  bindT3Z (unpackWinZ m96 ((5 * orig + 0) - b0) (min l5 (b0 - (5 * orig + 0)) - min l5 (b0 - (5 * orig + 5))) lw.w5) fun fU5 sU5 dU5 =>
  bindT3Z (unpackWinZ m96 ((6 * orig + 6) - b0) 0 lw.w6) fun fL6 sL6 dL6 =>
  bindT3Z (unpackWinZ m96 ((7 * orig + 0) - b0) (min l7 (b0 - (7 * orig + 0)) - min l7 (b0 - (7 * orig + 7))) lw.w7) fun fU7 sU7 dU7 =>
  bindT3Z (winPartsZ nd (140 * fU3 + 84 * fU5 + 60 * fU7) (140 * sU3 + 84 * sU5 + 60 * sU7) (140 * dU3 + 84 * dU5 + 60 * dU7)) fun cpHi opHi spHi =>
  bindT3Z (winPartsZ nd (210 * fL2 + 105 * fL4 + 70 * fL6) (210 * sL2 + 105 * sL4 + 70 * sL6) (210 * dL2 + 105 * dL4 + 70 * dL6)) fun cnHi onHi snHi =>
  bindZ (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) (sU3 + sU5 + sU7 + sL2 + sL4 + sL6)) 96) (fU3 + fU5 + fU7 + fL2 + fL4 + fL6))) fun cExHi =>
  bindZ (flFn ((cpHi + B56) - cnHi)) fun flHi =>
  let N := 96 * nd
  let hiP := lw.scHiP * ones96 + b0 * cpHi + 4 * flHi + opHi + 4 * snHi + 420 * cExHi
  let hiN := lw.scHiN * ones96 + b0 * cnHi + (Nat.shiftLeft ramp96 58) + onHi + 4 * spHi
  md N (sb N (sb N hiP hiN) biasHi)

theorem finishLeafWinLoG_eq {nd d M b0 orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 : ℕ}
    {flFn : ℕ → ℕ} (hnd : nd + 1 ≤ M) (hones : ones96 = ones 96 nd)
    (hfl : ∀ z < 2 ^ (96 * M), flFn z = O08DStride4Fast.fastLet 96 z d 1 0) (lw : LeafWin) :
    finishLeafWinLoG nd b0 orig l2 l4 l6 biasLo m96 ones96 ramp96 flFn lw =
      (finishLeafWinG nd b0 orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 (fastMasksAux 96 d 1) lw).1 := by
  unfold finishLeafWinLoG finishLeafWinG
  simp only [bindT3Z_eq, bindT3_eq, bindZ_eq, bindN_eq, unpackWinZ_eq, winPartsZ_eq, fastApply_eq]
  have hcp : ∀ f0 sv dl, (winParts nd f0 sv dl).1 =
      O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) sv) 96) f0) :=
    fun _ _ _ => by unfold winParts; simp only [bindN_eq]
  rw [hfl _ (by rw [hcp, hones]; exact sub_cut_ones_lt hnd _ _)]

theorem finishLeafWinHiG_eq {nd d M b0 orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 : ℕ}
    {flFn : ℕ → ℕ} (hnd : nd + 1 ≤ M) (hones : ones96 = ones 96 nd)
    (hfl : ∀ z < 2 ^ (96 * M), flFn z = O08DStride4Fast.fastLet 96 z d 1 0) (lw : LeafWin) :
    finishLeafWinHiG nd b0 orig l3 l5 l7 biasHi m96 ones96 ramp96 flFn lw =
      (finishLeafWinG nd b0 orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 (fastMasksAux 96 d 1) lw).2 := by
  unfold finishLeafWinHiG finishLeafWinG
  simp only [bindT3Z_eq, bindT3_eq, bindZ_eq, bindN_eq, unpackWinZ_eq, winPartsZ_eq, fastApply_eq]
  have hcp : ∀ f0 sv dl, (winParts nd f0 sv dl).1 =
      O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) sv) 96) f0) :=
    fun _ _ _ => by unfold winParts; simp only [bindN_eq]
  rw [hfl _ (by rw [hcp, hones]; exact sub_cut_ones_lt hnd _ _)]

/-! ### 3. Zero-`V-1` `lowSMZ`/`lowPairZ`, `LevelWin`, `LeafWinB`, `extractK1G`/`extractKG`, `merge*` -/

def lowSMZ (mLow cutN raw : ℕ) : ℕ × ℕ :=
  if cutN = 0 then (0, 0) else
  let u := (1 <<< 96) - 1
  let uu := u * u
  bindZ (Nat.land raw (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 cutN)) 1)) fun xl =>
  bindZ (Nat.mod (Nat.land xl mLow) uu) fun a0 =>
  bindZ (Nat.mod (Nat.land (Nat.shiftRight xl 24) mLow) uu) fun a1 =>
  bindZ (Nat.mod (Nat.land (Nat.shiftRight xl 48) mLow) uu) fun a2 =>
  bindZ (Nat.mod (Nat.land (Nat.shiftRight xl 72) mLow) uu) fun a3 =>
  bindZ (Nat.mod a0 u) fun s0 => bindZ (Nat.mod a1 u) fun s1 =>
  bindZ (Nat.mod a2 u) fun s2 => bindZ (Nat.mod a3 u) fun s3 =>
  let q0 := a0 / u; let q1 := a1 / u; let q2 := a2 / u; let q3 := a3 / u
  ((s0 + s1) + (s2 + s3), 4 * ((q0 + q1) + (q2 + q3)) + (s1 + (2 * s2 + 3 * s3)))

theorem lowSMZ_eq (mLow cutN raw : ℕ) : lowSMZ mLow cutN raw = lowSM mLow cutN raw := by
  unfold lowSMZ lowSM; by_cases h : cutN = 0
  · simp [h]
  · simp only [h, ite_false, bindZ_eq, bindN_eq]

def lowPairZ (mLow o k n b0 raw : ℕ) : ℕ × ℕ :=
  let cutL := min n (b0 - (o + k))
  let cutU := min n (b0 - o)
  bindPZ (lowSMZ mLow cutL raw) fun sm =>
  let extra := cutU - cutL
  bindPZ (if extra = 0 then sm else addExtra extra cutL (Nat.shiftRight raw (Nat.mul 24 cutL)) sm.1 sm.2) fun smU =>
  (o * sm.1 + sm.2, (o + k) * smU.1 + smU.2)

theorem lowPairZ_eq (mLow o k n b0 raw : ℕ) : lowPairZ mLow o k n b0 raw = lowPair mLow o k n b0 raw := by
  unfold lowPairZ lowPair; simp only [bindPZ_eq, bindP_eq, lowSMZ_eq]

structure LevelWin where
  cL : ℕ
  cU : ℕ
  w : ℕ

def bindL1 {α : Type} (lw : LevelWin) (k : LevelWin → α) : α :=
  match lw with
  | ⟨a, b, w⟩ => bindZ a fun a => bindZ b fun b => bindZ w fun w => k ⟨a, b, w⟩

theorem bindL1_eq {α : Type} (lw : LevelWin) (k : LevelWin → α) : bindL1 lw k = k lw := by
  cases lw; unfold bindL1; simp only [bindZ_eq]

def zeroL1 : LevelWin := ⟨0, 0, 0⟩
def getL1 : List LevelWin → ℕ → LevelWin
  | [], _ => zeroL1
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getL1 xs n

structure LeafWinB where
  c4L : ℕ
  c4U : ℕ
  c5L : ℕ
  c5U : ℕ
  c6L : ℕ
  c6U : ℕ
  c7L : ℕ
  c7U : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ
  w7 : ℕ

def bindLWB {α : Type} (b : LeafWinB) (k : LeafWinB → α) : α :=
  match b with
  | ⟨a4, b4, a5, b5, a6, b6, a7, b7, w4, w5, w6, w7⟩ =>
    bindZ a4 fun a4 => bindZ b4 fun b4 => bindZ a5 fun a5 => bindZ b5 fun b5 =>
    bindZ a6 fun a6 => bindZ b6 fun b6 => bindZ a7 fun a7 => bindZ b7 fun b7 =>
    bindZ w4 fun w4 => bindZ w5 fun w5 => bindZ w6 fun w6 => bindZ w7 fun w7 =>
    k ⟨a4, b4, a5, b5, a6, b6, a7, b7, w4, w5, w6, w7⟩

theorem bindLWB_eq {α : Type} (b : LeafWinB) (k : LeafWinB → α) : bindLWB b k = k b := by
  cases b; unfold bindLWB; simp only [bindZ_eq]

def extractK1G (b0 orig l1 mLow b1 z1 : ℕ) : ℕ × ℕ :=
  bindZ z1 fun z1 =>
  bindZ (md (24 * l1) (Nat.add b1 z1)) fun u1 =>
  lowPairZ mLow (1 * orig) 1 l1 b0 u1

def extractKG (b0 orig mLow winMask bk k lk zk : ℕ) : LevelWin :=
  bindZ zk fun zk =>
  bindZ (md (24 * lk) (Nat.add bk zk)) fun uk =>
  bindPZ (lowPairZ mLow (k * orig) k lk b0 uk) fun ck =>
  bindZ (sliceWin winMask b0 (k * orig) k lk uk) fun wk =>
  ⟨ck.1, ck.2, wk⟩

def extractLeafWinBG (b0 orig l4 l5 l6 l7 mLow winMask b4 b5 b6 b7 z4 z5 z6 z7 : ℕ) : LeafWinB :=
  bindZ z4 fun z4 => bindZ (md (24 * l4) (Nat.add b4 z4)) fun u4 =>
  bindZ z5 fun z5 => bindZ (md (24 * l5) (Nat.add b5 z5)) fun u5 =>
  bindZ z6 fun z6 => bindZ (md (24 * l6) (Nat.add b6 z6)) fun u6 =>
  bindZ z7 fun z7 => bindZ (md (24 * l7) (Nat.add b7 z7)) fun u7 =>
  bindPZ (lowPairZ mLow (4 * orig) 4 l4 b0 u4) fun c4 =>
  bindPZ (lowPairZ mLow (5 * orig) 5 l5 b0 u5) fun c5 =>
  bindPZ (lowPairZ mLow (6 * orig) 6 l6 b0 u6) fun c6 =>
  bindPZ (lowPairZ mLow (7 * orig) 7 l7 b0 u7) fun c7 =>
  bindZ (sliceWin winMask b0 (4 * orig) 4 l4 u4) fun w4 =>
  bindZ (sliceWin winMask b0 (5 * orig) 5 l5 u5) fun w5 =>
  bindZ (sliceWin winMask b0 (6 * orig) 6 l6 u6) fun w6 =>
  bindZ (sliceWin winMask b0 (7 * orig) 7 l7 u7) fun w7 =>
  ⟨c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, w4, w5, w6, w7⟩

def mergeSplit3 (c1 : ℕ × ℕ) (l2 l3 : LevelWin) (b : LeafWinB) : LeafWin :=
  { scLoP := 420 * c1.1 + 140 * l3.cL + 84 * b.c5L + 60 * b.c7L
    scLoN := 210 * l2.cU + 105 * b.c4U + 70 * b.c6U
    scHiP := 420 * c1.2 + 140 * l3.cU + 84 * b.c5U + 60 * b.c7U
    scHiN := 210 * l2.cL + 105 * b.c4L + 70 * b.c6L
    w2 := l2.w, w3 := l3.w, w4 := b.w4, w5 := b.w5, w6 := b.w6, w7 := b.w7 }

theorem mergeSplit3_extract_eq (b0 orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    mergeSplit3 (extractK1G b0 orig l1 mLow b1 z1)
      (extractKG b0 orig mLow winMask b2 2 l2 z2)
      (extractKG b0 orig mLow winMask b3 3 l3 z3)
      (extractLeafWinBG b0 orig l4 l5 l6 l7 mLow winMask b4 b5 b6 b7 z4 z5 z6 z7) =
    extractLeafWinG b0 orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 := by
  unfold mergeSplit3 extractK1G extractKG extractLeafWinBG extractLeafWinG
  simp only [bindZ_eq, bindPZ_eq, bindN_eq, bindP_eq, lowPairZ_eq]

def mergeLevels (c1 : ℕ × ℕ) (l2 l3 l4 l5 l6 l7 : LevelWin) : LeafWin :=
  { scLoP := 420 * c1.1 + 140 * l3.cL + 84 * l5.cL + 60 * l7.cL
    scLoN := 210 * l2.cU + 105 * l4.cU + 70 * l6.cU
    scHiP := 420 * c1.2 + 140 * l3.cU + 84 * l5.cU + 60 * l7.cU
    scHiN := 210 * l2.cL + 105 * l4.cL + 70 * l6.cL
    w2 := l2.w, w3 := l3.w, w4 := l4.w, w5 := l5.w, w6 := l6.w, w7 := l7.w }

theorem mergeLevels_extract_eq (b0 orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    mergeLevels (extractK1G b0 orig l1 mLow b1 z1)
      (extractKG b0 orig mLow winMask b2 2 l2 z2)
      (extractKG b0 orig mLow winMask b3 3 l3 z3)
      (extractKG b0 orig mLow winMask b4 4 l4 z4)
      (extractKG b0 orig mLow winMask b5 5 l5 z5)
      (extractKG b0 orig mLow winMask b6 6 l6 z6)
      (extractKG b0 orig mLow winMask b7 7 l7 z7) =
    extractLeafWinG b0 orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 := by
  unfold mergeLevels extractK1G extractKG extractLeafWinG
  simp only [bindZ_eq, bindPZ_eq, bindN_eq, bindP_eq, lowPairZ_eq]

theorem shl23_eq (a : ℕ) : Nat.shiftLeft a 23 = a * 2 ^ 23 := Nat.shiftLeft_eq a 23

theorem ones_shiftRight {N n : ℕ} (h : n ≤ N) :
    Nat.shiftRight (Nat.shiftLeft (ones 24 N) 23) (Nat.mul 24 (N - n)) = ones 24 n * 2 ^ 23 := by
  change ((ones 24 N <<< 23) >>> (24 * (N - n))) = _
  rw [← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases h23 : 23 ≤ k
  · have h1 : 23 ≤ 24 * (N - n) + k := by omega
    rw [decide_eq_true h23, decide_eq_true h1, Bool.true_and, Bool.true_and]
    rw [bit_ones (by decide : 0 < 24), bit_ones (by decide : 0 < 24)]
    have hdiv : (24 * (N - n) + k - 23) / 24 = (N - n) + (k - 23) / 24 := by omega
    have hmod : (24 * (N - n) + k - 23) % 24 = (k - 23) % 24 := by omega
    rw [hdiv, hmod]
    by_cases hlt : (k - 23) / 24 < n
    · have hltN : N - n + (k - 23) / 24 < N := by omega
      simp [hlt, hltN]
    · have hltN : ¬ (N - n + (k - 23) / 24 < N) := by omega
      simp [hlt, hltN]
  · rw [decide_eq_false h23, Bool.false_and]
    by_cases h1 : 23 ≤ 24 * (N - n) + k
    · rw [decide_eq_true h1, Bool.true_and, bit_ones (by decide : 0 < 24)]
      have hm : (24 * (N - n) + k - 23) % 24 ≠ 0 := by omega
      simp [hm]
    · rw [decide_eq_false h1, Bool.false_and]

/-! ### 4. Generic multi-stage addition chain steps -/

def step1 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t1 : X) (k : X → α) : α :=
  (o (n 1)).bind ((o (n 1)).red t1) fun v1 => k v1

theorem step1_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 : X)
    {M1 : ℕ} (h1 : M1 = 2 ^ n 1) (k : X → α) :
    ∃ v1 : X, c M1 v1 = c M1 t1 ^ 1 ∧ step1 o n t1 k = k v1 := by
  subst h1
  refine ⟨(o (n 1)).red t1, ?_, ?_⟩
  · rw [(hgood (n 1) (2 ^ n 1) dvd_rfl).red, pow_one]
  · unfold step1; exact (hgood (n 1) (2 ^ n 1) dvd_rfl).bind _ _

def step2 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t1 : X) (k : X → X → α) : α :=
  (o (n 2)).bind t1 fun t1 =>
  (o (n 2)).bind ((o (n 2)).sq t1) fun t2 =>
  (o (n 3)).bind ((o (n 3)).red t2) fun t2_3 =>
  k t2 t2_3

theorem step2_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 : X)
    {M2 : ℕ} (h2 : M2 = 2 ^ n 2) (k : X → X → α) :
    ∃ v2 t2_3 : X,
      c M2 v2 = c M2 t1 ^ 2 ∧
      (∀ M, M ∣ 2 ^ n 3 → c M t2_3 = c M t1 ^ 2) ∧
      step2 o n t1 k = k v2 t2_3 := by
  subst h2; rcases hn with ⟨_, h32, _, _, _, _⟩
  let v2 := (o (n 2)).sq t1
  let t2_3 := (o (n 3)).red v2
  have hv2 : ∀ M, M ∣ 2 ^ n 2 → c M v2 = c M t1 ^ 2 := fun M hM => by
    rw [(hgood (n 2) M hM).sq]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  refine ⟨v2, t2_3, hv2 _ dvd_rfl, fun M hM => ?_, by simp only [step2, hbind]; rfl⟩
  rw [(hgood (n 3) M hM).red, hv2 M (hM.trans (Nat.pow_dvd_pow 2 h32))]

def step3 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t1 t2_3 : X) (k : X → X → α) : α :=
  (o (n 3)).bind ((o (n 3)).red t1) fun t1_3 =>
  (o (n 3)).bind t2_3 fun t2_3 =>
  (o (n 3)).bind ((o (n 3)).mul t1_3 t2_3) fun t3 =>
  (o (n 5)).bind ((o (n 5)).red t3) fun t3_5 =>
  k t3 t3_5

theorem step3_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 t2_3 : X)
    (ht2 : ∀ M, M ∣ 2 ^ n 3 → c M t2_3 = c M t1 ^ 2)
    {M3 : ℕ} (h3 : M3 = 2 ^ n 3) (k : X → X → α) :
    ∃ v3 t3_5 : X,
      c M3 v3 = c M3 t1 ^ 3 ∧
      (∀ M, M ∣ 2 ^ n 5 → c M t3_5 = c M t1 ^ 3) ∧
      step3 o n t1 t2_3 k = k v3 t3_5 := by
  subst h3; rcases hn with ⟨_, _, h43, h54, _, _⟩
  let v3 := (o (n 3)).mul ((o (n 3)).red t1) t2_3
  let t3_5 := (o (n 5)).red v3
  have hv3 : ∀ M, M ∣ 2 ^ n 3 → c M v3 = c M t1 ^ 3 := fun M hM => by
    have hg := hgood (n 3) M hM
    rw [hg.mul, hg.red, ht2 M hM]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  refine ⟨v3, t3_5, hv3 _ dvd_rfl, fun M hM => ?_, by simp only [step3, hbind]; rfl⟩
  rw [(hgood (n 5) M hM).red, hv3 M (hM.trans (Nat.pow_dvd_pow 2 (h54.trans h43)))]

def step4 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t2_3 : X) (k : X → X → α) : α :=
  (o (n 4)).bind ((o (n 4)).red t2_3) fun t2_4 =>
  (o (n 4)).bind ((o (n 4)).sq t2_4) fun t4 =>
  (o (n 7)).bind ((o (n 7)).red t4) fun t4_7 =>
  k t4 t4_7

theorem step4_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 t2_3 : X)
    (ht2 : ∀ M, M ∣ 2 ^ n 3 → c M t2_3 = c M t1 ^ 2)
    {M4 : ℕ} (h4 : M4 = 2 ^ n 4) (k : X → X → α) :
    ∃ v4 t4_7 : X,
      c M4 v4 = c M4 t1 ^ 4 ∧
      (∀ M, M ∣ 2 ^ n 7 → c M t4_7 = c M t1 ^ 4) ∧
      step4 o n t2_3 k = k v4 t4_7 := by
  subst h4; rcases hn with ⟨_, _, h43, h54, h65, h76⟩
  let t2_4 := (o (n 4)).red t2_3
  let v4 := (o (n 4)).sq t2_4
  let t4_7 := (o (n 7)).red v4
  have ht24 : ∀ M, M ∣ 2 ^ n 4 → c M t2_4 = c M t1 ^ 2 := fun M hM => by
    rw [(hgood (n 4) M hM).red, ht2 M (hM.trans (Nat.pow_dvd_pow 2 h43))]
  have hv4 : ∀ M, M ∣ 2 ^ n 4 → c M v4 = c M t1 ^ 4 := fun M hM => by
    rw [(hgood (n 4) M hM).sq, ht24 M hM]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  refine ⟨v4, t4_7, hv4 _ dvd_rfl, fun M hM => ?_, by simp only [step4, hbind]; rfl⟩
  rw [(hgood (n 7) M hM).red, hv4 M (hM.trans (Nat.pow_dvd_pow 2 (h76.trans (h65.trans h54))))]

def step5 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t2_3 t3_5 : X) (k : X → α) : α :=
  (o (n 5)).bind ((o (n 5)).red t2_3) fun t2_5 =>
  (o (n 5)).bind t3_5 fun t3_5 =>
  (o (n 5)).bind ((o (n 5)).mul t2_5 t3_5) fun t5 =>
  k t5

theorem step5_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 t2_3 t3_5 : X)
    (ht2 : ∀ M, M ∣ 2 ^ n 3 → c M t2_3 = c M t1 ^ 2)
    (ht3 : ∀ M, M ∣ 2 ^ n 5 → c M t3_5 = c M t1 ^ 3)
    {M5 : ℕ} (h5 : M5 = 2 ^ n 5) (k : X → α) :
    ∃ v5 : X,
      c M5 v5 = c M5 t1 ^ 5 ∧
      step5 o n t2_3 t3_5 k = k v5 := by
  subst h5; rcases hn with ⟨_, _, h43, h54, _, _⟩
  let v5 := (o (n 5)).mul ((o (n 5)).red t2_3) t3_5
  have hv5 : c (2 ^ n 5) v5 = c (2 ^ n 5) t1 ^ 5 := by
    have hg := hgood (n 5) (2 ^ n 5) dvd_rfl
    rw [hg.mul, hg.red, ht2 _ (Nat.pow_dvd_pow 2 (h54.trans h43)), ht3 _ dvd_rfl]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  exact ⟨v5, hv5, by simp only [step5, hbind]; rfl⟩

def step67 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t3_5 t4_7 : X) (k : X → X → α) : α :=
  (o (n 6)).bind ((o (n 6)).red t3_5) fun t3_6 =>
  (o (n 6)).bind ((o (n 6)).sq t3_6) fun t6 =>
  (o (n 7)).bind ((o (n 7)).red t3_5) fun t3_7 =>
  (o (n 7)).bind t4_7 fun t4_7 =>
  (o (n 7)).bind ((o (n 7)).mul t3_7 t4_7) fun t7 =>
  k t6 t7

theorem step67_ex_poly {X : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 t3_5 t4_7 : X)
    (ht3 : ∀ M, M ∣ 2 ^ n 5 → c M t3_5 = c M t1 ^ 3)
    (ht4 : ∀ M, M ∣ 2 ^ n 7 → c M t4_7 = c M t1 ^ 4)
    {M6 M7 : ℕ} (h6 : M6 = 2 ^ n 6) (h7 : M7 = 2 ^ n 7) :
    ∃ v6 v7 : X,
      c M6 v6 = c M6 t1 ^ 6 ∧ c M7 v7 = c M7 t1 ^ 7 ∧
      ∀ {α : Type} (k : X → X → α), step67 o n t3_5 t4_7 k = k v6 v7 := by
  subst h6; subst h7; rcases hn with ⟨_, _, _, _, h65, h76⟩
  let v6 := (o (n 6)).sq ((o (n 6)).red t3_5)
  let v7 := (o (n 7)).mul ((o (n 7)).red t3_5) t4_7
  have hv6 : c (2 ^ n 6) v6 = c (2 ^ n 6) t1 ^ 6 := by
    have hg := hgood (n 6) (2 ^ n 6) dvd_rfl
    rw [hg.sq, hg.red, ht3 _ (Nat.pow_dvd_pow 2 h65)]; ring
  have hv7 : c (2 ^ n 7) v7 = c (2 ^ n 7) t1 ^ 7 := by
    have hg := hgood (n 7) (2 ^ n 7) dvd_rfl
    rw [hg.mul, hg.red, ht3 _ (Nat.pow_dvd_pow 2 (h76.trans h65)), ht4 _ dvd_rfl]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  exact ⟨v6, v7, hv6, hv7, fun k => by simp only [step67, hbind]; rfl⟩

def chain7B3 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t2_3 t3_5 : X)
    (k : X → X → X → X → α) : α :=
  (o (n 4)).bind ((o (n 4)).red t2_3) fun t2_4 =>
  (o (n 4)).bind ((o (n 4)).sq t2_4) fun t4 =>
  (o (n 5)).bind ((o (n 5)).red t2_4) fun t2_5 =>
  (o (n 5)).bind t3_5 fun t3_5 =>
  (o (n 5)).bind ((o (n 5)).mul t2_5 t3_5) fun t5 =>
  (o (n 6)).bind ((o (n 6)).red t3_5) fun t3_6 =>
  (o (n 6)).bind ((o (n 6)).sq t3_6) fun t6 =>
  (o (n 7)).bind ((o (n 7)).red t3_5) fun t3_7 =>
  (o (n 7)).bind ((o (n 7)).red t4) fun t4_7 =>
  (o (n 7)).bind ((o (n 7)).mul t3_7 t4_7) fun t7 =>
  k t4 t5 t6 t7

theorem chain7B3_ex_poly {X : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 t2_3 t3_5 : X)
    (ht2 : ∀ M, M ∣ 2 ^ n 3 → c M t2_3 = c M t1 ^ 2)
    (ht3 : ∀ M, M ∣ 2 ^ n 5 → c M t3_5 = c M t1 ^ 3)
    {M4 M5 M6 M7 : ℕ} (h4 : M4 = 2 ^ n 4) (h5 : M5 = 2 ^ n 5) (h6 : M6 = 2 ^ n 6) (h7 : M7 = 2 ^ n 7) :
    ∃ v4 v5 v6 v7 : X,
      c M4 v4 = c M4 t1 ^ 4 ∧ c M5 v5 = c M5 t1 ^ 5 ∧ c M6 v6 = c M6 t1 ^ 6 ∧ c M7 v7 = c M7 t1 ^ 7 ∧
      ∀ {α : Type} (k : X → X → X → X → α), chain7B3 o n t2_3 t3_5 k = k v4 v5 v6 v7 := by
  subst h4; subst h5; subst h6; subst h7
  rcases hn with ⟨_, _, h43, h54, h65, h76⟩
  let t2_4 := (o (n 4)).red t2_3
  have ht24 : ∀ M, M ∣ 2 ^ n 4 → c M t2_4 = c M t1 ^ 2 := fun M hM => by
    rw [(hgood (n 4) M hM).red, ht2 M (hM.trans (Nat.pow_dvd_pow 2 h43))]
  let v4 := (o (n 4)).sq t2_4
  let v5 := (o (n 5)).mul ((o (n 5)).red t2_4) t3_5
  let v6 := (o (n 6)).sq ((o (n 6)).red t3_5)
  let v7 := (o (n 7)).mul ((o (n 7)).red t3_5) ((o (n 7)).red v4)
  have hv4 : ∀ M, M ∣ 2 ^ n 4 → c M v4 = c M t1 ^ 4 := fun M hM => by
    rw [(hgood (n 4) M hM).sq, ht24 M hM]; ring
  have hv5 : c (2 ^ n 5) v5 = c (2 ^ n 5) t1 ^ 5 := by
    have hg := hgood (n 5) (2 ^ n 5) dvd_rfl
    rw [hg.mul, hg.red, ht24 _ (Nat.pow_dvd_pow 2 h54), ht3 _ dvd_rfl]; ring
  have hv6 : c (2 ^ n 6) v6 = c (2 ^ n 6) t1 ^ 6 := by
    have hg := hgood (n 6) (2 ^ n 6) dvd_rfl
    rw [hg.sq, hg.red, ht3 _ (Nat.pow_dvd_pow 2 h65)]; ring
  have hv7 : c (2 ^ n 7) v7 = c (2 ^ n 7) t1 ^ 7 := by
    have hg := hgood (n 7) (2 ^ n 7) dvd_rfl
    rw [hg.mul, hg.red, hg.red, ht3 _ (Nat.pow_dvd_pow 2 (h76.trans h65)),
        hv4 _ (Nat.pow_dvd_pow 2 (h76.trans (h65.trans h54)))]; ring
  have hbind : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x :=
    fun N {_} x f => (hgood N (2 ^ N) dvd_rfl).bind x f
  exact ⟨v4, v5, v6, v7, hv4 _ dvd_rfl, hv5, hv6, hv7, fun k => by simp only [chain7B3, hbind]; rfl⟩

/-! ### 5. Outer-algebra 2-way `sq` / 3-way `mul` splitters (`Qi`, `Qw`, `Quad`) -/

def qiSqRe {X : Type} (o : Ops X) (x : X × X) : X :=
  o.bind (o.add x.1 x.2) fun xp =>
  o.bind (o.sub x.1 x.2) fun xm =>
  o.mul xp xm

def qiSqIm {X : Type} (o : Ops X) (x : X × X) : X :=
  o.bind (o.mul x.1 x.2) fun b =>
  o.red (o.add b b)

theorem qiSq_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x : X × X) :
    (qiSqRe o x, qiSqIm o x) = (qiOps o).sq x := by
  unfold qiSqRe qiSqIm qiOps; simp only [h.bind]

def qiMulK1 {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.add x.1 x.2) fun x12 => o.mul y.1 x12

def qiMulK2 {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.sub y.2 y.1) fun y21 => o.mul x.1 y21

def qiMulFin {X : Type} (o : Ops X) (x y : X × X) (k1 k2 : X) : X × X :=
  o.bind (o.add y.1 y.2) fun y12 =>
  o.bind (o.mul x.2 y12) fun k3 =>
  (o.red (o.sub k1 k3), o.red (o.add k1 k2))

theorem qiMul_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x y : X × X) :
    qiMulFin o x y (qiMulK1 o x y) (qiMulK2 o x y) = (qiOps o).mul x y := by
  unfold qiMulFin qiMulK1 qiMulK2 qiOps; simp only [h.bind]

def qwSqRe {X : Type} (o : Ops X) (x : X × X) : X :=
  o.bind (o.sub x.1 x.2) fun xm =>
  o.bind (o.add x.1 x.2) fun xp =>
  o.mul xm xp

def qwSqIm {X : Type} (o : Ops X) (x : X × X) : X :=
  o.bind (o.sub (o.add x.1 x.1) x.2) fun x2m =>
  o.mul x.2 x2m

theorem qwSq_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x : X × X) :
    (qwSqRe o x, qwSqIm o x) = (qwOps o).sq x := by
  unfold qwSqRe qwSqIm qwOps; simp only [h.bind]

def qwMulP {X : Type} (o : Ops X) (x y : X × X) : X := o.mul x.1 y.1
def qwMulQ {X : Type} (o : Ops X) (x y : X × X) : X := o.mul x.2 y.2
def qwMulFin {X : Type} (o : Ops X) (x y : X × X) (p q : X) : X × X :=
  o.bind (o.add x.1 x.2) fun x12 =>
  o.bind (o.add y.1 y.2) fun y12 =>
  o.bind (o.mul x12 y12) fun r =>
  (o.red (o.sub p q), o.red (o.sub r (o.add p (o.add q q))))

theorem qwMul_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x y : X × X) :
    qwMulFin o x y (qwMulP o x y) (qwMulQ o x y) = (qwOps o).mul x y := by
  unfold qwMulFin qwMulP qwMulQ qwOps; simp only [h.bind]

def quadSqRe {X : Type} (o : Ops X) (mulD : X → X) (x : X × X) : X :=
  o.bind (o.sq x.1) fun p =>
  o.bind (o.sq x.2) fun q =>
  o.red (o.add p (mulD q))

def quadSqIm {X : Type} (o : Ops X) (x : X × X) : X :=
  o.bind (o.mul x.1 x.2) fun m =>
  o.red (o.add m m)

theorem quadSq_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (mulD : X → X) (x : X × X) :
    (quadSqRe o mulD x, quadSqIm o x) = (quadOps o mulD).sq x := by
  unfold quadSqRe quadSqIm quadOps; simp only [h.bind]

def quadMulP {X : Type} (o : Ops X) (x y : X × X) : X := o.mul x.1 y.1
def quadMulQ {X : Type} (o : Ops X) (x y : X × X) : X := o.mul x.2 y.2
def quadMulFin {X : Type} (o : Ops X) (mulD : X → X) (x y : X × X) (p q : X) : X × X :=
  o.bind (o.add x.1 x.2) fun x12 =>
  o.bind (o.add y.1 y.2) fun y12 =>
  o.bind (o.mul x12 y12) fun r =>
  (o.red (o.add p (mulD q)), o.red (o.sub r (o.add p q)))

theorem quadMul_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (mulD : X → X) (x y : X × X) :
    quadMulFin o mulD x y (quadMulP o x y) (quadMulQ o x y) = (quadOps o mulD).mul x y := by
  unfold quadMulFin quadMulP quadMulQ quadOps; simp only [h.bind]

def qiMulRe {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.1) fun a => o.bind (o.mul x.2 y.2) fun b => o.red (o.sub a b)

def qiMulIm {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.2) fun a => o.bind (o.mul x.2 y.1) fun b => o.red (o.add a b)

theorem qiMulReIm_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x y : X × X) :
    castI c (qiMulRe o x y, qiMulIm o x y) = castI c x * castI c y := by
  ext
  · simp [castI, qiMulRe, h.bind, h.red, h.sub, h.mul]; ring
  · simp [castI, qiMulIm, h.bind, h.red, h.add, h.mul]

def qwMulRe {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.1) fun a => o.bind (o.mul x.2 y.2) fun b => o.red (o.sub a b)

def qwMulIm {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.2) fun a => o.bind (o.sub y.1 y.2) fun y12 =>
  o.bind (o.mul x.2 y12) fun b => o.red (o.add a b)

theorem qwMulReIm_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (x y : X × X) :
    castW c (qwMulRe o x y, qwMulIm o x y) = castW c x * castW c y := by
  ext
  · simp [castW, qwMulRe, h.bind, h.red, h.sub, h.mul]; ring
  · simp [castW, qwMulIm, h.bind, h.red, h.sub, h.add, h.mul]; ring

def quadMulRe {X : Type} (o : Ops X) (mulD : X → X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.1) fun a => o.bind (o.mul x.2 y.2) fun b => o.red (o.add a (mulD b))

def quadMulIm {X : Type} (o : Ops X) (x y : X × X) : X :=
  o.bind (o.mul x.1 y.2) fun a => o.bind (o.mul x.2 y.1) fun b => o.red (o.add a b)

theorem quadMulReIm_cast {X Y : Type} [CommRing Y] {d : Y} {o : Ops X} {mulD : X → X} {c : X → Y}
    (h : Good o c) (hd : ∀ z, c (mulD z) = d * c z) (x y : X × X) :
    castQuad (d := d) c (quadMulRe o mulD x y, quadMulIm o x y) = castQuad (d := d) c x * castQuad (d := d) c y := by
  ext
  · simp [castQuad, quadMulRe, h.bind, h.red, h.add, h.mul, hd]; ring
  · simp [castQuad, quadMulIm, h.bind, h.red, h.add, h.mul]

/-! ### 6. Additional helpers: `rampChunks_eq`, `sliceWin_of_base`, `cubic` splitters, and `CycP` schoolbook -/

theorem rampChunks_eq {nd d c D : ℕ} (hnd : nd ≤ c * 2 ^ d) (hcd : c * 2 ^ d ≤ 2 ^ D) :
    fastLetChunks d c 0 (ones 96 nd) = fastApply (ones 96 nd) (fastMasksAux 96 D 1) 0 := by
  have hlt : ones 96 nd < 2 ^ (96 * (c * 2 ^ d)) := by
    rw [ones_eq 96 nd (by decide), pow_mul]
    have h1 : packed 96 nd (fun _ => 1) < (2 ^ 96) ^ nd :=
      O08DWords.word_bound (2 ^ 96) nd (fun _ => 1) (by decide) (fun _ _ => by decide)
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) hnd)
  rw [fastApply_eq, fastLetChunks_eq hcd hlt]

theorem sliceWin_of_base {W s0 s raw : ℕ} (h1 : s0 ≤ s) (h2 : s - s0 ≤ 4) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight raw (Nat.mul 24 s0))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (W + 4))) 1)) (Nat.mul 24 (s - s0)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1) =
    Nat.land (Nat.shiftRight raw (Nat.mul 24 s)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1) := by
  change (((raw >>> (24 * s0)) &&& ((1 <<< (24 * (W + 4))) - 1)) >>> (24 * (s - s0))) &&& ((1 <<< (24 * W)) - 1) =
    (raw >>> (24 * s)) &&& ((1 <<< (24 * W)) - 1)
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 24 * W
  · have hk4 : 24 * (s - s0) + k < 24 * (W + 4) := by omega
    have hs : 24 * s0 + (24 * (s - s0) + k) = 24 * s + k := by omega
    simp [hk, hk4, hs]
  · simp [hk]

def cubicSq0 {X : Type} (o : Ops X) (mulD : X → X) (x : X × X × X) : X :=
  o.bind (o.sq x.1) fun s0 => o.bind (o.mul x.2.1 x.2.2) fun m12 => o.red (o.add s0 (mulD (o.add m12 m12)))

def cubicSq1 {X : Type} (o : Ops X) (mulD : X → X) (x : X × X × X) : X :=
  o.bind (o.mul x.1 x.2.1) fun m01 => o.bind (o.sq x.2.2) fun s2 => o.red (o.add (o.add m01 m01) (mulD s2))

def cubicSq2 {X : Type} (o : Ops X) (x : X × X × X) : X :=
  o.bind (o.mul x.1 x.2.2) fun m02 => o.bind (o.sq x.2.1) fun s1 => o.red (o.add (o.add m02 m02) s1)

theorem cubicSq_split {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) (mulD : X → X) (x : X × X × X) :
    (cubicSq0 o mulD x, cubicSq1 o mulD x, cubicSq2 o x) = (cubicOps o mulD).sq x := by
  unfold cubicSq0 cubicSq1 cubicSq2 cubicOps; simp only [h.bind]

def cubicMul0 {X : Type} (o : Ops X) (mulD : X → X) (x y : X × X × X) : X :=
  o.bind (o.mul x.1 y.1) fun p0 => o.bind (o.mul x.2.1 y.2.2) fun p12 =>
  o.bind (o.mul x.2.2 y.2.1) fun p21 => o.red (o.add p0 (mulD (o.add p12 p21)))

def cubicMul1 {X : Type} (o : Ops X) (mulD : X → X) (x y : X × X × X) : X :=
  o.bind (o.mul x.1 y.2.1) fun p01 => o.bind (o.mul x.2.1 y.1) fun p10 =>
  o.bind (o.mul x.2.2 y.2.2) fun p22 => o.red (o.add (o.add p01 p10) (mulD p22))

def cubicMul2 {X : Type} (o : Ops X) (x y : X × X × X) : X :=
  o.bind (o.mul x.1 y.2.2) fun p02 => o.bind (o.mul x.2.2 y.1) fun p20 =>
  o.bind (o.mul x.2.1 y.2.1) fun p11 => o.red (o.add (o.add p02 p20) p11)

theorem cubicMul_cast {X Y : Type} [CommRing Y] {d : Y} {o : Ops X} {mulD : X → X} {c : X → Y}
    (h : Good o c) (hd : ∀ z, c (mulD z) = d * c z) (x y : X × X × X) :
    castCubic (d := d) c (cubicMul0 o mulD x y, cubicMul1 o mulD x y, cubicMul2 o x y) =
      castCubic (d := d) c x * castCubic (d := d) c y := by
  apply CubicAlgebra.ext
  · simp [castCubic, cubicMul0, h.bind, h.red, h.add, h.mul, hd]
  · simp [castCubic, cubicMul1, h.bind, h.red, h.add, h.mul, hd]
  · simp [castCubic, cubicMul2, h.bind, h.red, h.add, h.mul]; ring

def polyMulNatAux (d : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let j := k - i
    if i ≤ k ∧ j < d then polyMulNatAux d a b k i (Nat.add acc (Nat.mul (a i) (b j)))
    else polyMulNatAux d a b k i acc

def polyMulNat (d : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  polyMulNatAux d a b k d 0

private theorem polyMulNatAux_eq (d : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ∀ m acc,
    polyMulNatAux d a b k m acc =
      acc + ∑ i ∈ range m, if i ≤ k ∧ k - i < d then a i * b (k - i) else 0
  | 0, acc => by simp [polyMulNatAux]
  | m + 1, acc => by
    unfold polyMulNatAux
    rw [Finset.sum_range_succ]
    by_cases hc : m ≤ k ∧ k - m < d
    · rw [ite_eq_left hc, ite_eq_left hc, polyMulNatAux_eq d a b k m]
      change (acc + a m * b (k - m)) + _ = _; ring
    · rw [ite_eq_right hc, ite_eq_right hc, polyMulNatAux_eq d a b k m]; ring

theorem polyMulNat_cast {d M : ℕ} (a b : ℕ → ℕ) (A B : CycP d (ZMod M))
    (ha : ∀ i (hi : i < d), (a i : ZMod M) = A.val ⟨i, hi⟩)
    (hb : ∀ i (hi : i < d), (b i : ZMod M) = B.val ⟨i, hi⟩) (k : ℕ) :
    ((polyMulNat d a b k : ℕ) : ZMod M) = CycP.polyMul A B k := by
  unfold polyMulNat CycP.polyMul
  rw [polyMulNatAux_eq, Nat.zero_add, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hid : i < d := mem_range.mp hi
  unfold CycP.coeffAt
  rw [dite_eq_left hid, ← ha i hid]
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik]
    by_cases hjd : k - i < d
    · rw [ite_eq_left ⟨hik, hjd⟩, dite_eq_left hjd, ← hb (k - i) hjd, Nat.cast_mul]
    · rw [ite_eq_right (fun h => hjd h.2), dite_eq_right hjd, Nat.cast_zero, mul_zero]
  · rw [ite_eq_right (fun h => hik h.1), ite_eq_right hik, Nat.cast_zero, mul_zero]

def polySqNatAux (d : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, diag, pairs => Nat.add diag (Nat.shiftLeft pairs 1)
  | i + 1, diag, pairs =>
    let j := k - i
    if i ≤ k ∧ j < d then
      if i < j then polySqNatAux d a k i diag (Nat.add pairs (Nat.mul (a i) (a j)))
      else if i = j then polySqNatAux d a k i (Nat.add diag (Nat.mul (a i) (a i))) pairs
      else polySqNatAux d a k i diag pairs
    else polySqNatAux d a k i diag pairs

def polySqNat (d : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  polySqNatAux d a k d 0 0

private theorem polySqNatAux_eq (d : ℕ) (a : ℕ → ℕ) (k : ℕ) : ∀ m diag pairs,
    polySqNatAux d a k m diag pairs =
      diag + 2 * pairs +
        (∑ i ∈ range m, if i ≤ k ∧ k - i < d ∧ i = k - i then a i * a i else 0) +
        2 * (∑ i ∈ range m, if i ≤ k ∧ k - i < d ∧ i < k - i then a i * a (k - i) else 0)
  | 0, diag, pairs => by
    unfold polySqNatAux; change diag + (pairs <<< 1) = _; rw [Nat.shiftLeft_eq]; simp; ring
  | m + 1, diag, pairs => by
    have hAdd : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
    have hMul : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
    unfold polySqNatAux
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hc : m ≤ k ∧ k - m < d
    · rw [ite_eq_left hc]
      by_cases hlt : m < k - m
      · have hne : m ≠ k - m := Nat.ne_of_lt hlt
        rw [ite_eq_left hlt, polySqNatAux_eq d a k m, ite_eq_right (fun h => hne h.2.2), ite_eq_left ⟨hc.1, hc.2, hlt⟩, hAdd, hMul]
        ring
      · rw [ite_eq_right hlt]
        by_cases heq : m = k - m
        · rw [ite_eq_left heq, polySqNatAux_eq d a k m, ite_eq_left ⟨hc.1, hc.2, heq⟩, ite_eq_right (fun h => hlt h.2.2), hAdd, hMul]
          ring
        · rw [ite_eq_right heq, polySqNatAux_eq d a k m, ite_eq_right (fun h => heq h.2.2), ite_eq_right (fun h => hlt h.2.2)]
          ring
    · rw [ite_eq_right hc, polySqNatAux_eq d a k m, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
      ring

theorem polySqNat_eq_polyMulNat (d : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    polySqNat d a k = polyMulNat d a a k := by
  unfold polySqNat polyMulNat
  rw [polySqNatAux_eq, polyMulNatAux_eq]; simp only [Nat.zero_add, mul_zero, add_zero]
  have hsplit : ∀ i, (if i ≤ k ∧ k - i < d then a i * a (k - i) else 0) =
      (if i ≤ k ∧ k - i < d ∧ i = k - i then a i * a i else 0) +
      (if i ≤ k ∧ k - i < d ∧ i < k - i then a i * a (k - i) else 0) +
      (if i ≤ k ∧ k - i < d ∧ k - i < i then a i * a (k - i) else 0) := fun i => by
    by_cases hc : i ≤ k ∧ k - i < d
    · rcases lt_trichotomy i (k - i) with hlt | heq | hgt
      · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_left ⟨hc.1, hc.2, hlt⟩, ite_eq_right (by omega)]; ring
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, heq⟩, ite_eq_right (by omega), ite_eq_right (by omega), ← heq]; ring
      · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hc.1, hc.2, hgt⟩]; ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym : (∑ i ∈ range d, if i ≤ k ∧ k - i < d ∧ k - i < i then a i * a (k - i) else 0) =
      ∑ i ∈ range d, if i ≤ k ∧ k - i < d ∧ i < k - i then a i * a (k - i) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun i => k - i) (fun j => k - j)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show k - (k - i) = i by omega, Nat.mul_comm]
  omega

def cycPMulCoord (N d : ℕ) (a b : ℕ → ℕ) (pD r : ℕ) : ℕ :=
  sb N (md N (Nat.add (polyMulNat d a b r) (polyMulNat d a b (Nat.add (Nat.add r d) 1)))) pD

def cycPSqCoord (N d : ℕ) (a : ℕ → ℕ) (pD r : ℕ) : ℕ :=
  sb N (md N (Nat.add (polySqNat d a r) (polySqNat d a (Nat.add (Nat.add r d) 1)))) pD

theorem cycPMulCoord_cast {N M d : ℕ} (hM : M ∣ 2 ^ N) (a b : ℕ → ℕ) (A B : CycP d (ZMod M))
    (ha : ∀ i (hi : i < d), (a i : ZMod M) = A.val ⟨i, hi⟩)
    (hb : ∀ i (hi : i < d), (b i : ZMod M) = B.val ⟨i, hi⟩) (r : Fin d) :
    ((cycPMulCoord N d a b (md N (polyMulNat d a b d)) r.val : ℕ) : ZMod M) = (A * B).val r := by
  unfold cycPMulCoord
  rw [CycP.mul_val, sb_cast hM, md_cast hM, md_cast hM]
  change (((polyMulNat d a b r.val + polyMulNat d a b (r.val + d + 1) : ℕ) : ZMod M)) - _ = _
  rw [Nat.cast_add, polyMulNat_cast a b A B ha hb, polyMulNat_cast a b A B ha hb, polyMulNat_cast a b A B ha hb]

theorem cycPSqCoord_cast {N M d : ℕ} (hM : M ∣ 2 ^ N) (a : ℕ → ℕ) (A : CycP d (ZMod M))
    (ha : ∀ i (hi : i < d), (a i : ZMod M) = A.val ⟨i, hi⟩) (r : Fin d) :
    ((cycPSqCoord N d a (md N (polySqNat d a d)) r.val : ℕ) : ZMod M) = (A ^ 2).val r := by
  rw [sq]; unfold cycPSqCoord
  rw [polySqNat_eq_polyMulNat, polySqNat_eq_polyMulNat, polySqNat_eq_polyMulNat]
  exact cycPMulCoord_cast hM a a A A ha ha r

def get10 (x : X10T ℕ) : ℕ → ℕ
  | 0 => x.1.1 | 1 => x.1.2.1 | 2 => x.1.2.2.1 | 3 => x.1.2.2.2.1 | 4 => x.1.2.2.2.2
  | 5 => x.2.1 | 6 => x.2.2.1 | 7 => x.2.2.2.1 | 8 => x.2.2.2.2.1 | _ => x.2.2.2.2.2

theorem get10_cast {M : ℕ} (x : X10T ℕ) (i : ℕ) (hi : i < 10) :
    (get10 x i : ZMod M) = (cast11 (fun z : ℕ => (z : ZMod M)) x).val ⟨i, hi⟩ := by
  interval_cases i <;> rfl

def get22 (x : X22T ℕ) : ℕ → ℕ
  | 0 => x.1.1.1 | 1 => x.1.1.2.1 | 2 => x.1.1.2.2.1 | 3 => x.1.1.2.2.2.1 | 4 => x.1.1.2.2.2.2
  | 5 => x.1.2.1 | 6 => x.1.2.2.1 | 7 => x.1.2.2.2.1 | 8 => x.1.2.2.2.2.1 | 9 => x.1.2.2.2.2.2.1 | 10 => x.1.2.2.2.2.2.2
  | 11 => x.2.1.1 | 12 => x.2.1.2.1 | 13 => x.2.1.2.2.1 | 14 => x.2.1.2.2.2.1 | 15 => x.2.1.2.2.2.2
  | 16 => x.2.2.1 | 17 => x.2.2.2.1 | 18 => x.2.2.2.2.1 | 19 => x.2.2.2.2.2.1 | 20 => x.2.2.2.2.2.2.1 | _ => x.2.2.2.2.2.2.2

theorem get22_cast {M : ℕ} (x : X22T ℕ) (i : ℕ) (hi : i < 22) :
    (get22 x i : ZMod M) = (cast23 (fun z : ℕ => (z : ZMod M)) x).val ⟨i, hi⟩ := by
  interval_cases i <;> rfl


private theorem coprime_mod_of_coprime {a m : ℕ} (h : a.Coprime m) : (a % m).Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  exact h

/-! ### 5. Cross-modulus character transfer (`q1, q2 | O08DLogShort.wheel ^ 6`, `f | q1`, `f | q2`) -/

private theorem sum_count_eq_tuples {q f B k i : ℕ} {bin : ℕ → ℕ}
    (G : GroupSpec q) (hq : q ∣ O08DLogShort.wheel ^ 6) (hf : f ∣ q) (g : ℕ → ℤ) :
    ∑ c ∈ range G.size, g (G.res c % f) * (count q B bin k (G.res c) i : ℤ) =
    ∑ t : O08DAtomTuples.Tuple B k,
      if O08DAtomTuples.index bin t = i then g (O08DAtomTuples.product t % f) else 0 := by
  classical
  have hc : ∀ c ∈ range G.size,
      g (G.res c % f) * (count q B bin k (G.res c) i : ℤ) =
      ∑ t : O08DAtomTuples.Tuple B k,
        if O08DAtomTuples.index bin t = i ∧ O08DAtomTuples.product t % q = G.res c then g (G.res c % f) else 0 := fun c hc_mem => by
    have hlt := G.res_lt c (mem_range.mp hc_mem)
    rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hc, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  by_cases hi : O08DAtomTuples.index bin t = i
  · rw [ite_eq_left hi]
    have hprod_w : (O08DAtomTuples.product t).Coprime O08DLogShort.wheel :=
      Nat.Coprime.prod_left fun idx _ => (t idx).prop.2
    have hprod_q : (O08DAtomTuples.product t).Coprime q :=
      coprime_of_dvd_wheel_six hq hprod_w
    have hmod_q : (O08DAtomTuples.product t % q).Coprime q :=
      coprime_mod_of_coprime hprod_q
    have hdl := G.dl_spec (O08DAtomTuples.product t % q) (Nat.mod_lt _ G.hq) hmod_q
    rw [Finset.sum_eq_single (G.dl (O08DAtomTuples.product t % q))]
    · rw [ite_eq_left ⟨hi, hdl.2.symm⟩, hdl.2, Nat.mod_mod_of_dvd _ hf]
    · intro c hc_mem hne
      rw [ite_eq_right]
      intro hcond
      exact hne (G.res_inj c (mem_range.mp hc_mem) _ hdl.1 (hcond.2.symm.trans hdl.2.symm))
    · intro hnot; exact absurd (mem_range.mpr hdl.1) hnot
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero; intro c _
    rw [ite_eq_right (fun h => hi h.1)]

private theorem sum_count_eq_of_dvd {q1 q2 f B k i : ℕ} {bin : ℕ → ℕ}
    (G1 : GroupSpec q1) (G2 : GroupSpec q2)
    (hq1 : q1 ∣ O08DLogShort.wheel ^ 6) (hq2 : q2 ∣ O08DLogShort.wheel ^ 6) (hf1 : f ∣ q1) (hf2 : f ∣ q2)
    (sgn1 sgn2 g : ℕ → ℤ)
    (hs1 : ∀ c < G1.size, sgn1 c = g (G1.res c % f))
    (hs2 : ∀ c < G2.size, sgn2 c = g (G2.res c % f)) :
    ∑ c ∈ range G1.size, sgn1 c * (count q1 B bin k (G1.res c) i : ℤ) =
    ∑ c ∈ range G2.size, sgn2 c * (count q2 B bin k (G2.res c) i : ℤ) := by
  have e1 : ∑ c ∈ range G1.size, sgn1 c * (count q1 B bin k (G1.res c) i : ℤ) =
      ∑ c ∈ range G1.size, g (G1.res c % f) * (count q1 B bin k (G1.res c) i : ℤ) :=
    Finset.sum_congr rfl fun c hc => by rw [hs1 c (mem_range.mp hc)]
  have e2 : ∑ c ∈ range G2.size, sgn2 c * (count q2 B bin k (G2.res c) i : ℤ) =
      ∑ c ∈ range G2.size, g (G2.res c % f) * (count q2 B bin k (G2.res c) i : ℤ) :=
    Finset.sum_congr rfl fun c hc => by rw [hs2 c (mem_range.mp hc)]
  rw [e1, e2, sum_count_eq_tuples G1 hq1 hf1 g, sum_count_eq_tuples G2 hq2 hf2 g]

private theorem sum_rowLoGen_eq_of_dvd {q1 q2 f B k j : ℕ} {bin : ℕ → ℕ}
    (G1 : GroupSpec q1) (G2 : GroupSpec q2)
    (hq1 : q1 ∣ O08DLogShort.wheel ^ 6) (hq2 : q2 ∣ O08DLogShort.wheel ^ 6) (hf1 : f ∣ q1) (hf2 : f ∣ q2)
    (sgn1 sgn2 g : ℕ → ℤ)
    (hs1 : ∀ c < G1.size, sgn1 c = g (G1.res c % f))
    (hs2 : ∀ c < G2.size, sgn2 c = g (G2.res c % f)) :
    ∑ c ∈ range G1.size, sgn1 c * (rowLoGen q1 B bin k (G1.res c) j : ℤ) =
    ∑ c ∈ range G2.size, sgn2 c * (rowLoGen q2 B bin k (G2.res c) j : ℤ) := by
  simp only [rowLoGen, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := range G2.size)]
  apply Finset.sum_congr rfl; intro i _
  have h := sum_count_eq_of_dvd (B := B) (bin := bin) (k := k) (i := i) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hmul := congrArg ((i : ℤ) * ·) h
  simp only [Finset.mul_sum] at hmul
  convert hmul using 2 <;> ring

private theorem sum_rowHiGen_eq_of_dvd {q1 q2 f B k j : ℕ} {bin : ℕ → ℕ}
    (G1 : GroupSpec q1) (G2 : GroupSpec q2)
    (hq1 : q1 ∣ O08DLogShort.wheel ^ 6) (hq2 : q2 ∣ O08DLogShort.wheel ^ 6) (hf1 : f ∣ q1) (hf2 : f ∣ q2)
    (sgn1 sgn2 g : ℕ → ℤ)
    (hs1 : ∀ c < G1.size, sgn1 c = g (G1.res c % f))
    (hs2 : ∀ c < G2.size, sgn2 c = g (G2.res c % f)) :
    ∑ c ∈ range G1.size, sgn1 c * (rowHiGen q1 B bin k (G1.res c) j : ℤ) =
    ∑ c ∈ range G2.size, sgn2 c * (rowHiGen q2 B bin k (G2.res c) j : ℤ) := by
  simp only [rowHiGen, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := range G2.size)]
  apply Finset.sum_congr rfl; intro i _
  have h := sum_count_eq_of_dvd (B := B) (bin := bin) (k := k) (i := i) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hmul := congrArg (((i + k : ℕ) : ℤ) * ·) h
  simp only [Finset.mul_sum] at hmul
  convert hmul using 2 <;> ring

theorem sum_shortGen_eq_of_dvd {q1 q2 f B j : ℕ} {bin : ℕ → ℕ}
    (G1 : GroupSpec q1) (G2 : GroupSpec q2)
    (hq1 : q1 ∣ O08DLogShort.wheel ^ 6) (hq2 : q2 ∣ O08DLogShort.wheel ^ 6) (hf1 : f ∣ q1) (hf2 : f ∣ q2)
    (sgn1 sgn2 g : ℕ → ℤ)
    (hs1 : ∀ c < G1.size, sgn1 c = g (G1.res c % f))
    (hs2 : ∀ c < G2.size, sgn2 c = g (G2.res c % f)) :
    (∑ c ∈ range G1.size, sgn1 c * shortLoGen q1 B bin (G1.res c) j =
     ∑ c ∈ range G2.size, sgn2 c * shortLoGen q2 B bin (G2.res c) j) ∧
    (∑ c ∈ range G1.size, sgn1 c * shortHiGen q1 B bin (G1.res c) j =
     ∑ c ∈ range G2.size, sgn2 c * shortHiGen q2 B bin (G2.res c) j) := by
  have hl1 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 1) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl2 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 2) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl3 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 3) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl4 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 4) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl5 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 5) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl6 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 6) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hl7 := sum_rowLoGen_eq_of_dvd (B := B) (bin := bin) (k := 7) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh1 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 1) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh2 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 2) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh3 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 3) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh4 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 4) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh5 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 5) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh6 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 6) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hh7 := sum_rowHiGen_eq_of_dvd (B := B) (bin := bin) (k := 7) (j := j) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2
  have hlin : ∀ (s : Finset ℕ) (a b1 b2 b3 b4 b5 b6 b7 : ℕ → ℤ),
      ∑ c ∈ s, a c * (420 * b1 c - 210 * b2 c + 140 * b3 c - 105 * b4 c + 84 * b5 c - 70 * b6 c + 60 * b7 c) =
      420 * (∑ c ∈ s, a c * b1 c) - 210 * (∑ c ∈ s, a c * b2 c) + 140 * (∑ c ∈ s, a c * b3 c) -
      105 * (∑ c ∈ s, a c * b4 c) + 84 * (∑ c ∈ s, a c * b5 c) - 70 * (∑ c ∈ s, a c * b6 c) +
      60 * (∑ c ∈ s, a c * b7 c) := fun s a b1 b2 b3 b4 b5 b6 b7 => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _; ring
  constructor
  · simp only [shortLoGen]
    rw [hlin, hlin, hl1, hh2, hl3, hh4, hl5, hh6, hl7]
  · simp only [shortHiGen]
    rw [hlin, hlin, hh1, hl2, hh3, hl4, hh5, hl6, hh7]

theorem sum_short_zmod_eq_of_dvd {q1 q2 f B M96 nodes : ℕ} {bin : ℕ → ℕ} {idxF : ℕ → ℕ}
    (G1 : GroupSpec q1) (G2 : GroupSpec q2)
    (hq1 : q1 ∣ O08DLogShort.wheel ^ 6) (hq2 : q2 ∣ O08DLogShort.wheel ^ 6) (hf1 : f ∣ q1) (hf2 : f ∣ q2)
    (sgn1 sgn2 g : ℕ → ℤ)
    (hs1 : ∀ c < G1.size, sgn1 c = g (G1.res c % f))
    (hs2 : ∀ c < G2.size, sgn2 c = g (G2.res c % f)) :
    (∑ c ∈ range G1.size, (sgn1 c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q1 B bin (G1.res c) (idxF i) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i =
     ∑ c ∈ range G2.size, (sgn2 c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q2 B bin (G2.res c) (idxF i) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) ∧
    (∑ c ∈ range G1.size, (sgn1 c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q1 B bin (G1.res c) (idxF i) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i =
     ∑ c ∈ range G2.size, (sgn2 c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q2 B bin (G2.res c) (idxF i) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) := by
  have hswap : ∀ (sz : ℕ) (a : ℕ → ℤ) (h : ℕ → ℕ → ℤ),
      (∑ c ∈ range sz, (a c : ZMod M96) * ∑ i ∈ range nodes, (h c i : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) =
      ∑ i ∈ range nodes, ((∑ c ∈ range sz, a c * h c i : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := fun sz a h => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [Int.cast_mul, mul_assoc]
  constructor
  · rw [hswap, hswap]
    apply Finset.sum_congr rfl; intro i _
    rw [(sum_shortGen_eq_of_dvd (B := B) (bin := bin) (j := idxF i) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2).1]
  · rw [hswap, hswap]
    apply Finset.sum_congr rfl; intro i _
    rw [(sum_shortGen_eq_of_dvd (B := B) (bin := bin) (j := idxF i) G1 G2 hq1 hq2 hf1 hf2 sgn1 sgn2 g hs1 hs2).2]

theorem count_eq_sum_dvd_list {q M B k a i : ℕ} {bin : ℕ → ℕ}
    (hM : M ∣ O08DLogShort.wheel ^ 6) (hM0 : 0 < M) (hdvd : q ∣ M) (rs : List ℕ)
    (hnd : rs.Nodup) (hlt : ∀ r ∈ rs, r < M)
    (hmem : ∀ r < M, r.Coprime M → (r % q = a % q ↔ r ∈ rs)) :
    count q B bin k a i = (rs.map fun r => count M B bin k r i).sum := by
  classical
  have hsum : (rs.map fun r => count M B bin k r i).sum =
      ∑ r ∈ rs.toFinset, count M B bin k r i := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum, count_tuples]
  simp_rw [count_tuples]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  have hprod_M : (O08DAtomTuples.product t).Coprime M :=
    coprime_of_dvd_wheel_six hM (Nat.Coprime.prod_left fun idx _ => (t idx).prop.2)
  have hmod_lt : O08DAtomTuples.product t % M < M := Nat.mod_lt _ hM0
  have hmod_cop : (O08DAtomTuples.product t % M).Coprime M := coprime_mod_of_coprime hprod_M
  have hmod_q : (O08DAtomTuples.product t % M) % q = O08DAtomTuples.product t % q :=
    Nat.mod_mod_of_dvd _ hdvd
  by_cases hi : O08DAtomTuples.index bin t = i ∧ O08DAtomTuples.product t % q = a % q
  · rw [ite_eq_left hi]
    have hrmem : O08DAtomTuples.product t % M ∈ rs.toFinset :=
      List.mem_toFinset.mpr ((hmem _ hmod_lt hmod_cop).mp (hmod_q.trans hi.2))
    rw [Finset.sum_eq_single (O08DAtomTuples.product t % M)]
    · rw [ite_eq_left ⟨hi.1, (Nat.mod_eq_of_lt hmod_lt).symm⟩]
    · intro r hr hne
      rw [ite_eq_right]
      intro hcond
      have hrlt : r < M := hlt r (List.mem_toFinset.mp hr)
      exact hne ((Nat.mod_eq_of_lt hrlt).symm.trans hcond.2.symm)
    · intro hnot; exact absurd hrmem hnot
  · rw [ite_eq_right hi]
    symm; apply Finset.sum_eq_zero; intro r hr
    rw [ite_eq_right]
    intro hcond
    have hrlt : r < M := hlt r (List.mem_toFinset.mp hr)
    have hreq : O08DAtomTuples.product t % M = r := hcond.2.trans (Nat.mod_eq_of_lt hrlt)
    have hqeq : O08DAtomTuples.product t % q = a % q := by
      rw [← hmod_q, hreq]
      exact (hmem r hrlt (hreq ▸ hmod_cop)).mpr (List.mem_toFinset.mp hr)
    exact hi ⟨hcond.1, hqeq⟩

end

/-! ### 8. Shared compact list/evaluation/4-phase helpers -/

def dLW : LeafWin := ⟨0,0,0,0,0,0,0,0,0,0⟩
def dLWB : LeafWinB := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

def mkList {α : Type} : ℕ → ℕ → (ℕ → α) → List α
  | _, 0, _ => []
  | a, m + 1, f => f a :: mkList (a + 1) m f

theorem mkList_getD {α : Type} (d : α) (a m : ℕ) (f : ℕ → α) (j : ℕ) (hj : j < m) :
    (mkList a m f).getD j d = f (a + j) := by
  induction m generalizing a j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [mkList]
    | succ j =>
      change (mkList (a + 1) m f).getD j d = f (a + (j + 1))
      rw [ih (a + 1) j (by omega)]; congr 1; omega

theorem val_eq {α : Type} {p : α → Prop} (x : Subtype p) : ∃ r : α, x.1 = r ∧ p r := ⟨x.1, rfl, x.2⟩

theorem dvd_pow_of_le {M a b : ℕ} (hM : M ∣ 2 ^ a) (hab : a ≤ b) : M ∣ 2 ^ b :=
  hM.trans (pow_dvd_pow 2 hab)

def g1 (l : List (ℕ × ℕ)) (i : ℕ) : ℕ := (l.getD i (0, 0)).1
def g2 (l : List (ℕ × ℕ)) (i : ℕ) : ℕ := (l.getD i (0, 0)).2

def bindList {α β : Type} (f : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => f x fun x => bindList f xs fun xs => k (x :: xs)

theorem bindList_eq {α β : Type} (f : α → (α → β) → β) (hf : ∀ x k, f x k = k x) (xs : List α) (k : List α → β) :
    bindList f xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [bindList, hf, ih]

theorem bindZ_elim {n : ℕ} {f : ℕ → Bool} (h : bindZ n f = true) : ∃ x, x = n ∧ f x = true :=
  ⟨n, rfl, by rwa [bindZ_eq] at h⟩

theorem quadMul_cast {X Y : Type} [CommRing Y] {o : Ops X} {mulD : X → X} {c : X → Y} (h : Good o c) (x y : X × X) :
    c (quadMulRe o mulD x y) = c ((quadOps o mulD).mul x y).1 ∧ c (quadMulIm o x y) = c ((quadOps o mulD).mul x y).2 :=
  ⟨by simp only [quadMulRe, quadOps, h.bind], by simp only [quadMulIm, quadOps, h.bind, h.red, h.add, h.sub, h.mul]; ring⟩

def sumL (r : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => Nat.add (r i) (sumL r is)

theorem sumL_cast {M K : ℕ} {r : ℕ → ℕ} {u : ℕ → ZMod M}
    (hr : ∀ c < K, ((r c : ℕ) : ZMod M) = u c) :
    ∀ (L : List ℕ), (∀ x ∈ L, x < K) → ((sumL r L : ℕ) : ZMod M) = (L.map u).sum
  | [], _ => by simp [sumL]
  | a :: as, hb => by
    simp only [sumL, List.map_cons, List.sum_cons]
    change ((r a + sumL r as : ℕ) : ZMod M) = _
    rw [Nat.cast_add, hr a (hb a (List.mem_cons_self ..)),
        sumL_cast hr as (fun x hx => hb x (List.mem_cons_of_mem _ hx))]

theorem sumL_eq {M K : ℕ} {r : ℕ → ℕ} {u : ℕ → ZMod M}
    (hr : ∀ c < K, ((r c : ℕ) : ZMod M) = u c)
    (f : ℕ → ℤ) (pos : List ℕ) (rhs : ZMod M)
    (hfl : rhs = ∑ c ∈ range K, (f c : ZMod M) * u c)
    (hf : ∀ c : Fin K, f c.val = (if c.val ∈ pos then 1 else if c.val ∈ ([] : List ℕ) then -1 else 0) := by decide)
    (hp : pos.Nodup := by decide)
    (hpb : ∀ x ∈ pos, x < K := by decide) :
    ((sumL r pos : ℕ) : ZMod M) = rhs := by
  rw [hfl, sum_sgn_sp u f pos [] hf hp (by decide) (by simp) hpb (by simp), sumL_cast hr pos hpb]
  simp

theorem sb_sumL_cast {M K N : ℕ} (hM : M ∣ 2 ^ N) {r : ℕ → ℕ} {u : ℕ → ZMod M}
    (hr : ∀ c < K, ((r c : ℕ) : ZMod M) = u c)
    (pos neg : List ℕ)
    (hpb : ∀ x ∈ pos, x < K := by decide) (hnb : ∀ x ∈ neg, x < K := by decide) :
    ((sb N (sumL r pos) (sumL r neg) : ℕ) : ZMod M) = (pos.map u).sum - (neg.map u).sum := by
  rw [sb_cast hM, sumL_cast hr pos hpb, sumL_cast hr neg hnb]

theorem sb_sumL_eq {M K N : ℕ} (hM : M ∣ 2 ^ N) {r : ℕ → ℕ} {u : ℕ → ZMod M}
    (hr : ∀ c < K, ((r c : ℕ) : ZMod M) = u c)
    (f : ℕ → ℤ) (pos neg : List ℕ) (rhs : ZMod M)
    (hfl : rhs = ∑ c ∈ range K, (f c : ZMod M) * u c)
    (hf : ∀ c : Fin K, f c.val = (if c.val ∈ pos then 1 else if c.val ∈ neg then -1 else 0) := by decide)
    (hp : pos.Nodup := by decide) (hn : neg.Nodup := by decide)
    (hd : ∀ x ∈ pos, x ∉ neg := by decide)
    (hpb : ∀ x ∈ pos, x < K := by decide) (hnb : ∀ x ∈ neg, x < K := by decide) :
    ((sb N (sumL r pos) (sumL r neg) : ℕ) : ZMod M) = rhs := by
  rw [hfl, sum_sgn_sp u f pos neg hf hp hn hd hpb hnb, sb_sumL_cast hM hr pos neg hpb hnb]

theorem mask_sub1_eq (n : ℕ) : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
  change (1 <<< n) - 1 = _; rw [Nat.one_shiftLeft]

theorem testBit_mask_sub1 (N k : ℕ) : (Nat.sub (Nat.shiftLeft 1 N) 1).testBit k = decide (k < N) := by
  rw [mask_sub1_eq, Nat.testBit_two_pow_sub_one]

theorem md_packed_take {n m : ℕ} (hnm : n ≤ m) (f : ℕ → ℕ) (hf : Fits 96 m f) :
    md (96 * n) (packed 96 m f) = packed 96 n f := by
  apply extWord (by decide)
  · rw [md_eq, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i hi; exact hf i (lt_of_lt_of_le hi hnm)
  · intro i hi
    have hi_m : i < m := lt_of_lt_of_le hi hnm
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, md_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 96
    · have hlt : 96 * i + b < 96 * n := by omega
      have h1 := congrArg (fun z => z.testBit b) (lane_word 96 m f hf hi_m)
      simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and, hlt] using h1
    · have hf0 : (f i).testBit b = false :=
        Nat.testBit_lt_two_pow ((hf i hi_m).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hb, hf0]

theorem land_shr_mask96_gen {nd W n s0v sh : ℕ} (hs : s0v + sh + 4 * (nd - 1) < n)
    (hw : sh + 4 * (nd - 1) < W) (g : ℕ → ℕ) (hg : Fits 24 n g) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight (packed 24 n g) (Nat.mul 24 s0v)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1)) (Nat.mul 24 sh))
      (packed 96 nd (fun _ => 2 ^ 24 - 1)) =
      packed 96 nd (fun i => g (s0v + sh + 4 * i)) := by
  change ((((packed 24 n g >>> (24 * s0v)) &&& Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1) >>> (24 * sh)) &&& packed 96 nd (fun _ => 2 ^ 24 - 1)) = _
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (word_bound (2 ^ 96) nd _ (Nat.two_pow_pos 96) (fun _ _ => by decide))
  · intro i hi; exact lt_trans (hg _ (by omega)) (by decide : 2 ^ 24 < 2 ^ 96)
  · intro i hi
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
    by_cases hb : b < 24
    · have hb96 : b < 96 := by omega
      have hm : (packed 96 nd (fun _ => 2 ^ 24 - 1)).testBit (96 * i + b) = true := by
        have h1 := congrArg (fun z => z.testBit b) (lane_word 96 nd (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide) hi)
        simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb96, decide_true, Bool.true_and,
          Nat.testBit_two_pow_sub_one, hb] at h1
        exact h1
      have hr4 : (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1).testBit (24 * sh + (96 * i + b)) = true := by
        rw [testBit_mask_sub1]; simp only [decide_eq_true_eq]; change 24 * sh + (96 * i + b) < 24 * W; omega
      have hidx : 24 * s0v + (24 * sh + (96 * i + b)) = 24 * (s0v + sh + 4 * i) + b := by omega
      have hgbit : (packed 24 n g).testBit (24 * (s0v + sh + 4 * i) + b) = (g (s0v + sh + 4 * i)).testBit b := by
        have h1 := congrArg (fun z => z.testBit b) (lane_word 24 n g hg (by omega : s0v + sh + 4 * i < n))
        simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and] using h1
      simp only [hidx, hb96, decide_true, hm, hr4, hgbit, Bool.true_and, Bool.and_true]
    · have hg0 : (g (s0v + sh + 4 * i)).testBit b = false :=
        Nat.testBit_lt_two_pow ((hg _ (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases hb96 : b < 96
      · have hm : (packed 96 nd (fun _ => 2 ^ 24 - 1)).testBit (96 * i + b) = false := by
          have h1 := congrArg (fun z => z.testBit b) (lane_word 96 nd (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide) hi)
          simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb96, decide_true, Bool.true_and,
            Nat.testBit_two_pow_sub_one, hb, decide_false] at h1
          exact h1
        rw [hm, hg0]; simp
      · simp [hb96, hg0]

theorem land_shl_mask96_gen {nd W n off7 i0 : ℕ} (hi0 : i0 = (off7 + 3) / 4)
    (hn : 4 * (nd - 1) - off7 < n) (hw : 4 * (nd - 1) - off7 < W) (g : ℕ → ℕ) (hg : Fits 24 n g) :
    Nat.land (Nat.shiftLeft (Nat.land (Nat.shiftRight (packed 24 n g) (Nat.mul 24 0)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1)) (Nat.mul 24 off7))
      (packed 96 nd (fun _ => 2 ^ 24 - 1)) =
      packed 96 nd (fun i => if i < i0 then 0 else g (4 * i - off7)) := by
  change ((((packed 24 n g >>> (24 * 0)) &&& Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1) <<< (24 * off7)) &&& packed 96 nd (fun _ => 2 ^ 24 - 1)) = _
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (word_bound (2 ^ 96) nd _ (Nat.two_pow_pos 96) (fun _ _ => by decide))
  · intro i hi; dsimp only
    split_ifs
    · decide
    · exact lt_trans (hg _ (by omega)) (by decide : 2 ^ 24 < 2 ^ 96)
  · intro i hi
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hb : b < 24
    · have hb96 : b < 96 := by omega
      have hm : (packed 96 nd (fun _ => 2 ^ 24 - 1)).testBit (96 * i + b) = true := by
        have h1 := congrArg (fun z => z.testBit b) (lane_word 96 nd (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide) hi)
        simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb96, decide_true, Bool.true_and,
          Nat.testBit_two_pow_sub_one, hb] at h1
        exact h1
      by_cases hlt : i < i0
      · have hle : ¬(24 * off7 ≤ 96 * i + b) := by omega
        simp [hb96, hlt, hle]
      · have hge : 24 * off7 ≤ 96 * i + b := by omega
        have hsub : 96 * i + b - 24 * off7 = 24 * (4 * i - off7) + b := by omega
        have hr4 : (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 W)) 1).testBit (24 * (4 * i - off7) + b) = true := by
          rw [testBit_mask_sub1]; simp only [decide_eq_true_eq]; change 24 * (4 * i - off7) + b < 24 * W; omega
        have hidx : 24 * 0 + (24 * (4 * i - off7) + b) = 24 * (4 * i - off7) + b := by simp
        have hgbit : (packed 24 n g).testBit (24 * (4 * i - off7) + b) = (g (4 * i - off7)).testBit b := by
          have h1 := congrArg (fun z => z.testBit b) (lane_word 24 n g hg (by omega : 4 * i - off7 < n))
          simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and] using h1
        simp only [ite_eq_right hlt, hsub, hidx, hb96, decide_true, hm, hr4, hgbit, hge, Bool.true_and, Bool.and_true]
    · have hg0 : (if i < i0 then 0 else g (4 * i - off7)).testBit b = false := by
        split_ifs
        · simp
        · exact Nat.testBit_lt_two_pow ((hg _ (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases hb96 : b < 96
      · have hm : (packed 96 nd (fun _ => 2 ^ 24 - 1)).testBit (96 * i + b) = false := by
          have h1 := congrArg (fun z => z.testBit b) (lane_word 96 nd (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide) hi)
          simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb96, decide_true, Bool.true_and,
            Nat.testBit_two_pow_sub_one, hb, decide_false] at h1
          exact h1
        rw [hm, hg0]; simp
      · simp [hb96, hg0]

theorem mask_tail96_gen {nd i0 : ℕ} (f : ℕ → ℕ) (hf : Fits 96 nd f) :
    Nat.shiftLeft (Nat.shiftRight (packed 96 nd f) (Nat.mul 96 i0)) (Nat.mul 96 i0) =
      packed 96 nd (fun i => if i < i0 then 0 else f i) := by
  change (packed 96 nd f >>> (96 * i0)) <<< (96 * i0) = _
  apply extWord (by decide)
  · have hle : (packed 96 nd f >>> (96 * i0)) <<< (96 * i0) ≤ packed 96 nd f := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
    exact lt_of_le_of_lt hle (word_bound (2 ^ 96) nd f (Nat.two_pow_pos 96) hf)
  · intro i hi; dsimp only
    split_ifs
    · decide
    · exact hf i hi
  · intro i hi
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hb : b < 96
    · by_cases hlt : i < i0
      · have hle : ¬(96 * i0 ≤ 96 * i + b) := by omega
        simp [hb, hlt, hle]
      · have hge : 96 * i0 ≤ 96 * i + b := by omega
        have hadd : 96 * i0 + (96 * i + b - 96 * i0) = 96 * i + b := Nat.add_sub_of_le hge
        have hbit : (packed 96 nd f).testBit (96 * i + b) = (f i).testBit b := by
          have h1 := congrArg (fun z => z.testBit b) (lane_word 96 nd f hf hi)
          simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and] using h1
        rw [ite_eq_right hlt, hadd, hbit]; simp [hb, hge]
    · have hf0 : (if i < i0 then 0 else f i).testBit b = false := by
        split_ifs
        · simp
        · exact Nat.testBit_lt_two_pow ((hf i hi).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hb, hf0]

theorem rowLoGen_step (q B k a j : ℕ) (bin : ℕ → ℕ) (hk : k ≤ j + 1) :
    rowLoGen q B bin k a (j + 1) = rowLoGen q B bin k a j + (j + 1 - k) * count q B bin k a (j + 1 - k) := by
  have hf : ∀ m, (range (m + 1)).filter (fun i => i + k ≤ m) = range (m + 1 - k) := fun m => by
    ext x; simp only [mem_filter, mem_range]; omega
  unfold rowLoGen; rw [hf (j + 1), hf j, show j + 1 + 1 - k = (j + 1 - k) + 1 by omega]
  exact Finset.sum_range_succ _ _

theorem rowHiGen_step (q B k a j : ℕ) (bin : ℕ → ℕ) :
    rowHiGen q B bin k a (j + 1) = rowHiGen q B bin k a j + (j + 1 + k) * count q B bin k a (j + 1) := by
  unfold rowHiGen; exact Finset.sum_range_succ _ _

theorem sumP_swap_gen {M96 phi nd : ℕ} (sgnF : ℕ → ℤ) (F : ℕ → ℕ → ZMod M96) :
    (∑ c ∈ range phi, (sgnF c : ZMod M96) * ∑ i ∈ range nd, F c i * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) =
    ∑ i ∈ range nd, (∑ c ∈ range phi, (sgnF c : ZMod M96) * F c i) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _; ring

theorem shortLoGen_step_gen {q B start origin topBin a r i : ℕ} {bin : ℕ → ℕ}
    (hge : ∀ x : O08DAtomTuples.Atom B, origin ≤ bin x.val) (hle : ∀ x : O08DAtomTuples.Atom B, bin x.val ≤ topBin)
    (h7 : 7 ≤ 4 * start) (htop : topBin < 4 * start) (hr : r < 3) :
    let j := 4 * (start + i) + r
    let b := 4 * start + r + 1
    let off7 := 7 * origin + 7 - b
    let i0 := (off7 + 3) / 4
    shortLoGen q B bin a (j + 1) = shortLoGen q B bin a j +
      140 * ((b + 4 * i - 3 : ℕ) : ℤ) * (count q B bin 3 a (b + 4 * i - 3) : ℤ) +
       84 * ((b + 4 * i - 5 : ℕ) : ℤ) * (count q B bin 5 a (b + 4 * i - 5) : ℤ) +
       60 * (if i < i0 then (0 : ℤ) else ((b + 4 * i - 7 : ℕ) : ℤ) * (count q B bin 7 a (b + 4 * i - 7) : ℤ)) -
      210 * ((b + 4 * i + 2 : ℕ) : ℤ) * (count q B bin 2 a (b + 4 * i) : ℤ) -
      105 * ((b + 4 * i + 4 : ℕ) : ℤ) * (count q B bin 4 a (b + 4 * i) : ℤ) -
       70 * ((b + 4 * i + 6 : ℕ) : ℤ) * (count q B bin 6 a (b + 4 * i) : ℤ) := by
  intro j b off7 i0
  have hjb : j + 1 = b + 4 * i := by dsimp only [j, b]; omega
  unfold shortLoGen
  rw [rowLoGen_step q B 1 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 2 a j bin,
      rowLoGen_step q B 3 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 4 a j bin,
      rowLoGen_step q B 5 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 6 a j bin,
      rowLoGen_step q B 7 a j bin (by dsimp only [j]; omega), hjb]
  have hc1 : count q B bin 1 a (b + 4 * i - 1) = 0 :=
    count_zero_of_gt bin hle (by dsimp only [b]; omega)
  rw [hc1, Nat.mul_zero, Nat.add_zero]
  by_cases hlt : i < i0
  · have hc7 : count q B bin 7 a (b + 4 * i - 7) = 0 :=
      count_zero_of_lt bin hge (by dsimp only [b, off7, i0] at hlt ⊢; omega)
    rw [hc7, Nat.mul_zero, Nat.add_zero, ite_eq_left hlt]; push_cast; ring
  · rw [ite_eq_right hlt]; push_cast; ring

theorem shortHiGen_step_gen {q B start origin topBin a r i : ℕ} {bin : ℕ → ℕ}
    (hge : ∀ x : O08DAtomTuples.Atom B, origin ≤ bin x.val) (hle : ∀ x : O08DAtomTuples.Atom B, bin x.val ≤ topBin)
    (h7 : 7 ≤ 4 * start) (htop : topBin < 4 * start) (hr : r < 3) :
    let j := 4 * (start + i) + r
    let b := 4 * start + r + 1
    let off7 := 7 * origin - b
    let i0 := (off7 + 3) / 4
    shortHiGen q B bin a (j + 1) = shortHiGen q B bin a j +
      140 * ((b + 4 * i + 3 : ℕ) : ℤ) * (count q B bin 3 a (b + 4 * i) : ℤ) +
       84 * ((b + 4 * i + 5 : ℕ) : ℤ) * (count q B bin 5 a (b + 4 * i) : ℤ) +
       60 * (if i < i0 then (0 : ℤ) else ((b + 4 * i + 7 : ℕ) : ℤ) * (count q B bin 7 a (b + 4 * i) : ℤ)) -
      210 * ((b + 4 * i - 2 : ℕ) : ℤ) * (count q B bin 2 a (b + 4 * i - 2) : ℤ) -
      105 * ((b + 4 * i - 4 : ℕ) : ℤ) * (count q B bin 4 a (b + 4 * i - 4) : ℤ) -
       70 * ((b + 4 * i - 6 : ℕ) : ℤ) * (count q B bin 6 a (b + 4 * i - 6) : ℤ) := by
  intro j b off7 i0
  have hjb : j + 1 = b + 4 * i := by dsimp only [j, b]; omega
  unfold shortHiGen
  rw [rowHiGen_step q B 1 a j bin,
      rowLoGen_step q B 2 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 3 a j bin,
      rowLoGen_step q B 4 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 5 a j bin,
      rowLoGen_step q B 6 a j bin (by dsimp only [j]; omega),
      rowHiGen_step q B 7 a j bin, hjb]
  have hc1 : count q B bin 1 a (b + 4 * i) = 0 :=
    count_zero_of_gt bin hle (by dsimp only [b]; omega)
  rw [hc1, Nat.mul_zero, Nat.add_zero]
  by_cases hlt : i < i0
  · have hc7 : count q B bin 7 a (b + 4 * i) = 0 :=
      count_zero_of_lt bin hge (by dsimp only [b, off7, i0] at hlt ⊢; omega)
    rw [hc7, Nat.mul_zero, Nat.add_zero, ite_eq_left hlt]; push_cast; ring
  · rw [ite_eq_right hlt]; push_cast; ring

theorem cast_zmod_ndS_gen {phi ndS nodes M96 Mn x : ℕ} (hnodes : nodes = ndS + 1)
    (hM96 : M96 = 2 ^ (96 * ndS)) (hMn : Mn = 2 ^ (96 * nodes))
    (F : ℕ → ℕ → ℤ) (sgnF : ℕ → ℤ)
    (hx : ((x : ℕ) : ZMod Mn) = ∑ c ∈ range phi, (sgnF c : ZMod Mn) * ∑ i ∈ range nodes, ((F c i : ℤ) : ZMod Mn) * ((2 ^ 96 : ℕ) : ZMod Mn) ^ i) :
    ((md (96 * ndS) x : ℕ) : ZMod M96) = ∑ c ∈ range phi, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((F c i : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  have hdvd : M96 ∣ Mn := by rw [hM96, hMn, hnodes]; exact pow_dvd_pow 2 (by omega)
  have hcast := congrArg (ZMod.castHom hdvd (ZMod M96)) hx
  simp only [map_natCast, map_sum, map_mul, map_intCast, map_pow] at hcast
  rw [md_cast hM96.dvd, hcast]
  apply Finset.sum_congr rfl; intro c _
  refine congrArg ((sgnF c : ZMod M96) * ·) ?_
  rw [hnodes, Finset.sum_range_succ]
  have hpow0 : (((2 ^ 96 : ℕ) : ZMod M96)) ^ ndS = 0 := by
    rw [← Nat.cast_pow, ← pow_mul, ← hM96, ZMod.natCast_self]
  rw [hpow0, mul_zero, add_zero]

end O08DModCommon
