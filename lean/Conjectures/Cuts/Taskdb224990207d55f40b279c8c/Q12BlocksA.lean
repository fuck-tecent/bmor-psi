import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Mesh

namespace Even4AP.Q12BlocksA
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.SharedBand PrimePowerAP.CommonBands
open Even4AP.Q12Mesh

def Band12 (s len x : ℕ) : Prop :=
  ∀ c < 4, splitExtract len c x = packed 8 len (fun i => hist12 (res12 c) (s + i))

def midRange12 : ℕ → ℕ → ℕ
  | 0, t => midTile12 t
  | k + 1, t => midRange12 k t + (midRange12 k (t + 2 ^ k) <<< (96 * 2 ^ (8 + k)))

theorem midRange12_eq (k t : ℕ) (ok : ∀ i < 2 ^ k, midChecked12 (t + i) = true) :
    midRange12 k t = packed 96 (2 ^ (8 + k)) (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) := by
  induction k generalizing t with
  | zero =>
    simpa [midRange12] using midTile12_eq t (ok 0 (by decide))
  | succ k ih =>
    have ihL := ih t (fun i hi => ok i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))
    have ihR := ih (t + 2 ^ k) (fun i hi => by
      rw [Nat.add_assoc]; exact ok (2 ^ k + i) (by rw [pow_succ']; omega))
    have hst (i : ℕ) : 2 * (startBinAt 9 (t + 2 ^ k) + i) + 1 = 2 * (startBinAt 9 t + (2 ^ (8 + k) + i)) + 1 := by
      unfold startBinAt; rw [pow_add]; ring
    rw [show (fun i => e12 (2 * (startBinAt 9 (t + 2 ^ k) + i) + 1)) =
      (fun i => e12 (2 * (startBinAt 9 t + (2 ^ (8 + k) + i)) + 1)) from funext fun i => congrArg e12 (hst i)] at ihR
    have hsp := Packing.split (2 ^ 96) (2 ^ (8 + k)) (2 ^ (8 + k)) (fun i => e12 (2 * (startBinAt 9 t + i) + 1))
    have hsz : 2 ^ (8 + k) + 2 ^ (8 + k) = 2 ^ (8 + (k + 1)) := by
      rw [← Nat.two_mul, show 8 + (k + 1) = 8 + k + 1 by omega, pow_succ']
    rw [hsz] at hsp
    change packed 96 (2 ^ (8 + (k + 1))) (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) =
      packed 96 (2 ^ (8 + k)) (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) +
        (2 ^ 96) ^ (2 ^ (8 + k)) * packed 96 (2 ^ (8 + k)) (fun i => e12 (2 * (startBinAt 9 t + (2 ^ (8 + k) + i)) + 1)) at hsp
    rw [midRange12, ihL, ihR, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 96) ^ (2 ^ (8 + k)))]
    exact hsp.symm

private theorem splitExtract_lt (len c x : ℕ) : splitExtract len c x < 2 ^ (8 * len) := by
  unfold splitExtract; dsimp only
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

def join4 (lenL lenR xL xR : ℕ) : ℕ :=
  let B := 8 * (lenL + lenR)
  let c0 := splitExtract lenL 0 xL + (splitExtract lenR 0 xR <<< (8 * lenL))
  let c1 := splitExtract lenL 1 xL + (splitExtract lenR 1 xR <<< (8 * lenL))
  let c2 := splitExtract lenL 2 xL + (splitExtract lenR 2 xR <<< (8 * lenL))
  let c3 := splitExtract lenL 3 xL + (splitExtract lenR 3 xR <<< (8 * lenL))
  c0 ||| (c1 <<< B) ||| (c2 <<< (2 * B)) ||| (c3 <<< (3 * B))

theorem join4_eq {s lenL lenR xL xR : ℕ}
    (hL : Band12 s lenL xL) (hR : Band12 (s + lenL) lenR xR) :
    Band12 s (lenL + lenR) (join4 lenL lenR xL xR) := by
  have hpart (c : ℕ) (hc : c < 4) :
      splitExtract lenL c xL + (splitExtract lenR c xR <<< (8 * lenL)) =
        packed 8 (lenL + lenR) (fun i => hist12 (res12 c) (s + i)) := by
    rw [hL c hc, hR c hc, Nat.shiftLeft_eq, pow_mul]
    have hsp := Packing.split (2 ^ 8) lenL lenR (fun i => hist12 (res12 c) (s + i))
    change packed 8 (lenL + lenR) (fun i => hist12 (res12 c) (s + i)) =
      packed 8 lenL (fun i => hist12 (res12 c) (s + i)) +
        (2 ^ 8) ^ lenL * packed 8 lenR (fun i => hist12 (res12 c) (s + (lenL + i))) at hsp
    have hcongr : packed 8 lenR (fun i => hist12 (res12 c) (s + (lenL + i))) =
        packed 8 lenR (fun i => hist12 (res12 c) (s + lenL + i)) :=
      pack_congr _ _ fun i _ => congrArg (hist12 (res12 c)) (Nat.add_assoc s lenL i).symm
    rw [hcongr, Nat.mul_comm ((2 ^ 8) ^ lenL)] at hsp
    exact hsp.symm
  have hbd (c : ℕ) : splitExtract lenL c xL + (splitExtract lenR c xR <<< (8 * lenL)) < 2 ^ (8 * (lenL + lenR)) := by
    have ha := splitExtract_lt lenL c xL
    have hb := splitExtract_lt lenR c xR
    rw [Nat.shiftLeft_eq]
    have hmul : splitExtract lenR c xR * 2 ^ (8 * lenL) + 2 ^ (8 * lenL) ≤ 2 ^ (8 * lenR) * 2 ^ (8 * lenL) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    rw [← pow_add, show 8 * lenR + 8 * lenL = 8 * (lenL + lenR) by ring] at hmul
    omega
  intro c hc
  unfold splitExtract join4
  dsimp only
  rw [splitExtract_pack4 (8 * (lenL + lenR)) c _ _ _ _ hc (hbd 0) (hbd 1) (hbd 2) (hbd 3)]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> simp [hpart _ hc]

theorem leaf12_ok {k t s : ℕ}
    (a : Block (8 + k) (fun i => HistTile.e 9 (startBinAt 9 t + i)))
    (hk : ∀ i < 2 ^ k, midChecked12 (t + i) = true)
    (b256 : ncycles 12 a.width ≤ 256) (w_cap : a.width ≤ 3049)
    (off : ℕ) (hoff : off = 512 * t) (hs : s = Even4AP.baseBin 12 + off) :
    Band12 s (2 ^ (8 + k + 1)) (splitProject4 a (midRange12 k t)) := by
  intro c hc
  have hst : ∀ i, 2 * startBinAt 9 t + i = s + i := fun i => by
    rw [hs, hoff]; unfold startBinAt
    rw [show Mesh.baseBin 9 = 1971952 by decide, show Even4AP.baseBin 12 = 3943904 by decide]
    ring
  rw [splitProject4_eq a (midRange12 k t) (midRange12_eq k t hk) b256 w_cap c hc]
  exact pack_congr _ _ fun i _ => by rw [hst i]

structure B12 (off len : ℕ) where
  val : ℕ
  eq : Band12 (Even4AP.baseBin 12 + off) len val

def mkJ {oL lL oR lR : ℕ} (L : B12 oL lL) (R : B12 oR lR)
    (ho : oL + lL = oR := by decide) : B12 oL (lL + lR) :=
  ⟨join4 lL lR L.val R.val, join4_eq L.eq (by rw [Nat.add_assoc, ho]; exact R.eq)⟩

def mkJC {o len : ℕ} (b : B12 o len) (v : {x : ℕ // x = b.val}) : B12 o len :=
  ⟨v.1, by rw [v.2]; exact b.eq⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma0 : (List.range 2048).all (fun i => midChecked12 (0 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma1 : (List.range 2048).all (fun i => midChecked12 (2048 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma2 : (List.range 2048).all (fun i => midChecked12 (4096 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma3 : (List.range 2048).all (fun i => midChecked12 (6144 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma4 : (List.range 2048).all (fun i => midChecked12 (8192 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma5 : (List.range 2048).all (fun i => midChecked12 (10240 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma6 : (List.range 2048).all (fun i => midChecked12 (12288 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma7 : (List.range 2048).all (fun i => midChecked12 (14336 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma8 : (List.range 2048).all (fun i => midChecked12 (16384 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma9 : (List.range 2048).all (fun i => midChecked12 (18432 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ma10 : (List.range 2048).all (fun i => midChecked12 (20480 + i)) = true := by decide +kernel

private theorem halfA_mid (t i : ℕ) (hi : t + i < 22144) : midChecked12 (t + i) = true := by
  have hdiv : (t + i) / 2048 < 11 := by omega
  have hmod : Nat.mod (t + i) 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hdm : 2048 * ((t + i) / 2048) + Nat.mod (t + i) 2048 = t + i := Nat.div_add_mod _ _
  rw [← hdm]
  have hq : (t + i) / 2048 = 0 ∨ (t + i) / 2048 = 1 ∨ (t + i) / 2048 = 2 ∨ (t + i) / 2048 = 3 ∨
      (t + i) / 2048 = 4 ∨ (t + i) / 2048 = 5 ∨ (t + i) / 2048 = 6 ∨ (t + i) / 2048 = 7 ∨
      (t + i) / 2048 = 8 ∨ (t + i) / 2048 = 9 ∨ (t + i) / 2048 = 10 := by omega
  rcases hq with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact List.all_eq_true.mp ma0 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma1 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma2 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma3 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma4 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma5 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma6 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma7 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma8 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma9 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)
  · rw [h]; exact List.all_eq_true.mp ma10 (Nat.mod (t + i) 2048) (List.mem_range.mpr hmod)

private noncomputable def mkLA (k t off ln : ℕ)
    (a : Block (8 + k) (fun i => HistTile.e 9 (startBinAt 9 t + i)))
    (v : {x : ℕ // x = splitProject4 a (midRange12 k t)})
    (ht : t + 2 ^ k ≤ 22144 := by decide)
    (hoff : off = 512 * t := by decide)
    (hln : ln = 2 ^ (8 + k + 1) := by decide)
    (b256 : ncycles 12 a.width ≤ 256 := by decide)
    (wcap : a.width ≤ 3049 := by decide) : B12 off ln :=
  ⟨v.1, by rw [v.2, hln]; exact leaf12_ok a (fun i hi => halfA_mid t i (by omega)) b256 wcap off hoff rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL0 : B12 0 65536 :=
  mkLA 7 0 0 65536 b0k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL1 : B12 65536 65536 :=
  mkLA 7 128 65536 65536 b128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL2 : B12 131072 65536 :=
  mkLA 7 256 131072 65536 b256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL3 : B12 196608 65536 :=
  mkLA 7 384 196608 65536 b384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL4 : B12 262144 65536 :=
  mkLA 7 512 262144 65536 b512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL5 : B12 327680 65536 :=
  mkLA 7 640 327680 65536 b640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL6 : B12 393216 65536 :=
  mkLA 7 768 393216 65536 b768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL7 : B12 458752 65536 :=
  mkLA 7 896 458752 65536 b896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL8 : B12 524288 65536 :=
  mkLA 7 1024 524288 65536 b1024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL9 : B12 589824 65536 :=
  mkLA 7 1152 589824 65536 b1152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL10 : B12 655360 65536 :=
  mkLA 7 1280 655360 65536 b1280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL11 : B12 720896 65536 :=
  mkLA 7 1408 720896 65536 b1408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL12 : B12 786432 65536 :=
  mkLA 7 1536 786432 65536 b1536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL13 : B12 851968 65536 :=
  mkLA 7 1664 851968 65536 b1664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL14 : B12 917504 65536 :=
  mkLA 7 1792 917504 65536 b1792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL15 : B12 983040 65536 :=
  mkLA 7 1920 983040 65536 b1920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL16 : B12 1048576 65536 :=
  mkLA 7 2048 1048576 65536 b2048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL17 : B12 1114112 65536 :=
  mkLA 7 2176 1114112 65536 b2176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL18 : B12 1179648 65536 :=
  mkLA 7 2304 1179648 65536 b2304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL19 : B12 1245184 65536 :=
  mkLA 7 2432 1245184 65536 b2432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL20 : B12 1310720 65536 :=
  mkLA 7 2560 1310720 65536 b2560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL21 : B12 1376256 65536 :=
  mkLA 7 2688 1376256 65536 b2688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL22 : B12 1441792 65536 :=
  mkLA 7 2816 1441792 65536 b2816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL23 : B12 1507328 65536 :=
  mkLA 7 2944 1507328 65536 b2944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL24 : B12 1572864 65536 :=
  mkLA 7 3072 1572864 65536 b3072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL25 : B12 1638400 65536 :=
  mkLA 7 3200 1638400 65536 b3200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL26 : B12 1703936 65536 :=
  mkLA 7 3328 1703936 65536 b3328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL27 : B12 1769472 65536 :=
  mkLA 7 3456 1769472 65536 b3456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL28 : B12 1835008 65536 :=
  mkLA 7 3584 1835008 65536 b3584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL29 : B12 1900544 65536 :=
  mkLA 7 3712 1900544 65536 b3712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL30 : B12 1966080 65536 :=
  mkLA 7 3840 1966080 65536 b3840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL31 : B12 2031616 65536 :=
  mkLA 7 3968 2031616 65536 b3968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL32 : B12 2097152 65536 :=
  mkLA 7 4096 2097152 65536 b4096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL33 : B12 2162688 65536 :=
  mkLA 7 4224 2162688 65536 b4224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL34 : B12 2228224 65536 :=
  mkLA 7 4352 2228224 65536 b4352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL35 : B12 2293760 65536 :=
  mkLA 7 4480 2293760 65536 b4480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL36 : B12 2359296 65536 :=
  mkLA 7 4608 2359296 65536 b4608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL37 : B12 2424832 65536 :=
  mkLA 7 4736 2424832 65536 b4736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL38 : B12 2490368 65536 :=
  mkLA 7 4864 2490368 65536 b4864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL39 : B12 2555904 65536 :=
  mkLA 7 4992 2555904 65536 b4992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL40 : B12 2621440 65536 :=
  mkLA 7 5120 2621440 65536 b5120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL41 : B12 2686976 65536 :=
  mkLA 7 5248 2686976 65536 b5248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL42 : B12 2752512 65536 :=
  mkLA 7 5376 2752512 65536 b5376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL43 : B12 2818048 65536 :=
  mkLA 7 5504 2818048 65536 b5504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL44 : B12 2883584 65536 :=
  mkLA 7 5632 2883584 65536 b5632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL45 : B12 2949120 65536 :=
  mkLA 7 5760 2949120 65536 b5760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL46 : B12 3014656 65536 :=
  mkLA 7 5888 3014656 65536 b5888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL47 : B12 3080192 65536 :=
  mkLA 7 6016 3080192 65536 b6016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL48 : B12 3145728 65536 :=
  mkLA 7 6144 3145728 65536 b6144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL49 : B12 3211264 65536 :=
  mkLA 7 6272 3211264 65536 b6272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL50 : B12 3276800 65536 :=
  mkLA 7 6400 3276800 65536 b6400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL51 : B12 3342336 65536 :=
  mkLA 7 6528 3342336 65536 b6528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL52 : B12 3407872 65536 :=
  mkLA 7 6656 3407872 65536 b6656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL53 : B12 3473408 65536 :=
  mkLA 7 6784 3473408 65536 b6784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL54 : B12 3538944 65536 :=
  mkLA 7 6912 3538944 65536 b6912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL55 : B12 3604480 65536 :=
  mkLA 7 7040 3604480 65536 b7040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL56 : B12 3670016 65536 :=
  mkLA 7 7168 3670016 65536 b7168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL57 : B12 3735552 65536 :=
  mkLA 7 7296 3735552 65536 b7296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL58 : B12 3801088 65536 :=
  mkLA 7 7424 3801088 65536 b7424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL59 : B12 3866624 65536 :=
  mkLA 7 7552 3866624 65536 b7552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL60 : B12 3932160 65536 :=
  mkLA 7 7680 3932160 65536 b7680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL61 : B12 3997696 65536 :=
  mkLA 7 7808 3997696 65536 b7808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL62 : B12 4063232 65536 :=
  mkLA 7 7936 4063232 65536 b7936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL63 : B12 4128768 65536 :=
  mkLA 7 8064 4128768 65536 b8064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL64 : B12 4194304 65536 :=
  mkLA 7 8192 4194304 65536 b8192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL65 : B12 4259840 65536 :=
  mkLA 7 8320 4259840 65536 b8320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL66 : B12 4325376 65536 :=
  mkLA 7 8448 4325376 65536 b8448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL67 : B12 4390912 65536 :=
  mkLA 7 8576 4390912 65536 b8576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL68 : B12 4456448 65536 :=
  mkLA 7 8704 4456448 65536 b8704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL69 : B12 4521984 65536 :=
  mkLA 7 8832 4521984 65536 b8832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL70 : B12 4587520 65536 :=
  mkLA 7 8960 4587520 65536 b8960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL71 : B12 4653056 65536 :=
  mkLA 7 9088 4653056 65536 b9088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL72 : B12 4718592 65536 :=
  mkLA 7 9216 4718592 65536 b9216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL73 : B12 4784128 65536 :=
  mkLA 7 9344 4784128 65536 b9344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL74 : B12 4849664 65536 :=
  mkLA 7 9472 4849664 65536 b9472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL75 : B12 4915200 65536 :=
  mkLA 7 9600 4915200 65536 b9600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL76 : B12 4980736 65536 :=
  mkLA 7 9728 4980736 65536 b9728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL77 : B12 5046272 65536 :=
  mkLA 7 9856 5046272 65536 b9856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL78 : B12 5111808 65536 :=
  mkLA 7 9984 5111808 65536 b9984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL79 : B12 5177344 65536 :=
  mkLA 7 10112 5177344 65536 b10112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL80 : B12 5242880 65536 :=
  mkLA 7 10240 5242880 65536 b10240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL81 : B12 5308416 65536 :=
  mkLA 7 10368 5308416 65536 b10368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL82 : B12 5373952 65536 :=
  mkLA 7 10496 5373952 65536 b10496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL83 : B12 5439488 65536 :=
  mkLA 7 10624 5439488 65536 b10624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL84 : B12 5505024 65536 :=
  mkLA 7 10752 5505024 65536 b10752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL85 : B12 5570560 65536 :=
  mkLA 7 10880 5570560 65536 b10880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL86 : B12 5636096 65536 :=
  mkLA 7 11008 5636096 65536 b11008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL87 : B12 5701632 65536 :=
  mkLA 7 11136 5701632 65536 b11136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL88 : B12 5767168 65536 :=
  mkLA 7 11264 5767168 65536 b11264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL89 : B12 5832704 65536 :=
  mkLA 7 11392 5832704 65536 b11392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL90 : B12 5898240 65536 :=
  mkLA 7 11520 5898240 65536 b11520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL91 : B12 5963776 65536 :=
  mkLA 7 11648 5963776 65536 b11648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL92 : B12 6029312 65536 :=
  mkLA 7 11776 6029312 65536 b11776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL93 : B12 6094848 65536 :=
  mkLA 7 11904 6094848 65536 b11904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL94 : B12 6160384 65536 :=
  mkLA 7 12032 6160384 65536 b12032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL95 : B12 6225920 65536 :=
  mkLA 7 12160 6225920 65536 b12160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL96 : B12 6291456 65536 :=
  mkLA 7 12288 6291456 65536 b12288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL97 : B12 6356992 65536 :=
  mkLA 7 12416 6356992 65536 b12416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL98 : B12 6422528 65536 :=
  mkLA 7 12544 6422528 65536 b12544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL99 : B12 6488064 65536 :=
  mkLA 7 12672 6488064 65536 b12672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL100 : B12 6553600 65536 :=
  mkLA 7 12800 6553600 65536 b12800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL101 : B12 6619136 65536 :=
  mkLA 7 12928 6619136 65536 b12928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL102 : B12 6684672 65536 :=
  mkLA 7 13056 6684672 65536 b13056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL103 : B12 6750208 65536 :=
  mkLA 7 13184 6750208 65536 b13184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL104 : B12 6815744 65536 :=
  mkLA 7 13312 6815744 65536 b13312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL105 : B12 6881280 65536 :=
  mkLA 7 13440 6881280 65536 b13440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL106 : B12 6946816 65536 :=
  mkLA 7 13568 6946816 65536 b13568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL107 : B12 7012352 65536 :=
  mkLA 7 13696 7012352 65536 b13696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL108 : B12 7077888 65536 :=
  mkLA 7 13824 7077888 65536 b13824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL109 : B12 7143424 65536 :=
  mkLA 7 13952 7143424 65536 b13952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL110 : B12 7208960 65536 :=
  mkLA 7 14080 7208960 65536 b14080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL111 : B12 7274496 65536 :=
  mkLA 7 14208 7274496 65536 b14208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL112 : B12 7340032 65536 :=
  mkLA 7 14336 7340032 65536 b14336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL113 : B12 7405568 65536 :=
  mkLA 7 14464 7405568 65536 b14464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL114 : B12 7471104 65536 :=
  mkLA 7 14592 7471104 65536 b14592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL115 : B12 7536640 65536 :=
  mkLA 7 14720 7536640 65536 b14720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL116 : B12 7602176 65536 :=
  mkLA 7 14848 7602176 65536 b14848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL117 : B12 7667712 65536 :=
  mkLA 7 14976 7667712 65536 b14976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL118 : B12 7733248 65536 :=
  mkLA 7 15104 7733248 65536 b15104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL119 : B12 7798784 65536 :=
  mkLA 7 15232 7798784 65536 b15232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL120 : B12 7864320 65536 :=
  mkLA 7 15360 7864320 65536 b15360k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL121 : B12 7929856 65536 :=
  mkLA 7 15488 7929856 65536 b15488k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL122 : B12 7995392 65536 :=
  mkLA 7 15616 7995392 65536 b15616k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL123 : B12 8060928 65536 :=
  mkLA 7 15744 8060928 65536 b15744k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL124 : B12 8126464 65536 :=
  mkLA 7 15872 8126464 65536 b15872k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL125 : B12 8192000 65536 :=
  mkLA 7 16000 8192000 65536 b16000k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL126 : B12 8257536 65536 :=
  mkLA 7 16128 8257536 65536 b16128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL127 : B12 8323072 65536 :=
  mkLA 7 16256 8323072 65536 b16256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL128 : B12 8388608 65536 :=
  mkLA 7 16384 8388608 65536 b16384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL129 : B12 8454144 65536 :=
  mkLA 7 16512 8454144 65536 b16512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL130 : B12 8519680 65536 :=
  mkLA 7 16640 8519680 65536 b16640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL131 : B12 8585216 65536 :=
  mkLA 7 16768 8585216 65536 b16768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL132 : B12 8650752 65536 :=
  mkLA 7 16896 8650752 65536 b16896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL133 : B12 8716288 65536 :=
  mkLA 7 17024 8716288 65536 b17024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL134 : B12 8781824 65536 :=
  mkLA 7 17152 8781824 65536 b17152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL135 : B12 8847360 65536 :=
  mkLA 7 17280 8847360 65536 b17280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL136 : B12 8912896 65536 :=
  mkLA 7 17408 8912896 65536 b17408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL137 : B12 8978432 65536 :=
  mkLA 7 17536 8978432 65536 b17536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL138 : B12 9043968 65536 :=
  mkLA 7 17664 9043968 65536 b17664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL139 : B12 9109504 65536 :=
  mkLA 7 17792 9109504 65536 b17792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL140 : B12 9175040 65536 :=
  mkLA 7 17920 9175040 65536 b17920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL141 : B12 9240576 65536 :=
  mkLA 7 18048 9240576 65536 b18048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL142 : B12 9306112 65536 :=
  mkLA 7 18176 9306112 65536 b18176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL143 : B12 9371648 65536 :=
  mkLA 7 18304 9371648 65536 b18304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL144 : B12 9437184 65536 :=
  mkLA 7 18432 9437184 65536 b18432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL145 : B12 9502720 65536 :=
  mkLA 7 18560 9502720 65536 b18560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL146 : B12 9568256 65536 :=
  mkLA 7 18688 9568256 65536 b18688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL147 : B12 9633792 65536 :=
  mkLA 7 18816 9633792 65536 b18816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL148 : B12 9699328 65536 :=
  mkLA 7 18944 9699328 65536 b18944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL149 : B12 9764864 65536 :=
  mkLA 7 19072 9764864 65536 b19072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL150 : B12 9830400 65536 :=
  mkLA 7 19200 9830400 65536 b19200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL151 : B12 9895936 65536 :=
  mkLA 7 19328 9895936 65536 b19328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL152 : B12 9961472 65536 :=
  mkLA 7 19456 9961472 65536 b19456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL153 : B12 10027008 65536 :=
  mkLA 7 19584 10027008 65536 b19584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL154 : B12 10092544 65536 :=
  mkLA 7 19712 10092544 65536 b19712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL155 : B12 10158080 65536 :=
  mkLA 7 19840 10158080 65536 b19840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL156 : B12 10223616 65536 :=
  mkLA 7 19968 10223616 65536 b19968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL157 : B12 10289152 65536 :=
  mkLA 7 20096 10289152 65536 b20096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL158 : B12 10354688 65536 :=
  mkLA 7 20224 10354688 65536 b20224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL159 : B12 10420224 65536 :=
  mkLA 7 20352 10420224 65536 b20352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL160 : B12 10485760 65536 :=
  mkLA 7 20480 10485760 65536 b20480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL161 : B12 10551296 65536 :=
  mkLA 7 20608 10551296 65536 b20608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL162 : B12 10616832 65536 :=
  mkLA 7 20736 10616832 65536 b20736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL163 : B12 10682368 65536 :=
  mkLA 7 20864 10682368 65536 b20864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL164 : B12 10747904 65536 :=
  mkLA 7 20992 10747904 65536 b20992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL165 : B12 10813440 65536 :=
  mkLA 7 21120 10813440 65536 b21120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL166 : B12 10878976 65536 :=
  mkLA 7 21248 10878976 65536 b21248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL167 : B12 10944512 65536 :=
  mkLA 7 21376 10944512 65536 b21376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL168 : B12 11010048 65536 :=
  mkLA 7 21504 11010048 65536 b21504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL169 : B12 11075584 65536 :=
  mkLA 7 21632 11075584 65536 b21632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL170 : B12 11141120 65536 :=
  mkLA 7 21760 11141120 65536 b21760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL171 : B12 11206656 65536 :=
  mkLA 7 21888 11206656 65536 b21888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aL172 : B12 11272192 65536 :=
  mkLA 7 22016 11272192 65536 b22016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def aN0 : B12 0 131072 := mkJ aL0 aL1
private noncomputable def aN1 : B12 131072 131072 := mkJ aL2 aL3
private noncomputable def aN2 : B12 262144 131072 := mkJ aL4 aL5
private noncomputable def aN3 : B12 393216 131072 := mkJ aL6 aL7
private noncomputable def aN4 : B12 524288 131072 := mkJ aL8 aL9
private noncomputable def aN5 : B12 655360 131072 := mkJ aL10 aL11
private noncomputable def aN6 : B12 786432 131072 := mkJ aL12 aL13
private noncomputable def aN7 : B12 917504 131072 := mkJ aL14 aL15
private noncomputable def aN8 : B12 1048576 131072 := mkJ aL16 aL17
private noncomputable def aN9 : B12 1179648 131072 := mkJ aL18 aL19
private noncomputable def aN10 : B12 1310720 131072 := mkJ aL20 aL21
private noncomputable def aN11 : B12 1441792 131072 := mkJ aL22 aL23
private noncomputable def aN12 : B12 1572864 131072 := mkJ aL24 aL25
private noncomputable def aN13 : B12 1703936 131072 := mkJ aL26 aL27
private noncomputable def aN14 : B12 1835008 131072 := mkJ aL28 aL29
private noncomputable def aN15 : B12 1966080 131072 := mkJ aL30 aL31
private noncomputable def aN16 : B12 2097152 131072 := mkJ aL32 aL33
private noncomputable def aN17 : B12 2228224 131072 := mkJ aL34 aL35
private noncomputable def aN18 : B12 2359296 131072 := mkJ aL36 aL37
private noncomputable def aN19 : B12 2490368 131072 := mkJ aL38 aL39
private noncomputable def aN20 : B12 2621440 131072 := mkJ aL40 aL41
private noncomputable def aN21 : B12 0 262144 := mkJ aN0 aN1
private noncomputable def aN22 : B12 262144 262144 := mkJ aN2 aN3
private noncomputable def aN23 : B12 524288 262144 := mkJ aN4 aN5
private noncomputable def aN24 : B12 786432 262144 := mkJ aN6 aN7
private noncomputable def aN25 : B12 1048576 262144 := mkJ aN8 aN9
private noncomputable def aN26 : B12 1310720 262144 := mkJ aN10 aN11
private noncomputable def aN27 : B12 1572864 262144 := mkJ aN12 aN13
private noncomputable def aN28 : B12 1835008 262144 := mkJ aN14 aN15
private noncomputable def aN29 : B12 2097152 262144 := mkJ aN16 aN17
private noncomputable def aN30 : B12 2359296 262144 := mkJ aN18 aN19
private noncomputable def aN31 : B12 2621440 196608 := mkJ aN20 aL42
private noncomputable def aN32 : B12 0 524288 := mkJ aN21 aN22
private noncomputable def aN33 : B12 524288 524288 := mkJ aN23 aN24
private noncomputable def aN34 : B12 1048576 524288 := mkJ aN25 aN26
private noncomputable def aN35 : B12 1572864 524288 := mkJ aN27 aN28
private noncomputable def aN36 : B12 2097152 524288 := mkJ aN29 aN30
private noncomputable def aN37 : B12 0 1048576 := mkJ aN32 aN33
private noncomputable def aN38 : B12 1048576 1048576 := mkJ aN34 aN35
private noncomputable def aN39 : B12 2097152 720896 := mkJ aN36 aN31
private noncomputable def aN40 : B12 0 2097152 := mkJ aN37 aN38
private noncomputable def aN41 : B12 0 2818048 := mkJ aN40 aN39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aQ0 : B12 0 2818048 :=
  mkJC aN41 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def aN42 : B12 2818048 131072 := mkJ aL43 aL44
private noncomputable def aN43 : B12 2949120 131072 := mkJ aL45 aL46
private noncomputable def aN44 : B12 3080192 131072 := mkJ aL47 aL48
private noncomputable def aN45 : B12 3211264 131072 := mkJ aL49 aL50
private noncomputable def aN46 : B12 3342336 131072 := mkJ aL51 aL52
private noncomputable def aN47 : B12 3473408 131072 := mkJ aL53 aL54
private noncomputable def aN48 : B12 3604480 131072 := mkJ aL55 aL56
private noncomputable def aN49 : B12 3735552 131072 := mkJ aL57 aL58
private noncomputable def aN50 : B12 3866624 131072 := mkJ aL59 aL60
private noncomputable def aN51 : B12 3997696 131072 := mkJ aL61 aL62
private noncomputable def aN52 : B12 4128768 131072 := mkJ aL63 aL64
private noncomputable def aN53 : B12 4259840 131072 := mkJ aL65 aL66
private noncomputable def aN54 : B12 4390912 131072 := mkJ aL67 aL68
private noncomputable def aN55 : B12 4521984 131072 := mkJ aL69 aL70
private noncomputable def aN56 : B12 4653056 131072 := mkJ aL71 aL72
private noncomputable def aN57 : B12 4784128 131072 := mkJ aL73 aL74
private noncomputable def aN58 : B12 4915200 131072 := mkJ aL75 aL76
private noncomputable def aN59 : B12 5046272 131072 := mkJ aL77 aL78
private noncomputable def aN60 : B12 5177344 131072 := mkJ aL79 aL80
private noncomputable def aN61 : B12 5308416 131072 := mkJ aL81 aL82
private noncomputable def aN62 : B12 5439488 131072 := mkJ aL83 aL84
private noncomputable def aN63 : B12 2818048 262144 := mkJ aN42 aN43
private noncomputable def aN64 : B12 3080192 262144 := mkJ aN44 aN45
private noncomputable def aN65 : B12 3342336 262144 := mkJ aN46 aN47
private noncomputable def aN66 : B12 3604480 262144 := mkJ aN48 aN49
private noncomputable def aN67 : B12 3866624 262144 := mkJ aN50 aN51
private noncomputable def aN68 : B12 4128768 262144 := mkJ aN52 aN53
private noncomputable def aN69 : B12 4390912 262144 := mkJ aN54 aN55
private noncomputable def aN70 : B12 4653056 262144 := mkJ aN56 aN57
private noncomputable def aN71 : B12 4915200 262144 := mkJ aN58 aN59
private noncomputable def aN72 : B12 5177344 262144 := mkJ aN60 aN61
private noncomputable def aN73 : B12 5439488 196608 := mkJ aN62 aL85
private noncomputable def aN74 : B12 2818048 524288 := mkJ aN63 aN64
private noncomputable def aN75 : B12 3342336 524288 := mkJ aN65 aN66
private noncomputable def aN76 : B12 3866624 524288 := mkJ aN67 aN68
private noncomputable def aN77 : B12 4390912 524288 := mkJ aN69 aN70
private noncomputable def aN78 : B12 4915200 524288 := mkJ aN71 aN72
private noncomputable def aN79 : B12 2818048 1048576 := mkJ aN74 aN75
private noncomputable def aN80 : B12 3866624 1048576 := mkJ aN76 aN77
private noncomputable def aN81 : B12 4915200 720896 := mkJ aN78 aN73
private noncomputable def aN82 : B12 2818048 2097152 := mkJ aN79 aN80
private noncomputable def aN83 : B12 2818048 2818048 := mkJ aN82 aN81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aQ1 : B12 2818048 2818048 :=
  mkJC aN83 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def aN84 : B12 5636096 131072 := mkJ aL86 aL87
private noncomputable def aN85 : B12 5767168 131072 := mkJ aL88 aL89
private noncomputable def aN86 : B12 5898240 131072 := mkJ aL90 aL91
private noncomputable def aN87 : B12 6029312 131072 := mkJ aL92 aL93
private noncomputable def aN88 : B12 6160384 131072 := mkJ aL94 aL95
private noncomputable def aN89 : B12 6291456 131072 := mkJ aL96 aL97
private noncomputable def aN90 : B12 6422528 131072 := mkJ aL98 aL99
private noncomputable def aN91 : B12 6553600 131072 := mkJ aL100 aL101
private noncomputable def aN92 : B12 6684672 131072 := mkJ aL102 aL103
private noncomputable def aN93 : B12 6815744 131072 := mkJ aL104 aL105
private noncomputable def aN94 : B12 6946816 131072 := mkJ aL106 aL107
private noncomputable def aN95 : B12 7077888 131072 := mkJ aL108 aL109
private noncomputable def aN96 : B12 7208960 131072 := mkJ aL110 aL111
private noncomputable def aN97 : B12 7340032 131072 := mkJ aL112 aL113
private noncomputable def aN98 : B12 7471104 131072 := mkJ aL114 aL115
private noncomputable def aN99 : B12 7602176 131072 := mkJ aL116 aL117
private noncomputable def aN100 : B12 7733248 131072 := mkJ aL118 aL119
private noncomputable def aN101 : B12 7864320 131072 := mkJ aL120 aL121
private noncomputable def aN102 : B12 7995392 131072 := mkJ aL122 aL123
private noncomputable def aN103 : B12 8126464 131072 := mkJ aL124 aL125
private noncomputable def aN104 : B12 8257536 131072 := mkJ aL126 aL127
private noncomputable def aN105 : B12 5636096 262144 := mkJ aN84 aN85
private noncomputable def aN106 : B12 5898240 262144 := mkJ aN86 aN87
private noncomputable def aN107 : B12 6160384 262144 := mkJ aN88 aN89
private noncomputable def aN108 : B12 6422528 262144 := mkJ aN90 aN91
private noncomputable def aN109 : B12 6684672 262144 := mkJ aN92 aN93
private noncomputable def aN110 : B12 6946816 262144 := mkJ aN94 aN95
private noncomputable def aN111 : B12 7208960 262144 := mkJ aN96 aN97
private noncomputable def aN112 : B12 7471104 262144 := mkJ aN98 aN99
private noncomputable def aN113 : B12 7733248 262144 := mkJ aN100 aN101
private noncomputable def aN114 : B12 7995392 262144 := mkJ aN102 aN103
private noncomputable def aN115 : B12 8257536 196608 := mkJ aN104 aL128
private noncomputable def aN116 : B12 5636096 524288 := mkJ aN105 aN106
private noncomputable def aN117 : B12 6160384 524288 := mkJ aN107 aN108
private noncomputable def aN118 : B12 6684672 524288 := mkJ aN109 aN110
private noncomputable def aN119 : B12 7208960 524288 := mkJ aN111 aN112
private noncomputable def aN120 : B12 7733248 524288 := mkJ aN113 aN114
private noncomputable def aN121 : B12 5636096 1048576 := mkJ aN116 aN117
private noncomputable def aN122 : B12 6684672 1048576 := mkJ aN118 aN119
private noncomputable def aN123 : B12 7733248 720896 := mkJ aN120 aN115
private noncomputable def aN124 : B12 5636096 2097152 := mkJ aN121 aN122
private noncomputable def aN125 : B12 5636096 2818048 := mkJ aN124 aN123
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aQ2 : B12 5636096 2818048 :=
  mkJC aN125 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def aN126 : B12 8454144 131072 := mkJ aL129 aL130
private noncomputable def aN127 : B12 8585216 131072 := mkJ aL131 aL132
private noncomputable def aN128 : B12 8716288 131072 := mkJ aL133 aL134
private noncomputable def aN129 : B12 8847360 131072 := mkJ aL135 aL136
private noncomputable def aN130 : B12 8978432 131072 := mkJ aL137 aL138
private noncomputable def aN131 : B12 9109504 131072 := mkJ aL139 aL140
private noncomputable def aN132 : B12 9240576 131072 := mkJ aL141 aL142
private noncomputable def aN133 : B12 9371648 131072 := mkJ aL143 aL144
private noncomputable def aN134 : B12 9502720 131072 := mkJ aL145 aL146
private noncomputable def aN135 : B12 9633792 131072 := mkJ aL147 aL148
private noncomputable def aN136 : B12 9764864 131072 := mkJ aL149 aL150
private noncomputable def aN137 : B12 9895936 131072 := mkJ aL151 aL152
private noncomputable def aN138 : B12 10027008 131072 := mkJ aL153 aL154
private noncomputable def aN139 : B12 10158080 131072 := mkJ aL155 aL156
private noncomputable def aN140 : B12 10289152 131072 := mkJ aL157 aL158
private noncomputable def aN141 : B12 10420224 131072 := mkJ aL159 aL160
private noncomputable def aN142 : B12 10551296 131072 := mkJ aL161 aL162
private noncomputable def aN143 : B12 10682368 131072 := mkJ aL163 aL164
private noncomputable def aN144 : B12 10813440 131072 := mkJ aL165 aL166
private noncomputable def aN145 : B12 10944512 131072 := mkJ aL167 aL168
private noncomputable def aN146 : B12 11075584 131072 := mkJ aL169 aL170
private noncomputable def aN147 : B12 11206656 131072 := mkJ aL171 aL172
private noncomputable def aN148 : B12 8454144 262144 := mkJ aN126 aN127
private noncomputable def aN149 : B12 8716288 262144 := mkJ aN128 aN129
private noncomputable def aN150 : B12 8978432 262144 := mkJ aN130 aN131
private noncomputable def aN151 : B12 9240576 262144 := mkJ aN132 aN133
private noncomputable def aN152 : B12 9502720 262144 := mkJ aN134 aN135
private noncomputable def aN153 : B12 9764864 262144 := mkJ aN136 aN137
private noncomputable def aN154 : B12 10027008 262144 := mkJ aN138 aN139
private noncomputable def aN155 : B12 10289152 262144 := mkJ aN140 aN141
private noncomputable def aN156 : B12 10551296 262144 := mkJ aN142 aN143
private noncomputable def aN157 : B12 10813440 262144 := mkJ aN144 aN145
private noncomputable def aN158 : B12 11075584 262144 := mkJ aN146 aN147
private noncomputable def aN159 : B12 8454144 524288 := mkJ aN148 aN149
private noncomputable def aN160 : B12 8978432 524288 := mkJ aN150 aN151
private noncomputable def aN161 : B12 9502720 524288 := mkJ aN152 aN153
private noncomputable def aN162 : B12 10027008 524288 := mkJ aN154 aN155
private noncomputable def aN163 : B12 10551296 524288 := mkJ aN156 aN157
private noncomputable def aN164 : B12 8454144 1048576 := mkJ aN159 aN160
private noncomputable def aN165 : B12 9502720 1048576 := mkJ aN161 aN162
private noncomputable def aN166 : B12 10551296 786432 := mkJ aN163 aN158
private noncomputable def aN167 : B12 8454144 2097152 := mkJ aN164 aN165
private noncomputable def aN168 : B12 8454144 2883584 := mkJ aN167 aN166
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def aQ3 : B12 8454144 2883584 :=
  mkJC aN168 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def aN169 : B12 0 5636096 := mkJ aQ0 aQ1
private noncomputable def aN170 : B12 5636096 5701632 := mkJ aQ2 aQ3
private noncomputable def aN171 : B12 0 11337728 := mkJ aN169 aN170

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def halfA : {v : ℕ // v = aN171.val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem halfA_eq : Band12 (Even4AP.baseBin 12) 11337728 halfA.val := by
  rw [halfA.property]; simpa only [Nat.add_zero] using aN171.eq

end Even4AP.Q12BlocksA
