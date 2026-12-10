import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankE
namespace O08DMod69
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LevelWin
namespace Q69

def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 69
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 2 35 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 5 14 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 7 10 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 11 44 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 13 16 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 17 65 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 69 19 40 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 69 53130 [2, 5, 7, 11] 240 168870 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 69) (t : ℝ) :
    O08DDensity.points 69 (1 * O08DLogShort.wheel) a t = O08DDensity.points 69 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 69)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 69 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (69 : ℕ).totient)) (26 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 69 69 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 69 138 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 69 690 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 69 4830 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 69 53130 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 69 53130 ((240 : ℝ) / 53130) ((168870 : ℝ) / 53130) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 5, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 53130)
    (by decide : (13 : ℕ).Coprime 69) (by decide +kernel : O08DDensity.Invertible 69 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 690690)
    (by decide : (17 : ℕ).Coprime 69) (by decide +kernel : O08DDensity.Invertible 69 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 11741730)
    (by decide : (19 : ℕ).Coprime 69) (by decide +kernel : O08DDensity.Invertible 69 19) hb2
  have hW : 11741730 * 19 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (69 : ℕ).totient = 44 := by decide
  have hrho : ((240 : ℝ) / 53130) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (69 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((168870 : ℝ) / 53130)))) ≤ (26 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 69).all fun a => !decide (a.Coprime 69) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 44) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (O08DLogShort.wheel * 44))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 69 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (69 : ℕ).totient)) (6 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 69 69 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 69 138 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 69 690 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 69 4830 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 69 53130 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 69 690690 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 69 11741730 rank6Q :=
    O08DEndpointRank.extend (p := 17) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 69 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 19) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 69 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 44)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (69 : ℕ).totient = 44 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 4, 16, 64, 49, 58, 25, 31, 55, 13, 52, 22, 19, 7, 28, 43, 34, 67, 61, 37, 10, 40, 47, 50, 62, 41, 26, 35, 2, 8, 32, 59, 29, 68, 65, 53, 5, 20, 11, 44, 38, 14, 56, 17]
def dlList : List ℕ := [0, 0, 28, 0, 1, 36, 0, 13, 29, 0, 20, 38, 0, 9, 41, 0, 2, 43, 0, 12, 37, 0, 11, 0, 0, 6, 26, 0, 14, 32, 0, 7, 30, 0, 16, 27, 0, 19, 40, 0, 21, 25, 0, 15, 39, 0, 0, 22, 0, 4, 23, 0, 10, 35, 0, 8, 42, 0, 5, 31, 0, 18, 24, 0, 3, 34, 0, 17, 33]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 11 + b % 11) % 11) + 11 * (((a / 11) % 2 + (b / 11) % 2) % 2) + 22 * ((a / 22 + b / 22) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 11 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
abbrev Out (S : Type) [CommRing S] := T2 (T2 (T11 (S)))
def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage11 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
def sgn (a0 a1 a2 c : ℕ) : ℤ := e11 a0 (c % 11) * e2 a1 ((c / 11) % 2) * e2 a2 (c / 22)
theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 11) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 44) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e11 a0 (c % 11)| ≤ 1 := e11_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 11) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 22)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e11 a0 (c % 11)| * |e2 a1 ((c / 11) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e11 a0 (c % 11))]
  nlinarith [abs_nonneg (e2 a2 (c / 22)), mul_nonneg (abs_nonneg (e11 a0 (c % 11))) (abs_nonneg (e2 a1 ((c / 11) % 2)))]
structure OutN where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ
  f9 : ℕ
  f10 : ℕ
  f11 : ℕ
  f12 : ℕ
  f13 : ℕ
  f14 : ℕ
  f15 : ℕ
  f16 : ℕ
  f17 : ℕ
  f18 : ℕ
  f19 : ℕ
  f20 : ℕ
  f21 : ℕ
  f22 : ℕ
  f23 : ℕ
  f24 : ℕ
  f25 : ℕ
  f26 : ℕ
  f27 : ℕ
  f28 : ℕ
  f29 : ℕ
  f30 : ℕ
  f31 : ℕ
  f32 : ℕ
  f33 : ℕ
  f34 : ℕ
  f35 : ℕ
  f36 : ℕ
  f37 : ℕ
  f38 : ℕ
  f39 : ℕ
  f40 : ℕ
  f41 : ℕ
  f42 : ℕ
  f43 : ℕ

def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f1 : ℕ) : ZMod M96) | 1 => ((x.f2 : ℕ) : ZMod M96) | 2 => ((x.f3 : ℕ) : ZMod M96) | 3 => ((x.f4 : ℕ) : ZMod M96) | 4 => ((x.f5 : ℕ) : ZMod M96) | 5 => ((x.f6 : ℕ) : ZMod M96) | 6 => ((x.f7 : ℕ) : ZMod M96) | 7 => ((x.f8 : ℕ) : ZMod M96) | 8 => ((x.f9 : ℕ) : ZMod M96) | _ => ((x.f10 : ℕ) : ZMod M96)⟩), (((x.f11 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f12 : ℕ) : ZMod M96) | 1 => ((x.f13 : ℕ) : ZMod M96) | 2 => ((x.f14 : ℕ) : ZMod M96) | 3 => ((x.f15 : ℕ) : ZMod M96) | 4 => ((x.f16 : ℕ) : ZMod M96) | 5 => ((x.f17 : ℕ) : ZMod M96) | 6 => ((x.f18 : ℕ) : ZMod M96) | 7 => ((x.f19 : ℕ) : ZMod M96) | 8 => ((x.f20 : ℕ) : ZMod M96) | _ => ((x.f21 : ℕ) : ZMod M96)⟩)), ((((x.f22 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f23 : ℕ) : ZMod M96) | 1 => ((x.f24 : ℕ) : ZMod M96) | 2 => ((x.f25 : ℕ) : ZMod M96) | 3 => ((x.f26 : ℕ) : ZMod M96) | 4 => ((x.f27 : ℕ) : ZMod M96) | 5 => ((x.f28 : ℕ) : ZMod M96) | 6 => ((x.f29 : ℕ) : ZMod M96) | 7 => ((x.f30 : ℕ) : ZMod M96) | 8 => ((x.f31 : ℕ) : ZMod M96) | _ => ((x.f32 : ℕ) : ZMod M96)⟩), (((x.f33 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f34 : ℕ) : ZMod M96) | 1 => ((x.f35 : ℕ) : ZMod M96) | 2 => ((x.f36 : ℕ) : ZMod M96) | 3 => ((x.f37 : ℕ) : ZMod M96) | 4 => ((x.f38 : ℕ) : ZMod M96) | 5 => ((x.f39 : ℕ) : ZMod M96) | 6 => ((x.f40 : ℕ) : ZMod M96) | 7 => ((x.f41 : ℕ) : ZMod M96) | 8 => ((x.f42 : ℕ) : ZMod M96) | _ => ((x.f43 : ℕ) : ZMod M96)⟩)))

def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) : ℕ :=
  bindZ (Nat.add (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (Nat.add (y4) (y5)))) (Nat.add (Nat.add (y6) (y7)) (Nat.add (y8) (Nat.add (y9) (y10))))) fun A => if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y1))) (A) else if j = 1 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y2))) (A) else if j = 2 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y3))) (A) else if j = 3 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y4))) (A) else if j = 4 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y5))) (A) else if j = 5 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y6))) (A) else if j = 6 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y7))) (A) else if j = 7 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y8))) (A) else if j = 8 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y9))) (A) else if j = 9 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y10))) (A) else sb (96 * nodes) (y0) (A)

def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 11; let j1 := c / 11 % 2; let j2 := c / 22
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f22) (E2_invOut j2 x.f11 x.f33))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f23) (E2_invOut j2 x.f12 x.f34))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f24) (E2_invOut j2 x.f13 x.f35))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f25) (E2_invOut j2 x.f14 x.f36))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f26) (E2_invOut j2 x.f15 x.f37))) fun y4 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f5 x.f27) (E2_invOut j2 x.f16 x.f38))) fun y5 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f6 x.f28) (E2_invOut j2 x.f17 x.f39))) fun y6 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f7 x.f29) (E2_invOut j2 x.f18 x.f40))) fun y7 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f8 x.f30) (E2_invOut j2 x.f19 x.f41))) fun y8 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f9 x.f31) (E2_invOut j2 x.f20 x.f42))) fun y9 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f10 x.f32) (E2_invOut j2 x.f21 x.f43))) fun y10 =>
  invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j0

set_option maxHeartbeats 4000000 in
theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) (hj : j < 11) :
    ((invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) : ZMod M96) = (stage11 (ZMod M96)).inv ((y0 : ZMod M96), ⟨fun i => match i.val with | 0 => (y1 : ZMod M96) | 1 => (y2 : ZMod M96) | 2 => (y3 : ZMod M96) | 3 => (y4 : ZMod M96) | 4 => (y5 : ZMod M96) | 5 => (y6 : ZMod M96) | 6 => (y7 : ZMod M96) | 7 => (y8 : ZMod M96) | 8 => (y9 : ZMod M96) | _ => (y10 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage11 stagePrime
  generalize hAn : (Nat.add (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (Nat.add (y4) (y5)))) (Nat.add (Nat.add (y6) (y7)) (Nat.add (y8) (Nat.add (y9) (y10))))) = An
  rw [bindZ_eq]
  have hA : ((An : ℕ) : ZMod M96) = ∑ i : Fin 10, match i.val with | 0 => (y1 : ZMod M96) | 1 => (y2 : ZMod M96) | 2 => (y3 : ZMod M96) | 3 => (y4 : ZMod M96) | 4 => (y5 : ZMod M96) | 5 => (y6 : ZMod M96) | 6 => (y7 : ZMod M96) | 7 => (y8 : ZMod M96) | 8 => (y9 : ZMod M96) | _ => (y10 : ZMod M96) := by
    rw [← hAn]; simp only [hAdd, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, Nat.cast_add]; ring
  dsimp only []; simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96, hA]

set_option maxHeartbeats 4000000 in
theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 44) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 11 < 11 := Nat.mod_lt c (by decide)
  have hj1 : c / 11 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 22 < 2 := by omega
  have hdiv2 : c / 11 / 2 = c / 22 := Nat.div_div_eq_div_mul c 11 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage11 (ZMod M96)).n = 11 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ _ _ _ (c % 11) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 22) <;> interval_cases (c / 11 % 2) <;> (refine Prod.ext ?_ (CycP.ext fun i => by fin_cases i <;> simp [sb_cast hM96]); simp [sb_cast hM96])

def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
def P1 : List ℕ := [0,11,22,33]
def N1 : List ℕ := [10,21,32,43]
def P2 : List ℕ := [1,12,23,34]
def N2 : List ℕ := [10,21,32,43]
def P3 : List ℕ := [2,13,24,35]
def N3 : List ℕ := [10,21,32,43]
def P4 : List ℕ := [3,14,25,36]
def N4 : List ℕ := [10,21,32,43]
def P5 : List ℕ := [4,15,26,37]
def N5 : List ℕ := [10,21,32,43]
def P6 : List ℕ := [5,16,27,38]
def N6 : List ℕ := [10,21,32,43]
def P7 : List ℕ := [6,17,28,39]
def N7 : List ℕ := [10,21,32,43]
def P8 : List ℕ := [7,18,29,40]
def N8 : List ℕ := [10,21,32,43]
def P9 : List ℕ := [8,19,30,41]
def N9 : List ℕ := [10,21,32,43]
def P10 : List ℕ := [9,20,31,42]
def N10 : List ℕ := [10,21,32,43]
def P11 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,22,23,24,25,26,27,28,29,30,31,32]
def N11 : List ℕ := [11,12,13,14,15,16,17,18,19,20,21,33,34,35,36,37,38,39,40,41,42,43]
def P12 : List ℕ := [0,21,22,43]
def N12 : List ℕ := [10,11,32,33]
def P13 : List ℕ := [1,21,23,43]
def N13 : List ℕ := [10,12,32,34]
def P14 : List ℕ := [2,21,24,43]
def N14 : List ℕ := [10,13,32,35]
def P15 : List ℕ := [3,21,25,43]
def N15 : List ℕ := [10,14,32,36]
def P16 : List ℕ := [4,21,26,43]
def N16 : List ℕ := [10,15,32,37]
def P17 : List ℕ := [5,21,27,43]
def N17 : List ℕ := [10,16,32,38]
def P18 : List ℕ := [6,21,28,43]
def N18 : List ℕ := [10,17,32,39]
def P19 : List ℕ := [7,21,29,43]
def N19 : List ℕ := [10,18,32,40]
def P20 : List ℕ := [8,21,30,43]
def N20 : List ℕ := [10,19,32,41]
def P21 : List ℕ := [9,21,31,43]
def N21 : List ℕ := [10,20,32,42]
def P22 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
def N22 : List ℕ := [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
def P23 : List ℕ := [0,11,32,43]
def N23 : List ℕ := [10,21,22,33]
def P24 : List ℕ := [1,12,32,43]
def N24 : List ℕ := [10,21,23,34]
def P25 : List ℕ := [2,13,32,43]
def N25 : List ℕ := [10,21,24,35]
def P26 : List ℕ := [3,14,32,43]
def N26 : List ℕ := [10,21,25,36]
def P27 : List ℕ := [4,15,32,43]
def N27 : List ℕ := [10,21,26,37]
def P28 : List ℕ := [5,16,32,43]
def N28 : List ℕ := [10,21,27,38]
def P29 : List ℕ := [6,17,32,43]
def N29 : List ℕ := [10,21,28,39]
def P30 : List ℕ := [7,18,32,43]
def N30 : List ℕ := [10,21,29,40]
def P31 : List ℕ := [8,19,32,43]
def N31 : List ℕ := [10,21,30,41]
def P32 : List ℕ := [9,20,32,43]
def N32 : List ℕ := [10,21,31,42]
def P33 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,33,34,35,36,37,38,39,40,41,42,43]
def N33 : List ℕ := [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]
def P34 : List ℕ := [0,21,32,33]
def N34 : List ℕ := [10,11,22,43]
def P35 : List ℕ := [1,21,32,34]
def N35 : List ℕ := [10,12,23,43]
def P36 : List ℕ := [2,21,32,35]
def N36 : List ℕ := [10,13,24,43]
def P37 : List ℕ := [3,21,32,36]
def N37 : List ℕ := [10,14,25,43]
def P38 : List ℕ := [4,21,32,37]
def N38 : List ℕ := [10,15,26,43]
def P39 : List ℕ := [5,21,32,38]
def N39 : List ℕ := [10,16,27,43]
def P40 : List ℕ := [6,21,32,39]
def N40 : List ℕ := [10,17,28,43]
def P41 : List ℕ := [7,21,32,40]
def N41 : List ℕ := [10,18,29,43]
def P42 : List ℕ := [8,21,32,41]
def N42 : List ℕ := [10,19,30,43]
def P43 : List ℕ := [9,21,32,42]
def N43 : List ℕ := [10,20,31,43]
section Fwd
variable {S : Type} [CommRing S]
abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 44, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P0, List.sum_cons]; ring
theorem fl1 (u : ℕ → S) : (fw u).1.1.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P1, N1, List.sum_cons]; ring
theorem fl2 (u : ℕ → S) : (fw u).1.1.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P2, N2, List.sum_cons]; ring
theorem fl3 (u : ℕ → S) : (fw u).1.1.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P3, N3, List.sum_cons]; ring
theorem fl4 (u : ℕ → S) : (fw u).1.1.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P4, N4, List.sum_cons]; ring
theorem fl5 (u : ℕ → S) : (fw u).1.1.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P5, N5, List.sum_cons]; ring
theorem fl6 (u : ℕ → S) : (fw u).1.1.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P6, N6, List.sum_cons]; ring
theorem fl7 (u : ℕ → S) : (fw u).1.1.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P7, N7, List.sum_cons]; ring
theorem fl8 (u : ℕ → S) : (fw u).1.1.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P8, N8, List.sum_cons]; ring
theorem fl9 (u : ℕ → S) : (fw u).1.1.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 0 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P9, N9, List.sum_cons]; ring
theorem fl10 (u : ℕ → S) : (fw u).1.1.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 0 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P10, N10, List.sum_cons]; ring
theorem fl11 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 44, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P11, N11, List.sum_cons]; ring
theorem fl12 (u : ℕ → S) : (fw u).1.2.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P12, N12, List.sum_cons]; ring
theorem fl13 (u : ℕ → S) : (fw u).1.2.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P13, N13, List.sum_cons]; ring
theorem fl14 (u : ℕ → S) : (fw u).1.2.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P14, N14, List.sum_cons]; ring
theorem fl15 (u : ℕ → S) : (fw u).1.2.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P15, N15, List.sum_cons]; ring
theorem fl16 (u : ℕ → S) : (fw u).1.2.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P16, N16, List.sum_cons]; ring
theorem fl17 (u : ℕ → S) : (fw u).1.2.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P17, N17, List.sum_cons]; ring
theorem fl18 (u : ℕ → S) : (fw u).1.2.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P18, N18, List.sum_cons]; ring
theorem fl19 (u : ℕ → S) : (fw u).1.2.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P19, N19, List.sum_cons]; ring
theorem fl20 (u : ℕ → S) : (fw u).1.2.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 1 0) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P20, N20, List.sum_cons]; ring
theorem fl21 (u : ℕ → S) : (fw u).1.2.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 1 0) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P21, N21, List.sum_cons]; ring
theorem fl22 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 44, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P22, N22, List.sum_cons]; ring
theorem fl23 (u : ℕ → S) : (fw u).2.1.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P23, N23, List.sum_cons]; ring
theorem fl24 (u : ℕ → S) : (fw u).2.1.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P24, N24, List.sum_cons]; ring
theorem fl25 (u : ℕ → S) : (fw u).2.1.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P25, N25, List.sum_cons]; ring
theorem fl26 (u : ℕ → S) : (fw u).2.1.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P26, N26, List.sum_cons]; ring
theorem fl27 (u : ℕ → S) : (fw u).2.1.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P27, N27, List.sum_cons]; ring
theorem fl28 (u : ℕ → S) : (fw u).2.1.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P28, N28, List.sum_cons]; ring
theorem fl29 (u : ℕ → S) : (fw u).2.1.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P29, N29, List.sum_cons]; ring
theorem fl30 (u : ℕ → S) : (fw u).2.1.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P30, N30, List.sum_cons]; ring
theorem fl31 (u : ℕ → S) : (fw u).2.1.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 0 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P31, N31, List.sum_cons]; ring
theorem fl32 (u : ℕ → S) : (fw u).2.1.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 0 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P32, N32, List.sum_cons]; ring
theorem fl33 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 44, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P33, N33, List.sum_cons]; ring
theorem fl34 (u : ℕ → S) : (fw u).2.2.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P34, N34, List.sum_cons]; ring
theorem fl35 (u : ℕ → S) : (fw u).2.2.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P35, N35, List.sum_cons]; ring
theorem fl36 (u : ℕ → S) : (fw u).2.2.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P36, N36, List.sum_cons]; ring
theorem fl37 (u : ℕ → S) : (fw u).2.2.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P37, N37, List.sum_cons]; ring
theorem fl38 (u : ℕ → S) : (fw u).2.2.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P38, N38, List.sum_cons]; ring
theorem fl39 (u : ℕ → S) : (fw u).2.2.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P39, N39, List.sum_cons]; ring
theorem fl40 (u : ℕ → S) : (fw u).2.2.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P40 N40]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P40, N40, List.sum_cons]; ring
theorem fl41 (u : ℕ → S) : (fw u).2.2.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 1) P41 N41]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P41, N41, List.sum_cons]; ring
theorem fl42 (u : ℕ → S) : (fw u).2.2.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 1 1) P42 N42]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P42, N42, List.sum_cons]; ring
theorem fl43 (u : ℕ → S) : (fw u).2.2.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 1 1) P43 N43]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P43, N43, List.sum_cons]; ring
end Fwd
def G : GroupSpec 69 :=
  mkGroupSpec 44 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 44, res c < 69 := G.res_lt
theorem dl_spec_all : ∀ r < 69, r.Coprime 69 → dl r < 44 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 11 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

def slotIdx : List ℕ := [40, 42, 50, 80, 70, 76, 55, 59, 74, 48, 72, 54, 52, 44, 57, 67, 61, 82, 78, 63, 46, 65, 69, 71, 79, 66, 56, 62, 41, 45, 60, 77, 58, 83, 81, 73, 43, 53, 47, 68, 64, 49, 75, 51]
abbrev E_69 (u : ℕ) := { x : ℕ // x = O08DBankE.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_69 40 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_69 42 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_69 50 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_69 80 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_69 70 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_69 76 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_69 55 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_69 59 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_69 74 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_69 48 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_69 72 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_69 54 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_69 52 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_69 44 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_69 57 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_69 67 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_69 61 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_69 82 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_69 78 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_69 63 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_69 46 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_69 65 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_69 69 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_69 71 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_69 79 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_69 66 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_69 56 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_69 62 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_69 41 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_69 45 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_69 60 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_69 77 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_69 58 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_69 83 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_69 81 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_69 73 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_69 43 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_69 53 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_69 47 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_69 68 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_69 64 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_69 49 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_69 75 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_69 51 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
noncomputable def rowExp : ℕ → ℕ
  | 0 => er0.1
  | 1 => er1.1
  | 2 => er2.1
  | 3 => er3.1
  | 4 => er4.1
  | 5 => er5.1
  | 6 => er6.1
  | 7 => er7.1
  | 8 => er8.1
  | 9 => er9.1
  | 10 => er10.1
  | 11 => er11.1
  | 12 => er12.1
  | 13 => er13.1
  | 14 => er14.1
  | 15 => er15.1
  | 16 => er16.1
  | 17 => er17.1
  | 18 => er18.1
  | 19 => er19.1
  | 20 => er20.1
  | 21 => er21.1
  | 22 => er22.1
  | 23 => er23.1
  | 24 => er24.1
  | 25 => er25.1
  | 26 => er26.1
  | 27 => er27.1
  | 28 => er28.1
  | 29 => er29.1
  | 30 => er30.1
  | 31 => er31.1
  | 32 => er32.1
  | 33 => er33.1
  | 34 => er34.1
  | 35 => er35.1
  | 36 => er36.1
  | 37 => er37.1
  | 38 => er38.1
  | 39 => er39.1
  | 40 => er40.1
  | 41 => er41.1
  | 42 => er42.1
  | 43 => er43.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 44 → rowExp c = O08DBankE.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | _ + 44, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 44) :
    rowExp c = packed 24 n1 (fun i => count 69 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 44 0 (fun j => decide (slotIdx.getD j 0 < O08DBankE.unitSlotsA.length ∧ O08DBankE.unitSlotsA.getD (slotIdx.getD j 0) 0 = 75 + res j)) = true := by decide
  have hm := (allRange_eq 6 44 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankE.expRowA_eq_packed (slotIdx.getD c 0) 69 75 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankE.slotVal_q69 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 44) :
    rowExp c = (tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) := by
  let bin0 : ℕ → ℕ := fun m => logBin m - origin
  have hdeg : (tp G B0 bin0 1 c).natDegree < n1 := by
    by_cases h0 : tp G B0 bin0 1 c = 0
    · rw [h0, Polynomial.natDegree_zero]; dsimp only [n1]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro i hi
      rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]
      exact count_zero_of_gt logBin atom_le_topBin (by dsimp only [n1, origin, topBin] at hi ⊢; omega)
  have hev : (tp G B0 bin0 1 c).eval (2 ^ 24) = packed 24 n1 (tp G B0 bin0 1 c).coeff :=
    Polynomial.eval_eq_sum_range' hdeg (2 ^ 24)
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 69 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
theorem hre_M (M : ℕ) : ∀ c < 44, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk





def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 44 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab



def loLineW_q69 : ℕ := (Nat.add (Nat.add 0xed2af0d8a846465880003cacdf56b34e003fffffed494f53b7d4af4380003c2c2664df6b003fffffed6765714ebe591980003bac7d81bc49003fffffed853bb3a733c16080003b2de2803916003fffffeda2d2b5de02a6a480003ab05e3056ca003fffffedc02aebff98579480003a33cac0626d003fffffeddd44d2017cc897800039b84bfcdf28003fffffedfa21099c39b23b8000393ddf6990de003fffffee16bfff9a0396ea8000396a9b0225bb003fffffee336d40abb678d4800039c502c5ffd7003fffffee5057698d3c40408000394a7caa6585003fffffee6cfcb34e003fed800038d0f95bd370003fffffee89653a36fc05518000385874a55e9d003fffffeea5917f54965789800037e0f0d2be34003fffffeec18202f2a1cc2c800037952b1ba66d003fffffeedd45d265ef4b6f8000386e332340ba003fffffeef983ec18a21b61800037f68d38eef8003fffffef157f36a73a3e7d8000377fe8998fda003fffffef313f3bcebedd248000370a3a1ae09a003fffffef4cc462a23198c7800036958676a3a0003fffffef680f30129b0a1680003621c95a4817003fffffef83201ee5f33478800035af00ce43b0003fffffef9df7a29eacac288000353d2abb0ca5003fffffefb89648b590227d800034cc451b9255003fffffefd2fc753057145b8000345cc5cc462e003fffffefed2abf9ed05ced80003565ac5c8d52003ffffff007de1924ed20c8800034f47f0fd16d003ffffff0225861cd4dd641800034843e6fa6e6003ffffff03c9a8bd236706c800034be6950e0dd003ffffff056f2536eb0a25a8000351d22d8cdd5003ffffff07187ed63a8a241800034ac9e4f70ff003ffffff08bde467879a2148000343d02b16e56003ffffff0a5fcd1cbdb6e17800033ce574da0ea003ffffff0bfe4085de758d380003360910eea29003ffffff0d9945abe842c20800032f3b707b20e003ffffff0f30e3fe4b8d4f680003290871b424d003ffffff10c5498f6a6328880003393a7f52eff003ffffff12620b7429f57cf8000332635a26289003ffffff13fb3ec00b91b5a800032ba185524b8003ffffff159110de1f3214c8000324ea61cf326003ffffff172386ae48584a3800031e41b297510003ffffff18b2a8362c0d9e28000317a6edb2f2c003ffffff1a3e7c5233552d880003111a198b2a3003ffffff1bc709f11a59b16800030a9b179f763003ffffff1d4c582011b8bec800030429cc4618f003ffffff1ece6da8704f31c80002fdc301aeafc003ffffff204d50a5dc13aec80002f770095f16a003ffffff21c909f0cfa30c680002f17e2582a1f003ffffff2341b605521b2f5800030243a0513da003ffffff24c2f0c7c7cee1a80002fbe4e01be94003ffffff2640e3e5418a3ad80002f5936ba907e003ffffff27bbae2d604b27080002ef4f4c1826a003ffffff29335676ae5b2ea80002fab09522f37003ffffff2ab03c8d3e81c6d80002fa1ab80fa93003ffffff2c2daebac3f33a780002f3cdf342748003ffffff2da795fda33a8d180002ed8e54a1910003ffffff2f1e5e25a6f485080002e75be2e6222003ffffff30920cab8536d4680002e136a752b66003ffffff3202a89a9c3950880002db1b10e6fb9003ffffff33703796cd53d3580002d512b08f19e003ffffff34dac2355916e0580002cf13e32c7dc003ffffff36424cb733acacf80002c921bad48fb003ffffff37a6de235db85e580002c33c1d83966003ffffff39087cd25bc93a280002bd62f0a59f5003ffffff3a672ed7adc409680002b7963e49b82003ffffff3bc2fa8afff45d580002b24dcbdea59003ffffff3d1c074b2c4f4a280002c355336f8c9003ffffff3e7dd198eec9c3680002bd7cb5d2497003ffffff3fdc908daa244da80002b7b067717ff003ffffff413869522670d2b80002b1f052d93bb003ffffff4291620b65c3a9b80002ac398d9b7d6003ffffff43e7803afe0df4280002a69470ccee7003ffffff453acbb309c6fc780002a0f89456705003ffffff468b4891fcc8925800029b6867f68cb003ffffff47d8fcf930c57778000295e3f78c6e9003ffffff4923efe9cb821cc80002906b28f2972003ffffff4a6c261a331cd73800028afe95e49b6003ffffff4bb1a5cea676f6280002859c5bbb048003ffffff4cf4746cf465928800028045e3e5ddb003ffffff4e3497e56eb7744800027afaae70ab8003ffffff4f7215c225ae4788000275baa286118003ffffff50acf397dff42e2800027f7c7fb6167003ffffff51ec520ccf63af28000282535c1e37c003ffffff532dd0ad326a642800027d04aef0ad7003ffffff546c5385800a1fc8000277c10e32845003ffffff55a8349615963d7800027288aa47914003ffffff56e17969d323ba0800026d589b6960e003ffffff581826f36e9d7898000268388921780003ffffff594c444f770c3a3800026320e578b5e003ffffff5a7dd54f86d2f9f800025e13daeeebf003ffffff5bacdfc1ee785c28000259119a5f9a2003ffffff5cd96908c5cfbd7800025419c556f84003ffffff5e03766e37e89e48000255254aec375003ffffff5f2db68dd7e020880002613cfdc0756003ffffff605ea590c0629dd800025c34a34030b003ffffff618cc06b44dea228000257370694b3f003ffffff62b85c7e86b1de4800025243cb59016003ffffff63e17ed92330f9c800024d5afdba841003ffffff65082cf062d18cc800024c36038e7dd003ffffff662df8a2788587d800025a9486c9768003ffffff675b9280520e67b80002559adfbb68f003ffffff6886607c358e7c98000250a83c644fa003ffffff69aeb61ba64d313 (Nat.shiftLeft 0x7f1a508b003fffffdde26cc6d379b35280005e0c7250cf0f003fffffde1179787fe16a8c80005d4305f13d64003fffffde401b256b2f14fb80005d2d657e17ca003fffffde6ea518d1474fec80005d69d862015d003fffffde9d5dbe5ab278f980005dfd4b96dc60003fffffdecc65569823797a80005d342b40864b003fffffdefaffa1d89fcae980005c6da3e007f2003fffffdf293697a2883d7080005ba7b9e835bc003fffffdf570aa54a85cfd380005ae495e3478f003fffffdf847d197e3af39280005a2281b3495c003fffffdfb18e62589d4eef800059bd438557e1003fffffdfde60eb292275f880005a295009d08c003fffffe00b818a9f29230f80005aa71979163a003fffffe038c8e39c818a5680005a2e2935db6f003fffffe065eb774415aaf78000596dc180593f003fffffe092a261feaff185800058aef27fa9ca003fffffe0bef9e5245ee247800058a0f26cf801003fffffe0eb3e2548bf8913800058bad2a84e8e003fffffe117a75d7b67d8c0800057fda5176902003fffffe143a635778160bb80005741e6746685003fffffe16f4722dc71af2d80005687c7e893e2003fffffe19a8b1ae969eb738000573b19e1230f003fffffe1c621f481edc49b8000569ad6a3f3c8003fffffe1f174ec834e097c800055e22c0eba1c003fffffe21c660c94f371468000566dbb275e22003fffffe2479172d4106024800055f80e8d2939003fffffe272983511321c1180005540d542b073003fffffe29d389f61e6768b8000548b1c4d091b003fffffe2c77e4283af10e4800053df4ed1de74003fffffe2f16c104460bc85800054a8bed0390a003fffffe31bc2c989ed8eff800053f45ba5d2cc003fffffe345bd0213d4755e80005341797adbb5003fffffe36f5dbea0c45ab6800052901512bf25003fffffe398a5ddd5b46f8a800051ed6a48d466003fffffe3c199a8fb72828b800052b58e6e82b4003fffffe3eaf7d0adef1abd8000528616654acb003fffffe4142fa02fa7d267800052d96de6ede8003fffffe43da75018ffaba4800052290b4dbad4003fffffe466bbeb0325e4148000517a1c6bd761003fffffe48f7903e50903e7800050cca071f9cf003fffffe4b7df5eb4ac921580005020424c0710003fffffe4dfefa12211fd4880004f75f5110cf6003fffffe507aab8640744d380004eccc1e36971003fffffe52f112313d04a1880004e24f0efb66c003fffffe55623a676cf08fc80004e28cb9c29a9003fffffe57d2d3f51de68dc80004e5acd7e69e0003fffffe5a4650684217c7180004e969b2226ef003fffffe5cba55306a883b480004e8f3908c0c6003fffffe5f2f75e8920820880004de810a09655003fffffe619eb71efde353980004d424c9f38f3003fffffe6408ca3c706546880004c9de5aca5d7003fffffe666dba18d9d973280004bfadb2cbdd5003fffffe68cd91a02d9b11480004ca33e21dbb5003fffffe6b32085bbb8635480004c37e6639470003fffffe6d945a7c60412f680004b95c5562cd0003fffffe6ff1095aa32988d80004af4fbc54a17003fffffe7248b1eb30d9e9a80004bab10228546003fffffe74a57a42c7ddeab80004b35e1dfc6f4003fffffe76ffa8b17fdb35480004a95f6af1695003fffffe79545915744f900800049f75e39ce8e003fffffe7ba414b3d8713f18000495a1360bd51003fffffe7deee6048280fc0800048be17e866f2003fffffe8034d76e3312e968000482364a794f3003fffffe8275f3348a12bd380004789f8ff57ba003fffffe84b2439c6f49e8d800046f1d25d7756003fffffe86e9d25052a8a5f8000465aedf86ac8003fffffe891caa716bc4eae800045c54b7d1c72003fffffe8b4ad611ccd25a380004530e6043f6f003fffffe8d745dd32a57b3f8000449db8a63503003fffffe8f994c4448c6ba88000440b5fe737e7003fffffe91b9a99478d93108000437b04fae30d003fffffe93d583cf8430c0b800044528074776b003fffffe95f7b519bead725800043d99995fe4c003fffffe9816d2691deacc8800043495441cd9a003fffffe9a311dbaa5e31c7800042ba42aec671003fffffe9c46eff0dfa4042800042a689079baa003fffffe9e5b92eb6d9c13b8000431d7a0ba2fd003fffffea0750d4260368488000428ed398c86e003fffffea2898480e747b7a8000436df27a0bbc003fffffea4a4a1988fdee17800042f0a41391c6003fffffea6bc667bbcb290b800042626ebed6fd003fffffea8cf7a0eb6c6eae800041d5643a4776003fffffeaade266a068b52380004163b610b8e8003fffffeace8f101448d0ad8000423c80b3b8ff003fffffeaefb2d3ff124875800041afd87a8372003fffffeb108aca5f9fd272800041fb97bed381003fffffeb317f4296298fea80004215d93673dd003fffffeb5292f24d77eb258000418930062470003fffffeb7357b122ca18c7800040fe715fafcf003fffffeb93d70bcd96e8c380004074791aaca8003fffffebb41153cd4a953f800040804ed16135003fffffebd44893fa01377f800040df659f3104003fffffebf4c0f42d5e68e38000405606f0e9ac003fffffec14ec13cdf473c080003fcd7f8f62eb003fffffec34d2dfe4168a5880003f461b0539b1003fffffec5475f90bbdf1a280003ebf776401ec003fffffec73d5da33003c4880003e3aaa68b2a8003fffffec92f34e8d24134f80003db6999642c4003fffffecb1cea5a025f38d80003d33a00cbc61003fffffecd0687fd32b96d580003cb1b91d359d003fffffeceec167190606cd80003c30e4dff0be003fffffed0cd9e438a4e7c080003c3e8bc47b18003fffff 16384)) (Nat.shiftLeft 0x80007d848df49ac9003fffffca78d272eab4e5e780007dd194bc7529003fffffcab7b307b0fc4dc380007d1c7d303e47003fffffcaf6504dad41f81180007c4f7e3333a1003fffffcb346bad53bb0cf380007c93bcb3e42d003fffffcb72c1cfc567cd7e80007bcc2b3dc370003fffffcbb09afe51470f4880007c0d403d9c1c003fffffcbeeae67eb0f6ccc80007c51360b1423003fffffcc2cc957db8c6b6c80007b86f4ef4e81003fffffcc6a99546fe3a5e880007bb9f8e9641e003fffffcca8675b5b08dd4380007b021d549cec003fffffcce5f6faab7af6e280007b183860ad4f003fffffcd2372438ee8b45480007a818ab835bd003fffffcd60c39747b6a94e80007979177ced84003fffffcd9d8016c00f1f14800079da993faf96003fffffcdda6374efbf9342800078fca6159af6003fffffce16ea987484f26d8000791f74e8e93a003fffffce5369fca9f67c91800078f2d93118e2003fffffce8fe3a43dae104f800079ea370afa3f003fffffceccd7560dd02c578000799a3a61b9b6003fffffcf09b5050e72912c80007894edcdd6d3003fffffcf45ffad10dd5f6b80007790f565090a003fffffcf81c8165d9853dd800077cf3df1af24003fffffcfbda160814f66698000771dbbb3d859003fffffcff93dff9f54419e800076e44ad5dd92003fffffd0349fa2f2ba8529800076ad58de9625003fffffd0700694913ccb5e800075adacc8fff5003fffffd0aadd5acf8ca5fc800074b026a294fa003fffffd0e5357c72f8b889800073b4e29607c6003fffffd11f0fe2d667777b800072bb731654b4003fffffd1586d93684fe1e3800073484eec8ae8003fffffd1920db610640198800072e3fac919bb003fffffd1cb729a286bddb8800073c3d0e94c5f003fffffd20553d3a2e279da8000738a5ec18702003fffffd23f28d3abce7966800073eb1d9feaaf003fffffd27913269b410c5880007327bba4ddc9003fffffd2b2b186933d3562800072300c842396003fffffd2ebc98e18e5e2a880007139a5ae8361003fffffd324668c513182cc80007046df40d34a003fffffd35c8a37cef1eab380006f555865f10f003fffffd39434e42226cd7280006fc8d0d993b0003fffffd3cc0fb9c423a3f480006f04087005d2003fffffd4039a8b41c39d5180006e154cf53465003fffffd43aa53317b6454b80006d2892536c90003fffffd471397e1b5407bc80006ceeea9a4882003fffffd4a7a1e36f04130580006db72563cdd9003fffffd4de7cb08289eb7980006d83bbfd5c3f003fffffd5154d85da5cfa2d80006db05322967c003fffffd54c16320b083fb480006d3a813d3dc0003fffffd582c2118fb8622c80006c4fe97925f6003fffffd5b8ea09e486ccfd80006ccd9c9c8ef3003fffffd5ef47a26e7fd48c80006d860b18fe10003fffffd6260d4a1f3af9d380006cac9f4d63d8003fffffd65c67ccf0ef611180006bdb13c69650003fffffd692506941a105f480006c68ccd9ad8d003fffffd6c88a85ef8b0c3880006b803e9611d4003fffffd6fe4af4d3c1c5ee80006ac3bcfeef45003fffffd733a49c19c72c5e80006b41165243fb003fffffd7694e065e013c4280006a5b1c67d1c0003fffffd79e7be34e39255480006997953b80a7003fffffd7d340ef1b68414680006a2092c0293e003fffffd80858aece2fe50a8000693d0fe9c6c2003fffffd83cf78ab6a10f548000685c2f0dbbe5003fffffd87125cfabcd9b4f8000677c97f11940003fffffd8a4e417cfdb52b48000669e9d81b14f003fffffd8d8337326292885800067206f7d1f66003fffffd90bb98dee41f44b800067b44c3ca28e003fffffd93f8f616693b3f68000671e45e918d7003fffffd9732aca19c5d68580006640dc1ba0e9003fffffd9a64b652522f3b3800066436afd9f97003fffffd9d95efa0fd61eea8000661646b6de4a003fffffda0c780b7120334c800065c322829be7003fffffda3f4bc6bcbf790180006642f5b8c11a003fffffda726dc601a5ef558000669b9398ac4b003fffffdaa5c8aee24eab7b800065c09508c621003fffffdad8a9127ff6ca498000665d058e4063003fffffdb0bd1d77899485480006596347eed71003fffffdb3ea17cfc766209800064bc4e4cce74003fffffdb70ffd97c75118b800063e57d360a50003fffffdba2f2b918eb259a8000630fd7f2dadb003fffffdbd47ab95f7190b08000623b73353f41003fffffdc05989dc0e3b15f80006169d515a1c7003fffffdc364da0f38c1593800061ef02334327003fffffdc673a2d568567f580006150ca76bcf3003fffffdc97ecab026171ee800060815320d5b1003fffffdcc82d804bc1e41680005fb2f9a8eb09003fffffdcf80704bacfa1cc80005ee6552bea0e003fffffdd277a2abf9ff2de80005e1b643434ec003fffffdd5687f1b7abaf4580005d518601eea2003fffffdd8530e86371b0fe80005d1bcd45c274003fffffddb3b23282f2fade80005d68 32768))
def hiLineW_q69 : ℕ := (Nat.add (Nat.add 0xed2f50c44e96d3ca80003ca45babb608003fffffed4dc8398be01d8580003c23a851f881003fffffed6bda59dc88edb680003ba40513eae4003fffffed89aca90d457c9180003b256fac282a003fffffeda73facea3f397e80003aa7e3bedb89003fffffedc493ec6ce0562780003a2b6803784f003fffffede1a9ea0955c6b7800039afeef47766003fffffedfe822ba18b49a680003935769a3176003fffffee1b1d32a7aef3a980003962b0f746d2003fffffee37a754be7aae4e800039bcc06ca10c003fffffee54acd75e5b680180003942400a19d2003fffffee714e3f7135e000800038c8c2b2d108003fffffee8db2e95b68bfab80003850485bad26003fffffeea9db545660790e800037d8ca7599a9003fffffeec5c7ffca2af8ff8000378dc3d39fce003fffffeee17eb0680deaa68000386618a95aca003fffffeefdc2457b4c8a34800037ee7d4839ff003fffffef19b9cb34db670280003777da1a9e38003fffffef3575febe59c92180003702361a3986003fffffef50f75fb00346ff8000368d8881c4e1003fffffef6c3e693ff4ac5480003619d171f02b003fffffef874b96aff31f30800035a70ee6c87c003fffffefa21f6248c1d46e800035353ee1938e003fffffefbcba454f94ba9c800034c45f760ab4003fffffefd71cb80d2e33fe800034548bdceee3003fffffeff147404e523da98000355dd78ce891003ffffff00bf6f7152bfa18800034ecb052d1c3003ffffff0266d9219bf80138000347c7a6b3c29003ffffff040ac1197242672800034b70dc58750003ffffff05adf84e3f0d57b800035156fd37d9d003ffffff075922af1907f36800034a4eceece45003ffffff08fe4e38ab29ff9800034355c27cd6a003ffffff0a9ffd32ec840c6800033c6b276cdde003ffffff0c3e36d6eb583bb80003358f6f713ee003ffffff0dd902960180aac800032ec1eb0c4a5003ffffff0f70678aa339a2b80003289bbdb0c92003ffffff11047957b79f0578000338c20c682da003ffffff12a11d1ff71f2db8000331efd812620003ffffff143a191aaa6dc27800032b29dc9eec0003ffffff15cfb17317303bd80003247368a5535003ffffff1761ef1387c8d75800031dcad77ea03003ffffff18f0d862b8ba58480003173078a9c0c003ffffff1a7c747a3e62fb28000310a40a9c3c6003ffffff1c04ca523f6fb40800030a257070ce4003ffffff1d89e0e744732918000303b48ce22f4003ffffff1f0bbeefdcdc57280002fd52254976d003ffffff208a6bbbb5059c080002f6fb50ee2ea003ffffff2205eca5c88d08980002f115c3905ea003ffffff237e51706ef70ae8000301d048f3cd1003ffffff24ff660aae9e4e680002fb71a821a59003ffffff267d22918e928e380002f5209e4f557003ffffff27f7b68b1283b7e80002eedce898664003ffffff296f28b3ce74eba80002fa4515c0cb3003ffffff2aea6348169d2ce80002f9a96f7824f003ffffff2c69159c6dffcd380002f35ccb3c64a003ffffff2de2c7a4db084e780002ed1d952507a003ffffff2f595a1c5c924f180002e6eb8da4366003ffffff30ccd3763eb8d9a80002e0c67467171003ffffff323d3a4e28d18f480002daaf87f5361003ffffff33aa95a6976d09b80002d4a3531d0b4003ffffff3514ea56472975f80002cea4f0ef6f4003ffffff367c405507fd2bf80002c8b334a93e3003ffffff37e09d5c349a22880002c2ce037380a003ffffff394207d5011641f80002bcf542ba242003ffffff3aa085d40e033f780002b728b49dbdf003ffffff3bfc1d84e57b82680002b1ebb9b7a1a003ffffff3d54df9765c925c80002c2e8cb10009003ffffff3eb68d779e02b9b80002bd1071fe540003ffffff4015191b8aec10b80002b74490f3dce003ffffff4170bec769068ab80002b184e9bb2d9003ffffff42c984861e6148c80002abd23a8ba86003ffffff441f70f790480bc80002a629e28942c003ffffff457288b956c10a980002a08e2c7886b003ffffff46c2d30454901e1800029afe6e7284b003ffffff4810557b220399380002957a6c6b2ea003ffffff495b15d7f6f3f388000290020d12fb1003ffffff4aa319fe4a41cb3800028a94eb2371b003ffffff4be867a1413ead18000285338dcbc5d003ffffff4d2b048c4c9dc7a800027fdd8552274003ffffff4e6af66c87a9eb5800027a92bf41342003ffffff4fa842e2b18bc3b800027553246edbc003ffffff50e2ef7303370ef800027f1b8bf53c5003ffffff522019c337d95428000281ecbec95f4003ffffff53636aad61d5d38800027c9e396828e003ffffff54a1bcde46a946b80002775b09405a2003ffffff55dd6d703283a09800027222ce0c0d4003ffffff571681de76657e8800026cf678c1354003ffffff584d001a700934c8000267d38f1599c003ffffff5980ec7d4f5b2b38000262bc1515928003ffffff5ab24d7b8f5dc4e800025daf7c24b34003ffffff5be12826db4fc278000258ad654e1df003ffffff5d0d81c0b4872e78000253b603a0dfd003ffffff5e375fa348f503f8000254c835d20ac003ffffff5f5fc8bb0edadba8000260da2149d65003ffffff60923095f3ea3a2800025bd237debfe003ffffff61c01c9799057bf8000256d4c6273ed003ffffff62eb89dab748cbe8000251e1fdcb8fb003ffffff64147db2d97ebeb800024cf9a4cf6f0003ffffff653afd5893539cb800024bdb4bd0023003ffffff665f871f27f635e800025a33ca341cc003ffffff678e06bda78f85c80002553a965d8b7003ffffff68b8a6e1cf90ea08000251580e8e736003ffffff69e0d39683a9e8e (Nat.shiftLeft 0x927d2d73003fffffdde8c8a9c83f1dc980005e00799fc797003fffffde17d3a22dcbe24880005d37c0a4d910003fffffde467002023418fb80005d21ea82f89d003fffffde74dc44264ff8de80005d5f1314bfcf003fffffdea3a1b1cf1fc9a280005df17d87c89f003fffffded2a9aaee3cf76e80005d290d7a476d003fffffdf013eb1337d1bfb80005c61e467cefb003fffffdf2f7009552854dd80005b9cd284d57b003fffffdf5d3eefe975033b80005ad8e989100b003fffffdf8aabc23a3e10ff80005a16dcce6a26003fffffdfb7b7ac20ff999c800059b21403242b003fffffdfe476b4fe10185280005a1dc36819f5003fffffe011a0307fffcee280005a9ca31e6381003fffffe03ed80df059298480005a22b4e009c5003fffffe06bff79315457438000596254bb9c7c003fffffe098b11befbef781800058a38d580f30003fffffe0c50359f8a4f53780005895faef4bd3003fffffe0f129a492209b7e800058af81a2c08d003fffffe11da65825239ea0800057f243600257003fffffe1499ff45c12136e80005736a4fd68cc003fffffe1753bbce2c7ce6f8000567c8e35755b003fffffe1a07a7908baee4b8000573055393d27003fffffe1cc08f44be416be8000568fb1644026003fffffe1f759f8c3af6043800055d7134e0e69003fffffe22245f6180e231880005663cade5f8f003fffffe24d61ae44e306ec800055ed0a67ffe9003fffffe2786de8d057868980005535d49e130a003fffffe2a309457b81d06d80005480284d516c003fffffe2cd49cb02b579ea800053d5852fb317003fffffe2f731750149885e8000549ddb27597a003fffffe3218438dec2975c800053e984b0ad1b003fffffe34b796b5465bb0d80005336aaae9523003fffffe375152fd9a2c2fe800052854a056158003fffffe39e58431b147f0b800051e3bd5b97cc003fffffe3c745663e43c29c800052aadd3d4e10003fffffe3f0a0461287a5ed8000527bd21d52ae003fffffe419bcde4c86ecd1800052ced20722cd003fffffe44345f1c27f60a38000521e733e86e9003fffffe46c55982928d52b8000516f8cc5a5f0003fffffe4950dcb849b47b0800050c2194118c3003fffffe4bd6f4317d504e78000501635afdc50003fffffe4e57acabfef22e680004f6b7ee49075003fffffe50d30e08a0da92d80004ec24faec89b003fffffe5349271c4e8bcb480004e1a8bed9b37003fffffe55ba01f1d59fb7880004e1ed8cc6e0f003fffffe5828a0d9e6d1e1480004e507a048a57003fffffe5a9d7eb850bd18380004e8cba9e34f5003fffffe5d0f8cada361a7980004e84fba67449003fffffe5f860b21ae5b0e480004ddddbdffe54003fffffe61f50062f0ff02b80004d381c22761c003fffffe645ec798f7d314680004c93be00eea9003fffffe66c36be1ed1fa4380004bf0bc47e9a0003fffffe6922f7fd9fd311480004c998f5531de003fffffe6b868fdde8688e280004c2dd96d9621003fffffe6de92b2363232f380004b8bc14cd995003fffffe70458f69cb1529b80004aeb00a9b8f5003fffffe729ced8bb6f2ce580004ba189c7c9fd003fffffe74f8fb5aa489a8580004b2bfd802a24003fffffe77535090f0e398680004a8c16cbdbc6003fffffe79a7b754def6377800049ed82d40731003fffffe7bf7297e0b971ff8000495041110143003fffffe7e41b18c5146961800048b44a45f9a6003fffffe808759d71799e1880004819a01d4c97003fffffe82c82cc39e011c2800047803db0880d003fffffe8504349034d83c5800046e8203fbb46003fffffe873b7b6459359f98000465145239f9d003fffffe896e0b41811a59d800045bba7719a33003fffffe8b9bee244b083af8000452746c3069f003fffffe8dc52e077bfb1b48000449422c7c6e6003fffffe8fe9d4be948aa78800044025bb05859003fffffe9209ed2e4a07925800043717d6451e3003fffffe94257d7bda4a0fa800044496953942b003fffffe96472597e56c3ad800043d02516b48b003fffffe98663e7ed02bb528000433fe941dda2003fffffe9a804346a4fd487800042b0dcba1330003fffffe9c95cf9e5aa9af68000429d944f25d9003fffffe9ea8985a9e0a1f5800043142747c816003fffffea0c360ab8a516c0800042858a6477e6003fffffea2d792666f721a8800043650929fbdb003fffffea4f239ad0cdbed3800042e76e329a99003fffffea709ea3a7f264bd800042593e13f8a2003fffffea91cb988d3e3963800041cc3d2f5f6f003fffffeab2b20c4107f8558000415b6247bb9e003fffffead355d83e9c005f8000423368b0165f003fffffeaf479f2e0de9e5e800041a6c5a61bc7003fffffeb154dab5b50726f800041f2f793608f003fffffeb3620be124e07918000420cde8f1250003fffffeb574d6855f7ec6e80004180c08fa99c003fffffeb780e1c69ba6a33800040f585c39b84003fffffeb988920b8b5c5fd8000406b92d772c9003fffffebb8bf3ca7054af080004077d59bbe2c003fffffebd8d61abdbf6b3a800040d6f6113b9a003fffffebf966b1d01d03138000404d39dadf17003fffffec198d94176b7a0e80003fc4bc6353bf003fffffec3970438d29c42b80003f3d5d500a9e003fffffec590f42ccb344d780003eb73e55da69003fffffec786b31bc024dbb80003e31f797d697003fffffec97846bf7b7a3b280003dadec4aee2a003fffffecb65bb1cece005380003d2af83bc0aa003fffffecd4f17cf286dcc080003ca91b6b98f7003fffffecf34659067da20d80003c2851428312003fffffed115ace39b894ed80003c366511c2cb003fffff 16384)) (Nat.shiftLeft 0x80007d75895b4fee003fffffca817407ea47a9b080007dc21224f2f8003fffffcac03cd5b45aa76180007d0c9ad88e14003fffffcafedb736c49123880007c4013598652003fffffcb3ce9ee500285e780007c83f612838f003fffffcb7b3eb25c02259680007bbcdc2f3409003fffffcbb90a64e4976ea480007bfd91017692003fffffcbf71d1be337c83b80007c41fe08071f003fffffcc352b10f16d634980007b775d7180e7003fffffcc72f9f16b3a12b780007babff1ef224003fffffccb0b9b4fd8dcdcd80007af403c043dc003fffffccee49f64300c7aa80007b0aac02ca0d003fffffcd2bb35fe7dfb1cb80007a7227dc5192003fffffcd690835868ce50a800079698fd40517003fffffcda5bdbc7406c95a800079cbb5afe765003fffffcde296916ce0e921800078ee7ea32942003fffffce1f1ada1aec4b2e8000791215938183003fffffce5b895d009fed2d800078e41b9f91d1003fffffce97fa7a89decf4a800079db8c50aef3003fffffced4e1be2b5daaac8000798c7e16de1b003fffffcf11c9ecda0db3ba80007885ee520dcd003fffffcf4e0d601443d76680007781fdd05dde003fffffcf89cf10e4c3706f800077c206e08616003fffffcfc59a28008a54f78000770eddb59334003fffffd001376c47dbb55a800076d6eff65f21003fffffd03c8075f7c907f18000769e902ab55e003fffffd077f296745977918000759ef0e4588f003fffffd0b2c2bc9b6b217e800074a1731f8aea003fffffd0ed14238c850dce800073a60389d264003fffffd126e7d898fca530800072acd0957291003fffffd1603eeb5f0491be8000733a021789be003fffffd199d6e4c821adcf800072d5df34d4c5003fffffd1d327192c0ab5bb800073b6bfbe6177003fffffd20cfee5e114f25c8000737bf207c19c003fffffd246dfd88e0da576800073de6a85969d003fffffd280be702a53ff9f8000731969e907e1003fffffd2ba5b84278bdef380007221c394d986003fffffd2f36d0ceeab5ef68000712c901f7bb3003fffffd32c03fa35e0900e80007038a85a59ad003fffffd36420c27fa40d2580006f472a9ecc69003fffffd39bc4faa139b73680006fbc55cb412b003fffffd3d394b2ffa2bb5580006ef5f1eccba2003fffffd40b1dcaea0a11a980006e07443e9785003fffffd442220d5a31c99780006d1a92e8db59003fffffd478aff5c78626d080006ce15c98ee05003fffffd4aefda2045d0b9f80006daa5d2e5e83003fffffd4e5d28c7b0aa2c880006d75e2b54d93003fffffd51cb0f9911aef4f80006da2f160006a003fffffd5536487dca937f080006d2cbfe50fb8003fffffd58a18f3e1aeca8080006c4231c1c40b003fffffd5c03aa894a2a28a80006cc059245061003fffffd5f68e0fee01786e80006d78b3884b37003fffffd62d4f3e65077bdf80006c9febd33f59003fffffd663a621d4a4a1ff80006bced3d28f93003fffffd69986192258ef9580006c5c2b753ec2003fffffd6cfbc6f726b0edd80006b73a9e69173003fffffd70576baa63ecc5780006ab7973acf0f003fffffd73ac5a07d8339a680006b34939933b0003fffffd7706d909a50c4f980006a4e9d7626c8003fffffd7a5955544c4c1228000698b89adf7bc003fffffd7da5075571d4fc080006a145ad5d02e003fffffd80f6610fde0b52580006930e9ae3d32003fffffd843fef1bb0c399b8000684f081f5f0d003fffffd87826e0b8011e848000676f4b7d943c003fffffd8abdf202845c69c800066918b4de74e003fffffd8df28767638777f80006713d1aa433d003fffffd912a2b5e45432d7800067a7bd486aa6003fffffd9466fc3305a3b43800067115831c70d003fffffd97a0df8bd59b6c580006634bce816b0003fffffd9ad28e5edc8c26f80006637fee7aad3003fffffd9e0211c579e70c880006609749131e4003fffffda13499877c1db64800065b6c6204a1f003fffffda460530703dbc4580006636a3845d40003fffffda79285184add4f18000668faa9a99eb003fffffdaac88ef1b8267c8800065b3f301f379003fffffdadf6358bf46945a80006650ba1cba92003fffffdb12842814a1daa280006589a86f14bd003fffffdb45503185798aa8800064b0b766aab1003fffffdb77a918afbba946800063d90716dd68003fffffdba996027a9660488000630363cfedb3003fffffdbdb183dc9d307c48000622fc465596c003fffffdc0c30a7fe344deb8000615d7734d0eb003fffffdc3cdfceaeb0bcc3800061e318cc784d003fffffdc6dbfcd947dcec48000614563d6ee15003fffffdc9e73c320174b858000607512a7129e003fffffdcceaeb02c423e7680005fa6c0085c90003fffffdcfe829459c52b8f80005eda26e7cd27003fffffdd2df02ad6c8373980005e0f41585e13003fffffdd5cf84d71c95b7f80005d464f9eb45e003fffffdd8b9bf5d4e668e080005d1023040c07003fffffddba01cd24b9dc4580005d5d 32768))
def lastLoV_q69 : ℕ := 77371248585099249771207966
def lastHiV_q69 : ℕ := 77371248587696915226408824

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 26 6 44 regW39 lastLoV_q69 lastHiV_q69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 26 6 44 regW39 loLineW_q69 hiLineW_q69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 26 6 44 regW39 loLineW_q69 hiLineW_q69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 26 6 44 regW39 loLineW_q69 hiLineW_q69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 26 6 44 regW39 loLineW_q69 hiLineW_q69 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 26 6 44 regW39 loLineW_q69 hiLineW_q69 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q69 : LinSpec 69 26 6 loLineW_q69 hiLineW_q69 lastLoV_q69 lastHiV_q69 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 69) (qMulV := 1) (cMulV := 1) (E := 26) (E0 := 6) (phi := 44)
    (regW := regW39) (loLineW := loLineW_q69) (hiLineW := hiLineW_q69) (lastLoV := lastLoV_q69) (lastHiV := lastHiV_q69)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q69
end
end O08DMod69
