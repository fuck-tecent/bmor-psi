import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankD
namespace O08DMod55
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LeafWin
namespace Q55

def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 55
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 2 28 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 3 37 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 7 8 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 13 17 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 17 13 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 19 29 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 55 23 12 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 55 30030 [2, 3, 7, 13] 144 84012 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 55) (t : ℝ) :
    O08DDensity.points 55 (1 * O08DLogShort.wheel) a t = O08DDensity.points 55 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 55)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 55 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (55 : ℕ).totient)) (23 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 55 55 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 55 110 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 55 330 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 55 2310 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 55 30030 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 55 30030 ((144 : ℝ) / 30030) ((84012 : ℝ) / 30030) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 7, 13]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 30030)
    (by decide : (17 : ℕ).Coprime 55) (by decide +kernel : O08DDensity.Invertible 55 17) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 510510)
    (by decide : (19 : ℕ).Coprime 55) (by decide +kernel : O08DDensity.Invertible 55 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 55) (by decide +kernel : O08DDensity.Invertible 55 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (55 : ℕ).totient = 40 := by decide
  have hrho : ((144 : ℝ) / 30030) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (55 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((84012 : ℝ) / 30030)))) ≤ (23 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 55).all fun a => !decide (a.Coprime 55) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 40) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (O08DLogShort.wheel * 40))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 55 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (55 : ℕ).totient)) (6 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 55 55 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 55 110 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 55 330 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 55 2310 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 55 30030 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 55 510510 rank5Q :=
    O08DEndpointRank.extend (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 55 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 55 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 55 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 40)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (55 : ℕ).totient = 40 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 16, 36, 26, 31, 12, 27, 47, 37, 42, 34, 49, 14, 4, 9, 23, 38, 3, 48, 53, 21, 6, 41, 51, 46, 32, 17, 52, 7, 2, 54, 39, 19, 29, 24, 43, 28, 8, 18, 13]
def dlList : List ℕ := [0, 0, 29, 17, 13, 0, 21, 28, 37, 14, 0, 0, 5, 39, 12, 0, 1, 26, 38, 32, 0, 20, 0, 15, 34, 0, 3, 6, 36, 33, 0, 4, 25, 0, 10, 0, 2, 8, 16, 31, 0, 22, 9, 35, 0, 0, 24, 7, 18, 11, 0, 23, 27, 19, 30]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 5 + b % 5) % 5) + 5 * (((a / 5) % 4 + (b / 5) % 4) % 4) + 20 * ((a / 20 + b / 20) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 5 (cdivP 4 (cdivP 2 ((fun _ _ => 0))))
abbrev Out (S : Type) [CommRing S] := T2 (T4 (T5 (S)))
def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage5 _) (comp (stage4 _) (comp (stage2 _) (unitTf (Out S))))
def sgn (a0 a1 a2 c : ℕ) : ℤ := e5 a0 (c % 5) * e4 a1 ((c / 5) % 4) * e2 a2 (c / 20)
theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 5) (h1 : a1 < 4) (h2 : a2 < 2) (hc : c < 40) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e5 a0 (c % 5)| ≤ 1 := e5_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e4 a1 ((c / 5) % 4)| ≤ 1 := e4_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 20)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e5 a0 (c % 5)| * |e4 a1 ((c / 5) % 4)| ≤ 1 := by nlinarith [abs_nonneg (e5 a0 (c % 5))]
  nlinarith [abs_nonneg (e2 a2 (c / 20)), mul_nonneg (abs_nonneg (e5 a0 (c % 5))) (abs_nonneg (e4 a1 ((c / 5) % 4)))]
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

def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96), ((x.f3 : ℕ) : ZMod M96), ((x.f4 : ℕ) : ZMod M96)⟩), ((((x.f5 : ℕ) : ZMod M96), ⟨((x.f6 : ℕ) : ZMod M96), ((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96), ((x.f9 : ℕ) : ZMod M96)⟩), ⟨(((x.f10 : ℕ) : ZMod M96), ⟨((x.f12 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩), (((x.f11 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96), ((x.f18 : ℕ) : ZMod M96), ((x.f19 : ℕ) : ZMod M96)⟩)⟩)), ((((x.f20 : ℕ) : ZMod M96), ⟨((x.f21 : ℕ) : ZMod M96), ((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96), ((x.f24 : ℕ) : ZMod M96)⟩), ((((x.f25 : ℕ) : ZMod M96), ⟨((x.f26 : ℕ) : ZMod M96), ((x.f27 : ℕ) : ZMod M96), ((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩), ⟨(((x.f30 : ℕ) : ZMod M96), ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96), ((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩), (((x.f31 : ℕ) : ZMod M96), ⟨((x.f36 : ℕ) : ZMod M96), ((x.f37 : ℕ) : ZMod M96), ((x.f38 : ℕ) : ZMod M96), ((x.f39 : ℕ) : ZMod M96)⟩)⟩)))

def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
def invInner_invOut (y0 y1 y2 y3 y4 j : ℕ) : ℕ :=
  bindZ (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (y4))) fun A => if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y1))) (A) else if j = 1 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y2))) (A) else if j = 2 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y3))) (A) else if j = 3 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y4))) (A) else sb (96 * nodes) (y0) (A)

def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 5; let j1 := c / 5 % 4; let j2 := c / 20
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f0 x.f20)) ((E2_invOut j2 x.f5 x.f25))) (Nat.mul 2 ((E2_invOut j2 x.f10 x.f30))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f0 x.f20)) ((E2_invOut j2 x.f5 x.f25))) (Nat.mul 2 ((E2_invOut j2 x.f11 x.f31))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f0 x.f20)) ((E2_invOut j2 x.f5 x.f25))) (Nat.mul 2 ((E2_invOut j2 x.f10 x.f30))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f0 x.f20)) ((E2_invOut j2 x.f5 x.f25))) (Nat.mul 2 ((E2_invOut j2 x.f11 x.f31)))) fun y0 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f1 x.f21)) ((E2_invOut j2 x.f6 x.f26))) (Nat.mul 2 ((E2_invOut j2 x.f12 x.f32))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f1 x.f21)) ((E2_invOut j2 x.f6 x.f26))) (Nat.mul 2 ((E2_invOut j2 x.f16 x.f36))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f1 x.f21)) ((E2_invOut j2 x.f6 x.f26))) (Nat.mul 2 ((E2_invOut j2 x.f12 x.f32))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f1 x.f21)) ((E2_invOut j2 x.f6 x.f26))) (Nat.mul 2 ((E2_invOut j2 x.f16 x.f36)))) fun y1 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f2 x.f22)) ((E2_invOut j2 x.f7 x.f27))) (Nat.mul 2 ((E2_invOut j2 x.f13 x.f33))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f2 x.f22)) ((E2_invOut j2 x.f7 x.f27))) (Nat.mul 2 ((E2_invOut j2 x.f17 x.f37))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f2 x.f22)) ((E2_invOut j2 x.f7 x.f27))) (Nat.mul 2 ((E2_invOut j2 x.f13 x.f33))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f2 x.f22)) ((E2_invOut j2 x.f7 x.f27))) (Nat.mul 2 ((E2_invOut j2 x.f17 x.f37)))) fun y2 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f3 x.f23)) ((E2_invOut j2 x.f8 x.f28))) (Nat.mul 2 ((E2_invOut j2 x.f14 x.f34))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f3 x.f23)) ((E2_invOut j2 x.f8 x.f28))) (Nat.mul 2 ((E2_invOut j2 x.f18 x.f38))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f3 x.f23)) ((E2_invOut j2 x.f8 x.f28))) (Nat.mul 2 ((E2_invOut j2 x.f14 x.f34))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f3 x.f23)) ((E2_invOut j2 x.f8 x.f28))) (Nat.mul 2 ((E2_invOut j2 x.f18 x.f38)))) fun y3 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f4 x.f24)) ((E2_invOut j2 x.f9 x.f29))) (Nat.mul 2 ((E2_invOut j2 x.f15 x.f35))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f4 x.f24)) ((E2_invOut j2 x.f9 x.f29))) (Nat.mul 2 ((E2_invOut j2 x.f19 x.f39))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f4 x.f24)) ((E2_invOut j2 x.f9 x.f29))) (Nat.mul 2 ((E2_invOut j2 x.f15 x.f35))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f4 x.f24)) ((E2_invOut j2 x.f9 x.f29))) (Nat.mul 2 ((E2_invOut j2 x.f19 x.f39)))) fun y4 =>
  invInner_invOut y0 y1 y2 y3 y4 j0

set_option maxHeartbeats 4000000 in
theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 j : ℕ) (hj : j < 5) :
    ((invInner_invOut y0 y1 y2 y3 y4 j : ℕ) : ZMod M96) = (stage5 (ZMod M96)).inv ((y0 : ZMod M96), ⟨(y1 : ZMod M96), (y2 : ZMod M96), (y3 : ZMod M96), (y4 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage5
  simp only [bindZ_eq, hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96] <;> ring

set_option maxHeartbeats 4000000 in
theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 40) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 5 < 5 := Nat.mod_lt c (by decide)
  have hj1 : c / 5 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj2 : c / 20 < 2 := by omega
  have hdiv2 : c / 5 / 4 = c / 20 := Nat.div_div_eq_div_mul c 5 4
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd, hMul]
  have hn0 : (stage5 (ZMod M96)).n = 5 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ (c % 5) hmod]
  congr 1
  unfold stage2 stage4
  simp only [hdiv2]
  interval_cases (c / 20) <;> interval_cases (c / 5 % 4) <;> (refine Prod.ext ?_ (Cyc5.ext ?_ ?_ ?_ ?_) <;> simp [sb_cast hM96, two_mul])

def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
def P1 : List ℕ := [0,5,10,15,20,25,30,35]
def N1 : List ℕ := [4,9,14,19,24,29,34,39]
def P2 : List ℕ := [1,6,11,16,21,26,31,36]
def N2 : List ℕ := [4,9,14,19,24,29,34,39]
def P3 : List ℕ := [2,7,12,17,22,27,32,37]
def N3 : List ℕ := [4,9,14,19,24,29,34,39]
def P4 : List ℕ := [3,8,13,18,23,28,33,38]
def N4 : List ℕ := [4,9,14,19,24,29,34,39]
def P5 : List ℕ := [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,30,31,32,33,34]
def N5 : List ℕ := [5,6,7,8,9,15,16,17,18,19,25,26,27,28,29,35,36,37,38,39]
def P6 : List ℕ := [0,9,10,19,20,29,30,39]
def N6 : List ℕ := [4,5,14,15,24,25,34,35]
def P7 : List ℕ := [1,9,11,19,21,29,31,39]
def N7 : List ℕ := [4,6,14,16,24,26,34,36]
def P8 : List ℕ := [2,9,12,19,22,29,32,39]
def N8 : List ℕ := [4,7,14,17,24,27,34,37]
def P9 : List ℕ := [3,9,13,19,23,29,33,39]
def N9 : List ℕ := [4,8,14,18,24,28,34,38]
def P10 : List ℕ := [0,1,2,3,4,20,21,22,23,24]
def N10 : List ℕ := [10,11,12,13,14,30,31,32,33,34]
def P11 : List ℕ := [5,6,7,8,9,25,26,27,28,29]
def N11 : List ℕ := [15,16,17,18,19,35,36,37,38,39]
def P12 : List ℕ := [0,14,20,34]
def N12 : List ℕ := [4,10,24,30]
def P13 : List ℕ := [1,14,21,34]
def N13 : List ℕ := [4,11,24,31]
def P14 : List ℕ := [2,14,22,34]
def N14 : List ℕ := [4,12,24,32]
def P15 : List ℕ := [3,14,23,34]
def N15 : List ℕ := [4,13,24,33]
def P16 : List ℕ := [5,19,25,39]
def N16 : List ℕ := [9,15,29,35]
def P17 : List ℕ := [6,19,26,39]
def N17 : List ℕ := [9,16,29,36]
def P18 : List ℕ := [7,19,27,39]
def N18 : List ℕ := [9,17,29,37]
def P19 : List ℕ := [8,19,28,39]
def N19 : List ℕ := [9,18,29,38]
def P20 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
def N20 : List ℕ := [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
def P21 : List ℕ := [0,5,10,15,24,29,34,39]
def N21 : List ℕ := [4,9,14,19,20,25,30,35]
def P22 : List ℕ := [1,6,11,16,24,29,34,39]
def N22 : List ℕ := [4,9,14,19,21,26,31,36]
def P23 : List ℕ := [2,7,12,17,24,29,34,39]
def N23 : List ℕ := [4,9,14,19,22,27,32,37]
def P24 : List ℕ := [3,8,13,18,24,29,34,39]
def N24 : List ℕ := [4,9,14,19,23,28,33,38]
def P25 : List ℕ := [0,1,2,3,4,10,11,12,13,14,25,26,27,28,29,35,36,37,38,39]
def N25 : List ℕ := [5,6,7,8,9,15,16,17,18,19,20,21,22,23,24,30,31,32,33,34]
def P26 : List ℕ := [0,9,10,19,24,25,34,35]
def N26 : List ℕ := [4,5,14,15,20,29,30,39]
def P27 : List ℕ := [1,9,11,19,24,26,34,36]
def N27 : List ℕ := [4,6,14,16,21,29,31,39]
def P28 : List ℕ := [2,9,12,19,24,27,34,37]
def N28 : List ℕ := [4,7,14,17,22,29,32,39]
def P29 : List ℕ := [3,9,13,19,24,28,34,38]
def N29 : List ℕ := [4,8,14,18,23,29,33,39]
def P30 : List ℕ := [0,1,2,3,4,30,31,32,33,34]
def N30 : List ℕ := [10,11,12,13,14,20,21,22,23,24]
def P31 : List ℕ := [5,6,7,8,9,35,36,37,38,39]
def N31 : List ℕ := [15,16,17,18,19,25,26,27,28,29]
def P32 : List ℕ := [0,14,24,30]
def N32 : List ℕ := [4,10,20,34]
def P33 : List ℕ := [1,14,24,31]
def N33 : List ℕ := [4,11,21,34]
def P34 : List ℕ := [2,14,24,32]
def N34 : List ℕ := [4,12,22,34]
def P35 : List ℕ := [3,14,24,33]
def N35 : List ℕ := [4,13,23,34]
def P36 : List ℕ := [5,19,29,35]
def N36 : List ℕ := [9,15,25,39]
def P37 : List ℕ := [6,19,29,36]
def N37 : List ℕ := [9,16,26,39]
def P38 : List ℕ := [7,19,29,37]
def N38 : List ℕ := [9,17,27,39]
def P39 : List ℕ := [8,19,29,38]
def N39 : List ℕ := [9,18,28,39]
section Fwd
variable {S : Type} [CommRing S]
abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 40, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P0, List.sum_cons]; ring
theorem fl1 (u : ℕ → S) : (fw u).1.1.2.c0 = ∑ c ∈ range 40, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P1, N1, List.sum_cons]; ring
theorem fl2 (u : ℕ → S) : (fw u).1.1.2.c1 = ∑ c ∈ range 40, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P2, N2, List.sum_cons]; ring
theorem fl3 (u : ℕ → S) : (fw u).1.1.2.c2 = ∑ c ∈ range 40, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P3, N3, List.sum_cons]; ring
theorem fl4 (u : ℕ → S) : (fw u).1.1.2.c3 = ∑ c ∈ range 40, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P4, N4, List.sum_cons]; ring
theorem fl5 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 40, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P5, N5, List.sum_cons]; ring
theorem fl6 (u : ℕ → S) : (fw u).1.2.1.2.c0 = ∑ c ∈ range 40, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P6, N6, List.sum_cons]; ring
theorem fl7 (u : ℕ → S) : (fw u).1.2.1.2.c1 = ∑ c ∈ range 40, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P7, N7, List.sum_cons]; ring
theorem fl8 (u : ℕ → S) : (fw u).1.2.1.2.c2 = ∑ c ∈ range 40, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P8, N8, List.sum_cons]; ring
theorem fl9 (u : ℕ → S) : (fw u).1.2.1.2.c3 = ∑ c ∈ range 40, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P9, N9, List.sum_cons]; ring
theorem fl10 (u : ℕ → S) : (fw u).1.2.2.re.1 = ∑ c ∈ range 40, (sgn 0 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P10, N10, List.sum_cons]; ring
theorem fl11 (u : ℕ → S) : (fw u).1.2.2.im.1 = ∑ c ∈ range 40, (sgn 0 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P11, N11, List.sum_cons]; ring
theorem fl12 (u : ℕ → S) : (fw u).1.2.2.re.2.c0 = ∑ c ∈ range 40, (sgn 1 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P12, N12, List.sum_cons]; ring
theorem fl13 (u : ℕ → S) : (fw u).1.2.2.re.2.c1 = ∑ c ∈ range 40, (sgn 2 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P13, N13, List.sum_cons]; ring
theorem fl14 (u : ℕ → S) : (fw u).1.2.2.re.2.c2 = ∑ c ∈ range 40, (sgn 3 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 2 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P14, N14, List.sum_cons]; ring
theorem fl15 (u : ℕ → S) : (fw u).1.2.2.re.2.c3 = ∑ c ∈ range 40, (sgn 4 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 2 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P15, N15, List.sum_cons]; ring
theorem fl16 (u : ℕ → S) : (fw u).1.2.2.im.2.c0 = ∑ c ∈ range 40, (sgn 1 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P16, N16, List.sum_cons]; ring
theorem fl17 (u : ℕ → S) : (fw u).1.2.2.im.2.c1 = ∑ c ∈ range 40, (sgn 2 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P17, N17, List.sum_cons]; ring
theorem fl18 (u : ℕ → S) : (fw u).1.2.2.im.2.c2 = ∑ c ∈ range 40, (sgn 3 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 3 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P18, N18, List.sum_cons]; ring
theorem fl19 (u : ℕ → S) : (fw u).1.2.2.im.2.c3 = ∑ c ∈ range 40, (sgn 4 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 3 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P19, N19, List.sum_cons]; ring
theorem fl20 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 40, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P20, N20, List.sum_cons]; ring
theorem fl21 (u : ℕ → S) : (fw u).2.1.2.c0 = ∑ c ∈ range 40, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P21, N21, List.sum_cons]; ring
theorem fl22 (u : ℕ → S) : (fw u).2.1.2.c1 = ∑ c ∈ range 40, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P22, N22, List.sum_cons]; ring
theorem fl23 (u : ℕ → S) : (fw u).2.1.2.c2 = ∑ c ∈ range 40, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P23, N23, List.sum_cons]; ring
theorem fl24 (u : ℕ → S) : (fw u).2.1.2.c3 = ∑ c ∈ range 40, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P24, N24, List.sum_cons]; ring
theorem fl25 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 40, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P25, N25, List.sum_cons]; ring
theorem fl26 (u : ℕ → S) : (fw u).2.2.1.2.c0 = ∑ c ∈ range 40, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P26, N26, List.sum_cons]; ring
theorem fl27 (u : ℕ → S) : (fw u).2.2.1.2.c1 = ∑ c ∈ range 40, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P27, N27, List.sum_cons]; ring
theorem fl28 (u : ℕ → S) : (fw u).2.2.1.2.c2 = ∑ c ∈ range 40, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P28, N28, List.sum_cons]; ring
theorem fl29 (u : ℕ → S) : (fw u).2.2.1.2.c3 = ∑ c ∈ range 40, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P29, N29, List.sum_cons]; ring
theorem fl30 (u : ℕ → S) : (fw u).2.2.2.re.1 = ∑ c ∈ range 40, (sgn 0 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P30, N30, List.sum_cons]; ring
theorem fl31 (u : ℕ → S) : (fw u).2.2.2.im.1 = ∑ c ∈ range 40, (sgn 0 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P31, N31, List.sum_cons]; ring
theorem fl32 (u : ℕ → S) : (fw u).2.2.2.re.2.c0 = ∑ c ∈ range 40, (sgn 1 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P32, N32, List.sum_cons]; ring
theorem fl33 (u : ℕ → S) : (fw u).2.2.2.re.2.c1 = ∑ c ∈ range 40, (sgn 2 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P33, N33, List.sum_cons]; ring
theorem fl34 (u : ℕ → S) : (fw u).2.2.2.re.2.c2 = ∑ c ∈ range 40, (sgn 3 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 2 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P34, N34, List.sum_cons]; ring
theorem fl35 (u : ℕ → S) : (fw u).2.2.2.re.2.c3 = ∑ c ∈ range 40, (sgn 4 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 2 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P35, N35, List.sum_cons]; ring
theorem fl36 (u : ℕ → S) : (fw u).2.2.2.im.2.c0 = ∑ c ∈ range 40, (sgn 1 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P36, N36, List.sum_cons]; ring
theorem fl37 (u : ℕ → S) : (fw u).2.2.2.im.2.c1 = ∑ c ∈ range 40, (sgn 2 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P37, N37, List.sum_cons]; ring
theorem fl38 (u : ℕ → S) : (fw u).2.2.2.im.2.c2 = ∑ c ∈ range 40, (sgn 3 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 3 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P38, N38, List.sum_cons]; ring
theorem fl39 (u : ℕ → S) : (fw u).2.2.2.im.2.c3 = ∑ c ∈ range 40, (sgn 4 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 3 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage5, P39, N39, List.sum_cons]; ring
end Fwd
def G : GroupSpec 55 :=
  mkGroupSpec 40 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 40, res c < 55 := G.res_lt
theorem dl_spec_all : ∀ r < 55, r.Coprime 55 → dl r < 40 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 5 := by decide) (h1 : a1 < 4 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

def slotIdx : List ℕ := [36, 47, 61, 54, 58, 44, 55, 69, 62, 66, 60, 71, 46, 39, 43, 52, 63, 38, 70, 74, 51, 40, 65, 72, 68, 59, 48, 73, 41, 37, 75, 64, 50, 57, 53, 67, 56, 42, 49, 45]
abbrev E_55 (u : ℕ) := { x : ℕ // x = O08DBankF.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_55 36 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_55 47 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_55 61 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_55 54 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_55 58 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_55 44 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_55 55 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_55 69 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_55 62 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_55 66 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_55 60 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_55 71 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_55 46 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_55 39 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_55 43 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_55 52 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_55 63 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_55 38 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_55 70 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_55 74 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_55 51 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_55 40 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_55 65 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_55 72 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_55 68 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_55 59 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_55 48 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_55 73 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_55 41 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_55 37 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_55 75 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_55 64 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_55 50 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_55 57 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_55 53 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_55 67 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_55 56 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_55 42 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_55 49 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_55 45 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 40 → rowExp c = O08DBankF.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | _ + 40, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 40) :
    rowExp c = packed 24 n1 (fun i => count 55 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 40 0 (fun j => decide (slotIdx.getD j 0 < O08DBankF.unitSlotsA.length ∧ O08DBankF.unitSlotsA.getD (slotIdx.getD j 0) 0 = 57 + res j)) = true := by decide
  have hm := (allRange_eq 6 40 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankF.expRowA_eq_packed (slotIdx.getD c 0) 55 57 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankF.slotVal_q55 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 40) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 55 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
theorem hre_M (M : ℕ) : ∀ c < 40, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk





def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 40 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

def get_Cyc5 (x : X4T ℕ) : ℕ → ℕ | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2 | _ => 0
def get_Qi_Cyc5 (x : (X4T ℕ × X4T ℕ)) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2.1 | 2 => x.1.2.2.1 | 3 => x.1.2.2.2 | 4 => x.2.1 | 5 => x.2.2.1 | 6 => x.2.2.2.1 | 7 => x.2.2.2.2 | _ => 0


def loLineW_q55 : ℕ := (Nat.add (Nat.add 0xed2b2a3a516da3f580003cac68f4db16003fffffed49887a1639c46b80003c2bb06cdada003fffffed679e5cbc158e7080003bac07f38b5f003fffffed8574644af78bd080003b2d6d5bdbd4003fffffeda30b2c06be1c9280003aafe9aab702003fffffedc06327e08dfdac80003a3356a4964d003fffffeddd7cd3cf2c9f37800039b7d84ae6af003fffffedfa58d18dd398ea8000393d6c216c0d003fffffee16f78defcf9e018000396a743a4795003fffffee33a4bb70b2e5b1800039c4907af027003fffffee508eab2859a7208000394a0ac9297d003fffffee6d33bbe511c735800038d087e46b10003fffffee899c0a18c1ad018000385803ccb3b8003fffffeea5c816c1582f9c800037e08063e6f6003fffffeec1b8621317c46e8000379507084e44003fffffeedd7c18af6287ae8000386dc347aaf6003fffffeef9ba00f39e4fdd800037f61dfc16af003fffffef15b513e046c7a58000377f7991a165003fffffef3174e18f67523780003709cbb1afa0003fffffef4cf9d13d583e3d800036951877464e003fffffef684467b0f7cff4800036215bc4be6b003fffffef83551fbc061a4c800035ae93a28dac003fffffef9e2c6ce5b6b4688000353cbdf92a48003fffffefb8cadc988f48e8800034cbd8c3839f003fffffefd330d2e88c5af58000345ca5fa090a003fffffefed5efb089c9ac18000356540cca9eb003ffffff0081230c6f39f19800034f413e9c1ad003ffffff0228c43f68c74c180003483d3e854a1003ffffff03cce38a8b53f4f800034be4a94b6ef003ffffff05725f0aa3115698000351cb919a6df003ffffff071bb55aea2b47b800034ac34c533dc003ffffff08c117a0b25c4498000343c99c5eeae003ffffff0a62fd0f249c0af800033cdee970b16003ffffff0c016d31ac7bb9f8000336028f711d0003ffffff0d9c6f17826bf4f800032f34f24c389003ffffff0f340a2b80d7859800032906b42a3a3003ffffff10c86dd5e5865b88000339340da6bc9003ffffff12652d848c7d98980003325cef172fa003ffffff13fe5d9a9ddbd43800032b9b20e08d0003ffffff15942c87cd3e3648000324e407494b9003ffffff17269f2b16a771e800031e3b5b60077003ffffff18b5bd86459dc918000317a09d18e3a003ffffff1a418e799ca75b6800031113cf8e558003ffffff1bca18f4bf6de23800030a94d43fdc0003ffffff1d4f6401968ef618000304238f83b93003ffffff1ed1766b1ce76c080002fdbcc83aed4003ffffff2050564c3becec480002f769d6888e9003ffffff21cc0c7ee73e4cd80002f17cae83952003ffffff2344b6d1e2d4a0d80003023d7d4c07b003ffffff24c5ef83cb7550380002fbdec065509003ffffff2643df901891aca80002f58d528fa9a003ffffff27bea6ccb3349bc80002ef49399c02d003ffffff29364c0c2126a6580002faaf38f2868003ffffff2ab33170cd98aed80002fa14b2163a5003ffffff2c30a09abe3272980002f3c7f097a2e003ffffff2daa84dbf5639a180002ed885893f9d003ffffff2f214a05c0b6c3580002e755ed75c56003ffffff3094f591cafb15a80002e130b530f6e003ffffff32058e87f57e95080002db1528b113c003ffffff33731a8ffb1c1e080002d50ccba7cf5003ffffff34dda23c2a602e480002cf0e04e26da003ffffff364529cfacf7fdd80002c91be327ba1003ffffff37a9b850c705b5b80002c3364c73fb2003ffffff390b5416591890e80002bd5d26333e9003ffffff3a6a03372b1566a80002b7907725f49003ffffff3bc5cc06e4c6ba480002b24cb60de96003ffffff3d1ed736324144a80002c34f78ce7e0003ffffff3e809fa7a3f0cc580002bd76fe7fd81003ffffff3fdf5bc09eec56480002b7aab6bc490003ffffff413b31ad5f5ade480002b1eaa8c13f3003ffffff429427922acfb8380002ac33ea20bb6003ffffff43ea42eef33c09280002a68ed3ef66e003ffffff453d8b97771714680002a0f2fac785f003ffffff468e05a96db9a9f800029b62d504dcd003ffffff47dbb74855d08578000295de6b37f93003ffffff4926a770f0b7416800029065a33b5c3003ffffff4a6edadd4c73fec800028af9137bfda003ffffff4bb457d03f6f1d6800028596dca1040003ffffff4cf723aeb0febd08000280406b6917a003ffffff4e37446b5372a1b800027af53c911ff003ffffff4f74bf8f7a8b7b78000275b53743c06003ffffff50af9aafecf3650800027f7bbbdc851003ffffff51eef8bd14a258180002824dfa0ffe5003ffffff533074abec43c43800027cff5031113003ffffff546ef4d60da47f88000277bbb610228003ffffff55aad33ad772a028000272835573ccb003ffffff56e4156554c11ff800026d534d32d6d003ffffff581ac048107ce508000268334188286003ffffff594edb00812da9980002631ba12e037003ffffff5a80695de0b5690800025e0e9d41740003ffffff5baf71319c9cd1b80002590c6000bf6003ffffff5cdbf7dc53b532b8000254149195580003ffffff5e0602a806101a0800025524bd9a0c5003ffffff5f30427d2a29f78800026137d332ecd003ffffff60612eeb17f84cc800025c2f7f4fe29003ffffff618f4733b4d6540800025731e5f3031003ffffff62bae0b5f68a93680002523eb1548af003ffffff63e400853b6bb1d800024d55ea53482003ffffff650aac11236e4b5800024c359437972003ffffff66307786cf29aed800025a8f7947b50003ffffff675e0ede26a7793800025595d8d6e1e003ffffff6888da568aa99108000250a34608dab003ffffff69b12d77f96d4ec (Nat.shiftLeft 0x1dac5ba7003fffffdde2bfee4eedbc0680005e0bc2968fb0003fffffde11cc5463b4432580005d4256d5bb80003fffffde406da9c3521df780005d2d0600a173003fffffde6ef76d2777ef6680005d6979731dfe003fffffde9dafd69593e71080005dfc9e7584c1003fffffdeccb7249069d61280005d337ebdec26003fffffdefb51199812880c80005c6cf7fc2b49003fffffdf2987b96ecf2b2f80005ba70ed80061003fffffdf575b719868fdf080005ae3eb71cfaf003fffffdf84cd9090b2521280005a21d7e08ef7003fffffdfb1de8498a8ddd2800059bce91e854d003fffffdfdeb0dff60e3dd880005a28a79dfef1003fffffe00bd12b1c55f10780005aa6c0347537003fffffe039185c25185d8680005a2d8230f29d003fffffe0663a9741c337958000596d1b1a2de8003fffffe092f12ec275ae86800058ae4cb83bee003fffffe0bf485efcfccfab800058a09b801181003fffffe0eb8c736841931c800058ba2e12dfa8003fffffe117f5594e214dba800057fd0120b797003fffffe143f3df4595061880005741431c7295003fffffe16f947b161b7cdd80005687252f5d6d003fffffe19ad821cef1f1968000573ac614d757003fffffe1c66eddc55c5a538000569a351cbc49003fffffe1f1c1787414e465800055e18b5b29ec003fffffe21cb2482b1e8cc68000566d69191d8e003fffffe247dd8cd688e270800055f76f0b97fe003fffffe272e3f7aada16ae80005540362af2e0003fffffe29d841272c95b238000548a7e08f2d6003fffffe2c7c9666c536c47800053deff5283aa003fffffe2f1b6fb49ded075800054a8218937e8003fffffe31c0d76ca213cfd800053f3bf3278f8003fffffe3460761153063ba80005340dda63f5d003fffffe36fa7cfc016a6068000528f79a7f673003fffffe398efa13c88ae78800051ed1d82ae1c003fffffe3c1e334f1033c4b800052b4f46aa2cc003fffffe3eb41207bfa5bb580005285cac2cdfe003fffffe41478c9dd748c47800052d8d5150cf6003fffffe43df02d4d1df0948000522872e5ad89003fffffe467047c0023d0418000517984a28792003fffffe48fc14901eb20b0800050cc0947677b003fffffe4b827584032df418000501fabc03236003fffffe4e0374f6afc7a9e80004f755f23f597003fffffe507f21bb915f28c80004ecc2c6025b9003fffffe52f583bb7fb180080004e245c401a04003fffffe5566a74b62617b480004e288548a13f003fffffe57d73ea1bc50e1c80004e5a39cbe299003fffffe5a4ab675f7a6a2980004e9655be23d5003fffffe5cbeb90e59ebb0e80004e8ea6883875003fffffe5f33d532c29bf5f80004de77ebecb80003fffffe61a311da08fa32c80004d41bb2741c5003fffffe640d206ae17e28a80004c9d54d36c23003fffffe66720bc0597557e80004bfa4af2419d003fffffe68d1dec5a7b9ffc80004ca2fbd925fb003fffffe6b3653e505ad08a80004c3757262d5a003fffffe6d98a112e21cb7080004b9536b78334003fffffe6ff54b7be3a813180004af46dc55df7003fffffe724cef9c1bfb7da80004baad02f7edf003fffffe74a9b6674cb7dfc80004b355511d9ca003fffffe7703dff51ec245a80004a956a4afd12003fffffe79588bf66978a35800049f6d23f88b2003fffffe7ba843356bdc55580004959880534f0003fffffe7df3102ab8af187800048bd8cf6b238003fffffe8038fd3d3b8308c80004822da549db4003fffffe827a14b20d45e2c800047896f4b1df6003fffffe84b660cd5940149800046f14947fb0d003fffffe86edeb3858841c78000465a6581abfa003fffffe8920bf1502778fe800045c4c370314c003fffffe8b4ee673269098d800045305e6127f0003fffffe8d7869f93a57f588000449d31a1daff003fffffe8f9d54316f8a0248000440ad9819b5d003fffffe91bdad4f465f7b68000437a7eff1a2b003fffffe93d98358dff91198000445247f04bd3003fffffe95fbb3a16d87efd800043d914974a8d003fffffe981acc03fc48a7180004348cfe1d756003fffffe9a3513319323fd3800042b9beb8a3d4003fffffe9c4ae14825bbd1a800042a652a78a2d003fffffe9e5f828bd1cef7b8000431cf7129582003fffffea078f8ca74666258000428e513e786e003fffffea28d6bf6ba7a9ba8000436dbd6a68db003fffffea4a888259a1950e800042f022b656e9003fffffea6c048380648ad680004261edcb6fc7003fffffea8d357c4afd8bde800041d4e3e59dbb003fffffeaae2001c3de67808000416382f1a31b003fffffeacecc85f09d39688000423c01273a92003fffffeaeff0158f729e10800041af5957d8ad003fffffeb10c7cc72ec4875800041fb65f0e50b003fffffeb31bc2b875a6f40800042155b45c80e003fffffeb52cf9c3e782d6e80004188b2b4361b003fffffeb73941c54808b3a800040fdf4779521003fffffeb94133868bb7b6580004073fc9c65a1003fffffebb44d42209d4810800040801f53c7bf003fffffebd4846a555e316f800040deea1dff20003fffffebf4fc8cc7ed870f800040558bd98b6f003fffffec15276ed2b3b21b80003fcd0516c229003fffffec350dfd934df91680003f45a0f66c96003fffffec54b0d9a865808f80003ebefdf3f24d003fffffec74107dfd5ffbd180003e3a312d8cdc003fffffec932db5bc6be2d380003db620c4f0a0003fffffecb208d0749de37980003d3327a53de5003fffffecd0a26e8153a72980003cb14154749b003fffffeceefb19e126474b80003c306db5ed37003fffffed0d135b697d58a180003c3e6154c0eb003fffff 16384)) (Nat.shiftLeft 0x80007d8393e906ea003fffffca794567ab584c5f80007dd0eccc434a003fffffcab825b01b6ece7c80007d1b8526e6c0003fffffcaf6c272261f1e0980007c4ed83ef854003fffffcb34dd7267caceae80007c92c6b032eb003fffffcb733325e22b737e80007bcb874250dc003fffffcbb10bfadb3def9880007c0c4c0aa74b003fffffcbef1ef1810883d480007c50939b3f6e003fffffcc2d3997d41260cf80007b86028d1620003fffffcc6b09135e4c03c080007bb958729c99003fffffcca8d6d1a545355680007b012cf80ad0003fffffcce665f0d7e2c2b680007b179a180a04003fffffcd23e0ec914703ec80007a809c2c6012003fffffcd6131c67648802b8000797829c4bf27003fffffcd9dedcf1181364f800079d9fd1d770a003fffffcddad0ebd224bd36800078fbba6312de003fffffce17578c8574a98d8000791edaf54021003fffffce53d6a8166c18fa800078f23fcca81c003fffffce904ffbb44e705f800079e99e9bd834003fffffcecd43632c53e7d780007999521044ac003fffffcf0a209dfaeeada2800078940684f2ec003fffffcf466ad242c9ccac800077900eefcc71003fffffcf8232c863934e15800077cea8dfa325003fffffcfbe0bcf8c399eb28000771cd70f5830003fffffcff9a7f474b89cad800076e3b7be3283003fffffd035094debc514e8800076ac75d5e89a003fffffd0706fcdee955f3b800075accac8e38c003fffffd0ab46233e33bed4800074af45761fdf003fffffd0e59dd44531dd56800073b4023d39fa003fffffd11f77ca87ccdcdf800072ba93912e37003fffffd158d50b61e187de80007347c0cb5cd8003fffffd19274f82f9a9b98800072e36d6ce96d003fffffd1cbd983c5e950b8800073c3444df15d003fffffd205ba76afd0e73680007389829d7393003fffffd23f8f08a9630f0f800073ea92c6b60e003fffffd27979226ce188d080007326e15186cb003fffffd2b31708a764e4748000722f330473e7003fffffd2ec2ea371c1d25180007138cd027b00003fffffd324cb3560d9e3348000704607687238003fffffd35cee74ec365b5180006f548161374c003fffffd39498b5d95f7ea780006fc84b2e0f14003fffffd3cc7354bfec5fd480006f0333071eac003fffffd403fdaf05a82e1b80006e147894de61003fffffd43b07ecb69926a780006d27bec6bdda003fffffd4719bcdf26d297680006cee67b0bbff003fffffd4a803f1927a5e4880006db6a33b8ae6003fffffd4dede7d5e9c302280006d82ead4ab76003fffffd515aeea1fd0cdec80006dafd2bd6506003fffffd54c7755d24aaed480006d39b1b05f93003fffffd58322cd81dee14780006c4f1abfef18003fffffd5b94a5e73a98caf80006ccd1e5db0fb003fffffd5efa7c410084efc80006d858d9b9d54003fffffd6266d31c100189380006cabd2c34113003fffffd65cc73ce54a0dd980006bda9811b7a9003fffffd692af8a32a4903580006c6801eb5d65003fffffd6c8e9524c03a2b080006b7f74b052ce003fffffd6fea95c3dc4acf880006ac343712b0e003fffffd73402ba8191e49f80006b404dd36dbf003fffffd769abcc67a800d680006a5a5487b8fe003fffffd79ed94568dc1a12800069971dd53297003fffffd7d39e09683a95a680006a1fcc7be31a003fffffd808b571db08e9068000693c4a7927ec003fffffd83d53eb0af5be848000685b6a70c45d003fffffd87181cdba54e38f8000677bd3f2df34003fffffd8a53fb3f6020e148000669dda8c0865003fffffd8d88eadbc9b2e6b8000671ffca1c89f003fffffd90c149b3472b253800067b3da23669d003fffffd93fea2d8a4925578000671d85228405003fffffd973853120e3e043800066401bf3c992003fffffd9a6a56c11832dd480006642fb41f5cb003fffffd9d9b8c8e3de171a8000661587f5efbd003fffffda0cd17aba1cbca4800065c2b3ed3f38003fffffda3fa4fe8cfcce9e8000664287b0df11003fffffda72c6c45a6830dd8000669ad706d1d6003fffffdaa621511ae7b68e800065bfd94a92fb003fffffdad90156dfa9a9198000665c99a9f841003fffffdb0c29f746221af2800065957a27a314003fffffdb3ef92df695b584800064bb94c92b66003fffffdb71572db2e6a59d800063e4c4860e90003fffffdba349b0dd1ed9ca8000630f1facb2c3003fffffdbd4d154fd7785888000623abbc2be77003fffffdc05eeddbbfbe695800061691e76c84c003fffffdc36a3859b1548db800061ee9b41e46a003fffffdc678feac21540b980006150153ecc42003fffffdc984201487a3ce5800060809e87a27b003fffffdcc8827c32a6df7080005fb245ae754e003fffffdcf85ba6ab80cd8980005ee5a2051ba1003fffffdd27ce732c00956680005e1ab1e10dce003fffffdd56dbe0da055bf780005d50d4826ed2003fffffdd85847ebc1f9e0e80005d1b6b148705003fffffddb405977277710e80005d68 32768))
def hiLineW_q55 : ℕ := (Nat.add (Nat.add 0xed2f177ffbd50d0480003ca4d20ca201003fffffed4d8f189f15291d80003c241e4910d3003fffffed6ba173f7e5d96480003ba47aa12f8e003fffffed8973fde20a480180003b25e4cf992d003fffffeda7073c43ebe51580003aa858438f10003fffffedc45bb5fcb4e15b80003a2bdc1e5830003fffffede171edb512325e800039b062a5839f003fffffedfe4a691a6f951d80003935e9e16a08003fffffee1ae5a9b93b1f3280003962d7be2191003fffffee376ff481d12186800039bd32b6c47b003fffffee54759b3006c7ff80003942b1ea699a003fffffee71173c43c72000800038c934294d28003fffffee8d7c1ee01fdf7880003850b9336bcb003fffffeea9a4c258bd78d5800037d93ae384a8003fffffeec591a615add90b8000378de7e5f490003fffffeee1488a88cf28c2800038668884044d003fffffeefd8c361469a21d800037eeec842608003fffffef1983f3651c5f07800037784921a06d003fffffef35405e6b7ea11c80003702a4827e40003fffffef50c1f68b4bfef58000368df68035f4003fffffef6c093714e144448000361a3f068d96003fffffef87169b4a039720800035a77c119240003fffffefa1ea9d73762c5e80003535aba289aa003fffffefbc85b6d66cf255800034c4cbcd2d2a003fffffefd6e85fbbaa4bff80003454f7606a0a003fffffeff1131dbb7235998000355e431bdfb7003ffffff00bc2e4d37f5ea9800034ed1b77f542003ffffff02639b567f4c4c18000347ce4f1a22e003ffffff040786a267b4b62800034b72c80add8003ffffff05aac01ac7958d380003515d991b853003ffffff0755ec80614e550800034a556781f27003ffffff08fb1b562d6e5fb80003435c51260d1003ffffff0a9ccd97bcc66be800033c71b2c7771003ffffff0c3b0a8165989aa800033595f0e0007003ffffff0dd5d98139bf0e3800032ec8692c6ea003ffffff0f6d41b4f57603b80003289d7b2a7d6003ffffff110156ac34228f38000338c87e059d0003ffffff129dfb66b6a5f2b8000331f6431296f003ffffff1436fa9563d2868800032b304101e67003ffffff15cc96202672fe2800032479c31c762003ffffff175ed6ee00e99c5800031dd12ea725c003ffffff18edc368f7b91c8800031736c9350bd003ffffff1a7962a8fb3fbc38000310aa548a4d1003ffffff1c01bba6322a79a800030a2bb3c1a47003ffffff1d86d55b810bee18000303bac995cb0003ffffff1f08b682bf531c680002fd585eae755003ffffff2087666b995a60080002f70183b5f2b003ffffff2202ea6dc2bfcd880002f1173a7f351003ffffff237b52416f5e04c8000301d66bea3f0003ffffff24fc67a513cf30780002fb77c7c97a4003ffffff267a273c31816e380002f526b759efa003ffffff27f4be42ab3094680002eee2fb05c60003ffffff296c337370dfcb980002fa4671e101b003ffffff2ae76f4b0c8bfce80002f9af7562cfd003ffffff2c662412c77f36380002f362cdd8724003ffffff2ddfd91d0a25b5d80002ed239123dac003ffffff2f566e91754db4680002e6f18305cf2003ffffff30c9eae69d1242d80002e0cc667a129003ffffff323a54b684c8f8c80002dab5701c59e003ffffff33a7b302050272b80002d4a937f591e003ffffff35120aa4c65ce0d80002ceaacf2abb6003ffffff36796391acce94d80002c8b90c474fe003ffffff37ddc3855b098cc80002c2d3d47457d003ffffff393f30e5bd23aa080002bcfb0d1dc0e003ffffff3a9db1cabbaea8780002b72e7bb2bd8003ffffff3bf94c5fe0c4ecc80002b1eccf78277003ffffff3d52114309586c380002c2ee85a24b3003ffffff3eb3bfbf637fc3b80002bd162942016003ffffff40124e3e21e71a580002b74a419a4fd003ffffff416df6c1897f95c80002b18a93c4661003ffffff42c6bf56245856480002abd7ddf7a66003ffffff441cae988fbd13c80002a62f7f58065003ffffff456fc929abb415080002a093c5f8ad1003ffffff46c016425b012c0800029b040155709003ffffff480d9b81edf2a3380002957ff8b0e01003ffffff49585ea5e460fd880002900792bb721003ffffff4aa06590112cd88800028a9a6d7d4b7003ffffff4be5b5f53da7b958000285390cd7025003ffffff4d28559f3684d12800027fe2fdc0295003ffffff4e684a3b170ef55800027a983111fbb003ffffff4fa599699e6ecd28000275588fa268e003ffffff50e048b0a99818f800027f1c4fbe975003ffffff521d74380af2cc28000281f220c8d4b003ffffff5360c7033963fa2800027ca39819012003ffffff549f1be2ff957068000277606153f7e003ffffff55dacf2084cdc7980002722822d10dd003ffffff5713e638be0da68800026cfbc6e8fb5003ffffff584a671b650f59b8000267d8d6a0256003ffffff597e5621a9bf5238000262c1595180e003ffffff5aafb9c1ab1febe800025db4b9c3673003ffffff5bde970b706fe988000258b29f9e34a003ffffff5d0af3421f0552f8000253bb3753bc1003ffffff5e34d3be40d12af8000254c8c313ff6003ffffff5f5d3ed2cd9b4f48000260df4bc89ae003ffffff608fa790e45f739800025bd75bc04a0003ffffff61bd96243eb8b638000256d9e6ba2bb003ffffff62e905f76e3a0578000251e717c1422003ffffff6411fc5c59adf8b800024cfeb827e6f003ffffff65387e8b94c0d43800024bdbbb16b28003ffffff665d0a78d001ba7800025a38d7a71a4003ffffff678b8ab4fe86afc80002553f9d334e8003ffffff68b62d5c73a614a80002515d04db244003ffffff69de5c8f961787c (Nat.shiftLeft 0xf3ea1ef2003fffffdde8759fef93b06080005e0129591ab6003fffffde1780cbdcb352b980005d386fbf6eb3003fffffde461d83456d690f80005d2249ff6b8e003fffffde748a0aee134b1780005d5f72029fc8003fffffdea34fb555d2e6a980005df22aa833ff003fffffded257e2add20d4880005d29b9fbf552003fffffdf00ed3f236011df80005c62904abf64003fffffdf2f1eed26992a8d80005b9d7d941e96003fffffdf5cee293373b8eb80005ad993f99bab003fffffdf8a5b50c84aa6c280005a1786a0384b003fffffdfb7678f8a1a0f4c800059b26e68f359003fffffdfe426e3a04474e680005a1e6bd2ff50003fffffe0115095a0e087f780005a9cfc62011e003fffffe03e888043f9231f80005a235be40656003fffffe06bb05ec80e38c180005962fb20db93003fffffe0986254c902b94d800058a4331e90cc003fffffe0c4b4e5c5b2970b8000589651db2eec003fffffe0f0db717805c7ff800058b026374333003fffffe11d5861ef0e5d80800057f2e755c782003fffffe14952501904b24e800057374854707c003fffffe174ee6a44024d4f8000567d30edbf90003fffffe1a02d77bf7d4d2f80005730a9048578003fffffe1cbbbf92c0950748000569052ea8b65003fffffe1f70d72662b8f23800055d7b400b259003fffffe221f9c00f5031e7800056641ceb9cbd003fffffe24d15a839c9bbea800055eda9e8a4e3003fffffe278222bd5555a9f8000553673b4e45d003fffffe2a2bdd8090384b080005480c6907b71003fffffe2ccfeacafbb0e45800053d5d4ae0a7b003fffffe2f6e6a47eb7eb9a8000549e786d6e5c003fffffe321399139a96dc7800053ea21231aae003fffffe34b2f11e84e7179800053374682453b003fffffe374cb2457cd594c80005285e56f3dc9003fffffe39e0e854f00f56f800051e40a20bab0003fffffe3c6fbf4175834d0800052ab774041b8003fffffe3f056fbe1fdcf758000527c1dbecc14003fffffe41973d3fe80eb7d800052cf6ad8177f003fffffe442fd1a1f57a3e18000521f0ba5a7f3003fffffe46c0d0cbd7ef84880005170248e097f003fffffe494c58be76f4aa6800050c2b06abed8003fffffe4bd274f14a6e84180005016cc3ac4ea003fffffe4e5332207fee63c80004f6c14d0bb93003fffffe50ce982ce9b4c3980004ec2e5312013003fffffe5344b5eb734402380004e1b209c4b60003fffffe55b59566ea35eb580004e1f1f1ef313003fffffe582437dedc6682480004e510db6255d003fffffe5a9919037158d2a80004e8d000134a8003fffffe5d0b2a28a1c028780004e858e26105a003fffffe5f81ac304e61eb880004dde6dc0dcea003fffffe61f0a60140a3def80004d38ad99810a003fffffe645a71c3af15ed580004c944ed93c1c003fffffe66bf1a927c007d880004bf14c817999003fffffe691eab30be51ee780004c99d19ce431003fffffe6b8243b82e89b5f80004c2e68aa10f7003fffffe6de4e4e5d0eeb8d80004b8c4fea96f0003fffffe70414da0605eb4b80004aeb8ea8b8d5003fffffe7298b0332bba58780004ba1c9b9ccfd003fffffe74f4bde87edac3580004b2c8a4d2b0e003fffffe774f19a5216ff2080004a8ca32f0909003fffffe79a384cd2ae0927800049ee0ecd60cc003fffffe7bf2fb5586df77380004950cc6b9d64003fffffe7e3d87be0fecf12800048b4d536c220003fffffe8083345fd19e3f48000481a2a6f5795003fffffe82c40b9e676376f80004780c763d590003fffffe850017b82198940800046e8a9544b4e003fffffe873762d47d53f8e80004651cd99722a003fffffe8969f6f69496b34800045bc2f7d9919003fffffe8b97de1b05e293980004527ce6531de003fffffe8dc1223af23376480004494a9cb34aa003fffffe8fe5cd29da2102880004402e21508a2003fffffe9205e9cc72fbecc80004372035f2e84003fffffe94217e499e9c68280004449a1d6bc5c003fffffe96432854e2961e4800043d0aa147c0b003fffffe9862453d0cf1d56800043406da0e7a7003fffffe9a7c4e27b90168c800042b160af498e003fffffe9c91de9efdebd028000429dcaae33ef003fffffe9ea4aab4c76a14580004314aa3fe951003fffffea0bf757b9c0fd90800042860cbddba6003fffffea2d3ab494c4e878800043653e389b55003fffffea4ee54588b6a08d800042e7ef8ee937003fffffea70608d598a8cd680004259bf067398003fffffea918dc2b9864141800041ccbd831ceb003fffffeab27476993fe09f8000415b9565ce05003fffffead3187fc4c6904e80004233e83ba88c003fffffeaf43cb6e01467a1800041a744c7da4d003fffffeb1510aed4741bd9800041f329604b9f003fffffeb35e3eb0f27df418000420d5c7ed1df003fffffeb5710c3e8606e00800041813de0abb0003fffffeb77d1b6a9cecbb5800040f602aac9f2003fffffeb984cf98c3607c08000406c0f54cd8f003fffffebb88353bf316c9a800040780518543b003fffffebd89a60d0fc9858800040d77191813d003fffffebf92b1ec0bd4df88000404db4f15114003fffffec19523e9ab5a53480003fc536db0840003fffffec39352b545dcf2f80003f3dd75deb78003fffffec58d467a3512ff780003eb7b7c4fdc9003fffffec783093534a190680003e3270d21023003fffffec974a0a4fa94ed980003dae651b540e003fffffecb6218c7e698b7380003d2b70a252e7003fffffecd4b793c54c47e080003ca993336db9003fffffecf30cabadaced2d80003c28c86b9a59003fffffed11215c80d1c00680003c368f807991003fffff 16384)) (Nat.shiftLeft 0x80007d768365f78d003fffffca810119097d157080007dc2ba142172003fffffcabfca442c8efe5580007d0d92e0f95b003fffffcafe6954b99597c880007c40b94cbe39003fffffcb3c78446b6abeaa80007c84ec154892003fffffcb7acd620f2fee6380007bbd8029a337003fffffcbb899882a0d92b880007bfe85337f23003fffffcbf6ac981b64bc5b80007c42a076d86e003fffffcc34bae548c8bccf80007b784fd2cd08003fffffcc728a38492c5cd380007bac9f94b642003fffffccb04a3cbc70fb6a80007af4f41be9b8003fffffcceddb05e5b458aa80007b0b4a4a69f2003fffffcd2b44ca594307f280007a7316673afe003fffffcd689a0c2727404f8000796a7d8b4734003fffffcda55009ebeb0485800079cc51d11c8b003fffffcde22931490fe3ad800078ef6a54c51a003fffffce1eadebc731d7c680007912af862736003fffffce5b1cc668c76917800078e4b502ff31003fffffce978e439687585a800079dc24becd97003fffffced475c908fcd4708000798d666766e5003fffffcf115e59b70eed1680007886d59a0575003fffffcf4da2409786f0c680007782e444ae37003fffffcf896464a54869b6800077c29bf18eaf003fffffcfc52fce75451ccd8000770fc259271c003fffffd000cd7d3c21d629800076d7830d06c9003fffffd03c16e4e4dbdae98000769f733276a9003fffffd0778962d4f424c68000759fd2e388b7003fffffd0b259fa0343ae91800074a2544b13c4003fffffd0ecabd1785b7af4800073a6e3e1b3f0003fffffd1267ff6ba10f278800072adb019acce003fffffd15fd7793216bf018000733a9037b468003fffffd1996fbb0be1457d800072d66c9001ac003fffffd1d2c04fa69f56d8800073b74c58b912003fffffd20c985bbcfca2b28000737cce2ae8cb003fffffd24679a9516b0134800073def55dc7d7003fffffd280588be5dc5dbb8000731a443b729f003fffffd2b9f607d466f665800072229d139cf5003fffffd2f307fd50fc56378000712d68ca97d4003fffffd32b9f56e4a76798800070398031ce7f003fffffd363bc8b11e0c49580006f4801a299ec003fffffd39b612eadec4e8580006fbcdb75c261003fffffd3d3312e6ab42bdb80006ef6c754c688003fffffd40abaacde598e5380006e08189e0149003fffffd441bf597975266380006d1b66749dce003fffffd4784daba8bd63a080006ce1df817722003fffffd4ae9bafbeff74c780006daadf559e10003fffffd4e570d7c47a8efc80006d76b3dd121d003fffffd51c4f9b0c9ee3df80006da371c42e7a003fffffd55303759fa2c65080006d2d8f7101a4003fffffd589b83da4c8d85f80006c43007a0ea9003fffffd5bfda59b4ea909880006cc0d7622af3003fffffd5f62ddcff45f1d280006d793104a88d003fffffd62cef6fbf9e37a580006ca0b85c75df003fffffd66346b789455f3980006bcf4f866ad3003fffffd699271214c3c8c580006c5cf662a2ab003fffffd6cf5da8d0c544ca80006b7473cb6439003fffffd7051858fd00e20180006ab810c78fe0003fffffd73a679f13f15e4480006b355c171dad003fffffd7700fd0542fb22b80006a4f65555349003fffffd7a537f8dc098e138000698c01134266003fffffd7d9f37921e8f20480006a1521192a13003fffffd80f09539738385e80006931af1defc8003fffffd843a29716c79cab8000684fccbb6a54003fffffd877cae852e06194800067700f7ae208003fffffd8ab8389b388e9ac800066924e42a3f8003fffffd8decd4188df7aa5800067144484969e003fffffd91247bf49e42c57800067a82f60a331003fffffd9461508782c35ab8000671218f76f9f003fffffd979b3975c340f55800066357d0f01c7003fffffd9accee4b002fb28800066386ea25139003fffffd9dfc7649f3401628000660a33513431003fffffda12f02ecec3c044800065b734b4a367003fffffda45ac18056c948580006637118b3be3003fffffda78cf75495ae11580006690672b8820003fffffdaac30529123ddb8800065b4aebf3a60003fffffdadf0b1a0dc1ea6f8000665125ffff4e003fffffdb122bfa85f9d3a28000658a62c572da003fffffdb44f886367f8da3800064b170e9617f003fffffdb7751ca1e998c18800063d9bfc5ece7003fffffdba93f10588c2321800063041c15298c003fffffdbdac1a7c820aad6800062307bd6edf6003fffffdc0bda6db3d9d0da8000615e2dd2be26003fffffdc3c89efb2ae1fa3800061e37fbcd3a4003fffffdc6d6a278573cc8680006146190df286003fffffdc9e1e7287a70e1a80006075c73f5994003fffffdcce59b9e167e0fa80005fa77401e60c003fffffdcfe2df80dc0ae7880005edada0daf53003fffffdd2d9be8209999ad80005e0ff3aa98f1003fffffdd5ca463e8709e1180005d47011d47ee003fffffdd8b48650f638bb180005d1085344410003fffffddb9ae8675b1a05c80005d5d 32768))
def lastLoV_q55 : ℕ := 77371248585226039707659886
def lastHiV_q55 : ℕ := 77371248587570150440768184

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 23 6 40 regW39 lastLoV_q55 lastHiV_q55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 23 6 40 regW39 loLineW_q55 hiLineW_q55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 23 6 40 regW39 loLineW_q55 hiLineW_q55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 23 6 40 regW39 loLineW_q55 hiLineW_q55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 23 6 40 regW39 loLineW_q55 hiLineW_q55 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 23 6 40 regW39 loLineW_q55 hiLineW_q55 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q55 : LinSpec 55 23 6 loLineW_q55 hiLineW_q55 lastLoV_q55 lastHiV_q55 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 55) (qMulV := 1) (cMulV := 1) (E := 23) (E0 := 6) (phi := 40)
    (regW := regW39) (loLineW := loLineW_q55) (hiLineW := hiLineW_q55) (lastLoV := lastLoV_q55) (lastHiV := lastHiV_q55)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q55
end
end O08DMod55
