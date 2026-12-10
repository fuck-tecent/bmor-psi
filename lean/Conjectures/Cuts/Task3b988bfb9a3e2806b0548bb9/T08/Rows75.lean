import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankE
namespace O08DMod75
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LeafWin
namespace Q75

def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 75
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 2 38 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 7 43 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 11 41 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 13 52 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 17 53 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 19 4 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 75 23 62 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 75 11550 [2, 7, 11] 60 25590 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 75) (t : ℝ) :
    O08DDensity.points 75 (5 * O08DLogShort.wheel) a t = O08DDensity.points 75 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 5 ∣ 75)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 75 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (75 : ℕ).totient)) (36 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 75 75 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 75 150 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 75 1050 rank2Q :=
    O08DEndpointRank.extend (p := 7) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 75 11550 rank3Q :=
    O08DEndpointRank.extend (p := 11) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : O08DDensity.ErrorBound 75 11550 ((60 : ℝ) / 11550) ((25590 : ℝ) / 11550) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 11550)
    (by decide : (13 : ℕ).Coprime 75) (by decide +kernel : O08DDensity.Invertible 75 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 150150)
    (by decide : (17 : ℕ).Coprime 75) (by decide +kernel : O08DDensity.Invertible 75 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 2552550)
    (by decide : (19 : ℕ).Coprime 75) (by decide +kernel : O08DDensity.Invertible 75 19) hb2
  have hb4 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 48498450)
    (by decide : (23 : ℕ).Coprime 75) (by decide +kernel : O08DDensity.Invertible 75 23) hb3
  have hW : 48498450 * 23 = 5 * O08DLogShort.wheel := by decide
  rw [hW] at hb4
  have hphi : (75 : ℕ).totient = 40 := by decide
  have hrho : ((60 : ℝ) / 11550) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (75 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (2 * (((25590 : ℝ) / 11550))))) ≤ (36 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb4 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 75).all fun a => !decide (a.Coprime 75) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 40) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (O08DLogShort.wheel * 40))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 75 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (75 : ℕ).totient)) (6 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 75 75 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 75 150 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 75 1050 rank2Q :=
    O08DEndpointRank.extend (p := 7) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 75 11550 rank3Q :=
    O08DEndpointRank.extend (p := 11) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 75 150150 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 52) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 75 2552550 rank5Q :=
    O08DEndpointRank.extend (p := 17) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 75 48498450 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 75 1115464350 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 1115464350 = 5 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 75 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 40)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (75 : ℕ).totient = 40 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 16, 31, 46, 61, 7, 37, 67, 22, 52, 49, 34, 19, 4, 64, 43, 13, 58, 28, 73, 26, 41, 56, 71, 11, 32, 62, 17, 47, 2, 74, 59, 44, 29, 14, 68, 38, 8, 53, 23]
def dlList : List ℕ := [0, 0, 29, 0, 13, 0, 0, 5, 37, 0, 0, 24, 0, 16, 34, 0, 1, 27, 0, 12, 0, 0, 8, 39, 0, 0, 20, 0, 18, 33, 0, 2, 25, 0, 11, 0, 0, 6, 36, 0, 0, 21, 0, 15, 32, 0, 3, 28, 0, 10, 0, 0, 9, 38, 0, 0, 22, 0, 17, 31, 0, 4, 26, 0, 14, 0, 0, 7, 35, 0, 0, 23, 0, 19, 30]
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
def G : GroupSpec 75 :=
  mkGroupSpec 40 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 40, res c < 75 := G.res_lt
theorem dl_spec_all : ∀ r < 75, r.Coprime 75 → dl r < 40 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 5 := by decide) (h1 : a1 < 4 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

def slotIdx : List ℕ := [0, 8, 16, 24, 32, 3, 19, 35, 11, 27, 26, 18, 10, 2, 34, 22, 6, 30, 14, 38, 13, 21, 29, 37, 5, 17, 33, 9, 25, 1, 39, 31, 23, 15, 7, 36, 20, 4, 28, 12]
abbrev E_75 (u : ℕ) := { x : ℕ // x = O08DBankE.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_75 0 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_75 8 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_75 16 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_75 24 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_75 32 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_75 3 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_75 19 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_75 35 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_75 11 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_75 27 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_75 26 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_75 18 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_75 10 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_75 2 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_75 34 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_75 22 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_75 6 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_75 30 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_75 14 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_75 38 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_75 13 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_75 21 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_75 29 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_75 37 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_75 5 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_75 17 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_75 33 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_75 9 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_75 25 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_75 1 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_75 39 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_75 31 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_75 23 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_75 15 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_75 7 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_75 36 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_75 20 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_75 4 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_75 28 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_75 12 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 40 → rowExp c = O08DBankE.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | _ + 40, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 40) :
    rowExp c = packed 24 n1 (fun i => count 75 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 40 0 (fun j => decide (slotIdx.getD j 0 < O08DBankE.unitSlotsA.length ∧ O08DBankE.unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 6 40 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankE.expRowA_eq_packed (slotIdx.getD c 0) 75 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankE.slotVal_q75 s sz _ (res_lt_all c hc))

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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 75 B0 logBin 1 (res c) (origin + i)) := by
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


def loLineW_q75 : ℕ := (Nat.add (Nat.add 0xed2b2f08a23c731480003cac6764f416003fffffed498d479f15138b80003c2baedcf3da003fffffed67a3297cfd5d9080003bac0663a45f003fffffed85793043ebdaf080003b2d6bcbf4d4003fffffeda30ff737beebb280003aafe81ad002003fffffedc067f2499b4ccc80003a335514af4d003fffffeddd819d70466e57800039b7d6baffaf003fffffedfa5d9a66f9e80a8000393d6a91850d003fffffee16fc5601026d2180003969d3219a42003fffffee33a9339517d1a1800039c48f05b227003fffffee509322921f93108000394a0953eb7d003fffffee6d38329438b325800038d0866f2d10003fffffee89a0800d4998f180003858025775b8003fffffeea5cc8bfb411b8c800037e07eeea8f6003fffffeec1bcd69261b05e80003794665691c6003fffffeedd804b243d91f08000386dc1ed15f6003fffffeef9be250bfbfafd800037f61ca181af003fffffef15b9374b59f2c58000377f78370c65003fffffef3179044d2ffd5780003709ca571aa0003fffffef4cfdf34dd6695d80003695171cb14e003fffffef684889142b7b14800036215a6a296b003fffffef83594071ef456c800035ae9247f8ac003fffffef9e308cee555f888000353cbc9e9548003fffffefb8cefbf3e37408800034cbd768ee9f003fffffefd334f1969606158000345c05e7d3b5003fffffefed62f31713c53c800035653f8cbdeb003ffffff00815ff6aa43fd9800034f412a9d5ad003ffffff0229011fa47158180003483d2a868a1003ffffff03cd2060c79e00f800034bdaad8dcf5003ffffff057296ece84a7238000351cb7f463df003ffffff071bed34054c63b800034ac339ff0dc003ffffff08c14f70a3656098000343c98a0abae003ffffff0a6334d5eb8d26f800033cded71c816003ffffff0c01a4ef4954d5f8000336027d1ced0003ffffff0d9ca6cbf52d10f800032f34dff8089003ffffff0f3441d6c980a198000328fcbf9d345003ffffff10c8a2b0641b508800033933fcfd1c9003ffffff126560371c0c94980003325cde6d8fa003ffffff13fe9044d89ad03800032b9b1036ed0003ffffff15945f29b32d3248000324e3f69fab9003ffffff1726d1c4a7c66de800031e3b4ab6677003ffffff18b5f01781ecc518000317a08c6f43a003ffffff1a41c1028426576800031113bee4b58003ffffff1bca4b75521cde3800030a94c3963c0003ffffff1d4f9679d46df218000304237eda193003ffffff1ed1a8db05f668080002fdbcb7914d4003ffffff205088b3d02be8480002f769c5deee9003ffffff21cc3ede26ad48d80002f172c5b2c2a003ffffff2344e664026d68d80003023d6e4cf7b003ffffff24c61cf0fb1a3b380002fbdeb166409003ffffff26440cf5c8ae97a80002f58d439099a003ffffff27bed42ae3c986c80002ef492a9cf2d003ffffff29367962d23391580002faa5569c82b003ffffff2ab359e026faa6d80002fa14a4c1ba5003ffffff2c30c9036d546a980002f3c7e34322e003ffffff2daaad3dfa4592180002ed884b3f79d003ffffff2f2172611b58bb580002e755e021456003ffffff30951de67b5d0da80002e130a7dc76e003ffffff3205b6d5fba08d080002db151b5c93c003ffffff337342d756fe16080002d50cbe534f5003ffffff34ddca7cdc0226480002cf0df78deda003ffffff36455209b459f5d80002c91bd5d33a1003ffffff37a9e0842427adb80002c3363f1f7b2003ffffff390b7c430bfa88e80002bd5d18debe9003ffffff3a6a2b5d33b75ea80002b79069d1749003ffffff3bc5f4264328b2480002b242dfb0c3e003ffffff3d1efc8e5bf4b0a80002c34f6d248e0003ffffff3e80c2dfc7d0a9580002bd76f2d5e81003ffffff3fdf7ef2edd433480002b7aaab12590003ffffff413b54d9d94abb480002b1ea9d174f3003ffffff42944ab8cfc795380002ac33de76cb6003ffffff43ea660fc33be6280002a68ec84576e003ffffff453daeb2721ef1680002a0f2ef1d95f003ffffff468e28be93c986f800029b62c95aecd003ffffff47dbda57a6e86278000295de5f8e093003ffffff4926ca7a6cd71e680002906597916c3003ffffff4a6efde0f39bdbc800028af907d20da003ffffff4bb47ace119efa6800028596d0f7140003ffffff4cf746a6ae369a08000280405fbf27a003ffffff4e37675d7bb27eb800027af530e72ff003ffffff4f74e27bcdd35878000275b52b99d06003ffffff50afbd966b43420800027f71f51ed11003ffffff51ef16c9ef2bf8880002824df0109e5003ffffff533092b3c71d623800027cff4631b13003ffffff546f12d8e8ce1d88000277bbac10c28003ffffff55aaf138b2ec3e28000272834b746cb003ffffff56e4335e308abdf800026d53433376d003ffffff581ade3bec968308000268333788c86003ffffff594ef8ef5d9747980002631b972ea37003ffffff5a808747bd6f070800025e0e9342140003ffffff5baf8f1679a66fb80002590c56015f6003ffffff5cdc15bc310ed0b8000254148795f80003ffffff5e062082e3b9b8080002551b0170c3d003ffffff5f305b83a5593c8800026137cade1cd003ffffff606147ed68bf91c800025c2f76fb129003ffffff618f6031db35990800025731dd9e331003ffffff62baf9aff281d8680002523ea8ffbaf003ffffff63e4197b0cfaf6d800024d55e1fe782003ffffff650ac502ca95905800024c2bdeadd9e003ffffff66308ba75ea73fd800025a8f729d750003ffffff675e22fb61050a3800025595d22ca1e003ffffff6888ee706fe72208000250a33f5e9ab003ffffff69b1418e898adfc (Nat.shiftLeft 0x74710382003fffffdde2cbfa73fda80380005e0bbed6cbb0003fffffde11d844d1bd716580005d425315f780003fffffde40799851794c3780005d2c5d0d46d2003fffffde6f0307e12563c780005d68d0a35f0a003fffffde9dbb375b36238480005dfc9aeb12c1003fffffdeccc269c229743280005d337b337a26003fffffdefb5c5d0499262c80005c6cf471b949003fffffdf2992fb161cc94f80005ba70b4d8e61003fffffdf5766b17a7d9c1080005ae3e7e75daf003fffffdf84d8cead8df03280005a21d4561cf7003fffffdfb1e9c0f04b7bf2800059bc40c90dfd003fffffdfdebbc8c7c0393e80005a28a42e35f1003fffffe00bdc1236236c6780005aa6181c4a07003fffffe03922e58b47f02680005a2d7edbd29d003fffffe066452949937d358000596d17c50de8003fffffe092fbbf1fb5f426800058ae49631bee003fffffe0bf52edafad154b8000589ff3b367fb003fffffe0eb96aed9149f2c800058ba2ad868a8003fffffe117ff9321b8d9ca800057fcfde64097003fffffe143fe177bf11228800057413fe1fb95003fffffe16f9eb1af3c08ed8000568721f4e66d003fffffe19ae256cad6fda68000573a1eac7b89003fffffe1c678a561a2ae258000569a31fcee49003fffffe1f1cb58d012ee35800055e1883b5bec003fffffe21cbc26f73596968000566cc1f25830003fffffe247e708abfb8bc2800055f76c0672fe003fffffe272ed820502e92e800055403325cde0003fffffe29d8d9b4a5fada38000548a7b03cdd6003fffffe2c7d2edc1573ec7800053de58716298003fffffe2f1c05306713de5800054a81e9ebbe8003fffffe31c16a9dd3282ed800053f3bc47fcf8003fffffe3461092b303a9aa80005340dabbc35d003fffffe36fb0ffe8abebf68000528f76bd7a73003fffffe398f8cfefdff468800051ec76ff8b33003fffffe3c1ec342c2d90b3800052b4f19acfcc003fffffe3eb49fb296f53d580005285247925cf003fffffe4148152098f4209800052d8d25fe2f6003fffffe43df8b41ea3a6348000522870308389003fffffe4670d01771485e18000517981ed5d92003fffffe48fc9cd1e46d650800050cc06923d7b003fffffe4b82fdb01f994e18000501fa90b0836003fffffe4e03fd0d22e303e80004f755c6ecb97003fffffe507fa9bc5b2a82c80004ecc29aafbb9003fffffe52f60ba6a02cda080004e24598af004003fffffe55672f20d98cd5480004e27df93fddb003fffffe57d7c153be58b1c80004e5a37316199003fffffe5a4b391325a672980004e95b040f947003fffffe5cbf3689ccc1a9c80004e8ea4086075003fffffe5f34529a36b1eff80004de77c3ef380003fffffe61a38f2d7e502cc80004d41b8a769c5003fffffe640d9daa581422a80004c9d52539423003fffffe667288ebd14b51e80004bfa4872699d003fffffe68d25bdd20cff9c80004ca256cad8f3003fffffe6b36cb0e8855d7280004c3754c0fe5a003fffffe6d9918f8e839bd080004b9534525434003fffffe6ff5c34ec04d19180004af46b602ef7003fffffe724d675bcf2883a80004baa2b7203cc003fffffe74aa280d65f224180004b3552c753ca003fffffe77045286b76b77a80004a9568007712003fffffe7958fe75adf1d55800049f6cff502b2003fffffe7ba8b5a25c258758000495985baaef0003fffffe7df3828554c84a7800048bd8aac2c38003fffffe80396f85836c3ac80004822d80a17b4003fffffe827a86e800ff14c800047896d0097f6003fffffe84b6d2f0f8c9469800046f146fd750d003fffffe86ee5d49a3dd4e78000465a633725fa003fffffe89213113f9a0c1e800045c4c125ab4c003fffffe8b4f585fc989cad800045305c16a1f0003fffffe8d78dbd389212788000449d2f5754ff003fffffe8f9dc5f96a233448000440ad737155d003fffffe91be1f04ecc8ad68000437a7cb4942b003fffffe93d9f4fc323243980004451a417ab9a003fffffe95fc1e91d32cb6c800043d912676d8d003fffffe981b38812379b0180004348cdb1fa56003fffffe9a357f9d3b6d063800042b9bc88c6d4003fffffe9c4b4da24f1cdaa800042a5af171322003fffffe9e5fe9d38d814728000431cf4fd6182003fffffea07960018678ae58000428e4f29446e003fffffea28dd31d22ece7a8000436d1a255f52003fffffea4a8e89e9e586dd800042f020bbcbe9003fffffea6c0aa3e851409680004261ebd0e4c7003fffffea8d3b9bb5a4c19e800041d4e1eb12bb003fffffeaae262031401d4080004162dff137e2003fffffeaced26b65ae7b578000423bff475892003fffffeaeff5e22db397b0800041af5777f6ad003fffffeb10cd98213c4215800041fac33a0707003fffffeb31c1a67b1263078000421559808f0e003fffffeb52d5164f93a14e80004188b0eefd1b003fffffeb73999582ff7f1a800040fdf2b25c21003fffffeb9418b0b49def4580004073fad72ca1003fffffebb452b989e33bf08000407f7cf86d15003fffffebd48991318cf1ff800040dee8736f20003fffffebf501b2ced4479f800040558a2efb6f003fffffec152c94045272ab80003fcd036c3229003fffffec351321efa4b9a680003f459f4bdc96003fffffec54b5fd2f74411f80003ebefc49624d003fffffec7415a0af26bc6180003e3a2f82fcdc003fffffec9332d798eaa36380003db61f1a60a0003fffffecb20df17bd4a40980003d3325faade5003fffffecd0a78eb34267b980003cb13fa9e49b003fffffecef00393dcd07db80003c306c0b5d37003fffffed0d1879f0dc193180003c3dbfa79bde003fffff 16384)) (Nat.shiftLeft 0x80007d838c9ed0ea003fffffca795d5bc6ee480f80007dd03b7ebaed003fffffcab83d3b9d56622780007d1b7df759c0003fffffcaf6da0aad2dbdc980007c4e271ed547003fffffcb34f4cc426ec3e980007c92bf9b4eeb003fffffcb734a62f8a7228e80007bcad657d722003fffffcbb122ef6882cb1880007c0c45106c4b003fffffcbef35d34eff6bd480007c4fe2ef1e88003fffffcc2d501160b0c74980007b85fbad8420003fffffcc6b1f9a101b5eb080007bb8a7fb7303003fffffcca8ecf032af0e6080007b01263321d0003fffffcce67c1c95406a6680007b16e9d56230003fffffcd23f6bb8a0b41dc80007a8095822012003fffffcd61479766affcbb80007978231a7f27003fffffcd9e039cacc8b2df800079d94d202cfa003fffffcddae646f5888e06800078fbb3d37bde003fffffce176cff839ea7ed8000791e2b2b610b003fffffce53ebb9ece6b450800078f19024b6c7003fffffce9064c4ec629c27800079e8ef1f8d78003fffffcecd57d0aeffa3de800079994bd0a8ac003fffffcf0a35085dcc697280007894004556ec003fffffcf467f3985d9887c8000779008b03071003fffffcf82472c86d509e5800077cdf9b7323e003fffffcfbe1fcc42d470338000771cd0ea6530003fffffcff9bbfe9a3139bd800076e308c74591003fffffd0351d013e9932eb800076ac6fcb9e9a003fffffd070837e3c447d6b800075acc4be998c003fffffd0ab59d086bddd04800074af3f6bd5df003fffffd0e5b17e8896fb86800073b3fc32effa003fffffd11f8b71c60cfb0f800072ba8d86e437003fffffd158e8af9afca60e800073471245fdf7003fffffd1928820edbfd520800072e2bf073d50003fffffd1cbec7ada701008800073c29612c7a2003fffffd205cd174f28fa97800073897ce32493003fffffd23fa1a66b93a26f800073e9e4c5aefd003fffffd2798b4f879e210880007326dbb1e0cb003fffffd2b3294d4185a7548000722f2d64cde7003fffffd2ec40e53c0f953180007138c762d500003fffffd324dd745b54a6148000704601c8cc38003fffffd35d00b116de1e3180006f547bc1914c003fffffd394aaef3434418780006fc79d98a48f003fffffd3cc851db570880c80006f032d8221ac003fffffd4040f8f7b3ef31b80006e14730fe161003fffffd43b19ca69b16ba780006d27b941c0da003fffffd471ada8e306ee7680006cedba65bfb8003fffffd4a81576855bff4880006db5f619e2b7003fffffd4deefac68610e3980006d82e5850076003fffffd515c01681c02c2c80006daf25d37c37003fffffd54c882c66dfe33780006d39ac7b5d93003fffffd58333a17bf315a780006c4f158aed18003fffffd5b95b2fd33cc10f80006ccc71b96264003fffffd5efb825975524f480006d84e1201c7b003fffffd6267d333c665a3b80006cabcdc39113003fffffd65cd76083edfef980006bd9ebbfd171003fffffd692bf7b9aff0b5d80006c67fd065665003fffffd6c8f91df6832e1080006b7f6fcb4bce003fffffd6feb92575c0b85880006ac29762d9cf003fffffd734124729afa01880006b4049090fbf003fffffd769bb3dda75b6e680006a5a4fbd5afe003fffffd79ee8b4767ad02280006996720987d8003fffffd7d3ad3c01369d4f80006a1fc7cc2e1a003fffffd808c48951f90c468000693c45c972ec003fffffd83d63002a0b61c48000685b65c10f5d003fffffd87190e0819006cf8000677bcf432a34003fffffd8a54ec46562b1548000669dd5dc5365003fffffd8d89dbbd42151ab8000671f514c147c003fffffd90c233a39aa7dbb800067b32ef4e673003fffffd93ff887e866e0218000671d80a82105003fffffd9739393065dd0838000664017796692003fffffd9a6b3cbb9cb9e14800066425053001b003fffffd9d9c6d3bb2041ea80006615839635bd003fffffda0cdf836181e774800065c20930e7a1003fffffda3fb2b27c92cb4780006641dd1afbff003fffffda72d428319334ed8000669ad2dc69d6003fffffdaa62eae50a8fc6e800065bfd5202afb003fffffdad90eb20036eef98000665bef60c523003fffffdb0c36d8e569c254800065957617e414003fffffdb3f063290c8b794800064bb90b96c66003fffffdb716430453a27ad800063e4c0764f90003fffffdba356b16792dbda8000630f1b9cf3c3003fffffdbd4de53800c07988000623ab7b2ff77003fffffdc05fbda36b0e8a5800061691a67094c003fffffdc36b0800deacaeb800061edf1705278003fffffdc679c793f8db5e6800061501149b642003fffffdc984ea57dbd9905800060809a928c7b003fffffdcc88f1e6d5f3b9080005fb241b95f4e003fffffdcf86846ebae29a980005ee59e1005a1003fffffdd27db1171a2f18680005e1aadebf7ce003fffffdd56e87d251cb81780005d50d08d58d2003fffffdd8591190cabfa2e80005d1ac1b50622003fffffddb411ddb8adc69e80005d67 32768))
def hiLineW_q75 : ℕ := (Nat.add (Nat.add 0xed2f127fa896f7b980003ca4d39c8901003fffffed4d8a4b14a9f2fd80003c241fd8f7d3003fffffed6b9ca7356e234480003ba47c31168e003fffffed896f31e78611e180003b25e65f802d003fffffeda70271115b2ef580003aa859d37610003fffffedc456eb9217ab3b80003a2bddae3f30003fffffede16d2412687c3e800039b064356a9f003fffffedfe45a03fb95efd80003935eb715108003fffffee1ae0e1a67869128000396378d704a2003fffffee376b501cf90f1e800039bd342c027b003fffffee547123c4cb9e0f80003942b35fa79a003fffffee7112c5932af610800038c9359e8b28003fffffee8d77a8ea22b58880003850baa8a9cb003fffffeea9a04d1d5f4ee5800037d93c58c2a8003fffffeec58d3194eeaf1b8000378e8897e6cc003fffffeee1441f7800da1a8000386689de994d003fffffeefd8811fab161fd800037eeeddebb08003fffffef197fcff8ae9ee7800037784a7c356d003fffffef353c3bac5b60fc80003702a5dd1340003fffffef50bdd479733ed58000368df7dacaf4003fffffef6c0515b05304248000361a40612296003fffffef87127a92bfd700800035a77d6c2740003fffffefa1e67d697cec3e80003535acfd1eaa003fffffefbc819779be3235800034c4cd27c22a003fffffefd6e4410c460bdf80003454f8baff0a003fffffeff10effb95875798000355e445bcbb7003ffffff00bbf162e8ed1e9800034ed1cb7e142003ffffff02635e762fa38018000347ce6318e2e003ffffff040749cc176bea2800034b7cc3cbd90003ffffff05aa858310ec00b80003515dab6fb53003ffffff0755b4a733d9090800034a5579d6227003ffffff08fae3862a1113b80003435c637a3d1003ffffff0a9c95d0e3811fe800033c71c51ba71003ffffff0c3ad2c3b66b4ea8000335960334307003ffffff0dd5a1ccb4a9c23800032ec87b809ea003ffffff0f6d0a099a78b7b8000328a76fbadf2003ffffff11011f27a9f1d878000338c88eaf3d0003ffffff129dc8b4166d56b8000331f653bc36f003ffffff1436c7eb1869ea8800032b3051ab867003ffffff15cc637e2fda622800032479d3c6162003ffffff175ea4545f21005800031dd13f50c5c003ffffff18ed90d7aac0808800031736d9deabd003ffffff1a79302003172038000310aa6533ed1003ffffff1c0189258ed1dda800030a2bc46b447003ffffff1d86a2e332835218000303bada3f6b0003ffffff1f088412c59a80680002fd586f58155003ffffff20873403f471c4080002f701945f92b003ffffff2202b80e72a731880002f1212353637003ffffff237b1ffe246a8588000301d67ae94f0003ffffff24fc3a37d52b35780002fb77d6c88a4003ffffff2679f9d6726573380002f526c658ffa003ffffff27f490e46b9c99680002eee30a04d60003ffffff296c061cb0d3d0980002fa50543a616003ffffff2ae745ab0de5e3e80002f9af82b74fd003ffffff2c65fbaa0b08be380002f362db2cf24003ffffff2ddfb0baf7ef3dd80002ed239e785ac003ffffff2f5646360d573c680002e6f1905a4f2003ffffff30c9c291df5bcad80002e0cc73ce929003ffffff323a2c68715280c80002dab57d70d9e003ffffff33a78aba9bcbfab80002d4a9454a11e003ffffff3511e264076668d80002ceaadc7f3b6003ffffff36793b5798181cd80002c8b9199bcfe003ffffff37dd9b51f09314c80002c2d3e1c8d7d003ffffff393f08b8fced32080002bcfb1a7240e003ffffff3a9d89a4a5b830780002b72e89073d8003ffffff3bf92440750e74c80002b1f6a5d8a8d003ffffff3d51e947a305f8580002c2ee914c3b3003ffffff3eb39c8733f5f6b80002bd1634ebf16003ffffff40122b0bc7554d580002b74a4d443fd003ffffff416dd39503e5c8c80002b18a9f6e561003ffffff42c69c2f73b689480002abd7e9a1966003ffffff441c8b77b41346c80002a62f8b01f65003ffffff456fa60ea50248080002a093d1a29d1003ffffff46bff32d29475f0800029b040cff609003ffffff480d78729130d63800029580045ad01003ffffff49583b9c5c973088000290079e65621003ffffff4aa0428c5e5b0b8800028a9a79273b7003ffffff4be592f75fcdec58000285391880f25003ffffff4d2832a72da3042800027fe3096a195003ffffff4e682748e325285800027a983cbbebb003ffffff4fa5767d3f7d0028000275589b4c58e003ffffff50e025ca1f9e4bf800027f26167fa73003ffffff521d5475435934e8000281f22ac834b003ffffff5360a8fb548afc2800027ca3a218612003ffffff549efde01a6c7268000277606b5357e003ffffff55dab1229f54c998000272282cd06dd003ffffff5713c83fd844a88800026cfbd0e85b5003ffffff584a49277ef65bb8000267d8e09f856003ffffff597e3832c3565438000262c16350e0e003ffffff5aaf9bd7c466ede800025db4c3c2c73003ffffff5bde79268966eb88000258b2a99d94a003ffffff5d0ad56237ac54f8000253bb41531c1003ffffff5e34b5e359282cf8000254d27f40a3b003ffffff5f5d223cdd781f98000260df541d6ae003ffffff608f8e8e8b435e9800025bd764151a0003ffffff61bd7d261004a138000256d9ef0efbb003ffffff62e8ecfd69edf078000251e72016122003ffffff6411e3667fc9e3b800024cfec07cb6f003ffffff65386599e544bf3800024be570a3cb9003ffffff665cf256808ba3c800025a38de515a4003ffffff678b7697bd7edec80002553fa3dd8e8003ffffff68b6194287be43a80002515d0b85644003ffffff69de4878ff4fb6c (Nat.shiftLeft 0x9d25acd4003fffffdde86961632395c280005e012d18deb6003fffffde1774db6aea607980005d38737f32b3003fffffde461194b38676cf80005d22f2f2fbed003fffffde747e430496d9fe80005d601ad2947a003fffffdea34426189098b780005df22e32a5ff003fffffded24c9d7887fd2880005d29bd866752003fffffdf00e1fbb34f01bf80005c6293d53164003fffffdf2f13ab7bc11a6d80005b9d811e9096003fffffdf5ce2e94dd4a8cb80005ad997840dab003fffffdf8a5012a7e496a280005a178a2aaa4b003fffffdfb75c532eecff2c800059b316bea067003fffffdfe41bbc5a21506a80005a1e6f42c850003fffffe01145ae83a3439780005a9da47a620b003fffffe03e7e0da30dbe5f80005a235f392656003fffffe06ba5ccbce8d32180005962fe75fb93003fffffe09857c4686d53ad800058a43673b0cc003fffffe0c4aa570fad316b80005896f9a80e2f003fffffe0f0d1090b39f84a800058b02971ba33003fffffe11d4e28183c5a70800057f2ea903e82003fffffe1494817df6e2f3e800057374b8ee77c003fffffe174e433a7a74a3f8000567d34283690003fffffe1a02342c05dca1f80005731506d1704003fffffe1cbb240486e97c680005690560a5965003fffffe1f70392070db753800055d7b7208059003fffffe221efe140195a1780005664c41297d8003fffffe24d0c0e416b642d800055edacedc9e3003fffffe27818a17827631f8000553676ba095d003fffffe2a2b44f2e680d3080005480c995a071003fffffe2ccf52557b216c5800053d67b8f614a003fffffe2f6dd2094d609878000549e7b57ea5c003fffffe321305e23adabd7800053ea240d96ae003fffffe34b25e04790af8980005337496cc13b003fffffe374c1f42c4d975c80005285e859b9c9003fffffe39e055698bf337f800051e4b0a41357003fffffe3c6f2ca0850c223800052ab7a1014b8003fffffe3f04e2131b904558000527cc408aa01003fffffe4196b15882b6b3f800052cf6d8d417f003fffffe442f4934b1cc4418000521f0e5ad1f3003fffffe46c048743d918a8800051702743337f003fffffe494bd07c85e6b06800050c2b31fe8d8003fffffe4bd1ecc502b08a180005016ceefeeea003fffffe4e52aa09e18069c80004f6c1785e593003fffffe50ce102bf496c9980004ec2e7e64a13003fffffe53442e00277608380004e1b23517560003fffffe55b50d9147b7f1580004e1fc4d3cc35003fffffe5823b259621d7f480004e511050a65d003fffffe5a98966619b0f2a80004e8da57e94f4003fffffe5d0aaa91776907f80004e8590a5e85a003fffffe5f812ec8b24e71880004dde7040b4ea003fffffe61f028ada35064f80004d38b019590a003fffffe6459f484108273580004c945159141c003fffffe66be9d66dc2d03880004bf14f015199003fffffe691e2e191d3e74780004c9a76ab66f7003fffffe6b81cccdb0879d780004c2e6b0f3ff7003fffffe6de46cffa47ec2d80004b8c524fc5f0003fffffe7040d5cd5d66beb80004aeb910de7d5003fffffe72983873523a62780004ba26e777dcd003fffffe74f44edd0515a7d80004b2c8c97b10e003fffffe774ea713641e60080004a8ca5798f09003fffffe79a3124dc1bf007800049ee1117e6cc003fffffe7bf288e871ede5380004950ceb62364003fffffe7e3d15634f2b5f2800048b4d7814820003fffffe8082c217650cad48000481a2cb9dd95003fffffe82c399684f01e4f80004780c9ae5b90003fffffe84ffa5945d67020800046e8ab9ed14e003fffffe8736f0c30d5266e80004651cfe3f82a003fffffe896984f778c5214800045bc31c81f19003fffffe8b976c2e3e4101980004527d0afb7de003fffffe8dc0b0607ec1e4480004494ac15baaa003fffffe8fe55b61badf70880004402e45f8ea2003fffffe92057816a7ea5ac8000437205a9b484003fffffe94210ca627bad628000444a45af9254003fffffe9642bb75525750c800043d0ac44590b003fffffe9861d8bfc2c2fc6800043406fd0c4a7003fffffe9a7be1bbedba8fc800042b162df268e003fffffe9c917244b18cf728000429e6e3ee0b8003fffffe9ea43fff6bfab1d80004314ac551d51003fffffea0bf0e4468aa4d0800042860ed30fa6003fffffea2d34422c288fb880004365e17dda9b003fffffea4edf205a699be3800042e7f1897437003fffffea705a6cefa34c1680004259c100fe98003fffffea9187a34ce48081800041ccbf7da7eb003fffffeab26e5829e39fdf8000415c38666efb003fffffead31267fbe6953480004233ea1b8a8c003fffffeaf436ea3ff38c01800041a746a7bc4d003fffffeb150ae324444039800041f3cc175f60003fffffeb35de4d8b6f01e98000420d5e440adf003fffffeb570b49d57fc120800041813fa5e4b0003fffffeb77cc3d798a9ed5800040f6047002f2003fffffeb9847813e8e5ae08000406c111a068f003fffffebb87ddc54263fba80004078a773e4a2003fffffebd89509a5eafd96800040d7733c113d003fffffebf925f8b82bfd688000404db69be114003fffffec194d19676c54a480003fc538859840003fffffec393006f65c7e9f80003f3dd9087b78003fffffec58cf441a97df6780003eb7b96f8dc9003fffffec782b709fd8c87680003e32727ca023003fffffec9744e8717ffe4980003dae66c5e40e003fffffecb61c6b75883ae380003d2b724ce2e7003fffffecd4b27391b2f75080003ca994ddfdb9003fffffecf3078c4f5b9c9d80003c28ca162a59003fffffed111c3df7c86f7680003c37312dd45c003fffff 16384)) (Nat.shiftLeft 0x80007d768ab02d8d003fffffca80e924e69ce3c080007dc36b61df8c003fffffcabfb294c423e69980007d0d9a10865b003fffffcafe51bc2b576b0880007c416a6d1704003fffffcb3c60bd65b3c99180007c84f32a2c92003fffffcb7ab624f19f5b5380007bbe311452ae003fffffcbb8825d2f4e7be280007bfe8c2dba23003fffffcbf695b64673995b80007c4351232f11003fffffcc34a44d34b48b4d80007b7856b25f08003fffffcc7273b1907d6fe380007bad500c1596003fffffccb0341436aa7a1780007af4fae0d2b8003fffffccedc4da2191c7fa80007b0bfa8d4783003fffffcd2b2ede375ae6cd80007a731d117afe003fffffcd68843b301583bf8000796a84358734003fffffcda53a3c49f947f5800079cd01ce9c59003fffffcde213b2635090d9800078ef70e45c1a003fffffce1e9878c2784266800079135f503c09003fffffce5b0794cf538731800078e564ab2643003fffffce9779422a157c30800079dcd43b4e11003fffffced461352e5002d28000798d6ca702e5003fffffcf1149ef4df1954680007886dbd9a175003fffffcf4d8dd94e3798f680007782ea844a37003fffffcf8950007bc711e6800077c34b1a3554003fffffcfc51bb0b86c02bb8000770fc87e1a1c003fffffd000b97310844619800076d832042978003fffffd03c0307577186ea8000769f793cc0a9003fffffd07775b2813abc968000759fd8edd2b7003fffffd0b2464cb4af4661800074a25a555dc4003fffffd0ec98272eec12c4800073a6e9ebfdf0003fffffd1266c4f75c68a48800072adb623f6ce003fffffd15fc3d4f2f156d18000733b3ebd4906003fffffd1995c6ac51db737800072d71af5e386003fffffd1d2ad21457657b6800073b7fa94188b003fffffd20c8592f78398948000737cd3e537cb003fffffd246670b89801ed4800073dfa35f04a6003fffffd280463949932a4d8000731a49db189f003fffffd2b9e3c334a68d8580007222a2b342f5003fffffd2f2f5bb810eed578000712d6e6a3dd4003fffffd32b8d17e48cfeb88000703985d1747f003fffffd363aa4ee1995bb580006f4807423fec003fffffd39b4ef54d77e5a580006fbd890b62a3003fffffd3d31f41fda63a1d80006ef6ccd9c388003fffffd40aa8cc633dcc5380006e081e22fe49003fffffd441ad7bc0d7e46380006d1b6bf99ace003fffffd4783bd0b29ea1a080006ce28ccca926003fffffd4ae89fc3ebacba780006dab8c777bfb003fffffd4e55f820e193c3880006d76b92cbd1d003fffffd51c3e6ea55fda9f80006da41eae4d07003fffffd552f28624eb691580006d2d94a603a4003fffffd589a769a57fa1ff80006c4305af10a9003fffffd5bfc98850225a3880006cc18406af47003fffffd5f61d95e3563aca80006d79dd805f23003fffffd62cdf45afda64fb80006ca0bd5c25df003fffffd6633693e5a1be1980006bcffbd886c8003fffffd69916f62b8b874d80006c5cfb47a9ab003fffffd6cf4ddd2160b26a80006b7478b06b39003fffffd705088fc01fcfa180006ab8bcd616dd003fffffd73a57e16dd8cbba80006b3560e17bad003fffffd770005edc979e1b80006a4f6a1fb149003fffffd7a52889c9a07a038000698cacdf22e3003fffffd7d9e412fabdf6d680006a1525c8df13003fffffd80efa3c1b98601e80006931b3cda4c8003fffffd8439381f302446b8000684fd16b1f54003fffffd877bbd586f5895480006770142a9708003fffffd8ab74793f78916c8000669252f258f8003fffffd8debe336ca9a26580006714efda807e003fffffd91238fc6e3ff617800067a8da8f5918003fffffd946069559381ea3800067121d71d29f003fffffd979a535723fbc1580006635818964c7003fffffd9acc085034027e88000663919917ca7003fffffd9dfb9355a0644a48000660a37b0ee31003fffffda12e22622fedb74800065b7df7130bc003fffffda459e2e2179025180006637bc2154b2003fffffda78c1d5a8e52e39800066906b55f020003fffffdaac22f557382fd8800065b4b2e9a260003fffffdadefdbee90a3c8f80006651d0496829003fffffdb121f41cadf313a8000658a66d531da003fffffdb44eb81983ccc93800064b174f9207f003fffffdb7744c788364b08800063d9c3d5abe7003fffffdba9320fca086211800063042024e88c003fffffdbdab4a9417c69c6800062307fe6acf6003fffffdc0bcd7135150fca8000615e31e27d26003fffffdc3c7cf53bc8de93800061e4298e9b53003fffffdc6d5d764fcdc6a8800061461d030886003fffffdc9e11ce4e6e9bfa80006075cb346f94003fffffdcce4d17a2ba6eda80005fa777f6fc0c003fffffdcfe2157c99e3c5880005edade02c553003fffffdd2d8f49d702278d80005e0ff79faef1003fffffdd5c97c799642bf180005d4705125dee003fffffdd8b3bcabae2199180005d112e93fab0003fffffddb9a20c7a4eab9c80005d5e 32768))
def lastLoV_q75 : ℕ := 77371248585252388406509086
def lastHiV_q75 : ℕ := 77371248587543801619614984

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 36 6 40 regW39 lastLoV_q75 lastHiV_q75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 36 6 40 regW39 loLineW_q75 hiLineW_q75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 36 6 40 regW39 loLineW_q75 hiLineW_q75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 36 6 40 regW39 loLineW_q75 hiLineW_q75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 36 6 40 regW39 loLineW_q75 hiLineW_q75 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 36 6 40 regW39 loLineW_q75 hiLineW_q75 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q75 : LinSpec 75 36 6 loLineW_q75 hiLineW_q75 lastLoV_q75 lastHiV_q75 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 75) (qMulV := 1) (cMulV := 1) (E := 36) (E0 := 6) (phi := 40)
    (regW := regW39) (loLineW := loLineW_q75) (hiLineW := hiLineW_q75) (lastLoV := lastLoV_q75) (lastHiV := lastHiV_q75)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q75
end
end O08DMod75
