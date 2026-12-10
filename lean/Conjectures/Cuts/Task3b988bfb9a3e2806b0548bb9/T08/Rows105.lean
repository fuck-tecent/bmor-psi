import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankD
namespace O08DMod105
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LeafWin
namespace Q105

def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 105
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 2 53 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 11 86 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 19 94 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 13 97 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 17 68 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 105 23 32 rank5Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 105 43890 [2, 11, 19] 180 103350 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 105) (t : ℝ) :
    O08DDensity.points 105 (1 * O08DLogShort.wheel) a t = O08DDensity.points 105 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 105)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 105 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (105 : ℕ).totient)) (19 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 105 105 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 105 210 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 105 2310 rank2Q :=
    O08DEndpointRank.extend (p := 11) (z := 86) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 105 43890 rank3Q :=
    O08DEndpointRank.extend (p := 19) (z := 94) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : O08DDensity.ErrorBound 105 43890 ((180 : ℝ) / 43890) ((103350 : ℝ) / 43890) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 11, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 43890)
    (by decide : (13 : ℕ).Coprime 105) (by decide +kernel : O08DDensity.Invertible 105 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 570570)
    (by decide : (17 : ℕ).Coprime 105) (by decide +kernel : O08DDensity.Invertible 105 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 105) (by decide +kernel : O08DDensity.Invertible 105 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (105 : ℕ).totient = 48 := by decide
  have hrho : ((180 : ℝ) / 43890) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (105 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((103350 : ℝ) / 43890)))) ≤ (19 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 105).all fun a => !decide (a.Coprime 105) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 48) : ℕ) : ℤ) * (rank6Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 4 * (O08DLogShort.wheel * 48))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 105 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (105 : ℕ).totient)) (4 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 105 105 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 105 210 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 105 2310 rank2Q :=
    O08DEndpointRank.extend (p := 11) (z := 86) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 105 43890 rank3Q :=
    O08DEndpointRank.extend (p := 19) (z := 94) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 105 570570 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 97) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 105 9699690 rank5Q :=
    O08DEndpointRank.extend (p := 17) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 105 223092870 rank6Q :=
    O08DEndpointRank.extend (p := 23) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h6
  have hrw : O08DEndpointRank.RankCorrect 105 O08DLogShort.wheel rank6Q := fun a ha hc n => by
    have h := h6 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 48)) (E0 := 4) (by decide) hrw ep_ok
  have hphi : (105 : ℕ).totient = 48 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 16, 46, 8, 23, 53, 64, 79, 4, 92, 2, 32, 29, 44, 74, 22, 37, 67, 71, 86, 11, 43, 58, 88, 34, 19, 94, 62, 47, 17, 76, 61, 31, 83, 68, 38, 41, 26, 101, 13, 103, 73, 104, 89, 59, 97, 82, 52]
def dlList : List ℕ := [0, 0, 10, 0, 8, 0, 0, 0, 3, 0, 0, 20, 0, 39, 0, 0, 1, 29, 0, 25, 0, 0, 15, 4, 0, 0, 37, 0, 0, 12, 0, 32, 11, 0, 24, 0, 0, 16, 35, 0, 0, 36, 0, 21, 13, 0, 2, 28, 0, 0, 0, 0, 47, 5, 0, 0, 0, 0, 22, 44, 0, 31, 27, 0, 6, 0, 0, 17, 34, 0, 0, 18, 0, 41, 14, 0, 30, 0, 0, 7, 0, 0, 46, 33, 0, 0, 19, 0, 23, 43, 0, 0, 9, 0, 26, 0, 0, 45, 0, 0, 0, 38, 0, 40, 42]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 4 + (b / 3) % 4) % 4) + 12 * (((a / 12) % 2 + (b / 12) % 2) % 2) + 24 * ((a / 24 + b / 24) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 3 (cdivP 4 (cdivP 2 (cdivP 2 ((fun _ _ => 0)))))
abbrev Out (S : Type) [CommRing S] := T2 (T2 (T4 (T3 (S))))
def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage3 _) (comp (stage4 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S)))))
def sgn (a0 a1 a2 a3 c : ℕ) : ℤ := e3 a0 (c % 3) * e4 a1 ((c / 3) % 4) * e2 a2 ((c / 12) % 2) * e2 a3 (c / 24)
theorem sgn_abs (a0 a1 a2 a3 c : ℕ) (h0 : a0 < 3) (h1 : a1 < 4) (h2 : a2 < 2) (h3 : a3 < 2) (hc : c < 48) :
    |sgn a0 a1 a2 a3 c| ≤ 1 := by
  unfold sgn
  have h0' : |e3 a0 (c % 3)| ≤ 1 := e3_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e4 a1 ((c / 3) % 4)| ≤ 1 := e4_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 ((c / 12) % 2)| ≤ 1 := e2_abs a2 h2 _ (Nat.mod_lt _ (by decide))
  have h3' : |e2 a3 (c / 24)| ≤ 1 := e2_abs a3 h3 _ (by omega)
  rw [abs_mul, abs_mul, abs_mul]
  have h01 : |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| ≤ 1 := by nlinarith [abs_nonneg (e3 a0 (c % 3))]
  have h01n : 0 ≤ |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h012 : |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| * |e2 a2 ((c / 12) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e2 a2 ((c / 12) % 2))]
  have h012n : 0 ≤ |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| * |e2 a2 ((c / 12) % 2)| := mul_nonneg h01n (abs_nonneg _)
  nlinarith [abs_nonneg (e2 a3 (c / 24))]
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
  f44 : ℕ
  f45 : ℕ
  f46 : ℕ
  f47 : ℕ

def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  ((((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩), ((((x.f3 : ℕ) : ZMod M96), ⟨((x.f4 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96)⟩), ⟨(((x.f6 : ℕ) : ZMod M96), ⟨((x.f8 : ℕ) : ZMod M96), ((x.f9 : ℕ) : ZMod M96)⟩), (((x.f7 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩)⟩)), ((((x.f12 : ℕ) : ZMod M96), ⟨((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96)⟩), ((((x.f15 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩), ⟨(((x.f18 : ℕ) : ZMod M96), ⟨((x.f20 : ℕ) : ZMod M96), ((x.f21 : ℕ) : ZMod M96)⟩), (((x.f19 : ℕ) : ZMod M96), ⟨((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩)⟩))), (((((x.f24 : ℕ) : ZMod M96), ⟨((x.f25 : ℕ) : ZMod M96), ((x.f26 : ℕ) : ZMod M96)⟩), ((((x.f27 : ℕ) : ZMod M96), ⟨((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩), ⟨(((x.f30 : ℕ) : ZMod M96), ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96)⟩), (((x.f31 : ℕ) : ZMod M96), ⟨((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩)⟩)), ((((x.f36 : ℕ) : ZMod M96), ⟨((x.f37 : ℕ) : ZMod M96), ((x.f38 : ℕ) : ZMod M96)⟩), ((((x.f39 : ℕ) : ZMod M96), ⟨((x.f40 : ℕ) : ZMod M96), ((x.f41 : ℕ) : ZMod M96)⟩), ⟨(((x.f42 : ℕ) : ZMod M96), ⟨((x.f44 : ℕ) : ZMod M96), ((x.f45 : ℕ) : ZMod M96)⟩), (((x.f43 : ℕ) : ZMod M96), ⟨((x.f46 : ℕ) : ZMod M96), ((x.f47 : ℕ) : ZMod M96)⟩)⟩))))

def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
def invInner_invOut (y0 y1 y2 j : ℕ) : ℕ :=
  if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)

def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 3; let j1 := c / 3 % 4; let j2 := c / 12 % 2; let j3 := c / 24
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f6 x.f30) (E2_invOut j3 x.f18 x.f42)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f7 x.f31) (E2_invOut j3 x.f19 x.f43)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f6 x.f30) (E2_invOut j3 x.f18 x.f42)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f7 x.f31) (E2_invOut j3 x.f19 x.f43))))) fun y0 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f8 x.f32) (E2_invOut j3 x.f20 x.f44)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f10 x.f34) (E2_invOut j3 x.f22 x.f46)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f8 x.f32) (E2_invOut j3 x.f20 x.f44)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f10 x.f34) (E2_invOut j3 x.f22 x.f46))))) fun y1 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f9 x.f33) (E2_invOut j3 x.f21 x.f45)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f11 x.f35) (E2_invOut j3 x.f23 x.f47)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f9 x.f33) (E2_invOut j3 x.f21 x.f45)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f11 x.f35) (E2_invOut j3 x.f23 x.f47))))) fun y2 =>
  invInner_invOut y0 y1 y2 j0

set_option maxHeartbeats 4000000 in
theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 j : ℕ) (hj : j < 3) :
    ((invInner_invOut y0 y1 y2 j : ℕ) : ZMod M96) = (stage3 (ZMod M96)).inv ((y0 : ZMod M96), ⟨(y1 : ZMod M96), (y2 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage3
  simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 48) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 3 < 3 := Nat.mod_lt c (by decide)
  have hj1 : c / 3 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj2 : c / 12 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv2 : c / 3 / 4 = c / 12 := Nat.div_div_eq_div_mul c 3 4
  have hj3 : c / 24 < 2 := by omega
  have hdiv3 : c / 12 / 2 = c / 24 := Nat.div_div_eq_div_mul c 12 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd, hMul]
  have hn0 : (stage3 (ZMod M96)).n = 3 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ (c % 3) hmod]
  congr 1
  unfold stage2 stage4
  simp only [hdiv2, hdiv3]
  interval_cases (c / 24) <;> interval_cases (c / 12 % 2) <;> interval_cases (c / 3 % 4) <;> (refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;> simp [sb_cast hM96, two_mul])

def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
def P1 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45]
def N1 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47]
def P2 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34,37,40,43,46]
def N2 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47]
def P3 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20,24,25,26,30,31,32,36,37,38,42,43,44]
def N3 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23,27,28,29,33,34,35,39,40,41,45,46,47]
def P4 : List ℕ := [0,5,6,11,12,17,18,23,24,29,30,35,36,41,42,47]
def N4 : List ℕ := [2,3,8,9,14,15,20,21,26,27,32,33,38,39,44,45]
def P5 : List ℕ := [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47]
def N5 : List ℕ := [2,4,8,10,14,16,20,22,26,28,32,34,38,40,44,46]
def P6 : List ℕ := [0,1,2,12,13,14,24,25,26,36,37,38]
def N6 : List ℕ := [6,7,8,18,19,20,30,31,32,42,43,44]
def P7 : List ℕ := [3,4,5,15,16,17,27,28,29,39,40,41]
def N7 : List ℕ := [9,10,11,21,22,23,33,34,35,45,46,47]
def P8 : List ℕ := [0,8,12,20,24,32,36,44]
def N8 : List ℕ := [2,6,14,18,26,30,38,42]
def P9 : List ℕ := [1,8,13,20,25,32,37,44]
def N9 : List ℕ := [2,7,14,19,26,31,38,43]
def P10 : List ℕ := [3,11,15,23,27,35,39,47]
def N10 : List ℕ := [5,9,17,21,29,33,41,45]
def P11 : List ℕ := [4,11,16,23,28,35,40,47]
def N11 : List ℕ := [5,10,17,22,29,34,41,46]
def P12 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,34,35]
def N12 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23,36,37,38,39,40,41,42,43,44,45,46,47]
def P13 : List ℕ := [0,3,6,9,14,17,20,23,24,27,30,33,38,41,44,47]
def N13 : List ℕ := [2,5,8,11,12,15,18,21,26,29,32,35,36,39,42,45]
def P14 : List ℕ := [1,4,7,10,14,17,20,23,25,28,31,34,38,41,44,47]
def N14 : List ℕ := [2,5,8,11,13,16,19,22,26,29,32,35,37,40,43,46]
def P15 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23,24,25,26,30,31,32,39,40,41,45,46,47]
def N15 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20,27,28,29,33,34,35,36,37,38,42,43,44]
def P16 : List ℕ := [0,5,6,11,14,15,20,21,24,29,30,35,38,39,44,45]
def N16 : List ℕ := [2,3,8,9,12,17,18,23,26,27,32,33,36,41,42,47]
def P17 : List ℕ := [1,5,7,11,14,16,20,22,25,29,31,35,38,40,44,46]
def N17 : List ℕ := [2,4,8,10,13,17,19,23,26,28,32,34,37,41,43,47]
def P18 : List ℕ := [0,1,2,18,19,20,24,25,26,42,43,44]
def N18 : List ℕ := [6,7,8,12,13,14,30,31,32,36,37,38]
def P19 : List ℕ := [3,4,5,21,22,23,27,28,29,45,46,47]
def N19 : List ℕ := [9,10,11,15,16,17,33,34,35,39,40,41]
def P20 : List ℕ := [0,8,14,18,24,32,38,42]
def N20 : List ℕ := [2,6,12,20,26,30,36,44]
def P21 : List ℕ := [1,8,14,19,25,32,38,43]
def N21 : List ℕ := [2,7,13,20,26,31,37,44]
def P22 : List ℕ := [3,11,17,21,27,35,41,45]
def N22 : List ℕ := [5,9,15,23,29,33,39,47]
def P23 : List ℕ := [4,11,17,22,28,35,41,46]
def N23 : List ℕ := [5,10,16,23,29,34,40,47]
def P24 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
def N24 : List ℕ := [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
def P25 : List ℕ := [0,3,6,9,12,15,18,21,26,29,32,35,38,41,44,47]
def N25 : List ℕ := [2,5,8,11,14,17,20,23,24,27,30,33,36,39,42,45]
def P26 : List ℕ := [1,4,7,10,13,16,19,22,26,29,32,35,38,41,44,47]
def N26 : List ℕ := [2,5,8,11,14,17,20,23,25,28,31,34,37,40,43,46]
def P27 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20,27,28,29,33,34,35,39,40,41,45,46,47]
def N27 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23,24,25,26,30,31,32,36,37,38,42,43,44]
def P28 : List ℕ := [0,5,6,11,12,17,18,23,26,27,32,33,38,39,44,45]
def N28 : List ℕ := [2,3,8,9,14,15,20,21,24,29,30,35,36,41,42,47]
def P29 : List ℕ := [1,5,7,11,13,17,19,23,26,28,32,34,38,40,44,46]
def N29 : List ℕ := [2,4,8,10,14,16,20,22,25,29,31,35,37,41,43,47]
def P30 : List ℕ := [0,1,2,12,13,14,30,31,32,42,43,44]
def N30 : List ℕ := [6,7,8,18,19,20,24,25,26,36,37,38]
def P31 : List ℕ := [3,4,5,15,16,17,33,34,35,45,46,47]
def N31 : List ℕ := [9,10,11,21,22,23,27,28,29,39,40,41]
def P32 : List ℕ := [0,8,12,20,26,30,38,42]
def N32 : List ℕ := [2,6,14,18,24,32,36,44]
def P33 : List ℕ := [1,8,13,20,26,31,38,43]
def N33 : List ℕ := [2,7,14,19,25,32,37,44]
def P34 : List ℕ := [3,11,15,23,29,33,41,45]
def N34 : List ℕ := [5,9,17,21,27,35,39,47]
def P35 : List ℕ := [4,11,16,23,29,34,41,46]
def N35 : List ℕ := [5,10,17,22,28,35,40,47]
def P36 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,36,37,38,39,40,41,42,43,44,45,46,47]
def N36 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
def P37 : List ℕ := [0,3,6,9,14,17,20,23,26,29,32,35,36,39,42,45]
def N37 : List ℕ := [2,5,8,11,12,15,18,21,24,27,30,33,38,41,44,47]
def P38 : List ℕ := [1,4,7,10,14,17,20,23,26,29,32,35,37,40,43,46]
def N38 : List ℕ := [2,5,8,11,13,16,19,22,25,28,31,34,38,41,44,47]
def P39 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23,27,28,29,33,34,35,36,37,38,42,43,44]
def N39 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20,24,25,26,30,31,32,39,40,41,45,46,47]
def P40 : List ℕ := [0,5,6,11,14,15,20,21,26,27,32,33,36,41,42,47]
def N40 : List ℕ := [2,3,8,9,12,17,18,23,24,29,30,35,38,39,44,45]
def P41 : List ℕ := [1,5,7,11,14,16,20,22,26,28,32,34,37,41,43,47]
def N41 : List ℕ := [2,4,8,10,13,17,19,23,25,29,31,35,38,40,44,46]
def P42 : List ℕ := [0,1,2,18,19,20,30,31,32,36,37,38]
def N42 : List ℕ := [6,7,8,12,13,14,24,25,26,42,43,44]
def P43 : List ℕ := [3,4,5,21,22,23,33,34,35,39,40,41]
def N43 : List ℕ := [9,10,11,15,16,17,27,28,29,45,46,47]
def P44 : List ℕ := [0,8,14,18,26,30,36,44]
def N44 : List ℕ := [2,6,12,20,24,32,38,42]
def P45 : List ℕ := [1,8,14,19,26,31,37,44]
def N45 : List ℕ := [2,7,13,20,25,32,38,43]
def P46 : List ℕ := [3,11,17,21,29,33,39,47]
def N46 : List ℕ := [5,9,15,23,27,35,41,45]
def P47 : List ℕ := [4,11,17,22,29,34,40,47]
def N47 : List ℕ := [5,10,16,23,28,35,41,46]
section Fwd
variable {S : Type} [CommRing S]
abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
theorem fl0 (u : ℕ → S) : (fw u).1.1.1.1 = ∑ c ∈ range 48, (sgn 0 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P0, List.sum_cons]; ring
theorem fl1 (u : ℕ → S) : (fw u).1.1.1.2.re = ∑ c ∈ range 48, (sgn 1 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P1, N1, List.sum_cons]; ring
theorem fl2 (u : ℕ → S) : (fw u).1.1.1.2.im = ∑ c ∈ range 48, (sgn 2 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P2, N2, List.sum_cons]; ring
theorem fl3 (u : ℕ → S) : (fw u).1.1.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P3, N3, List.sum_cons]; ring
theorem fl4 (u : ℕ → S) : (fw u).1.1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P4, N4, List.sum_cons]; ring
theorem fl5 (u : ℕ → S) : (fw u).1.1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P5, N5, List.sum_cons]; ring
theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P6, N6, List.sum_cons]; ring
theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P7, N7, List.sum_cons]; ring
theorem fl8 (u : ℕ → S) : (fw u).1.1.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P8, N8, List.sum_cons]; ring
theorem fl9 (u : ℕ → S) : (fw u).1.1.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P9, N9, List.sum_cons]; ring
theorem fl10 (u : ℕ → S) : (fw u).1.1.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P10, N10, List.sum_cons]; ring
theorem fl11 (u : ℕ → S) : (fw u).1.1.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P11, N11, List.sum_cons]; ring
theorem fl12 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 48, (sgn 0 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P12, N12, List.sum_cons]; ring
theorem fl13 (u : ℕ → S) : (fw u).1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P13, N13, List.sum_cons]; ring
theorem fl14 (u : ℕ → S) : (fw u).1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P14, N14, List.sum_cons]; ring
theorem fl15 (u : ℕ → S) : (fw u).1.2.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P15, N15, List.sum_cons]; ring
theorem fl16 (u : ℕ → S) : (fw u).1.2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P16, N16, List.sum_cons]; ring
theorem fl17 (u : ℕ → S) : (fw u).1.2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P17, N17, List.sum_cons]; ring
theorem fl18 (u : ℕ → S) : (fw u).1.2.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P18, N18, List.sum_cons]; ring
theorem fl19 (u : ℕ → S) : (fw u).1.2.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P19, N19, List.sum_cons]; ring
theorem fl20 (u : ℕ → S) : (fw u).1.2.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1 0) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P20, N20, List.sum_cons]; ring
theorem fl21 (u : ℕ → S) : (fw u).1.2.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1 0) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P21, N21, List.sum_cons]; ring
theorem fl22 (u : ℕ → S) : (fw u).1.2.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1 0) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P22, N22, List.sum_cons]; ring
theorem fl23 (u : ℕ → S) : (fw u).1.2.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1 0) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P23, N23, List.sum_cons]; ring
theorem fl24 (u : ℕ → S) : (fw u).2.1.1.1 = ∑ c ∈ range 48, (sgn 0 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P24, N24, List.sum_cons]; ring
theorem fl25 (u : ℕ → S) : (fw u).2.1.1.2.re = ∑ c ∈ range 48, (sgn 1 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P25, N25, List.sum_cons]; ring
theorem fl26 (u : ℕ → S) : (fw u).2.1.1.2.im = ∑ c ∈ range 48, (sgn 2 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P26, N26, List.sum_cons]; ring
theorem fl27 (u : ℕ → S) : (fw u).2.1.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P27, N27, List.sum_cons]; ring
theorem fl28 (u : ℕ → S) : (fw u).2.1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P28, N28, List.sum_cons]; ring
theorem fl29 (u : ℕ → S) : (fw u).2.1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P29, N29, List.sum_cons]; ring
theorem fl30 (u : ℕ → S) : (fw u).2.1.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P30, N30, List.sum_cons]; ring
theorem fl31 (u : ℕ → S) : (fw u).2.1.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P31, N31, List.sum_cons]; ring
theorem fl32 (u : ℕ → S) : (fw u).2.1.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P32, N32, List.sum_cons]; ring
theorem fl33 (u : ℕ → S) : (fw u).2.1.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P33, N33, List.sum_cons]; ring
theorem fl34 (u : ℕ → S) : (fw u).2.1.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P34, N34, List.sum_cons]; ring
theorem fl35 (u : ℕ → S) : (fw u).2.1.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P35, N35, List.sum_cons]; ring
theorem fl36 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 48, (sgn 0 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P36, N36, List.sum_cons]; ring
theorem fl37 (u : ℕ → S) : (fw u).2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P37, N37, List.sum_cons]; ring
theorem fl38 (u : ℕ → S) : (fw u).2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P38, N38, List.sum_cons]; ring
theorem fl39 (u : ℕ → S) : (fw u).2.2.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P39, N39, List.sum_cons]; ring
theorem fl40 (u : ℕ → S) : (fw u).2.2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 1) P40 N40]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P40, N40, List.sum_cons]; ring
theorem fl41 (u : ℕ → S) : (fw u).2.2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 1) P41 N41]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P41, N41, List.sum_cons]; ring
theorem fl42 (u : ℕ → S) : (fw u).2.2.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1 1) P42 N42]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P42, N42, List.sum_cons]; ring
theorem fl43 (u : ℕ → S) : (fw u).2.2.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1 1) P43 N43]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P43, N43, List.sum_cons]; ring
theorem fl44 (u : ℕ → S) : (fw u).2.2.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1 1) P44 N44]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P44, N44, List.sum_cons]; ring
theorem fl45 (u : ℕ → S) : (fw u).2.2.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1 1) P45 N45]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P45, N45, List.sum_cons]; ring
theorem fl46 (u : ℕ → S) : (fw u).2.2.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1 1) P46 N46]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P46, N46, List.sum_cons]; ring
theorem fl47 (u : ℕ → S) : (fw u).2.2.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1 1) P47 N47]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P47, N47, List.sum_cons]; ring
end Fwd
def G : GroupSpec 105 :=
  mkGroupSpec 48 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 48, res c < 105 := G.res_lt
theorem dl_spec_all : ∀ r < 105, r.Coprime 105 → dl r < 48 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 a3 : ℕ) (h0 : a0 < 3 := by decide) (h1 : a1 < 4 := by decide) (h2 : a2 < 2 := by decide) (h3 : a3 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 a3 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 a3 c h0 h1 h2 h3 hc

def slotIdx : List ℕ := [0, 6, 21, 3, 10, 24, 29, 36, 2, 42, 1, 14, 12, 20, 34, 9, 16, 30, 32, 39, 4, 19, 25, 40, 15, 8, 43, 28, 22, 7, 35, 27, 13, 38, 31, 17, 18, 11, 45, 5, 46, 33, 47, 41, 26, 44, 37, 23]
abbrev E_105 (u : ℕ) := { x : ℕ // x = O08DBankD.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_105 0 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_105 6 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_105 21 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_105 3 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_105 10 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_105 24 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_105 29 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_105 36 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_105 2 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_105 42 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_105 1 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_105 14 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_105 12 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_105 20 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_105 34 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_105 9 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_105 16 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_105 30 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_105 32 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_105 39 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_105 4 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_105 19 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_105 25 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_105 40 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_105 15 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_105 8 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_105 43 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_105 28 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_105 22 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_105 7 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_105 35 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_105 27 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_105 13 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_105 38 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_105 31 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_105 17 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_105 18 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_105 11 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_105 45 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_105 5 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_105 46 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_105 33 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_105 47 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_105 41 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_105 26 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_105 44 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_105 37 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_105 23 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 44 => er44.1
  | 45 => er45.1
  | 46 => er46.1
  | 47 => er47.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 48 → rowExp c = O08DBankD.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | _ + 48, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 48) :
    rowExp c = packed 24 n1 (fun i => count 105 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 48 0 (fun j => decide (slotIdx.getD j 0 < O08DBankD.unitSlotsA.length ∧ O08DBankD.unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 6 48 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankD.expRowA_eq_packed (slotIdx.getD c 0) 105 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankD.slotVal_q105 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 48) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 105 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
theorem hre_M (M : ℕ) : ∀ c < 48, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk





def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 48 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

def get_Qi_Qw (x : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | 3 => x.2.2 | _ => 0


def loLineW_q105 : ℕ := (Nat.add (Nat.add 0xed2ab26b8b08e72180003cad57173a87003fffffed49112294b118b480003c2c9dbb92fc003fffffed67277bcc00222280003bacf46e9c33003fffffed84fdf99d60755080003b2e59034559003fffffeda29536fe8f2f4f80003ab0d414a592003fffffedbfeda817422fdc80003a34403add8e003fffffeddd07c8dbc3f08f800039b8c10d86a0003fffffedf9e43b01ee49b38000393e541064b0003fffffee16836b4add8e6c8000396b6c84ead5003fffffee333114a1774c7a800039c576585d86003fffffee501b77508319f78000394aefd2ef8d003fffffee6cc0fab8f9f975800038d16c1a89d1003fffffee8929bafae89eaa80003858e6c55783003fffffeea55639312dc07f800037e16288e373003fffffeec146f5bf2c14f380003795f97ff1be003fffffeedd0b2402180d688000386ea42ec37d003fffffeef9497e420c970c800037f6fda5b441003fffffef1545010a8ae5b58000378058d16b4f003fffffef31053e426a18718000370aa9b3fe94003fffffef4c8a9cd35523b180003695f5a5edf3003fffffef67d5a1d87ef4d180003622381fbec2003fffffef82e6c80c177ecb800035af6f29e6b4003fffffef9dbe82ebd054488000353d98acdc02003fffffefb85d5ffeb52c72800034ccb2a38e0a003fffffefd2c3c33c3c7de88000345d8f4a7e01003fffffefecf25c3fe5d659800035661904fcb8003ffffff007a60200c89c7e800034f4eb4e6d2c003ffffff0222080ae3731c880003484aa0f852a003ffffff03c62e092259b90800034bf316478b3003ffffff056bb0bcd163b9a8000351d8d991fcb003ffffff07150db332a1c47800034ad08dad921003ffffff08ba76980de8be68000343d6c9e18fd003ffffff0a5c629c113a786800033cec10561bd003ffffff0bfad953d43020e80003360fa27ed81003ffffff0d95e1c21b324f8800032f41febcb93003ffffff0f2d835aecb3dd3800032914bd4053c003ffffff10c1edce3a6a700800033940ff9bc36003ffffff125eb4316f60b8e800033269d3d1c19003ffffff13f7eaba6f8aeea800032ba7f860aa0003ffffff158dc010b5b94748000324f0caf1b93003ffffff172039150cec768800031e48186b3a9003ffffff18af5dd0f3b0c738000317ad4ce9a1e003ffffff1a3b351cf98653a80003112072249ee003ffffff1bc3c5e6f318d49800030aa1699bb07003ffffff1d49173f5905df080003043017a518b003ffffff1ecb2fedde2a4b880002fdc949bf124003ffffff204a160ee4fdc5480002f7764ad23eb003ffffff21c5d2796f1b1ff80002f18a1e5ced5003ffffff233e83473061aa5800030249d07d038003ffffff24bfc25f88e470880002fbeb0cf911f003ffffff263db894c286ca080002f59991e8f62003ffffff27b885eef8adb3480002ef556bbada6003ffffff29303148ba23b4680002fabc6cd69d8003ffffff2aad1d448140c6d80002fa20c9b9980003ffffff2c2a927b73c9e6c80002f3d4019dc62003ffffff2da47cc5d36768180002ed945c5fa83003ffffff2f1b47f1e7c82eb80002e761e406fee003ffffff308ef97772487b280002e13ca524f5e003ffffff31ff98654e09f4080002db2104cd636003ffffff336d2a5b82e170a80002d518a126e48003ffffff34d7b7f243637df80002cf19cd270de003ffffff363f45684e3744180002c9279e31e56003ffffff37a3d9c56080f2880002c341fa43b19003ffffff39057b63a2cfc7d80002bd68c6c8802003ffffff3a6430534d0897b80002b79c111dfba003ffffff3bbffef00ff7e4d80002b25950923a6003ffffff3d191032d99c24a80002c35af84b0b3003ffffff3e7ade9d59ea95080002bd82775f2ae003ffffff3fd9a072f2dc1f980002b7b6226126e003ffffff41357c14483e9e280002b1f6072ba82003ffffff428e77a718a76ea80002ac3f3b50af6003ffffff43e498ae9e07b6280002a69a17e4e60003ffffff4537e6fb4ed6bb880002a0fe381fcaa003ffffff468866ac5b6f4e2800029b6e0522ac9003ffffff47d61de0f88a4078000295e98e1b540003ffffff4921139eb054d2b800029070b8e4422003ffffff4a694c9841058a3800028b042287a91003ffffff4baecf1351f6a258000285a1e50f750003ffffff4cf1a076997c3f080002804b669d13c003ffffff4e31c6b008e41dd800027b002a8aa72003ffffff4f6f474a6cf0ee28000275c01802d2a003ffffff50aa27da8c4cce4800027f87a25cfc2003ffffff51e98bdc5594217800028258c6f0d13003ffffff532b0d32a6301e1800027d0a1674a9a003ffffff546992bd823ed678000277c66f19461003ffffff55a5767e45b8f1380002728e07dfb5c003ffffff56debdffa5b56a8800026d5df2644b0003ffffff58156e34831d29b80002683dd97f27a003ffffff59498e388579e4d8000263263287c84003ffffff5a7b21dfa7afa15800025e192160c3e003ffffff5baa2ef51d43009800025916dd82d4d003ffffff5cd6badc77095ea80002541f01dcf88003ffffff5e00cae00b103c88000255302c00d52003ffffff5f2b1069bd20b908000261422f9c4df003ffffff605c0205477f5de800025c39ce7eced003ffffff618a1f755ac15f480002573c2e84b4d003ffffff62b5be1d43db982800025248ecabc7c003ffffff63dee306df20ad2800024d601870101003ffffff650593ad1d8740c800024c40bfe7085003ffffff662b64b7d85264c800025a999a23780003ffffff6759011f200659380002559fec78300003ffffff6883d1a16f246b28000250ad3898048003ffffff69ac29c1cdfe131 (Nat.shiftLeft 0x9377ee60003fffffdde20cfc0e06a03580005e0d2554b26e003fffffde111a16652b24b380005d43b8566347003fffffde3fbc1c80fa9e8680005d2e77a59269003fffffde6e46988ea706b080005d6ae9d8603d003fffffde9cffb7627914d980005dfdfbd315ff003fffffdecc07b6d546fb4280005d34dade026f003fffffdefaa259dc07ebed80005c6e52dec69c003fffffdf28d9a7268d2e4a80005ba868134d17003fffffdf56ae0bda5f801680005ae5436fa16f003fffffdf8420d6d6f1737280005a232ea0e5c1003fffffdfb1327611309e6c800059be4ff758c4003fffffdfde0584ab7c677780005a29fb792327003fffffe00b2679f3028e3780005aa8248f9dec003fffffe0386e5e0d724cf680005a2ed326e441003fffffe0659140c7a349398000596e6ad2a496003fffffe092488032355f64800058af9b3337a6003fffffe0bea057b91c1fc3800058a1fadebb6d003fffffe0eae51baa6e6327800058bb7a127c73003fffffe1174ea7943ec7bd800057fe4be2d96d003fffffe1434dd2ff5d9f8e800057428ca11975003fffffe16eef13631745ad800056886d768957003fffffe19a335e2e90c9808000573c1ecf2136003fffffe1c5cac939cbdd1a8000569b7ae88947003fffffe1f11e03fe715703800055e2cf7fa84c003fffffe21c0f75c9617e368000566ebe161b3b003fffffe2473b6662029e55800055f8b0b4b773003fffffe2724270573cedbb8000554177006b06003fffffe29ce32b83b4de738000548bbd371c5f003fffffe2c7291f20ba81c8800053e04ee8bb68003fffffe2f11758037e68e5800054a95ea5d62d003fffffe31b6e75b4873e0a800053f4faa7c89f003fffffe34568fdc493e3998000534217de140e003fffffe36f0a097adb6c6e80005290b30c23d6003fffffe3985277af978d33800051ee6747b0d6003fffffe3c146ac65be804b800052b62ae99d9c003fffffe3eaa536cae9af25800052871209dac8003fffffe413dd83c05fad90800052da0918a8da003fffffe43d55815352fb9480005229a615a21f003fffffe4666a69a4868cc78000517ab6950131003fffffe48f27cf96727c37800050cd39fc6624003fffffe4b78e77275eda0280005020db37b5e9003fffffe4df9f06074d149980004f768d5dfe54003fffffe5075a696d0b2bc180004ecd59c68728003fffffe52ec11ffda510d780004e2587ff2cd5003fffffe555d3eef5648f5d80004e29c1590944003fffffe57cde024d86739c80004e5b63796a26003fffffe5a416149293be8180004e978fba4208003fffffe5cb56dafe9ddd0880004e8fcdba6116003fffffe5f2a930d58ed55880004de8a4b3792b003fffffe6199d8e4730585f80004d42e0484822003fffffe6403f0a0084575f80004c9e78b6f78a003fffffe6668e514ebf698d80004bfb6d98520d003fffffe68c8c12fcdf530c80004ca42f2f3928003fffffe6b2d4000b2f564f80004c3877bab286003fffffe6d8f9617229b89c80004b96560e8d6b003fffffe6fec497b7498dd080004af58bdeed37003fffffe7243f68d255e37a80004babfe897be5003fffffe74a0c6e76e0903280004b3670b00a1f003fffffe76faf939ad283e780004a9685158618003fffffe794fae105e0a92b800049f7ec366a69003fffffe7b9f6e1e369a3b48000495aa0be9bb1003fffffe7dea43da5096f20800048bea4dc71ab003fffffe803039ab4196dc780004823f0fce231003fffffe827159d33083aa18000478a84b5e77d003fffffe84adae97c1a7cf8800046f25d75499f003fffffe86e541a49bd14578000465b78717f96003fffffe89181e1a36c65be800045c5d58c5d99003fffffe8b464e0ce778352800045316fa9acee003fffffe8d6fda19a16b8868000449e41ace507003fffffe8f94ccd3bbc788c8000440be84f2a70003fffffe91b52e6657c6f918000437b8cf901ef003fffffe93d10ce2e78c85d80004453667ece4a003fffffe95f3464805cf05c800043da207fa70c003fffffe981266dbcf75f0880004349da8cb8df003fffffe9a2cb660a0333a4800042bac88fde0e003fffffe9c428cc5d8c531a800042a76ca31f9f003fffffe9e5736d66f2e13b8000431dfed84477003fffffea070b5544e6b8728000428f57c6ac6e003fffffea28530b3b319b7a8000436ed47d1b31003fffffea4a055c7cb94014800042f1272cffa4003fffffea6b81dd2dd207b980004262f16e7134003fffffea8cb357a09511f6800041d5e64b2432003fffffeaad9e5e6fc6433f8000416495daf651003fffffeace4b6975f4326e8000423d01e5096c003fffffeaef6f7bde930bba800041b059420038003fffffeb1047b28e9d7588800041fc75f13033003fffffeb313c996eba4b388000421658b490ad003fffffeb525088ecf1c3b580004189aee583c5003fffffeb731587484640f4800040feefd53b7c003fffffeb939521505d708880004074f72664ae003fffffebb3cfa85e9b7cd5800040812a56545c003fffffebd40755dc7ac83f800040dfe29672e8003fffffebf47ff48badd56780004056837e57e8003fffffec14ab527d1bbfdc80003fcdfb7e13ac003fffffec34925ca3cda61180003f46968a16cb003fffffec5435b3990ced2c80003ebff24a218b003fffffec7395d24d9f076f80003e3b2519e874003fffffec92b383fde2ce7b80003db713dda4e9003fffffecb18f1826bc8e8a80003d3419ea4ade003fffffecd0292f3b1a116a80003cb2325c069f003fffffecee8253220450ff80003c315d800445003fffffed0c9b0c93f3018f80003c3f6187768f003fffff 16384)) (Nat.shiftLeft 0x80007d858e64b4a8003fffffca784663be2de37f80007dd2f78eab1d003fffffcab727b339b4865780007d1d7b86bace003fffffcaf5c56eab98425980007c50dedb2da5003fffffcb33e16f951cac1780007c94b8ed5970003fffffcb72381ee03259e680007bcd89b8f66f003fffffcbb011f357ceeca080007c0e3a8ef3ee003fffffcbee25e3276c40fc80007c5292c0a79d003fffffcc2c418abe34d71680007b87ed5888e2003fffffcc6a11f9c60a39e080007bbb53726759003fffffcca7e0b741cf340680007b0313a0d009003fffffcce570c810853e5780007b1990885aa3003fffffcd22ecbff9c863b480007a827f1c4b69003fffffcd603e8ad24c815a8000797a0b0d5be0003fffffcd9cfb8413e4b650800079dbeefd1e92003fffffcdd9df9c9a725a5e800078fd9789020e003fffffce1667290324ab6d80007920c8455816003fffffce52e73c66007f75800078f42bdcf048003fffffce8f61846e1c261f800079eb889968bc003fffffcecc55e15bc54d1a8000799b282deac0003fffffcf0934074bcd512680007895da9176bb003fffffcf457f25c625ced380007791e15501a4003fffffcf814804fc30364d800077d08bd036f0003fffffcfbd21ff532865558000771ea5bbb381003fffffcff8bf09d31c6986800076e59688e4ec003fffffd03421529d529ccf800076ae41333db0003fffffd06f88b87d83df11800075ae9415165e003fffffd0aa5ff2508234b4800074b10d1b0414003fffffd0e4b88736593b13800073b5c83acf92003fffffd11e93606098b9a7800072bc57e77531003fffffd157f1835051e378800073499537c84f003fffffd191925e5a9c87e0800072e5402f8588003fffffd1caf7cf20f3c548800073c515679300003fffffd204d9aa6aa983968000738b3feb7171003fffffd23eaf1b05dadadd800073ec6024f3b5003fffffd2789a1e321c7c48800073289ae6aac7003fffffd2b238de7135b2f080007230eaf24946003fffffd2eb515529651fd88000713a834901c2003fffffd323eec2221f4f0480007047bc07aa5c003fffffd35c12dc097ea6b580006f56345920d3003fffffd393bdf639fa491680006fca0dc3bd18003fffffd3cb99796497c3f480006f04e2b001f9003fffffd40324a8a577f0c080006e16262c9f69003fffffd43a2fbd0bf6c7ef80006d296ab73045003fffffd470c47442e8c9c980006cf024762ebb003fffffd4a72d76114d420c80006db85e57ebe9003fffffd4de08df201888b980006d8491ce6009003fffffd514da1f62b3886780006db18a1e3309003fffffd54ba366aad7a5e580006d3b555b0dec003fffffd5824fb04d1cb7f880006c50bcc34ed4003fffffd5b878124d67e26b80006cced12dda8d003fffffd5eed6540652fe1c80006d873ec2aad8003fffffd6259c9b3598731380006cad7039b69e003fffffd65bf771019929e180006bdc457c1ba7003fffffd691e0912ce9c94380006c699c12ccb5003fffffd6c81b2a0c334ce080006b810cc69fda003fffffd6fddc000847360480006ac4ec4ac2d1003fffffd733363026fda8ca80006b41e3048838003fffffd768e00f3a2e391780006a5be87b5881003fffffd79e0e523320f18d80006998c21debc8003fffffd7d2d3e58a1c8aff80006a215d207c63003fffffd807ec18dbadfc078000693dd9767298003fffffd83c8b598aa9fae48000685cf7c6c06c003fffffd870ba02d3aa6d978000677d600b604c003fffffd8a478aeee1f32148000669f64936739003fffffd8d7c86de2283d5f80006721976038fd003fffffd90b4f2b75f39363800067b573389b67003fffffd93f258887271eed8000671f0a9cf8a8003fffffd972c14def347c4e80006641a030c340003fffffd9a5e24b0bf4e952800066448f5c3b21003fffffd9d8f671afc38e6280006617094db6d7003fffffda0c0fe4870e1164800065c44589077d003fffffda3ee430d358d9ab80006644180d30af003fffffda7206be319105ed8000669c53d1aec0003fffffdaa56209d9d91808800065c1546e2147003fffffdad842cd23fb63198000665e257630f3003fffffdb0b6c374a0cd56480006596f265fece003fffffdb3e3c261f69bcbe800064bd0b603882003fffffdb709ae12af9aba9800063e63975cd0f003fffffdba28e1f01911f628000631093c8c9f3003fffffdbd4167d3628ca088000623c2e37870a003fffffdc0534bf026c2a208000616a8f444242003fffffdc35ea1f5087107b800061f01cadd2d4003fffffdc66d747e6f9915380006151832713a5003fffffdc978a12919ee390800060820b326ee8003fffffdcc7cb43f666255580005fb3b11bc6c5003fffffdcf7a52417dab2a880005ee70bcb1e7b003fffffdd2718a55d2e8cb680005e1c19ffc20a003fffffdd5626c75b743ef380005d523af9d471003fffffdd84d0188d19001580005d1ce2899143003fffffddb351ecef73436880005d69 32768))
def hiLineW_q105 : ℕ := (Nat.add (Nat.add 0xed2f8f492bfb6c3b80003ca3e3ec1b10003fffffed4e06653ec842dd80003c2330fc3130003fffffed6c1849d7f1b2f780003ba38e27f73a003fffffed89ea5d9feee1c180003b24f92a0828003fffffeda77d2648a93ed580003aa76ddb7901003fffffedc4d12ae5cafb2a80003a2af289e96f003fffffede1e6edb7010c07800039af79e4bc2d003fffffedfebef4d2b72ecf8000393501f449e5003fffffee1b59c190db78f280003961df7555fe003fffffee37e3953a4edf1e800039bc4cdb2f9c003fffffee54e8c42f93150e80003941cce27c0a003fffffee7189f29de0ad30800038c84ff506e7003fffffee8dee633246acdb8000384fd63ca080003fffffeeaa16950bf1863e800037d858c060ab003fffffeec6030792ef263b8000378cf57028c3003fffffeee1b97a79631dbc80003865a79ec446003fffffeefdfcaddef8aee4800037ee0cdc60f7003fffffef19f3fb696d2bc78000377769e3af03003fffffef35aff6de112dc680003701c68207cc003fffffef51312009a04ba98000368d195366ce003fffffef6c77f207f750e98000361962ad65bf003fffffef8784e81adb63c4800035a6a08c11b8003fffffefa2587c8b0fb91e80003534d0f0b071003fffffefbcf3289dc83f4c800034c3f1eefb3f003fffffefd755649bc758bf800034541f2986bc003fffffeff17fb6865102428000355d6ae5656a003ffffff00c2f08da0f2708800034ec44152243003ffffff026a56dc27acce08000347c0ecc4a25003ffffff040e3b772779382800034b645b2c3c0003ffffff05b16e083c2191b80003515051417e7003ffffff075c937c391b7dc800034a482645263003ffffff0901bbb187e78a980003434f23c0f03003ffffff0aa3675c71eb976800033c648bff94a003ffffff0c419db2bd69c6b800033588ddefcd6003ffffff0ddc66290c3c399800032ebb5cd9760003ffffff0f73c7d68a9f2db80003288f7231dea003ffffff1107d651f18dd4f8000338bb8c2e1e3003ffffff12a4740b9e41b3e8000331e95e758d1003ffffff143d6ccb09624a2800032b23699f518003ffffff15d301e9d1f6c2d80003246cff91908003ffffff17653c558a615e5800031dc471b97aa003ffffff18f42271a724df480003172a1981d5a003ffffff1a7fbb59609f82280003109db2118bb003ffffff1c080e04dd7e37b800030a1f1e83580003ffffff1d8d21724a53ace8000303ae4191f38003ffffff1f0efc54ee8edde80002fd4bdd47d84003ffffff208da5fc768a1f180002f6f50f89ca9003ffffff220923c725e38fa80002f109cac357a003ffffff2381856c91463be8000301ca18d6cb3003ffffff2502941c91d800080002fb6b7b5340e003ffffff26804d8ca0c63d380002f51a781e2b3003ffffff27fade729bb166e80002eed6c904767003ffffff29724d8cba9c9a280002fa393e1a658003ffffff2aed82edb81d39e80002f9a35ddcfa1003ffffff2c6c3185761afc380002f356bcefd70003ffffff2de5e08635457d880002ed178d75b47003ffffff2f5c6ffaf4f17e180002e6e58c921da003ffffff30cfe653b93a05680002e0c076a39b9003ffffff32404a2dcd74bdc80002daa9941d924003ffffff33ada28d523238b80002d49d629404b003ffffff3517f4441810a6d80002ce9f0703a32003ffffff367f474edb065b180002c8ad515aac8003ffffff37e3a163adc54f380002c2c826c2296003ffffff394508ef0c636e780002bcef6ca6076003ffffff3aa384024f726e780002b722e1d83e7003ffffff3bff18c9010cb2c80002b1e03511513003ffffff3d57d7e5d73497780002c2e3064345f003ffffff3eb9801cc27848a80002bd0ab08036a003ffffff401808e0c0ab9fb80002b73ed612f9f003ffffff4173abaff81018a80002b17f3577852003ffffff42cc6e93aab4dbb80002abcc8ce53a6003ffffff4422582f05e59c280002a6243b800f4003ffffff45756d1c59a89d280002a08888bdf06003ffffff46c5b49488c1af6800029af8d15528d003ffffff4813343d737f283800029574d5eb0d3003ffffff495df1ce09b9815800028ffc7d30142003ffffff4aa5f32b66515d2800028a8f5e8f280003ffffff4beb3e070a983ef80002852e0486195003ffffff4d2dd82e0b41572800027fd802a9b53003ffffff4e6dc74d839778a800027a8d4335fc8003ffffff4fab110632c351580002754daf00dea003ffffff50e5badaadb89df800027f10695b9b1003ffffff5222e09f806bd4a8000281e7540589d003ffffff53662dd3656cf28800027c98d1f2f0b003ffffff54a47d5106b2686800027755a8685c5003ffffff55e02b32f6febd480002721d7082acc003ffffff57193cf2e3529e8800026cf121d50f3003ffffff584fb883cd685428000267ce3ec6ae2003ffffff5983a23ee52c4a38000262b6c815441003ffffff5ab5009701a0e18800025daa35c19f5003ffffff5be3d89f7204e168000258a82239a74003ffffff5d102f9813ae4d78000253b0c729a38003ffffff5e3a0adcb88e1f28000254bd54cab16003ffffff5f62709faa3e1148000260d4ef7cc1c003ffffff6094d3cc2c10e1b800025bcd0caee5c003ffffff61c2bd3874c62118000256cf9e4601f003ffffff62ee27e7daa372e8000251dcdc878d4003ffffff6417192f8c7365b800024cf48a28a70003ffffff653d96481de2412800024bd08f84bc1003ffffff66621d0caccad84800025a2eb6e8df3003ffffff679097c9b3df95f80002553589af886003ffffff68bb3567a2a2fc18000251531269827003ffffff69e35f9afc4386f (Nat.shiftLeft 0x7e2063e5003fffffdde9288c6bbee5fb80005dffc69cd079003fffffde1832feb911835b80005d370e409f6c003fffffde46cf055455d9eb80005d20d85c5244003fffffde753ad94295c9bd80005d5e019f3535003fffffdea3ffce58ec070c80005df0cd4c7b40003fffffded30744fc58e57d80005d285dddb789003fffffdf019bf383da2a0f80005c613569fc91003fffffdf2fccf4368682aa80005b9c245aaa60003fffffdf5d9b83c4d4512080005ad83bfda26b003fffffdf8b07ff441e7ecf80005a162fe1ba01003fffffdfb81392c2612779800059b10791f78f003fffffdfe4d23a58b8487a80005a1d17f9b39a003fffffe011fb3b911c5da680005a9b9808b015003fffffe03f326d35f43ec080005a220aefed33003fffffe06c59aa1c4b6aa480005961ab6a3d66003fffffe0990af8221c2b0d800058a2e4a56d95003fffffe0c55ce1c12848d980005894f27e5cad003fffffe0f182c2ebafd538800058aeda397ee7003fffffe11dff08727d3a7b800057f19c957e2c003fffffe149f8514c044f5e80005735fed1a21c003fffffe17593c6c412aa5f8000567be8a86c26003fffffe1a0d2302a1e6a308000572f504c1346003fffffe1cc5ffcfeec6e388000568f0d2096e7003fffffe1f7b0dbb80666f3800055d66fde0c78003fffffe2229c8758f0499880005662c7f076bc003fffffe24db7c6bcf6aed1800055ec68415def003fffffe278c3a7ee4ce2bc8000553532e144b7003fffffe2a35eb3bdf4cc9d8000547f87642a68003fffffe2cd9ee8d2a61625800053d48519aa68003fffffe2f78641a3fdb8c18000549d3b52a898003fffffe321d8871b9d000c800053e8e5afa387003fffffe34bcd6a10f043bd800053360c4c490a003fffffe37568df649d6bad80005284ac0ce8e6003fffffe39eaba3a8ff4782800051e2c05d8fa2003fffffe3c798767b65213a800052aa40c31f69003fffffe3f0f2da5a82e24a8000527ad67996f7003fffffe41a0f14fd91a07b800052ce36d6541b003fffffe44397baf99562858000521dd8778bde003fffffe46ca713f8d3f71b8000516ef29d6860003fffffe4955efa55db8985800050c17fb798af003fffffe4bdc0251f2a6701800050159cc519b7003fffffe4e5cb604c19a50680004f6ae6988b56003fffffe50d8129e9cd4b1d80004ec1b7cc9724003fffffe534e26f46fd7edb80004e19f4df110e003fffffe55befd11083dd5180004e1de31062bb003fffffe582d95f897c67a480004e4fe40a7650003fffffe5aa26d7eb7f5e9780004e8bc606ee21003fffffe5d14751226765e180004e8466f5c039003fffffe5f8aeda439eca7880004ddd47ce07be003fffffe61f9de44443297180004d37887a532e003fffffe6463a0dc5aa8ab680004c932af78935003fffffe66c8408def9737f80004bf029dd41a8003fffffe6927c81589ecaa780004c989e48a8b0003fffffe6b8b568e7fb267380004c2d4817644b003fffffe6dedef2fd2bd33980004b8b30956539003fffffe704a4ef1457929580004aea70910215003fffffe72a1a8918420d1580004ba09b61a7a3003fffffe74fdac5a145861580004b2b6eb0d33a003fffffe7757ffb1144887680004a8b88665883003fffffe79ac6200d44d267800049ecf4d85795003fffffe7bfbcfbabee00ea8000494fb3b40f22003fffffe7e46535eae81832800048b3bd52db2d003fffffe808bf74266c6d348000481913c8eb98003fffffe82ccc5cccb200ac8000477fb1fae489003fffffe8508c93c2be9287800046e79528d53d003fffffe87400bb806388df80004650baab770f003fffffe897297402c0f48d800045bb1d63454d003fffffe8ba075d13bef2af80004526bd1e8560003fffffe8dc9b1679ed40a48000449399c20322003fffffe8fee53d6d55596880004401d3495210003fffffe920e680394c481e80004370f5671f41003fffffe9429f41176f8fea80004448834a1193003fffffe964b953290b2e35800043cf9e2df80c003fffffe986aa9b3222bee68000433f62f7de9e003fffffe9a84aa48c81781c800042b056d9e7d3003fffffe9c9a327196dde838000429cb0b4762a003fffffe9eacf618b2c900d80004313a27c12db003fffffea0c7b84193675ab8000428506378026003fffffea2dbe5db10ca098800043642727c0ac003fffffea4f6863c4da7e4c800042e6eb1a18fb003fffffea70e328c1762f4b80004258bb654aac003fffffea920fdc4df8a413800041cbbb1f6ef4003fffffeab2f60ef7b9033f8000415a827e527b003fffffead39996e6d8a19480004232e77fb232003fffffeaf4bd45736c8e3b800041a644df8b42003fffffeb1590bda187829b800041f21961d823003fffffeb36636e570108a98000420c5f11e1c0003fffffeb578fcc34a2c11e8000418041b13687003fffffeb785040d400dede800040f5074efc17003fffffeb98cb05c8d7dac08000406b14cca703003fffffebb900e2abc2ffa680004076fa179f4a003fffffebd9176fb4daed46800040d6791ae5f6003fffffebf9a7abe8143d438000404cbd4e5d1b003fffffec19ce4fe1b0d44480003fc440758f3d003fffffec39b0c1587d3e4280003f3ce1cc19c3003fffffec594f82cd94dece80003eb6c370a70a003fffffec78ab344132080a80003e317ce78d0b003fffffec97c43101357dae80003dad72047845003fffffecb69b39c599fa5f80003d2a7e5f1e6d003fffffecd530c80b20f6f080003ca8a22db435003fffffecf385678fa5dc3d80003c27d8a35bcb003fffffed1199a067eeef2480003c358f4f9b9a003fffff 16384)) (Nat.shiftLeft 0x80007d7488ec224f003fffffca8200113d5a5fe080007dc0af53914b003fffffcac0c839640f24d780007d0b9c82fdcd003fffffcaff664cae16416880007c3eb2b26094003fffffcb3d7440d0b3084180007c82f9d9fa8d003fffffcb7bc85d777beef380007bbb7db4d550003fffffcbb99389d4871e6e80007bfc96b10b00003fffffcbf7a59aded34bde80007c40a15347ec003fffffcc35b2ea26497f5b80007b76650932c6003fffffcc7381464ebfd8c880007baaa496c32f003fffffccb140461cee25ee80007af30d74fcff003fffffcceed02314cac46080007b0953dbf0ff003fffffcd2c38eefcfe530180007a7133792827003fffffcd698d3c32a31b5f800079689c4482fa003fffffcda642495cb31f67800079ca5ff34caf003fffffcde31a78f83bc5c5800078ed8d30ae6a003fffffce1f9e43d4d82d6480007910c237e6ed003fffffce5c0c2a268256c9800078e2c8f48eb1003fffffce987cb57f391a1a800079da3ac314bc003fffffced5634394c7cdc98000798b904b9951003fffffcf124ae4d8b059ea80007885018f5a25003fffffcf4e8de1af469d968000778111e15185003fffffcf8a4f1c852656b3800077c0b902d290003fffffcfc61996bcb43a438000770df3aea44c003fffffd001b65c4fcc6c4a800076d5a4442c0c003fffffd03cfed93a6ba1f68000769da7d6fa13003fffffd078706ccf6b1ccc8000759e09992e66003fffffd0b3401f4941e6ae800074a08ca80810003fffffd0ed91131060f30b800073a51de5f6d8003fffffd1276455419daa2c800072abebc53e54003fffffd160baf5afaab6eb80007338bbcd209d003fffffd19a524e11528364800072d499cf3d3d003fffffd1d3a1feceb6ba53800073b57b40ef1c003fffffd20d7920cea4a9968000737b10dec36d003fffffd247598b78152995800073dd280161dc003fffffd2813788d5dddf61800073188aa82723003fffffd2bad4268d7f10e180007220e527a017003fffffd2f3e54027edb0ea8000712bb285e992003fffffd32c7bbeab7201df80007037cb946edb003fffffd36498189a849f1580006f464eac88e5003fffffd39c3be2ca69690c80006fbb18e1ec09003fffffd3d40b029dbf1f0380006ef517adbbbc003fffffd40b93a7d2f8c5ed80006e066b0818c1003fffffd442977daca21dcb80006d19ba8603e3003fffffd47924f9ec781aec80006ce022bddc12003fffffd4af7224ee57fca780006da9243b14b8003fffffd4e6466ec57a078c80006d750ce53609003fffffd51d245a4c74ebd180006da1ba653824003fffffd553d75c208d590a80006d2bebc82bcb003fffffd58a8b4f739ad93880006c415e78876e003fffffd5c0ac9a80e7d19880006cbf2493d90d003fffffd5f6ff3c3f1628f680006d777fdf72b6003fffffd62dbfff6517f81680006c9f1ae7d8d4003fffffd66416781f619f7980006bcda21dde82003fffffd699f604713ea27d80006c5b5c3d0bda003fffffd6d02bc59f3ad13580006b72dbb6efad003fffffd705e5a9b53f2e8d80006ab667efcfc9003fffffd73b3423731ff48280006b33c6e7dbb4003fffffd770db81fed184bb80006a4dd1638c46003fffffd7a602e0b228a0a68000698a5ccc60e1003fffffd7dabd978a6aac6280006a139076694a003fffffd80fd2a14e4e24798000693020227d9c003fffffd8446b1d3b0f48a28000684e3f6746c6003fffffd87892a7ead9cdb48000676e83643970003fffffd8ac4a835cb415cc80006690c43d1da4003fffffd8df9376153c669980006712a9c7fdec003fffffd9130d27bb348297800067a6964d4613003fffffd946d9a4ea861cfb80006710937ed37b003fffffd97a776f45dff95880006633f8d3e09a003fffffd9ad91fa5c49a55180006636da89e390003fffffd9e089b447b02b2380006608b1fb4597003fffffda13b1b9c5ab7914800065b5a31ab2cf003fffffda466ce03a52f535800066358130c1f2003fffffda798f76ae1674998000668eea6283b6003fffffdaacef8e7964a238800065b3339d8493003fffffdadfc99870baeeef8000664f9a359e48003fffffdb12e9aa9b42b7e280006588ea88efa0003fffffdb45b582baf0a075800064affa542ce3003fffffdb780e0b5f775f44800063d84ad806e8003fffffdba9fa96f356b63080006302a7faeadb003fffffdbdb7c745a57fdcc8000622f0963fde3003fffffdc0c94810f7de3ea8000615cbd071cb0003fffffdc3d434aa9bef2b3800061e1fe52bce5003fffffdc6e22c33d70248480006144ab2783a3003fffffdc9ed655e6a9b23d800060745a9665a7003fffffdccf10e6e90bc52780005fa608966d15003fffffdcfee46f5b85d2b880005ed9704984fa003fffffdd2e51aa867ffe2980005e0e8b8dbd35003fffffdd5d59723878428a80005d459aa7bacf003fffffdd8bfcc01b8c6ff180005d0f0dc1117f003fffffddba622b5b5b467d80005d5c 32768))
def lastLoV_q105 : ℕ := 77371248584944848483220446
def lastHiV_q105 : ℕ := 77371248587851291470836264

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 19 4 48 regW39 lastLoV_q105 lastHiV_q105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 19 4 48 regW39 loLineW_q105 hiLineW_q105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 19 4 48 regW39 loLineW_q105 hiLineW_q105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 19 4 48 regW39 loLineW_q105 hiLineW_q105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 19 4 48 regW39 loLineW_q105 hiLineW_q105 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 19 4 48 regW39 loLineW_q105 hiLineW_q105 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q105 : LinSpec 105 19 4 loLineW_q105 hiLineW_q105 lastLoV_q105 lastHiV_q105 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 105) (qMulV := 1) (cMulV := 1) (E := 19) (E0 := 4) (phi := 48)
    (regW := regW39) (loLineW := loLineW_q105) (hiLineW := hiLineW_q105) (lastLoV := lastLoV_q105) (lastHiV := lastHiV_q105)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q105
end
end O08DMod105
