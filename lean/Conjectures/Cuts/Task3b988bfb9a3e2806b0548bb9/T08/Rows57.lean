import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankD
namespace O08DMod57
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LeafWin
namespace Q57

def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 57
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 2 29 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 5 23 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 7 49 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 11 26 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 13 22 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 17 47 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 57 23 5 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 57 43890 [2, 5, 7, 11] 240 143820 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 57) (t : ℝ) :
    O08DDensity.points 57 (1 * O08DLogShort.wheel) a t = O08DDensity.points 57 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 57)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 57 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (57 : ℕ).totient)) (27 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 57 57 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 57 114 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 57 570 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 57 3990 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 57 43890 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 57 43890 ((240 : ℝ) / 43890) ((143820 : ℝ) / 43890) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 5, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 43890)
    (by decide : (13 : ℕ).Coprime 57) (by decide +kernel : O08DDensity.Invertible 57 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 570570)
    (by decide : (17 : ℕ).Coprime 57) (by decide +kernel : O08DDensity.Invertible 57 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 57) (by decide +kernel : O08DDensity.Invertible 57 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (57 : ℕ).totient = 36 := by decide
  have hrho : ((240 : ℝ) / 43890) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (57 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((143820 : ℝ) / 43890)))) ≤ (27 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 57).all fun a => !decide (a.Coprime 57) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 36) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 7 * (O08DLogShort.wheel * 36))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 57 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (57 : ℕ).totient)) (7 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 57 57 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 57 114 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 57 570 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 57 3990 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 57 43890 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 57 570570 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 57 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 17) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 57 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 57 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 36)) (E0 := 7) (by decide) hrw ep_ok
  have hphi : (57 : ℕ).totient = 36 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 4, 16, 7, 28, 55, 49, 25, 43, 20, 23, 35, 26, 47, 17, 11, 44, 5, 37, 34, 22, 31, 10, 40, 46, 13, 52, 56, 53, 41, 50, 29, 2, 8, 32, 14]
def dlList : List ℕ := [0, 0, 32, 0, 1, 17, 0, 3, 33, 0, 22, 15, 0, 25, 35, 0, 2, 14, 0, 0, 9, 0, 20, 10, 0, 7, 12, 0, 4, 31, 0, 21, 34, 0, 19, 11, 0, 18, 0, 0, 23, 29, 0, 8, 16, 0, 24, 13, 0, 6, 30, 0, 26, 28, 0, 5, 27]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 9 + b % 9) % 9) + 9 * (((a / 9) % 2 + (b / 9) % 2) % 2) + 18 * ((a / 18 + b / 18) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 9 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
abbrev Out (S : Type) [CommRing S] := T2 (T2 (T9 (S)))
def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage9 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
def sgn (a0 a1 a2 c : ℕ) : ℤ := e9 a0 (c % 9) * e2 a1 ((c / 9) % 2) * e2 a2 (c / 18)
theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 9) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 36) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e9 a0 (c % 9)| ≤ 1 := e9_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 9) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 18)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e9 a0 (c % 9)| * |e2 a1 ((c / 9) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e9 a0 (c % 9))]
  nlinarith [abs_nonneg (e2 a2 (c / 18)), mul_nonneg (abs_nonneg (e9 a0 (c % 9))) (abs_nonneg (e2 a1 ((c / 9) % 2)))]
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

def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), (⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f3 : ℕ) : ZMod M96), ((x.f4 : ℕ) : ZMod M96)⟩, ⟨((x.f5 : ℕ) : ZMod M96), ((x.f6 : ℕ) : ZMod M96)⟩, ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩⟩)), (((x.f9 : ℕ) : ZMod M96), (⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f12 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96)⟩, ⟨((x.f14 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩, ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩⟩))), ((((x.f18 : ℕ) : ZMod M96), (⟨((x.f19 : ℕ) : ZMod M96), ((x.f20 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f21 : ℕ) : ZMod M96), ((x.f22 : ℕ) : ZMod M96)⟩, ⟨((x.f23 : ℕ) : ZMod M96), ((x.f24 : ℕ) : ZMod M96)⟩, ⟨((x.f25 : ℕ) : ZMod M96), ((x.f26 : ℕ) : ZMod M96)⟩⟩)), (((x.f27 : ℕ) : ZMod M96), (⟨((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f30 : ℕ) : ZMod M96), ((x.f31 : ℕ) : ZMod M96)⟩, ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96)⟩, ⟨((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩⟩))))

def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) : ℕ :=
  let r := j % 3; bindZ (if r = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if r = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)) fun v3 => bindZ (if r = 0 then y3 else if r = 1 then y5 else y7) fun ar => bindZ (if r = 0 then y4 else if r = 1 then y6 else y8) fun br => if j < 3 then sb (96 * nodes) (Nat.add (v3) (Nat.mul 6 (ar))) (Nat.mul 3 (br)) else if j < 6 then Nat.add (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 6 (br)) else sb (96 * nodes) (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 3 (br))

def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 9; let j1 := c / 9 % 2; let j2 := c / 18
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f18) (E2_invOut j2 x.f9 x.f27))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f19) (E2_invOut j2 x.f10 x.f28))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f20) (E2_invOut j2 x.f11 x.f29))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f21) (E2_invOut j2 x.f12 x.f30))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f22) (E2_invOut j2 x.f13 x.f31))) fun y4 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f5 x.f23) (E2_invOut j2 x.f14 x.f32))) fun y5 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f6 x.f24) (E2_invOut j2 x.f15 x.f33))) fun y6 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f7 x.f25) (E2_invOut j2 x.f16 x.f34))) fun y7 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f8 x.f26) (E2_invOut j2 x.f17 x.f35))) fun y8 =>
  invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 j0

set_option maxHeartbeats 4000000 in
theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) (hj : j < 9) :
    ((invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) : ZMod M96) = (stage9 (ZMod M96)).inv ((y0 : ZMod M96), (⟨(y1 : ZMod M96), (y2 : ZMod M96)⟩, ⟨⟨(y3 : ZMod M96), (y4 : ZMod M96)⟩, ⟨(y5 : ZMod M96), (y6 : ZMod M96)⟩, ⟨(y7 : ZMod M96), (y8 : ZMod M96)⟩⟩)) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage9
  simp only [bindZ_eq, hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 36) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 9 < 9 := Nat.mod_lt c (by decide)
  have hj1 : c / 9 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 18 < 2 := by omega
  have hdiv2 : c / 9 / 2 = c / 18 := Nat.div_div_eq_div_mul c 9 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage9 (ZMod M96)).n = 9 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ _ (c % 9) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 18) <;> interval_cases (c / 9 % 2) <;> (refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp [sb_cast hM96])

def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
def P1 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33]
def N1 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35]
def P2 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34]
def N2 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35]
def P3 : List ℕ := [0,9,18,27]
def N3 : List ℕ := [6,15,24,33]
def P4 : List ℕ := [3,12,21,30]
def N4 : List ℕ := [6,15,24,33]
def P5 : List ℕ := [1,10,19,28]
def N5 : List ℕ := [7,16,25,34]
def P6 : List ℕ := [4,13,22,31]
def N6 : List ℕ := [7,16,25,34]
def P7 : List ℕ := [2,11,20,29]
def N7 : List ℕ := [8,17,26,35]
def P8 : List ℕ := [5,14,23,32]
def N8 : List ℕ := [8,17,26,35]
def P9 : List ℕ := [0,1,2,3,4,5,6,7,8,18,19,20,21,22,23,24,25,26]
def N9 : List ℕ := [9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35]
def P10 : List ℕ := [0,3,6,11,14,17,18,21,24,29,32,35]
def N10 : List ℕ := [2,5,8,9,12,15,20,23,26,27,30,33]
def P11 : List ℕ := [1,4,7,11,14,17,19,22,25,29,32,35]
def N11 : List ℕ := [2,5,8,10,13,16,20,23,26,28,31,34]
def P12 : List ℕ := [0,15,18,33]
def N12 : List ℕ := [6,9,24,27]
def P13 : List ℕ := [3,15,21,33]
def N13 : List ℕ := [6,12,24,30]
def P14 : List ℕ := [1,16,19,34]
def N14 : List ℕ := [7,10,25,28]
def P15 : List ℕ := [4,16,22,34]
def N15 : List ℕ := [7,13,25,31]
def P16 : List ℕ := [2,17,20,35]
def N16 : List ℕ := [8,11,26,29]
def P17 : List ℕ := [5,17,23,35]
def N17 : List ℕ := [8,14,26,32]
def P18 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
def N18 : List ℕ := [18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
def P19 : List ℕ := [0,3,6,9,12,15,20,23,26,29,32,35]
def N19 : List ℕ := [2,5,8,11,14,17,18,21,24,27,30,33]
def P20 : List ℕ := [1,4,7,10,13,16,20,23,26,29,32,35]
def N20 : List ℕ := [2,5,8,11,14,17,19,22,25,28,31,34]
def P21 : List ℕ := [0,9,24,33]
def N21 : List ℕ := [6,15,18,27]
def P22 : List ℕ := [3,12,24,33]
def N22 : List ℕ := [6,15,21,30]
def P23 : List ℕ := [1,10,25,34]
def N23 : List ℕ := [7,16,19,28]
def P24 : List ℕ := [4,13,25,34]
def N24 : List ℕ := [7,16,22,31]
def P25 : List ℕ := [2,11,26,35]
def N25 : List ℕ := [8,17,20,29]
def P26 : List ℕ := [5,14,26,35]
def N26 : List ℕ := [8,17,23,32]
def P27 : List ℕ := [0,1,2,3,4,5,6,7,8,27,28,29,30,31,32,33,34,35]
def N27 : List ℕ := [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
def P28 : List ℕ := [0,3,6,11,14,17,20,23,26,27,30,33]
def N28 : List ℕ := [2,5,8,9,12,15,18,21,24,29,32,35]
def P29 : List ℕ := [1,4,7,11,14,17,20,23,26,28,31,34]
def N29 : List ℕ := [2,5,8,10,13,16,19,22,25,29,32,35]
def P30 : List ℕ := [0,15,24,27]
def N30 : List ℕ := [6,9,18,33]
def P31 : List ℕ := [3,15,24,30]
def N31 : List ℕ := [6,12,21,33]
def P32 : List ℕ := [1,16,25,28]
def N32 : List ℕ := [7,10,19,34]
def P33 : List ℕ := [4,16,25,31]
def N33 : List ℕ := [7,13,22,34]
def P34 : List ℕ := [2,17,26,29]
def N34 : List ℕ := [8,11,20,35]
def P35 : List ℕ := [5,17,26,32]
def N35 : List ℕ := [8,14,23,35]
section Fwd
variable {S : Type} [CommRing S]
abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 36, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P0, List.sum_cons]; ring
theorem fl1 (u : ℕ → S) : (fw u).1.1.2.1.re = ∑ c ∈ range 36, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P1, N1, List.sum_cons]; ring
theorem fl2 (u : ℕ → S) : (fw u).1.1.2.1.im = ∑ c ∈ range 36, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P2, N2, List.sum_cons]; ring
theorem fl3 (u : ℕ → S) : (fw u).1.1.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P3, N3, List.sum_cons]; ring
theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P4, N4, List.sum_cons]; ring
theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P5, N5, List.sum_cons]; ring
theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P6, N6, List.sum_cons]; ring
theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P7, N7, List.sum_cons]; ring
theorem fl8 (u : ℕ → S) : (fw u).1.1.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P8, N8, List.sum_cons]; ring
theorem fl9 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 36, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P9, N9, List.sum_cons]; ring
theorem fl10 (u : ℕ → S) : (fw u).1.2.2.1.re = ∑ c ∈ range 36, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P10, N10, List.sum_cons]; ring
theorem fl11 (u : ℕ → S) : (fw u).1.2.2.1.im = ∑ c ∈ range 36, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P11, N11, List.sum_cons]; ring
theorem fl12 (u : ℕ → S) : (fw u).1.2.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P12, N12, List.sum_cons]; ring
theorem fl13 (u : ℕ → S) : (fw u).1.2.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P13, N13, List.sum_cons]; ring
theorem fl14 (u : ℕ → S) : (fw u).1.2.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P14, N14, List.sum_cons]; ring
theorem fl15 (u : ℕ → S) : (fw u).1.2.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P15, N15, List.sum_cons]; ring
theorem fl16 (u : ℕ → S) : (fw u).1.2.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P16, N16, List.sum_cons]; ring
theorem fl17 (u : ℕ → S) : (fw u).1.2.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P17, N17, List.sum_cons]; ring
theorem fl18 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 36, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P18, N18, List.sum_cons]; ring
theorem fl19 (u : ℕ → S) : (fw u).2.1.2.1.re = ∑ c ∈ range 36, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P19, N19, List.sum_cons]; ring
theorem fl20 (u : ℕ → S) : (fw u).2.1.2.1.im = ∑ c ∈ range 36, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P20, N20, List.sum_cons]; ring
theorem fl21 (u : ℕ → S) : (fw u).2.1.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P21, N21, List.sum_cons]; ring
theorem fl22 (u : ℕ → S) : (fw u).2.1.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P22, N22, List.sum_cons]; ring
theorem fl23 (u : ℕ → S) : (fw u).2.1.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P23, N23, List.sum_cons]; ring
theorem fl24 (u : ℕ → S) : (fw u).2.1.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P24, N24, List.sum_cons]; ring
theorem fl25 (u : ℕ → S) : (fw u).2.1.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P25, N25, List.sum_cons]; ring
theorem fl26 (u : ℕ → S) : (fw u).2.1.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P26, N26, List.sum_cons]; ring
theorem fl27 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 36, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P27, N27, List.sum_cons]; ring
theorem fl28 (u : ℕ → S) : (fw u).2.2.2.1.re = ∑ c ∈ range 36, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P28, N28, List.sum_cons]; ring
theorem fl29 (u : ℕ → S) : (fw u).2.2.2.1.im = ∑ c ∈ range 36, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P29, N29, List.sum_cons]; ring
theorem fl30 (u : ℕ → S) : (fw u).2.2.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P30, N30, List.sum_cons]; ring
theorem fl31 (u : ℕ → S) : (fw u).2.2.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P31, N31, List.sum_cons]; ring
theorem fl32 (u : ℕ → S) : (fw u).2.2.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P32, N32, List.sum_cons]; ring
theorem fl33 (u : ℕ → S) : (fw u).2.2.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P33, N33, List.sum_cons]; ring
theorem fl34 (u : ℕ → S) : (fw u).2.2.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P34, N34, List.sum_cons]; ring
theorem fl35 (u : ℕ → S) : (fw u).2.2.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P35, N35, List.sum_cons]; ring
end Fwd
def G : GroupSpec 57 :=
  mkGroupSpec 36 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 36, res c < 57 := G.res_lt
theorem dl_spec_all : ∀ r < 57, r.Coprime 57 → dl r < 36 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 9 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

def slotIdx : List ℕ := [0, 2, 10, 4, 17, 34, 30, 15, 26, 12, 14, 22, 16, 29, 11, 7, 27, 3, 23, 21, 13, 19, 6, 24, 28, 8, 32, 35, 33, 25, 31, 18, 1, 5, 20, 9]
abbrev E_57 (u : ℕ) := { x : ℕ // x = O08DBankF.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_57 0 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_57 2 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_57 10 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_57 4 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_57 17 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_57 34 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_57 30 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_57 15 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_57 26 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_57 12 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_57 14 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_57 22 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_57 16 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_57 29 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_57 11 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_57 7 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_57 27 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_57 3 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_57 23 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_57 21 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_57 13 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_57 19 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_57 6 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_57 24 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_57 28 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_57 8 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_57 32 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_57 35 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_57 33 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_57 25 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_57 31 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_57 18 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_57 1 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_57 5 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_57 20 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_57 9 := by refine ⟨?v, haveI _x : ?v = O08DBankF.expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 36 → rowExp c = O08DBankF.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | _ + 36, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 36) :
    rowExp c = packed 24 n1 (fun i => count 57 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 36 0 (fun j => decide (slotIdx.getD j 0 < O08DBankF.unitSlotsA.length ∧ O08DBankF.unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 6 36 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankF.expRowA_eq_packed (slotIdx.getD c 0) 57 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankF.slotVal_q57 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 36) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 57 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
theorem hre_M (M : ℕ) : ∀ c < 36, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk





def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 36 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

def get_Cyc9 (x : X6C ℕ) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1.1 | 3 => x.2.1.2 | 4 => x.2.2.1 | 5 => x.2.2.2 | _ => 0


def loLineW_q57 : ℕ := (Nat.add (Nat.add 0xed2b6678b3f83fd580003cabf1bec15e003fffffed49c47cc3e157b380003c2b39a094c9003fffffed67da240e8e81e780003bab919118f6003fffffed85aff069bc549880003b2cf7633d11003fffffeda3467d4059d06780003aaf7450d5bb003fffffedc09e3e6843221d80003a32e1b488ad003fffffedddb7afd97b33f7800039b763c4acb6003fffffedfa937351eb7db98000393cf80505bb003fffffee1731f5adf8e2ff80003969ece4e110003fffffee33dedfb701a7df800039c41d69c578003fffffee50c895e1bbe319800039499821d275003fffffee6d6d6d375aa35d800038d015a6e7af003fffffee89d58252b1295880003857922dedd2003fffffeea6015623365c56800037e00f2ef4b7003fffffeec1f168c59c91578000379482a3f267003fffffeeddb4def7dda6f98000386d52b420b3003fffffeef9f28d3bb82772800037f5ae0749e7003fffffef15ed682a76b3e58000377f09d1be71003fffffef31acfe0538ea63800037095c908a26003fffffef4d31b631adc69380003694a9bff47b003fffffef687c154c89387980003620ed774040003fffffef838c9633536339800035ae25bee327003fffffef9e63ac7200df508000353c507f536b003fffffefb901e564d45233800034cb6bb3806a003fffffefd367a52e0d44a88000345c2634dbbd003fffffefed9591b52d1d1980003564d492f884003ffffff008488d0721a76a800034f3a819e3ee003ffffff022c26a690b9d7a8000348368b7345d003ffffff03d0429738d986b800034bdcc16c19f003ffffff0575ba2583d5ef98000351c4ebed86a003ffffff071f0d21e54dd4e800034abca9f4f3a003ffffff08c46c174b63d178000343c303ec787003ffffff0a664e3a1c8a9e0800033cd8544cdc2003ffffff0c04bb112e4f4cb8000335fc04391f7003ffffff0d9fb9b1f3268de800032f2e6a62d83003ffffff0f375182af771e38000328fefec2fc3003ffffff10cbb19682f541880003392d9322793003ffffff12686dc47bcc4038000332567b3026b003ffffff14019aa050e47ec800032b94b396be9003ffffff159766583000e758000324dda3eb54c003ffffff1729d5ca2da5259800031e34fb50ade003ffffff18b8f0f43bd480080003179a43a6c48003ffffff1a44beba769815480003110d7cb970e003ffffff1bcd460d6918a29800030a8e880831d003ffffff1d528df3b3f3b9680003041d49e9497003ffffff1ed49d39f60632480002fdb685ef1ab003ffffff205379fa5c44b2380002f7639ad9f68003ffffff21cf2d10535019480002f1754694752003ffffff2347d3f4153bb8d800030237525129c003ffffff24c9094c98ccb2c80002fbd898b90fe003ffffff2646f643be7612780002f5873180a37003ffffff27c1ba70da2708180002ef431f2a371003ffffff29395ca26d2715980002faa7ef81fa8003ffffff2ab63e647b1f76d80002fa0ea5098b7003ffffff2c33aa874d418ab80002f3c1e6d9913003ffffff2dad8bc352bc83980002ed82557322b003ffffff2f244deb5c08e5380002e74ff0f228b003ffffff3097f67a08af3a780002e12abbfbf76003ffffff32088c73bd13b9880002db0f3967ebf003ffffff337615840d9448b80002d506dfad44c003ffffff34e09a3a56b95c380002cf081f851d8003ffffff36481edbf7b32eb80002c9160467a46003ffffff37acaa6e7822e9880002c33074511ff003ffffff390e43471497cb380002bd5754ad9dd003ffffff3a6cef7fdcf6a3e80002b78aa8eef11003ffffff3bc8b5687488fac80002b245ba2411e003ffffff3d21bd5c9fdd70a80002c349b7fc976003ffffff3e8382abbe13edb80002bd7140fc8eb003ffffff3fe23be5e0447ae80002b7a4ffd63a1003ffffff413e0ef7cc6905d80002b1e4f8786ab003ffffff429702050b93e2b80002ac2e4075215003ffffff43ed1a8bebb636980002a68930e1075003ffffff45406061cf4748580002a0ed5b07c3a003ffffff4690d7a3b11ee12800029b5d3be254f003ffffff47de867734e3af78000295d8d8b2abc003ffffff492973d4b7887e78000290601753494003ffffff4a71a479eefb425800028af38ae287e003ffffff4bb71ea8492b60a80002859157562b8003ffffff4cf9e7c3c5f003880002803aecbb799003ffffff4e3a05c17819eb2800027aefc480bc5003ffffff4f777e29f6e8c7d8000275afc5d0974003ffffff50b256920906b7e800027f751b197e8003ffffff51f1b14ecaf322180002824892b354d003ffffff53332a896ff740b800027cf9ec23050003ffffff5471a802bde102d8000277b6589f50c003ffffff55ad83b914b926680002727dfb51983003ffffff56e6c337aa90a97800026d4df9addcc003ffffff581d6b70df5671780002682df4a068c003ffffff59518383111138f8000263165794e11003ffffff5a830f3b1921fba800025e095a458c1003ffffff5bb2146d8213674800025907205374b003ffffff5cde987971b4cb880002540f588547c003ffffff5e08a0a8bd19b5c80002551e59a5653003ffffff5f32dd4de56be68800026132a4395c3003ffffff6063c724a282102800025c2a56f38c7003ffffff6191dcd921be1de80002572cc0e54a3003ffffff62bd73c82d4f60880002523992e40c8003ffffff63e69109e48e81e800024d50d280042003ffffff650d3a083eef1e5800024c2f521ce08003ffffff6633025ded21bbd800025a8a683c537003ffffff6760972cfdc46d2800025590ce68bad003ffffff688b60201d788b780002509e4c23c5d003ffffff69b3b0c1c57155e (Nat.shiftLeft 0x56f88bc3003fffffdde31a41c8b0ee3a80005e0b10dee651003fffffde12264bc605a1be80005d41a5bccf9c003fffffde40c7489b3eacf380005d2c4165f734003fffffde6f50a9d1f7eae580005d68b57b2aad003fffffde9e08b47f5e768980005dfbef731021003fffffdecd0fa7cb02e17280005d32d05a3502003fffffdefba945a949746880005c6c4a3731a0003fffffdf29df8e9c4bc7ee80005ba661e6ae07003fffffdf57b2f056f35b4680005ae33f1f3ad0003fffffdf8524b923425fcb80005a212c2cb792003fffffdfb23557683e9bb5800059bc29f5f0a7003fffffdfdf07535483d0d480005a27fd5f36d5003fffffe00c2749419149a780005aa6024fed97003fffffe0396e1a3ae5f3a680005a2cd96739cc003fffffe066900217f0f12c8000596c72ef3292003fffffe09346457c539880800058ada52bfe13003fffffe0bf9d21e94aea088000589fe01f6729003fffffe0ebe0d8c440d18c800058b987c6c742003fffffe118496b820336f4800057fc5b735cac003fffffe144479e997c5fb5800057409e0dd525003fffffe16fe7e7fa443ecd8000568680bf7d78003fffffe19b2b3c83a42bf98000573a0e0e38a3003fffffe1c6c19953f4ffcf8000569991ed01ca003fffffe1f213e5a51e9e6e800055e0e8ff16bb003fffffe21d04642d4b072d8000566cb2f63c95003fffffe2482f4bff2e0d7f800055f6cdefaa44003fffffe27335683b711ba48000553f9578d8cd003fffffe29dd532ad6d09db80005489de2a8012003fffffe2c81a36b18a5203800053de4be7f64f003fffffe2f207763804f9bd800054a782b600c6003fffffe31c5d9e0d84029b800053f32132e924003fffffe346573953a069b68000534040456d04003fffffe36ff759566208be8000528edcb0f7c2003fffffe3993edc543b053f800051ec6d07dc77003fffffe3c2321c35f60c13800052b458e8b364003fffffe3eb8fb5c3aebc4d800052851b8bbe31003fffffe414c7079cb76947800052d83ad34305003fffffe43e3e1ddabdd8bc80005227d90db73f003fffffe467521f9eaedfa780005178eb694ec2003fffffe4900ea00865e040800050cb70acec26003fffffe4b87462fd5d4f348000501f13c4745c003fffffe4e0840e2d969af480004f74c7c6f538003fffffe5083e8ecfdfc34580004ecb956cf902003fffffe52fa46365ec892180004e23c620949b003fffffe556b651474f493380004e27dbb7e374003fffffe57dbf71fab0722880004e59a4b798d3003fffffe5a4f6a49ef6d6b980004e95ad3c1686003fffffe5cc3679fb6f9e3d80004e8e12b41424003fffffe5f387f25c3fa87680004de6eb8964aa003fffffe61a7b73347fbca680004d41285bae96003fffffe6411c12ce9a1c3380004c9cc2a69670003fffffe6676a7f0d33bfc380004bf9b9642964003fffffe68d676697f23a6b80004ca256b29309003fffffe6b3ae64358b6d6880004c36c6a350c4003fffffe6d9d2f0cbf5148a80004b94a6d36419003fffffe6ff9d4f653d3aae80004af3de7ffc57003fffffe7251749c0b1e1ba80004baa2d8d31d7003fffffe74ae3633268801480004b34c70c9da0003fffffe77085b6ea39a6e080004a94dcaf948f003fffffe795d03038a1acea800049f6450df3d6003fffffe7bacb5d9704883980004958fb725d8f003fffffe7df77e69a5664ce800048bd00cdae7f003fffffe803d671b400443b800048224eca5776003fffffe827e7a34d21223e80004788e45f9533003fffffe84bac1f9ca575be800046f0befb2fc5003fffffe86f248122b08ae780004659dbd39e2d003fffffe892517a0ab5b506800045c43a2bf726003fffffe8b533ab2d807ef78000452fd586c171003fffffe8d7cb9f3e7994f18000449ca96631fb003fffffe8fa19fe979166208000440a51e4afd4003fffffe91c1f4cb3c36e1580004379f7cc0249003fffffe93ddc699a99a7a780004451ad44397f003fffffe95fff1dccd47a39800043d88e6f6e4d003fffffe981f0641cf0f2e1800043484a58b891003fffffe9a3949422b898a6800042b9399958b6003fffffe9c4f132fcdb44ba800042a5ba4a296b003fffffe9e63afb2baaacc98000431c72fe8607003fffffea07d21d0352f3028000428dcdc9266e003fffffea29190e162366fa8000436d2687b3f4003fffffea4aca826efe1bef800042efa04c408b003fffffea6c46458307c7c8800042616bcb2d11003fffffea8d76fd622ac46e800041d46284187f003fffffeaae61421882750480004162ee28702f003fffffeacf0d7ee1066d3c8000423b809c0725003fffffeaf030cb5d3581ab800041aed93678e7003fffffeb1108424440cc3f800041fad2a23908003fffffeb31fc57d6b69ea380004214dc648dbe003fffffeb530f89155c7f5e800041883471b947003fffffeb73d3c9f3d3cdc6800040fd769eebf4003fffffeb9452a6f9359e20800040737f2d901b003fffffebb48c71f0fe4afa8000407f8e8ad2f6003fffffebd4c351e8769e5c800040de6dba653c003fffffebf53b362904181b800040550fdfc533003fffffec1565da2cc6638f80003fcc89bbb968003fffffec354c2b26a4daed80003f452605377c003fffffec54eec9b7f8829580003ebe83a17aad003fffffec744e30c9772e0180003e39b70fff11003fffffec936b2b7c37257080003db5a711367c003fffffecb246096865464580003d32ae5b5768003fffffecd0df6add972a2480003cb0c8a94b99003fffffecef37d9e62dfaa980003c2ff5a981b0003fffffed0d4fdf66093c6280003c3dd60061db003fffff 16384)) (Nat.shiftLeft 0x80007d8295feec0b003fffffca79c69c8b3e1b3780007dcfdafa1e32003fffffcab8a65a227633c480007d1a894d2eb9003fffffcaf742a04b183ca180007c4dc8834e6f003fffffcb355d1bcce262b180007c91ccea47a8003fffffcb73b24f4c2dd3a680007bca799dc4ed003fffffcbb18a9f6b8bcd5080007c0b54239ef9003fffffcbef9d181b90c78480007c4f87a4a8da003fffffcc2db73680a477cb80007b850c84f0c0003fffffcc6b863920becd3080007bb84e93164a003fffffcca953708387266f80007b003903b234003fffffcce6e217bdd526ca80007b16928474c3003fffffcd245c8edf5f8cb480007a7faa16ea67003fffffcd61acf059cf1fe8800079773882f0ca003fffffcd9e68805318166a800079d8f7d7bd96003fffffcddb4b17309eed22800078facb351146003fffffce17d1439ca5d64d8000791dd7fb6249003fffffce544fdc779e4cb2800078f13d75601f003fffffce90c8b0c6612827800079e89d51b92d003fffffcecdbb9717a0af8980007998666dc9a2003fffffcf0a985c0bb0d5f8800078931beb0904003fffffcf46e21af07945948000778f252989d8003fffffcf82a99c3cce542d800077cdab2296d9003fffffcfbe8222931282b68000771bef27f888003fffffcffa1dd58bc717b5800076e2bc17f289003fffffd0357eb1447b046b800076ab8f98820f003fffffd070e4be113cd2f8800075abe5940e23003fffffd0abbaa0d7cd378c800074ae6114f1c5003fffffd0e611dfa800e23c800073b31eafb32f003fffffd11feb642f6ba25c800072b9b0d74eba003fffffd1594833b7500db980007346ca5d04a3003fffffd192e7a0c8c048a0800072e277d5e4fb003fffffd1cc4bb645713248800073c24f8f1593003fffffd2062c2ef214736680007388a36f1aa5003fffffd2400051572a0391800073e99fea6681003fffffd279e9ee8908666880007326040210cd003fffffd2b38769511ad1868000722e5688a538003fffffd2ec9e95e21c7ffa80007137f15a539f003fffffd3253aba09f1819c800070452c93f226003fffffd35d5d8c24da89ef80006f53a7605e88003fffffd39507602de86da380006fc75dbe1c15003fffffd3cce1851a140c5c80006f025ab03f06003fffffd4046b767271db0580006e13a1468fdd003fffffd43b75488764e42380006d26e84c16a5003fffffd47208be8472e78980006ced7d2e64bf003fffffd4a8706d0922b98880006db5b991450d003fffffd4df4a84318142eb80006d8216da4f2c003fffffd5161a86f341afd280006daeeaf57c66003fffffd54ce27edabfa2a880006d38df5ffc67003fffffd5838d8d5375651b80006c4e4943333b003fffffd5b9b4b58079d11a80006ccc38e3a8cd003fffffd5f011a54139037c80006d84a8f99c37003fffffd626d69f7e0581db80006cab0391e64d003fffffd65d30479cb7da2980006bd9b550fd3f003fffffd6931827f26c879b80006c673463fbbc003fffffd6c95184fd7d5a8f80006b7ea8318248003fffffd6ff1128b03ff5a280006ac262fe294d003fffffd7346a19c6d0ef0680006b3f82c9ac82003fffffd76a12c325ff0dd180006a598a1cb53d003fffffd79f3fd6f2b9d7a9800069963fafd726003fffffd7d4042f08b23eed80006a1f03bad876003fffffd8091b301d67e7a28000693b828bc497003fffffd83db945566e288c8000685aa3570856003fffffd871e6c4819da6a78000677b0d77e0a8003fffffd8a5a447968804148000669d15199afb003fffffd8d8f2de8f0a2ef18000671f234ad81c003fffffd90c785c3acb0cbb800067b301a45da5003fffffd9404d8464ee312f8000671cc1fb77b3003fffffd973e8278b05c7618000663f596b7abb003fffffd9a7080130ab85558000664225453fbc003fffffd9da1af32e089fea80006614c6e2b02f003fffffda0d334450135664800065c1df33c3e1003fffffda40065dfbf6ae0780006641b39a52b7003fffffda7327ba68e5d20d8000669a183ef361003fffffdaa681e733b0a2e1800065bf1b565bd4003fffffdad9618e048a68f18000665bc7e1d7de003fffffdb0c89c115bfadd780006594bda87b38003fffffdb3f589e13b5de78800064bad91daad8003fffffdb71b63ff86a4eef800063e409ae3551003fffffdba3a8659c75e3728000630e653ead2b003fffffdbd52fac82b20fa08000623a0228602e003fffffdc064cd88a59f1448000616865b01151003fffffdc37012401f59163800061edceb2c229003fffffdc67ed1fb9522f308000614f5ded2490003fffffdc989eddd5a2c1238000607fe7d4b844003fffffdcc8defd53c0141180005fb18f9a4892003fffffdcf8b7ccc98ab28d80005ee4ecc49634003fffffdd282a3eb8de716e80005e19fd742faf003fffffdd5737521000c1f080005d5020e93802003fffffdd85df961b93c49e80005d1aa3890b87003fffffddb4604b1ee2a26480005d67 32768))
def hiLineW_q57 : ℕ := (Nat.add (Nat.add 0xed2edb40ee1fd5d480003ca54941cf79003fffffed4d531b623374d480003c2495146aa4003fffffed6b65b22d4cc53480003ba4f102b5b7003fffffed8938773af9d39c80003b265ac74baf003fffffeda6cbf08be410b980003aa8cd9c8418003fffffedc420a4e4f5ad6380003a2c510d7990003fffffede13717235b9e2e800039b0d72ad158003fffffedfe0fccc001a0f4800039365dfce419003fffffee1aab476195cac6800039635f12a137003fffffee3735d036a493a6800039bda5c702ea003fffffee543bb5e2a737f0800039432490d462003fffffee70dd905a5af020800038c9a665e449003fffffee8d42ac0be70fb7800038512ad14571003fffffeea96b886538090f800037d9ac178aa6003fffffeec558a4ce5bc9228000378e6c49698e003fffffeee10fc2b363404680003866f916a251003fffffeefd53af3fb122b4800037ef5c780690003fffffef194ba48381ff7180003778b8e09722003fffffef35084762c261b78000370313a2b77a003fffffef508a170caddf8b8000368e65369b86003fffffef6bd18eebe144c18000361aad531f81003fffffef86df2a4221b792800035a7e9f45084003fffffefa1b36358326cee80003536191b7447003fffffefbc4eb373475308800034c538dc441f003fffffefd6b192dc22cc8f80003455639bd9b1003fffffeff0dc86f688d6298000355eaf54a4de003ffffff00b8c8df3016b92800034ed8746e6c2003ffffff02603946c3fb1b38000347d5021d632003ffffff040427ec0cf1809800034b7aafdbc49003ffffff05a76500143490c8000351643eb9a89003ffffff0752950f5458d8a800034a5c09d1789003ffffff08f7c73637b2e09800034362e989bb8003ffffff0a997cc3f244ec7800033c7847dc885003ffffff0c37bcf822511fb80003359c7c093a0003ffffff0dd28f3d91b1929800032ecef1070af003ffffff0f69fab544a28688000328a530834d6003ffffff10fe12ed55402638000338cef87b1c6003ffffff129abb7de08e18b8000331fcb6eadbe003ffffff1433bde4f3a0ae9800032b36ae3cf0f003ffffff15c95ca6782728a800032480266ba8f003ffffff175ba0a62883c55800031dd78ea7bb5003ffffff18ea9051513943f80003173d229866f003ffffff1a7632be3ea5e618000310b0a7506db003ffffff1bfe8ee51776a0b800030a31ffea8aa003ffffff1d83abbf1c3e1548000303c10f2176c003ffffff1f0590096c6b45a80002fd5ea0eb83d003ffffff20844313b45886880002f707bf55c6c003ffffff21ffca325fa3f6780002f11ea25fe71003ffffff2378351f4eb1f9c8000301dc96d658f003ffffff24f94e32a75975080002fb7def66f6f003ffffff267710ddfd9db2380002f52cd85a31e003ffffff27f1aaf567deda280002eee91568cdc003ffffff2969233232200bd80002fa4dbb431fb003ffffff2ae4628718bc00e80002f9b58260baa003ffffff2c631a7c851b7bf80002f368d787bfe003ffffff2ddcd28c26fffd380002ed299435edf003ffffff2f536b010565fe380002e6f77f7aa7d003ffffff30c6ea54fc688a380002e0d25fa04e1003ffffff323757206b5d42480002dabb5f56bdb003ffffff33a4b86286d4bbb80002d4af23e1587003ffffff350f12fbe36d29d80002ceb0b479478003ffffff36766eda791cddb80002c8beeaf8a19003ffffff37dad1be3295d5c80002c2d9ac886f1003ffffff393c4209b3edf3f80002bd00de949da003ffffff3a9ac5d82db6f1680002b73449dafd0003ffffff3bf663552a0b35580002b1f3cb5390f003ffffff3d4f2b1e219b7db80002c2f446656dc003ffffff3eb0dd11bdcfd5d80002bd1be6b686c003ffffff400f6e6e66212ef80002b74ff8719ac003ffffff416b19cc6fa3acd80002b19043fe769003ffffff42c3e53a08666cb80002abdd87947c7003ffffff4419d75085b52d280002a6352257a1e003ffffff456cf4b40f962b780002a09965a9ab6003ffffff46bd449d88cd416800029b099a69347003ffffff480acca8f9a8b938000295858b27697003ffffff495592972a0112180002900d1e94c10003ffffff4a9d9c4848b6ed4800028a9ff607fd3003ffffff4be2ef72c31bcff80002853e921316d003ffffff4d2591dec1e2e6a800027fe87c5f035003ffffff4e6589396057078800027a9da9139b5003ffffff4fa2db235da0e3b80002755e0106ce0003ffffff50dd8d243ab42df800027f22f0732fd003ffffff521abbc4a8e7d328000281f78816ba2003ffffff535e117a41c98fb800027ca8fc18495003ffffff549c690b9091044800027765beb605a003ffffff55d81ef7565f5e980002722d7ce47e5003ffffff571138bc2c353b7800026d011a5f317003ffffff5847bc4827ccf328000267de2379210003ffffff597badf47912e938000262c6a2dbdf4003ffffff5aad1438e309815800025db9fcb08b2003ffffff5bdbf423c8ef8098000258b7df3cbb6003ffffff5d0852f9f41aec78000253c07055085003ffffff5e3236124a7cc1f8000254cf26fa388003ffffff5f5aa3e641739768000260e47ab3677003ffffff608d0fac9d748d0800025bdc840ddc2003ffffff61bb00d3e30fd038000256df0bb9209003ffffff62e6733959d31e98000251ec3622fc8003ffffff640f6c2d4489101800024d03cfec66f003ffffff6535f0e836ddf0b800024be1fd22fb2003ffffff665a7f783c19f59800025a3de8a3b7c003ffffff678902bb4f7053c800025544a792b19003ffffff68b3a7e7d67db8a800025161feb1753003ffffff69dbd99b2c17a0b (Nat.shiftLeft 0xba9d07f5003fffffdde81b4bdacbd69b80005e01db0fd7d5003fffffde1726da0b1ed30b80005d3920d76e57003fffffde45c3ea06dfc97b80005d230e992eed003fffffde7430ce44defbce80005d6035f9ac3a003fffffdea2f6d74c6dcaa780005df2d9a9bc5e003fffffded1ff65293356f880005d2a685ec036003fffffdf009518bf9dbb8f80005c633e0ecccd003fffffdf2ec71d94f3341e80005b9e2a8484b0003fffffdf5c96b00aea228080005ada404b444b003fffffdf8a042dd45d707280005a1832532370003fffffdfb710c261c938fc800059b32d90a11f003fffffdfe3d06e37f2b54a80005a1f1610db2c003fffffe010fa7d17dfbff680005a9dba45a1dd003fffffe03e32cea11db2a880005a2404acd2e8003fffffe06b5af984831ddf80005963a34aeaaa003fffffe0980d43aa697e3d800058a4daa9e268003fffffe0c460287d4b3c09800058970d3af263003fffffe0f0870c23d89cae800058b0cc826f59003fffffe11d04555619fea0800057f38d02362c003fffffe148fe964e6cf33580005737ed6221ab003fffffe1749b02f9072e348000567dd55cb345003fffffe19fda62a55ece4f80005731610a3d4c003fffffe1cb69496544ac6c80005690f61959a4003fffffe1f6bb0ac6bc5be3800055d8565bd94a003fffffe221a7a998e85eb880005664d30d96d5003fffffe24cc3eaf3abcfc2800055ee4b03a65e003fffffe277d0c0e1c9c88c8000553714661230003fffffe2a26cbd6b2a124d80005481666e01f5003fffffe2ccade1fe93bbe1800053d68817b0f6003fffffe2f69629921a7ffb8000549f173fb93e003fffffe320e96f8fd4f685800053eabf21be42003fffffe34adf3f3d96da6d80005337e3e22b54003fffffe3747ba05d72a253800052868265503b003fffffe39dbf4fd0831e6b800051e4ba9aa575003fffffe3c6ad0ceee832c9800052ac12c144e0003fffffe3f0086c364cc9da8000527cccf4f501003fffffe41925950c11bc2f800052d00518f531003fffffe442af2f213e5b1f8000521fa57cb1fe003fffffe46bbf6eaed80f8b80005170bdc6560f003fffffe494783a5f3ac206800050c349044ded003fffffe4bcda49de64bf718000501764359684003fffffe4e4e668d4ef1d7680004f6cac2ccfb2003fffffe50c9d154ffde38a80004ec37c23608a003fffffe533ff3c9e49372580004e1bb6bae489003fffffe55b0d7f6caab5e580004e1fc8aec9ff003fffffe581f7f606c118f480004e51a2c982e4003fffffe5a94658839a080380004e8da8825b17003fffffe5d067bac5d2e2cd80004e8621f9486b003fffffe5f7d029608644a880004ddf00f5577f003fffffe61ec010147243a080004d39406427f9003fffffe6455d15aba144e680004c94e1052590003fffffe66ba7eb9fb7cde380004bf1de0ea591003fffffe691a13e56a4c4c380004c9a76c29043003fffffe6b7db21b4418e8780004c2ef92c014e003fffffe6de05744cf09e5c80004b8cdfcdc9cb003fffffe703cc47db1a3dd380004aec1ded2e35003fffffe72942b8b88297f780004ba26c5b3324003fffffe74f03ee0eddae7580004b2d18517af9003fffffe774a9e83589646680004a8d30c9854c003fffffe799f0e1937dce57800049ee9bfe0968003fffffe7bee890a7db1cc78000495158fd8885003fffffe7e3919d70495442800048b5615ed999003fffffe807ecad97c1c9058000481ab5f8b194003fffffe82bfa673dbb7ca280004781524e7214003fffffe84fbb6e473c2ea5800046e933a02a57003fffffe87330652c1544d980004652574693b8003fffffe89659ec3826d07d800045bcb8c0e700003fffffe8b938a33558ee9f80004528573eac1d003fffffe8dbcd299b7b5c94800044953205f16e003fffffe8fe181ca29795588000440369b107ec003fffffe9201a2a9602a434800043728a915a26003fffffe941d3b5fe1a0bd08000444a3c81e7d0003fffffe963eea351726ac0800043d1303b6c0a003fffffe985e0b5842bcb9380004340f3291a2b003fffffe9a78186f0f4e4be800042b1e5cda86b003fffffe9c8dad0f2cbab628000429e630aadd1003fffffe9ea07d79d8430f5800043152e530c8c003fffffea0bb4ccdef853608000428690324166003fffffea2cf86b742f1e4880004365d51a695c003fffffea4ea34736c9ffec800042e871f81355003fffffea701ed0cc0bfe068000425a4105ca0f003fffffea914c472d2552a3800041cd3ee3b5e6003fffffeab2333bbf3c919e8000415c2a2e1a11003fffffead2d78604abf8aa8000423468c5efb9003fffffeaf3fc06a0e8edd9800041a7c4e84dd3003fffffeb14d03e8e91020b800041f3bcae10c2003fffffeb35a3bff0efe1498000420ddb5f1fef003fffffeb56d0dc93f4516e80004181bc223c45003fffffeb77920e7b55cf30800040f6808286df003fffffeb980d9069702b108000406c8cc2b6d6003fffffebb84429595eb0288000407895e06224003fffffebd85b78b043baaa800040d7edf42ee1003fffffebf8ec7ae9f3be548000404e30ea2b10003fffffec1913d8c7c9f57480003fc5b23524c2003fffffec38f703368fff8b80003f3e524e3452003fffffec58967d0621402f80003eb832168928003fffffec77f2e5e7f8094680003e32eaeeb1ae003fffffec970c9a16351efb80003daedece21f2003fffffecb5e4590dd33ba280003d2be9eb4d24003fffffecd47a9ce913d82080003caa0bddaa7b003fffffecf2cff117125d6d80003c29407719a0003fffffed10e4ddfb55103f80003c371ad3f1c1003fffff 16384)) (Nat.shiftLeft 0x80007d77814f262c003fffffca807fea059191d080007dc3cbe55fa9003fffffcabf499b7e403e4380007d0e8eb9c522003fffffcafde92c56f5c43880007c41c907813e003fffffcb3bf89b1c5d5d4380007c85e5da4794003fffffcb7a4e3e715cc27180007bbe8dcd4845003fffffcbb81ae2c17967ac80007bff7d199b35003fffffcbf62e774b4e707980007c43ac6c8822003fffffcc343d489b3298c780007b7945da0629003fffffcc720d184f6e4e7380007bada97355b1003fffffccafcda9d034840680007af5e80f5614003fffffcced5ee4cb458adb80007b0c51dd1852003fffffcd2ac92a0021d59280007a74087bc469003fffffcd681ee80f43328f8000796b6ecc2951003fffffcda4d55e7020d6c5800079cd5715ef1f003fffffcde1af0734f35055800078f05981da72003fffffce1e343a69ba753e80007913b27f1e2e003fffffce5aa393cde9f037800078e5b759604d003fffffce97158d4eff369e800079dd260805be003fffffced3fd96186e39638000798e5208f5af003fffffcf10e6a16c79148c80007887c033031c003fffffcf4d2afd9bb5f81080007783ce0a0491003fffffcf88ed968f3c5163800077c399adb41b003fffffcfc4b97d1dd6ead580007710aa3f9a84003fffffd00057a1eb7af7a1800076d87eb25fe2003fffffd03ba1821c1a18f0800076a0596ef0f5003fffffd07714786d0b395e800075a0b81771e0003fffffd0b1e5823cf52308800074a338ab559f003fffffd0ec37cbd0674f7b800073a7c76e4e7b003fffffd1260c62e1b726b9800072ae92d2a00b003fffffd15f6456a61753648000733b86a525bc003fffffd198fd131db7d4f9800072d762261f3e003fffffd1d24e1c1162378e800073b84116adfd003fffffd20c26a44cda2f488000737dad58557a003fffffd2460866618bb8c4800073dfe8393084003fffffd27fe7c0d642ce218000731b2189fc5d003fffffd2b985ace8b7b0d780007223798e7f65003fffffd2f2981098d270da8000712e4471d2f5003fffffd32b2fd7f702e2088000703a5b056251003fffffd3634d7985c19f0480006f48dba28670003fffffd39af28a1a52891680006fbdc8e4ce7f003fffffd3d2c2ff300060c980006ef79faab9ef003fffffd40a4ceb26d5f6bd80006e08efeb638d003fffffd441520363e1ae8f80006d1c3cee58c3003fffffd477e0c0cc1a0b9c80006ce2ca02e781003fffffd4ae2f343827c3bf80006dabc8fefd08003fffffd4e504d1e2de297c80006d7787d68226003fffffd51be403f7541e8480006da4598b303a003fffffd552984f311a538080006d2e61c07890003fffffd5894d8385af5ca380006c43d1f5de47003fffffd5bf700854c1750880006cc1bcdb4c41003fffffd5f5c4078ce668ee80006d7a15a5c2ca003fffffd62c8602a642651a80006ca1878ce464003fffffd662ddb2782bc49480006bd032463e5d003fffffd698be74b8364c8580006c5dc3e91813003fffffd6cef57bd785474c80006b7540494880003fffffd704b09248b184cb80006ab8f139aac1003fffffd73a003f6802c7a280006b36271ff2a9003fffffd76fa8df56d36ba080006a502fbf6acb003fffffd7a4d16d0188a7c28000698cdf37b6f7003fffffd7d98d52aa6ed5ae80006a15e9d94877003fffffd80ea39af88cfc4e80006932770a66dd003fffffd8433d4278e280718000685093d43a1b003fffffd87765f73281658480006770d5f4f454003fffffd8ab1efbc1f00d9c8000669313b42522003fffffd8de69165d0cbe9b800067151ddaa041003fffffd911e3ff6ee66b97800067a907dec548003fffffd945b1b42f26513380006712dc1d8fb0003fffffd97950a695aa12f3800066363f96645e003fffffd9ac6c553d149ee180006639449e2068003fffffd9df653b952de85b8000660af463877e003fffffda128e6ad6794384800065b8096d37de003fffffda454ab79c8bcb3980006637e5a0e15d003fffffda786e7d7945929d8000669125f27a54003fffffdaabcfc2245f6e2f800065b56cb28546003fffffdadeaae894d95b1f80006651f7c738d0003fffffdb11cc3b7e6542b28000658b1f43ae77003fffffdb44991bc25cddc3800064b22c93f5cd003fffffdb76f2bd7c3d7c2a800063da7a9cd9e7003fffffdba8e0613936b34880006304d68242e4003fffffdbda6355dd11daf68000623135705fff003fffffdc0b7c789411a0d88000615ee69888e1003fffffdc3c2c56f52c8fc3800061e44c4b0f04003fffffdc6d0cf3858eae6680006146d05eadf8003fffffdc9dc19ba60d6065800060767df1578b003fffffdccdfd3e5a3f935680005fa82a152687003fffffdcfdd1d79249c07880005edb8f4d4880003fffffdd2d402247d40bf080005e10a8168ad0003fffffdd5c48f8495c707a80005d47b4b5927e003fffffdd8aed534100bde180005d114cbed8ae003fffffddb953d203835a4e80005d5e 32768))
def lastLoV_q57 : ℕ := 77371248585368504311282206
def lastHiV_q57 : ℕ := 77371248587427710923041944

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 27 7 36 regW39 lastLoV_q57 lastHiV_q57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 27 7 36 regW39 loLineW_q57 hiLineW_q57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 27 7 36 regW39 loLineW_q57 hiLineW_q57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 27 7 36 regW39 loLineW_q57 hiLineW_q57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 27 7 36 regW39 loLineW_q57 hiLineW_q57 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 27 7 36 regW39 loLineW_q57 hiLineW_q57 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q57 : LinSpec 57 27 7 loLineW_q57 hiLineW_q57 lastLoV_q57 lastHiV_q57 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 57) (qMulV := 1) (cMulV := 1) (E := 27) (E0 := 7) (phi := 36)
    (regW := regW39) (loLineW := loLineW_q57) (hiLineW := hiLineW_q57) (lastLoV := lastLoV_q57) (lastHiV := lastHiV_q57)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q57
end
end O08DMod57
