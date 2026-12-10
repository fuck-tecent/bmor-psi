import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankB
namespace O08DMod95
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
deriving instance DecidableEq for LevelWin
deriving instance DecidableEq for LeafWinB
deriving instance DecidableEq for LeafWin
namespace Q95
def mkGroupSpecWide {q : ℕ} (sz : ℕ) (res dl : ℕ → ℕ) (gop cdiv : ℕ → ℕ → ℕ)
    (hq : 0 < q) (hsz128 : sz ≤ 128) (hq128 : q ≤ 128)
    (h1 : allRange 7 sz 0 (fun c => decide (res c < q)) = true)
    (h2 : allRange 7 sz 0 (fun c => decide ((res c).Coprime q)) = true)
    (h3 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => !decide (res a = res b) || decide (a = b))) = true)
    (h4 : allRange 7 q 0 (fun r => !decide (r.Coprime q) || (decide (dl r < sz) && decide (res (dl r) = r))) = true)
    (h5 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (gop a b < sz))) = true)
    (h6 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (res (gop a b) = (res a * res b) % q))) = true)
    (h7 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (cdiv a b < sz))) = true)
    (h8 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (cdiv (gop a b) a = b) && decide (gop a (cdiv b a) = b))) = true) :
    GroupSpec q where
  size := sz; res := res; dl := dl; gop := gop; cdiv := cdiv; hq := hq
  res_lt := fun c hc => by simpa using (allRange_eq 7 sz 0 _ hsz128).mp h1 c hc
  res_cop := fun c hc => by simpa using (allRange_eq 7 sz 0 _ hsz128).mp h2 c hc
  res_inj := fun a ha b hb heq => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h3 a ha; rw [Nat.zero_add] at ha1
    have hb1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb; simp [heq] at hb1; exact hb1
  dl_spec := fun r hr hc => by
    have hr1 := (allRange_eq 7 q 0 _ hq128).mp h4 r hr; simp [hc] at hr1; exact hr1
  gop_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h5 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  res_gop := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h6 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  cdiv_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h7 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  gop_eq_iff := fun a ha b hb c hc => by
    constructor
    · intro h
      have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hb1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hb1
      rw [← h, hb1.1]
    · intro h
      have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hc1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 c hc
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hc1
      rw [h, hc1.2]


def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 95
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 2 48 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 3 32 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 7 68 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 11 26 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 13 22 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 17 28 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 95 23 62 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev scan_ok : fastScanW 32 14 95 43890 [2, 3, 7, 11] 120 167400 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 95) (t : ℝ) :
    O08DDensity.points 95 (1 * O08DLogShort.wheel) a t = O08DDensity.points 95 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 95)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 95 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (95 : ℕ).totient)) (31 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 95 95 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 95 190 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 48) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 95 570 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 95 3990 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 95 43890 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 95 43890 ((120 : ℝ) / 43890) ((167400 : ℝ) / 43890) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 43890)
    (by decide : (13 : ℕ).Coprime 95) (by decide +kernel : O08DDensity.Invertible 95 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 570570)
    (by decide : (17 : ℕ).Coprime 95) (by decide +kernel : O08DDensity.Invertible 95 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 95) (by decide +kernel : O08DDensity.Invertible 95 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (95 : ℕ).totient = 72 := by decide
  have hrho : ((120 : ℝ) / 43890) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (95 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((167400 : ℝ) / 43890)))) ≤ (31 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 95).all fun a => !decide (a.Coprime 95) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 72) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 7 * (O08DLogShort.wheel * 72))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 95 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (95 : ℕ).totient)) (7 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 95 95 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 95 190 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 48) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 95 570 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 95 3990 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 95 43890 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 95 570570 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 95 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 17) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 95 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 95 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 72)) (E0 := 7) (by decide) hrw ep_ok
  have hphi : (95 : ℕ).totient = 72 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 6, 36, 26, 61, 81, 11, 66, 16, 18, 13, 78, 88, 53, 33, 8, 48, 3, 39, 44, 74, 64, 4, 24, 49, 9, 54, 37, 32, 2, 12, 72, 52, 27, 67, 22, 56, 51, 21, 31, 91, 71, 46, 86, 41, 58, 63, 93, 83, 23, 43, 68, 28, 73, 94, 89, 59, 69, 34, 14, 84, 29, 79, 77, 82, 17, 7, 42, 62, 87, 47, 92]
def dlList : List ℕ := [0, 0, 29, 17, 22, 0, 1, 66, 15, 25, 0, 6, 30, 10, 59, 0, 8, 65, 9, 0, 0, 38, 35, 49, 23, 0, 3, 33, 52, 61, 0, 39, 28, 14, 58, 0, 2, 27, 0, 18, 0, 44, 67, 50, 19, 0, 42, 70, 16, 24, 0, 37, 32, 13, 26, 0, 36, 0, 45, 56, 0, 4, 68, 46, 21, 0, 7, 34, 51, 57, 0, 41, 31, 53, 20, 0, 0, 63, 11, 62, 0, 5, 64, 48, 60, 0, 43, 69, 12, 55, 0, 40, 71, 47, 54]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 9 + b % 9) % 9) + 9 * (((a / 9) % 4 + (b / 9) % 4) % 4) + 36 * ((a / 36 + b / 36) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 9 (cdivP 4 (cdivP 2 ((fun _ _ => 0))))
abbrev Out (S : Type) [CommRing S] := T2 (T4 (T9 (S)))
def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage9 _) (comp (stage4 _) (comp (stage2 _) (unitTf (Out S))))
def sgn (a0 a1 a2 c : ℕ) : ℤ := e9 a0 (c % 9) * e4 a1 ((c / 9) % 4) * e2 a2 (c / 36)
theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 9) (h1 : a1 < 4) (h2 : a2 < 2) (hc : c < 72) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e9 a0 (c % 9)| ≤ 1 := e9_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e4 a1 ((c / 9) % 4)| ≤ 1 := e4_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 36)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e9 a0 (c % 9)| * |e4 a1 ((c / 9) % 4)| ≤ 1 := by nlinarith [abs_nonneg (e9 a0 (c % 9))]
  nlinarith [abs_nonneg (e2 a2 (c / 36)), mul_nonneg (abs_nonneg (e9 a0 (c % 9))) (abs_nonneg (e4 a1 ((c / 9) % 4)))]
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
  f48 : ℕ
  f49 : ℕ
  f50 : ℕ
  f51 : ℕ
  f52 : ℕ
  f53 : ℕ
  f54 : ℕ
  f55 : ℕ
  f56 : ℕ
  f57 : ℕ
  f58 : ℕ
  f59 : ℕ
  f60 : ℕ
  f61 : ℕ
  f62 : ℕ
  f63 : ℕ
  f64 : ℕ
  f65 : ℕ
  f66 : ℕ
  f67 : ℕ
  f68 : ℕ
  f69 : ℕ
  f70 : ℕ
  f71 : ℕ

def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), (⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f3 : ℕ) : ZMod M96), ((x.f4 : ℕ) : ZMod M96)⟩, ⟨((x.f5 : ℕ) : ZMod M96), ((x.f6 : ℕ) : ZMod M96)⟩, ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩⟩)), ((((x.f9 : ℕ) : ZMod M96), (⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f12 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96)⟩, ⟨((x.f14 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩, ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩⟩)), ⟨(((x.f18 : ℕ) : ZMod M96), (⟨((x.f20 : ℕ) : ZMod M96), ((x.f21 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f24 : ℕ) : ZMod M96), ((x.f25 : ℕ) : ZMod M96)⟩, ⟨((x.f26 : ℕ) : ZMod M96), ((x.f27 : ℕ) : ZMod M96)⟩, ⟨((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩⟩)), (((x.f19 : ℕ) : ZMod M96), (⟨((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f30 : ℕ) : ZMod M96), ((x.f31 : ℕ) : ZMod M96)⟩, ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96)⟩, ⟨((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩⟩))⟩)), ((((x.f36 : ℕ) : ZMod M96), (⟨((x.f37 : ℕ) : ZMod M96), ((x.f38 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f39 : ℕ) : ZMod M96), ((x.f40 : ℕ) : ZMod M96)⟩, ⟨((x.f41 : ℕ) : ZMod M96), ((x.f42 : ℕ) : ZMod M96)⟩, ⟨((x.f43 : ℕ) : ZMod M96), ((x.f44 : ℕ) : ZMod M96)⟩⟩)), ((((x.f45 : ℕ) : ZMod M96), (⟨((x.f46 : ℕ) : ZMod M96), ((x.f47 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f48 : ℕ) : ZMod M96), ((x.f49 : ℕ) : ZMod M96)⟩, ⟨((x.f50 : ℕ) : ZMod M96), ((x.f51 : ℕ) : ZMod M96)⟩, ⟨((x.f52 : ℕ) : ZMod M96), ((x.f53 : ℕ) : ZMod M96)⟩⟩)), ⟨(((x.f54 : ℕ) : ZMod M96), (⟨((x.f56 : ℕ) : ZMod M96), ((x.f57 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f60 : ℕ) : ZMod M96), ((x.f61 : ℕ) : ZMod M96)⟩, ⟨((x.f62 : ℕ) : ZMod M96), ((x.f63 : ℕ) : ZMod M96)⟩, ⟨((x.f64 : ℕ) : ZMod M96), ((x.f65 : ℕ) : ZMod M96)⟩⟩)), (((x.f55 : ℕ) : ZMod M96), (⟨((x.f58 : ℕ) : ZMod M96), ((x.f59 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f66 : ℕ) : ZMod M96), ((x.f67 : ℕ) : ZMod M96)⟩, ⟨((x.f68 : ℕ) : ZMod M96), ((x.f69 : ℕ) : ZMod M96)⟩, ⟨((x.f70 : ℕ) : ZMod M96), ((x.f71 : ℕ) : ZMod M96)⟩⟩))⟩)))

def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) : ℕ :=
  let r := j % 3; bindZ (if r = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if r = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)) fun v3 => bindZ (if r = 0 then y3 else if r = 1 then y5 else y7) fun ar => bindZ (if r = 0 then y4 else if r = 1 then y6 else y8) fun br => if j < 3 then sb (96 * nodes) (Nat.add (v3) (Nat.mul 6 (ar))) (Nat.mul 3 (br)) else if j < 6 then Nat.add (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 6 (br)) else sb (96 * nodes) (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 3 (br))

def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 9; let j1 := c / 9 % 4; let j2 := c / 36
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f0 x.f36)) ((E2_invOut j2 x.f9 x.f45))) (Nat.mul 2 ((E2_invOut j2 x.f18 x.f54))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f0 x.f36)) ((E2_invOut j2 x.f9 x.f45))) (Nat.mul 2 ((E2_invOut j2 x.f19 x.f55))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f0 x.f36)) ((E2_invOut j2 x.f9 x.f45))) (Nat.mul 2 ((E2_invOut j2 x.f18 x.f54))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f0 x.f36)) ((E2_invOut j2 x.f9 x.f45))) (Nat.mul 2 ((E2_invOut j2 x.f19 x.f55)))) fun y0 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f1 x.f37)) ((E2_invOut j2 x.f10 x.f46))) (Nat.mul 2 ((E2_invOut j2 x.f20 x.f56))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f1 x.f37)) ((E2_invOut j2 x.f10 x.f46))) (Nat.mul 2 ((E2_invOut j2 x.f22 x.f58))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f1 x.f37)) ((E2_invOut j2 x.f10 x.f46))) (Nat.mul 2 ((E2_invOut j2 x.f20 x.f56))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f1 x.f37)) ((E2_invOut j2 x.f10 x.f46))) (Nat.mul 2 ((E2_invOut j2 x.f22 x.f58)))) fun y1 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f2 x.f38)) ((E2_invOut j2 x.f11 x.f47))) (Nat.mul 2 ((E2_invOut j2 x.f21 x.f57))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f2 x.f38)) ((E2_invOut j2 x.f11 x.f47))) (Nat.mul 2 ((E2_invOut j2 x.f23 x.f59))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f2 x.f38)) ((E2_invOut j2 x.f11 x.f47))) (Nat.mul 2 ((E2_invOut j2 x.f21 x.f57))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f2 x.f38)) ((E2_invOut j2 x.f11 x.f47))) (Nat.mul 2 ((E2_invOut j2 x.f23 x.f59)))) fun y2 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f3 x.f39)) ((E2_invOut j2 x.f12 x.f48))) (Nat.mul 2 ((E2_invOut j2 x.f24 x.f60))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f3 x.f39)) ((E2_invOut j2 x.f12 x.f48))) (Nat.mul 2 ((E2_invOut j2 x.f30 x.f66))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f3 x.f39)) ((E2_invOut j2 x.f12 x.f48))) (Nat.mul 2 ((E2_invOut j2 x.f24 x.f60))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f3 x.f39)) ((E2_invOut j2 x.f12 x.f48))) (Nat.mul 2 ((E2_invOut j2 x.f30 x.f66)))) fun y3 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f4 x.f40)) ((E2_invOut j2 x.f13 x.f49))) (Nat.mul 2 ((E2_invOut j2 x.f25 x.f61))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f4 x.f40)) ((E2_invOut j2 x.f13 x.f49))) (Nat.mul 2 ((E2_invOut j2 x.f31 x.f67))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f4 x.f40)) ((E2_invOut j2 x.f13 x.f49))) (Nat.mul 2 ((E2_invOut j2 x.f25 x.f61))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f4 x.f40)) ((E2_invOut j2 x.f13 x.f49))) (Nat.mul 2 ((E2_invOut j2 x.f31 x.f67)))) fun y4 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f5 x.f41)) ((E2_invOut j2 x.f14 x.f50))) (Nat.mul 2 ((E2_invOut j2 x.f26 x.f62))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f5 x.f41)) ((E2_invOut j2 x.f14 x.f50))) (Nat.mul 2 ((E2_invOut j2 x.f32 x.f68))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f5 x.f41)) ((E2_invOut j2 x.f14 x.f50))) (Nat.mul 2 ((E2_invOut j2 x.f26 x.f62))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f5 x.f41)) ((E2_invOut j2 x.f14 x.f50))) (Nat.mul 2 ((E2_invOut j2 x.f32 x.f68)))) fun y5 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f6 x.f42)) ((E2_invOut j2 x.f15 x.f51))) (Nat.mul 2 ((E2_invOut j2 x.f27 x.f63))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f6 x.f42)) ((E2_invOut j2 x.f15 x.f51))) (Nat.mul 2 ((E2_invOut j2 x.f33 x.f69))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f6 x.f42)) ((E2_invOut j2 x.f15 x.f51))) (Nat.mul 2 ((E2_invOut j2 x.f27 x.f63))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f6 x.f42)) ((E2_invOut j2 x.f15 x.f51))) (Nat.mul 2 ((E2_invOut j2 x.f33 x.f69)))) fun y6 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f7 x.f43)) ((E2_invOut j2 x.f16 x.f52))) (Nat.mul 2 ((E2_invOut j2 x.f28 x.f64))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f7 x.f43)) ((E2_invOut j2 x.f16 x.f52))) (Nat.mul 2 ((E2_invOut j2 x.f34 x.f70))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f7 x.f43)) ((E2_invOut j2 x.f16 x.f52))) (Nat.mul 2 ((E2_invOut j2 x.f28 x.f64))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f7 x.f43)) ((E2_invOut j2 x.f16 x.f52))) (Nat.mul 2 ((E2_invOut j2 x.f34 x.f70)))) fun y7 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 x.f8 x.f44)) ((E2_invOut j2 x.f17 x.f53))) (Nat.mul 2 ((E2_invOut j2 x.f29 x.f65))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 x.f8 x.f44)) ((E2_invOut j2 x.f17 x.f53))) (Nat.mul 2 ((E2_invOut j2 x.f35 x.f71))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 x.f8 x.f44)) ((E2_invOut j2 x.f17 x.f53))) (Nat.mul 2 ((E2_invOut j2 x.f29 x.f65))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 x.f8 x.f44)) ((E2_invOut j2 x.f17 x.f53))) (Nat.mul 2 ((E2_invOut j2 x.f35 x.f71)))) fun y8 =>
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
theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 72) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 9 < 9 := Nat.mod_lt c (by decide)
  have hj1 : c / 9 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj2 : c / 36 < 2 := by omega
  have hdiv2 : c / 9 / 4 = c / 36 := Nat.div_div_eq_div_mul c 9 4
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd, hMul]
  have hn0 : (stage9 (ZMod M96)).n = 9 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ _ (c % 9) hmod]
  congr 1
  unfold stage2 stage4
  simp only [hdiv2]
  interval_cases (c / 36) <;> interval_cases (c / 9 % 4) <;> (refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp [sb_cast hM96, two_mul])

def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71]
def P1 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63,66,69]
def N1 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47,50,53,56,59,62,65,68,71]
def P2 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34,37,40,43,46,49,52,55,58,61,64,67,70]
def N2 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47,50,53,56,59,62,65,68,71]
def P3 : List ℕ := [0,9,18,27,36,45,54,63]
def N3 : List ℕ := [6,15,24,33,42,51,60,69]
def P4 : List ℕ := [3,12,21,30,39,48,57,66]
def N4 : List ℕ := [6,15,24,33,42,51,60,69]
def P5 : List ℕ := [1,10,19,28,37,46,55,64]
def N5 : List ℕ := [7,16,25,34,43,52,61,70]
def P6 : List ℕ := [4,13,22,31,40,49,58,67]
def N6 : List ℕ := [7,16,25,34,43,52,61,70]
def P7 : List ℕ := [2,11,20,29,38,47,56,65]
def N7 : List ℕ := [8,17,26,35,44,53,62,71]
def P8 : List ℕ := [5,14,23,32,41,50,59,68]
def N8 : List ℕ := [8,17,26,35,44,53,62,71]
def P9 : List ℕ := [0,1,2,3,4,5,6,7,8,18,19,20,21,22,23,24,25,26,36,37,38,39,40,41,42,43,44,54,55,56,57,58,59,60,61,62]
def N9 : List ℕ := [9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35,45,46,47,48,49,50,51,52,53,63,64,65,66,67,68,69,70,71]
def P10 : List ℕ := [0,3,6,11,14,17,18,21,24,29,32,35,36,39,42,47,50,53,54,57,60,65,68,71]
def N10 : List ℕ := [2,5,8,9,12,15,20,23,26,27,30,33,38,41,44,45,48,51,56,59,62,63,66,69]
def P11 : List ℕ := [1,4,7,11,14,17,19,22,25,29,32,35,37,40,43,47,50,53,55,58,61,65,68,71]
def N11 : List ℕ := [2,5,8,10,13,16,20,23,26,28,31,34,38,41,44,46,49,52,56,59,62,64,67,70]
def P12 : List ℕ := [0,15,18,33,36,51,54,69]
def N12 : List ℕ := [6,9,24,27,42,45,60,63]
def P13 : List ℕ := [3,15,21,33,39,51,57,69]
def N13 : List ℕ := [6,12,24,30,42,48,60,66]
def P14 : List ℕ := [1,16,19,34,37,52,55,70]
def N14 : List ℕ := [7,10,25,28,43,46,61,64]
def P15 : List ℕ := [4,16,22,34,40,52,58,70]
def N15 : List ℕ := [7,13,25,31,43,49,61,67]
def P16 : List ℕ := [2,17,20,35,38,53,56,71]
def N16 : List ℕ := [8,11,26,29,44,47,62,65]
def P17 : List ℕ := [5,17,23,35,41,53,59,71]
def N17 : List ℕ := [8,14,26,32,44,50,62,68]
def P18 : List ℕ := [0,1,2,3,4,5,6,7,8,36,37,38,39,40,41,42,43,44]
def N18 : List ℕ := [18,19,20,21,22,23,24,25,26,54,55,56,57,58,59,60,61,62]
def P19 : List ℕ := [9,10,11,12,13,14,15,16,17,45,46,47,48,49,50,51,52,53]
def N19 : List ℕ := [27,28,29,30,31,32,33,34,35,63,64,65,66,67,68,69,70,71]
def P20 : List ℕ := [0,3,6,20,23,26,36,39,42,56,59,62]
def N20 : List ℕ := [2,5,8,18,21,24,38,41,44,54,57,60]
def P21 : List ℕ := [1,4,7,20,23,26,37,40,43,56,59,62]
def N21 : List ℕ := [2,5,8,19,22,25,38,41,44,55,58,61]
def P22 : List ℕ := [9,12,15,29,32,35,45,48,51,65,68,71]
def N22 : List ℕ := [11,14,17,27,30,33,47,50,53,63,66,69]
def P23 : List ℕ := [10,13,16,29,32,35,46,49,52,65,68,71]
def N23 : List ℕ := [11,14,17,28,31,34,47,50,53,64,67,70]
def P24 : List ℕ := [0,24,36,60]
def N24 : List ℕ := [6,18,42,54]
def P25 : List ℕ := [3,24,39,60]
def N25 : List ℕ := [6,21,42,57]
def P26 : List ℕ := [1,25,37,61]
def N26 : List ℕ := [7,19,43,55]
def P27 : List ℕ := [4,25,40,61]
def N27 : List ℕ := [7,22,43,58]
def P28 : List ℕ := [2,26,38,62]
def N28 : List ℕ := [8,20,44,56]
def P29 : List ℕ := [5,26,41,62]
def N29 : List ℕ := [8,23,44,59]
def P30 : List ℕ := [9,33,45,69]
def N30 : List ℕ := [15,27,51,63]
def P31 : List ℕ := [12,33,48,69]
def N31 : List ℕ := [15,30,51,66]
def P32 : List ℕ := [10,34,46,70]
def N32 : List ℕ := [16,28,52,64]
def P33 : List ℕ := [13,34,49,70]
def N33 : List ℕ := [16,31,52,67]
def P34 : List ℕ := [11,35,47,71]
def N34 : List ℕ := [17,29,53,65]
def P35 : List ℕ := [14,35,50,71]
def N35 : List ℕ := [17,32,53,68]
def P36 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
def N36 : List ℕ := [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71]
def P37 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33,38,41,44,47,50,53,56,59,62,65,68,71]
def N37 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,36,39,42,45,48,51,54,57,60,63,66,69]
def P38 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34,38,41,44,47,50,53,56,59,62,65,68,71]
def N38 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,37,40,43,46,49,52,55,58,61,64,67,70]
def P39 : List ℕ := [0,9,18,27,42,51,60,69]
def N39 : List ℕ := [6,15,24,33,36,45,54,63]
def P40 : List ℕ := [3,12,21,30,42,51,60,69]
def N40 : List ℕ := [6,15,24,33,39,48,57,66]
def P41 : List ℕ := [1,10,19,28,43,52,61,70]
def N41 : List ℕ := [7,16,25,34,37,46,55,64]
def P42 : List ℕ := [4,13,22,31,43,52,61,70]
def N42 : List ℕ := [7,16,25,34,40,49,58,67]
def P43 : List ℕ := [2,11,20,29,44,53,62,71]
def N43 : List ℕ := [8,17,26,35,38,47,56,65]
def P44 : List ℕ := [5,14,23,32,44,53,62,71]
def N44 : List ℕ := [8,17,26,35,41,50,59,68]
def P45 : List ℕ := [0,1,2,3,4,5,6,7,8,18,19,20,21,22,23,24,25,26,45,46,47,48,49,50,51,52,53,63,64,65,66,67,68,69,70,71]
def N45 : List ℕ := [9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,54,55,56,57,58,59,60,61,62]
def P46 : List ℕ := [0,3,6,11,14,17,18,21,24,29,32,35,38,41,44,45,48,51,56,59,62,63,66,69]
def N46 : List ℕ := [2,5,8,9,12,15,20,23,26,27,30,33,36,39,42,47,50,53,54,57,60,65,68,71]
def P47 : List ℕ := [1,4,7,11,14,17,19,22,25,29,32,35,38,41,44,46,49,52,56,59,62,64,67,70]
def N47 : List ℕ := [2,5,8,10,13,16,20,23,26,28,31,34,37,40,43,47,50,53,55,58,61,65,68,71]
def P48 : List ℕ := [0,15,18,33,42,45,60,63]
def N48 : List ℕ := [6,9,24,27,36,51,54,69]
def P49 : List ℕ := [3,15,21,33,42,48,60,66]
def N49 : List ℕ := [6,12,24,30,39,51,57,69]
def P50 : List ℕ := [1,16,19,34,43,46,61,64]
def N50 : List ℕ := [7,10,25,28,37,52,55,70]
def P51 : List ℕ := [4,16,22,34,43,49,61,67]
def N51 : List ℕ := [7,13,25,31,40,52,58,70]
def P52 : List ℕ := [2,17,20,35,44,47,62,65]
def N52 : List ℕ := [8,11,26,29,38,53,56,71]
def P53 : List ℕ := [5,17,23,35,44,50,62,68]
def N53 : List ℕ := [8,14,26,32,41,53,59,71]
def P54 : List ℕ := [0,1,2,3,4,5,6,7,8,54,55,56,57,58,59,60,61,62]
def N54 : List ℕ := [18,19,20,21,22,23,24,25,26,36,37,38,39,40,41,42,43,44]
def P55 : List ℕ := [9,10,11,12,13,14,15,16,17,63,64,65,66,67,68,69,70,71]
def N55 : List ℕ := [27,28,29,30,31,32,33,34,35,45,46,47,48,49,50,51,52,53]
def P56 : List ℕ := [0,3,6,20,23,26,38,41,44,54,57,60]
def N56 : List ℕ := [2,5,8,18,21,24,36,39,42,56,59,62]
def P57 : List ℕ := [1,4,7,20,23,26,38,41,44,55,58,61]
def N57 : List ℕ := [2,5,8,19,22,25,37,40,43,56,59,62]
def P58 : List ℕ := [9,12,15,29,32,35,47,50,53,63,66,69]
def N58 : List ℕ := [11,14,17,27,30,33,45,48,51,65,68,71]
def P59 : List ℕ := [10,13,16,29,32,35,47,50,53,64,67,70]
def N59 : List ℕ := [11,14,17,28,31,34,46,49,52,65,68,71]
def P60 : List ℕ := [0,24,42,54]
def N60 : List ℕ := [6,18,36,60]
def P61 : List ℕ := [3,24,42,57]
def N61 : List ℕ := [6,21,39,60]
def P62 : List ℕ := [1,25,43,55]
def N62 : List ℕ := [7,19,37,61]
def P63 : List ℕ := [4,25,43,58]
def N63 : List ℕ := [7,22,40,61]
def P64 : List ℕ := [2,26,44,56]
def N64 : List ℕ := [8,20,38,62]
def P65 : List ℕ := [5,26,44,59]
def N65 : List ℕ := [8,23,41,62]
def P66 : List ℕ := [9,33,51,63]
def N66 : List ℕ := [15,27,45,69]
def P67 : List ℕ := [12,33,51,66]
def N67 : List ℕ := [15,30,48,69]
def P68 : List ℕ := [10,34,52,64]
def N68 : List ℕ := [16,28,46,70]
def P69 : List ℕ := [13,34,52,67]
def N69 : List ℕ := [16,31,49,70]
def P70 : List ℕ := [11,35,53,65]
def N70 : List ℕ := [17,29,47,71]
def P71 : List ℕ := [14,35,53,68]
def N71 : List ℕ := [17,32,50,71]
section Fwd
variable {S : Type} [CommRing S]
abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 72, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P0, List.sum_cons]; ring
theorem fl1 (u : ℕ → S) : (fw u).1.1.2.1.re = ∑ c ∈ range 72, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P1, N1, List.sum_cons]; ring
theorem fl2 (u : ℕ → S) : (fw u).1.1.2.1.im = ∑ c ∈ range 72, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P2, N2, List.sum_cons]; ring
theorem fl3 (u : ℕ → S) : (fw u).1.1.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P3, N3, List.sum_cons]; ring
theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P4, N4, List.sum_cons]; ring
theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P5, N5, List.sum_cons]; ring
theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P6, N6, List.sum_cons]; ring
theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P7, N7, List.sum_cons]; ring
theorem fl8 (u : ℕ → S) : (fw u).1.1.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P8, N8, List.sum_cons]; ring
theorem fl9 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 72, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P9, N9, List.sum_cons]; ring
theorem fl10 (u : ℕ → S) : (fw u).1.2.1.2.1.re = ∑ c ∈ range 72, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P10, N10, List.sum_cons]; ring
theorem fl11 (u : ℕ → S) : (fw u).1.2.1.2.1.im = ∑ c ∈ range 72, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P11, N11, List.sum_cons]; ring
theorem fl12 (u : ℕ → S) : (fw u).1.2.1.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P12, N12, List.sum_cons]; ring
theorem fl13 (u : ℕ → S) : (fw u).1.2.1.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P13, N13, List.sum_cons]; ring
theorem fl14 (u : ℕ → S) : (fw u).1.2.1.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P14, N14, List.sum_cons]; ring
theorem fl15 (u : ℕ → S) : (fw u).1.2.1.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P15, N15, List.sum_cons]; ring
theorem fl16 (u : ℕ → S) : (fw u).1.2.1.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P16, N16, List.sum_cons]; ring
theorem fl17 (u : ℕ → S) : (fw u).1.2.1.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P17, N17, List.sum_cons]; ring
theorem fl18 (u : ℕ → S) : (fw u).1.2.2.re.1 = ∑ c ∈ range 72, (sgn 0 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P18, N18, List.sum_cons]; ring
theorem fl19 (u : ℕ → S) : (fw u).1.2.2.im.1 = ∑ c ∈ range 72, (sgn 0 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P19, N19, List.sum_cons]; ring
theorem fl20 (u : ℕ → S) : (fw u).1.2.2.re.2.1.re = ∑ c ∈ range 72, (sgn 1 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P20, N20, List.sum_cons]; ring
theorem fl21 (u : ℕ → S) : (fw u).1.2.2.re.2.1.im = ∑ c ∈ range 72, (sgn 2 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P21, N21, List.sum_cons]; ring
theorem fl22 (u : ℕ → S) : (fw u).1.2.2.im.2.1.re = ∑ c ∈ range 72, (sgn 1 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P22, N22, List.sum_cons]; ring
theorem fl23 (u : ℕ → S) : (fw u).1.2.2.im.2.1.im = ∑ c ∈ range 72, (sgn 2 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P23, N23, List.sum_cons]; ring
theorem fl24 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 2 0) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P24, N24, List.sum_cons]; ring
theorem fl25 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 2 0) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P25, N25, List.sum_cons]; ring
theorem fl26 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 2 0) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P26, N26, List.sum_cons]; ring
theorem fl27 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 2 0) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P27, N27, List.sum_cons]; ring
theorem fl28 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 2 0) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P28, N28, List.sum_cons]; ring
theorem fl29 (u : ℕ → S) : (fw u).1.2.2.re.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 2 0) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P29, N29, List.sum_cons]; ring
theorem fl30 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 3 0) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P30, N30, List.sum_cons]; ring
theorem fl31 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 3 0) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P31, N31, List.sum_cons]; ring
theorem fl32 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 3 0) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P32, N32, List.sum_cons]; ring
theorem fl33 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 3 0) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P33, N33, List.sum_cons]; ring
theorem fl34 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 3 0) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P34, N34, List.sum_cons]; ring
theorem fl35 (u : ℕ → S) : (fw u).1.2.2.im.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 3 0) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P35, N35, List.sum_cons]; ring
theorem fl36 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 72, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P36, N36, List.sum_cons]; ring
theorem fl37 (u : ℕ → S) : (fw u).2.1.2.1.re = ∑ c ∈ range 72, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P37, N37, List.sum_cons]; ring
theorem fl38 (u : ℕ → S) : (fw u).2.1.2.1.im = ∑ c ∈ range 72, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P38, N38, List.sum_cons]; ring
theorem fl39 (u : ℕ → S) : (fw u).2.1.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P39, N39, List.sum_cons]; ring
theorem fl40 (u : ℕ → S) : (fw u).2.1.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P40 N40]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P40, N40, List.sum_cons]; ring
theorem fl41 (u : ℕ → S) : (fw u).2.1.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P41 N41]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P41, N41, List.sum_cons]; ring
theorem fl42 (u : ℕ → S) : (fw u).2.1.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P42 N42]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P42, N42, List.sum_cons]; ring
theorem fl43 (u : ℕ → S) : (fw u).2.1.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P43 N43]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P43, N43, List.sum_cons]; ring
theorem fl44 (u : ℕ → S) : (fw u).2.1.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 1) P44 N44]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P44, N44, List.sum_cons]; ring
theorem fl45 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 72, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P45 N45]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P45, N45, List.sum_cons]; ring
theorem fl46 (u : ℕ → S) : (fw u).2.2.1.2.1.re = ∑ c ∈ range 72, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P46 N46]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P46, N46, List.sum_cons]; ring
theorem fl47 (u : ℕ → S) : (fw u).2.2.1.2.1.im = ∑ c ∈ range 72, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P47 N47]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P47, N47, List.sum_cons]; ring
theorem fl48 (u : ℕ → S) : (fw u).2.2.1.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P48 N48]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P48, N48, List.sum_cons]; ring
theorem fl49 (u : ℕ → S) : (fw u).2.2.1.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P49 N49]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P49, N49, List.sum_cons]; ring
theorem fl50 (u : ℕ → S) : (fw u).2.2.1.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P50 N50]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P50, N50, List.sum_cons]; ring
theorem fl51 (u : ℕ → S) : (fw u).2.2.1.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P51 N51]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P51, N51, List.sum_cons]; ring
theorem fl52 (u : ℕ → S) : (fw u).2.2.1.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P52 N52]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P52, N52, List.sum_cons]; ring
theorem fl53 (u : ℕ → S) : (fw u).2.2.1.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 1) P53 N53]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P53, N53, List.sum_cons]; ring
theorem fl54 (u : ℕ → S) : (fw u).2.2.2.re.1 = ∑ c ∈ range 72, (sgn 0 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1) P54 N54]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P54, N54, List.sum_cons]; ring
theorem fl55 (u : ℕ → S) : (fw u).2.2.2.im.1 = ∑ c ∈ range 72, (sgn 0 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1) P55 N55]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P55, N55, List.sum_cons]; ring
theorem fl56 (u : ℕ → S) : (fw u).2.2.2.re.2.1.re = ∑ c ∈ range 72, (sgn 1 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1) P56 N56]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P56, N56, List.sum_cons]; ring
theorem fl57 (u : ℕ → S) : (fw u).2.2.2.re.2.1.im = ∑ c ∈ range 72, (sgn 2 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1) P57 N57]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P57, N57, List.sum_cons]; ring
theorem fl58 (u : ℕ → S) : (fw u).2.2.2.im.2.1.re = ∑ c ∈ range 72, (sgn 1 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1) P58 N58]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P58, N58, List.sum_cons]; ring
theorem fl59 (u : ℕ → S) : (fw u).2.2.2.im.2.1.im = ∑ c ∈ range 72, (sgn 2 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1) P59 N59]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P59, N59, List.sum_cons]; ring
theorem fl60 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 2 1) P60 N60]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P60, N60, List.sum_cons]; ring
theorem fl61 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 2 1) P61 N61]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P61, N61, List.sum_cons]; ring
theorem fl62 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 2 1) P62 N62]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P62, N62, List.sum_cons]; ring
theorem fl63 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 2 1) P63 N63]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P63, N63, List.sum_cons]; ring
theorem fl64 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 2 1) P64 N64]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P64, N64, List.sum_cons]; ring
theorem fl65 (u : ℕ → S) : (fw u).2.2.2.re.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 2 1) P65 N65]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P65, N65, List.sum_cons]; ring
theorem fl66 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c0.re = ∑ c ∈ range 72, (sgn 3 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 3 1) P66 N66]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P66, N66, List.sum_cons]; ring
theorem fl67 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c0.im = ∑ c ∈ range 72, (sgn 4 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 3 1) P67 N67]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P67, N67, List.sum_cons]; ring
theorem fl68 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c1.re = ∑ c ∈ range 72, (sgn 5 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 3 1) P68 N68]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P68, N68, List.sum_cons]; ring
theorem fl69 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c1.im = ∑ c ∈ range 72, (sgn 6 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 3 1) P69 N69]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P69, N69, List.sum_cons]; ring
theorem fl70 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c2.re = ∑ c ∈ range 72, (sgn 7 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 3 1) P70 N70]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P70, N70, List.sum_cons]; ring
theorem fl71 (u : ℕ → S) : (fw u).2.2.2.im.2.2.c2.im = ∑ c ∈ range 72, (sgn 8 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 3 1) P71 N71]; simp [fw, tfQ, comp, unitTf, stage2, stage4, stage9, P71, N71, List.sum_cons]; ring
end Fwd
def G : GroupSpec 95 :=
  mkGroupSpecWide 72 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem res_lt_all : ∀ c < 72, res c < 95 := G.res_lt
theorem dl_spec_all : ∀ r < 95, r.Coprime 95 → dl r < 72 ∧ res (dl r) = r := G.dl_spec
theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 9 := by decide) (h1 : a1 < 4 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

def slotIdx : List ℕ := [0, 4, 27, 19, 45, 60, 8, 49, 12, 14, 10, 58, 66, 40, 25, 6, 36, 2, 29, 33, 56, 48, 3, 18, 37, 7, 41, 28, 24, 1, 9, 54, 39, 20, 50, 16, 42, 38, 15, 23, 68, 53, 34, 64, 30, 43, 47, 70, 62, 17, 32, 51, 21, 55, 71, 67, 44, 52, 26, 11, 63, 22, 59, 57, 61, 13, 5, 31, 46, 65, 35, 69]
abbrev E_95 (u : ℕ) := { x : ℕ // x = O08DBankB.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_95 0 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_95 4 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_95 27 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_95 19 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_95 45 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_95 60 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_95 8 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_95 49 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_95 12 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_95 14 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_95 10 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_95 58 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_95 66 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_95 40 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_95 25 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_95 6 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_95 36 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_95 2 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_95 29 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_95 33 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_95 56 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_95 48 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_95 3 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_95 18 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_95 37 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_95 7 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_95 41 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_95 28 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_95 24 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_95 1 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_95 9 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_95 54 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_95 39 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_95 20 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_95 50 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_95 16 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_95 42 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_95 38 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_95 15 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_95 23 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_95 68 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_95 53 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_95 34 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_95 64 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_95 30 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_95 43 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_95 47 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_95 70 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_95 62 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_95 17 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_95 32 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_95 51 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_95 21 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_95 55 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_95 71 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_95 67 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_95 44 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_95 52 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_95 26 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_95 11 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er60 : E_95 63 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er61 : E_95 22 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er62 : E_95 59 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er63 : E_95 57 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er64 : E_95 61 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er65 : E_95 13 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er66 : E_95 5 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er67 : E_95 31 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er68 : E_95 46 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er69 : E_95 65 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er70 : E_95 35 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er71 : E_95 69 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 48 => er48.1
  | 49 => er49.1
  | 50 => er50.1
  | 51 => er51.1
  | 52 => er52.1
  | 53 => er53.1
  | 54 => er54.1
  | 55 => er55.1
  | 56 => er56.1
  | 57 => er57.1
  | 58 => er58.1
  | 59 => er59.1
  | 60 => er60.1
  | 61 => er61.1
  | 62 => er62.1
  | 63 => er63.1
  | 64 => er64.1
  | 65 => er65.1
  | 66 => er66.1
  | 67 => er67.1
  | 68 => er68.1
  | 69 => er69.1
  | 70 => er70.1
  | 71 => er71.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 72 → rowExp c = O08DBankB.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | 60, _ => er60.2 | 61, _ => er61.2 | 62, _ => er62.2 | 63, _ => er63.2 | 64, _ => er64.2 | 65, _ => er65.2 | 66, _ => er66.2 | 67, _ => er67.2 | 68, _ => er68.2 | 69, _ => er69.2 | 70, _ => er70.2 | 71, _ => er71.2 | _ + 72, h => absurd h (by omega)

set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 72) :
    rowExp c = packed 24 n1 (fun i => count 95 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 7 72 0 (fun j => decide (slotIdx.getD j 0 < O08DBankB.unitSlotsA.length ∧ O08DBankB.unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 7 72 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankB.expRowA_eq_packed (slotIdx.getD c 0) 95 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankB.slotVal_q95 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 72) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 95 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
theorem hre_M (M : ℕ) : ∀ c < 72, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk





def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 7 72 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

def get_Cyc9 (x : X6C ℕ) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1.1 | 3 => x.2.1.2 | 4 => x.2.2.1 | 5 => x.2.2.2 | _ => 0
def get_Qi_Qw (x : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | 3 => x.2.2 | _ => 0
def get_Qi_Cyc9 (x : (X6C ℕ × X6C ℕ)) : ℕ → ℕ | 0 => x.1.1.1 | 1 => x.1.1.2 | 2 => x.1.2.1.1 | 3 => x.1.2.1.2 | 4 => x.1.2.2.1 | 5 => x.1.2.2.2 | 6 => x.2.1.1 | 7 => x.2.1.2 | 8 => x.2.2.1.1 | 9 => x.2.2.1.2 | 10 => x.2.2.2.1 | 11 => x.2.2.2.2 | _ => 0


def loLineW_q95 : ℕ := (Nat.add (Nat.add 0xed295b5cc6e89c1480003cb01d74c0d9003fffffed47bb779a5900f680003c2f619e2363003fffffed65d3328135c91180003bafb5d636ae003fffffed83ab1115451d3880003b3117efe9e8003fffffeda143ad61e0532680003ab38f48d93f003fffffedbe9d7c3270b16180003a36f8f41b4f003fffffeddbb8f973cfcfc7800039bb774bce76003fffffedf896c6cbb848598000394107d3b69a003fffffee153750c4b54b868000396c291509d4003fffffee31e5599cd33f01800039c8242bf5a2003fffffee4ed1134fb630d38000394d9b2b91be003fffffee6b77ecd9114efe800038d414f83616003fffffee87e201636432a78000385b8bea92e6003fffffeea40fd2605d322a800037e4053328ea003fffffeec001e0c0bfc51280003796a5eb9db4003fffffeedbc691ffd6edee8000387143644512003fffffeef8061114617db9800037f99922c4f4003fffffef1402e1b07d505d80003782f311010d003fffffef2fc46bc2b47c3f8000370d403b236f003fffffef4b4b153ca9e4f48000369889b21ce3003fffffef669764368e74c180003624c9b0f7c6003fffffef81a9d323e1bd2f800035b1fe4029cc003fffffef9c82d565cf4508800035402548292e003fffffefb722f8d8f4e7be800034cf3cc3e54a003fffffefd18aa11f36f7a88000345e22540d6a003fffffefebba0a4c9d2409800035689e731521003ffffff0066e6eaa41ef5f800034f76e418fa9003ffffff020ea2e33c1c31d80003487294a36c6003ffffff03b2dce0f910acc800034bfbdf50896003ffffff05586412c292882800035200821928f003ffffff0701d4e3c27cdab800034af8225d0ef003ffffff08a7518e2745c848000343fe2309fe9003ffffff0a49513b2e0d5d2800033d1355a6db3003ffffff0be7db9af284f94800033636ac48895003ffffff0d82f78adcfd02c800032f68f4aebb1003ffffff0f1aac9a780084180003291c72a3958003ffffff10af21b17d2f3a0800033967aa69d7c003ffffff124bf4c31e3be2480003329056f0773003ffffff13e53e8f6249ff4800032bce53d000f003ffffff157b270b645c42b800032516eada020003ffffff170db31d5c6d4cd800031e6e247bd40003ffffff189ceae5e21b9128000317d3314adc9003ffffff1a28d5266bd504d8000311462ed67ad003ffffff1bb178c7614b6d0800030ac6fe9e2da003ffffff1d36dceceb1c5eb80003045584f8373003ffffff1eb90854e424b6080002fdeea33a816003ffffff2038012019e223680002f79b7c9e4f1003ffffff21b3d01cb7e365580002f1902f36539003ffffff232c8aafbc44ec580003026ea34d771003ffffff24add595cb7411980002fc0fcbf1d61003ffffff262bde3269685b280002f5be29325b9003ffffff27a6bdd210db2f380002ef79db54e11003ffffff291e7b676b9d17980002fac1ddb415d003ffffff2a9b6a351f613a480002fa44ee2fb14003ffffff2c18f181ddb876080002f3f8123c2ff003ffffff2d92edd67c9afd980002edb8454eb35003ffffff2f09caf8322498d80002e785a546ab3003ffffff307d8e590358c8f80002e160528cf2d003ffffff31ee3f1cb8d435780002db4476ae524003ffffff335be2cc415990880002d53bff30240003ffffff34c682117b9591780002cf3d0380eea003ffffff362e211de51d3ed80002c94aacdc676003ffffff3792c6fda61ad4880002c364e13ed4e003ffffff38f47a14bf1d94a80002bd8b861444a003ffffff3a53405fb80a48380002b7bebc9210d003ffffff3baf20525cb38c880002b25d1e5d651003ffffff3d083a3792f496280002c37d589b32e003ffffff3e6a133732a9b5380002bda4c3d7a33003ffffff3fc8e63392bd33680002b7d8472a407003ffffff4124d2e3943b99380002b2180445630003ffffff427ddf7160c054880002ac6110bb0b8003ffffff43d4116a0a3c83480002a6bbc59fe36003ffffff452770942f276fe80002a11fd20318a003ffffff467801136ae1f62800029b8f77569bd003ffffff47c5c8fa144930780002960ad89fe48003ffffff4910cf680fff493800029091dbb973e003ffffff4a5918fa2ccbe7f800028b2531852b8003ffffff4b9eabfe84def748000285c2e035480003ffffff4ce18de13b8684080002806c3a13880003ffffff4e21c481ff0a4a1800027b20d651bca003ffffff4f5f5570073301a8000275e09c1a897003ffffff509a46401aaacc9800027f8987d09aa003ffffff51d9ab5a71c02cf80002827913bc49e003ffffff531b3cda41cbe94800027d2a4f6872f003ffffff5459d27a62649548000277e6805db0a003ffffff5595c64227629748000272ae054c710003ffffff56cf1dbb43e907c800026d7dc821a77003ffffff5805ddd99ad4aaa80002685d878d256003ffffff593a0db366b5509800026345ccbe16a003ffffff5a6bb12ae57500b800025e3893e7b37003ffffff5b9acdf89c8c43a8000259363c32151003ffffff5cc76988f2dc98e80002543e38dcda1003ffffff5df189274067619800025530cce1b4f003ffffff5f1bcf1b031aed38000261612f4ff15003ffffff604cd0349eea804800025c58a683137003ffffff617afd10511868e80002575af2b14a2003ffffff62a6ab1e6c2498f8000252678928fe5003ffffff63cfdf4c4655953800024d7e8d3de7e003ffffff64f69f36c3a8101800024c40ae3d750003ffffff661c7057cede721800025ab7eb7cc11003ffffff674a1be64a34ebc8000255be16221a5003ffffff6874fb7dbda6e4f8000250caff0b820003ffffff699d62924fc2529 (Nat.shiftLeft 0xae6c79c5003fffffdde01d2198950f2880005e1143de7aa6003fffffde0f2bfa6ba9cbab80005d47d327ba9e003fffffde3dd00de3be236580005d3086ff39d6003fffffde6c5b935f4d204380005d6cf5debb69003fffffde9b160b60ed6b4d80005e020ac4f9ba003fffffdeca1fc15297296a80005d38e6177549003fffffdef8bc69c338d5b780005c725a5fc894003fffffdf26f5bad5aff5c280005bac6a9e6337003fffffdf54cc2094c3c47680005ae9424246ad003fffffdf8240eb0ac7958080005a2729bb1a1d003fffffdfaf548748789e28800059c040e58a74003fffffdfdc2893cc17472380005a2dee28a7ca003fffffe0094b7f401643df80005aaa0eb3fdeb003fffffe0369439ae0a79a680005a32bd6bb92b003fffffe063b932974f7e1380005972515f089e003fffffe0907265710071ec800058b37e072acc003fffffe0bccc2e8e860ff9800058a3d70431ae003fffffe0e911e250169a26800058bf55b93ad6003fffffe1157d5c19acfde88000580223d126ee003fffffe1417e73b3c133678000574660d6f614003fffffe16d219da50867958000568c3df3f514003fffffe19867d07c5f18b58000573de83ff296003fffffe1c3ffcf8c0ebe5a8000569f4438c041003fffffe1ef55419c404d8d800055e693d9f36f003fffffe21a4895994bf1e1800056707d1d1a51003fffffe245753638e118ae800055fc6de1cdd2003fffffe2707e4faa42e2a28000554531b28b79003fffffe29b20e81d30d85b8000548f72f350fb003fffffe2c568b6bd853244800053e1fea7f773003fffffe2ef583841dcbcbd800054ad0e7250fa003fffffe319b0bee41e3acf800053f8a57e5795003fffffe343ad1c7e735d7f80005345befc3222003fffffe36d4ffb922eb9ee8000529457af4bff003fffffe3969a3c2b192374800051f006c10237003fffffe3bf8fb0dc1cdcb3800052b9c722160b003fffffe3e8ef9a834192dc80005288aab1f3d0003fffffe41228b5d40ce5a7800052dd9e23ec86003fffffe43ba27e5115f1748000522d38a5efde003fffffe464b92ffd0a968e8000517e456cde0f003fffffe48d785d3f9c63e5800050d0c51bd220003fffffe4b5e0ca48ae9f5e80005024629eb103003fffffe4ddf31cc842b7a380004f7a110c888d003fffffe505b041f526acb280004ed0dafa1b75003fffffe52d18b8bb16d03c80004e29043cd54a003fffffe5542d461fcbcbaa80004e2b3a472088003fffffe57b3817e229a49480004e5ed9c758cd003fffffe5a271e5cdeabbc980004e990310b7c2003fffffe5c9b367d0970fe180004e933cdb1afa003fffffe5f107751dd9e3dc80004dec101bc22d003fffffe617fd884c4e449180004d4649359b38003fffffe63ea0b8ce25820580004ca1ddebd9bf003fffffe664f1b2c5b3721a80004bfecf14c360003fffffe68af12544a6394780004ca58ff5a276003fffffe6b139a1daa2749f80004c3bd3476a0b003fffffe6d760d31b4f40b980004b99ade2d40e003fffffe6fd2db56718739b80004af8dffac2f9003fffffe722aa30b04e272c80004bad515b4858003fffffe74877b05375cfad80004b39bd9eab1d003fffffe76e1cae3fb964b580004a99cf89312a003fffffe79369a0b7f7c86d800049fb342f1f90003fffffe7b8674567b101a38000495de4fedff6003fffffe7dd164379d0aabd800048c1e6a1c004003fffffe80177414790e7d8800048272f09bfa8003fffffe8258ae265ff92608000478dbf0a5412003fffffe84951cb7611b265800046f594114552003fffffe86ccc97a6c74dbf8000465eab550a67003fffffe88ffbf8b7aeedb6800045c905f4f27f003fffffe8b2e090c71eb2c8800045349d974be8003fffffe8d57ae7dbee2670800044a16be2131f003fffffe8f7cba8e293c4248000440f0ecbe7a6003fffffe919d354fb5398d78000437eb0fac939003fffffe93b92cf5c803017800044548cedce3e003fffffe95db6a8fba17e10800043dd3e91b489003fffffe97faa923eb47f7d8000434cf4e6557a003fffffe9a151181316b1c7800042bde06e84be003fffffe9c2b00a523ab83a800042a8864a3489003fffffe9e3fb39d06046eb8000432110c73159003fffffea0594aad8a340448000429265fd286e003fffffea26dde7b39b00fa8000436fe64866db003fffffea489072fcb2380e800042f42f73c1d6003fffffea6a0ec928ef0e9b80004265f73a3d7a003fffffea8b41c605943406800041d8e85e7f97003fffffeaac2e4e491a667c800041659c14f3f9003fffffeaccdc2984f18b968000423fff4625f9003fffffeaee016f21cfab5f800041b3542826d9003fffffeb0edb22cb6453a1800041fd744bc18f003fffffeb2fd08a6833281c800042194c6d828b003fffffeb50e5f3f203d0238000418c9ee604c1003fffffeb71ac6ad388ab1080004101dd5ac68c003fffffeb922d7c6d80991880004077e230f9d2003fffffebb26979351f63d9800040821ae1226e003fffffebd2a1a07bd7631f800040e2c7b14e3e003fffffebf31bb1b9b5966d80004059661e3d53003fffffec13488137dabf8f80003fd0da658835003fffffec3330fb6993837280003f4972f69568003fffffec52d5c0d80a090180003ec2cafe2f47003fffffec72374c8423012b80003e3dfc907b39003fffffec915669e0ce673880003db9e8d941c2003fffffecb03368345f65bb80003d36ec6af1cc003fffffeccecee83874274880003cb501243cab003fffffeced29738d65448b80003c34288fc96f003fffffed0b439294dad2c980003c4033e6d118003fffff 16384)) (Nat.shiftLeft 0x80007d8b6b004de2003fffffca759ab804a801af80007dd6b86aafa0003fffffcab47db5b8509c6280007d234c13aef8003fffffcaf31e8d97b34fc980007c5493d8a180003fffffcb313cbaaba0d87a80007c9a7d572cff003fffffcb6f95fcefd5460e80007bd132e7df74003fffffcbad71d9db51c9bc80007c13f41321d8003fffffcbeb88755d2d3e6c80007c5632acd1e2003fffffcc29a5bae2e01d7380007b8d9bf71126003fffffcc677934e766d46080007bbee78eadb5003fffffcca5498a7e58a16280007b08b61c37b2003fffffcce2dca0bead015880007b1d17965e3f003fffffcd205a4f0892477480007a8816b20d6d003fffffcd5daef676e5bb1e8000797f9dad320d003fffffcd9a6eb90e9c6d35800079df692dad17003fffffcdd7543b8c7af32b800079031e05b79f003fffffce13dee0883645a58000792435658774003fffffce5060973b722623800078f795a69202003fffffce8cdcbaa3726c8f800079eeeca45f6c003fffffcec9d2bd40aa7247800079a09a607cfd003fffffcf06b39c81ca321b8000789b4690a22a003fffffcf430171806acbea80007797485e413b003fffffcf7ecd03e307e4b5800077d3dbb909f8003fffffcfbaa874778a123d8000772401df4d73003fffffcff64860eedb2188800076e8da9b23b1003fffffd031ac4dd40eabcb800076b393aeacf3003fffffd06d165d7e1ad61c800075b3e05d1ed3003fffffd0a7f03d0cf10d6c800074b6546d20b1003fffffd0e24b75c10acb28800073bb0a970057003fffffd11c28efd3efc6a4800072c1954dba1e003fffffd15589b1364e6d5d8000734cbb95debc003fffffd18f2bae229d84f8800072e861f54084003fffffd1c89325269100a8800073c832a9e777003fffffd2027690d160ce16800073906907930a003fffffd23c4e95ea83b36e800073ef72dee47d003fffffd2763ad1d583de488000732db91d26bb003fffffd2afdc73efa06d04800072360432d962003fffffd2e8f7772ccf56d48000713f9793a606003fffffd321976dfdf7e0a48000704ccb5c62c9003fffffd359be0fb4e7d7ba80006f5b3eb7ed68003fffffd3916bae6ae2f70380006fcd0180852a003fffffd3c9485bbf03848480006f09e366a3df003fffffd400d65db555dbb680006e1b20afda82003fffffd437e3ef1a7a4f4080006d2e60447f85003fffffd46e7b2120c24dc980006cf307b70140003fffffd4a4e596373536c780006dbb3d130df0003fffffd4dbc27005973aa880006d89790145c2003fffffd5129623ef495f5880006db45e4c5067003fffffd54960d7427ff27480006d4032e5c8f6003fffffd5800f90022fa3f280006c5595581e06003fffffd5b63a5e73544b4d80006cd1987ef806003fffffd5ec99b3988842a480006d8a018d1363003fffffd623613cfc51b33b80006cb23bb1973f003fffffd659beeb1b8caed980006bdefd9e14df003fffffd68fa9d841d3abfb80006c6e5de282a7003fffffd6c5e662f314cf4280006b85c862eefe003fffffd6fba996bad5548880006ac7978bd178003fffffd731056ceb93205980006b46963627a2003fffffd766b15770b8341180006a6097f4870a003fffffd79be1f2200eca6e8000699b607c419a003fffffd7d0a92451f29d6180006a2602f1803c003fffffd805c35c6187cb98800069427a518a9a003fffffd83a64ed7f4d46948000686193abec96003fffffd86e95e486cda20780006781f8381b95003fffffd8a256dc2f35354c800066a3f68cbbb4003fffffd8d5a8e49d2a0102800067241a8de805003fffffd90930940e8a4be3800067b7f1dc7b30003fffffd93d0865a59c6474800067238f795e92003fffffd970a68c88094c28800066462154b848003fffffd9a3c9ca5fb116da80006646ffd9e00d003fffffd9d6df2acf8398368000661b8206fc25003fffffda09fadb02e9b454800065c6af2826e7003fffffda3cd05d613e175e800066467e5e88b2003fffffda6ff42e0de1dd15800066a0bf6e057d003fffffdaa351a14d4a625d800065c5bb148c2d003fffffdad63497c56db7a9800066607ef844e9003fffffdb095ebc5b049b4a8000659b50a1b9fa003fffffdb3c314e7c8a3daa800064c164a607d7003fffffdb6e9236362b29b6800063ea8dc5b08c003fffffdba0879ed2345bda80006314e59db784003fffffdbd2122603dd0371800062407b1688c4003fffffdc03328db9b160aa8000616ed72d5824003fffffdc33ea121524d30b800061f25897a433003fffffdc64d8147c46e0c180006155c2a579cd003fffffdc958d4504faf4b88000608646f8642e003fffffdcc5d094bc5a142b80005fb7e9294b2a003fffffdcf5ac90ba667f6580005eeb3ee2b708003fffffdd25222b30fe8fce80005e2048216ebf003fffffdd54326502cf058080005d566425954f003fffffdd82ddcb05db43c380005d1f020dd26a003fffffddb160b13b6e7c0180005d6b 32768))
def hiLineW_q95 : ℕ := (Nat.add (Nat.add 0xed30e59a0ff59f4a80003ca11d941e3d003fffffed4f5bef8f960c6080003c206d1f2a4a003fffffed6d6c71ee95bcc480003ba0ccc5e63f003fffffed8b3d2554e92b6180003b223a42ed19003fffffeda8ce8ed6f9c87580003aa4b2acced4003fffffedc6213625f1c4f780003a2839d6352e003fffffede3359c467e15be800039acc3abfdd8003fffffee000c488a0a7891800039324e36817b003fffffee1ca5bbab0502928000396122eb48ea003fffffee392ea4cb56105e800039b99f0d2100003fffffee563307a3bc8e2a8000393f218f6359003fffffee72d2e00409e611800038c5a71ce422003fffffee8f35fc62efa5ae8000384d311cee9d003fffffeeab5cdb421a3f33800037d5b61ba4b4003fffffeec747fc09979f3b8000378c490a8eb8003fffffeee2fd3a515ef12280003863086ecc31003fffffeeff3ffa541bfc04800037eb7164d9c3003fffffef1b35fa4bb9b8ce80003774cfa9a2c6003fffffef36f0a8cb06fb18800036ff30006c70003fffffef527086d9bf58a58000368a854cc15e003fffffef6db60ef63f9df980003616d121b63b003fffffef88c1bc624cf0e8800035a4117b5820003fffffefa3940966aa863e80003532445aecc5003fffffefbe2d6f488c4c6c800034c167d42d7e003fffffefd88e6650b4a5c4800034519a04a4d3003fffffeff2b775bb678f4b8000355ae57cd681003ffffff00d667bee89451f800034e9c1278946003ffffff027db9f7047aafd800034798f97220a003ffffff04218a9921731a2800034b5b92845c9003ffffff05c4b030b5091bc800035128a912ea4003ffffff076fca47daabdee800034a2091ee415003ffffff0914deb3613be89800034327caf1197003ffffff0ab676b20b03f56800033c3d47076d4003ffffff0c549965ee46247800033561d47eb42003ffffff0def4e575cdc979800032e9467400c2003ffffff0f869c89d3038bb800032887bd2fbb8003ffffff111a98100611319800033894e1b8a1d003ffffff12b7316f23d22eb8000331c2dbaf6f6003ffffff145016f6514ec21800032afd0e88929003ffffff15e598e6b43f3cd800032446e001dfb003ffffff1777c0418f05d85800031d9e6601793003ffffff19069356a625594800031704357932e003ffffff1a92194b09fbf92800031077f5b847c003ffffff1c1a5916e136b5a8000309f989d972d003ffffff1d9f59c230682a1800030388d4976d0003ffffff1f2121ec8eff56680002fd268425013003ffffff209fb8e5a9569d080002f6cfde16523003ffffff221b241f730c0a080002f103ba4b101003ffffff23937393ca90b6c8000301a5465eefa003ffffff25147edfdaedb2d80002fb46bcb314b003ffffff269225ee1ecfefb80002f4f5e12d5dc003ffffff280ca485feaf19480002eeb259c307c003ffffff2984016f8a8e4cd80002fa33cd9e0be003ffffff2aff304196aa51e80002f97f39bf78e003ffffff2c7dd079165226380002f332acaa053003ffffff2df76d6e8508a7880002ecf3a4df415003ffffff2f6deaf57c40a5d80002e6c1cbab095003ffffff30e14f6a501532d80002e09cc99436a003ffffff3251a17423dbea380002da8622953b6003ffffff33bee820f02561e80002d47a04e35d3003ffffff35292824fd8fd0d80002ce7bd1025a6003ffffff3690699a901185380002c88a4308c28003ffffff37f4b2240a5c7b380002c2a5401f9e2003ffffff3956084198869af80002bcccadb2dad003ffffff3ab471f0e32197380002b70036bcc14003ffffff3c0ff55d7447dc180002b1dc67a7454003ffffff3d68a39e2b3055a80002c2c0a64bb64003ffffff3eca497c0a6a98580002bce86460565003ffffff4028c11edac1efb80002b71cb1a2786003ffffff418452e0944a6a380002b15d38b6625003ffffff42dd04c0a1132bb80002abaab7d3764003ffffff4432dd75de67e8e80002a6028e1da9e003ffffff4585e186ec4eed280002a066ef333a6003ffffff46d6182cad8bfd6800029ad75f79d19003ffffff48238720b26d7838000295538bbf14b003ffffff496e34063acbd1d800028fdb5ab37a6003ffffff4ab624cc3987ad8800028a6e4fea3d9003ffffff4bfb5f1a57f28c380002850d09b8de5003ffffff4d3de8c782bfa7c800027fb72f8bd8f003ffffff4e7dc780d539ca5800027a6c97c77ef003ffffff4fbb00e70e899ee80002752d2b41bfd003ffffff50f59a72eba2edf800027f0e84491b3003ffffff5232b9c9804e1ee8000281c70792a92003ffffff5375fc3061da208800027c789957bf6003ffffff54b43b947fdb966800027735977c89c003ffffff55efd9709ce3ed98000271fd736e898003ffffff5728db348df3cb4800026cd14c704ab003ffffff585f46dd2cc58058000267ae9111486003ffffff599320c3a94577c8000262972e378dc003ffffff5ac46f51027611e800025d8ac39347c003ffffff5bf337a25f96135800025888c3e2ff0003ffffff5d1f7eedc5fb7b780002539190825a0003ffffff5e494a98df974ea8000254bcb44af04003ffffff5f71a4c78ca2e228000260b5f021b66003ffffff60a4039d24c6ba2800025bae3503392003ffffff61d1dd9efccffb38000256b0da7204a003ffffff62fd38edca014988000251be4062eeb003ffffff64261ae893253ce800024cd615b3673003ffffff654c88c7ebe818f800024bd0a18f6e1003ffffff667102dca9a1824800025a1065e82e2003ffffff679f7b03849e630800025517605e361003ffffff68ca098d7d4dc9a8000251354c4e9cf003ffffff69f224ca197b957 (Nat.shiftLeft 0x6331ea6b003fffffddeb17a71c49ea3180005dfba81891c0003fffffde1a20f94261726f80005d32f374d195003fffffde48baf24d9488ed80005d1ec908bcc2003fffffde77252f3af49d6b80005d5bf59eebf4003fffffdea5e8c6f3b485dd80005decbe602105003fffffded4ef18300ddfe880005d2452a9ce2f003fffffdf0381c180d0e44980005c5d2dee8419003fffffdf31b0bed53efd0280005b9821d51dc0003fffffdf5f7d4d7b4e8b8b80005ad43d3086ad003fffffdf8ce7c94d5a796280005a1234cd0f24003fffffdfb9f15f945ee1b6800059af16a9d7c9003fffffdfe6ae491878a0a680005a19254fb877003fffffe013d6148fe0184680005a99adea6200003fffffe0410c59af1b466780005a1e20b0a1c9003fffffe06e3196d259ff6e8000595dc4e362dd003fffffe09ae0f1353f7fb08000589f01d703ee003fffffe0c730e909e05d8980005893165ef856003fffffe0f3554db0931539800058aafe984a04003fffffe11fd032415bf1de800057edc4acba2b003fffffe14bc78f55a146de800057322aa14efd003fffffe177611ae0ede1df80005678183089e9003fffffe1a29d9c32b7e1bf8000572d86e153d1003fffffe1ce2aaa195451b18000568b43d5e96d003fffffe1f9797ca6ca1fb3800055d2ab894ad6003fffffe2246346389bc27a8000566108ef8991003fffffe24f7d783ca8856e800055e8ab19d110003fffffe27a87a6e387c29c800055317834adc4003fffffe2a520d56e40ec7d8000547bd1ad7f4c003fffffe2cf5f2fb40375da800053d2d5608048003fffffe2f944b6193072c1800054998b8bb74a003fffffe323961c49895c89800053e53ade9e11003fffffe34d8929d797603d800053326533b476003fffffe37722cb9c7f482e80005281076f4a3e003fffffe3a063bd8d1be42a800051e120ea502c003fffffe3c94ecb51ddf4ec800052a6a490307a003fffffe3f2a854f143b8ea800052793dd78fd9003fffffe41bc317a270a72f800052caa1d099f0003fffffe4454a9c962b3a108000521a45ecc79e003fffffe46e582c38778e3d8000516b63cb1502003fffffe4970e4bae8ce0c3800050bdf49db633003fffffe4bf6db0cbe97e61800050121563a81c003fffffe4e7772825667c2a80004f6762ef8a9d003fffffe50f2b2fc827e24f80004ebe369e8c57003fffffe5368ab502e5d60880004e1678a6f219003fffffe55d96588279f4a680004e1c6a285d62003fffffe5847e9ad7a10f8c80004e4c6dc21129003fffffe5abcae55ff72a9380004e8a52b68a52003fffffe5d2ea399fafa6eb80004e80f7da8fd5003fffffe5fa5074ad37415880004dd9dc6b483c003fffffe6213dc8bd3c605380004d341f928997003fffffe647d83d8904816880004c8fc5c83081003fffffe66e208662b42a9380004becc86659d5003fffffe694174dd7ba416f80004c973d88514d003fffffe6ba4f84c5def8b580004c29ec903646003fffffe6e0775ffa43f15e80004b87d8c6a816003fffffe7063bb07479f0d880004ae71c7ab5d3003fffffe72bafa0166eab2980004b9f4895ed1b003fffffe7516f60be3321eb80004b2821c7bbbc003fffffe77712bf7ead71d680004a883df836f1003fffffe79c573ee2e17bc7800049e9ace52bef003fffffe7c14c76c23e6a4f8000494c6f79545e003fffffe7e5f30f1a6c41b2800048b07b931654003fffffe80a4bacaa24567a80004815d5c197a1003fffffe82e56f67d1daa038000477c77ac0174003fffffe8521590785dfbfc800046e45e92630a003fffffe875881d13b6b2498000464d87cd75bd003fffffe898af3baec7ddc1800045b7ed0039e7003fffffe8bb8b8c13799c0b800045238f366fe6003fffffe8de1daea5dbaa04800044906f925e89003fffffe90066409df78295800043feacd21e5a003fffffe92265f0472231a48000436dd16ae176003fffffe9441d1f3d793930800044475ce12389003fffffe966368c5bd7d46f800043cc8021740f003fffffe98826554651f8e68000433c48a3cb83003fffffe9a9c4d1830df21c800042ad3f00caa4003fffffe9cb1bc82d5798928000429b9713732b003fffffe9ec46c7fbddee35800043109092af79003fffffea0df20d77592dad80004281f8068da6003fffffea2f335ff6b618b880004363156286ed003fffffea50dccfde7509a5800042e3e2d8e049003fffffea72561c01474f5680004255b59f07e5003fffffea93814ca1fa03f3800041c8b9119d0f003fffffeab465fe386aa305800041597c4a66be003fffffead508189980d34f8000422fea241f25003fffffeaf62b30d2c15ba8800041a349feee21003fffffeb16fd2c1a360ffb800041f11b0d58b2003fffffeb37cef7dc0eb0b9800042096b5e7962003fffffeb58fa401b31089d8000417d51b63f0b003fffffeb79b93c9e12667a800040f219cefa87003fffffeb9a328a13eca2608000406829c79b5f003fffffebba66f1505b076a800040760992e323003fffffebda7c6d1cc03048800040d39405941f003fffffebfb0bcd7703b3e680004049dab40130003fffffec1b30fff6cd0b0480003fc16193a434003fffffec3b1201cc46350b80003f3a056524a6003fffffec5aaf54db0a95ab80003eb3eac222cf003fffffec7a0999c0d47ed680003e2ea57683c6003fffffec992129f304b4a980003daa9d0e64ec003fffffecb7f6c89f95f14380003d27abe400ff003fffffecd68aee0849adb080003ca5d36b07a9003fffffecf4de26887b52fd80003c250d992021003fffffed12f0f9977125ee80003c34bcf652fb003fffff 16384)) (Nat.shiftLeft 0x80007d6eac561295003fffffca84ab99b821765b80007dbcee7d9eb2003fffffcac371a3a63c9dc580007d05cbfb9322003fffffcb020d0b1d56159380007c3afdbafea4003fffffcb4018461d3a977180007c7d3575b07e003fffffcb7e6a5c888417b380007bb7d48bfe36003fffffcbbc32d758d6c1f280007bf6dd326696003fffffcbfa42e5d4807c2880007c3d016d2f91003fffffcc384e37afd4850d80007b70b6703402003fffffcc7619e86394850380007ba710808ebd003fffffccb3d7072d23a39a80007aed6aff1ed6003fffffccf164278c4ecfc980007b05ccd3ff4e003fffffcd2ecae325c494d680007a6b9be8efa3003fffffcd6c1cadb34f761f8000796309aa364e003fffffcda8cef1aa443a53800079c6e5c8d016003fffffcde5a547a98c6963800078e806b98259003fffffce222669e0d481848000790d551dc97a003fffffce5e9252dbe5a3af800078df5f30fee1003fffffce9b00aca6fec68a800079d6d6be2ff6003fffffced7e5cd29c3e3cb800079861e1e9094003fffffcf14cb2cea0d49f78000787f9595b836003fffffcf510b73b62e4dc68000777baadd9b6e003fffffcf8cc9faf798c6f3800077bd69201174003fffffcfc8929776c3e85b80007708979093da003fffffd0042ce27a5764ca800076d26037ff32003fffffd03f7336ee3019508000769855611451003fffffd07ae2a55b67fd6e80007598bd56af71003fffffd0b5afb1861c872e8000749b455b74f3003fffffd0effe021199538b8000739fdb8f4f93003fffffd129cea2dfb3cae8800072a6ae6482e7003fffffd16322a4fe1e97a58000733595751c1b003fffffd19cb86106c1e2ee800072d1780f942c003fffffd1d605d8e9518458800073b25e04ac8f003fffffd20fdb99d573ac7c80007375e7c82b54003fffffd249b9ee0e0455ce800073da154d82ff003fffffd283963d821df98b800073136c7734af003fffffd2bd306e894621b58000721bcbec997a003fffffd2f63efbc1b88192800071269e40cece003fffffd32ed2f0594092f880007032bc453fee003fffffd366ecc2d256eff580006f41445345d0003fffffd39e8e08023f7a0180006fb8252b35e1003fffffd3d65b90096338bb80006ef016fca356003fffffd40de1d07223c0c580006e01708a6729003fffffd444e329297a58c380006d14c4fe3e23003fffffd47b6e2abcfd95e080006cdd3f831b78003fffffd4b1b950b05cc9d780006da64586049d003fffffd4e88c4249e2b36080006d7025b7d9d0003fffffd51f68333a4f24df80006d9ee63d2cb0003fffffd556197b6722aa1680006d270e42fa41003fffffd58ccb4d7f42242280006c3c85e941bb003fffffd5c2ea2c3eb8dc6a80006cbc5d48cd7f003fffffd5f93b955419d83280006d74bd1b1c15003fffffd62ffabc78f2367d80006c9a4f7581b2003fffffd6664edc0fc4af3680006bcaea01f735003fffffd69c2c16440f6bf580006c569a72df68003fffffd6d2606a57a25b4780006b6e20202a09003fffffd70817f07e4cf8d180006ab3bcb4d30d003fffffd73d642b2959fd5a80006b2f13bbc5c9003fffffd7730a17335df9fb80006a4921efe73d003fffffd7a82f1e9a04d5ef80006987be741cfb003fffffd7dce795ef51bfa680006a0eeaaaeef0003fffffd811fb3be38889b38000692b7f4cef1a003fffffd84691672642ee0480006849a387a41b003fffffd87ab6a43f86b2e180006769eb3d07a7003fffffd8ae6c33f35a3b2c8000668c324952a9003fffffd8e1b2dd63dbcbf48000671026a060cf003fffffd9152b2d30ae5347800067a417af7835003fffffd948f6586cfc652b8000670c0ea7f711003fffffd97c920ec96dc4228000662f77b57512003fffffd9afaa58f123b031800066346a12508f003fffffd9e2a0666c0d653c80006604394789c8003fffffda15c6a18a0ceed1800065b33981a54f003fffffda487fe85b5f5ef5800066331ae57bda003fffffda7ba1299376e2d98000668a7ecbb678003fffffdaaeffd4f0c5897b800065aeccfca32d003fffffdae1d7abba6496368000664d40b99c3d003fffffdb14f701467bbedd800065848c52bdf4003fffffdb47c0385b201621800064aba113e70e003fffffdb7a169474991499800063d3f68daceb003fffffdbac00f555eaabad800062fe562b86ca003fffffdbdd80a9e2de335d8000622abc8a85a9003fffffdc0e969033f6595e800061587523904e003fffffdc3f4335e029a833800061dfc26efd71003fffffdc70216c8a76a72c800061406baea6fb003fffffdca0d301618911c5800060701ed5f9e1003fffffdcd10b747b06e4c680005fa1d08e7230003fffffdd00dce0dd1cb1ff80005ed53d3775ed003fffffdd3048026db29d8980005e0a5d719a00003fffffdd5f4db2fb46a1ea80005d4171818371003fffffdd8deeec2ff68f5180005d0cee42e242003fffffddbc52a33b0d492a80005d5a 32768))
def lastLoV_q95 : ℕ := 77371248584190777517284606
def lastHiV_q95 : ℕ := 77371248588605211537549224

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 31 7 72 regW39 lastLoV_q95 lastHiV_q95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 31 7 72 regW39 loLineW_q95 hiLineW_q95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 31 7 72 regW39 loLineW_q95 hiLineW_q95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 31 7 72 regW39 loLineW_q95 hiLineW_q95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 31 7 72 regW39 loLineW_q95 hiLineW_q95 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 31 7 72 regW39 loLineW_q95 hiLineW_q95 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q95 : LinSpec 95 31 7 loLineW_q95 hiLineW_q95 lastLoV_q95 lastHiV_q95 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 95) (qMulV := 1) (cMulV := 1) (E := 31) (E0 := 7) (phi := 72)
    (regW := regW39) (loLineW := loLineW_q95) (hiLineW := hiLineW_q95) (lastLoV := lastLoV_q95) (lastHiV := lastHiV_q95)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

end Q95
end
end O08DMod95
