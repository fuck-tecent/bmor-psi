import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K35
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K33
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K36
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K37
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K27
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K34
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K25
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99x3
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
section
noncomputable section
namespace CutSound.LowU91
open CutSound.Word
def p91 : BridgeU.ParamsU :=
  ⟨91, 1399990, ThrQ91.P, 81, 30, 29, 10, 7, 536870912, 50319, 603733, 82182, 370622, Pilot.LinT.t91,
   Pilot.Nd91.cs, Pilot.Nd91.bss, Pilot.Nd91.ms, Pilot.Nd91.src1, Pilot.Nd91.srcs, Pilot.Th91.tlWf, Pilot.Th91.thWf⟩
instance nz91 : NeZero p91.q := ⟨by decide⟩
theorem hq91 : p91.q ∣ LogShort.wheel := UW91.dvd91
theorem hR91 : ClassQ.resB p91.t p91.q = true := UW91.res91
theorem hC91 : OrdQD.Cov p91.P.R Node.cap p91.a0 p91.n1 := Glue91.WC91.cov
theorem ha091 : 1 ≤ p91.a0 := by decide
theorem hbs91 : ∀ i < 6, p91.bss.getD i 0 = ULink.ub p91.a0 (i + 2) := by decide +kernel
theorem hm91 : ChainUW.ULen 489688 407506 325324 243143 160960 78779 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hmk91 : ∀ i < 6, [489688, 407506, 325324, 243143, 160960, 78779].getD i 0 = p91.ms.getD i 0 := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem plan91 : BridgeU.PlanU p91 where
  hJ0 := by decide +kernel
  hG := by decide +kernel
  hst := by decide +kernel
  hst5 := by decide +kernel
  hcov := by decide +kernel
  hmono := by decide +kernel
  htop := by decide +kernel
  h3 := by decide +kernel
  h16 := by decide +kernel
  hTW := by decide +kernel
  hw := by decide +kernel
  hB := by decide +kernel
  hbeta := by decide +kernel
  hbc := by decide +kernel
  hcm := by decide +kernel
  h1W := by decide +kernel
  hN := by decide +kernel
  hJ1 := by decide +kernel
  hJd := by decide +kernel
  orth := by decide +kernel
  hsl0 := by decide +kernel
  hb0 := by decide +kernel
  hb1 := by decide +kernel
  hch0 := by decide +kernel
  hch1 := by decide +kernel
  hsrc := by decide +kernel
  hsrc1 := by decide +kernel
  ress := by decide +kernel
def sideB (g off gb : ℕ) (xs : List ℕ) : Bool :=
  decide (g < 1) && decide (PagesQ9.gBase ThrQ91.P g + off = gb) &&
    decide (PagesQ9.gBase ThrQ91.P g + off + 2 ^ 10 ≤ 50319) && decide (xs.length = 6) &&
    xs.all (fun x => decide (x < 72))
theorem ck (g off : ℕ) {gb : ℕ} {xs : List ℕ}
    (hok : Pilot.NodesLU.chkG 81 30 10 7 536870912 50319 603733 82182 370622 Pilot.LinT.t91 Pilot.Nd91.cs
      Pilot.Nd91.bss Pilot.Nd91.src1 Pilot.Nd91.srcs gb xs (Pilot.CheckP.fldAt (96 * off) 97824 (p91.tlW g))
      (Pilot.CheckP.fldAt (96 * off) 97824 (p91.thW g)) = true)
    (hs : sideB g off gb xs = true) : BridgeU.ChkOK p91 (UNd.mkW p91 g off xs) := by
  simp only [sideB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hg, hgb⟩, hfit⟩, hlen⟩, hx⟩ := hs
  subst hgb
  have hnc : p91.t.nc = 72 := by decide +kernel
  exact UNd.chkOK_mkW p91 hok hg hfit fun s hs6 => by
    rw [hnc]
    exact hx _ (UWordF.getD_mem xs s (by rw [hlen]; exact hs6))
def s0 : List ℕ := [0, 1, 2, 3, 4, 5]
def s1 : List ℕ := [6, 7, 8, 9, 10, 11]
def s2 : List ℕ := [12, 13, 14, 15, 16, 17]
def s3 : List ℕ := [18, 19, 20, 21, 22, 23]
def s4 : List ℕ := [24, 25, 26, 27, 28, 29]
def s5 : List ℕ := [30, 31, 32, 33, 34, 35]
def s6 : List ℕ := [36, 37, 38, 39, 40, 41]
def s7 : List ℕ := [42, 43, 44, 45, 46, 47]
def s8 : List ℕ := [48, 49, 50, 51, 52, 53]
def s9 : List ℕ := [54, 55, 56, 57, 58, 59]
def s10 : List ℕ := [60, 61, 62, 63, 64, 65]
def s11 : List ℕ := [66, 67, 68, 69, 70, 71]
def sls : List (List ℕ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
def offs : ℕ → List ℕ
  | 0 => [0, 1019, 2038, 3057, 4076, 5095, 6114, 7133, 8152, 9171, 10190, 11209, 12228, 13247, 14266, 15285,
      16304, 17323, 18342, 19361, 20380, 21399, 22418, 23437, 24456, 25475, 26494, 27513, 28532, 29551, 30570,
      31589, 32608, 33627, 34646, 35665, 36684, 37703, 38722, 39741, 40760, 41779, 42798, 43817, 44836, 45855,
      46874, 47893, 48912, 49295]
  | _ => []
abbrev mw (g off : ℕ) (xs : List ℕ) : BridgeU.ChkU := UNd.mkW p91 g off xs
def win (off : ℕ) : List BridgeU.ChkU :=
  [mw 0 off s0, mw 0 off s1, mw 0 off s2, mw 0 off s3, mw 0 off s4, mw 0 off s5, mw 0 off s6, mw 0 off s7,
   mw 0 off s8, mw 0 off s9, mw 0 off s10, mw 0 off s11]
theorem cw0 : ∀ w ∈ win 0, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 0 Pilot.Nd91.chkU0_0_0 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_1 (by decide),
    ck 0 0 Pilot.Nd91.chkU0_0_2 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_3 (by decide),
    ck 0 0 Pilot.Nd91.chkU0_0_4 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_5 (by decide),
    ck 0 0 Pilot.Nd91.chkU0_0_6 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_7 (by decide),
    ck 0 0 Pilot.Nd91.chkU0_0_8 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_9 (by decide),
    ck 0 0 Pilot.Nd91.chkU0_0_10 (by decide), ck 0 0 Pilot.Nd91.chkU0_0_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw1 : ∀ w ∈ win 1019, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 1019 Pilot.Nd91.chkU0_1_0 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_1 (by decide),
    ck 0 1019 Pilot.Nd91.chkU0_1_2 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_3 (by decide),
    ck 0 1019 Pilot.Nd91.chkU0_1_4 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_5 (by decide),
    ck 0 1019 Pilot.Nd91.chkU0_1_6 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_7 (by decide),
    ck 0 1019 Pilot.Nd91.chkU0_1_8 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_9 (by decide),
    ck 0 1019 Pilot.Nd91.chkU0_1_10 (by decide), ck 0 1019 Pilot.Nd91.chkU0_1_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw2 : ∀ w ∈ win 2038, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 2038 Pilot.Nd91.chkU0_2_0 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_1 (by decide),
    ck 0 2038 Pilot.Nd91.chkU0_2_2 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_3 (by decide),
    ck 0 2038 Pilot.Nd91.chkU0_2_4 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_5 (by decide),
    ck 0 2038 Pilot.Nd91.chkU0_2_6 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_7 (by decide),
    ck 0 2038 Pilot.Nd91.chkU0_2_8 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_9 (by decide),
    ck 0 2038 Pilot.Nd91.chkU0_2_10 (by decide), ck 0 2038 Pilot.Nd91.chkU0_2_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw3 : ∀ w ∈ win 3057, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 3057 Pilot.Nd91.chkU0_3_0 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_1 (by decide),
    ck 0 3057 Pilot.Nd91.chkU0_3_2 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_3 (by decide),
    ck 0 3057 Pilot.Nd91.chkU0_3_4 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_5 (by decide),
    ck 0 3057 Pilot.Nd91.chkU0_3_6 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_7 (by decide),
    ck 0 3057 Pilot.Nd91.chkU0_3_8 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_9 (by decide),
    ck 0 3057 Pilot.Nd91.chkU0_3_10 (by decide), ck 0 3057 Pilot.Nd91.chkU0_3_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw4 : ∀ w ∈ win 4076, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 4076 Pilot.Nd91.chkU0_4_0 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_1 (by decide),
    ck 0 4076 Pilot.Nd91.chkU0_4_2 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_3 (by decide),
    ck 0 4076 Pilot.Nd91.chkU0_4_4 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_5 (by decide),
    ck 0 4076 Pilot.Nd91.chkU0_4_6 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_7 (by decide),
    ck 0 4076 Pilot.Nd91.chkU0_4_8 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_9 (by decide),
    ck 0 4076 Pilot.Nd91.chkU0_4_10 (by decide), ck 0 4076 Pilot.Nd91.chkU0_4_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw5 : ∀ w ∈ win 5095, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 5095 Pilot.Nd91.chkU0_5_0 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_1 (by decide),
    ck 0 5095 Pilot.Nd91.chkU0_5_2 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_3 (by decide),
    ck 0 5095 Pilot.Nd91.chkU0_5_4 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_5 (by decide),
    ck 0 5095 Pilot.Nd91.chkU0_5_6 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_7 (by decide),
    ck 0 5095 Pilot.Nd91.chkU0_5_8 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_9 (by decide),
    ck 0 5095 Pilot.Nd91.chkU0_5_10 (by decide), ck 0 5095 Pilot.Nd91.chkU0_5_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw6 : ∀ w ∈ win 6114, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 6114 Pilot.Nd91.chkU0_6_0 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_1 (by decide),
    ck 0 6114 Pilot.Nd91.chkU0_6_2 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_3 (by decide),
    ck 0 6114 Pilot.Nd91.chkU0_6_4 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_5 (by decide),
    ck 0 6114 Pilot.Nd91.chkU0_6_6 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_7 (by decide),
    ck 0 6114 Pilot.Nd91.chkU0_6_8 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_9 (by decide),
    ck 0 6114 Pilot.Nd91.chkU0_6_10 (by decide), ck 0 6114 Pilot.Nd91.chkU0_6_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw7 : ∀ w ∈ win 7133, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 7133 Pilot.Nd91.chkU0_7_0 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_1 (by decide),
    ck 0 7133 Pilot.Nd91.chkU0_7_2 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_3 (by decide),
    ck 0 7133 Pilot.Nd91.chkU0_7_4 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_5 (by decide),
    ck 0 7133 Pilot.Nd91.chkU0_7_6 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_7 (by decide),
    ck 0 7133 Pilot.Nd91.chkU0_7_8 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_9 (by decide),
    ck 0 7133 Pilot.Nd91.chkU0_7_10 (by decide), ck 0 7133 Pilot.Nd91.chkU0_7_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw8 : ∀ w ∈ win 8152, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 8152 Pilot.Nd91.chkU0_8_0 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_1 (by decide),
    ck 0 8152 Pilot.Nd91.chkU0_8_2 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_3 (by decide),
    ck 0 8152 Pilot.Nd91.chkU0_8_4 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_5 (by decide),
    ck 0 8152 Pilot.Nd91.chkU0_8_6 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_7 (by decide),
    ck 0 8152 Pilot.Nd91.chkU0_8_8 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_9 (by decide),
    ck 0 8152 Pilot.Nd91.chkU0_8_10 (by decide), ck 0 8152 Pilot.Nd91.chkU0_8_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw9 : ∀ w ∈ win 9171, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 9171 Pilot.Nd91.chkU0_9_0 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_1 (by decide),
    ck 0 9171 Pilot.Nd91.chkU0_9_2 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_3 (by decide),
    ck 0 9171 Pilot.Nd91.chkU0_9_4 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_5 (by decide),
    ck 0 9171 Pilot.Nd91.chkU0_9_6 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_7 (by decide),
    ck 0 9171 Pilot.Nd91.chkU0_9_8 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_9 (by decide),
    ck 0 9171 Pilot.Nd91.chkU0_9_10 (by decide), ck 0 9171 Pilot.Nd91.chkU0_9_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw10 : ∀ w ∈ win 10190, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 10190 Pilot.Nd91.chkU0_10_0 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_1 (by decide),
    ck 0 10190 Pilot.Nd91.chkU0_10_2 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_3 (by decide),
    ck 0 10190 Pilot.Nd91.chkU0_10_4 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_5 (by decide),
    ck 0 10190 Pilot.Nd91.chkU0_10_6 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_7 (by decide),
    ck 0 10190 Pilot.Nd91.chkU0_10_8 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_9 (by decide),
    ck 0 10190 Pilot.Nd91.chkU0_10_10 (by decide), ck 0 10190 Pilot.Nd91.chkU0_10_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw11 : ∀ w ∈ win 11209, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 11209 Pilot.Nd91.chkU0_11_0 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_1 (by decide),
    ck 0 11209 Pilot.Nd91.chkU0_11_2 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_3 (by decide),
    ck 0 11209 Pilot.Nd91.chkU0_11_4 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_5 (by decide),
    ck 0 11209 Pilot.Nd91.chkU0_11_6 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_7 (by decide),
    ck 0 11209 Pilot.Nd91.chkU0_11_8 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_9 (by decide),
    ck 0 11209 Pilot.Nd91.chkU0_11_10 (by decide), ck 0 11209 Pilot.Nd91.chkU0_11_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw12 : ∀ w ∈ win 12228, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 12228 Pilot.Nd91.chkU0_12_0 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_1 (by decide),
    ck 0 12228 Pilot.Nd91.chkU0_12_2 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_3 (by decide),
    ck 0 12228 Pilot.Nd91.chkU0_12_4 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_5 (by decide),
    ck 0 12228 Pilot.Nd91.chkU0_12_6 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_7 (by decide),
    ck 0 12228 Pilot.Nd91.chkU0_12_8 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_9 (by decide),
    ck 0 12228 Pilot.Nd91.chkU0_12_10 (by decide), ck 0 12228 Pilot.Nd91.chkU0_12_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw13 : ∀ w ∈ win 13247, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 13247 Pilot.Nd91.chkU0_13_0 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_1 (by decide),
    ck 0 13247 Pilot.Nd91.chkU0_13_2 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_3 (by decide),
    ck 0 13247 Pilot.Nd91.chkU0_13_4 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_5 (by decide),
    ck 0 13247 Pilot.Nd91.chkU0_13_6 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_7 (by decide),
    ck 0 13247 Pilot.Nd91.chkU0_13_8 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_9 (by decide),
    ck 0 13247 Pilot.Nd91.chkU0_13_10 (by decide), ck 0 13247 Pilot.Nd91.chkU0_13_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw14 : ∀ w ∈ win 14266, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 14266 Pilot.Nd91.chkU0_14_0 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_1 (by decide),
    ck 0 14266 Pilot.Nd91.chkU0_14_2 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_3 (by decide),
    ck 0 14266 Pilot.Nd91.chkU0_14_4 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_5 (by decide),
    ck 0 14266 Pilot.Nd91.chkU0_14_6 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_7 (by decide),
    ck 0 14266 Pilot.Nd91.chkU0_14_8 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_9 (by decide),
    ck 0 14266 Pilot.Nd91.chkU0_14_10 (by decide), ck 0 14266 Pilot.Nd91.chkU0_14_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw15 : ∀ w ∈ win 15285, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 15285 Pilot.Nd91.chkU0_15_0 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_1 (by decide),
    ck 0 15285 Pilot.Nd91.chkU0_15_2 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_3 (by decide),
    ck 0 15285 Pilot.Nd91.chkU0_15_4 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_5 (by decide),
    ck 0 15285 Pilot.Nd91.chkU0_15_6 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_7 (by decide),
    ck 0 15285 Pilot.Nd91.chkU0_15_8 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_9 (by decide),
    ck 0 15285 Pilot.Nd91.chkU0_15_10 (by decide), ck 0 15285 Pilot.Nd91.chkU0_15_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw16 : ∀ w ∈ win 16304, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 16304 Pilot.Nd91.chkU0_16_0 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_1 (by decide),
    ck 0 16304 Pilot.Nd91.chkU0_16_2 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_3 (by decide),
    ck 0 16304 Pilot.Nd91.chkU0_16_4 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_5 (by decide),
    ck 0 16304 Pilot.Nd91.chkU0_16_6 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_7 (by decide),
    ck 0 16304 Pilot.Nd91.chkU0_16_8 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_9 (by decide),
    ck 0 16304 Pilot.Nd91.chkU0_16_10 (by decide), ck 0 16304 Pilot.Nd91.chkU0_16_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw17 : ∀ w ∈ win 17323, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 17323 Pilot.Nd91.chkU0_17_0 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_1 (by decide),
    ck 0 17323 Pilot.Nd91.chkU0_17_2 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_3 (by decide),
    ck 0 17323 Pilot.Nd91.chkU0_17_4 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_5 (by decide),
    ck 0 17323 Pilot.Nd91.chkU0_17_6 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_7 (by decide),
    ck 0 17323 Pilot.Nd91.chkU0_17_8 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_9 (by decide),
    ck 0 17323 Pilot.Nd91.chkU0_17_10 (by decide), ck 0 17323 Pilot.Nd91.chkU0_17_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw18 : ∀ w ∈ win 18342, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 18342 Pilot.Nd91.chkU0_18_0 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_1 (by decide),
    ck 0 18342 Pilot.Nd91.chkU0_18_2 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_3 (by decide),
    ck 0 18342 Pilot.Nd91.chkU0_18_4 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_5 (by decide),
    ck 0 18342 Pilot.Nd91.chkU0_18_6 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_7 (by decide),
    ck 0 18342 Pilot.Nd91.chkU0_18_8 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_9 (by decide),
    ck 0 18342 Pilot.Nd91.chkU0_18_10 (by decide), ck 0 18342 Pilot.Nd91.chkU0_18_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw19 : ∀ w ∈ win 19361, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 19361 Pilot.Nd91.chkU0_19_0 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_1 (by decide),
    ck 0 19361 Pilot.Nd91.chkU0_19_2 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_3 (by decide),
    ck 0 19361 Pilot.Nd91.chkU0_19_4 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_5 (by decide),
    ck 0 19361 Pilot.Nd91.chkU0_19_6 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_7 (by decide),
    ck 0 19361 Pilot.Nd91.chkU0_19_8 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_9 (by decide),
    ck 0 19361 Pilot.Nd91.chkU0_19_10 (by decide), ck 0 19361 Pilot.Nd91.chkU0_19_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw20 : ∀ w ∈ win 20380, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 20380 Pilot.Nd91.chkU0_20_0 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_1 (by decide),
    ck 0 20380 Pilot.Nd91.chkU0_20_2 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_3 (by decide),
    ck 0 20380 Pilot.Nd91.chkU0_20_4 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_5 (by decide),
    ck 0 20380 Pilot.Nd91.chkU0_20_6 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_7 (by decide),
    ck 0 20380 Pilot.Nd91.chkU0_20_8 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_9 (by decide),
    ck 0 20380 Pilot.Nd91.chkU0_20_10 (by decide), ck 0 20380 Pilot.Nd91.chkU0_20_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw21 : ∀ w ∈ win 21399, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 21399 Pilot.Nd91.chkU0_21_0 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_1 (by decide),
    ck 0 21399 Pilot.Nd91.chkU0_21_2 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_3 (by decide),
    ck 0 21399 Pilot.Nd91.chkU0_21_4 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_5 (by decide),
    ck 0 21399 Pilot.Nd91.chkU0_21_6 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_7 (by decide),
    ck 0 21399 Pilot.Nd91.chkU0_21_8 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_9 (by decide),
    ck 0 21399 Pilot.Nd91.chkU0_21_10 (by decide), ck 0 21399 Pilot.Nd91.chkU0_21_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw22 : ∀ w ∈ win 22418, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 22418 Pilot.Nd91.chkU0_22_0 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_1 (by decide),
    ck 0 22418 Pilot.Nd91.chkU0_22_2 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_3 (by decide),
    ck 0 22418 Pilot.Nd91.chkU0_22_4 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_5 (by decide),
    ck 0 22418 Pilot.Nd91.chkU0_22_6 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_7 (by decide),
    ck 0 22418 Pilot.Nd91.chkU0_22_8 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_9 (by decide),
    ck 0 22418 Pilot.Nd91.chkU0_22_10 (by decide), ck 0 22418 Pilot.Nd91.chkU0_22_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw23 : ∀ w ∈ win 23437, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 23437 Pilot.Nd91.chkU0_23_0 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_1 (by decide),
    ck 0 23437 Pilot.Nd91.chkU0_23_2 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_3 (by decide),
    ck 0 23437 Pilot.Nd91.chkU0_23_4 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_5 (by decide),
    ck 0 23437 Pilot.Nd91.chkU0_23_6 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_7 (by decide),
    ck 0 23437 Pilot.Nd91.chkU0_23_8 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_9 (by decide),
    ck 0 23437 Pilot.Nd91.chkU0_23_10 (by decide), ck 0 23437 Pilot.Nd91.chkU0_23_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw24 : ∀ w ∈ win 24456, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 24456 Pilot.Nd91.chkU0_24_0 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_1 (by decide),
    ck 0 24456 Pilot.Nd91.chkU0_24_2 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_3 (by decide),
    ck 0 24456 Pilot.Nd91.chkU0_24_4 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_5 (by decide),
    ck 0 24456 Pilot.Nd91.chkU0_24_6 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_7 (by decide),
    ck 0 24456 Pilot.Nd91.chkU0_24_8 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_9 (by decide),
    ck 0 24456 Pilot.Nd91.chkU0_24_10 (by decide), ck 0 24456 Pilot.Nd91.chkU0_24_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw25 : ∀ w ∈ win 25475, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 25475 Pilot.Nd91.chkU0_25_0 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_1 (by decide),
    ck 0 25475 Pilot.Nd91.chkU0_25_2 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_3 (by decide),
    ck 0 25475 Pilot.Nd91.chkU0_25_4 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_5 (by decide),
    ck 0 25475 Pilot.Nd91.chkU0_25_6 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_7 (by decide),
    ck 0 25475 Pilot.Nd91.chkU0_25_8 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_9 (by decide),
    ck 0 25475 Pilot.Nd91.chkU0_25_10 (by decide), ck 0 25475 Pilot.Nd91.chkU0_25_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw26 : ∀ w ∈ win 26494, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 26494 Pilot.Nd91.chkU0_26_0 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_1 (by decide),
    ck 0 26494 Pilot.Nd91.chkU0_26_2 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_3 (by decide),
    ck 0 26494 Pilot.Nd91.chkU0_26_4 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_5 (by decide),
    ck 0 26494 Pilot.Nd91.chkU0_26_6 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_7 (by decide),
    ck 0 26494 Pilot.Nd91.chkU0_26_8 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_9 (by decide),
    ck 0 26494 Pilot.Nd91.chkU0_26_10 (by decide), ck 0 26494 Pilot.Nd91.chkU0_26_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw27 : ∀ w ∈ win 27513, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 27513 Pilot.Nd91.chkU0_27_0 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_1 (by decide),
    ck 0 27513 Pilot.Nd91.chkU0_27_2 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_3 (by decide),
    ck 0 27513 Pilot.Nd91.chkU0_27_4 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_5 (by decide),
    ck 0 27513 Pilot.Nd91.chkU0_27_6 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_7 (by decide),
    ck 0 27513 Pilot.Nd91.chkU0_27_8 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_9 (by decide),
    ck 0 27513 Pilot.Nd91.chkU0_27_10 (by decide), ck 0 27513 Pilot.Nd91.chkU0_27_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw28 : ∀ w ∈ win 28532, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 28532 Pilot.Nd91.chkU0_28_0 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_1 (by decide),
    ck 0 28532 Pilot.Nd91.chkU0_28_2 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_3 (by decide),
    ck 0 28532 Pilot.Nd91.chkU0_28_4 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_5 (by decide),
    ck 0 28532 Pilot.Nd91.chkU0_28_6 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_7 (by decide),
    ck 0 28532 Pilot.Nd91.chkU0_28_8 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_9 (by decide),
    ck 0 28532 Pilot.Nd91.chkU0_28_10 (by decide), ck 0 28532 Pilot.Nd91.chkU0_28_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw29 : ∀ w ∈ win 29551, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 29551 Pilot.Nd91.chkU0_29_0 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_1 (by decide),
    ck 0 29551 Pilot.Nd91.chkU0_29_2 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_3 (by decide),
    ck 0 29551 Pilot.Nd91.chkU0_29_4 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_5 (by decide),
    ck 0 29551 Pilot.Nd91.chkU0_29_6 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_7 (by decide),
    ck 0 29551 Pilot.Nd91.chkU0_29_8 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_9 (by decide),
    ck 0 29551 Pilot.Nd91.chkU0_29_10 (by decide), ck 0 29551 Pilot.Nd91.chkU0_29_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw30 : ∀ w ∈ win 30570, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 30570 Pilot.Nd91.chkU0_30_0 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_1 (by decide),
    ck 0 30570 Pilot.Nd91.chkU0_30_2 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_3 (by decide),
    ck 0 30570 Pilot.Nd91.chkU0_30_4 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_5 (by decide),
    ck 0 30570 Pilot.Nd91.chkU0_30_6 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_7 (by decide),
    ck 0 30570 Pilot.Nd91.chkU0_30_8 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_9 (by decide),
    ck 0 30570 Pilot.Nd91.chkU0_30_10 (by decide), ck 0 30570 Pilot.Nd91.chkU0_30_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw31 : ∀ w ∈ win 31589, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 31589 Pilot.Nd91.chkU0_31_0 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_1 (by decide),
    ck 0 31589 Pilot.Nd91.chkU0_31_2 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_3 (by decide),
    ck 0 31589 Pilot.Nd91.chkU0_31_4 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_5 (by decide),
    ck 0 31589 Pilot.Nd91.chkU0_31_6 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_7 (by decide),
    ck 0 31589 Pilot.Nd91.chkU0_31_8 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_9 (by decide),
    ck 0 31589 Pilot.Nd91.chkU0_31_10 (by decide), ck 0 31589 Pilot.Nd91.chkU0_31_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw32 : ∀ w ∈ win 32608, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 32608 Pilot.Nd91.chkU0_32_0 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_1 (by decide),
    ck 0 32608 Pilot.Nd91.chkU0_32_2 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_3 (by decide),
    ck 0 32608 Pilot.Nd91.chkU0_32_4 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_5 (by decide),
    ck 0 32608 Pilot.Nd91.chkU0_32_6 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_7 (by decide),
    ck 0 32608 Pilot.Nd91.chkU0_32_8 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_9 (by decide),
    ck 0 32608 Pilot.Nd91.chkU0_32_10 (by decide), ck 0 32608 Pilot.Nd91.chkU0_32_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw33 : ∀ w ∈ win 33627, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 33627 Pilot.Nd91.chkU0_33_0 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_1 (by decide),
    ck 0 33627 Pilot.Nd91.chkU0_33_2 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_3 (by decide),
    ck 0 33627 Pilot.Nd91.chkU0_33_4 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_5 (by decide),
    ck 0 33627 Pilot.Nd91.chkU0_33_6 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_7 (by decide),
    ck 0 33627 Pilot.Nd91.chkU0_33_8 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_9 (by decide),
    ck 0 33627 Pilot.Nd91.chkU0_33_10 (by decide), ck 0 33627 Pilot.Nd91.chkU0_33_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw34 : ∀ w ∈ win 34646, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 34646 Pilot.Nd91.chkU0_34_0 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_1 (by decide),
    ck 0 34646 Pilot.Nd91.chkU0_34_2 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_3 (by decide),
    ck 0 34646 Pilot.Nd91.chkU0_34_4 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_5 (by decide),
    ck 0 34646 Pilot.Nd91.chkU0_34_6 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_7 (by decide),
    ck 0 34646 Pilot.Nd91.chkU0_34_8 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_9 (by decide),
    ck 0 34646 Pilot.Nd91.chkU0_34_10 (by decide), ck 0 34646 Pilot.Nd91.chkU0_34_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw35 : ∀ w ∈ win 35665, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 35665 Pilot.Nd91.chkU0_35_0 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_1 (by decide),
    ck 0 35665 Pilot.Nd91.chkU0_35_2 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_3 (by decide),
    ck 0 35665 Pilot.Nd91.chkU0_35_4 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_5 (by decide),
    ck 0 35665 Pilot.Nd91.chkU0_35_6 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_7 (by decide),
    ck 0 35665 Pilot.Nd91.chkU0_35_8 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_9 (by decide),
    ck 0 35665 Pilot.Nd91.chkU0_35_10 (by decide), ck 0 35665 Pilot.Nd91.chkU0_35_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw36 : ∀ w ∈ win 36684, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 36684 Pilot.Nd91.chkU0_36_0 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_1 (by decide),
    ck 0 36684 Pilot.Nd91.chkU0_36_2 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_3 (by decide),
    ck 0 36684 Pilot.Nd91.chkU0_36_4 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_5 (by decide),
    ck 0 36684 Pilot.Nd91.chkU0_36_6 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_7 (by decide),
    ck 0 36684 Pilot.Nd91.chkU0_36_8 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_9 (by decide),
    ck 0 36684 Pilot.Nd91.chkU0_36_10 (by decide), ck 0 36684 Pilot.Nd91.chkU0_36_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw37 : ∀ w ∈ win 37703, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 37703 Pilot.Nd91.chkU0_37_0 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_1 (by decide),
    ck 0 37703 Pilot.Nd91.chkU0_37_2 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_3 (by decide),
    ck 0 37703 Pilot.Nd91.chkU0_37_4 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_5 (by decide),
    ck 0 37703 Pilot.Nd91.chkU0_37_6 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_7 (by decide),
    ck 0 37703 Pilot.Nd91.chkU0_37_8 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_9 (by decide),
    ck 0 37703 Pilot.Nd91.chkU0_37_10 (by decide), ck 0 37703 Pilot.Nd91.chkU0_37_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw38 : ∀ w ∈ win 38722, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 38722 Pilot.Nd91.chkU0_38_0 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_1 (by decide),
    ck 0 38722 Pilot.Nd91.chkU0_38_2 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_3 (by decide),
    ck 0 38722 Pilot.Nd91.chkU0_38_4 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_5 (by decide),
    ck 0 38722 Pilot.Nd91.chkU0_38_6 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_7 (by decide),
    ck 0 38722 Pilot.Nd91.chkU0_38_8 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_9 (by decide),
    ck 0 38722 Pilot.Nd91.chkU0_38_10 (by decide), ck 0 38722 Pilot.Nd91.chkU0_38_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw39 : ∀ w ∈ win 39741, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 39741 Pilot.Nd91.chkU0_39_0 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_1 (by decide),
    ck 0 39741 Pilot.Nd91.chkU0_39_2 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_3 (by decide),
    ck 0 39741 Pilot.Nd91.chkU0_39_4 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_5 (by decide),
    ck 0 39741 Pilot.Nd91.chkU0_39_6 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_7 (by decide),
    ck 0 39741 Pilot.Nd91.chkU0_39_8 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_9 (by decide),
    ck 0 39741 Pilot.Nd91.chkU0_39_10 (by decide), ck 0 39741 Pilot.Nd91.chkU0_39_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw40 : ∀ w ∈ win 40760, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 40760 Pilot.Nd91.chkU0_40_0 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_1 (by decide),
    ck 0 40760 Pilot.Nd91.chkU0_40_2 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_3 (by decide),
    ck 0 40760 Pilot.Nd91.chkU0_40_4 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_5 (by decide),
    ck 0 40760 Pilot.Nd91.chkU0_40_6 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_7 (by decide),
    ck 0 40760 Pilot.Nd91.chkU0_40_8 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_9 (by decide),
    ck 0 40760 Pilot.Nd91.chkU0_40_10 (by decide), ck 0 40760 Pilot.Nd91.chkU0_40_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw41 : ∀ w ∈ win 41779, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 41779 Pilot.Nd91.chkU0_41_0 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_1 (by decide),
    ck 0 41779 Pilot.Nd91.chkU0_41_2 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_3 (by decide),
    ck 0 41779 Pilot.Nd91.chkU0_41_4 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_5 (by decide),
    ck 0 41779 Pilot.Nd91.chkU0_41_6 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_7 (by decide),
    ck 0 41779 Pilot.Nd91.chkU0_41_8 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_9 (by decide),
    ck 0 41779 Pilot.Nd91.chkU0_41_10 (by decide), ck 0 41779 Pilot.Nd91.chkU0_41_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw42 : ∀ w ∈ win 42798, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 42798 Pilot.Nd91.chkU0_42_0 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_1 (by decide),
    ck 0 42798 Pilot.Nd91.chkU0_42_2 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_3 (by decide),
    ck 0 42798 Pilot.Nd91.chkU0_42_4 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_5 (by decide),
    ck 0 42798 Pilot.Nd91.chkU0_42_6 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_7 (by decide),
    ck 0 42798 Pilot.Nd91.chkU0_42_8 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_9 (by decide),
    ck 0 42798 Pilot.Nd91.chkU0_42_10 (by decide), ck 0 42798 Pilot.Nd91.chkU0_42_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw43 : ∀ w ∈ win 43817, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 43817 Pilot.Nd91.chkU0_43_0 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_1 (by decide),
    ck 0 43817 Pilot.Nd91.chkU0_43_2 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_3 (by decide),
    ck 0 43817 Pilot.Nd91.chkU0_43_4 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_5 (by decide),
    ck 0 43817 Pilot.Nd91.chkU0_43_6 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_7 (by decide),
    ck 0 43817 Pilot.Nd91.chkU0_43_8 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_9 (by decide),
    ck 0 43817 Pilot.Nd91.chkU0_43_10 (by decide), ck 0 43817 Pilot.Nd91.chkU0_43_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw44 : ∀ w ∈ win 44836, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 44836 Pilot.Nd91.chkU0_44_0 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_1 (by decide),
    ck 0 44836 Pilot.Nd91.chkU0_44_2 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_3 (by decide),
    ck 0 44836 Pilot.Nd91.chkU0_44_4 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_5 (by decide),
    ck 0 44836 Pilot.Nd91.chkU0_44_6 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_7 (by decide),
    ck 0 44836 Pilot.Nd91.chkU0_44_8 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_9 (by decide),
    ck 0 44836 Pilot.Nd91.chkU0_44_10 (by decide), ck 0 44836 Pilot.Nd91.chkU0_44_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw45 : ∀ w ∈ win 45855, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 45855 Pilot.Nd91.chkU0_45_0 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_1 (by decide),
    ck 0 45855 Pilot.Nd91.chkU0_45_2 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_3 (by decide),
    ck 0 45855 Pilot.Nd91.chkU0_45_4 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_5 (by decide),
    ck 0 45855 Pilot.Nd91.chkU0_45_6 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_7 (by decide),
    ck 0 45855 Pilot.Nd91.chkU0_45_8 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_9 (by decide),
    ck 0 45855 Pilot.Nd91.chkU0_45_10 (by decide), ck 0 45855 Pilot.Nd91.chkU0_45_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw46 : ∀ w ∈ win 46874, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 46874 Pilot.Nd91.chkU0_46_0 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_1 (by decide),
    ck 0 46874 Pilot.Nd91.chkU0_46_2 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_3 (by decide),
    ck 0 46874 Pilot.Nd91.chkU0_46_4 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_5 (by decide),
    ck 0 46874 Pilot.Nd91.chkU0_46_6 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_7 (by decide),
    ck 0 46874 Pilot.Nd91.chkU0_46_8 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_9 (by decide),
    ck 0 46874 Pilot.Nd91.chkU0_46_10 (by decide), ck 0 46874 Pilot.Nd91.chkU0_46_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw47 : ∀ w ∈ win 47893, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 47893 Pilot.Nd91.chkU0_47_0 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_1 (by decide),
    ck 0 47893 Pilot.Nd91.chkU0_47_2 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_3 (by decide),
    ck 0 47893 Pilot.Nd91.chkU0_47_4 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_5 (by decide),
    ck 0 47893 Pilot.Nd91.chkU0_47_6 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_7 (by decide),
    ck 0 47893 Pilot.Nd91.chkU0_47_8 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_9 (by decide),
    ck 0 47893 Pilot.Nd91.chkU0_47_10 (by decide), ck 0 47893 Pilot.Nd91.chkU0_47_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw48 : ∀ w ∈ win 48912, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 48912 Pilot.Nd91.chkU0_48_0 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_1 (by decide),
    ck 0 48912 Pilot.Nd91.chkU0_48_2 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_3 (by decide),
    ck 0 48912 Pilot.Nd91.chkU0_48_4 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_5 (by decide),
    ck 0 48912 Pilot.Nd91.chkU0_48_6 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_7 (by decide),
    ck 0 48912 Pilot.Nd91.chkU0_48_8 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_9 (by decide),
    ck 0 48912 Pilot.Nd91.chkU0_48_10 (by decide), ck 0 48912 Pilot.Nd91.chkU0_48_11 (by decide),
    fun _ h => by simp at h⟩
theorem cw49 : ∀ w ∈ win 49295, BridgeU.ChkOK p91 w := by
  simp only [win, List.forall_mem_cons]
  exact ⟨ck 0 49295 Pilot.Nd91.chkU0_49_0 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_1 (by decide),
    ck 0 49295 Pilot.Nd91.chkU0_49_2 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_3 (by decide),
    ck 0 49295 Pilot.Nd91.chkU0_49_4 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_5 (by decide),
    ck 0 49295 Pilot.Nd91.chkU0_49_6 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_7 (by decide),
    ck 0 49295 Pilot.Nd91.chkU0_49_8 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_9 (by decide),
    ck 0 49295 Pilot.Nd91.chkU0_49_10 (by decide), ck 0 49295 Pilot.Nd91.chkU0_49_11 (by decide),
    fun _ h => by simp at h⟩
def ws91 : List BridgeU.ChkU :=
  win 0 ++ win 1019 ++ win 2038 ++ win 3057 ++ win 4076 ++ win 5095 ++ win 6114 ++ win 7133 ++ win 8152 ++
  win 9171 ++ win 10190 ++ win 11209 ++ win 12228 ++ win 13247 ++ win 14266 ++ win 15285 ++ win 16304 ++
  win 17323 ++ win 18342 ++ win 19361 ++ win 20380 ++ win 21399 ++ win 22418 ++ win 23437 ++ win 24456 ++
  win 25475 ++ win 26494 ++ win 27513 ++ win 28532 ++ win 29551 ++ win 30570 ++ win 31589 ++ win 32608 ++
  win 33627 ++ win 34646 ++ win 35665 ++ win 36684 ++ win 37703 ++ win 38722 ++ win 39741 ++ win 40760 ++
  win 41779 ++ win 42798 ++ win 43817 ++ win 44836 ++ win 45855 ++ win 46874 ++ win 47893 ++ win 48912 ++
  win 49295
theorem fa2 {l1 l2 : List BridgeU.ChkU} (h1 : ∀ w ∈ l1, BridgeU.ChkOK p91 w) (h2 : ∀ w ∈ l2, BridgeU.ChkOK p91 w) :
    ∀ w ∈ l1 ++ l2, BridgeU.ChkOK p91 w :=
  fun w hw => (List.mem_append.mp hw).elim (h1 w) (h2 w)
theorem chks91 : ∀ w ∈ ws91, BridgeU.ChkOK p91 w := by
  unfold ws91
  refine fa2 ?_ cw49
  refine fa2 ?_ cw48
  refine fa2 ?_ cw47
  refine fa2 ?_ cw46
  refine fa2 ?_ cw45
  refine fa2 ?_ cw44
  refine fa2 ?_ cw43
  refine fa2 ?_ cw42
  refine fa2 ?_ cw41
  refine fa2 ?_ cw40
  refine fa2 ?_ cw39
  refine fa2 ?_ cw38
  refine fa2 ?_ cw37
  refine fa2 ?_ cw36
  refine fa2 ?_ cw35
  refine fa2 ?_ cw34
  refine fa2 ?_ cw33
  refine fa2 ?_ cw32
  refine fa2 ?_ cw31
  refine fa2 ?_ cw30
  refine fa2 ?_ cw29
  refine fa2 ?_ cw28
  refine fa2 ?_ cw27
  refine fa2 ?_ cw26
  refine fa2 ?_ cw25
  refine fa2 ?_ cw24
  refine fa2 ?_ cw23
  refine fa2 ?_ cw22
  refine fa2 ?_ cw21
  refine fa2 ?_ cw20
  refine fa2 ?_ cw19
  refine fa2 ?_ cw18
  refine fa2 ?_ cw17
  refine fa2 ?_ cw16
  refine fa2 ?_ cw15
  refine fa2 ?_ cw14
  refine fa2 ?_ cw13
  refine fa2 ?_ cw12
  refine fa2 ?_ cw11
  refine fa2 ?_ cw10
  refine fa2 ?_ cw9
  refine fa2 ?_ cw8
  refine fa2 ?_ cw7
  refine fa2 ?_ cw6
  refine fa2 ?_ cw5
  refine fa2 ?_ cw4
  refine fa2 ?_ cw3
  refine fa2 ?_ cw2
  refine fa2 ?_ cw1
  exact cw0
theorem nd91 : BridgeUN2.NdFactsU2 p91 ws91 :=
  ⟨plan91, chks91, BridgeUN2.cover_of_cvN offs sls (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem lc (V : ℕ) : Pilot.NodesU.recC 30 0 370622 370622 V < 2 ^ 768 :=
  UWord.recC0_lt (by norm_num) (by norm_num) _ _ _
theorem lT (V : ℕ) : Pilot.NodesU.recT 81 0 370622 V < 2 ^ 768 :=
  lt_of_lt_of_le (UWord.recT0_lt (by norm_num) (by norm_num) _ _) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
theorem lt8 {a b c d e f g h : ℕ} (ha : a < 2 ^ 768) (hb : b < 2 ^ 768) (hc : c < 2 ^ 768) (hd : d < 2 ^ 768)
    (he : e < 2 ^ 768) (hf : f < 2 ^ 768) (hg : g < 2 ^ 768) (hh : h < 2 ^ 768) :
    ∀ x ∈ [a, b, c, d, e, f, g, h], x < 2 ^ 768 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
theorem gd0 {a0 : ℕ} {l : List ℕ} : (a0 :: l).getD 0 0 = a0 := rfl
theorem gd1 {a0 a1 : ℕ} {l : List ℕ} : (a0 :: a1 :: l).getD 1 0 = a1 := rfl
theorem gd2 {a0 a1 a2 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: l).getD 2 0 = a2 := rfl
theorem gd3 {a0 a1 a2 a3 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: l).getD 3 0 = a3 := rfl
theorem gd4 {a0 a1 a2 a3 a4 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: a4 :: l).getD 4 0 = a4 := rfl
theorem gd5 {a0 a1 a2 a3 a4 a5 : ℕ} {l : List ℕ} : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).getD 5 0 = a5 := rfl
theorem gd6 {a0 a1 a2 a3 a4 a5 a6 : ℕ} {l : List ℕ} :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).getD 6 0 = a6 := rfl
theorem gd7 {a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} {l : List ℕ} :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).getD 7 0 = a7 := rfl
theorem lcs {a b c d e f g h : ℕ} :
    ∀ x ∈ [Pilot.NodesU.recC 30 0 370622 370622 a, Pilot.NodesU.recC 30 0 370622 370622 b,
      Pilot.NodesU.recC 30 0 370622 370622 c, Pilot.NodesU.recC 30 0 370622 370622 d,
      Pilot.NodesU.recC 30 0 370622 370622 e, Pilot.NodesU.recC 30 0 370622 370622 f,
      Pilot.NodesU.recC 30 0 370622 370622 g, Pilot.NodesU.recC 30 0 370622 370622 h], x < 2 ^ 768 :=
  lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)
theorem lcT {a b c d e f g h : ℕ} :
    ∀ x ∈ [Pilot.NodesU.recT 81 0 370622 a, Pilot.NodesU.recC 30 0 370622 370622 b,
      Pilot.NodesU.recC 30 0 370622 370622 c, Pilot.NodesU.recC 30 0 370622 370622 d,
      Pilot.NodesU.recC 30 0 370622 370622 e, Pilot.NodesU.recC 30 0 370622 370622 f,
      Pilot.NodesU.recC 30 0 370622 370622 g, Pilot.NodesU.recC 30 0 370622 370622 h], x < 2 ^ 768 :=
  lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)
theorem oneC {j e X : ℕ} {xs : List ℕ} (hs : p91.srcs1.getD j (0, 0, 0) = (1, X, e))
    (hX : X = Pilot.NodesU.catW 768 xs) (hxs : ∀ x ∈ xs, x < 2 ^ 768) (he : e < xs.length)
    (hxe : xs.getD e 0 = Pilot.NodesU.recC 30 0 370622 370622 (Pilot.Q91.wr j).A) (hb : p91.t.biasA j ≠ 0)
    (r : UWordF.RepC5 p91.q p91.t p91.P.R p91.M Node.cap p91.a0 30 489688 (Pilot.Q91.wr j) j) :
    BridgeU.SrcOK p91 1 j := by
  obtain ⟨-, -, -, ha, -⟩ := r
  exact UWord.srcOK_oneC (p := p91) hs hX hxs he hxe hb
    (UWord.rep_dU1 (p := p91) hq91 hR91 (K := 489688) (by decide) ha)
theorem tB91 : UWord.TOutB p91.TW p91.nW p91.B [439369, 357187, 275005, 192824, 110641, 28460]
    [489688, 407506, 325324, 243143, 160960, 78779]
    (UBox.tlev (UWord.tIn p91) ⟨489688, 407506, 325324, 243143, 160960, 78779⟩) Pilot.Nd91.xT.val := by
  obtain ⟨t0, tw, tr, ta, tm⟩ := UWordF.tWords (p := p91) hR91 UW91.hp91 hq91 (by decide) Glue91.WC91
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW91.fit91 UW91.hFT91
  obtain ⟨b0, bw, br, ba, bm, -⟩ := UWordF.tBounds (p := p91) hR91 UW91.hp91 hq91 (by decide) Glue91.WC91
    (by decide) (by decide +kernel) UW91.fit91 (by decide)
  have w0 := congrArg Pilot.Check95.WR.P0 UW91.wr0
  have ww := congrArg Pilot.Check95.WR.W UW91.wr0
  have wr' := congrArg Pilot.Check95.WR.R1 UW91.wr0
  have wa := congrArg Pilot.Check95.WR.A UW91.wr0
  have wm := congrArg Pilot.Check95.WR.Am UW91.wr0
  exact UBoxT3.boxT3_out (I := UWord.tIn p91) Pilot.Nd91.xT.property Pilot.Nd91.kT (w0.trans t0) (ww.trans tw)
    (wr'.trans tr) (wa.trans ta) (wm.trans tm) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm91
    (by decide +kernel) b0 bw br ba bm rfl
theorem tIn_na (p : BridgeU.ParamsU) [NeZero p.q] : (UWord.tIn p).na = p.n1 := rfl
theorem tIn_fa (p : BridgeU.ParamsU) [NeZero p.q] :
    (UWord.tIn p).fa = UWord.totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) p.a0 := rfl
theorem hVA : (Pilot.Q91.wr 0).A = packed p91.TW p91.n1 (BridgeU.totU p91 1) := by
  obtain ⟨-, -, -, ta, -⟩ := UWordF.tWords (p := p91) hR91 UW91.hp91 hq91 (by decide) Glue91.WC91
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW91.fit91 UW91.hFT91
  rw [tIn_na, tIn_fa] at ta
  refine ((congrArg Pilot.Check95.WR.A UW91.wr0).trans ta).trans
    (pack_congr p91.TW p91.n1 (f := UWord.totF (ChainLinkG.Fk (ClassQ.kq p91.q) p91.P.R p91.M Node.cap 1) p91.a0)
      (g := BridgeU.totU p91 1) fun L _ => ?_)
  exact (UWord.totU_totF plan91 hq91 hR91 le_rfl (by norm_num) L).symm
theorem hlt1 : ∀ L < p91.n1, BridgeU.totU p91 1 L < 2 ^ p91.B := by
  obtain ⟨-, -, -, -, -, hA⟩ := UWordF.tBounds (p := p91) hR91 UW91.hp91 hq91 (by decide) Glue91.WC91
    (by decide) (by decide +kernel) UW91.fit91 (by decide)
  intro L _
  rw [UWord.totU_totF plan91 hq91 hR91 le_rfl (by norm_num) L]
  exact hA L
theorem o0 : BridgeU.SrcOK p91 1 0 :=
  UWord.srcOK_oneT plan91 (X := Pilot.Nd91.x1_0.val) rfl Pilot.Nd91.x1_0.property hVA hlt1
theorem o1 : BridgeU.SrcOK p91 1 1 := oneC (j := 1) (e := 1) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd1 (by decide +kernel) UW91.rc1
theorem o2 : BridgeU.SrcOK p91 1 2 := oneC (j := 2) (e := 2) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd2 (by decide +kernel) UW91.rc2
theorem o3 : BridgeU.SrcOK p91 1 3 := oneC (j := 3) (e := 3) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd3 (by decide +kernel) UW91.rc3
theorem o4 : BridgeU.SrcOK p91 1 4 := oneC (j := 4) (e := 4) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd4 (by decide +kernel) UW91.rc4
theorem o5 : BridgeU.SrcOK p91 1 5 := oneC (j := 5) (e := 5) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd5 (by decide +kernel) UW91.rc5
theorem o6 : BridgeU.SrcOK p91 1 6 := oneC (j := 6) (e := 6) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd6 (by decide +kernel) UW91.rc6
theorem o7 : BridgeU.SrcOK p91 1 7 := oneC (j := 7) (e := 7) (X := Pilot.Nd91.x1_0.val) rfl
  Pilot.Nd91.x1_0.property lcT (by decide) gd7 (by decide +kernel) UW91.rc7
theorem o8 : BridgeU.SrcOK p91 1 8 := oneC (j := 8) (e := 0) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd0 (by decide +kernel) UW91.rc8
theorem o9 : BridgeU.SrcOK p91 1 9 := oneC (j := 9) (e := 1) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd1 (by decide +kernel) UW91.rc9
theorem o10 : BridgeU.SrcOK p91 1 10 := oneC (j := 10) (e := 2) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd2 (by decide +kernel) UW91.rc10
theorem o11 : BridgeU.SrcOK p91 1 11 := oneC (j := 11) (e := 3) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd3 (by decide +kernel) UW91.rc11
theorem o12 : BridgeU.SrcOK p91 1 12 := oneC (j := 12) (e := 4) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd4 (by decide +kernel) UW91.rc12
theorem o13 : BridgeU.SrcOK p91 1 13 := oneC (j := 13) (e := 5) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd5 (by decide +kernel) UW91.rc13
theorem o14 : BridgeU.SrcOK p91 1 14 := oneC (j := 14) (e := 6) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd6 (by decide +kernel) UW91.rc14
theorem o15 : BridgeU.SrcOK p91 1 15 := oneC (j := 15) (e := 7) (X := Pilot.Nd91.x1_1.val) rfl
  Pilot.Nd91.x1_1.property lcs (by decide) gd7 (by decide +kernel) UW91.rc15
theorem o16 : BridgeU.SrcOK p91 1 16 := oneC (j := 16) (e := 0) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd0 (by decide +kernel) UW91.rc16
theorem o17 : BridgeU.SrcOK p91 1 17 := oneC (j := 17) (e := 1) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd1 (by decide +kernel) UW91.rc17
theorem o18 : BridgeU.SrcOK p91 1 18 := oneC (j := 18) (e := 2) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd2 (by decide +kernel) UW91.rc18
theorem o19 : BridgeU.SrcOK p91 1 19 := oneC (j := 19) (e := 3) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd3 (by decide +kernel) UW91.rc19
theorem o20 : BridgeU.SrcOK p91 1 20 := oneC (j := 20) (e := 4) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd4 (by decide +kernel) UW91.rc20
theorem o21 : BridgeU.SrcOK p91 1 21 := oneC (j := 21) (e := 5) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd5 (by decide +kernel) UW91.rc21
theorem o22 : BridgeU.SrcOK p91 1 22 := oneC (j := 22) (e := 6) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd6 (by decide +kernel) UW91.rc22
theorem o23 : BridgeU.SrcOK p91 1 23 := oneC (j := 23) (e := 7) (X := Pilot.Nd91.x1_2.val) rfl
  Pilot.Nd91.x1_2.property lcs (by decide) gd7 (by decide +kernel) UW91.rc23
theorem o24 : BridgeU.SrcOK p91 1 24 := oneC (j := 24) (e := 0) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd0 (by decide +kernel) UW91.rc24
theorem o25 : BridgeU.SrcOK p91 1 25 := oneC (j := 25) (e := 1) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd1 (by decide +kernel) UW91.rc25
theorem o26 : BridgeU.SrcOK p91 1 26 := oneC (j := 26) (e := 2) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd2 (by decide +kernel) UW91.rc26
theorem o27 : BridgeU.SrcOK p91 1 27 := oneC (j := 27) (e := 3) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd3 (by decide +kernel) UW91.rc27
theorem o28 : BridgeU.SrcOK p91 1 28 := oneC (j := 28) (e := 4) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd4 (by decide +kernel) UW91.rc28
theorem o29 : BridgeU.SrcOK p91 1 29 := oneC (j := 29) (e := 5) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd5 (by decide +kernel) UW91.rc29
theorem o30 : BridgeU.SrcOK p91 1 30 := oneC (j := 30) (e := 6) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd6 (by decide +kernel) UW91.rc30
theorem o31 : BridgeU.SrcOK p91 1 31 := oneC (j := 31) (e := 7) (X := Pilot.Nd91.x1_3.val) rfl
  Pilot.Nd91.x1_3.property lcs (by decide) gd7 (by decide +kernel) UW91.rc31
theorem o32 : BridgeU.SrcOK p91 1 32 := oneC (j := 32) (e := 0) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd0 (by decide +kernel) UW91.rc32
theorem o33 : BridgeU.SrcOK p91 1 33 := oneC (j := 33) (e := 1) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd1 (by decide +kernel) UW91.rc33
theorem o34 : BridgeU.SrcOK p91 1 34 := oneC (j := 34) (e := 2) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd2 (by decide +kernel) UW91.rc34
theorem o35 : BridgeU.SrcOK p91 1 35 := oneC (j := 35) (e := 3) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd3 (by decide +kernel) UW91.rc35
theorem o36 : BridgeU.SrcOK p91 1 36 := oneC (j := 36) (e := 4) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd4 (by decide +kernel) UW91.rc36
theorem o37 : BridgeU.SrcOK p91 1 37 := oneC (j := 37) (e := 5) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd5 (by decide +kernel) UW91.rc37
theorem o38 : BridgeU.SrcOK p91 1 38 := oneC (j := 38) (e := 6) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd6 (by decide +kernel) UW91.rc38
theorem o39 : BridgeU.SrcOK p91 1 39 := oneC (j := 39) (e := 7) (X := Pilot.Nd91.x1_4.val) rfl
  Pilot.Nd91.x1_4.property lcs (by decide) gd7 (by decide +kernel) UW91.rc39
theorem o40 : BridgeU.SrcOK p91 1 40 := oneC (j := 40) (e := 0) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd0 (by decide +kernel) UW91.rc40
theorem o41 : BridgeU.SrcOK p91 1 41 := oneC (j := 41) (e := 1) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd1 (by decide +kernel) UW91.rc41
theorem o42 : BridgeU.SrcOK p91 1 42 := oneC (j := 42) (e := 2) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd2 (by decide +kernel) UW91.rc42
theorem o43 : BridgeU.SrcOK p91 1 43 := oneC (j := 43) (e := 3) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd3 (by decide +kernel) UW91.rc43
theorem o44 : BridgeU.SrcOK p91 1 44 := oneC (j := 44) (e := 4) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd4 (by decide +kernel) UW91.rc44
theorem o45 : BridgeU.SrcOK p91 1 45 := oneC (j := 45) (e := 5) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd5 (by decide +kernel) UW91.rc45
theorem o46 : BridgeU.SrcOK p91 1 46 := oneC (j := 46) (e := 6) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd6 (by decide +kernel) UW91.rc46
theorem o47 : BridgeU.SrcOK p91 1 47 := oneC (j := 47) (e := 7) (X := Pilot.Nd91.x1_5.val) rfl
  Pilot.Nd91.x1_5.property lcs (by decide) gd7 (by decide +kernel) UW91.rc47
theorem o48 : BridgeU.SrcOK p91 1 48 := oneC (j := 48) (e := 0) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd0 (by decide +kernel) UW91.rc48
theorem o49 : BridgeU.SrcOK p91 1 49 := oneC (j := 49) (e := 1) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd1 (by decide +kernel) UW91.rc49
theorem o50 : BridgeU.SrcOK p91 1 50 := oneC (j := 50) (e := 2) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd2 (by decide +kernel) UW91.rc50
theorem o51 : BridgeU.SrcOK p91 1 51 := oneC (j := 51) (e := 3) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd3 (by decide +kernel) UW91.rc51
theorem o52 : BridgeU.SrcOK p91 1 52 := oneC (j := 52) (e := 4) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd4 (by decide +kernel) UW91.rc52
theorem o53 : BridgeU.SrcOK p91 1 53 := oneC (j := 53) (e := 5) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd5 (by decide +kernel) UW91.rc53
theorem o54 : BridgeU.SrcOK p91 1 54 := oneC (j := 54) (e := 6) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd6 (by decide +kernel) UW91.rc54
theorem o55 : BridgeU.SrcOK p91 1 55 := oneC (j := 55) (e := 7) (X := Pilot.Nd91.x1_6.val) rfl
  Pilot.Nd91.x1_6.property lcs (by decide) gd7 (by decide +kernel) UW91.rc55
theorem o56 : BridgeU.SrcOK p91 1 56 := oneC (j := 56) (e := 0) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd0 (by decide +kernel) UW91.rc56
theorem o57 : BridgeU.SrcOK p91 1 57 := oneC (j := 57) (e := 1) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd1 (by decide +kernel) UW91.rc57
theorem o58 : BridgeU.SrcOK p91 1 58 := oneC (j := 58) (e := 2) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd2 (by decide +kernel) UW91.rc58
theorem o59 : BridgeU.SrcOK p91 1 59 := oneC (j := 59) (e := 3) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd3 (by decide +kernel) UW91.rc59
theorem o60 : BridgeU.SrcOK p91 1 60 := oneC (j := 60) (e := 4) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd4 (by decide +kernel) UW91.rc60
theorem o61 : BridgeU.SrcOK p91 1 61 := oneC (j := 61) (e := 5) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd5 (by decide +kernel) UW91.rc61
theorem o62 : BridgeU.SrcOK p91 1 62 := oneC (j := 62) (e := 6) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd6 (by decide +kernel) UW91.rc62
theorem o63 : BridgeU.SrcOK p91 1 63 := oneC (j := 63) (e := 7) (X := Pilot.Nd91.x1_7.val) rfl
  Pilot.Nd91.x1_7.property lcs (by decide) gd7 (by decide +kernel) UW91.rc63
theorem o64 : BridgeU.SrcOK p91 1 64 := oneC (j := 64) (e := 0) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd0 (by decide +kernel) UW91.rc64
theorem o65 : BridgeU.SrcOK p91 1 65 := oneC (j := 65) (e := 1) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd1 (by decide +kernel) UW91.rc65
theorem o66 : BridgeU.SrcOK p91 1 66 := oneC (j := 66) (e := 2) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd2 (by decide +kernel) UW91.rc66
theorem o67 : BridgeU.SrcOK p91 1 67 := oneC (j := 67) (e := 3) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd3 (by decide +kernel) UW91.rc67
theorem o68 : BridgeU.SrcOK p91 1 68 := oneC (j := 68) (e := 4) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd4 (by decide +kernel) UW91.rc68
theorem o69 : BridgeU.SrcOK p91 1 69 := oneC (j := 69) (e := 5) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd5 (by decide +kernel) UW91.rc69
theorem o70 : BridgeU.SrcOK p91 1 70 := oneC (j := 70) (e := 6) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd6 (by decide +kernel) UW91.rc70
theorem o71 : BridgeU.SrcOK p91 1 71 := oneC (j := 71) (e := 7) (X := Pilot.Nd91.x1_8.val) rfl
  Pilot.Nd91.x1_8.property lcs (by decide) gd7 (by decide +kernel) UW91.rc71
theorem one91 : ∀ j < 72, BridgeU.SrcOK p91 1 j := by
  intro j hj
  interval_cases j
  exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21,
    o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, o37, o38, o39, o40, o41, o42, o43,
    o44, o45, o46, o47, o48, o49, o50, o51, o52, o53, o54, o55, o56, o57, o58, o59, o60, o61, o62, o63, o64, o65,
    o66, o67, o68, o69, o70, o71]
theorem hsT : ∀ i < 6, (p91.srcs.getD i []).getD 0 (0, 0, 0) = (0, Pilot.Nd91.xT.val, i) := by
  intro i hi
  interval_cases i <;> rfl
theorem sT : ∀ i < 6, BridgeU.SrcOK p91 (i + 2) 0 :=
  UWord.srcOK_T plan91 hq91 hR91 hC91 ha091 hbs91 hm91 tB91 (by decide +kernel) hmk91 hsT
theorem z69 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p91 (i + 2) (69 + c) :=
  UWordF2.srcZg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxZ_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 69)) Pilot.Nd91.xU1.property Pilot.Nd91.kU1 hm91
      (by decide) (by decide) rfl rfl) UW91.rc69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem z70 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p91 (i + 2) (70 + c) :=
  UWordF2.srcZg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxZ_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 70)) Pilot.Nd91.xU2.property Pilot.Nd91.kU2 hm91
      (by decide) (by decide) rfl rfl) UW91.rc70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem z71 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p91 (i + 2) (71 + c) :=
  UWordF2.srcZg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxZ_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 71)) Pilot.Nd91.xU3.property Pilot.Nd91.kU3 hm91
      (by decide) (by decide) rfl rfl) UW91.rc71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e9 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (9 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 9)) Pilot.Nd91.xU4.property Pilot.Nd91.kU4 hm91
      (by decide) (by decide) rfl rfl) UW91.rc9 UW91.rc10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e11 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (11 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 11)) Pilot.Nd91.xU6.property Pilot.Nd91.kU6 hm91
      (by decide) (by decide) rfl rfl) UW91.rc11 UW91.rc12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e13 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (13 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 13)) Pilot.Nd91.xU5.property Pilot.Nd91.kU5 hm91
      (by decide) (by decide) rfl rfl) UW91.rc13 UW91.rc14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e15 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (15 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 15)) Pilot.Nd91.xU16.property Pilot.Nd91.kU16 hm91
      (by decide) (by decide) rfl rfl) UW91.rc15 UW91.rc16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e17 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (17 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 17)) Pilot.Nd91.xU21.property Pilot.Nd91.kU21 hm91
      (by decide) (by decide) rfl rfl) UW91.rc17 UW91.rc18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e19 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (19 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 19)) Pilot.Nd91.xU18.property Pilot.Nd91.kU18 hm91
      (by decide) (by decide) rfl rfl) UW91.rc19 UW91.rc20 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e21 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (21 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 21)) Pilot.Nd91.xU14.property Pilot.Nd91.kU14 hm91
      (by decide) (by decide) rfl rfl) UW91.rc21 UW91.rc22 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e23 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (23 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 23)) Pilot.Nd91.xU11.property Pilot.Nd91.kU11 hm91
      (by decide) (by decide) rfl rfl) UW91.rc23 UW91.rc24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e25 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (25 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 25)) Pilot.Nd91.xU10.property Pilot.Nd91.kU10 hm91
      (by decide) (by decide) rfl rfl) UW91.rc25 UW91.rc26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e27 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (27 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 27)) Pilot.Nd91.xU12.property Pilot.Nd91.kU12 hm91
      (by decide) (by decide) rfl rfl) UW91.rc27 UW91.rc28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e29 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (29 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 29)) Pilot.Nd91.xU17.property Pilot.Nd91.kU17 hm91
      (by decide) (by decide) rfl rfl) UW91.rc29 UW91.rc30 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e31 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (31 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 31)) Pilot.Nd91.xU19.property Pilot.Nd91.kU19 hm91
      (by decide) (by decide) rfl rfl) UW91.rc31 UW91.rc32 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e33 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (33 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 33)) Pilot.Nd91.xU20.property Pilot.Nd91.kU20 hm91
      (by decide) (by decide) rfl rfl) UW91.rc33 UW91.rc34 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e63 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (63 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 63)) Pilot.Nd91.xU7.property Pilot.Nd91.kU7 hm91
      (by decide) (by decide) rfl rfl) UW91.rc63 UW91.rc64 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e65 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (65 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 65)) Pilot.Nd91.xU13.property Pilot.Nd91.kU13 hm91
      (by decide) (by decide) rfl rfl) UW91.rc65 UW91.rc66 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e67 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (67 + c) :=
  UWordF2.srcEg hq91 hR91 hC91 ha091 hbs91
    (UBox.boxE_outJ (J := ULink.oIQ p91 (ULink.chiQ p91 67)) Pilot.Nd91.xU15.property Pilot.Nd91.kU15 hm91
      (by decide) (by decide) rfl rfl) UW91.rc67 UW91.rc68 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk91 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g35 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (35 + c) :=
  UWordF2.srcB2 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 35)) Pilot.Nd91.xU9.property Pilot.Nd91.kU9
      SchemeT.okGauss SchemeT.idGauss hm91 (by decide) (by decide) rfl rfl) UW91.rc35 UW91.rc36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g37 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p91 (i + 2) (37 + c) :=
  UWordF2.srcB2 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 37)) Pilot.Nd91.xU8.property Pilot.Nd91.kU8
      SchemeT.okGauss SchemeT.idGauss hm91 (by decide) (by decide) rfl rfl) UW91.rc37 UW91.rc38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c1 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (1 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 1)) Pilot.Nd91.xU28.property Pilot.Nd91.kU28
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc1 UW91.rc2 UW91.rc3 UW91.rc4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c5 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (5 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 5)) Pilot.Nd91.xU23.property Pilot.Nd91.kU23
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc5 UW91.rc6 UW91.rc7 UW91.rc8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c39 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (39 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 39)) Pilot.Nd91.xU22.property Pilot.Nd91.kU22
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc39 UW91.rc40 UW91.rc41
    UW91.rc42 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c43 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (43 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 43)) Pilot.Nd91.xU29.property Pilot.Nd91.kU29
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc43 UW91.rc44 UW91.rc45
    UW91.rc46 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c47 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (47 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 47)) Pilot.Nd91.xU27.property Pilot.Nd91.kU27
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc47 UW91.rc48 UW91.rc49
    UW91.rc50 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c51 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (51 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 51)) Pilot.Nd91.xU25.property Pilot.Nd91.kU25
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc51 UW91.rc52 UW91.rc53
    UW91.rc54 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c55 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (55 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 55)) Pilot.Nd91.xU26.property Pilot.Nd91.kU26
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc55 UW91.rc56 UW91.rc57
    UW91.rc58 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c59 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p91 (i + 2) (59 + c) :=
  UWordF2.srcB4 hq91 hR91 hC91 ha091 hbs91
    (UBox.boxB_out (I := ULink.oIQ p91 (ULink.chiQ p91 59)) Pilot.Nd91.xU24.property Pilot.Nd91.kU24
      SchemeT.okCyc12 SchemeT.idCyc12 hm91 (by decide) (by decide) rfl rfl) UW91.rc59 UW91.rc60 UW91.rc61
    UW91.rc62 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk91
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem high91 : ∀ i < 6, ∀ j < 72, BridgeU.SrcOK p91 (i + 2) j := by
  intro i hi j hj
  interval_cases j
  exacts [sT i hi, c1 i hi 0 (by norm_num), c1 i hi 1 (by norm_num), c1 i hi 2 (by norm_num),
    c1 i hi 3 (by norm_num), c5 i hi 0 (by norm_num), c5 i hi 1 (by norm_num), c5 i hi 2 (by norm_num),
    c5 i hi 3 (by norm_num), e9 i hi 0 (by norm_num), e9 i hi 1 (by norm_num), e11 i hi 0 (by norm_num),
    e11 i hi 1 (by norm_num), e13 i hi 0 (by norm_num), e13 i hi 1 (by norm_num), e15 i hi 0 (by norm_num),
    e15 i hi 1 (by norm_num), e17 i hi 0 (by norm_num), e17 i hi 1 (by norm_num), e19 i hi 0 (by norm_num),
    e19 i hi 1 (by norm_num), e21 i hi 0 (by norm_num), e21 i hi 1 (by norm_num), e23 i hi 0 (by norm_num),
    e23 i hi 1 (by norm_num), e25 i hi 0 (by norm_num), e25 i hi 1 (by norm_num), e27 i hi 0 (by norm_num),
    e27 i hi 1 (by norm_num), e29 i hi 0 (by norm_num), e29 i hi 1 (by norm_num), e31 i hi 0 (by norm_num),
    e31 i hi 1 (by norm_num), e33 i hi 0 (by norm_num), e33 i hi 1 (by norm_num), g35 i hi 0 (by norm_num),
    g35 i hi 1 (by norm_num), g37 i hi 0 (by norm_num), g37 i hi 1 (by norm_num), c39 i hi 0 (by norm_num),
    c39 i hi 1 (by norm_num), c39 i hi 2 (by norm_num), c39 i hi 3 (by norm_num), c43 i hi 0 (by norm_num),
    c43 i hi 1 (by norm_num), c43 i hi 2 (by norm_num), c43 i hi 3 (by norm_num), c47 i hi 0 (by norm_num),
    c47 i hi 1 (by norm_num), c47 i hi 2 (by norm_num), c47 i hi 3 (by norm_num), c51 i hi 0 (by norm_num),
    c51 i hi 1 (by norm_num), c51 i hi 2 (by norm_num), c51 i hi 3 (by norm_num), c55 i hi 0 (by norm_num),
    c55 i hi 1 (by norm_num), c55 i hi 2 (by norm_num), c55 i hi 3 (by norm_num), c59 i hi 0 (by norm_num),
    c59 i hi 1 (by norm_num), c59 i hi 2 (by norm_num), c59 i hi 3 (by norm_num), e63 i hi 0 (by norm_num),
    e63 i hi 1 (by norm_num), e65 i hi 0 (by norm_num), e65 i hi 1 (by norm_num), e67 i hi 0 (by norm_num),
    e67 i hi 1 (by norm_num), z69 i hi 0 (by norm_num), z70 i hi 0 (by norm_num), z71 i hi 0 (by norm_num)]
theorem hS91 : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p91.t.J, BridgeU.SrcOK p91 k j := by
  have hJ : p91.t.J = 72 := by decide +kernel
  intro k hk1 hk7 j hj
  rw [hJ] at hj
  by_cases hk : k = 1
  · subst hk
    exact one91 j hj
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    exact high91 i (by omega) j hj
theorem cnt91 : BridgeU.CntOK p91 := ULink.cntOK_of hq91 hR91 hC91 hbs91
theorem lowCert91 : LowCert 91 :=
  BridgeUN2.lowCertU2 (p := p91) (D := 217) nd91 hS91 cnt91 (by decide) (by decide) LongQ91.longCert ThrQ91.o1
    ThrQ91.o2
end CutSound.LowU91
end
end
section
noncomputable section
namespace CutSound.SplitRec93
theorem tJ : Pilot.Check95.p93.t.J = 6 := by decide
theorem enW : Pilot.Nd93.pP.nW = 63558 := rfl
theorem ehs : Pilot.Check95.p93.hs = 10 := rfl
theorem twE0 : ChainPXS.TwOK true 0 1 0 := by
  unfold ChainPXS.TwOK
  exact Or.inl ⟨rfl, rfl, rfl⟩
theorem ob0 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 0 [] = (Pilot.Q93.wr 1).A ::
    SplitRec.obG 10 29 25 81 29 618552 514743 410934 307126 203316 99508 618553 514745 410937 307130 203321 99514
      (Pilot.Q93.wr 1) (Pilot.Q93.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 1 [] = (Pilot.Q93.wr 3).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)) := rfl
theorem ob2 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 2 [] = (Pilot.Q93.wr 4).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)) := rfl
theorem ob3 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 3 [] = (Pilot.Q93.wr 2).A ::
    SplitRec.obR 0 10 27 618553 514745 410937 307130 203321 99514 false false false (Pilot.Q93.wr 2) := rfl
theorem ob4 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 4 [] = (Pilot.Q93.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p93.outs Pilot.Q93.o93).getD 5 [] = (Pilot.Q93.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)) := rfl
theorem gx (i : ℕ) : Pilot.Nd93.XsP.getD i 0 = [Pilot.Nd93.xGrL2.val, Pilot.Nd93.xGrL3.val, Pilot.Nd93.xGrL45.val,
    Pilot.Nd93.xGrL67.val, Pilot.Nd93.xR1L2v.val, Pilot.Nd93.xR1L3.val, Pilot.Nd93.xR1L45v.val,
    Pilot.Nd93.xR1L67.val, Pilot.Nd93.xC2L2x.val, Pilot.Nd93.xC2L3r.val, Pilot.Nd93.xC2L3i.val,
    Pilot.Nd93.xC2L4rv.val, Pilot.Nd93.xC2L4iv.val, Pilot.Nd93.xC2L5rv.val, Pilot.Nd93.xC2L5iv.val,
    Pilot.Nd93.xC2L6.val, Pilot.Nd93.xC2L7.val, Pilot.Nd93.xC3L2x.val, Pilot.Nd93.xC3L3r.val,
    Pilot.Nd93.xC3L3i.val, Pilot.Nd93.xC3L4rv.val, Pilot.Nd93.xC3L4iv.val, Pilot.Nd93.xC3L5rv.val,
    Pilot.Nd93.xC3L5iv.val, Pilot.Nd93.xC3L6.val, Pilot.Nd93.xC3L7.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd93.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd93.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd93.pP Pilot.Nd93.XsP k j = Pilot.NodesU.fld (540 * 63558 + 256 * 10) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd93.pP.E1 b (Pilot.Nd93.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd93.pP.E1 = 540 * 63558 + 256 * 10 from rfl]
theorem top93 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) {j L : ℕ} (hj : j < 6)
    (hL : Pilot.Check95.p93.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p93 Pilot.Q93.o93 j (i + 2) < 2 ^ (L * (Pilot.Nd93.pP.cs.getD i 0 + 63558)) := by
  have hj' : j < Pilot.LinT.t93.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j < 6) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (540 * 63558 + 256 * 10) i v = NdRecG.recC 540 10 27 63558 Cc c X)
    (hc : c = Pilot.Nd93.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p93 Pilot.Q93.o93 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd93.pP Pilot.Nd93.XsP k j = Pilot.NodesU.fld (540 * 63558 + 256 * 10) i v) :
    NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k j := by
  have hj' : j < Pilot.LinT.t93.J := by
    rw [← C.ht, tJ]
    exact hj6
  have hlb : Pilot.Check95.p93.lb.getD j 0 = 540 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p93.w.getD j 0 = 27 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd93.pP.lay.getD j (0, 0) = (Pilot.Check95.p93.hs * 27, 27) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 540) (w := 27) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (580 * 63558 + 256 * 10) i v = NdRecG.recC 580 10 29 63558 Cc c X)
    (hc : c = Pilot.Nd93.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p93 Pilot.Q93.o93 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd93.pP Pilot.Nd93.XsP k 0 =
      Pilot.NodesPK.reG 580 540 10 29 63558 16 (Pilot.NodesU.fld (580 * 63558 + 256 * 10) i v)) :
    NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 580) (L2 := 540) (wG := 29) (dd := 16) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd93.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p93 Pilot.Q93.o93 0 (i + 2)) :
    Pilot.NodesPK.reG 580 540 10 29 63558 16 (NdRecG.recC 580 10 29 63558 Cc (Pilot.Nd93.pP.cs.getD i 0) X) <
      2 ^ (540 * 63558 + 256 * 10) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 580) (L2 := 540) (wG := 29) (dd := 16) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 10 29 25 81 29 618552 514743 410934 307126 203316 99508 618553 514745 410937
      307130 203321 99514 (Pilot.Q93.wr 1) (Pilot.Q93.wr 0)).getD i 0 <
      2 ^ (580 * (Pilot.Nd93.pP.cs.getD i 0 + 63558)) := fun i hi => by
    have h := top93 C hl (j := 0) (L := 580) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRecB.recG4 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xGL2.property
    Pilot.Nd93.xGL3.property Pilot.Nd93.xGL45.property Pilot.Nd93.xGL67.property Pilot.Nd93.kGL2 Pilot.Nd93.kGL3
    Pilot.Nd93.kGL45 Pilot.Nd93.kGL67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  have hlA : ∀ j < 1, Pilot.NodesPK.reG 580 540 10 29 63558 16
      (Pilot.NodesU.fld (580 * 63558 + 256 * 10) j (Pilot.CheckP.fldAt 0 36866200 Pilot.Nd93.xGL2.val)) <
      2 ^ (540 * 63558 + 256 * 10) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g2
    rw [he]
    exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
  have hlB : ∀ j < 1, Pilot.NodesPK.reG 580 540 10 29 63558 16
      (Pilot.NodesU.fld (580 * 63558 + 256 * 10) j Pilot.Nd93.xGL3.val) < 2 ^ (540 * 63558 + 256 * 10) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g3
    rw [he]
    exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlC : ∀ j < 2, Pilot.NodesPK.reG 580 540 10 29 63558 16
      (Pilot.NodesU.fld (580 * 63558 + 256 * 10) j (Pilot.CheckP.fldAt 0 73732400 Pilot.Nd93.xGL45.val)) <
      2 ^ (540 * 63558 + 256 * 10) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g4
      rw [he]
      exact regLt C hl (i := 2) (by norm_num) hC (SplitRec.xo_cons ob0 2).symm
    · obtain ⟨Cc, hC, he⟩ := g5
      rw [he]
      exact regLt C hl (i := 3) (by norm_num) hC (SplitRec.xo_cons ob0 3).symm
  have hlD : ∀ j < 2, Pilot.NodesPK.reG 580 540 10 29 63558 16
      (Pilot.NodesU.fld (580 * 63558 + 256 * 10) j Pilot.Nd93.xGL67.val) < 2 ^ (540 * 63558 + 256 * 10) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g6
      rw [he]
      exact regLt C hl (i := 4) (by norm_num) hC (SplitRec.xo_cons ob0 4).symm
    · obtain ⟨Cc, hC, he⟩ := g7
      rw [he]
      exact regLt C hl (i := 5) (by norm_num) hC (SplitRec.xo_cons ob0 5).symm
  intro k hk2 hk7
  interval_cases k
  · refine rpG C hl (by norm_num) (by norm_num) g2 rfl (SplitRec.xo_cons ob0 0).symm ?_
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd93.xGrL2.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 1 0 rfl ((gx 1).trans Pilot.Nd93.xGrL3.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 2 0 rfl ((gx 2).trans Pilot.Nd93.xGrL45.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlC
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 2 1 rfl ((gx 2).trans Pilot.Nd93.xGrL45.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlC
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 3 0 rfl ((gx 3).trans Pilot.Nd93.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlD
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 3 1 rfl ((gx 3).trans Pilot.Nd93.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec3 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 3 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 10 27 618553 514745 410937 307130 203321 99514 false false false
      (Pilot.Q93.wr 2)).getD i 0 < 2 ^ (540 * (Pilot.Nd93.pP.cs.getD i 0 + 63558)) := fun i hi => by
    have h := top93 C hl (j := 3) (L := 540) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob3] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecB.recR4 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xR1L2.property
    Pilot.Nd93.xR1L3.property Pilot.Nd93.xR1L45.property Pilot.Nd93.xR1L67.property Pilot.Nd93.kR1L2
    Pilot.Nd93.kR1L3 Pilot.Nd93.kR1L45 Pilot.Nd93.kR1L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob3 0).symm
      (hK 2 3 4 0 rfl ((gx 4).trans Pilot.Nd93.xR1L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob3 1).symm
      (hK 3 3 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob3 2).symm
      (hK 4 3 6 0 rfl ((gx 6).trans Pilot.Nd93.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob3 3).symm
      (hK 5 3 6 1 rfl ((gx 6).trans Pilot.Nd93.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob3 4).symm
      (hK 6 3 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob3 5).symm
      (hK 7 3 7 1 rfl (gx 7))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec12 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 1 ∧
      NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 2 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4))
    (B := fun i => 2 ^ (540 * (Pilot.Nd93.pP.cs.getD i 0 + 63558)))
    (fun i hi => by
      have h := top93 C hl (j := 1) (L := 540) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob1] at h
      exact h)
    (fun i hi => by
      have h := top93 C hl (j := 2) (L := 540) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
  obtain ⟨hV0, hV1⟩ := SplitRecB.lev2e twE0 Pilot.Nd93.xC2PF01.property Pilot.Nd93.xC2PF2.property
    Pilot.Nd93.xC2PG01Vr.property Pilot.Nd93.xC2PG2Vi.property Pilot.Nd93.kC2PF01 Pilot.Nd93.kC2PF2
    Pilot.Nd93.kC2PG01Vr Pilot.Nd93.kC2PG2Vi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c0, c1⟩ := SplitRecB.recC2x twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC2L2x.property Pilot.Nd93.kC2L2x
    hV0 hV1 (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c2, c3⟩ := SplitRecB.recC3c twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC2L3r.property
    Pilot.Nd93.xC2L3i.property Pilot.Nd93.kC2L3r Pilot.Nd93.kC2L3i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl htop
  obtain ⟨c4, c5, c6, c7, r4r, r4i, r5r, r5i⟩ := SplitRecB.recC45 twE0 (CS6 := Pilot.Nd93.pP.cs)
    Pilot.Nd93.xC2L4r.property Pilot.Nd93.xC2L4i.property Pilot.Nd93.xC2L5r.property Pilot.Nd93.xC2L5i.property
    Pilot.Nd93.kC2L4r Pilot.Nd93.kC2L4i Pilot.Nd93.kC2L5r Pilot.Nd93.kC2L5i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    rfl htop
  obtain ⟨c8, c9⟩ := SplitRecB.recC6 twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC2L6.property Pilot.Nd93.kC2L6
    hV0 hV1 r4r r4i (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c10, c11⟩ := SplitRecB.recC7 twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC2L7.property Pilot.Nd93.kC2L7
    hV0 hV1 r5r r5i (by norm_num) (by norm_num) (by norm_num) rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob1 0)
      (hK 2 1 8 0 rfl (gx 8)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob2 0)
      (hK 2 2 8 1 rfl (gx 8))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob1 1)
      (hK 3 1 9 0 rfl (gx 9)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob2 1)
      (hK 3 2 10 0 rfl (gx 10))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob1 2)
      (hK 4 1 11 0 rfl ((gx 11).trans Pilot.Nd93.xC2L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob2 2)
      (hK 4 2 12 0 rfl ((gx 12).trans Pilot.Nd93.xC2L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob1 3)
      (hK 5 1 13 0 rfl ((gx 13).trans Pilot.Nd93.xC2L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob2 3)
      (hK 5 2 14 0 rfl ((gx 14).trans Pilot.Nd93.xC2L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob1 4)
      (hK 6 1 15 0 rfl (gx 15)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob2 4)
      (hK 6 2 15 1 rfl (gx 15))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob1 5)
      (hK 7 1 16 0 rfl (gx 16)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob2 5)
      (hK 7 2 16 1 rfl (gx 16))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec45 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 4 ∧
      NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k 5 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 10 27 618553 514745 410937 307130 203321 99514
      ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6))
    (B := fun i => 2 ^ (540 * (Pilot.Nd93.pP.cs.getD i 0 + 63558)))
    (fun i hi => by
      have h := top93 C hl (j := 4) (L := 540) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
    (fun i hi => by
      have h := top93 C hl (j := 5) (L := 540) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob5] at h
      exact h)
  obtain ⟨hV0, hV1⟩ := SplitRecB.lev2e twE0 Pilot.Nd93.xC3PF01.property Pilot.Nd93.xC3PF2.property
    Pilot.Nd93.xC3PG01Vr.property Pilot.Nd93.xC3PG2Vi.property Pilot.Nd93.kC3PF01 Pilot.Nd93.kC3PF2
    Pilot.Nd93.kC3PG01Vr Pilot.Nd93.kC3PG2Vi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c0, c1⟩ := SplitRecB.recC2x twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC3L2x.property Pilot.Nd93.kC3L2x
    hV0 hV1 (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c2, c3⟩ := SplitRecB.recC3c twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC3L3r.property
    Pilot.Nd93.xC3L3i.property Pilot.Nd93.kC3L3r Pilot.Nd93.kC3L3i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl htop
  obtain ⟨c4, c5, c6, c7, r4r, r4i, r5r, r5i⟩ := SplitRecB.recC45 twE0 (CS6 := Pilot.Nd93.pP.cs)
    Pilot.Nd93.xC3L4r.property Pilot.Nd93.xC3L4i.property Pilot.Nd93.xC3L5r.property Pilot.Nd93.xC3L5i.property
    Pilot.Nd93.kC3L4r Pilot.Nd93.kC3L4i Pilot.Nd93.kC3L5r Pilot.Nd93.kC3L5i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    rfl htop
  obtain ⟨c8, c9⟩ := SplitRecB.recC6 twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC3L6.property Pilot.Nd93.kC3L6
    hV0 hV1 r4r r4i (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c10, c11⟩ := SplitRecB.recC7 twE0 (CS6 := Pilot.Nd93.pP.cs) Pilot.Nd93.xC3L7.property Pilot.Nd93.kC3L7
    hV0 hV1 r5r r5i (by norm_num) (by norm_num) (by norm_num) rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob4 0)
      (hK 2 4 17 0 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob5 0)
      (hK 2 5 17 1 rfl (gx 17))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob4 1)
      (hK 3 4 18 0 rfl (gx 18)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob5 1)
      (hK 3 5 19 0 rfl (gx 19))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob4 2)
      (hK 4 4 20 0 rfl ((gx 20).trans Pilot.Nd93.xC3L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob5 2)
      (hK 4 5 21 0 rfl ((gx 21).trans Pilot.Nd93.xC3L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob4 3)
      (hK 5 4 22 0 rfl ((gx 22).trans Pilot.Nd93.xC3L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob5 3)
      (hK 5 5 23 0 rfl ((gx 23).trans Pilot.Nd93.xC3L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob4 4)
      (hK 6 4 24 0 rfl (gx 24)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob5 4)
      (hK 6 5 24 1 rfl (gx 24))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob4 5)
      (hK 7 4 25 0 rfl (gx 25)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob5 5)
      (hK 7 5 25 1 rfl (gx 25))⟩
theorem hrec93 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t93.J,
        NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj6 : j < 6 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact (rec12 C hl k hk2 hk7).1
  · exact (rec12 C hl k hk2 hk7).2
  · exact rec3 C hl k hk2 hk7
  · exact (rec45 C hl k hk2 hk7).1
  · exact (rec45 C hl k hk2 hk7).2
end CutSound.SplitRec93
end
end
section
namespace CutSound.LowQ93F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP ThrQ93.P Kc KA) : LowCert 93 :=
  Inst93G.lowCert93 C (SplitRec93.hrec93 C)
    ⟨SplitB93.hG93, SplitB93.ok34, SplitB93.okA34, SplitB93.pos2, SplitB93.ok56, SplitB93.okA56⟩
theorem lowCert : LowCert 93 := lowCert_of Inst93N.C93
end CutSound.LowQ93F
end
section
namespace Pilot.Nd99
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL2 : {v : Nat // v = Pilot.NodesPK.reGs 580 540 10 29 64134 16 1 (fldAt 0 37200280 xGL2.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 580 540 10 29 64134 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL45 : {v : Nat // v = Pilot.NodesPK.reGs 580 540 10 29 64134 16 2 (fldAt 0 74400560 xGL45.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 580 540 10 29 64134 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2v : {v : Nat // v = fldAt 0 34634920 xR1L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45v : {v : Nat // v = fldAt 0 69269840 xR1L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4rv : {v : Nat // v = fldAt 0 34634920 xC2L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4iv : {v : Nat // v = fldAt 0 34634920 xC2L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5rv : {v : Nat // v = fldAt 0 34634920 xC2L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5iv : {v : Nat // v = fldAt 0 34634920 xC2L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4rv : {v : Nat // v = fldAt 0 34634920 xC3L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4iv : {v : Nat // v = fldAt 0 34634920 xC3L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5rv : {v : Nat // v = fldAt 0 34634920 xC3L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5iv : {v : Nat // v = fldAt 0 34634920 xC3L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 2560
      [Pilot.NodesPK.rec1 580 10 29 472394 0 true (Pilot.Q99.wr 1).A,
       Pilot.NodesPK.rec1 540 10 27 472394 1 false (Pilot.Q99.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 2560
      [Pilot.NodesPK.rec1 540 10 27 472394 1 true (Pilot.Q99.wr 3).A,
       Pilot.NodesPK.rec1 540 10 27 472394 1 true (Pilot.Q99.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 2560
      [Pilot.NodesPK.rec1 540 10 27 472394 1 true (Pilot.Q99.wr 5).A,
       Pilot.NodesPK.rec1 540 10 27 472394 1 true (Pilot.Q99.wr 6).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGrL2.val, xGrL3.val, xGrL45.val, xGrL67.val, xR1L2v.val, xR1L3.val, xR1L45v.val, xR1L67.val, xC2L2x.val, xC2L3r.val, xC2L3i.val, xC2L4rv.val, xC2L4iv.val, xC2L5rv.val, xC2L5iv.val, xC2L6.val, xC2L7.val, xC3L2x.val, xC3L3r.val, xC3L3i.val, xC3L4rv.val, xC3L4iv.val, xC3L5rv.val, xC3L5iv.val, xC3L6.val, xC3L7.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 540, S := 96, hs := 10, h := 14, nW := 64134, E1 := 34634920, beta := 67108864, n1 := 472394,
    a0 := 104749, Wb0 := 769519,
    bs := [209497, 314245, 418993, 523740, 628489, 733236],
    cs := [560022, 455274, 350526, 245779, 141030, 36283],
    lay := [(0, 29), (270, 27), (270, 27), (270, 27), (270, 27), (270, 27)],
    src := [[(0, 0), (4, 0), (8, 0), (8, 1), (17, 0), (17, 1)], [(1, 0), (5, 0), (9, 0), (10, 0), (18, 0), (19, 0)], [(2, 0), (6, 0), (11, 0), (12, 0), (20, 0), (21, 0)], [(2, 1), (6, 1), (13, 0), (14, 0), (22, 0), (23, 0)], [(3, 0), (7, 0), (15, 0), (15, 1), (24, 0), (24, 1)], [(3, 1), (7, 1), (16, 0), (16, 1), (25, 0), (25, 1)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] }
end Pilot.Nd99
end
