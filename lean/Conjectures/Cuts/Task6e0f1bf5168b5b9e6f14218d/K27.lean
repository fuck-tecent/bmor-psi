import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K26
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K25
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Th91
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd65n1
section
noncomputable section
namespace CutSound.LowU65
open CutSound.Word
def p65 : BridgeU.ParamsU :=
  ⟨65, 1400011, ThrQ65.P, 78, 29, 28, 11, 6, 268435456, 78295, 939450, 127880, 576712, Pilot.LinT.t65,
   Pilot.Nd65.cs, Pilot.Nd65.bss, Pilot.Nd65.ms, Pilot.Nd65.src1, Pilot.Nd65.srcs, Pilot.Th65.tlWf, Pilot.Th65.thWf⟩
instance nz65 : NeZero p65.q := ⟨by decide⟩
theorem hq65 : p65.q ∣ LogShort.wheel := UW65.dvd65
theorem hR65 : ClassQ.resB p65.t p65.q = true := UW65.res65
theorem hC65 : OrdQD.Cov p65.P.R Node.cap p65.a0 p65.n1 := Glue65.WC65.cov
theorem ha065 : 1 ≤ p65.a0 := by decide
theorem hbs65 : ∀ i < 6, p65.bss.getD i 0 = ULink.ub p65.a0 (i + 2) := by decide +kernel
theorem hm65 : ChainUW.ULen 761985 634105 506225 378346 250465 122586 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hmk65 : ∀ i < 6, [761985, 634105, 506225, 378346, 250465, 122586].getD i 0 = p65.ms.getD i 0 := by
  decide +kernel
theorem plan65 : BridgeU.PlanU p65 where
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
  decide (g < 2) && decide (PagesQ9.gBase ThrQ65.P g + off = gb) &&
    decide (PagesQ9.gBase ThrQ65.P g + off + 2 ^ 11 ≤ 78295) && decide (xs.length = 6) &&
    xs.all (fun x => decide (x < 48))
theorem ck (g off : ℕ) {gb : ℕ} {xs : List ℕ}
    (hok : Pilot.NodesLU.chkG 78 29 11 6 268435456 78295 939450 127880 576712 Pilot.LinT.t65 Pilot.Nd65.cs
      Pilot.Nd65.bss Pilot.Nd65.src1 Pilot.Nd65.srcs gb xs (Pilot.CheckP.fldAt (96 * off) 196128 (p65.tlW g))
      (Pilot.CheckP.fldAt (96 * off) 196128 (p65.thW g)) = true)
    (hs : sideB g off gb xs = true) : BridgeU.ChkOK p65 (UNd.mkW p65 g off xs) := by
  simp only [sideB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hg, hgb⟩, hfit⟩, hlen⟩, hx⟩ := hs
  subst hgb
  have hnc : p65.t.nc = 48 := by decide +kernel
  exact UNd.chkOK_mkW p65 hok hg hfit fun s hs6 => by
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
def sls : List (List ℕ) := [s0, s1, s2, s3, s4, s5, s6, s7]
def offs : ℕ → List ℕ
  | 0 => [0, 2043, 4086, 6129, 8172, 10215, 12258, 14301, 16344, 18387, 20430, 22473, 24516, 26559, 28602, 30645,
      32688, 34731, 36774, 38817, 40860, 42903, 44946, 46989, 49032, 51075, 53118, 55161, 57204, 59247, 61290, 63333,
      63488]
  | 1 => [52772, 54815, 56858, 58901, 60944, 62987, 63488]
  | _ => []
abbrev mw (g off : ℕ) (xs : List ℕ) : BridgeU.ChkU := UNd.mkW p65 g off xs
def wsA : List BridgeU.ChkU :=
  [mw 0 0 s0, mw 0 0 s1, mw 0 0 s2, mw 0 0 s3, mw 0 0 s4, mw 0 0 s5, mw 0 0 s6, mw 0 0 s7,
   mw 0 2043 s0, mw 0 2043 s1, mw 0 2043 s2, mw 0 2043 s3, mw 0 2043 s4, mw 0 2043 s5, mw 0 2043 s6, mw 0 2043 s7,
   mw 0 4086 s0, mw 0 4086 s1, mw 0 4086 s2, mw 0 4086 s3, mw 0 4086 s4, mw 0 4086 s5, mw 0 4086 s6, mw 0 4086 s7,
   mw 0 6129 s0, mw 0 6129 s1, mw 0 6129 s2, mw 0 6129 s3, mw 0 6129 s4, mw 0 6129 s5, mw 0 6129 s6, mw 0 6129 s7,
   mw 0 8172 s0, mw 0 8172 s1, mw 0 8172 s2, mw 0 8172 s3, mw 0 8172 s4, mw 0 8172 s5, mw 0 8172 s6, mw 0 8172 s7]
def wsB : List BridgeU.ChkU :=
  [mw 0 10215 s0, mw 0 10215 s1, mw 0 10215 s2, mw 0 10215 s3, mw 0 10215 s4, mw 0 10215 s5, mw 0 10215 s6,
   mw 0 10215 s7,
   mw 0 12258 s0, mw 0 12258 s1, mw 0 12258 s2, mw 0 12258 s3, mw 0 12258 s4, mw 0 12258 s5, mw 0 12258 s6,
   mw 0 12258 s7,
   mw 0 14301 s0, mw 0 14301 s1, mw 0 14301 s2, mw 0 14301 s3, mw 0 14301 s4, mw 0 14301 s5, mw 0 14301 s6,
   mw 0 14301 s7,
   mw 0 16344 s0, mw 0 16344 s1, mw 0 16344 s2, mw 0 16344 s3, mw 0 16344 s4, mw 0 16344 s5, mw 0 16344 s6,
   mw 0 16344 s7,
   mw 0 18387 s0, mw 0 18387 s1, mw 0 18387 s2, mw 0 18387 s3, mw 0 18387 s4, mw 0 18387 s5, mw 0 18387 s6,
   mw 0 18387 s7]
def wsC : List BridgeU.ChkU :=
  [mw 0 20430 s0, mw 0 20430 s1, mw 0 20430 s2, mw 0 20430 s3, mw 0 20430 s4, mw 0 20430 s5, mw 0 20430 s6,
   mw 0 20430 s7,
   mw 0 22473 s0, mw 0 22473 s1, mw 0 22473 s2, mw 0 22473 s3, mw 0 22473 s4, mw 0 22473 s5, mw 0 22473 s6,
   mw 0 22473 s7,
   mw 0 24516 s0, mw 0 24516 s1, mw 0 24516 s2, mw 0 24516 s3, mw 0 24516 s4, mw 0 24516 s5, mw 0 24516 s6,
   mw 0 24516 s7,
   mw 0 26559 s0, mw 0 26559 s1, mw 0 26559 s2, mw 0 26559 s3, mw 0 26559 s4, mw 0 26559 s5, mw 0 26559 s6,
   mw 0 26559 s7,
   mw 0 28602 s0, mw 0 28602 s1, mw 0 28602 s2, mw 0 28602 s3, mw 0 28602 s4, mw 0 28602 s5, mw 0 28602 s6,
   mw 0 28602 s7]
def wsD : List BridgeU.ChkU :=
  [mw 0 30645 s0, mw 0 30645 s1, mw 0 30645 s2, mw 0 30645 s3, mw 0 30645 s4, mw 0 30645 s5, mw 0 30645 s6,
   mw 0 30645 s7,
   mw 0 32688 s0, mw 0 32688 s1, mw 0 32688 s2, mw 0 32688 s3, mw 0 32688 s4, mw 0 32688 s5, mw 0 32688 s6,
   mw 0 32688 s7,
   mw 0 34731 s0, mw 0 34731 s1, mw 0 34731 s2, mw 0 34731 s3, mw 0 34731 s4, mw 0 34731 s5, mw 0 34731 s6,
   mw 0 34731 s7,
   mw 0 36774 s0, mw 0 36774 s1, mw 0 36774 s2, mw 0 36774 s3, mw 0 36774 s4, mw 0 36774 s5, mw 0 36774 s6,
   mw 0 36774 s7,
   mw 0 38817 s0, mw 0 38817 s1, mw 0 38817 s2, mw 0 38817 s3, mw 0 38817 s4, mw 0 38817 s5, mw 0 38817 s6,
   mw 0 38817 s7]
def wsE : List BridgeU.ChkU :=
  [mw 0 40860 s0, mw 0 40860 s1, mw 0 40860 s2, mw 0 40860 s3, mw 0 40860 s4, mw 0 40860 s5, mw 0 40860 s6,
   mw 0 40860 s7,
   mw 0 42903 s0, mw 0 42903 s1, mw 0 42903 s2, mw 0 42903 s3, mw 0 42903 s4, mw 0 42903 s5, mw 0 42903 s6,
   mw 0 42903 s7,
   mw 0 44946 s0, mw 0 44946 s1, mw 0 44946 s2, mw 0 44946 s3, mw 0 44946 s4, mw 0 44946 s5, mw 0 44946 s6,
   mw 0 44946 s7,
   mw 0 46989 s0, mw 0 46989 s1, mw 0 46989 s2, mw 0 46989 s3, mw 0 46989 s4, mw 0 46989 s5, mw 0 46989 s6,
   mw 0 46989 s7,
   mw 0 49032 s0, mw 0 49032 s1, mw 0 49032 s2, mw 0 49032 s3, mw 0 49032 s4, mw 0 49032 s5, mw 0 49032 s6,
   mw 0 49032 s7]
def wsF : List BridgeU.ChkU :=
  [mw 0 51075 s0, mw 0 51075 s1, mw 0 51075 s2, mw 0 51075 s3, mw 0 51075 s4, mw 0 51075 s5, mw 0 51075 s6,
   mw 0 51075 s7,
   mw 0 53118 s0, mw 0 53118 s1, mw 0 53118 s2, mw 0 53118 s3, mw 0 53118 s4, mw 0 53118 s5, mw 0 53118 s6,
   mw 0 53118 s7,
   mw 0 55161 s0, mw 0 55161 s1, mw 0 55161 s2, mw 0 55161 s3, mw 0 55161 s4, mw 0 55161 s5, mw 0 55161 s6,
   mw 0 55161 s7,
   mw 0 57204 s0, mw 0 57204 s1, mw 0 57204 s2, mw 0 57204 s3, mw 0 57204 s4, mw 0 57204 s5, mw 0 57204 s6,
   mw 0 57204 s7,
   mw 0 59247 s0, mw 0 59247 s1, mw 0 59247 s2, mw 0 59247 s3, mw 0 59247 s4, mw 0 59247 s5, mw 0 59247 s6,
   mw 0 59247 s7]
def wsG : List BridgeU.ChkU :=
  [mw 0 61290 s0, mw 0 61290 s1, mw 0 61290 s2, mw 0 61290 s3, mw 0 61290 s4, mw 0 61290 s5, mw 0 61290 s6,
   mw 0 61290 s7,
   mw 0 63333 s0, mw 0 63333 s1, mw 0 63333 s2, mw 0 63333 s3, mw 0 63333 s4, mw 0 63333 s5, mw 0 63333 s6,
   mw 0 63333 s7,
   mw 0 63488 s0, mw 0 63488 s1, mw 0 63488 s2, mw 0 63488 s3, mw 0 63488 s4, mw 0 63488 s5, mw 0 63488 s6,
   mw 0 63488 s7,
   mw 1 52772 s0, mw 1 52772 s1, mw 1 52772 s2, mw 1 52772 s3, mw 1 52772 s4, mw 1 52772 s5, mw 1 52772 s6,
   mw 1 52772 s7,
   mw 1 54815 s0, mw 1 54815 s1, mw 1 54815 s2, mw 1 54815 s3, mw 1 54815 s4, mw 1 54815 s5, mw 1 54815 s6,
   mw 1 54815 s7]
def wsH : List BridgeU.ChkU :=
  [mw 1 56858 s0, mw 1 56858 s1, mw 1 56858 s2, mw 1 56858 s3, mw 1 56858 s4, mw 1 56858 s5, mw 1 56858 s6,
   mw 1 56858 s7,
   mw 1 58901 s0, mw 1 58901 s1, mw 1 58901 s2, mw 1 58901 s3, mw 1 58901 s4, mw 1 58901 s5, mw 1 58901 s6,
   mw 1 58901 s7,
   mw 1 60944 s0, mw 1 60944 s1, mw 1 60944 s2, mw 1 60944 s3, mw 1 60944 s4, mw 1 60944 s5, mw 1 60944 s6,
   mw 1 60944 s7,
   mw 1 62987 s0, mw 1 62987 s1, mw 1 62987 s2, mw 1 62987 s3, mw 1 62987 s4, mw 1 62987 s5, mw 1 62987 s6,
   mw 1 62987 s7,
   mw 1 63488 s0, mw 1 63488 s1, mw 1 63488 s2, mw 1 63488 s3, mw 1 63488 s4, mw 1 63488 s5, mw 1 63488 s6,
   mw 1 63488 s7]
def ws65 : List BridgeU.ChkU := wsA ++ wsB ++ wsC ++ wsD ++ wsE ++ wsF ++ wsG ++ wsH
theorem fa2 {l1 l2 : List BridgeU.ChkU} (h1 : ∀ w ∈ l1, BridgeU.ChkOK p65 w) (h2 : ∀ w ∈ l2, BridgeU.ChkOK p65 w) :
    ∀ w ∈ l1 ++ l2, BridgeU.ChkOK p65 w :=
  fun w hw => (List.mem_append.mp hw).elim (h1 w) (h2 w)
set_option maxRecDepth 8192 in
theorem chksA : ∀ w ∈ wsA, BridgeU.ChkOK p65 w := by
  simp only [wsA, List.forall_mem_cons]
  exact ⟨ck 0 0 Pilot.Nd65.chkU0_0_0 (by decide), ck 0 0 Pilot.Nd65.chkU0_0_1 (by decide),
    ck 0 0 Pilot.Nd65.chkU0_0_2 (by decide), ck 0 0 Pilot.Nd65.chkU0_0_3 (by decide),
    ck 0 0 Pilot.Nd65.chkU0_0_4 (by decide), ck 0 0 Pilot.Nd65.chkU0_0_5 (by decide),
    ck 0 0 Pilot.Nd65.chkU0_0_6 (by decide), ck 0 0 Pilot.Nd65.chkU0_0_7 (by decide),
    ck 0 2043 Pilot.Nd65.chkU0_1_0 (by decide), ck 0 2043 Pilot.Nd65.chkU0_1_1 (by decide),
    ck 0 2043 Pilot.Nd65.chkU0_1_2 (by decide), ck 0 2043 Pilot.Nd65.chkU0_1_3 (by decide),
    ck 0 2043 Pilot.Nd65.chkU0_1_4 (by decide), ck 0 2043 Pilot.Nd65.chkU0_1_5 (by decide),
    ck 0 2043 Pilot.Nd65.chkU0_1_6 (by decide), ck 0 2043 Pilot.Nd65.chkU0_1_7 (by decide),
    ck 0 4086 Pilot.Nd65.chkU0_2_0 (by decide), ck 0 4086 Pilot.Nd65.chkU0_2_1 (by decide),
    ck 0 4086 Pilot.Nd65.chkU0_2_2 (by decide), ck 0 4086 Pilot.Nd65.chkU0_2_3 (by decide),
    ck 0 4086 Pilot.Nd65.chkU0_2_4 (by decide), ck 0 4086 Pilot.Nd65.chkU0_2_5 (by decide),
    ck 0 4086 Pilot.Nd65.chkU0_2_6 (by decide), ck 0 4086 Pilot.Nd65.chkU0_2_7 (by decide),
    ck 0 6129 Pilot.Nd65.chkU0_3_0 (by decide), ck 0 6129 Pilot.Nd65.chkU0_3_1 (by decide),
    ck 0 6129 Pilot.Nd65.chkU0_3_2 (by decide), ck 0 6129 Pilot.Nd65.chkU0_3_3 (by decide),
    ck 0 6129 Pilot.Nd65.chkU0_3_4 (by decide), ck 0 6129 Pilot.Nd65.chkU0_3_5 (by decide),
    ck 0 6129 Pilot.Nd65.chkU0_3_6 (by decide), ck 0 6129 Pilot.Nd65.chkU0_3_7 (by decide),
    ck 0 8172 Pilot.Nd65.chkU0_4_0 (by decide), ck 0 8172 Pilot.Nd65.chkU0_4_1 (by decide),
    ck 0 8172 Pilot.Nd65.chkU0_4_2 (by decide), ck 0 8172 Pilot.Nd65.chkU0_4_3 (by decide),
    ck 0 8172 Pilot.Nd65.chkU0_4_4 (by decide), ck 0 8172 Pilot.Nd65.chkU0_4_5 (by decide),
    ck 0 8172 Pilot.Nd65.chkU0_4_6 (by decide), ck 0 8172 Pilot.Nd65.chkU0_4_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksB : ∀ w ∈ wsB, BridgeU.ChkOK p65 w := by
  simp only [wsB, List.forall_mem_cons]
  exact ⟨ck 0 10215 Pilot.Nd65.chkU0_5_0 (by decide), ck 0 10215 Pilot.Nd65.chkU0_5_1 (by decide),
    ck 0 10215 Pilot.Nd65.chkU0_5_2 (by decide), ck 0 10215 Pilot.Nd65.chkU0_5_3 (by decide),
    ck 0 10215 Pilot.Nd65.chkU0_5_4 (by decide), ck 0 10215 Pilot.Nd65.chkU0_5_5 (by decide),
    ck 0 10215 Pilot.Nd65.chkU0_5_6 (by decide), ck 0 10215 Pilot.Nd65.chkU0_5_7 (by decide),
    ck 0 12258 Pilot.Nd65.chkU0_6_0 (by decide), ck 0 12258 Pilot.Nd65.chkU0_6_1 (by decide),
    ck 0 12258 Pilot.Nd65.chkU0_6_2 (by decide), ck 0 12258 Pilot.Nd65.chkU0_6_3 (by decide),
    ck 0 12258 Pilot.Nd65.chkU0_6_4 (by decide), ck 0 12258 Pilot.Nd65.chkU0_6_5 (by decide),
    ck 0 12258 Pilot.Nd65.chkU0_6_6 (by decide), ck 0 12258 Pilot.Nd65.chkU0_6_7 (by decide),
    ck 0 14301 Pilot.Nd65.chkU0_7_0 (by decide), ck 0 14301 Pilot.Nd65.chkU0_7_1 (by decide),
    ck 0 14301 Pilot.Nd65.chkU0_7_2 (by decide), ck 0 14301 Pilot.Nd65.chkU0_7_3 (by decide),
    ck 0 14301 Pilot.Nd65.chkU0_7_4 (by decide), ck 0 14301 Pilot.Nd65.chkU0_7_5 (by decide),
    ck 0 14301 Pilot.Nd65.chkU0_7_6 (by decide), ck 0 14301 Pilot.Nd65.chkU0_7_7 (by decide),
    ck 0 16344 Pilot.Nd65.chkU0_8_0 (by decide), ck 0 16344 Pilot.Nd65.chkU0_8_1 (by decide),
    ck 0 16344 Pilot.Nd65.chkU0_8_2 (by decide), ck 0 16344 Pilot.Nd65.chkU0_8_3 (by decide),
    ck 0 16344 Pilot.Nd65.chkU0_8_4 (by decide), ck 0 16344 Pilot.Nd65.chkU0_8_5 (by decide),
    ck 0 16344 Pilot.Nd65.chkU0_8_6 (by decide), ck 0 16344 Pilot.Nd65.chkU0_8_7 (by decide),
    ck 0 18387 Pilot.Nd65.chkU0_9_0 (by decide), ck 0 18387 Pilot.Nd65.chkU0_9_1 (by decide),
    ck 0 18387 Pilot.Nd65.chkU0_9_2 (by decide), ck 0 18387 Pilot.Nd65.chkU0_9_3 (by decide),
    ck 0 18387 Pilot.Nd65.chkU0_9_4 (by decide), ck 0 18387 Pilot.Nd65.chkU0_9_5 (by decide),
    ck 0 18387 Pilot.Nd65.chkU0_9_6 (by decide), ck 0 18387 Pilot.Nd65.chkU0_9_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksC : ∀ w ∈ wsC, BridgeU.ChkOK p65 w := by
  simp only [wsC, List.forall_mem_cons]
  exact ⟨ck 0 20430 Pilot.Nd65.chkU0_10_0 (by decide), ck 0 20430 Pilot.Nd65.chkU0_10_1 (by decide),
    ck 0 20430 Pilot.Nd65.chkU0_10_2 (by decide), ck 0 20430 Pilot.Nd65.chkU0_10_3 (by decide),
    ck 0 20430 Pilot.Nd65.chkU0_10_4 (by decide), ck 0 20430 Pilot.Nd65.chkU0_10_5 (by decide),
    ck 0 20430 Pilot.Nd65.chkU0_10_6 (by decide), ck 0 20430 Pilot.Nd65.chkU0_10_7 (by decide),
    ck 0 22473 Pilot.Nd65.chkU0_11_0 (by decide), ck 0 22473 Pilot.Nd65.chkU0_11_1 (by decide),
    ck 0 22473 Pilot.Nd65.chkU0_11_2 (by decide), ck 0 22473 Pilot.Nd65.chkU0_11_3 (by decide),
    ck 0 22473 Pilot.Nd65.chkU0_11_4 (by decide), ck 0 22473 Pilot.Nd65.chkU0_11_5 (by decide),
    ck 0 22473 Pilot.Nd65.chkU0_11_6 (by decide), ck 0 22473 Pilot.Nd65.chkU0_11_7 (by decide),
    ck 0 24516 Pilot.Nd65.chkU0_12_0 (by decide), ck 0 24516 Pilot.Nd65.chkU0_12_1 (by decide),
    ck 0 24516 Pilot.Nd65.chkU0_12_2 (by decide), ck 0 24516 Pilot.Nd65.chkU0_12_3 (by decide),
    ck 0 24516 Pilot.Nd65.chkU0_12_4 (by decide), ck 0 24516 Pilot.Nd65.chkU0_12_5 (by decide),
    ck 0 24516 Pilot.Nd65.chkU0_12_6 (by decide), ck 0 24516 Pilot.Nd65.chkU0_12_7 (by decide),
    ck 0 26559 Pilot.Nd65.chkU0_13_0 (by decide), ck 0 26559 Pilot.Nd65.chkU0_13_1 (by decide),
    ck 0 26559 Pilot.Nd65.chkU0_13_2 (by decide), ck 0 26559 Pilot.Nd65.chkU0_13_3 (by decide),
    ck 0 26559 Pilot.Nd65.chkU0_13_4 (by decide), ck 0 26559 Pilot.Nd65.chkU0_13_5 (by decide),
    ck 0 26559 Pilot.Nd65.chkU0_13_6 (by decide), ck 0 26559 Pilot.Nd65.chkU0_13_7 (by decide),
    ck 0 28602 Pilot.Nd65.chkU0_14_0 (by decide), ck 0 28602 Pilot.Nd65.chkU0_14_1 (by decide),
    ck 0 28602 Pilot.Nd65.chkU0_14_2 (by decide), ck 0 28602 Pilot.Nd65.chkU0_14_3 (by decide),
    ck 0 28602 Pilot.Nd65.chkU0_14_4 (by decide), ck 0 28602 Pilot.Nd65.chkU0_14_5 (by decide),
    ck 0 28602 Pilot.Nd65.chkU0_14_6 (by decide), ck 0 28602 Pilot.Nd65.chkU0_14_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksD : ∀ w ∈ wsD, BridgeU.ChkOK p65 w := by
  simp only [wsD, List.forall_mem_cons]
  exact ⟨ck 0 30645 Pilot.Nd65.chkU0_15_0 (by decide), ck 0 30645 Pilot.Nd65.chkU0_15_1 (by decide),
    ck 0 30645 Pilot.Nd65.chkU0_15_2 (by decide), ck 0 30645 Pilot.Nd65.chkU0_15_3 (by decide),
    ck 0 30645 Pilot.Nd65.chkU0_15_4 (by decide), ck 0 30645 Pilot.Nd65.chkU0_15_5 (by decide),
    ck 0 30645 Pilot.Nd65.chkU0_15_6 (by decide), ck 0 30645 Pilot.Nd65.chkU0_15_7 (by decide),
    ck 0 32688 Pilot.Nd65.chkU0_16_0 (by decide), ck 0 32688 Pilot.Nd65.chkU0_16_1 (by decide),
    ck 0 32688 Pilot.Nd65.chkU0_16_2 (by decide), ck 0 32688 Pilot.Nd65.chkU0_16_3 (by decide),
    ck 0 32688 Pilot.Nd65.chkU0_16_4 (by decide), ck 0 32688 Pilot.Nd65.chkU0_16_5 (by decide),
    ck 0 32688 Pilot.Nd65.chkU0_16_6 (by decide), ck 0 32688 Pilot.Nd65.chkU0_16_7 (by decide),
    ck 0 34731 Pilot.Nd65.chkU0_17_0 (by decide), ck 0 34731 Pilot.Nd65.chkU0_17_1 (by decide),
    ck 0 34731 Pilot.Nd65.chkU0_17_2 (by decide), ck 0 34731 Pilot.Nd65.chkU0_17_3 (by decide),
    ck 0 34731 Pilot.Nd65.chkU0_17_4 (by decide), ck 0 34731 Pilot.Nd65.chkU0_17_5 (by decide),
    ck 0 34731 Pilot.Nd65.chkU0_17_6 (by decide), ck 0 34731 Pilot.Nd65.chkU0_17_7 (by decide),
    ck 0 36774 Pilot.Nd65.chkU0_18_0 (by decide), ck 0 36774 Pilot.Nd65.chkU0_18_1 (by decide),
    ck 0 36774 Pilot.Nd65.chkU0_18_2 (by decide), ck 0 36774 Pilot.Nd65.chkU0_18_3 (by decide),
    ck 0 36774 Pilot.Nd65.chkU0_18_4 (by decide), ck 0 36774 Pilot.Nd65.chkU0_18_5 (by decide),
    ck 0 36774 Pilot.Nd65.chkU0_18_6 (by decide), ck 0 36774 Pilot.Nd65.chkU0_18_7 (by decide),
    ck 0 38817 Pilot.Nd65.chkU0_19_0 (by decide), ck 0 38817 Pilot.Nd65.chkU0_19_1 (by decide),
    ck 0 38817 Pilot.Nd65.chkU0_19_2 (by decide), ck 0 38817 Pilot.Nd65.chkU0_19_3 (by decide),
    ck 0 38817 Pilot.Nd65.chkU0_19_4 (by decide), ck 0 38817 Pilot.Nd65.chkU0_19_5 (by decide),
    ck 0 38817 Pilot.Nd65.chkU0_19_6 (by decide), ck 0 38817 Pilot.Nd65.chkU0_19_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksE : ∀ w ∈ wsE, BridgeU.ChkOK p65 w := by
  simp only [wsE, List.forall_mem_cons]
  exact ⟨ck 0 40860 Pilot.Nd65.chkU0_20_0 (by decide), ck 0 40860 Pilot.Nd65.chkU0_20_1 (by decide),
    ck 0 40860 Pilot.Nd65.chkU0_20_2 (by decide), ck 0 40860 Pilot.Nd65.chkU0_20_3 (by decide),
    ck 0 40860 Pilot.Nd65.chkU0_20_4 (by decide), ck 0 40860 Pilot.Nd65.chkU0_20_5 (by decide),
    ck 0 40860 Pilot.Nd65.chkU0_20_6 (by decide), ck 0 40860 Pilot.Nd65.chkU0_20_7 (by decide),
    ck 0 42903 Pilot.Nd65.chkU0_21_0 (by decide), ck 0 42903 Pilot.Nd65.chkU0_21_1 (by decide),
    ck 0 42903 Pilot.Nd65.chkU0_21_2 (by decide), ck 0 42903 Pilot.Nd65.chkU0_21_3 (by decide),
    ck 0 42903 Pilot.Nd65.chkU0_21_4 (by decide), ck 0 42903 Pilot.Nd65.chkU0_21_5 (by decide),
    ck 0 42903 Pilot.Nd65.chkU0_21_6 (by decide), ck 0 42903 Pilot.Nd65.chkU0_21_7 (by decide),
    ck 0 44946 Pilot.Nd65.chkU0_22_0 (by decide), ck 0 44946 Pilot.Nd65.chkU0_22_1 (by decide),
    ck 0 44946 Pilot.Nd65.chkU0_22_2 (by decide), ck 0 44946 Pilot.Nd65.chkU0_22_3 (by decide),
    ck 0 44946 Pilot.Nd65.chkU0_22_4 (by decide), ck 0 44946 Pilot.Nd65.chkU0_22_5 (by decide),
    ck 0 44946 Pilot.Nd65.chkU0_22_6 (by decide), ck 0 44946 Pilot.Nd65.chkU0_22_7 (by decide),
    ck 0 46989 Pilot.Nd65.chkU0_23_0 (by decide), ck 0 46989 Pilot.Nd65.chkU0_23_1 (by decide),
    ck 0 46989 Pilot.Nd65.chkU0_23_2 (by decide), ck 0 46989 Pilot.Nd65.chkU0_23_3 (by decide),
    ck 0 46989 Pilot.Nd65.chkU0_23_4 (by decide), ck 0 46989 Pilot.Nd65.chkU0_23_5 (by decide),
    ck 0 46989 Pilot.Nd65.chkU0_23_6 (by decide), ck 0 46989 Pilot.Nd65.chkU0_23_7 (by decide),
    ck 0 49032 Pilot.Nd65.chkU0_24_0 (by decide), ck 0 49032 Pilot.Nd65.chkU0_24_1 (by decide),
    ck 0 49032 Pilot.Nd65.chkU0_24_2 (by decide), ck 0 49032 Pilot.Nd65.chkU0_24_3 (by decide),
    ck 0 49032 Pilot.Nd65.chkU0_24_4 (by decide), ck 0 49032 Pilot.Nd65.chkU0_24_5 (by decide),
    ck 0 49032 Pilot.Nd65.chkU0_24_6 (by decide), ck 0 49032 Pilot.Nd65.chkU0_24_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksF : ∀ w ∈ wsF, BridgeU.ChkOK p65 w := by
  simp only [wsF, List.forall_mem_cons]
  exact ⟨ck 0 51075 Pilot.Nd65.chkU0_25_0 (by decide), ck 0 51075 Pilot.Nd65.chkU0_25_1 (by decide),
    ck 0 51075 Pilot.Nd65.chkU0_25_2 (by decide), ck 0 51075 Pilot.Nd65.chkU0_25_3 (by decide),
    ck 0 51075 Pilot.Nd65.chkU0_25_4 (by decide), ck 0 51075 Pilot.Nd65.chkU0_25_5 (by decide),
    ck 0 51075 Pilot.Nd65.chkU0_25_6 (by decide), ck 0 51075 Pilot.Nd65.chkU0_25_7 (by decide),
    ck 0 53118 Pilot.Nd65.chkU0_26_0 (by decide), ck 0 53118 Pilot.Nd65.chkU0_26_1 (by decide),
    ck 0 53118 Pilot.Nd65.chkU0_26_2 (by decide), ck 0 53118 Pilot.Nd65.chkU0_26_3 (by decide),
    ck 0 53118 Pilot.Nd65.chkU0_26_4 (by decide), ck 0 53118 Pilot.Nd65.chkU0_26_5 (by decide),
    ck 0 53118 Pilot.Nd65.chkU0_26_6 (by decide), ck 0 53118 Pilot.Nd65.chkU0_26_7 (by decide),
    ck 0 55161 Pilot.Nd65.chkU0_27_0 (by decide), ck 0 55161 Pilot.Nd65.chkU0_27_1 (by decide),
    ck 0 55161 Pilot.Nd65.chkU0_27_2 (by decide), ck 0 55161 Pilot.Nd65.chkU0_27_3 (by decide),
    ck 0 55161 Pilot.Nd65.chkU0_27_4 (by decide), ck 0 55161 Pilot.Nd65.chkU0_27_5 (by decide),
    ck 0 55161 Pilot.Nd65.chkU0_27_6 (by decide), ck 0 55161 Pilot.Nd65.chkU0_27_7 (by decide),
    ck 0 57204 Pilot.Nd65.chkU0_28_0 (by decide), ck 0 57204 Pilot.Nd65.chkU0_28_1 (by decide),
    ck 0 57204 Pilot.Nd65.chkU0_28_2 (by decide), ck 0 57204 Pilot.Nd65.chkU0_28_3 (by decide),
    ck 0 57204 Pilot.Nd65.chkU0_28_4 (by decide), ck 0 57204 Pilot.Nd65.chkU0_28_5 (by decide),
    ck 0 57204 Pilot.Nd65.chkU0_28_6 (by decide), ck 0 57204 Pilot.Nd65.chkU0_28_7 (by decide),
    ck 0 59247 Pilot.Nd65.chkU0_29_0 (by decide), ck 0 59247 Pilot.Nd65.chkU0_29_1 (by decide),
    ck 0 59247 Pilot.Nd65.chkU0_29_2 (by decide), ck 0 59247 Pilot.Nd65.chkU0_29_3 (by decide),
    ck 0 59247 Pilot.Nd65.chkU0_29_4 (by decide), ck 0 59247 Pilot.Nd65.chkU0_29_5 (by decide),
    ck 0 59247 Pilot.Nd65.chkU0_29_6 (by decide), ck 0 59247 Pilot.Nd65.chkU0_29_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksG : ∀ w ∈ wsG, BridgeU.ChkOK p65 w := by
  simp only [wsG, List.forall_mem_cons]
  exact ⟨ck 0 61290 Pilot.Nd65.chkU0_30_0 (by decide), ck 0 61290 Pilot.Nd65.chkU0_30_1 (by decide),
    ck 0 61290 Pilot.Nd65.chkU0_30_2 (by decide), ck 0 61290 Pilot.Nd65.chkU0_30_3 (by decide),
    ck 0 61290 Pilot.Nd65.chkU0_30_4 (by decide), ck 0 61290 Pilot.Nd65.chkU0_30_5 (by decide),
    ck 0 61290 Pilot.Nd65.chkU0_30_6 (by decide), ck 0 61290 Pilot.Nd65.chkU0_30_7 (by decide),
    ck 0 63333 Pilot.Nd65.chkU0_31_0 (by decide), ck 0 63333 Pilot.Nd65.chkU0_31_1 (by decide),
    ck 0 63333 Pilot.Nd65.chkU0_31_2 (by decide), ck 0 63333 Pilot.Nd65.chkU0_31_3 (by decide),
    ck 0 63333 Pilot.Nd65.chkU0_31_4 (by decide), ck 0 63333 Pilot.Nd65.chkU0_31_5 (by decide),
    ck 0 63333 Pilot.Nd65.chkU0_31_6 (by decide), ck 0 63333 Pilot.Nd65.chkU0_31_7 (by decide),
    ck 0 63488 Pilot.Nd65.chkU0_32_0 (by decide), ck 0 63488 Pilot.Nd65.chkU0_32_1 (by decide),
    ck 0 63488 Pilot.Nd65.chkU0_32_2 (by decide), ck 0 63488 Pilot.Nd65.chkU0_32_3 (by decide),
    ck 0 63488 Pilot.Nd65.chkU0_32_4 (by decide), ck 0 63488 Pilot.Nd65.chkU0_32_5 (by decide),
    ck 0 63488 Pilot.Nd65.chkU0_32_6 (by decide), ck 0 63488 Pilot.Nd65.chkU0_32_7 (by decide),
    ck 1 52772 Pilot.Nd65.chkU1_0_0 (by decide), ck 1 52772 Pilot.Nd65.chkU1_0_1 (by decide),
    ck 1 52772 Pilot.Nd65.chkU1_0_2 (by decide), ck 1 52772 Pilot.Nd65.chkU1_0_3 (by decide),
    ck 1 52772 Pilot.Nd65.chkU1_0_4 (by decide), ck 1 52772 Pilot.Nd65.chkU1_0_5 (by decide),
    ck 1 52772 Pilot.Nd65.chkU1_0_6 (by decide), ck 1 52772 Pilot.Nd65.chkU1_0_7 (by decide),
    ck 1 54815 Pilot.Nd65.chkU1_1_0 (by decide), ck 1 54815 Pilot.Nd65.chkU1_1_1 (by decide),
    ck 1 54815 Pilot.Nd65.chkU1_1_2 (by decide), ck 1 54815 Pilot.Nd65.chkU1_1_3 (by decide),
    ck 1 54815 Pilot.Nd65.chkU1_1_4 (by decide), ck 1 54815 Pilot.Nd65.chkU1_1_5 (by decide),
    ck 1 54815 Pilot.Nd65.chkU1_1_6 (by decide), ck 1 54815 Pilot.Nd65.chkU1_1_7 (by decide),
    fun _ h => by simp at h⟩
set_option maxRecDepth 8192 in
theorem chksH : ∀ w ∈ wsH, BridgeU.ChkOK p65 w := by
  simp only [wsH, List.forall_mem_cons]
  exact ⟨ck 1 56858 Pilot.Nd65.chkU1_2_0 (by decide), ck 1 56858 Pilot.Nd65.chkU1_2_1 (by decide),
    ck 1 56858 Pilot.Nd65.chkU1_2_2 (by decide), ck 1 56858 Pilot.Nd65.chkU1_2_3 (by decide),
    ck 1 56858 Pilot.Nd65.chkU1_2_4 (by decide), ck 1 56858 Pilot.Nd65.chkU1_2_5 (by decide),
    ck 1 56858 Pilot.Nd65.chkU1_2_6 (by decide), ck 1 56858 Pilot.Nd65.chkU1_2_7 (by decide),
    ck 1 58901 Pilot.Nd65.chkU1_3_0 (by decide), ck 1 58901 Pilot.Nd65.chkU1_3_1 (by decide),
    ck 1 58901 Pilot.Nd65.chkU1_3_2 (by decide), ck 1 58901 Pilot.Nd65.chkU1_3_3 (by decide),
    ck 1 58901 Pilot.Nd65.chkU1_3_4 (by decide), ck 1 58901 Pilot.Nd65.chkU1_3_5 (by decide),
    ck 1 58901 Pilot.Nd65.chkU1_3_6 (by decide), ck 1 58901 Pilot.Nd65.chkU1_3_7 (by decide),
    ck 1 60944 Pilot.Nd65.chkU1_4_0 (by decide), ck 1 60944 Pilot.Nd65.chkU1_4_1 (by decide),
    ck 1 60944 Pilot.Nd65.chkU1_4_2 (by decide), ck 1 60944 Pilot.Nd65.chkU1_4_3 (by decide),
    ck 1 60944 Pilot.Nd65.chkU1_4_4 (by decide), ck 1 60944 Pilot.Nd65.chkU1_4_5 (by decide),
    ck 1 60944 Pilot.Nd65.chkU1_4_6 (by decide), ck 1 60944 Pilot.Nd65.chkU1_4_7 (by decide),
    ck 1 62987 Pilot.Nd65.chkU1_5_0 (by decide), ck 1 62987 Pilot.Nd65.chkU1_5_1 (by decide),
    ck 1 62987 Pilot.Nd65.chkU1_5_2 (by decide), ck 1 62987 Pilot.Nd65.chkU1_5_3 (by decide),
    ck 1 62987 Pilot.Nd65.chkU1_5_4 (by decide), ck 1 62987 Pilot.Nd65.chkU1_5_5 (by decide),
    ck 1 62987 Pilot.Nd65.chkU1_5_6 (by decide), ck 1 62987 Pilot.Nd65.chkU1_5_7 (by decide),
    ck 1 63488 Pilot.Nd65.chkU1_6_0 (by decide), ck 1 63488 Pilot.Nd65.chkU1_6_1 (by decide),
    ck 1 63488 Pilot.Nd65.chkU1_6_2 (by decide), ck 1 63488 Pilot.Nd65.chkU1_6_3 (by decide),
    ck 1 63488 Pilot.Nd65.chkU1_6_4 (by decide), ck 1 63488 Pilot.Nd65.chkU1_6_5 (by decide),
    ck 1 63488 Pilot.Nd65.chkU1_6_6 (by decide), ck 1 63488 Pilot.Nd65.chkU1_6_7 (by decide),
    fun _ h => by simp at h⟩
theorem chks65 : ∀ w ∈ ws65, BridgeU.ChkOK p65 w := by
  unfold ws65
  exact fa2 (fa2 (fa2 (fa2 (fa2 (fa2 (fa2 chksA chksB) chksC) chksD) chksE) chksF) chksG) chksH
theorem nd65 : BridgeU.NdFactsU p65 ws65 :=
  ⟨plan65, chks65, UNd.cover_of_cv offs sls (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
theorem lc (V : ℕ) : Pilot.NodesU.recC 29 0 576712 576712 V < 2 ^ 768 :=
  UWord.recC0_lt (by norm_num) (by norm_num) _ _ _
theorem lT (V : ℕ) : Pilot.NodesU.recT 78 0 576712 V < 2 ^ 768 :=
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
    ∀ x ∈ [Pilot.NodesU.recC 29 0 576712 576712 a, Pilot.NodesU.recC 29 0 576712 576712 b,
      Pilot.NodesU.recC 29 0 576712 576712 c, Pilot.NodesU.recC 29 0 576712 576712 d,
      Pilot.NodesU.recC 29 0 576712 576712 e, Pilot.NodesU.recC 29 0 576712 576712 f,
      Pilot.NodesU.recC 29 0 576712 576712 g, Pilot.NodesU.recC 29 0 576712 576712 h], x < 2 ^ 768 :=
  lt8 (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)
theorem lcT {a b c d e f g h : ℕ} :
    ∀ x ∈ [Pilot.NodesU.recT 78 0 576712 a, Pilot.NodesU.recC 29 0 576712 576712 b,
      Pilot.NodesU.recC 29 0 576712 576712 c, Pilot.NodesU.recC 29 0 576712 576712 d,
      Pilot.NodesU.recC 29 0 576712 576712 e, Pilot.NodesU.recC 29 0 576712 576712 f,
      Pilot.NodesU.recC 29 0 576712 576712 g, Pilot.NodesU.recC 29 0 576712 576712 h], x < 2 ^ 768 :=
  lt8 (lT _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _) (lc _)
theorem oneC {j e X : ℕ} {xs : List ℕ} (hs : p65.srcs1.getD j (0, 0, 0) = (1, X, e))
    (hX : X = Pilot.NodesU.catW 768 xs) (hxs : ∀ x ∈ xs, x < 2 ^ 768) (he : e < xs.length)
    (hxe : xs.getD e 0 = Pilot.NodesU.recC 29 0 576712 576712 (Pilot.Q65.wr j).A) (hb : p65.t.biasA j ≠ 0)
    (r : UWordF.RepC5 p65.q p65.t p65.P.R p65.M Node.cap p65.a0 29 761985 (Pilot.Q65.wr j) j) :
    BridgeU.SrcOK p65 1 j := by
  obtain ⟨-, -, -, ha, -⟩ := r
  exact UWord.srcOK_oneC (p := p65) hs hX hxs he hxe hb
    (UWord.rep_dU1 (p := p65) hq65 hR65 (K := 761985) (by decide) ha)
theorem tB65 : UWord.TOutB p65.TW p65.nW p65.B [683690, 555810, 427930, 300051, 172170, 44291]
    [761985, 634105, 506225, 378346, 250465, 122586]
    (UBox.tlev (UWord.tIn p65) ⟨761985, 634105, 506225, 378346, 250465, 122586⟩) Pilot.Nd65.xT.val := by
  obtain ⟨t0, tw, tr, ta, tm⟩ := UWordF.tWords (p := p65) hR65 UW65.hp65 hq65 (by decide) Glue65.WC65
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW65.fit65 UW65.hFT65
  obtain ⟨b0, bw, br, ba, bm, -⟩ := UWordF.tBounds (p := p65) hR65 UW65.hp65 hq65 (by decide) Glue65.WC65
    (by decide) (by decide +kernel) UW65.fit65 (by decide)
  have w0 := congrArg Pilot.Check95.WR.P0 UW65.wr0
  have ww := congrArg Pilot.Check95.WR.W UW65.wr0
  have wr' := congrArg Pilot.Check95.WR.R1 UW65.wr0
  have wa := congrArg Pilot.Check95.WR.A UW65.wr0
  have wm := congrArg Pilot.Check95.WR.Am UW65.wr0
  exact UBoxT3.boxT3_out (I := UWord.tIn p65) Pilot.Nd65.xT.property Pilot.Nd65.kT (w0.trans t0) (ww.trans tw)
    (wr'.trans tr) (wa.trans ta) (wm.trans tm) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm65
    (by decide +kernel) b0 bw br ba bm rfl
theorem tIn_na (p : BridgeU.ParamsU) [NeZero p.q] : (UWord.tIn p).na = p.n1 := rfl
theorem tIn_fa (p : BridgeU.ParamsU) [NeZero p.q] :
    (UWord.tIn p).fa = UWord.totF (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1) p.a0 := rfl
theorem hVA : (Pilot.Q65.wr 0).A = packed p65.TW p65.n1 (BridgeU.totU p65 1) := by
  obtain ⟨-, -, -, ta, -⟩ := UWordF.tWords (p := p65) hR65 UW65.hp65 hq65 (by decide) Glue65.WC65
    (by decide) (by decide +kernel) (by decide) (by norm_num) UW65.fit65 UW65.hFT65
  rw [tIn_na, tIn_fa] at ta
  refine ((congrArg Pilot.Check95.WR.A UW65.wr0).trans ta).trans
    (pack_congr p65.TW p65.n1 (f := UWord.totF (ChainLinkG.Fk (ClassQ.kq p65.q) p65.P.R p65.M Node.cap 1) p65.a0)
      (g := BridgeU.totU p65 1) fun L _ => ?_)
  exact (UWord.totU_totF plan65 hq65 hR65 le_rfl (by norm_num) L).symm
theorem hlt1 : ∀ L < p65.n1, BridgeU.totU p65 1 L < 2 ^ p65.B := by
  obtain ⟨-, -, -, -, -, hA⟩ := UWordF.tBounds (p := p65) hR65 UW65.hp65 hq65 (by decide) Glue65.WC65
    (by decide) (by decide +kernel) UW65.fit65 (by decide)
  intro L _
  rw [UWord.totU_totF plan65 hq65 hR65 le_rfl (by norm_num) L]
  exact hA L
theorem o0 : BridgeU.SrcOK p65 1 0 :=
  UWord.srcOK_oneT plan65 (X := Pilot.Nd65.x1_0.val) rfl Pilot.Nd65.x1_0.property hVA hlt1
theorem o1 : BridgeU.SrcOK p65 1 1 := oneC (j := 1) (e := 1) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd1 (by decide +kernel) UW65.rc1
theorem o2 : BridgeU.SrcOK p65 1 2 := oneC (j := 2) (e := 2) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd2 (by decide +kernel) UW65.rc2
theorem o3 : BridgeU.SrcOK p65 1 3 := oneC (j := 3) (e := 3) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd3 (by decide +kernel) UW65.rc3
theorem o4 : BridgeU.SrcOK p65 1 4 := oneC (j := 4) (e := 4) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd4 (by decide +kernel) UW65.rc4
theorem o5 : BridgeU.SrcOK p65 1 5 := oneC (j := 5) (e := 5) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd5 (by decide +kernel) UW65.rc5
theorem o6 : BridgeU.SrcOK p65 1 6 := oneC (j := 6) (e := 6) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd6 (by decide +kernel) UW65.rc6
theorem o7 : BridgeU.SrcOK p65 1 7 := oneC (j := 7) (e := 7) (X := Pilot.Nd65.x1_0.val) rfl
  Pilot.Nd65.x1_0.property lcT (by decide) gd7 (by decide +kernel) UW65.rc7
theorem o8 : BridgeU.SrcOK p65 1 8 := oneC (j := 8) (e := 0) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd0 (by decide +kernel) UW65.rc8
theorem o9 : BridgeU.SrcOK p65 1 9 := oneC (j := 9) (e := 1) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd1 (by decide +kernel) UW65.rc9
theorem o10 : BridgeU.SrcOK p65 1 10 := oneC (j := 10) (e := 2) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd2 (by decide +kernel) UW65.rc10
theorem o11 : BridgeU.SrcOK p65 1 11 := oneC (j := 11) (e := 3) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd3 (by decide +kernel) UW65.rc11
theorem o12 : BridgeU.SrcOK p65 1 12 := oneC (j := 12) (e := 4) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd4 (by decide +kernel) UW65.rc12
theorem o13 : BridgeU.SrcOK p65 1 13 := oneC (j := 13) (e := 5) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd5 (by decide +kernel) UW65.rc13
theorem o14 : BridgeU.SrcOK p65 1 14 := oneC (j := 14) (e := 6) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd6 (by decide +kernel) UW65.rc14
theorem o15 : BridgeU.SrcOK p65 1 15 := oneC (j := 15) (e := 7) (X := Pilot.Nd65.x1_1.val) rfl
  Pilot.Nd65.x1_1.property lcs (by decide) gd7 (by decide +kernel) UW65.rc15
theorem o16 : BridgeU.SrcOK p65 1 16 := oneC (j := 16) (e := 0) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd0 (by decide +kernel) UW65.rc16
theorem o17 : BridgeU.SrcOK p65 1 17 := oneC (j := 17) (e := 1) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd1 (by decide +kernel) UW65.rc17
theorem o18 : BridgeU.SrcOK p65 1 18 := oneC (j := 18) (e := 2) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd2 (by decide +kernel) UW65.rc18
theorem o19 : BridgeU.SrcOK p65 1 19 := oneC (j := 19) (e := 3) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd3 (by decide +kernel) UW65.rc19
theorem o20 : BridgeU.SrcOK p65 1 20 := oneC (j := 20) (e := 4) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd4 (by decide +kernel) UW65.rc20
theorem o21 : BridgeU.SrcOK p65 1 21 := oneC (j := 21) (e := 5) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd5 (by decide +kernel) UW65.rc21
theorem o22 : BridgeU.SrcOK p65 1 22 := oneC (j := 22) (e := 6) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd6 (by decide +kernel) UW65.rc22
theorem o23 : BridgeU.SrcOK p65 1 23 := oneC (j := 23) (e := 7) (X := Pilot.Nd65.x1_2.val) rfl
  Pilot.Nd65.x1_2.property lcs (by decide) gd7 (by decide +kernel) UW65.rc23
theorem o24 : BridgeU.SrcOK p65 1 24 := oneC (j := 24) (e := 0) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd0 (by decide +kernel) UW65.rc24
theorem o25 : BridgeU.SrcOK p65 1 25 := oneC (j := 25) (e := 1) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd1 (by decide +kernel) UW65.rc25
theorem o26 : BridgeU.SrcOK p65 1 26 := oneC (j := 26) (e := 2) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd2 (by decide +kernel) UW65.rc26
theorem o27 : BridgeU.SrcOK p65 1 27 := oneC (j := 27) (e := 3) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd3 (by decide +kernel) UW65.rc27
theorem o28 : BridgeU.SrcOK p65 1 28 := oneC (j := 28) (e := 4) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd4 (by decide +kernel) UW65.rc28
theorem o29 : BridgeU.SrcOK p65 1 29 := oneC (j := 29) (e := 5) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd5 (by decide +kernel) UW65.rc29
theorem o30 : BridgeU.SrcOK p65 1 30 := oneC (j := 30) (e := 6) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd6 (by decide +kernel) UW65.rc30
theorem o31 : BridgeU.SrcOK p65 1 31 := oneC (j := 31) (e := 7) (X := Pilot.Nd65.x1_3.val) rfl
  Pilot.Nd65.x1_3.property lcs (by decide) gd7 (by decide +kernel) UW65.rc31
theorem o32 : BridgeU.SrcOK p65 1 32 := oneC (j := 32) (e := 0) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd0 (by decide +kernel) UW65.rc32
theorem o33 : BridgeU.SrcOK p65 1 33 := oneC (j := 33) (e := 1) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd1 (by decide +kernel) UW65.rc33
theorem o34 : BridgeU.SrcOK p65 1 34 := oneC (j := 34) (e := 2) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd2 (by decide +kernel) UW65.rc34
theorem o35 : BridgeU.SrcOK p65 1 35 := oneC (j := 35) (e := 3) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd3 (by decide +kernel) UW65.rc35
theorem o36 : BridgeU.SrcOK p65 1 36 := oneC (j := 36) (e := 4) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd4 (by decide +kernel) UW65.rc36
theorem o37 : BridgeU.SrcOK p65 1 37 := oneC (j := 37) (e := 5) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd5 (by decide +kernel) UW65.rc37
theorem o38 : BridgeU.SrcOK p65 1 38 := oneC (j := 38) (e := 6) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd6 (by decide +kernel) UW65.rc38
theorem o39 : BridgeU.SrcOK p65 1 39 := oneC (j := 39) (e := 7) (X := Pilot.Nd65.x1_4.val) rfl
  Pilot.Nd65.x1_4.property lcs (by decide) gd7 (by decide +kernel) UW65.rc39
theorem o40 : BridgeU.SrcOK p65 1 40 := oneC (j := 40) (e := 0) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd0 (by decide +kernel) UW65.rc40
theorem o41 : BridgeU.SrcOK p65 1 41 := oneC (j := 41) (e := 1) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd1 (by decide +kernel) UW65.rc41
theorem o42 : BridgeU.SrcOK p65 1 42 := oneC (j := 42) (e := 2) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd2 (by decide +kernel) UW65.rc42
theorem o43 : BridgeU.SrcOK p65 1 43 := oneC (j := 43) (e := 3) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd3 (by decide +kernel) UW65.rc43
theorem o44 : BridgeU.SrcOK p65 1 44 := oneC (j := 44) (e := 4) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd4 (by decide +kernel) UW65.rc44
theorem o45 : BridgeU.SrcOK p65 1 45 := oneC (j := 45) (e := 5) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd5 (by decide +kernel) UW65.rc45
theorem o46 : BridgeU.SrcOK p65 1 46 := oneC (j := 46) (e := 6) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd6 (by decide +kernel) UW65.rc46
theorem o47 : BridgeU.SrcOK p65 1 47 := oneC (j := 47) (e := 7) (X := Pilot.Nd65.x1_5.val) rfl
  Pilot.Nd65.x1_5.property lcs (by decide) gd7 (by decide +kernel) UW65.rc47
theorem one65 : ∀ j < 48, BridgeU.SrcOK p65 1 j := by
  intro j hj
  interval_cases j
  exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21,
    o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, o37, o38, o39, o40, o41, o42, o43,
    o44, o45, o46, o47]
theorem hsT : ∀ i < 6, (p65.srcs.getD i []).getD 0 (0, 0, 0) = (0, Pilot.Nd65.xT.val, i) := by
  intro i hi
  interval_cases i <;> rfl
theorem sT : ∀ i < 6, BridgeU.SrcOK p65 (i + 2) 0 :=
  UWord.srcOK_T plan65 hq65 hR65 hC65 ha065 hbs65 hm65 tB65 (by decide +kernel) hmk65 hsT
theorem z21 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p65 (i + 2) (21 + c) :=
  UWordF2.srcZg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxZ_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 21)) Pilot.Nd65.xU3.property Pilot.Nd65.kU3 hm65
      (by decide) (by decide) rfl rfl) UW65.rc21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem z22 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p65 (i + 2) (22 + c) :=
  UWordF2.srcZg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxZ_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 22)) Pilot.Nd65.xU1.property Pilot.Nd65.kU1 hm65
      (by decide) (by decide) rfl rfl) UW65.rc22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem z23 : ∀ i < 6, ∀ c < 1, BridgeU.SrcOK p65 (i + 2) (23 + c) :=
  UWordF2.srcZg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxZ_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 23)) Pilot.Nd65.xU2.property Pilot.Nd65.kU2 hm65
      (by decide) (by decide) rfl rfl) UW65.rc23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e13 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (13 + c) :=
  UWordF2.srcEg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxE_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 13)) Pilot.Nd65.xU12.property Pilot.Nd65.kU12 hm65
      (by decide) (by decide) rfl rfl) UW65.rc13 UW65.rc14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e36 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (36 + c) :=
  UWordF2.srcEg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxE_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 36)) Pilot.Nd65.xU4.property Pilot.Nd65.kU4 hm65
      (by decide) (by decide) rfl rfl) UW65.rc36 UW65.rc37 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e38 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (38 + c) :=
  UWordF2.srcEg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxE_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 38)) Pilot.Nd65.xU11.property Pilot.Nd65.kU11 hm65
      (by decide) (by decide) rfl rfl) UW65.rc38 UW65.rc39 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem e40 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (40 + c) :=
  UWordF2.srcEg hq65 hR65 hC65 ha065 hbs65
    (UBox.boxE_outJ (J := ULink.oIQ p65 (ULink.chiQ p65 40)) Pilot.Nd65.xU13.property Pilot.Nd65.kU13 hm65
      (by decide) (by decide) rfl rfl) UW65.rc40 UW65.rc41 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hmk65 (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g15 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (15 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 15)) Pilot.Nd65.xU6.property Pilot.Nd65.kU6
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc15 UW65.rc16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g17 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (17 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 17)) Pilot.Nd65.xU9.property Pilot.Nd65.kU9
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc17 UW65.rc18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g19 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (19 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 19)) Pilot.Nd65.xU8.property Pilot.Nd65.kU8
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc19 UW65.rc20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g42 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (42 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 42)) Pilot.Nd65.xU7.property Pilot.Nd65.kU7
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc42 UW65.rc43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g44 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (44 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 44)) Pilot.Nd65.xU5.property Pilot.Nd65.kU5
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc44 UW65.rc45
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem g46 : ∀ i < 6, ∀ c < 2, BridgeU.SrcOK p65 (i + 2) (46 + c) :=
  UWordF2.srcB2 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 46)) Pilot.Nd65.xU10.property Pilot.Nd65.kU10
      SchemeT.okGauss SchemeT.idGauss hm65 (by decide) (by decide) rfl rfl) UW65.rc46 UW65.rc47
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c1 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (1 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 1)) Pilot.Nd65.xU17.property Pilot.Nd65.kU17
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc1 UW65.rc2 UW65.rc3 UW65.rc4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c5 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (5 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 5)) Pilot.Nd65.xU16.property Pilot.Nd65.kU16
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc5 UW65.rc6 UW65.rc7 UW65.rc8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c9 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (9 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 9)) Pilot.Nd65.xU18.property Pilot.Nd65.kU18
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc9 UW65.rc10 UW65.rc11
    UW65.rc12 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c24 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (24 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 24)) Pilot.Nd65.xU19.property Pilot.Nd65.kU19
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc24 UW65.rc25 UW65.rc26
    UW65.rc27 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c28 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (28 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 28)) Pilot.Nd65.xU14.property Pilot.Nd65.kU14
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc28 UW65.rc29 UW65.rc30
    UW65.rc31 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem c32 : ∀ i < 6, ∀ c < 4, BridgeU.SrcOK p65 (i + 2) (32 + c) :=
  UWordF2.srcB4 hq65 hR65 hC65 ha065 hbs65
    (UBox.boxB_out (I := ULink.oIQ p65 (ULink.chiQ p65 32)) Pilot.Nd65.xU15.property Pilot.Nd65.kU15
      SchemeT.okCyc12 SchemeT.idCyc12 hm65 (by decide) (by decide) rfl rfl) UW65.rc32 UW65.rc33 UW65.rc34
    UW65.rc35 (by decide +kernel) (by decide +kernel) (by decide +kernel) hmk65
    (by intro i hi c hc; interval_cases i <;> interval_cases c <;> rfl) (by decide +kernel)
theorem high65 : ∀ i < 6, ∀ j < 48, BridgeU.SrcOK p65 (i + 2) j := by
  intro i hi j hj
  interval_cases j
  exacts [sT i hi, c1 i hi 0 (by norm_num), c1 i hi 1 (by norm_num), c1 i hi 2 (by norm_num),
    c1 i hi 3 (by norm_num), c5 i hi 0 (by norm_num), c5 i hi 1 (by norm_num), c5 i hi 2 (by norm_num),
    c5 i hi 3 (by norm_num), c9 i hi 0 (by norm_num), c9 i hi 1 (by norm_num), c9 i hi 2 (by norm_num),
    c9 i hi 3 (by norm_num), e13 i hi 0 (by norm_num), e13 i hi 1 (by norm_num), g15 i hi 0 (by norm_num),
    g15 i hi 1 (by norm_num), g17 i hi 0 (by norm_num), g17 i hi 1 (by norm_num), g19 i hi 0 (by norm_num),
    g19 i hi 1 (by norm_num), z21 i hi 0 (by norm_num), z22 i hi 0 (by norm_num), z23 i hi 0 (by norm_num),
    c24 i hi 0 (by norm_num), c24 i hi 1 (by norm_num), c24 i hi 2 (by norm_num), c24 i hi 3 (by norm_num),
    c28 i hi 0 (by norm_num), c28 i hi 1 (by norm_num), c28 i hi 2 (by norm_num), c28 i hi 3 (by norm_num),
    c32 i hi 0 (by norm_num), c32 i hi 1 (by norm_num), c32 i hi 2 (by norm_num), c32 i hi 3 (by norm_num),
    e36 i hi 0 (by norm_num), e36 i hi 1 (by norm_num), e38 i hi 0 (by norm_num), e38 i hi 1 (by norm_num),
    e40 i hi 0 (by norm_num), e40 i hi 1 (by norm_num), g42 i hi 0 (by norm_num), g42 i hi 1 (by norm_num),
    g44 i hi 0 (by norm_num), g44 i hi 1 (by norm_num), g46 i hi 0 (by norm_num), g46 i hi 1 (by norm_num)]
theorem hS65 : ∀ k, 1 ≤ k → k ≤ 7 → ∀ j < p65.t.J, BridgeU.SrcOK p65 k j := by
  have hJ : p65.t.J = 48 := by decide +kernel
  intro k hk1 hk7 j hj
  rw [hJ] at hj
  by_cases hk : k = 1
  · subst hk
    exact one65 j hj
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    exact high65 i (by omega) j hj
theorem cnt65 : BridgeU.CntOK p65 := ULink.cntOK_of hq65 hR65 hC65 hbs65
theorem lowCert65 : LowCert 65 :=
  BridgeUN.lowCertU (p := p65) (D := 280) nd65 hS65 cnt65 (by decide) (by decide) LongQ65.longCert ThrQ65.o1
    ThrQ65.o2
end CutSound.LowU65
end
end
section
noncomputable section
namespace CutSound.Glue69
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig69 : contig (fun x : Pilot.SegBox Pilot.Q69.sg => x.1) (fun x => x.2.2.2.1) 415236 S1G69.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end69 : endJ (fun x : Pilot.SegBox Pilot.Q69.sg => x.1) 415236 S1G69.segs = 2287849 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len69 : S1G69.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo69w : Edge.edgeOk Pilot.Q69.seed 415236 43 = true := by
  decide +kernel
theorem hi69w : Edge.edgeOk Pilot.Q69.seed 2287849 1000004091 = true := by
  decide +kernel
theorem mx69w : Edge.edgeOk Pilot.Q69.seed 1562378 1399989 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 36800) 415236 ≤ 43 := by
  rw [show (3:ℕ) * 36800 = 110400 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G69.cover (by norm_num) lo69w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 36800) 2287849 := by
  rw [show (3:ℕ) * 36800 = 110400 by norm_num, ← Edge.edgeOk_sound S1G69.cover (by norm_num) hi69w]
  decide
theorem e_mx : 1399989 = Edge.ideal (3 * 36800) (3 * (138412 + 382380) + 2) := by
  rw [show (3:ℕ) * 36800 = 110400 by norm_num, show 3 * (138412 + 382380) + 2 = 1562378 by norm_num]
  exact Edge.edgeOk_sound S1G69.cover (by norm_num) mx69w
theorem WC69 : PWordG.WinCtx 36800 1399989 Node.cap 138412 624205 382380 0 0 415236 2287849 where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := e_lo
  ehi := e_hi
  emx := e_mx
theorem perm69 : ((List.range CMap69.t.nc).map
    (fun x => S1DigQ.rowI 69 (CMap69.t.res.getD x 0))).Perm Pilot.Q69.us := by
  decide +kernel
theorem FC69 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q69.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 69 110400 1000000001 138412 415236 2287849 624205 20 Pilot.Q69.cfg S1G69.segs
    (Pilot.WordsP.hsOf Pilot.Q69.rs) (Pilot.S69.l22 ++ Pilot.S69.l23 ++ Pilot.S69.l24) where
  cfgOk := List.all_eq_true.mp S1G69.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G69.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G69.elem hx
    exact PWordSeg.bcnt64 S1G69.cover hj ⟨hb1, hb2⟩ h3 h17 S1G69.hodd S1G69.hq3 S1G69.hqL S1G69.hcap
      (S1G69.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G69.part hx hsp
  hc := contig69
  hend := end69
  len := len69
  ha := by decide
  hS := by decide
  ehl := S1G69.hl
  els := S1G69.lval
theorem T69 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q69.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 69 110400 1000000001 27 Pilot.Q69.cfg Pilot.Q69.us S1G69.segs where
  tsl := fun x hx => S1G69.tslice hx
  tOk := S1G69.tOk
end CutSound.Glue69
end
end
section
namespace Pilot.Nd75
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PF012 : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyPF false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8) fun ok a1 a2 a3 =>
    recB2 0 254749320 (ok && fitW 254749320 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PF012 : ckTop 764247960 xC5PF012.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PG012V : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyPG false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 254749320 xC5PF012.val) (fldAt 254749320 254749320 xC5PF012.val) (fldAt 509498640 254749320 xC5PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 254749323 (ok && fitW 254749323 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PG012V : ckTop 509498646 xC5PG012V.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L2x : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    withChk 52353400 true (extW 270 5 27 96946 [846570, 846570] (bias2 cs [(fldAt 0 254749323 xC5PG012V.val), (fldAt 254749323 254749323 xC5PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L2x : ckTop 52353400 xC5L2x.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3r : {v : Nat // v = cstL3c 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC3c false false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8)
      (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) fun ok v =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3r : ckTop 26176700 xC5L3r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3i : {v : Nat // v = cstL3c 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC3c true false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8)
      (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) fun ok v =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3i : ckTop 26176700 xC5L3i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4r : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC4c false false 0 5 cs 27 (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) fun v =>
    recB2 26176700 169243023 (true && fitW 169243023 [v]) (extW 270 5 27 96946 [529880] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4r : ckTop 195419723 xC5L4r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4i : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC4c true false 0 5 cs 27 (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) fun v =>
    recB2 26176700 169243023 (true && fitW 169243023 [v]) (extW 270 5 27 96946 [529880] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4i : ckTop 195419723 xC5L4i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5r : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC5c false false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8)
      (fldAt 26176700 169243023 xC5L4r.val) (fldAt 26176700 169243023 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26176700 40983840 (ok && fitW 40983840 [vh]) (extW 270 5 27 96946 [371536] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5r : ckTop 67160540 xC5L5r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5i : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC5c true false 0 5 27 cs ⟨false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 7) (Pilot.Q75.wr 8)
      (fldAt 26176700 169243023 xC5L4r.val) (fldAt 26176700 169243023 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26176700 40983840 (ok && fitW 40983840 [vh]) (extW 270 5 27 96946 [371536] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5i : ckTop 67160540 xC5L5i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L67 : {v : Nat // v = cstL47 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC6 false 0 5 cs 27 (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) (fldAt 26176700 169243023 xC5L4r.val) (fldAt 26176700 169243023 xC5L4i.val) fun re6 im6 =>
    chainC7 false 0 5 cs 27 (fldAt 0 254749323 xC5PG012V.val) (fldAt 254749323 254749323 xC5PG012V.val) (fldAt 26176700 40983840 xC5L5r.val) (fldAt 26176700 40983840 xC5L5i.val) fun re7 im7 =>
    withChk 104706800 true (extW 270 5 27 96946 [213190, 213190, 54846, 54846] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L67 : ckTop 104706800 xC5L67.val = true := by
  decide +kernel
end Pilot.Nd75
end
section
noncomputable section
namespace CutSound.ThrQ91
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨21850, 603737, 50313, 65531, 1⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q91_r21850
theorem chks : ∀ k < 8, Pilot.Thr.groupOk Pilot.Th91.c P.N (Pilot.Th91.tlWf (Pilot.Th91.sg k)) (Pilot.Th91.thWf (Pilot.Th91.sg k))
    (gBase P (Pilot.Th91.sg k)) (Pilot.Th91.sA k) (Pilot.Th91.sB k) (Pilot.Th91.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th91.chk0
  · exact Pilot.Th91.chk1
  · exact Pilot.Th91.chk2
  · exact Pilot.Th91.chk3
  · exact Pilot.Th91.chk4
  · exact Pilot.Th91.chk5
  · exact Pilot.Th91.chk6
  · exact Pilot.Th91.chk7
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q91_r21850 658146 12062208278910 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th91.c.R (Pilot.Th91.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q91_r21850 (by norm_num) topOk
  show Edge.ideal 21850 658146 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th91.c.R) 1 (Edge.unit Pilot.Th91.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th91.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th91.c.R) (n := 12) (s := Pilot.Th91.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th91.c.f = Node.fac 91 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 91 = 72 by decide]
  rfl
theorem o2 : O2q 91 P 217 Pilot.Th91.tlWf Pilot.Th91.thWf :=
  ThrGen.o2_gen 91 P Pilot.Th91.c 217 Pilot.Th91.tlWf Pilot.Th91.thWf 8 Pilot.Th91.sg Pilot.Th91.sA Pilot.Th91.sB Pilot.Th91.sp Pilot.Th91.pagesAll Pilot.Th91.s3 Pilot.Th91.jb Pilot.Th91.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th91.jbOk Pilot.Th91.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := Pilot.Th91.sp)) chks
end CutSound.ThrQ91
end
end
