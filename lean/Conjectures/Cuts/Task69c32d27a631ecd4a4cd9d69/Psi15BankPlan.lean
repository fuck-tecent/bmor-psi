import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankInfra

noncomputable section

namespace M69c.Psi15

open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiLogGrid ChebyshevRangeA94d.PsiHybrid
open ChebyshevRangeA94d.PsiAffine ChebyshevRangeA94d.PsiVariantWalk

/-! ## Plan parameters, grids, products, sections, and 1-lane page-group verification -/

def CWQ5 : ℕ := 16359883
def HQ1_5 : ℕ := 122614679
def HQ2_5 : ℕ := 138974562
def TQ5 : ℕ := 155334443
def TT5 : ℕ := 261590425
def UQ5 : ℕ := 261788957

def pl2_5 : List Psi14.Pc := [(106254796, 117323004, 346248618, 368043753), (117323004, 128391212, 335180410, 356975545), (128391212, 139459420, 324112202, 345907337), (139459420, 150527628, 313043994, 334839129), (150527628, 161595836, 301975786, 323770921), (161595836, 172664044, 290907578, 312702713), (172664044, 183732252, 279839370, 301634505), (183732252, 194800460, 268771162, 290566297), (194800460, 205868668, 257702954, 279498089), (205868668, 216936876, 246634746, 268429881), (216936876, 228005084, 235566538, 257361673), (228005084, 239073291, 224498331, 246293465)]
def pl3a_5 : List Psi14.Pc := [(106254796, 132818495, 330753127, 368043753), (132818495, 159382194, 304189428, 341480054), (159382194, 185945893, 277625729, 314916355)]
def pl3b_5 : List Psi14.Pc := [(185945893, 204857026, 258714596, 288352656), (204857026, 223768159, 239803463, 269441523), (223768159, 242679292, 220892330, 250530390), (242679292, 261590425, 212509592, 231619257)]
def pl4_5 : List Psi14.Pc := [(212509592, 228936047, 234635575, 261788957), (228936047, 245362502, 218209120, 245362502), (245362502, 261788957, 212509592, 228936047)]

def gridB5 : List ℕ := [106254796, 117323004, 128391212, 132818495, 139459420, 150527628, 159382194, 161595836, 172664044, 183732252, 185945893, 194800460, 204857026, 205868668, 216936876, 223768159, 224498331, 228005084, 235566538, 239073291, 242679292, 246634746, 257702954, 261590425, 268771162, 279839370, 290907578, 301975786, 313043994, 324112202, 335180410, 346248618]
def gridQ5 : List ℕ := [212509592, 220892330, 239803463, 258714596, 277625729, 304189428, 330753127]
def gridQ25 : List ℕ := [212509592, 218209120, 228936047, 234635575, 245362502, 261788957]

noncomputable def mhi5 : ℕ := Psi14.hiMask EX NM
noncomputable def msel5 : ℕ := Psi14.selMask (Nat.succ (Nat.div NM 4))
noncomputable def slV5 (t len : ℕ) : ℕ := Psi14.vSlice bankSlice5 TM t len

noncomputable def rAA5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 TA (Nat.sub HQ1_5 TA)) (bankSlice5 TA (Nat.sub HQ1_5 TA))
noncomputable def rAB5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 TA (Nat.sub HQ1_5 TA)) (bankSlice5 HQ1_5 (Nat.sub HQ2_5 HQ1_5))
noncomputable def rAC5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 TA (Nat.sub HQ1_5 TA)) (bankSlice5 HQ2_5 (Nat.sub TQ5 HQ2_5))
noncomputable def rBB5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankSlice5 HQ1_5 (Nat.sub HQ2_5 HQ1_5))
noncomputable def rBC5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankSlice5 HQ2_5 (Nat.sub TQ5 HQ2_5))
noncomputable def rCC5 : ℕ := Psi14.pfull mhi5 msel5 (bankSlice5 HQ2_5 (Nat.sub TQ5 HQ2_5)) (bankSlice5 HQ2_5 (Nat.sub TQ5 HQ2_5))

noncomputable def slQ2_5 (t len : ℕ) : ℕ := Psi14.six rAA5 rAB5 rAC5 rBB5 rBC5 rCC5 TA HQ1_5 HQ2_5 t len

noncomputable def vals2_5 : List ℕ := pl2_5.map (Psi14.pieceVal mhi5 msel5 bankSlice5 slV5 KS WN)
noncomputable def vals3a_5 : List ℕ := pl3a_5.map (Psi14.pieceVal mhi5 msel5 bankSlice5 Psi14.slQ KS WN)
noncomputable def vals3b_5 : List ℕ := pl3b_5.map (Psi14.pieceVal mhi5 msel5 bankSlice5 Psi14.slQ KS WN)
noncomputable def vals4_5 : List ℕ := pl4_5.map (Psi14.pieceVal mhi5 msel5 slQ2_5 slQ2_5 KS WN)

noncomputable def secLen5 (s : ℕ) : ℕ :=
  Nat.sub (cond (Nat.ble (Nat.add (Psi14.secOff (Nat.succ s)) 16) WN) (Nat.add (Psi14.secOff (Nat.succ s)) 16) WN) (Psi14.secOff s)

noncomputable def sec2_5 (s : ℕ) : ℕ := Psi14.secSum vals2_5 (Psi14.secOff s) (secLen5 s)
noncomputable def sec3_5 (s : ℕ) : ℕ :=
  Nat.add (Psi14.secSum vals3a_5 (Psi14.secOff s) (secLen5 s)) (Nat.mul 3 (Psi14.secSum vals3b_5 (Psi14.secOff s) (secLen5 s)))
noncomputable def sec4_5 (s : ℕ) : ℕ := Psi14.secSum vals4_5 (Psi14.secOff s) (secLen5 s)

noncomputable def cumB5 : ℕ := Psi14.cumTab bankSlice5 gridB5 (gridB5.headD 0) 0 0
noncomputable def cumQ5 : ℕ := Psi14.cumTab Psi14.slQ gridQ5 (gridQ5.headD 0) 0 0
noncomputable def cumQ2_5 : ℕ := Psi14.cumTab slQ2_5 gridQ25 (gridQ25.headD 0) 0 0

noncomputable def tot2_5 : ℕ × ℕ := Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumV cumB5 gridB5 TM) pl2_5 vals2_5
noncomputable def tot3_5 : ℕ × ℕ :=
  let a := Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3a_5 vals3a_5
  let b := Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3b_5 vals3b_5
  (Nat.add a.1 (Nat.mul 3 b.1), Nat.add a.2 (Nat.mul 3 b.2))
noncomputable def tot4_5 : ℕ × ℕ := Psi14.planTot WN (Psi14.cumAt cumQ2_5 gridQ25) (Psi14.cumAt cumQ2_5 gridQ25) pl4_5 vals4_5
noncomputable def st0_5 : ℕ := Psi14.packSt tot2_5.1 tot2_5.2 tot3_5.1 tot3_5.2 tot4_5.1 tot4_5.2

noncomputable def tot2T5 (cB : ℕ) (t2 : List ℕ) : ℕ × ℕ := Psi14.planTotT (Psi14.cumAt cB gridB5) (Psi14.cumV cB gridB5 TM) pl2_5 t2
noncomputable def tot3T5 (cB cQ : ℕ) (t3a t3b : List ℕ) : ℕ × ℕ :=
  let a := Psi14.planTotT (Psi14.cumAt cB gridB5) (Psi14.cumAt cQ gridQ5) pl3a_5 t3a
  let b := Psi14.planTotT (Psi14.cumAt cB gridB5) (Psi14.cumAt cQ gridQ5) pl3b_5 t3b
  (Nat.add a.1 (Nat.mul 3 b.1), Nat.add a.2 (Nat.mul 3 b.2))
noncomputable def tot4T5 (cR : ℕ) (t4 : List ℕ) : ℕ × ℕ := Psi14.planTotT (Psi14.cumAt cR gridQ25) (Psi14.cumAt cR gridQ25) pl4_5 t4

noncomputable def stAt5 (k : ℕ) : ℕ :=
  Psi14.packSt (countBefore pairs5 (Psi14.tag2 Psi14.tg) k) (massBefore pairs5 (Psi14.tag2 Psi14.tg) k)
    (countBefore triples5 (Psi14.tag3 Psi14.tg) k) (massBefore triples5 (Psi14.tag3 Psi14.tg) k)
    (countBefore quads5 (Psi14.tag4 Psi14.tg) k) (massBefore quads5 (Psi14.tag4 Psi14.tg) k)

noncomputable def upL5 (k : ℕ) : ℕ :=
  (6 * W25 Psi14.tg (k + 1) + 3 * W45 Psi14.tg (k + 1) + 12 * (N25 Psi14.tg (k + 1) + N45 Psi14.tg (k + 1)) + N35 Psi14.tg (k - 4)) - 4 * W35 Psi14.tg (k - 4)

structure CfgOK5 : Prop where
  hE : EX ≤ 13
  hE1 : 1 ≤ EX
  hNM : NM ≤ 67108864
  hTA : TA ≤ Nat.pred (Psi14.tg 563)
  hHP0 : TA ≤ HP1
  hHP1 : HP1 ≤ HP2
  hHP2 : HP2 ≤ TP
  hTP : TP ≤ TT5
  hTM : TA ≤ TM
  hHQ0 : TA ≤ HQ1_5
  hHQ1 : HQ1_5 ≤ HQ2_5
  hHQ2 : HQ2_5 ≤ TQ5
  w2 : KS + WN ≤ 2 * TM
  w3 : KS + WN ≤ 2 * TP + TA
  u4 : KS + WN ≤ UQ5 + 2 * TA
  sAA : 2 * (HP1 - TA) ≤ NM
  sBB : 2 * (HP2 - HP1) ≤ NM
  sCC : 2 * (TP - HP2) ≤ NM
  tAA : 2 * (HQ1_5 - TA) ≤ NM
  tBB : 2 * (HQ2_5 - HQ1_5) ≤ NM
  tCC : 2 * (TQ5 - HQ2_5) ≤ NM
  p2 : Psi14.PlanOK KS WN NM TA TA TM pl2_5
  p3a : Psi14.PlanOK KS WN NM (2 * TA) TA TP pl3a_5
  p3b : Psi14.PlanOK KS WN NM (2 * TA) TP TT5 pl3b_5
  p4 : Psi14.PlanOK KS WN NM (2 * TA) (2 * TA) UQ5 pl4_5
  g2 : Psi14.OnGrid gridB5 gridB5 pl2_5
  g3a : Psi14.OnGrid gridB5 gridQ5 pl3a_5
  g3b : Psi14.OnGrid gridB5 gridQ5 pl3b_5
  g4 : Psi14.OnGrid gridQ25 gridQ25 pl4_5
  gB : Psi14.GridOK gridB5 ∧ gridB5.headD 0 ≤ TA ∧ TM ∈ gridB5
  gQ : Psi14.GridOK gridQ5 ∧ gridQ5.headD 0 ≤ 2 * TA
  gQ2 : Psi14.GridOK gridQ25 ∧ gridQ25.headD 0 ≤ 2 * TA
  n2 : pl2_5.length * 2 ^ EX ≤ 65536
  n3 : (pl3a_5.length + 3 * pl3b_5.length) * 2 ^ EX ≤ 65536
  n4 : pl4_5.length * 2 ^ EX ≤ 65536
  nQ : 9 * 2 ^ EX ≤ 65536
  kp : KS + 8 ≤ K0
  k1 : K1 + 8 < KS + NG * GK
  k32 : KS + WN ≤ 500000000

structure FlagsOK5 : Prop where
  gAA : 1 ≤ rAA5
  gAB : 1 ≤ rAB5
  gAC : 1 ≤ rAC5
  gBB : 1 ≤ rBB5
  gBC : 1 ≤ rBC5
  gCC : 1 ≤ rCC5
  f2 : ∀ v ∈ vals2_5, 1 ≤ v
  f3a : ∀ v ∈ vals3a_5, 1 ≤ v
  f3b : ∀ v ∈ vals3b_5, 1 ≤ v
  f4 : ∀ v ∈ vals4_5, 1 ≤ v
  fG : ∀ g < NG, Psi14.stField (Psi14.seqSt sec2_5 sec3_5 sec4_5 KS st0_5 g) 32 = 1

theorem data_cfg5 : CfgOK5 where
  hE := by decide
  hE1 := by decide
  hNM := by decide
  hTA := by decide
  hHP0 := by decide
  hHP1 := by decide
  hHP2 := by decide
  hTP := by decide
  hTM := by decide
  hHQ0 := by decide
  hHQ1 := by decide
  hHQ2 := by decide
  w2 := by decide
  w3 := by decide
  u4 := by decide
  sAA := by decide
  sBB := by decide
  sCC := by decide
  tAA := by decide
  tBB := by decide
  tCC := by decide
  p2 := Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_nil (by decide +kernel)))))))))))))
  p3a := Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_nil (by decide +kernel))))
  p3b := Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_nil (by decide +kernel)))))
  p4 := Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_cons (by decide +kernel) (Psi14.planOK_nil (by decide +kernel))))
  g2 := by unfold Psi14.OnGrid; decide +kernel
  g3a := by unfold Psi14.OnGrid; decide +kernel
  g3b := by unfold Psi14.OnGrid; decide +kernel
  g4 := by unfold Psi14.OnGrid; decide +kernel
  gB := ⟨Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_one _))))))))))))))))))))))))))))))), by decide +kernel, by decide +kernel⟩
  gQ := ⟨Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_one _)))))), by decide +kernel⟩
  gQ2 := ⟨Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_cons (by decide +kernel) (Psi14.gridOK_one _))))), by decide +kernel⟩
  n2 := by decide
  n3 := by decide
  n4 := by decide
  nQ := by decide
  kp := by decide
  k1 := by decide
  k32 := by decide

section
open scoped Classical

theorem readsV5 : Psi14.Reads slV5 (fun t => (if t < TM then 1 else 2) * hB5 t) := by
  have hb : ∀ t, hB5 t < 32768 := fun t => lt_trans (tg_fiber_ext t) (by norm_num)
  have h := Psi14.p5c_vslice readsB5 hb TM
  exact ⟨fun t len => h.1 t len, h.2⟩

theorem readsQ2_5' (c : CfgOK5) (gAA : 1 ≤ rAA5) (gAB : 1 ≤ rAB5) (gAC : 1 ≤ rAC5) (gBB : 1 ≤ rBB5)
    (gBC : 1 ≤ rBC5) (gCC : 1 ≤ rCC5) : Psi14.Reads slQ2_5 (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) := by
  have hN2 : NM ≤ 2 ^ 26 := le_trans c.hNM (by norm_num)
  have hcut : Psi14.cutF hB5 0 TQ5 = Psi14.cutF hB5 TA TQ5 := by
    funext t; unfold Psi14.cutF
    split_ifs with a b <;> first | rfl | exact hB5_low (by omega) | exact (hB5_low (by omega)).symm
  obtain ⟨hr, hb⟩ := Psi14.p5c_six readsB5 (le_trans c.hE (by norm_num)) c.hE1 hN2 c.hHQ0 c.hHQ1 c.hHQ2
    c.tAA c.tBB c.tCC c.nQ gAA gAB gAC gBB gBC gCC
  rw [hcut]
  exact ⟨fun t len => hr t len, hb⟩

theorem hB5_cut (b : ℕ) : Psi14.cutF hB5 0 b = Psi14.cutF hB5 TA b := by
  funext t; unfold Psi14.cutF
  split_ifs with h1 h2 <;> first | rfl | exact hB5_low (by omega) | exact (hB5_low (by omega)).symm

theorem p5c_TT5 : TT5 = Psi14.tg tCap5 + 2 := by decide

theorem p5c_TQ5 : TQ5 = Psi14.tg qCap5 + 2 := by decide

theorem p5c_pairs5_split {k : ℕ} (hk : k < 2 * TM) :
    occ pairs5 (Psi14.tag2 Psi14.tg) k = Psi14.cv (Psi14.cutF hB5 0 TM) (fun t => (if t < TM then 1 else 2) * hB5 t) k := by
  have e : occ pairs5 (Psi14.tag2 Psi14.tg) k = Psi14.cv hB5 hB5 k :=
    Psi14.occ_prod (atoms pCap5) (atoms pCap5) Psi14.tg Psi14.tg k
  rw [e]
  exact Psi14.p5b_pairs_gen hB5 hk

theorem tg_cut_ext {c a : ℕ} (h1 : 563 ≤ c) (h2 : c ≤ 6000000) (ha : a ∈ atoms pCap5) :
    Psi14.tg a < Psi14.tg c + 2 ↔ a ≤ c := by
  obtain ⟨b1, b2, _⟩ := W11bMoment.atoms_bounds ha
  have b2' : a ≤ 3400000000 := le_trans b2 (by decide)
  constructor
  · intro h
    by_contra hc
    have hca : c + 1 ≤ a := by omega
    have t1 := (tg_bound_ext (by omega : 385 ≤ a) b2').2
    have t2 := (tg_bound_ext (by omega : 385 ≤ c) (by omega)).1
    have hS : ((Psi14.S' : ℕ) : ℝ) = 16777216 := by norm_num [Psi14.S']
    rw [hS] at t1 t2
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by linarith
    have hgap : (1 : ℝ) / ((c : ℝ) + 1) ≤ Real.log ((c : ℝ) + 1) - Real.log (c : ℝ) := by
      have hg := Real.one_sub_inv_le_log_of_pos (div_pos hc1 hc0)
      rw [Real.log_div hc1.ne' hc0.ne', inv_div] at hg
      have eq1 : 1 - (c : ℝ) / ((c : ℝ) + 1) = 1 / ((c : ℝ) + 1) := by field_simp; ring
      linarith
    have hc2 : (c : ℝ) + 1 ≤ 6000001 := by
      have h' : (c : ℝ) ≤ 6000000 := by exact_mod_cast h2
      linarith
    have hgap_num : (65 : ℝ) / 32 ≤ 16777216 * (1 / ((c : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ hc1]
      linarith
    have hmono : Real.log ((c : ℝ) + 1) ≤ Real.log (a : ℝ) :=
      Real.log_le_log hc1 (by exact_mod_cast hca)
    have h' : Psi14.tg a ≤ Psi14.tg c + 1 := by omega
    have h'' : (Psi14.tg a : ℝ) ≤ (Psi14.tg c : ℝ) + 1 := by exact_mod_cast h'
    linarith
  · intro h
    have hm := tg_weak_mono_ext (by omega : 385 ≤ a) h (by omega)
    omega

theorem occ_cap5 {c : ℕ} (h1 : 563 ≤ c) (h2 : c ≤ 6000000) (t : ℕ) :
    occ (atoms c) Psi14.tg t = Psi14.cutF hB5 0 (Psi14.tg c + 2) t := by
  have hc_le : c ≤ pCap5 := le_trans h2 (by decide)
  unfold Psi14.cutF hB5 occ
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, ht⟩
      have hm := mem_atoms.mp ha
      exact ⟨mem_atoms.mpr ⟨hm.1, le_trans hm.2.1 hc_le, hm.2.2⟩, ht⟩
    · rintro ⟨ha, ht⟩
      have hm := mem_atoms.mp ha
      have hle : a ≤ c := (tg_cut_ext h1 h2 ha).mp (by omega)
      exact ⟨mem_atoms.mpr ⟨hm.1, hle, hm.2.2⟩, ht⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hta
    have hm := mem_atoms.mp ha
    have ha5 : a ∈ atoms pCap5 := mem_atoms.mpr ⟨hm.1, le_trans hm.2.1 hc_le, hm.2.2⟩
    have hlt := (tg_cut_ext h1 h2 ha5).mpr hm.2.1
    omega

theorem occ_cap5_fun {c : ℕ} (h1 : 563 ≤ c) (h2 : c ≤ 6000000) :
    occ (atoms c) Psi14.tg = Psi14.cutF hB5 0 (Psi14.tg c + 2) :=
  funext (occ_cap5 h1 h2)

theorem p5c_triples5_split {k : ℕ} (hTP : TP ≤ Psi14.tg tCap5 + 2)
    (hk : k < 2 * TP + TA) :
    occ triples5 (Psi14.tag3 Psi14.tg) k =
      Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k +
        3 * Psi14.cv (Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2))
          (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k := by
  have c1 : (563 : ℕ) ≤ tCap5 := by decide
  have c2 : tCap5 ≤ 6000000 := by decide
  have h1 : occ triples5 (Psi14.tag3 Psi14.tg) k =
      Psi14.cv (occ (atoms tCap5 ×ˢ atoms tCap5) (Psi14.tag2 Psi14.tg)) (occ (atoms tCap5) Psi14.tg) k :=
    Psi14.occ_prod (atoms tCap5 ×ˢ atoms tCap5) (atoms tCap5) (Psi14.tag2 Psi14.tg) Psi14.tg k
  have h2 : occ (atoms tCap5 ×ˢ atoms tCap5) (Psi14.tag2 Psi14.tg) =
      Psi14.cv (occ (atoms tCap5) Psi14.tg) (occ (atoms tCap5) Psi14.tg) :=
    funext (fun j => Psi14.occ_prod (atoms tCap5) (atoms tCap5) Psi14.tg Psi14.tg j)
  have e : occ triples5 (Psi14.tag3 Psi14.tg) k =
      Psi14.cv (Psi14.cv (fun i => Psi14.cutF hB5 0 TP i + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) i)
          (fun i => Psi14.cutF hB5 0 TP i + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) i))
        (fun i => Psi14.cutF hB5 0 TP i + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) i) k := by
    rw [h1, h2, occ_cap5_fun c1 c2]
    have hsplit : Psi14.cutF hB5 0 (Psi14.tg tCap5 + 2) =
        fun i => Psi14.cutF hB5 0 TP i + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) i :=
      funext (Psi14.p5b_cutF_tile (Nat.zero_le TP) hTP)
    rw [hsplit]
  have hlow : ∀ t < TA, hB5 t = 0 := fun t ht => hB5_low ht
  have hM : ∀ t < TP, Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) t = 0 :=
    Psi14.p5c_cutF_low hB5 TP (Psi14.tg tCap5 + 2)
  have hP : ∀ t < TA, Psi14.cutF hB5 0 TP t = 0 := by
    intro t ht
    unfold Psi14.cutF
    split_ifs with h
    · exact hlow t ht
    · rfl
  have hTATP : TA ≤ TP := by decide
  have hMR : ∀ t < TP + TA,
      Psi14.cv (Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2))
        (fun t => 3 * Psi14.cutF hB5 0 TP t + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) t) t = 0 :=
    fun t ht => Psi14.p5c_cv_low hM (fun u hu => by rw [hP u hu, hM u (by omega)]) ht
  have hz : Psi14.cv (Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2))
      (Psi14.cv (Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2))
        (fun t => 3 * Psi14.cutF hB5 0 TP t + Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2) t)) k = 0 :=
    Psi14.p5c_cv_low hM hMR (by omega)
  rw [e, Psi14.p5b_cube (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 TP (Psi14.tg tCap5 + 2)) k, hz, Nat.add_zero]

theorem p5c_quads5_conv (k : ℕ) :
    occ quads5 (Psi14.tag4 Psi14.tg) k =
      Psi14.cv (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5))
        (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) k := by
  have c1 : (563 : ℕ) ≤ qCap5 := by decide
  have c2 : qCap5 ≤ 6000000 := by decide
  have h1 : occ quads5 (Psi14.tag4 Psi14.tg) k =
      Psi14.cv (occ (atoms qCap5 ×ˢ atoms qCap5) (Psi14.tag2 Psi14.tg))
        (occ (atoms qCap5 ×ˢ atoms qCap5) (Psi14.tag2 Psi14.tg)) k :=
    Psi14.occ_prod (atoms qCap5 ×ˢ atoms qCap5) (atoms qCap5 ×ˢ atoms qCap5) (Psi14.tag2 Psi14.tg) (Psi14.tag2 Psi14.tg) k
  have h2 : occ (atoms qCap5 ×ˢ atoms qCap5) (Psi14.tag2 Psi14.tg) =
      Psi14.cv (occ (atoms qCap5) Psi14.tg) (occ (atoms qCap5) Psi14.tg) :=
    funext (fun j => Psi14.occ_prod (atoms qCap5) (atoms qCap5) Psi14.tg Psi14.tg j)
  rw [h1, h2, occ_cap5_fun c1 c2, ← p5c_TQ5]

theorem readsV5' (_c : CfgOK5) : Psi14.Reads slV5 (fun t => (if t < TM then 1 else 2) * hB5 t) := readsV5

theorem p5c_secLen5 (s : ℕ) :
    secLen5 s = (if Psi14.secOff (s + 1) + 16 ≤ WN then Psi14.secOff (s + 1) + 16 else WN) - Psi14.secOff s :=
  congrArg (fun z => z - Psi14.secOff s)
    (Psi14.p5c_cond_ble (Psi14.secOff (s + 1) + 16) WN (Psi14.secOff (s + 1) + 16) WN)

theorem p5c_digG5 {sec F : ℕ → ℕ} {ks : ℕ}
    (hsec : ∀ s, Psi14.secOff s + secLen5 s ≤ WN →
      sec s = pack 16 (secLen5 s) (fun i => F (ks + Psi14.secOff s + i)))
    (hF : ∀ k, ks ≤ k → k < ks + WN → F k < 65536) {g : ℕ} (hg : g < NG) :
    Psi14.digG sec g = pack 16 (GK + 16) (fun i => F (ks + GK * g + i)) ∧
      ∀ i < GK + 16, F (ks + GK * g + i) < 65536 := by
  have hWN : WN = NG * 261632 + 16 := rfl
  have hGK : GK = 261632 := rfl
  have ho : Psi14.secOff (g / 8) = 2093056 * (g / 8) := Psi14.p5c_secOff (g / 8)
  have ho1 : Psi14.secOff (g / 8 + 1) = 2093056 * (g / 8 + 1) := Psi14.p5c_secOff (g / 8 + 1)
  have hl := p5c_secLen5 (g / 8)
  have hA : Psi14.secOff (g / 8) + secLen5 (g / 8) ≤ WN := by
    rw [hl]
    by_cases c : Psi14.secOff (g / 8 + 1) + 16 ≤ WN
    · rw [Psi14.p5c_if_pos c]; omega
    · rw [Psi14.p5c_if_neg c]; omega
  have hL : 261632 * (g % 8) + 261648 ≤ secLen5 (g / 8) := by
    rw [hl]
    by_cases c : Psi14.secOff (g / 8 + 1) + 16 ≤ WN
    · rw [Psi14.p5c_if_pos c]; omega
    · rw [Psi14.p5c_if_neg c]; omega
  have hfit : Fits 16 (secLen5 (g / 8)) (fun i => F (ks + Psi14.secOff (g / 8) + i)) := by
    intro i hi
    have h1 : F (ks + Psi14.secOff (g / 8) + i) < 65536 := hF _ (by omega) (by omega)
    show F (ks + Psi14.secOff (g / 8) + i) < 2 ^ 16
    exact lt_of_lt_of_le h1 (by norm_num)
  have hd : Psi14.digG sec g = W11bHighBank.quickSlice (sec (g / 8)) 16 (261632 * (g % 8)) 261648 := rfl
  constructor
  · rw [hd, W11bHighBank.quickSlice_eq, page_pack (sec (g / 8)) 16 (261632 * (g % 8)) 261648 (by decide),
      hsec (g / 8) hA]
    show pack 16 261648 (fun i => digit (pack 16 (secLen5 (g / 8))
        (fun i => F (ks + Psi14.secOff (g / 8) + i))) 16 (261632 * (g % 8) + i)) =
      pack 16 261648 (fun i => F (ks + 261632 * g + i))
    apply pack_congr
    intro i hi
    have hlt : 261632 * (g % 8) + i < secLen5 (g / 8) := lt_of_lt_of_le (Nat.add_lt_add_left hi _) hL
    have hg8 := Nat.div_add_mod g 8
    have e : ks + Psi14.secOff (g / 8) + (261632 * (g % 8) + i) = ks + 261632 * g + i := by rw [ho]; omega
    show digit (pack 16 (secLen5 (g / 8)) (fun i => F (ks + Psi14.secOff (g / 8) + i))) 16
      (261632 * (g % 8) + i) = F (ks + 261632 * g + i)
    rw [Psi14.p5c_digit_pack hfit, Psi14.p5c_if_pos hlt, e]
  · intro i hi
    show F (ks + 261632 * g + i) < 65536
    exact hF _ (by omega) (by omega)

set_option maxHeartbeats 20000 in
theorem dig2_5_spec (c : CfgOK5) (f : FlagsOK5) {g : ℕ} (hg : g < NG) :
    Psi14.digG sec2_5 g = pack 16 (GK + 16) (fun i => occ pairs5 (Psi14.tag2 Psi14.tg) (KS + GK * g + i)) ∧
      ∀ i < GK + 16, occ pairs5 (Psi14.tag2 Psi14.tg) (KS + GK * g + i) < 65536 := by
  have hN2 : NM ≤ 2 ^ 26 := le_trans c.hNM (by norm_num)
  have hzV : ∀ t < TA, (if t < TM then 1 else 2) * hB5 t = 0 := by
    intro t ht; rw [hB5_low ht, Nat.mul_zero]
  have f2 := f.f2
  unfold vals2_5 mhi5 msel5 at f2
  have w2 := c.w2
  refine p5c_digG5 (sec := sec2_5) (F := occ pairs5 (Psi14.tag2 Psi14.tg)) (ks := KS) ?_ ?_ hg
  · intro s hs
    obtain ⟨pw, _⟩ := Psi14.plan_window readsB5 readsV5 c.hE c.hE1 hN2 hzV c.p2 f2 hs
    unfold sec2_5 vals2_5 mhi5 msel5
    rw [pw]
    apply pack_congr
    intro i hi
    have hlt : KS + Psi14.secOff s + i < 2 * TM := by omega
    rw [p5c_pairs5_split hlt, hB5_cut TM]
  · intro k hk1 hk2
    have h0 : 0 + 0 ≤ WN := Nat.zero_le _
    obtain ⟨_, bd⟩ := Psi14.plan_window readsB5 readsV5 c.hE c.hE1 hN2 hzV c.p2 f2 h0
    have b := bd k hk1 hk2
    have n2 := c.n2
    rw [p5c_pairs5_split (by omega), hB5_cut TM]
    rcases Nat.eq_zero_or_pos pl2_5.length with z | z
    · rw [z, Nat.zero_mul] at b; omega
    · omega

set_option maxHeartbeats 20000 in
theorem dig3_5_spec (c : CfgOK5) (f : FlagsOK5) {g : ℕ} (hg : g < NG) :
    Psi14.digG sec3_5 g = pack 16 (GK + 16) (fun i => occ triples5 (Psi14.tag3 Psi14.tg) (KS + GK * g + i)) ∧
      ∀ i < GK + 16, occ triples5 (Psi14.tag3 Psi14.tg) (KS + GK * g + i) < 65536 := by
  have hN2 : NM ≤ 2 ^ 26 := le_trans c.hNM (by norm_num)
  have hzQ : ∀ t < 2 * TA, Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP) t = 0 := by
    intro t ht
    rw [hB5_cut TP]
    exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TP) (Psi14.p5c_cutF_low hB5 TA TP) (by omega)
  have f3a := f.f3a
  have f3b := f.f3b
  unfold vals3a_5 mhi5 msel5 at f3a
  unfold vals3b_5 mhi5 msel5 at f3b
  have hTT : TP ≤ Psi14.tg tCap5 + 2 := by rw [← p5c_TT5]; exact c.hTP
  have w3 := c.w3
  have hocc : ∀ k, k < KS + WN → occ triples5 (Psi14.tag3 Psi14.tg) k =
      Psi14.cv (Psi14.cutF hB5 TA TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k +
        3 * Psi14.cv (Psi14.cutF hB5 TP TT5) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k := by
    intro k hk
    have hk2 : k < 2 * TP + TA := by omega
    have h := p5c_triples5_split hTT hk2
    rw [← p5c_TT5] at h
    rw [h, hB5_cut TP]
  refine p5c_digG5 (sec := sec3_5) (F := occ triples5 (Psi14.tag3 Psi14.tg)) (ks := KS) ?_ ?_ hg
  · intro s hs
    obtain ⟨pa, _⟩ := Psi14.plan_window readsB5 readsQ5 c.hE c.hE1 hN2 hzQ c.p3a f3a hs
    obtain ⟨pb, _⟩ := Psi14.plan_window readsB5 readsQ5 c.hE c.hE1 hN2 hzQ c.p3b f3b hs
    unfold sec3_5 vals3a_5 vals3b_5 mhi5 msel5
    rw [pa, pb, Psi14.p5c_pack_mul, Psi14.p5c_pack_add]
    apply pack_congr
    intro i hi
    exact (hocc _ (by omega)).symm
  · intro k hk1 hk2
    have h0 : 0 + 0 ≤ WN := Nat.zero_le _
    obtain ⟨_, ba⟩ := Psi14.plan_window readsB5 readsQ5 c.hE c.hE1 hN2 hzQ c.p3a f3a h0
    obtain ⟨_, bb⟩ := Psi14.plan_window readsB5 readsQ5 c.hE c.hE1 hN2 hzQ c.p3b f3b h0
    have b1 := ba k hk1 hk2
    have b2 := bb k hk1 hk2
    have n3 := c.n3
    rw [Nat.add_mul, Nat.mul_assoc] at n3
    rw [hocc k hk2]
    rcases Nat.eq_zero_or_pos pl3a_5.length with z | z
    · rcases Nat.eq_zero_or_pos pl3b_5.length with y | y
      · rw [z, Nat.zero_mul] at b1; rw [y, Nat.zero_mul] at b2; omega
      · omega
    · omega

set_option maxHeartbeats 20000 in
theorem dig4_5_spec (c : CfgOK5) (f : FlagsOK5) {g : ℕ} (hg : g < NG) :
    Psi14.digG sec4_5 g = pack 16 (GK + 16) (fun i => occ quads5 (Psi14.tag4 Psi14.tg) (KS + GK * g + i)) ∧
      ∀ i < GK + 16, occ quads5 (Psi14.tag4 Psi14.tg) (KS + GK * g + i) < 65536 := by
  have hN2 : NM ≤ 2 ^ 26 := le_trans c.hNM (by norm_num)
  have rQ := readsQ2_5' c f.gAA f.gAB f.gAC f.gBB f.gBC f.gCC
  have hzQ : ∀ t < 2 * TA, Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5) t = 0 := by
    intro t ht
    rw [hB5_cut TQ5]
    exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TQ5) (Psi14.p5c_cutF_low hB5 TA TQ5) (by omega)
  have f4 := f.f4
  unfold vals4_5 mhi5 msel5 at f4
  have u4 := c.u4
  have hocc : ∀ k, k < KS + WN → occ quads5 (Psi14.tag4 Psi14.tg) k =
      Psi14.cv (Psi14.cutF (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (2 * TA) UQ5)
        (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) k := by
    intro k hk
    rw [p5c_quads5_conv k]
    exact Psi14.p5c_cv_mid (q := Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (u := UQ5)
      hzQ (Nat.lt_of_lt_of_le hk u4)
  refine p5c_digG5 (sec := sec4_5) (F := occ quads5 (Psi14.tag4 Psi14.tg)) (ks := KS) ?_ ?_ hg
  · intro s hs
    obtain ⟨pw, _⟩ := Psi14.plan_window rQ rQ c.hE c.hE1 hN2 hzQ c.p4 f4 hs
    unfold sec4_5 vals4_5 mhi5 msel5
    rw [pw]
    apply pack_congr
    intro i hi
    exact (hocc _ (by omega)).symm
  · intro k hk1 hk2
    have h0 : 0 + 0 ≤ WN := Nat.zero_le _
    obtain ⟨_, bd⟩ := Psi14.plan_window rQ rQ c.hE c.hE1 hN2 hzQ c.p4 f4 h0
    have b := bd k hk1 hk2
    have n4 := c.n4
    rw [hocc k hk2]
    rcases Nat.eq_zero_or_pos pl4_5.length with z | z
    · rw [z, Nat.zero_mul] at b; omega
    · omega

set_option maxHeartbeats 20000 in
theorem st0_5_spec (c : CfgOK5) (f : FlagsOK5) : st0_5 = stAt5 KS := by
  have hN2 : NM ≤ 2 ^ 26 := le_trans c.hNM (by norm_num)
  have hNM := c.hNM
  have k32 := c.k32
  have hbnd : KS + WN + NM ≤ 281474976710656 := by omega
  have h2r : ∀ th, th ∈ gridB5 → th ≤ 281474976710656 →
      Psi14.cumAt cumB5 gridB5 th = (∑ t ∈ range th, hB5 t, ∑ t ∈ range th, t * hB5 t) := by
    intro th hth hb
    exact Psi14.cum_spec readsB5 c.gB.1 (fun t ht => hB5_low (lt_of_lt_of_le ht c.gB.2.1)) hth hb
  have hQr : ∀ th, th ∈ gridQ5 → th ≤ 281474976710656 →
      Psi14.cumAt cumQ5 gridQ5 th =
        (∑ t ∈ range th, Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP) t,
          ∑ t ∈ range th, t * Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP) t) := by
    intro th hth hb
    refine Psi14.cum_spec readsQ5 c.gQ.1 (fun t ht => ?_) hth hb
    rw [hB5_cut TP]
    exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TP) (Psi14.p5c_cutF_low hB5 TA TP)
      (lt_of_lt_of_le ht c.gQ.2)
  have rQ2 := readsQ2_5' c f.gAA f.gAB f.gAC f.gBB f.gBC f.gCC
  have hzQ2 : ∀ t < 2 * TA, Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5) t = 0 := by
    intro t ht
    rw [hB5_cut TQ5]
    exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TQ5) (Psi14.p5c_cutF_low hB5 TA TQ5) (by omega)
  have hQ2r : ∀ th, th ∈ gridQ25 → th ≤ 281474976710656 →
      Psi14.cumAt cumQ2_5 gridQ25 th =
        (∑ t ∈ range th, Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5) t,
          ∑ t ∈ range th, t * Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5) t) :=
    fun th hth hb => Psi14.cum_spec rQ2 c.gQ2.1 (fun t ht => hzQ2 t (lt_of_lt_of_le ht c.gQ2.2)) hth hb
  have hcV : ∀ th, th ∈ gridB5 → th ≤ 281474976710656 →
      Psi14.cumV cumB5 gridB5 TM th =
        (∑ t ∈ range th, (if t < TM then 1 else 2) * hB5 t,
          ∑ t ∈ range th, t * ((if t < TM then 1 else 2) * hB5 t)) := by
    intro th hth hb
    refine Psi14.p5c_cumV (h2r th hth hb) (fun hlt => h2r TM c.gB.2.2 (by decide : TM ≤ 281474976710656))
  have hc2 := Psi14.p5c_hc c.p2 hbnd c.g2 h2r hcV
  have hc3a := Psi14.p5c_hc c.p3a hbnd c.g3a h2r hQr
  have hc3b := Psi14.p5c_hc c.p3b hbnd c.g3b h2r hQr
  have hc4 := Psi14.p5c_hc c.p4 hbnd c.g4 hQ2r hQ2r
  have f2 := f.f2
  have f3a := f.f3a
  have f3b := f.f3b
  have f4 := f.f4
  unfold vals2_5 mhi5 msel5 at f2
  unfold vals3a_5 mhi5 msel5 at f3a
  unfold vals3b_5 mhi5 msel5 at f3b
  unfold vals4_5 mhi5 msel5 at f4
  have hT2 : tot2_5 =
      (∑ k ∈ range KS, Psi14.cv (Psi14.cutF hB5 TA TM) (fun t => (if t < TM then 1 else 2) * hB5 t) k,
        ∑ k ∈ range KS, k * Psi14.cv (Psi14.cutF hB5 TA TM) (fun t => (if t < TM then 1 else 2) * hB5 t) k) := by
    unfold tot2_5 vals2_5 mhi5 msel5
    exact Psi14.plan_totals readsB5 readsV5 c.hE c.hE1 hN2
      (fun t ht => by rw [hB5_low ht, Nat.mul_zero]) c.p2 f2 hc2.1 hc2.2
  have hT3a : Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3a_5 vals3a_5 =
      (∑ k ∈ range KS, Psi14.cv (Psi14.cutF hB5 TA TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k,
        ∑ k ∈ range KS, k * Psi14.cv (Psi14.cutF hB5 TA TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k) := by
    unfold vals3a_5 mhi5 msel5
    exact Psi14.plan_totals readsB5 readsQ5 c.hE c.hE1 hN2
      (fun t ht => by rw [hB5_cut TP]; exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TP) (Psi14.p5c_cutF_low hB5 TA TP) (by omega))
      c.p3a f3a hc3a.1 hc3a.2
  have hT3b : Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3b_5 vals3b_5 =
      (∑ k ∈ range KS, Psi14.cv (Psi14.cutF hB5 TP TT5) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k,
        ∑ k ∈ range KS, k * Psi14.cv (Psi14.cutF hB5 TP TT5) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k) := by
    unfold vals3b_5 mhi5 msel5
    exact Psi14.plan_totals readsB5 readsQ5 c.hE c.hE1 hN2
      (fun t ht => by rw [hB5_cut TP]; exact Psi14.p5c_cv_low (Psi14.p5c_cutF_low hB5 TA TP) (Psi14.p5c_cutF_low hB5 TA TP) (by omega))
      c.p3b f3b hc3b.1 hc3b.2
  have hT4 : tot4_5 =
      (∑ k ∈ range KS, Psi14.cv (Psi14.cutF (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (2 * TA) UQ5)
          (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) k,
        ∑ k ∈ range KS, k * Psi14.cv (Psi14.cutF (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (2 * TA) UQ5)
          (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) k) := by
    unfold tot4_5 vals4_5 mhi5 msel5
    exact Psi14.plan_totals rQ2 rQ2 c.hE c.hE1 hN2 hzQ2 c.p4 f4 hc4.1 hc4.2
  have hs2 : ∀ k ∈ range KS,
      occ pairs5 (Psi14.tag2 Psi14.tg) k =
        Psi14.cv (Psi14.cutF hB5 TA TM) (fun t => (if t < TM then 1 else 2) * hB5 t) k := by
    intro k hk
    have hk1 := mem_range.mp hk
    have w2 := c.w2
    have e := p5c_pairs5_split (k := k) (by omega)
    rw [hB5_cut TM] at e
    exact e
  have hTT : TP ≤ Psi14.tg tCap5 + 2 := by rw [← p5c_TT5]; exact c.hTP
  have hs3 : ∀ k ∈ range KS,
      occ triples5 (Psi14.tag3 Psi14.tg) k =
        Psi14.cv (Psi14.cutF hB5 TA TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k +
          3 * Psi14.cv (Psi14.cutF hB5 TP TT5) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) k := by
    intro k hk
    have hk1 := mem_range.mp hk
    have w3 := c.w3
    have h := p5c_triples5_split (k := k) hTT (by omega)
    rw [← p5c_TT5] at h
    rw [h, hB5_cut TP]
  have u4 := c.u4
  have hs4 : ∀ k ∈ range KS,
      occ quads5 (Psi14.tag4 Psi14.tg) k =
        Psi14.cv (Psi14.cutF (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (2 * TA) UQ5)
          (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) k := by
    intro k hk
    have hk1 := mem_range.mp hk
    rw [p5c_quads5_conv k]
    have hklt : k < UQ5 + 2 * TA := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk1 (Nat.le_add_right KS WN)) u4
    exact Psi14.p5c_cv_mid (q := Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (u := UQ5)
      hzQ2 hklt
  have hT3 : tot3_5 =
      (let a := Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3a_5 vals3a_5
       let b := Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3b_5 vals3b_5
       (Nat.add a.1 (Nat.mul 3 b.1), Nat.add a.2 (Nat.mul 3 b.2))) := rfl
  generalize Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3a_5 vals3a_5 = P at hT3 hT3a
  generalize Psi14.planTot WN (Psi14.cumAt cumB5 gridB5) (Psi14.cumAt cumQ5 gridQ5) pl3b_5 vals3b_5 = Q at hT3 hT3b
  unfold st0_5 stAt5
  exact Psi14.p5c_st0_asm (K := KS)
    (o2 := occ pairs5 (Psi14.tag2 Psi14.tg))
    (o3 := occ triples5 (Psi14.tag3 Psi14.tg))
    (o4 := occ quads5 (Psi14.tag4 Psi14.tg))
    (c2 := Psi14.cv (Psi14.cutF hB5 TA TM) (fun t => (if t < TM then 1 else 2) * hB5 t))
    (cA := Psi14.cv (Psi14.cutF hB5 TA TP) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)))
    (cB := Psi14.cv (Psi14.cutF hB5 TP TT5) (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)))
    (c4 := Psi14.cv (Psi14.cutF (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) (2 * TA) UQ5)
      (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)))
    hT3 hT2 hT3a hT3b hT4 hs2 hs3 hs4
    (Psi14.before_sum pairs5 (Psi14.tag2 Psi14.tg) KS)
    (Psi14.before_sum triples5 (Psi14.tag3 Psi14.tg) KS)
    (Psi14.before_sum quads5 (Psi14.tag4 Psi14.tg) KS)

/-! ## P4 1-lane lower-only group states & short handle correctness -/

theorem totals_small5 {k : ℕ} (hk : k ≤ 500000000) :
    countBefore pairs5 (Psi14.tag2 Psi14.tg) k < 2 ^ 64 ∧
      massBefore pairs5 (Psi14.tag2 Psi14.tg) k < 2 ^ 92 ∧
    countBefore triples5 (Psi14.tag3 Psi14.tg) k < 2 ^ 64 ∧
      massBefore triples5 (Psi14.tag3 Psi14.tg) k < 2 ^ 92 ∧
    countBefore quads5 (Psi14.tag4 Psi14.tg) k < 2 ^ 64 ∧
      massBefore quads5 (Psi14.tag4 Psi14.tg) k < 2 ^ 92 := by
  have h2 : (atoms pCap5).card ≤ 4 * pCap5 / 15 + 1 := Psi14.p4_atom_count pCap5
  have h3 : (atoms tCap5).card ≤ 4 * tCap5 / 15 + 1 := Psi14.p4_atom_count tCap5
  have h4 : (atoms qCap5).card ≤ 4 * qCap5 / 15 + 1 := Psi14.p4_atom_count qCap5
  have c2 : pairs5.card ≤ (4 * pCap5 / 15 + 1) ^ 2 := by
    change (atoms pCap5 ×ˢ atoms pCap5).card ≤ _; rw [Finset.card_product, sq]; exact Nat.mul_le_mul h2 h2
  have c3 : triples5.card ≤ (4 * tCap5 / 15 + 1) ^ 3 := by
    change ((atoms tCap5 ×ˢ atoms tCap5) ×ˢ atoms tCap5).card ≤ _
    rw [Finset.card_product, Finset.card_product]
    have h32 : (atoms tCap5).card * (atoms tCap5).card ≤ (4 * tCap5 / 15 + 1) * (4 * tCap5 / 15 + 1) := Nat.mul_le_mul h3 h3
    calc (atoms tCap5).card * (atoms tCap5).card * (atoms tCap5).card
        ≤ (4 * tCap5 / 15 + 1) * (4 * tCap5 / 15 + 1) * (4 * tCap5 / 15 + 1) := Nat.mul_le_mul h32 h3
      _ = (4 * tCap5 / 15 + 1) ^ 3 := by ring
  have c4 : quads5.card ≤ (4 * qCap5 / 15 + 1) ^ 4 := by
    change ((atoms qCap5 ×ˢ atoms qCap5) ×ˢ (atoms qCap5 ×ˢ atoms qCap5)).card ≤ _
    rw [Finset.card_product, Finset.card_product]
    have h42 : (atoms qCap5).card * (atoms qCap5).card ≤ (4 * qCap5 / 15 + 1) * (4 * qCap5 / 15 + 1) := Nat.mul_le_mul h4 h4
    calc ((atoms qCap5).card * (atoms qCap5).card) * ((atoms qCap5).card * (atoms qCap5).card)
        ≤ ((4 * qCap5 / 15 + 1) * (4 * qCap5 / 15 + 1)) * ((4 * qCap5 / 15 + 1) * (4 * qCap5 / 15 + 1)) := Nat.mul_le_mul h42 h42
      _ = (4 * qCap5 / 15 + 1) ^ 4 := by ring
  have b2 := Psi14.p4_before_le pairs5 (Psi14.tag2 Psi14.tg) k
  have b3 := Psi14.p4_before_le triples5 (Psi14.tag3 Psi14.tg) k
  have b4 := Psi14.p4_before_le quads5 (Psi14.tag4 Psi14.tg) k
  have m2 : massBefore pairs5 (Psi14.tag2 Psi14.tg) k ≤ 500000000 * (4 * pCap5 / 15 + 1) ^ 2 :=
    le_trans b2.2 (Nat.mul_le_mul hk c2)
  have m3 : massBefore triples5 (Psi14.tag3 Psi14.tg) k ≤ 500000000 * (4 * tCap5 / 15 + 1) ^ 3 :=
    le_trans b3.2 (Nat.mul_le_mul hk c3)
  have m4 : massBefore quads5 (Psi14.tag4 Psi14.tg) k ≤ 500000000 * (4 * qCap5 / 15 + 1) ^ 4 :=
    le_trans b4.2 (Nat.mul_le_mul hk c4)
  exact ⟨lt_of_le_of_lt (le_trans b2.1 c2) (by decide), lt_of_le_of_lt m2 (by decide),
    lt_of_le_of_lt (le_trans b3.1 c3) (by decide), lt_of_le_of_lt m3 (by decide),
    lt_of_le_of_lt (le_trans b4.1 c4) (by decide), lt_of_le_of_lt m4 (by decide)⟩

theorem p4_tot128_5 {k : ℕ} (hk : k ≤ 500000000) :
    countBefore pairs5 (Psi14.tag2 Psi14.tg) k < 2 ^ 128 ∧
      massBefore pairs5 (Psi14.tag2 Psi14.tg) k < 2 ^ 128 ∧
    countBefore triples5 (Psi14.tag3 Psi14.tg) k < 2 ^ 128 ∧
      massBefore triples5 (Psi14.tag3 Psi14.tg) k < 2 ^ 128 ∧
    countBefore quads5 (Psi14.tag4 Psi14.tg) k < 2 ^ 128 ∧
      massBefore quads5 (Psi14.tag4 Psi14.tg) k < 2 ^ 128 := by
  obtain ⟨c2, m2, c3, m3, c4, m4⟩ := totals_small5 hk
  exact ⟨c2.trans (by decide : (2 : ℕ) ^ 64 < 2 ^ 128), m2.trans (by decide : (2 : ℕ) ^ 92 < 2 ^ 128),
    c3.trans (by decide : (2 : ℕ) ^ 64 < 2 ^ 128), m3.trans (by decide : (2 : ℕ) ^ 92 < 2 ^ 128),
    c4.trans (by decide : (2 : ℕ) ^ 64 < 2 ^ 128), m4.trans (by decide : (2 : ℕ) ^ 92 < 2 ^ 128)⟩

theorem stAt5_fields {k : ℕ} (hk : k ≤ 500000000) :
    Psi14.stF (stAt5 k) 0 = countBefore pairs5 (Psi14.tag2 Psi14.tg) k ∧
    Psi14.stF (stAt5 k) 1 = massBefore pairs5 (Psi14.tag2 Psi14.tg) k ∧
    Psi14.stF (stAt5 k) 2 = countBefore triples5 (Psi14.tag3 Psi14.tg) k ∧
    Psi14.stF (stAt5 k) 3 = massBefore triples5 (Psi14.tag3 Psi14.tg) k ∧
    Psi14.stF (stAt5 k) 4 = countBefore quads5 (Psi14.tag4 Psi14.tg) k ∧
    Psi14.stF (stAt5 k) 5 = massBefore quads5 (Psi14.tag4 Psi14.tg) k := by
  obtain ⟨q2, r2, q3, r3, q4, r4⟩ := p4_tot128_5 hk
  exact ⟨Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 0 < 6 by decide), Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 1 < 6 by decide),
    Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 2 < 6 by decide), Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 3 < 6 by decide),
    Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 4 < 6 by decide), Psi14.p4_stF q2 r2 q3 r3 q4 r4 (show 5 < 6 by decide)⟩

theorem stAt5_lt {k : ℕ} (hk : k ≤ 500000000) : stAt5 k < 2 ^ 768 := by
  obtain ⟨q2, r2, q3, r3, q4, r4⟩ := p4_tot128_5 hk
  exact Psi14.p4_packSt_lt q2 r2 q3 r3 q4 r4

theorem p4_lane_small5 {k : ℕ} (hk : k + 8192 ≤ 500000000) {l : ℕ} (hl : l < 8192) :
    (count pairs5 (Psi14.tag2 Psi14.tg) (k + l) < 2 ^ 64 ∧ weight pairs5 (Psi14.tag2 Psi14.tg) (k + l) < 2 ^ 92) ∧
    (count triples5 (Psi14.tag3 Psi14.tg) (k + l) < 2 ^ 64 ∧ weight triples5 (Psi14.tag3 Psi14.tg) (k + l) < 2 ^ 92) ∧
    (count quads5 (Psi14.tag4 Psi14.tg) (k + l) < 2 ^ 64 ∧ weight quads5 (Psi14.tag4 Psi14.tg) (k + l) < 2 ^ 92) := by
  have h := totals_small5 (k := k + l + 1) (by omega)
  rw [(Psi14.p4_count_before pairs5 (Psi14.tag2 Psi14.tg) (k + l)).1,
    (Psi14.p4_count_before pairs5 (Psi14.tag2 Psi14.tg) (k + l)).2,
    (Psi14.p4_count_before triples5 (Psi14.tag3 Psi14.tg) (k + l)).1,
    (Psi14.p4_count_before triples5 (Psi14.tag3 Psi14.tg) (k + l)).2,
    (Psi14.p4_count_before quads5 (Psi14.tag4 Psi14.tg) (k + l)).1,
    (Psi14.p4_count_before quads5 (Psi14.tag4 Psi14.tg) (k + l)).2]
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

theorem p4_mono_gen {α : Type*} (s : Finset α) (t : α → ℕ) (k l l' : ℕ) (h : l ≤ l') :
    count s t (k + l) ≤ count s t (k + l') ∧
      weight s t (k + l) ≤ weight s t (k + l') := by
  have hsub : s.filter (fun a => t a ≤ k + l) ⊆ s.filter (fun a => t a ≤ k + l') :=
    fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, le_trans (mem_filter.mp ha).2 (by omega)⟩
  exact ⟨Finset.card_le_card hsub, Finset.sum_le_sum_of_subset hsub⟩

theorem lowPosV_lt {w2 w4 : ℕ → ℕ}
    (h2 : ∀ l < 8192, w2 l < 2 ^ 92) (h4 : ∀ l < 8192, w4 l < 2 ^ 92) :
    Psi14.lowPosV (pack 96 8192 w2) (pack 96 8192 w4) < 2 ^ (96 * 8192) := by
  have f2w : Fits 96 8192 w2 := fun l hl => (h2 l hl).trans_le (by decide)
  have f4w : Fits 96 8192 w4 := fun l hl => (h4 l hl).trans_le (by decide)
  have e : Psi14.lowPosV (pack 96 8192 w2) (pack 96 8192 w4) =
      pack 96 8176 (fun t => 6 * w2 (6 + t) + 3 * w4 (4 + t)) := by
    show 6 * Psi14.cutL (pack 96 8192 w2) 6 + 3 * Psi14.cutL (pack 96 8192 w4) 4 = _
    rw [Psi14.p4_cut f2w (by decide : 6 ≤ 16), Psi14.p4_cut f4w (by decide : 4 ≤ 16),
      pack_mul, pack_mul, pack_add]
  rw [e]
  refine Psi14.p4_size_le (fun t ht => ?_) (by decide : 8176 ≤ 8192)
  have a := h2 (6 + t) (by omega)
  have b := h4 (4 + t) (by omega)
  omega

theorem p4_pageLo {n2 w2 n3 w3 n4 w4 : ℕ → ℕ}
    (b2 : ∀ l < 8192, n2 l < 2 ^ 64 ∧ w2 l < 2 ^ 92) (b3 : ∀ l < 8192, n3 l < 2 ^ 64 ∧ w3 l < 2 ^ 92)
    (b4 : ∀ l < 8192, n4 l < 2 ^ 64 ∧ w4 l < 2 ^ 92)
    (m2 : ∀ l l', l ≤ l' → n2 l ≤ n2 l' ∧ w2 l ≤ w2 l') (m3 : ∀ l l', l ≤ l' → n3 l ≤ n3 l' ∧ w3 l ≤ w3 l')
    (m4 : ∀ l l', l ≤ l' → n4 l ≤ n4 l' ∧ w4 l ≤ w4 l')
    (hg : Psi14.pageGuard (pack 96 8192 n2) (pack 96 8192 w2) (pack 96 8192 n3)
      (pack 96 8192 w3) (pack 96 8192 n4) (pack 96 8192 w4) = true) :
    ∀ t < 8176,
      digit (pageOutLo (pack 96 8192 n2) (pack 96 8192 w2) (pack 96 8192 n3)
        (pack 96 8192 w3) (pack 96 8192 n4) (pack 96 8192 w4)) 96 t =
        Psi14.p4_up n2 w2 n3 n4 w4 t - Psi14.p4_un w3 t := by
  intro t ht
  have hp := (Psi14.p4_page b2 b3 b4 m2 m3 m4).2 hg t ht
  have hlow : Nat.sub (Psi14.lowPosV (pack 96 8192 w2) (pack 96 8192 w4))
        (Psi14.lowNegV (pack 96 8192 n2) (pack 96 8192 n3) (pack 96 8192 w3) (pack 96 8192 n4)) < 2 ^ (96 * 8192) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lowPosV_lt (fun l hl => (b2 l hl).2) (fun l hl => (b4 l hl).2))
  have hhi := Psi14.p4_digit_hi
    (a := Nat.sub (Psi14.lowPosV (pack 96 8192 w2) (pack 96 8192 w4))
      (Psi14.lowNegV (pack 96 8192 n2) (pack 96 8192 n3) (pack 96 8192 w3) (pack 96 8192 n4)))
    (s := 96) (n := 8192)
    (pageOutLo (pack 96 8192 n2) (pack 96 8192 w2) (pack 96 8192 n3)
      (pack 96 8192 w3) (pack 96 8192 n4) (pack 96 8192 w4)) hlow t
  rw [← hhi]
  have heq : Nat.sub (Psi14.lowPosV (pack 96 8192 w2) (pack 96 8192 w4))
        (Psi14.lowNegV (pack 96 8192 n2) (pack 96 8192 n3) (pack 96 8192 w3) (pack 96 8192 n4)) +
      pageOutLo (pack 96 8192 n2) (pack 96 8192 w2) (pack 96 8192 n3)
        (pack 96 8192 w3) (pack 96 8192 n4) (pack 96 8192 w4) <<< (96 * 8192) =
      Psi14.pageOut (pack 96 8192 n2) (pack 96 8192 w2) (pack 96 8192 n3)
        (pack 96 8192 w3) (pack 96 8192 n4) (pack 96 8192 w4) := rfl
  rw [heq]
  exact hp.2.2

noncomputable def p4_out5 (k : ℕ) : ℕ :=
  pageOutLo (Psi14.p4_cv pairs5 (Psi14.tag2 Psi14.tg) k) (Psi14.p4_wv pairs5 (Psi14.tag2 Psi14.tg) k)
    (Psi14.p4_cv triples5 (Psi14.tag3 Psi14.tg) k) (Psi14.p4_wv triples5 (Psi14.tag3 Psi14.tg) k)
    (Psi14.p4_cv quads5 (Psi14.tag4 Psi14.tg) k) (Psi14.p4_wv quads5 (Psi14.tag4 Psi14.tg) k)

noncomputable def p4_grd5 (k : ℕ) : Bool :=
  Psi14.pageGuard (Psi14.p4_cv pairs5 (Psi14.tag2 Psi14.tg) k) (Psi14.p4_wv pairs5 (Psi14.tag2 Psi14.tg) k)
    (Psi14.p4_cv triples5 (Psi14.tag3 Psi14.tg) k) (Psi14.p4_wv triples5 (Psi14.tag3 Psi14.tg) k)
    (Psi14.p4_cv quads5 (Psi14.tag4 Psi14.tg) k) (Psi14.p4_wv quads5 (Psi14.tag4 Psi14.tg) k)

theorem p4_pageLoT {k : ℕ} (hk : k + 8192 ≤ 500000000) (hg : p4_grd5 k = true) :
    ∀ t < 8176, UpValid5 Psi14.tg (k + 8 + t) (digit (p4_out5 k) 96 t) := by
  intro t ht
  have hd := p4_pageLo
    (n2 := fun l => count pairs5 (Psi14.tag2 Psi14.tg) (k + l))
    (w2 := fun l => weight pairs5 (Psi14.tag2 Psi14.tg) (k + l))
    (n3 := fun l => count triples5 (Psi14.tag3 Psi14.tg) (k + l))
    (w3 := fun l => weight triples5 (Psi14.tag3 Psi14.tg) (k + l))
    (n4 := fun l => count quads5 (Psi14.tag4 Psi14.tg) (k + l))
    (w4 := fun l => weight quads5 (Psi14.tag4 Psi14.tg) (k + l))
    (fun l hl => (p4_lane_small5 hk hl).1) (fun l hl => (p4_lane_small5 hk hl).2.1)
    (fun l hl => (p4_lane_small5 hk hl).2.2)
    (p4_mono_gen pairs5 (Psi14.tag2 Psi14.tg) k) (p4_mono_gen triples5 (Psi14.tag3 Psi14.tg) k)
    (p4_mono_gen quads5 (Psi14.tag4 Psi14.tg) k) hg t ht
  change digit (p4_out5 k) 96 t =
    Psi14.p4_up (fun l => count pairs5 (Psi14.tag2 Psi14.tg) (k + l))
      (fun l => weight pairs5 (Psi14.tag2 Psi14.tg) (k + l))
      (fun l => count triples5 (Psi14.tag3 Psi14.tg) (k + l))
      (fun l => count quads5 (Psi14.tag4 Psi14.tg) (k + l))
      (fun l => weight quads5 (Psi14.tag4 Psi14.tg) (k + l)) t -
    Psi14.p4_un (fun l => weight triples5 (Psi14.tag3 Psi14.tg) (k + l)) t at hd
  show UpValid5 Psi14.tg (k + 8 + t) (digit (p4_out5 k) 96 t)
  rw [hd]
  unfold UpValid5 upPos5 upNeg5 Psi14.p4_up Psi14.p4_un N25 W25 N35 W35 N45 W45
  dsimp only
  have e1 : k + (9 + t) = k + 8 + t + 1 := by omega
  have e2 : k + (4 + t) = k + 8 + t - 4 := by omega
  rw [e1, e2]
  omega

theorem p4_step_all5 {d2 d3 d4 kf i : ℕ} (hk : kf + GK + 16 ≤ 500000000) (hi : i < 32)
    (h2 : d2 = pack 16 (GK + 16) (fun l => occ pairs5 (Psi14.tag2 Psi14.tg) (kf + l)))
    (f2 : ∀ l < GK + 16, occ pairs5 (Psi14.tag2 Psi14.tg) (kf + l) < 65536)
    (h3 : d3 = pack 16 (GK + 16) (fun l => occ triples5 (Psi14.tag3 Psi14.tg) (kf + l)))
    (f3 : ∀ l < GK + 16, occ triples5 (Psi14.tag3 Psi14.tg) (kf + l) < 65536)
    (h4 : d4 = pack 16 (GK + 16) (fun l => occ quads5 (Psi14.tag4 Psi14.tg) (kf + l)))
    (f4 : ∀ l < GK + 16, occ quads5 (Psi14.tag4 Psi14.tg) (kf + l) < 65536) :
    (Psi14.p4_N d2 (countBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i)) i =
        Psi14.p4_cv pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i) ∧
      Psi14.p4_W d2 (massBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i)) (kf + 8176 * i) i =
        Psi14.p4_wv pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i)) ∧
    (Psi14.p4_N d3 (countBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i)) i =
        Psi14.p4_cv triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i) ∧
      Psi14.p4_W d3 (massBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i)) (kf + 8176 * i) i =
        Psi14.p4_wv triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i)) ∧
    (Psi14.p4_N d4 (countBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) i =
        Psi14.p4_cv quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i) ∧
      Psi14.p4_W d4 (massBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) (kf + 8176 * i) i =
        Psi14.p4_wv quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) ∧
    (Psi14.laneAt (Psi14.p4_cv pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i)) 8175 =
        countBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * (i + 1)) ∧
      Psi14.laneAt (Psi14.p4_wv pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i)) 8175 =
        massBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * (i + 1))) ∧
    (Psi14.laneAt (Psi14.p4_cv triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i)) 8175 =
        countBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * (i + 1)) ∧
      Psi14.laneAt (Psi14.p4_wv triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i)) 8175 =
        massBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * (i + 1))) ∧
    (Psi14.laneAt (Psi14.p4_cv quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) 8175 =
        countBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * (i + 1)) ∧
      Psi14.laneAt (Psi14.p4_wv quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) 8175 =
        massBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * (i + 1))) := by
  have hGK : GK = 261632 := rfl
  have hk32 : kf + GK + 16 ≤ 4294967296 := le_trans hk (by decide)
  have hk' : kf + 8176 * i + 8192 ≤ 500000000 := by omega
  have hkk : kf + 8176 * i ≤ 500000000 := by omega
  obtain ⟨c2, m2, c3, m3, c4, m4⟩ := totals_small5 hkk
  have n2 := Psi14.p4_next pairs5 (Psi14.tag2 Psi14.tg) (k := kf + 8176 * i) (fun l hl => (p4_lane_small5 hk' hl).1)
  have n3 := Psi14.p4_next triples5 (Psi14.tag3 Psi14.tg) (k := kf + 8176 * i) (fun l hl => (p4_lane_small5 hk' hl).2.1)
  have n4 := Psi14.p4_next quads5 (Psi14.tag4 Psi14.tg) (k := kf + 8176 * i) (fun l hl => (p4_lane_small5 hk' hl).2.2)
  rw [show kf + 8176 * i + 8176 = kf + 8176 * (i + 1) by omega] at n2 n3 n4
  exact ⟨Psi14.p4_NW pairs5 (Psi14.tag2 Psi14.tg) hk32 hi h2 f2 c2 m2,
    Psi14.p4_NW triples5 (Psi14.tag3 Psi14.tg) hk32 hi h3 f3 c3 m3,
    Psi14.p4_NW quads5 (Psi14.tag4 Psi14.tg) hk32 hi h4 f4 c4 m4,
    n2, n3, n4⟩

noncomputable def p4_all5 (kf : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ go i => p4_grd5 (kf + 8176 * i) && go (i + 1))

theorem p4_all5_succ (kf n i : ℕ) :
    p4_all5 kf (n + 1) i = (p4_grd5 (kf + 8176 * i) && p4_all5 kf n (i + 1)) := rfl

theorem p4_all5_true {kf : ℕ} : ∀ n i, p4_all5 kf n i = true →
    ∀ j, i ≤ j → j < i + n → p4_grd5 (kf + 8176 * j) = true := by
  intro n
  induction n with
  | zero => intro i _ j h1 h2; omega
  | succ n ih =>
    intro i h j h1 h2
    rw [p4_all5_succ, Bool.and_eq_true] at h
    by_cases hj : j = i
    · rw [hj]; exact h.1
    · exact ih (i + 1) h.2 j (by omega) (by omega)

theorem p4_stloop5 {d2 d3 d4 kf : ℕ} (hk : kf + GK + 16 ≤ 500000000)
    (h2 : d2 = pack 16 (GK + 16) (fun i => occ pairs5 (Psi14.tag2 Psi14.tg) (kf + i)))
    (f2 : ∀ i < GK + 16, occ pairs5 (Psi14.tag2 Psi14.tg) (kf + i) < 65536)
    (h3 : d3 = pack 16 (GK + 16) (fun i => occ triples5 (Psi14.tag3 Psi14.tg) (kf + i)))
    (f3 : ∀ i < GK + 16, occ triples5 (Psi14.tag3 Psi14.tg) (kf + i) < 65536)
    (h4 : d4 = pack 16 (GK + 16) (fun i => occ quads5 (Psi14.tag4 Psi14.tg) (kf + i)))
    (f4 : ∀ i < GK + 16, occ quads5 (Psi14.tag4 Psi14.tg) (kf + i) < 65536) :
    ∀ n i, i + n = 32 → ∀ ok : Bool,
      Psi14.stLoop d2 d3 d4 n i (kf + 8176 * i)
        (countBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i))
        (massBefore pairs5 (Psi14.tag2 Psi14.tg) (kf + 8176 * i))
        (countBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i))
        (massBefore triples5 (Psi14.tag3 Psi14.tg) (kf + 8176 * i))
        (countBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i))
        (massBefore quads5 (Psi14.tag4 Psi14.tg) (kf + 8176 * i)) ok
        (pack 768 i (fun j => stAt5 (kf + 8176 * j))) =
      pack 768 32 (fun j => stAt5 (kf + 8176 * j)) +
        ((cond (ok && p4_all5 kf n i) 1 0 + stAt5 (kf + GK) <<< 768) <<< (768 * 32)) := by
  have hGK : GK = 261632 := rfl
  intro n
  induction n with
  | zero =>
    intro i hin ok
    have hi : i = 32 := by omega
    subst hi
    have e32 : kf + 8176 * 32 = kf + GK := by omega
    have eall : p4_all5 kf 0 32 = true := rfl
    rw [e32, eall, Bool.and_true]
    rfl
  | succ n ih =>
    intro i hin ok
    have hi : i < 32 := by omega
    obtain ⟨⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨c2, d2'⟩, ⟨c3, d3'⟩, ⟨c4, d4'⟩⟩ :=
      p4_step_all5 hk hi h2 f2 h3 f3 h4 f4
    rw [Psi14.p4_stloop_succ, a2, b2, a3, b3, a4, b4, c2, d2', c3, d3', c4, d4']
    show Psi14.stLoop d2 d3 d4 n (i + 1) (kf + 8176 * i + 8176) _ _ _ _ _ _ _
        (pack 768 i (fun j => stAt5 (kf + 8176 * j)) + stAt5 (kf + 8176 * i) <<< (768 * i)) = _
    rw [Psi14.p4_pack_succ 768 i (fun j => stAt5 (kf + 8176 * j)),
      show kf + 8176 * i + 8176 = kf + 8176 * (i + 1) by omega]
    have hrec := ih (i + 1) (by omega) (ok && p4_grd5 (kf + 8176 * i))
    rw [Bool.and_assoc] at hrec
    exact hrec

theorem groupSt_spec5 {d2 d3 d4 kf : ℕ} (hk : kf + GK + 16 ≤ 500000000)
    (h2 : d2 = pack 16 (GK + 16) (fun i => occ pairs5 (Psi14.tag2 Psi14.tg) (kf + i)))
    (f2 : ∀ i < GK + 16, occ pairs5 (Psi14.tag2 Psi14.tg) (kf + i) < 65536)
    (h3 : d3 = pack 16 (GK + 16) (fun i => occ triples5 (Psi14.tag3 Psi14.tg) (kf + i)))
    (f3 : ∀ i < GK + 16, occ triples5 (Psi14.tag3 Psi14.tg) (kf + i) < 65536)
    (h4 : d4 = pack 16 (GK + 16) (fun i => occ quads5 (Psi14.tag4 Psi14.tg) (kf + i)))
    (f4 : ∀ i < GK + 16, occ quads5 (Psi14.tag4 Psi14.tg) (kf + i) < 65536) :
    (∀ i < 32, Psi14.stField (Psi14.groupSt d2 d3 d4 kf (stAt5 kf)) i = stAt5 (kf + 8176 * i)) ∧
      Psi14.stField (Psi14.groupSt d2 d3 d4 kf (stAt5 kf)) 32 = cond (p4_all5 kf 32 0) 1 0 ∧
      Nat.shiftRight (Psi14.groupSt d2 d3 d4 kf (stAt5 kf)) (768 * 33) = stAt5 (kf + GK) := by
  have hGK : GK = 261632 := rfl
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := stAt5_fields (by omega : kf ≤ 500000000)
  have hfl := p4_stloop5 hk h2 f2 h3 f3 h4 f4 32 0 (by omega) true
  have e0 : kf + 8176 * 0 = kf := by omega
  have ep : pack 768 0 (fun j => stAt5 (kf + 8176 * j)) = 0 := Finset.sum_range_zero _
  rw [e0, ep, Bool.true_and] at hfl
  have eg : Psi14.groupSt d2 d3 d4 kf (stAt5 kf) =
      pack 768 32 (fun j => stAt5 (kf + 8176 * j)) +
        ((cond (p4_all5 kf 32 0) 1 0 + stAt5 (kf + GK) <<< 768) <<< (768 * 32)) := by
    unfold Psi14.groupSt
    rw [s0, s1, s2, s3, s4, s5]
    exact hfl
  have hfit : Fits 768 32 (fun j => stAt5 (kf + 8176 * j)) :=
    fun j hj => stAt5_lt (by omega : kf + 8176 * j ≤ 500000000)
  have hc : cond (p4_all5 kf 32 0) 1 0 < 2 ^ 768 := by
    cases p4_all5 kf 32 0 <;> simp
  obtain ⟨f1, f2', f3'⟩ := Psi14.p4_fields (stAt5 (kf + GK)) hfit hc
  rw [eg]
  refine ⟨fun i hi => ?_, ?_, f3'⟩
  · rw [Psi14.p4_stField]; exact f1 i hi
  · rw [Psi14.p4_stField]; exact f2'

noncomputable def pageOfLo (d2 d3 d4 kf st : ℕ) : ℕ :=
  let s2 := Psi14.spread96 d2
  let s3 := Psi14.spread96 d3
  let s4 := Psi14.spread96 d4
  pageOutLo (Psi14.lanesN s2 (Psi14.stF st 0)) (Psi14.lanesW s2 (Psi14.stF st 1) kf)
    (Psi14.lanesN s3 (Psi14.stF st 2)) (Psi14.lanesW s3 (Psi14.stF st 3) kf)
    (Psi14.lanesN s4 (Psi14.stF st 4)) (Psi14.lanesW s4 (Psi14.stF st 5) kf)

theorem pageOfMLo_eq : pageOfMLo = pageOfLo := by
  funext d2 d3 d4 kf st
  unfold pageOfMLo pageOfLo
  simp only [Psi14.spread96M_eq, Psi14.lanesWM_eq]

theorem p4_pageOfLo {d2 d3 d4 kf i : ℕ} (hk : kf + GK + 16 ≤ 500000000) (hi : i < 32)
    (h2 : d2 = pack 16 (GK + 16) (fun l => occ pairs5 (Psi14.tag2 Psi14.tg) (kf + l)))
    (f2 : ∀ l < GK + 16, occ pairs5 (Psi14.tag2 Psi14.tg) (kf + l) < 65536)
    (h3 : d3 = pack 16 (GK + 16) (fun l => occ triples5 (Psi14.tag3 Psi14.tg) (kf + l)))
    (f3 : ∀ l < GK + 16, occ triples5 (Psi14.tag3 Psi14.tg) (kf + l) < 65536)
    (h4 : d4 = pack 16 (GK + 16) (fun l => occ quads5 (Psi14.tag4 Psi14.tg) (kf + l)))
    (f4 : ∀ l < GK + 16, occ quads5 (Psi14.tag4 Psi14.tg) (kf + l) < 65536) :
    pageOfLo (W11bHighBank.quickSlice d2 16 (8176 * i) 8192)
      (W11bHighBank.quickSlice d3 16 (8176 * i) 8192)
      (W11bHighBank.quickSlice d4 16 (8176 * i) 8192)
      (kf + 8176 * i) (stAt5 (kf + 8176 * i)) = p4_out5 (kf + 8176 * i) := by
  have hGK : GK = 261632 := rfl
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := stAt5_fields (by omega : kf + 8176 * i ≤ 500000000)
  obtain ⟨⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, _⟩ := p4_step_all5 hk hi h2 f2 h3 f3 h4 f4
  show pageOutLo
    (Psi14.p4_N d2 (Psi14.stF (stAt5 (kf + 8176 * i)) 0) i)
    (Psi14.p4_W d2 (Psi14.stF (stAt5 (kf + 8176 * i)) 1) (kf + 8176 * i) i)
    (Psi14.p4_N d3 (Psi14.stF (stAt5 (kf + 8176 * i)) 2) i)
    (Psi14.p4_W d3 (Psi14.stF (stAt5 (kf + 8176 * i)) 3) (kf + 8176 * i) i)
    (Psi14.p4_N d4 (Psi14.stF (stAt5 (kf + 8176 * i)) 4) i)
    (Psi14.p4_W d4 (Psi14.stF (stAt5 (kf + 8176 * i)) 5) (kf + 8176 * i) i) = _
  rw [s0, s1, s2, s3, s4, s5, a2, b2, a3, b3, a4, b4]
  rfl

noncomputable def groupStVal5 (g : ℕ) : ℕ := Psi14.seqSt sec2_5 sec3_5 sec4_5 KS st0_5 g

noncomputable def pageLit5 (g : ℕ) : ℕ :=
  let G := Nat.div g 32
  let i := Nat.mod g 32
  pageOfLo (W11bHighBank.quickSlice (Psi14.digG sec2_5 G) 16 (Nat.mul 8176 i) 8192)
    (W11bHighBank.quickSlice (Psi14.digG sec3_5 G) 16 (Nat.mul 8176 i) 8192)
    (W11bHighBank.quickSlice (Psi14.digG sec4_5 G) 16 (Nat.mul 8176 i) 8192)
    (Nat.add (Nat.add KS (Nat.mul GK G)) (Nat.mul 8176 i))
    (Psi14.stField (groupStVal5 G) i)

theorem p4_seq5 (c : CfgOK5) (f : FlagsOK5) : ∀ g, g < NG →
    groupStVal5 g =
      Psi14.groupSt (Psi14.digG sec2_5 g) (Psi14.digG sec3_5 g) (Psi14.digG sec4_5 g)
        (KS + GK * g) (stAt5 (KS + GK * g)) := by
  intro g
  induction g with
  | zero =>
    intro _
    have e0 : KS = KS + GK * 0 := by rw [Nat.mul_zero, Nat.add_zero]
    unfold groupStVal5 Psi14.seqSt
    rw [← e0, st0_5_spec c f]
    rfl
  | succ g ih =>
    intro hg
    have hg0 : g < NG := Nat.lt_of_succ_lt hg
    have hk : KS + GK * g + GK + 16 ≤ 500000000 := by
      have hk32 := c.k32
      have hWN : WN = NG * 261632 + 16 := rfl
      have hGK : GK = 261632 := rfl
      have hm : (g + 1) * 261632 ≤ NG * 261632 := Nat.mul_le_mul_right 261632 hg0
      rw [hGK]; omega
    obtain ⟨d2, b2⟩ := dig2_5_spec c f hg0
    obtain ⟨d3, b3⟩ := dig3_5_spec c f hg0
    obtain ⟨d4, b4⟩ := dig4_5_spec c f hg0
    have endSt : Nat.shiftRight (groupStVal5 g) (768 * 33) = stAt5 (KS + GK * (g + 1)) := by
      rw [ih hg0, (groupSt_spec5 hk d2 b2 d3 b3 d4 b4).2.2, Psi14.p4_ar_next]
    show Psi14.groupSt (Psi14.digG sec2_5 (g + 1)) (Psi14.digG sec3_5 (g + 1)) (Psi14.digG sec4_5 (g + 1))
      (KS + GK * (g + 1)) (Nat.shiftRight (groupStVal5 g) (768 * 33)) = _
    rw [endSt]

theorem pageLit5_eq (c : CfgOK5) (f : FlagsOK5) {g : ℕ} (hg : g < 32 * NG) :
    pageLit5 g = p4_out5 (KS + GK * (g / 32) + 8176 * (g % 32)) ∧
      p4_grd5 (KS + GK * (g / 32) + 8176 * (g % 32)) = true := by
  have hq : g / 32 < NG := by omega
  have hr : g % 32 < 32 := Nat.mod_lt _ (by decide)
  have hk : KS + GK * (g / 32) + GK + 16 ≤ 500000000 := by
    have hk32 := c.k32
    have hWN : WN = NG * 261632 + 16 := rfl
    have hGK : GK = 261632 := rfl
    have hm : (g / 32 + 1) * 261632 ≤ NG * 261632 := Nat.mul_le_mul_right 261632 hq
    rw [hGK]; omega
  obtain ⟨d2, b2⟩ := dig2_5_spec c f hq
  obtain ⟨d3, b3⟩ := dig3_5_spec c f hq
  obtain ⟨d4, b4⟩ := dig4_5_spec c f hq
  have gs := groupSt_spec5 hk d2 b2 d3 b3 d4 b4
  have hseq := p4_seq5 c f (g / 32) hq
  have hfl : Psi14.stField (Psi14.groupSt (Psi14.digG sec2_5 (g / 32)) (Psi14.digG sec3_5 (g / 32))
      (Psi14.digG sec4_5 (g / 32)) (KS + GK * (g / 32)) (stAt5 (KS + GK * (g / 32)))) 32 = 1 := by
    rw [← hseq]; exact f.fG (g / 32) hq
  rw [gs.2.1] at hfl
  have hall : p4_all5 (KS + GK * (g / 32)) 32 0 = true := Psi14.p4_cond_one hfl
  have hgrd : p4_grd5 (KS + GK * (g / 32) + 8176 * (g % 32)) = true :=
    p4_all5_true 32 0 hall (g % 32) (Nat.zero_le _) hr
  have hst : Psi14.stField (groupStVal5 (g / 32)) (g % 32) =
      stAt5 (KS + GK * (g / 32) + 8176 * (g % 32)) := by
    rw [hseq]; exact gs.1 (g % 32) hr
  refine ⟨?_, hgrd⟩
  unfold pageLit5
  dsimp only
  change pageOfLo (W11bHighBank.quickSlice (Psi14.digG sec2_5 (g / 32)) 16 (8176 * (g % 32)) 8192)
    (W11bHighBank.quickSlice (Psi14.digG sec3_5 (g / 32)) 16 (8176 * (g % 32)) 8192)
    (W11bHighBank.quickSlice (Psi14.digG sec4_5 (g / 32)) 16 (8176 * (g % 32)) 8192)
    (KS + GK * (g / 32) + 8176 * (g % 32)) (Psi14.stField (groupStVal5 (g / 32)) (g % 32)) = _
  rw [hst]
  exact p4_pageOfLo hk hr d2 b2 d3 b3 d4 b4

theorem pagesLo_valid (c : CfgOK5) (f : FlagsOK5) :
    ∀ k1 k2 k : ℕ, K0 ≤ k1 → k2 ≤ K1 → k2 ≤ k1 + SPAN → k1 ≤ k → k ≤ k2 →
      UpValid5 Psi14.tg k (upDLo (prepCLo pageLit5 k1 k2) k) := by
  intro k1 k2 k h0 h1 hs hk1 hk2
  have hK : K1 < 500000000 := by decide
  have hk1_lt : k1 < 4294967296 := by omega
  have kp := c.kp
  have hk1_lo : KS + 8 ≤ k1 := by omega
  have h1k1 : 1 ≤ k1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = k1 + j := ⟨k - k1, (Nat.add_sub_of_le hk1).symm⟩
  set g := (k1 - (KS + 8)) / 8176
  set o := (k1 - (KS + 8)) % 8176
  set m := k2 - k1 + 1
  have hm_lt : m ≤ 1024 := by
    dsimp only [m]
    have hsp : SPAN = 1023 := rfl
    rw [hsp] at hs
    omega
  have hj_lt : j < m := by dsimp only [m]; omega
  have hGK : GK = 261632 := rfl
  have hK1_ng : K1 + 8 < KS + NG * GK := c.k1
  have hg_lt : g < 32 * NG := by
    have : 8176 * g ≤ k1 - (KS + 8) := Nat.mul_div_le _ _
    rw [hGK] at hK1_ng
    omega
  have hpage_k : ∀ (g' r : ℕ), g' < 32 * NG → r < 8176 →
      UpValid5 Psi14.tg (KS + 8 + 8176 * g' + r) (digit (pageLit5 g') 96 r) := by
    intro g' r hg' hr'
    obtain ⟨ep, egrd⟩ := pageLit5_eq c f hg'
    have hkf : KS + GK * (g' / 32) + 8176 * (g' % 32) + 8192 ≤ 500000000 := by
      have hk32 := c.k32
      have hWN : WN = NG * 261632 + 16 := rfl
      have hm1 : (g' / 32 + 1) * 261632 ≤ NG * 261632 := Nat.mul_le_mul_right 261632 (show g' / 32 < NG by omega)
      have h2' : g' % 32 ≤ 31 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      rw [hGK]; omega
    have hv := p4_pageLoT hkf egrd r hr'
    have ek : KS + GK * (g' / 32) + 8176 * (g' % 32) + 8 + r = KS + 8 + 8176 * g' + r := by
      have := Nat.div_add_mod g' 32; rw [hGK]; omega
    rw [ep, ← ek]
    exact hv
  have ho_lt : o < 8176 := Nat.mod_lt _ (by decide)
  have ek1 : k1 = KS + 8 + 8176 * g + o := by
    have := Nat.div_add_mod (k1 - (KS + 8)) 8176; omega
  have hprep : prepCLo pageLit5 k1 k2 = hdCLo pageLit5 k1 m o g := by
    unfold prepCLo
    rw [W11bPhase.forceNat_eq, W11bPhase.forceNat_eq]
    rfl
  rw [hprep, hj]
  unfold hdCLo
  by_cases hfit : o + m ≤ 8176
  · have hble : Nat.ble (Nat.add o m) 8176 = true := Nat.ble_eq.mpr hfit
    rw [hble, Bool.cond_true]
    rw [hd_readLo hk1_lt h1k1 hj_lt, Psi14.hd_slice (pageLit5 g) o m j hj_lt]
    have ek_eq : k1 + j = KS + 8 + 8176 * g + (o + j) := by omega
    rw [ek_eq]
    exact hpage_k g (o + j) hg_lt (by omega)
  · have hble : Nat.ble (Nat.add o m) 8176 = false := by
      cases hb : Nat.ble (Nat.add o m) 8176
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hfit
    rw [hble, Bool.cond_false, W11bPhase.forceNat_eq]
    rw [hd_readLo hk1_lt h1k1 hj_lt]
    by_cases hjo : j < 8176 - o
    · change UpValid5 Psi14.tg (k1 + j) (digit (W11bHighBank.quickSlice (pageLit5 g) 96 o (Nat.sub 8176 o) +
          W11bHighBank.quickSlice (pageLit5 (Nat.succ g)) 96 0 (Nat.sub (Nat.add o m) 8176) <<<
            (96 * Nat.sub 8176 o)) 96 j)
      rw [Psi14.hd_join_lo (pageLit5 g) o (Nat.sub 8176 o) j _ hjo]
      have ek_eq : k1 + j = KS + 8 + 8176 * g + (o + j) := by omega
      rw [ek_eq]
      exact hpage_k g (o + j) hg_lt (by omega)
    · obtain ⟨i, hi⟩ : ∃ i, j = (8176 - o) + i := ⟨j - (8176 - o), by omega⟩
      have hi2 : i < Nat.sub (Nat.add o m) 8176 := by
        show i < (o + m) - 8176
        omega
      have hjoin : UpValid5 Psi14.tg (k1 + (8176 - o + i))
          (digit (W11bHighBank.quickSlice (pageLit5 g) 96 o (8176 - o) +
            W11bHighBank.quickSlice (pageLit5 (g + 1)) 96 0 (Nat.sub (Nat.add o m) 8176) <<< (96 * (8176 - o)))
            96 (8176 - o + i)) := by
        rw [Psi14.hd_join_hi (pageLit5 g) (pageLit5 (g + 1)) o 0 (8176 - o) (Nat.sub (Nat.add o m) 8176) i hi2,
          Nat.zero_add]
        have hg1_lt : g + 1 < 32 * NG := by
          have h1' : k1 + j ≤ K1 := by omega
          rw [hGK] at hK1_ng
          omega
        have ek_eq : k1 + (8176 - o + i) = KS + 8 + 8176 * (g + 1) + i := by omega
        rw [ek_eq]
        exact hpage_k (g + 1) i hg1_lt (by omega)
      rw [hi]
      exact hjoin

end

end M69c.Psi15
