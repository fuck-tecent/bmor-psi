import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part018
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part034
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part042
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part063
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part065
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part068
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscConcrete
open Equiv Function


namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
lemma cf_Acls : τ.cls F.A = (F.k : ℤ) • F.a := by
  rw [cls_eq_card_smul F.hA F.hcA, F.hk]

lemma cf_det_smul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

 
lemma cf_reach_next_pow (g : F.coverRowGraph.X) (n : ℕ) :
    Relation.ReflTransGen F.coverRowGraph.arc g ((F.coverRowGraph.next ^ n) g) := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih =>
    refine ih.tail ?_
    rw [pow_succ', Perm.mul_apply]
    exact F.coverRowGraph.arc_next _

 
lemma cf_shift (g : F.coverRowGraph.X) :
    ∃ L : ℕ, 0 < L ∧ (F.coverRowGraph.next ^ L) g = F.coverRowGraph.add g F.a := by
  obtain ⟨⟨o, z⟩, ho⟩ := (g : F.setup.Gap)
  refine ⟨Function.minimalPeriod (ρ.toCMap.rowNext F.A) o, F.setup.rowsPf_L_pos ho, ?_⟩
  apply Subtype.ext
  show ((F.setup.gNext ^ Function.minimalPeriod (ρ.toCMap.rowNext F.A) o) ⟨(o, z), ho⟩).1 =
    (o, z + F.a)
  rw [TightSetup.gNext_pow_val]
  exact F.setup.rowsPf_nx_period ho z

 
lemma cf_exists_mem : ∃ o, o ∈ F.A := by
  have hk : 0 < (ρ.toCMap.famCycles F.A).card := by rw [F.hk]; have := F.hk2; omega
  obtain ⟨C, hC⟩ := Finset.card_pos.1 hk
  unfold famCycles at hC
  obtain ⟨o, ho, -⟩ := Finset.mem_image.1 hC
  exact ⟨o, ho⟩

 
lemma cf_walk_a : ∃ d : G.Dart, Relation.ReflTransGen (FiveDisc.cstep τ) (d, 0) (d, F.a) := by
  obtain ⟨o, ho⟩ := F.cf_exists_mem
  let g : F.setup.Gap := ⟨(o, 0), ho⟩
  obtain ⟨L, -, hL⟩ := F.cf_shift g
  have h := F.cf_reach_cstep (F.cf_reach_next_pow g L)
  rw [hL] at h
  refine ⟨o, ?_⟩
  have e : (F.coverRowGraph.add g F.a : F.setup.Gap).1 = (o, F.a) := by
    show (o, (0 : ℤ × ℤ) + F.a) = (o, F.a)
    rw [zero_add]
  rw [e] at h
  exact h

 
lemma cf_walk_Γ :
    ∃ d : G.Dart, Relation.ReflTransGen (FiveDisc.cstep τ) (d, 0) (d, τ.curveCls F.S) := by
  obtain ⟨g, hg⟩ := F.coverRowGraph.cycΓ
  have h := F.cf_reach_cstep (g := (g : F.setup.Gap)) hg
  have h' := cf_reach_shift (-(g : F.setup.Gap).1.2) h
  refine ⟨(g : F.setup.Gap).1.1, ?_⟩
  have e1 : FiveDisc.cshift (-(g : F.setup.Gap).1.2) (g : F.setup.Gap).1 =
      ((g : F.setup.Gap).1.1, 0) := by
    simp only [FiveDisc.cshift, add_neg_cancel]
  have e2 : FiveDisc.cshift (-(g : F.setup.Gap).1.2)
      (F.coverRowGraph.add g F.coverRowGraph.Γ : F.setup.Gap).1 =
      ((g : F.setup.Gap).1.1, τ.curveCls F.S) := by
    show ((g : F.setup.Gap).1.1, (g : F.setup.Gap).1.2 + τ.curveCls F.S +
      -(g : F.setup.Gap).1.2) = _
    refine Prod.ext rfl ?_
    show (g : F.setup.Gap).1.2 + τ.curveCls F.S + -(g : F.setup.Gap).1.2 = τ.curveCls F.S
    abel
  rw [e1, e2] at h'
  exact h'

lemma cf_det_a_Γ : det F.a (τ.curveCls F.S) ≠ 0 := by
  intro h
  have h1 := F.N_pos
  rw [F.cf_Acls, cf_det_smul, h, mul_zero] at h1
  exact lt_irrefl 0 h1

 
lemma cf_fst_cfOut (v : ρ.toCMap.Vertex) (d : G.Dart) (hv : ρ.toCMap.vert d = v) :
    (F.cfOut v).fst = d.fst :=
  (ρ.vert_eq_vert_iff _ _).1 ((F.vert_cfOut v).trans hv.symm)

 
theorem exists_coverFrame : Nonempty (GNW.Five.CoverFrame F.coverRowGraph G) := by
  classical
  obtain ⟨d₁, h₁⟩ := F.cf_walk_a
  obtain ⟨d₂, h₂⟩ := F.cf_walk_Γ
  have hiso : ∀ y : V, ∃ y', G.Adj y y' := fun y =>
    (F.h4.connected (by norm_num)).exists_adj_of_exists_ne (F.h4.exists_ne (by norm_num) y)
  refine ⟨{
    adj := fun u w => u ≠ w ∧ F.coverRowGraph.arc (F.coverRowGraph.prv u) w
    adj_iff := fun u w => Iff.rfl
    adj_symm := ?_
    adj_next := ?_
    planar := fun S E hEadj hEs hES hconn hne =>
      F.cf_planar F.cf_det_a_Γ h₁ h₂ S E hEadj hEs hES hconn hne
    w₀ := F.a
    shift := F.cf_shift
    proj := fun g => (g : F.setup.Gap).1.1.fst
    proj_add := fun g w => rfl
    proj_eq := ?_
    proj_adj := ?_
    lift_adj := ?_
    lift_inj := ?_
    proj_surj := ?_
    Acls_dvd := ?_
    shiftk := ?_ }⟩
  · 
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    refine (F.cf_adj_iff w u).2 ⟨ρ.toCMap.α e, ?_, ?_⟩
    · have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
      show ρ.toCMap.head e = ρ.toCMap.vert (w : F.setup.Gap).1.1
      rw [hw1, F.vert_cfOut]
    · have hw2 : (w : F.setup.Gap).1.2 = (u : F.setup.Gap).1.2 + τ.ω e := congrArg Prod.snd hw
      have hh : ρ.toCMap.head (ρ.toCMap.α e) = ρ.toCMap.vert (u : F.setup.Gap).1.1 := by
        rw [← he]; simp [CMap.head]
      refine Prod.ext ?_ ?_
      · show (u : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head (ρ.toCMap.α e))
        rw [hh, F.cfOut_eq (u : F.setup.Gap).2]
      · show (u : F.setup.Gap).1.2 = (w : F.setup.Gap).1.2 + τ.ω (ρ.toCMap.α e)
        rw [hw2, τ.ω_α]
        abel
  · 
    intro u
    refine (F.cf_adj_iff u (F.coverRowGraph.next u)).2 ⟨(u : F.setup.Gap).1.1, rfl, ?_⟩
    refine Prod.ext ?_ rfl
    show ρ.toCMap.rowNext F.A (u : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head (u : F.setup.Gap).1.1)
    exact F.cfOut_eq_of (F.hA.rowNext_mem (u : F.setup.Gap).2)
      (F.hA.vert_rowNext (u : F.setup.Gap).2)
  · 
    intro g h hgh
    have hv : ρ.toCMap.vert (g : F.setup.Gap).1.1 = ρ.toCMap.vert (h : F.setup.Gap).1.1 :=
      (ρ.vert_eq_vert_iff _ _).2 hgh
    have ho : (g : F.setup.Gap).1.1 = (h : F.setup.Gap).1.1 :=
      F.hA.out_unique (g : F.setup.Gap).2 (h : F.setup.Gap).2 hv
    refine ⟨(h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2, ?_⟩
    apply Subtype.ext
    show (h : F.setup.Gap).1 = ((g : F.setup.Gap).1.1,
      (g : F.setup.Gap).1.2 + ((h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2))
    refine Prod.ext ho.symm ?_
    show (h : F.setup.Gap).1.2 = (g : F.setup.Gap).1.2 + ((h : F.setup.Gap).1.2 - (g : F.setup.Gap).1.2)
    abel
  · 
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
    have h1 : (u : F.setup.Gap).1.1.fst = e.fst := ((ρ.vert_eq_vert_iff _ _).1 he).symm
    have h2 : (w : F.setup.Gap).1.1.fst = e.snd := by
      rw [hw1]; exact F.cf_fst_cfOut _ e.symm rfl
    show G.Adj (u : F.setup.Gap).1.1.fst (w : F.setup.Gap).1.1.fst
    rw [h1, h2]
    exact e.adj
  · 
    intro u y hy
    let e : G.Dart := ⟨((u : F.setup.Gap).1.1.fst, y), hy⟩
    refine ⟨F.cfGap (ρ.toCMap.head e) ((u : F.setup.Gap).1.2 + τ.ω e), ?_, ?_⟩
    · refine (F.cf_adj_iff u _).2 ⟨e, ?_, rfl⟩
      exact (ρ.vert_eq_vert_iff _ _).2 rfl
    · show (F.cfOut (ρ.toCMap.head e)).fst = y
      exact F.cf_fst_cfOut _ e.symm rfl
  · 
    intro u w w' h h' hp
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 h
    obtain ⟨e', he', hw'⟩ := (F.cf_adj_iff u w').1 h'
    have hw1 : (w : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e) := congrArg Prod.fst hw
    have hw1' : (w' : F.setup.Gap).1.1 = F.cfOut (ρ.toCMap.head e') := congrArg Prod.fst hw'
    have hs : e.snd = e'.snd := by
      have a1 : (w : F.setup.Gap).1.1.fst = e.snd := by
        rw [hw1]; exact F.cf_fst_cfOut _ e.symm rfl
      have a2 : (w' : F.setup.Gap).1.1.fst = e'.snd := by
        rw [hw1']; exact F.cf_fst_cfOut _ e'.symm rfl
      rw [← a1, ← a2]
      exact hp
    have hf : e.fst = e'.fst :=
      ((ρ.vert_eq_vert_iff _ _).1 he).trans ((ρ.vert_eq_vert_iff _ _).1 he').symm
    have hee : e = e' := SimpleGraph.Dart.ext e e' (Prod.ext hf hs)
    subst hee
    exact Subtype.ext (hw.trans hw'.symm)
  · 
    intro y
    obtain ⟨y', hy'⟩ := hiso y
    let e : G.Dart := ⟨(y, y'), hy'⟩
    refine ⟨F.cfGap (ρ.toCMap.vert e) 0, ?_⟩
    show (F.cfOut (ρ.toCMap.vert e)).fst = y
    exact F.cf_fst_cfOut _ e rfl
  · 
    intro w
    refine ⟨det F.a w, ?_⟩
    show det (τ.cls F.A) w = (F.k : ℤ) * det F.a w
    rw [F.cf_Acls, cf_det_smul]
  · 
    obtain ⟨E, hE⟩ := Lattice.exists_det_eq_one F.ha
    refine ⟨E, ?_⟩
    have hE' : det F.a E = 1 := hE
    show det (τ.cls F.A) E = (F.k : ℤ)
    rw [F.cf_Acls, cf_det_smul, hE', mul_one]

end GNW.CMap.TorusCoords.FiveData
end Source_TorusFiveDiscConcrete

section Source_TorusFiveShortBarrier
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
structure FsBarrier (St : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (Λ : St.FsLift S)
    (T : ℤ × ℤ) where
  u : ℤ
  v : ℤ
  hvu : v < u
  hlen : u - v < det (τ.cls St.A) (St.Y - T)
  w : ℤ → D
  wz : ℤ → ℤ × ℤ
  cl : ℤ → D
  ch : ℤ → D
  w_mem : ∀ r, v < r → r ≤ u → w r ∈ St.A
  w_row : ∀ r, v < r → r ≤ u → St.lev (w r) (wz r) = r
  cl_vert : ∀ r, v < r → r ≤ u → M.vert (cl r) = M.vert (w r)
  ch_vert : ∀ r, v < r → r ≤ u → M.vert (ch r) = M.vert (w r)
  ne : ∀ r, v < r → r ≤ u → cl r ≠ ch r
  link : ∀ r, v < r → r < u → FsHs M St.G (ch r) (wz r) (cl (r + 1)) (wz (r + 1))
  top : FsHs M St.G (ch u) (wz u) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
  bot : FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T)))
    (Λ.pos (v - det (τ.cls St.A) T) + T) (cl (v + 1)) (wz (v + 1))

namespace FsBarrier

variable {St : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} {Λ : St.FsLift S} {T : ℤ × ℤ}
  (Br : St.FsBarrier S Λ T)

 
noncomputable def bo (r : ℤ) : D := if r ≤ Br.u then Br.w r else Λ.o r
noncomputable def bz (r : ℤ) : ℤ × ℤ := if r ≤ Br.u then Br.wz r else Λ.pos r
noncomputable def bci (r : ℤ) : D := if r ≤ Br.u then Br.cl r else S.inC (Λ.idx r)
noncomputable def bco (r : ℤ) : D := if r ≤ Br.u then Br.ch r else S.outC (Λ.idx r)

lemma fs_ext_decomp {β : ℤ} (hβ : 0 < β) (r₀ r : ℤ) :
    r = (r₀ + (r - r₀) % β) + ((r - r₀) / β) * β ∧ r₀ ≤ r₀ + (r - r₀) % β ∧
      r₀ + (r - r₀) % β < r₀ + β := by
  have h1 := Int.emod_add_mul_ediv (r - r₀) β
  have h2 := Int.emod_nonneg (r - r₀) hβ.ne'
  have h3 := Int.emod_lt_of_pos (r - r₀) hβ
  refine ⟨?_, by omega, by omega⟩
  linarith [mul_comm β ((r - r₀) / β)]

variable (hτ : τ.IsGood) (hcS : τ.curveCls S = St.Y)
  (hnS : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y)
  {B : Finset D} (hB : M.IsFamily B) (hAB : τ.cls St.A - τ.cls B = St.Y)
  (hT : det T St.Y = 1) (hσ : 0 ≤ det (τ.cls St.A) T)
include hτ hcS hnS hB hAB hT hσ

 
theorem exists_curve :
    ∃ m, ∃ S₂ : M.VFCurve m, ∃ Λ₂ : St.FsLift S₂, S₂.IsSimple ∧ St.FsTransverse S₂ ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) → Λ₂.sep r = Λ.sep r) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        Λ₂.sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) T)) T) ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx r) ∧ S₂.outC (Λ₂.idx r) = S.outC (Λ.idx r)) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx (r - det (τ.cls St.A) T)) ∧
        S₂.outC (Λ₂.idx r) = S.outC (Λ.idx (r - det (τ.cls St.A) T))) := by
  set β := det (τ.cls St.A) (St.Y - T) with hβdef
  set σ := det (τ.cls St.A) T with hσdef
  set N := det (τ.cls St.A) St.Y with hNdef
  have hβN : β = N - σ := by rw [hβdef, det_sub_right]
  have hβpos : 0 < β := by have := Br.hvu; have := Br.hlen; omega
  set r₀ := Br.v + 1 with hr₀
  set Yc := St.Y - T with hYc
  
  have base : ∀ r, r₀ ≤ r → r < r₀ + β →
      Br.bo r ∈ St.A ∧ St.lev (Br.bo r) (Br.bz r) = r ∧
      M.vert (Br.bci r) = M.vert (Br.bo r) ∧ M.vert (Br.bco r) = M.vert (Br.bo r) ∧
      Br.bci r ≠ Br.bco r := by
    intro r h1 h2
    by_cases hu : r ≤ Br.u
    · simp only [bo, bz, bci, bco, if_pos hu]
      have hv : Br.v < r := by omega
      exact ⟨Br.w_mem r hv hu, Br.w_row r hv hu, Br.cl_vert r hv hu, Br.ch_vert r hv hu,
        Br.ne r hv hu⟩
    · simp only [bo, bz, bci, bco, if_neg hu]
      exact ⟨Λ.o_mem r, Λ.row r, (Λ.o_vert r).symm, (S.fsVert_outC _).trans (Λ.o_vert r).symm,
        S.ne _⟩
  
  let o := fsExt β r₀ Br.bo
  let z := fsExtZ β r₀ Yc Br.bz
  let ci := fsExt β r₀ Br.bci
  let co := fsExt β r₀ Br.bco
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = β := ⟨(β - 1).toNat, by omega⟩
  have hgen : ∀ r, ∃ r', r₀ ≤ r' ∧ r' < r₀ + β ∧ ∃ q : ℤ, r = r' + q * β ∧
      o r = Br.bo r' ∧ z r = Br.bz r' + q • Yc ∧ ci r = Br.bci r' ∧ co r = Br.bco r' := by
    intro r
    obtain ⟨h1, h2, h3⟩ := fs_ext_decomp hβpos r₀ r
    exact ⟨_, h2, h3, _, h1, rfl, rfl, rfl, rfl⟩
  have hlevYc : ∀ (d : D) (x : ℤ × ℤ) (q : ℤ), St.lev d (x + q • Yc) = St.lev d x + q * β := by
    intro d x q
    rw [St.lev_shift]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hβdef, hYc]
    ring
  have hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc := fun r => by
    rw [hm]; exact fsExtZ_per hβpos r₀ Yc _ r
  have hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hmem : ∀ r, o r ∈ St.A := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -⟩ := hgen r
    rw [ho]; exact (base r' h1 h2).1
  have hrow : ∀ r, St.lev (o r) (z r) = r := fun r => by
    obtain ⟨r', h1, h2, q, hr, ho, hz, -⟩ := hgen r
    rw [ho, hz, hlevYc, (base r' h1 h2).2.1, hr]
  have hvi : ∀ r, M.vert (ci r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, hi, -⟩ := hgen r
    rw [ho, hi]; exact (base r' h1 h2).2.2.1
  have hvo : ∀ r, M.vert (co r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, -, hc⟩ := hgen r
    rw [ho, hc]; exact (base r' h1 h2).2.2.2.1
  have hne : ∀ r, ci r ≠ co r := fun r => by
    obtain ⟨r', h1, h2, q, -, -, -, hi, hc⟩ := hgen r
    rw [hi, hc]; exact (base r' h1 h2).2.2.2.2
  
  have hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β →
      FsHs M St.G (Br.bco r) (Br.bz r) (Br.bci (r + 1)) (Br.bz (r + 1)) := by
    intro r h1 h2
    by_cases hu : r + 1 ≤ Br.u
    · have hu' : r ≤ Br.u := by omega
      simp only [bco, bz, bci, if_pos hu, if_pos hu']
      exact Br.link r (by omega) (by omega)
    · by_cases hu' : r ≤ Br.u
      · have hru : r = Br.u := by omega
        simp only [bco, bz, bci, if_neg hu, if_pos hu']
        rw [hru]
        exact Br.top
      · simp only [bco, bz, bci, if_neg hu, if_neg hu']
        exact Λ.hs r
  have hwrap : FsHs M St.G (Br.bco (r₀ + β - 1)) (Br.bz (r₀ + β - 1)) (Br.bci r₀)
      (Br.bz r₀ + Yc) := by
    have hu1 : ¬ (r₀ + β - 1 ≤ Br.u) := by have := Br.hlen; omega
    have hu2 : r₀ ≤ Br.u := by have := Br.hvu; omega
    simp only [bco, bz, bci, if_neg hu1, if_pos hu2]
    have e1 : r₀ + β - 1 = (Br.v - σ) + ((n : ℤ) + 1) := by push_cast at hnS; omega
    rw [e1, Λ.idx_period, Λ.pos_period, hcS]
    have := Br.bot.shift Yc
    rw [hYc, add_assoc, add_sub_cancel] at this
    exact this
  have hhs : ∀ r, FsHs M St.G (co r) (z r) (ci (r + 1)) (z (r + 1)) :=
    fsExt_hs hβpos r₀ Yc St.G Br.bz Br.bci Br.bco hbase hwrap
  obtain ⟨S₂, Λ₂, hcls, hΛo, hΛpos, hcorn⟩ := fs_curve_of_rows St m Yc r₀ o z ci co hpo hpz hpi hpc
    hmem hrow hvi hvo hne hhs
  have hn₂ : (((m + 1 : ℕ)) : ℤ) = det (τ.cls St.A) (τ.curveCls S₂) := by
    rw [hcls]; push_cast; rw [hm]
  refine ⟨m, S₂, Λ₂, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hTY : det T Yc = 1 := by rw [hYc, det_sub_right, det_self, sub_zero]; exact hT
    have hΔ : det (τ.cls St.A - τ.cls B) Yc = 1 := by
      rw [hAB, hYc, det_sub_right, det_self, zero_sub]
      have : det St.Y T = -det T St.Y := by simp only [det]; ring
      rw [this, hT]; ring
    refine fs_isSimple_of_card τ (fs_primitive hTY)
      (fun k S' => det_cls_curveCls_le hτ St.hA S') (fun k S' => det_cls_curveCls_le hτ hB S')
      (by rw [hAB]; exact fs_primitive hT) hΔ ?_ S₂ hcls ?_
    · rw [hAB]; show β ≤ N; omega
    · rw [← hcls]; exact hn₂
  · have h := tight_local hτ St.hA S₂ hn₂ i
    exact ⟨h.2.1, h.2.2⟩
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o r, Λ.pos r)
    rw [hΛo, hΛpos]
    show (fsExt β r₀ Br.bo r, fsExtZ β r₀ Yc Br.bz r) = _
    rw [fsExt_base _ hr1 hr2, fsExtZ_base _ _ hr1 hr2]
    simp only [bo, bz, if_neg hu]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have eo : o r = Λ.o (r + β) := by
      have := hpo r
      rw [hm] at this
      rw [← this]
      show fsExt β r₀ Br.bo (r + β) = _
      rw [fsExt_base _ hr1 hr2]
      simp only [bo, if_neg hu]
    have ez : z r = Λ.pos (r + β) - Yc := by
      have := hpz r
      rw [hm] at this
      rw [eq_sub_iff_add_eq, ← this]
      show fsExtZ β r₀ Yc Br.bz (r + β) = _
      rw [fsExtZ_base _ _ hr1 hr2]
      simp only [bz, if_neg hu]
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o (r - σ), Λ.pos (r - σ) + T)
    rw [hΛo, hΛpos, eo, ez, e1, Λ.o_period, Λ.pos_period, hcS, hYc]
    congr 1
    abel

  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    rw [(hcorn r).1, (hcorn r).2]
    show fsExt β r₀ Br.bci r = _ ∧ fsExt β r₀ Br.bco r = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu, and_self]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    have ei : ci r = ci (r + β) := by have := hpi r; rw [hm] at this; exact this.symm
    have eo : co r = co (r + β) := by have := hpc r; rw [hm] at this; exact this.symm
    rw [(hcorn r).1, (hcorn r).2, ei, eo]
    show fsExt β r₀ Br.bci (r + β) = _ ∧ fsExt β r₀ Br.bco (r + β) = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu]
    rw [e1, Λ.idx_period]
    exact ⟨rfl, rfl⟩

 
theorem reach_shift
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    {g h : St.Gap} (hg : Λ.Right g)
    (hg1 : Br.u < St.gRow g) (hg2 : St.gRow g ≤ Br.v + det (τ.cls St.A) (St.Y - T))
    (hgh : Relation.ReflTransGen St.gArc g h)
    (hh1 : Br.u - det (τ.cls St.A) (St.Y - T) < St.gRow h) (hh2 : St.gRow h ≤ Br.v) :
    Λ.Right (St.gAdd h (-T)) := by
  obtain ⟨m, S₂, Λ₂, hS₂, htr₂, hsame, hshift, -, -⟩ :=
    Br.exists_curve hτ hcS hnS hB hAB hT hσ
  have hg₂ : Λ₂.Right g := by
    obtain ⟨k, hk⟩ := hg
    exact ⟨k, by rw [hsame _ hg1 hg2]; exact hk⟩
  have key : ∀ x, Relation.ReflTransGen St.gArc g x → Λ₂.Right x := by
    intro x hx
    induction hx with
    | refl => exact hg₂
    | tail _ hbc ih => exact Λ₂.right_closed hS₂ htr₂ (hcross m S₂) ih hbc
  obtain ⟨k, hk⟩ := key h hgh
  rw [hshift _ hh1 hh2] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd h (-T)) = St.gRow h - det (τ.cls St.A) T := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  have e : ∀ (x : St.Gap) (w : ℤ × ℤ) (j : ℕ),
      ((St.gNext ^ j) (St.gAdd x w)).1 = (((St.gNext ^ j) x).1.1, ((St.gNext ^ j) x).1.2 + w) := by
    intro x w j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [St.fsNext_pow_succ_val, St.fsNext_pow_succ_val, ih]
      refine Prod.ext rfl ?_
      show ((St.gNext ^ j) x).1.2 + w + τ.ω ((St.gNext ^ j) x).1.1 =
        ((St.gNext ^ j) x).1.2 + τ.ω ((St.gNext ^ j) x).1.1 + w
      abel
  apply Subtype.ext
  simp only [St.gAdd_val, e, add_neg_cancel_right, Prod.mk.eta]

end FsBarrier

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusFiveShortBarrier

section Source_TorusFiveShortJunction
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

 
lemma fsMem_sector_iff' (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ (M.σ ^ s) (S.inC i) = d ∧
      ∀ s', 1 ≤ s' → s' < s → (M.σ ^ s') (S.inC i) ≠ S.outC i := by
  rw [S.fsMem_sector_iff]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s, h1, h3, fun s' h1' h2' => S.sectorLen_min i (by omega) (by omega)⟩
  · rintro ⟨s, h1, h3, hmin⟩
    refine ⟨s, h1, ?_, h3⟩
    by_contra h
    push_neg at h
    exact hmin _ (S.sectorLen_pos i) h (S.pow_sectorLen i)

end VFCurve

lemma fs_sector_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} {i₁ : Fin (n₁ + 1)}
    {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂) (hout : S₁.outC i₁ = S₂.outC i₂) :
    S₁.sector i₁ = S₂.sector i₂ := by
  ext d
  rw [S₁.fsMem_sector_iff', S₂.fsMem_sector_iff', hin, hout]

lemma fs_mu_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} (h₁ : S₁.IsSimple)
    (h₂ : S₂.IsSimple) {i₁ : Fin (n₁ + 1)} {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂)
    (hout : S₁.outC i₁ = S₂.outC i₂) {d : D} (hd : M.vert d = S₁.vertex i₁) :
    S₁.fsMu d = S₂.fsMu d := by
  have hd' : M.vert d = S₂.vertex i₂ := by
    rw [hd]; show M.vert (S₁.inC i₁) = M.vert (S₂.inC i₂); rw [hin]
  rw [S₁.fsMu_of_vert h₁ hd, S₂.fsMu_of_vert h₂ hd', fs_sector_eq hin hout]

namespace TorusCoords.TightSetup

variable {τ : M.TorusCoords} {St : τ.TightSetup}

 

 
noncomputable def fsRowR (St : τ.TightSetup) (g : St.Gap) (m : ℕ) : List D :=
  (St.fsRowL g m).reverse.map M.α

lemma fsRowR_isVWalk (g : St.Gap) (m : ℕ) :
    M.IsVWalk (M.vert g.1.1) (St.fsRowR g m) (M.vert ((St.gNext ^ m) g).1.1) :=
  (St.fsRowL_isVWalk g m).reverse

lemma fsRowR_cls (g : St.Gap) (m : ℕ) :
    ((St.fsRowR g m).map τ.ω).sum = ((St.gNext ^ m) g).1.2 - g.1.2 := by
  unfold fsRowR
  rw [fsSum_rev_α _ τ.ω τ.ω_α, St.fsRowL_cls]
  abel

lemma fsRowR_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) (m : ℕ) :
    S.fsCr (St.fsRowR g m) = ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  unfold fsRowR
  rw [S.fsCr_reverse, St.fsRowL_cr, neg_neg]

 

namespace FsLift

variable {n : ℕ} {S : M.VFCurve n}

 
def shift (Λ : St.FsLift S) (w : ℤ × ℤ) : St.FsLift S where
  idx r := Λ.idx (r - det (τ.cls St.A) w)
  pos r := Λ.pos (r - det (τ.cls St.A) w) + w
  o r := Λ.o (r - det (τ.cls St.A) w)
  o_mem r := Λ.o_mem _
  o_vert r := Λ.o_vert _
  idx_succ r := by
    show Λ.idx (r + 1 - det (τ.cls St.A) w) = Λ.idx (r - det (τ.cls St.A) w) + 1
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.idx_succ]
  pos_succ r := by
    show Λ.pos (r + 1 - det (τ.cls St.A) w) + w =
      Λ.pos (r - det (τ.cls St.A) w) + w + τ.segDisp S (Λ.idx (r - det (τ.cls St.A) w))
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.pos_succ]
    abel
  row r := by
    show St.lev (Λ.o (r - det (τ.cls St.A) w)) (Λ.pos (r - det (τ.cls St.A) w) + w) = r
    rw [St.lev_shift, Λ.row]
    ring

lemma gNext_pow_gAdd (x : St.Gap) (w : ℤ × ℤ) (j : ℕ) :
    (St.gNext ^ j) (St.gAdd x w) = St.gAdd ((St.gNext ^ j) x) w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih, St.gNext_add]

lemma shift_sep (Λ : St.FsLift S) (w : ℤ × ℤ) (r : ℤ) :
    (Λ.shift w).sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) w)) w := rfl

lemma right_shift (Λ : St.FsLift S) (w : ℤ × ℤ) (x : St.Gap) :
    (Λ.shift w).Right x ↔ Λ.Right (St.gAdd x (-w)) := by
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow]
    conv_rhs => rw [← hm]
    rw [shift_sep, gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow] at hm
    rw [shift_sep, gNext_pow_gAdd, hm, St.gAdd_add, neg_add_cancel, St.gAdd_zero]

end FsLift

 

section Junction

variable {na nb nc : ℕ} {Sa : M.VFCurve na} {Sb : M.VFCurve nb} {Sc : M.VFCurve nc}

private lemma fs_pow_eq_ne {g : St.Gap} {a b : ℤ} (h : (St.gNext ^ a) g = (St.gNext ^ b) g)
    (hab : a ≠ b) : False := by
  have : (St.gNext ^ (a - b)) g = g := by
    rw [show a - b = -b + a by ring, zpow_add, Perm.mul_apply, h, ← Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  exact St.gNext_pow_ne g (a - b) (sub_ne_zero.2 hab) this

 

theorem FsLift.junction (Λa : St.FsLift Sa) (Λb : St.FsLift Sb) (Λc : St.FsLift Sc)
    (hSa : Sa.IsSimple) (hSb : Sb.IsSimple) (hSc : Sc.IsSimple)
    (hta : St.FsTransverse Sa) (htb : St.FsTransverse Sb) (htc : St.FsTransverse Sc)
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    (t : ℤ)
    (hac : Λa.sep t = Λc.sep t) (hac1 : Sa.inC (Λa.idx t) = Sc.inC (Λc.idx t))
    (hac2 : Sa.outC (Λa.idx t) = Sc.outC (Λc.idx t))
    (hbc : Λb.sep (t + 1) = Λc.sep (t + 1)) (hbc1 : Sb.inC (Λb.idx (t + 1)) = Sc.inC (Λc.idx (t + 1)))
    (hbc2 : Sb.outC (Λb.idx (t + 1)) = Sc.outC (Λc.idx (t + 1)))
    {g h : St.Gap} (hg : Λa.Right g) (hgr : St.gRow g = t + 1) (hhr : St.gRow h = t)
    (hgh : St.gArc g h) : Λb.Right h := by
  by_contra hcon
  
  have hha : Λa.Right h := Λa.right_closed hSa hta (hcross _ _) hg hgh
  
  have hgb : ¬ Λb.Right g := fun h' => hcon (Λb.right_closed hSb htb (hcross _ _) h' hgh)
  obtain ⟨m, hm⟩ := hg
  rw [hgr] at hm
  obtain ⟨m₂, hm₂⟩ := hha
  rw [hhr, hac] at hm₂
  
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · 
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    rw [hh, St.gRow_next] at hhr
    omega
  dsimp only at hsrc htgt hpos
  obtain ⟨hgA, h1⟩ := vIn_spec hsrc
  obtain ⟨hhA, h2⟩ := vOut_spec htgt
  have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
    rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
  
  obtain ⟨k', hk'⟩ := St.gSame_row (Λb.sep t) h (by rw [Λb.sep_row, hhr])
  have hk'neg : k' < 0 := by
    by_contra h0
    apply hcon
    refine ⟨k'.toNat, ?_⟩
    rw [hhr, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' by omega)]
    exact hk'
  set m' := (-k').toNat with hm'def
  have hm'1 : 1 ≤ m' := by omega
  have hm' : (St.gNext ^ m') h = Λb.sep t := by
    rw [← hk', ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k' by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
  
  obtain ⟨k₃, hk₃⟩ := St.gSame_row g (Λc.sep (t + 1)) (by rw [Λc.sep_row, hgr])
  have hk₃pos : 1 ≤ k₃ := by
    by_contra h0
    apply hgb
    refine ⟨(-k₃).toNat, ?_⟩
    rw [hgr, hbc, ← hk₃, ← Perm.mul_apply, ← zpow_natCast,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k₃ by omega), ← zpow_add, neg_add_cancel, zpow_zero,
      Perm.one_apply]
  set m₃ := k₃.toNat with hm₃def
  have hm₃ : (St.gNext ^ m₃) g = Λc.sep (t + 1) := by
    rw [← hk₃, hm₃def, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k₃ by omega)]
  have hm₃1 : 1 ≤ m₃ := by omega
  
  have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
  have hPc : ([g.1.1, e].map τ.ω).sum = h.1.2 - g.1.2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hz]
    abel
  have hgN : (St.gNext g).1.1 = M.rowNext St.A g.1.1 := rfl
  have hvgN : M.vert (St.gNext g).1.1 = M.vert e := by
    rw [hgN, St.hA.vert_rowNext hgA, h1]
  have hve : M.vert (M.α e) = M.vert h.1.1 := h2.symm
  have hcrP : ∀ {k : ℕ} (S : M.VFCurve k), S.fsCr [g.1.1, e] = S.fsCpt g.1.1 + S.fsCpt e := by
    intro k S
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  
  obtain ⟨La, hLa, hLac, hLacr⟩ := Λa.exists_link hSa (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lb, hLb, hLbc, hLbcr⟩ := Λb.exists_link hSb (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lc, hLc, hLcc, hLccr⟩ := Λc.exists_link hSc (r := t + 1) (r' := t) (by omega) (by omega)
  have hva : ∀ r, M.vert (Λa.sep r).1.1 = Sa.vertex (Λa.idx r) := fun r => Λa.o_vert r
  have hvb : ∀ r, M.vert (Λb.sep r).1.1 = Sb.vertex (Λb.idx r) := fun r => Λb.o_vert r
  have hvc : ∀ r, M.vert (Λc.sep r).1.1 = Sc.vertex (Λc.idx r) := fun r => Λc.o_vert r
  have hsep_pos : ∀ {k : ℕ} {S : M.VFCurve k} (Λ : St.FsLift S) (r : ℤ), (Λ.sep r).1.2 = Λ.pos r :=
    fun _ _ => rfl
  have hgNpos : (St.gNext g).1.2 = g.1.2 + τ.ω g.1.1 := rfl
  have hsum2 : ∀ (L₁ L₂ L₃ : List D), ((L₁ ++ L₂ ++ L₃).map τ.ω).sum =
      (L₁.map τ.ω).sum + (L₂.map τ.ω).sum + (L₃.map τ.ω).sum := by
    intro L₁ L₂ L₃; simp only [List.map_append, List.sum_append]
  have hcr3 : ∀ {k : ℕ} (S : M.VFCurve k) (L₁ L₂ L₃ : List D),
      S.fsCr (L₁ ++ L₂ ++ L₃) = S.fsCr L₁ + S.fsCr L₂ + S.fsCr L₃ := by
    intro k S L₁ L₂ L₃; simp only [VFCurve.fsCr_append]
  have hcr1 : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCr [d] = S.fsCpt d := by
    intro k S d; rw [VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  
  have compA : h = Λa.sep t → Sa.fsCpt g.1.1 + Sa.fsCpt e =
      -∑ j ∈ Finset.range m, Sa.fsCpt ((St.gNext ^ j) (Λa.sep (t + 1))).1.1 := by
    intro hht
    have hw := St.fsRowL_isVWalk (Λa.sep (t + 1)) m
    rw [hm, hva] at hw
    have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λa.sep (t + 1)) m ++ La) (M.vert h.1.1) := by
      have := hw.append hLa
      rw [hht, hva]; exact this
    have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowL (Λa.sep (t + 1)) m ++ La).map τ.ω).sum := by
      rw [hPc, List.map_append, List.sum_append, St.fsRowL_cls, hm, hLac, hht, hsep_pos,
        hsep_pos]
      abel
    have := Sa.fsCr_eq_of_walks τ (hcross _ Sa) hP hw2 hcl
    rw [hcrP, VFCurve.fsCr_append, St.fsRowL_cr, hLacr, add_zero] at this
    exact this
  have hce : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCpt d = S.fsMu d - S.fsMu (M.α d) :=
    fun _ _ => rfl
  rcases (show m₃ = 1 ∨ 2 ≤ m₃ by omega) with h3 | h3
  · 
    have hgN1 : St.gNext g = Λc.sep (t + 1) := by rw [← hm₃, h3, pow_one]
    have hpb : Λb.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, hbc, ← hgN1]; rfl
    have hpc : Λc.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, ← hgN1]; rfl
    have hve2 : M.vert e = Sb.vertex (Λb.idx (t + 1)) := by
      rw [← hvgN, hgN1, ← hbc, hvb]
    
    have hw1 : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sb.vertex (Λb.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve2]⟩
    have hwb := St.fsRowL_isVWalk h m'
    rw [hm', hvb] at hwb
    have hPb : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lb ++ St.fsRowL h m') (M.vert h.1.1) :=
      (hw1.append hLb).append hwb
    have hclb : ([g.1.1, e].map τ.ω).sum = (([g.1.1] ++ Lb ++ St.fsRowL h m').map τ.ω).sum := by
      rw [hPc, hsum2, hLbc, St.fsRowL_cls, hm', hsep_pos, hpb]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have eb := Sb.fsCr_eq_of_walks τ (hcross _ Sb) hP hPb hclb
    rw [hcrP, hcr3, hcr1, hLbcr, St.fsRowL_cr] at eb
    have hb1 := htb.cpt_le_sum h hm'1
    have hb2 := htb.mu_le hhA hve
    have hb3 := htb.cpt_eq hhA
    have hb4 := Sb.fsMu_nonneg e
    have hb5 := hce Sb e
    have hmub : Sb.fsMu e = 0 := by linarith
    have hmuc : Sc.fsMu e = 0 := by
      rw [← fs_mu_eq hSb hSc hbc1 hbc2 hve2]; exact hmub
    
    have hve3 : M.vert e = Sc.vertex (Λc.idx (t + 1)) := by rw [← hvgN, hgN1, hvc]
    have hw1c : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sc.vertex (Λc.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve3]⟩
    have hwc := fsRowR_isVWalk (Λc.sep t) m₂
    rw [hm₂, hvc] at hwc
    have hPc' : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂)
        (M.vert h.1.1) := (hw1c.append hLc).append hwc
    have hclc : ([g.1.1, e].map τ.ω).sum =
        (([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂).map τ.ω).sum := by
      rw [hPc, hsum2, hLcc, fsRowR_cls, hm₂, hsep_pos, hpc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hPc' hclc
    rw [hcrP, hcr3, hcr1, hLccr, fsRowR_cr] at ec
    have hc1 := htc.sum_cpt_nonneg (Λc.sep t) m₂
    have hc2 := Sc.fsMu_nonneg (M.α e)
    have hc5 := hce Sc e
    have hmuαc : Sc.fsMu (M.α e) = 0 := by linarith
    have hm₂0 : m₂ = 0 := by
      by_contra h0
      have h6 := htc.cpt_le_sum (Λc.sep t) (m := m₂) (by omega)
      have h7 := htc.one_le_cpt (Λc.o_mem t) (Λc.o_vert t)
      have h8 : Sc.fsCpt (Λc.sep t).1.1 = Sc.fsCpt (Λc.o t) := rfl
      linarith
    have hht : h = Λc.sep t := by rw [← hm₂, hm₂0, pow_zero, Perm.one_apply]
    
    have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
    have hmuαa : Sa.fsMu (M.α e) = 0 := by
      rw [fs_mu_eq hSa hSc hac1 hac2 hvα]; exact hmuαc
    have ea := compA (hht.trans hac.symm)
    have ha1 := hta.cpt_nonneg hgA
    have ha2 := Sa.fsMu_nonneg e
    have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
    have ha4 := hce Sa e
    have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
    have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
      have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
      rw [h0] at ea
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
      linarith
    · have := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
      linarith
  · rcases Nat.eq_zero_or_pos m₂ with h20 | h20
    · 
      have hht : h = Λc.sep t := by rw [← hm₂, h20, pow_zero, Perm.one_apply]
      have ea := compA (hht.trans hac.symm)
      have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
      have hmuα : Sa.fsMu (M.α e) = Sc.fsMu (M.α e) := fs_mu_eq hSa hSc hac1 hac2 hvα
      have ha2 := Sa.fsMu_nonneg e
      have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
      have ha4 := hce Sa e
      have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
      have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
      have ha7 := hta.cpt_nonneg hgA
      have hge : 1 ≤ Sa.fsMu (M.α e) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
          have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
          rw [h0] at ea
          simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
          linarith
        · have h4 := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
          linarith
      
      have hw := fsRowR_isVWalk g m₃
      rw [hm₃, hvc] at hw
      have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowR g m₃ ++ Lc) (M.vert h.1.1) := by
        have := hw.append hLc
        rw [hht, hvc]; exact this
      have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowR g m₃ ++ Lc).map τ.ω).sum := by
        rw [hPc, List.map_append, List.sum_append, fsRowR_cls, hm₃, hLcc, hht, hsep_pos,
          hsep_pos]
        abel
      have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hw2 hcl
      rw [hcrP, VFCurve.fsCr_append, fsRowR_cr, hLccr, add_zero] at ec
      
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range m₃ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      have h01 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j => Sc.fsCpt ((St.gNext ^ j) g).1.1)
        (fun j _ _ => htc.cpt_nonneg ((St.gNext ^ j) g).2)
      rw [Finset.sum_pair (by norm_num)] at h01
      simp only [pow_zero, Perm.one_apply, pow_one] at h01
      have hc3 := htc.cpt_eq (St.gNext g).2
      have hc4 := htc.mu_le (St.gNext g).2 (d := e) hvgN.symm
      have hc5 := hce Sc e
      linarith
    · 
      have hsymrow : St.gRow (St.gNext.symm h) = St.gRow h := by
        have := St.gRow_next (St.gNext.symm h)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hRs : Λc.Right (St.gNext.symm h) := by
        refine ⟨m₂ - 1, ?_⟩
        rw [hsymrow, hhr]
        apply St.gNext.injective
        rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h20, hm₂]
      have hsrc' : M.vIn St.A (M.vert (M.α e)) = Sum.inl (M.rowPrev St.A h.1.1) := by
        rw [hve, St.hA.vIn_vert hhA]
      have harc' : St.gArc (St.gNext.symm h) (St.gNext g) := by
        refine ⟨⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩,
          Or.inr ⟨M.α e, rfl⟩, hsrc', ?_, ?_⟩
        · show M.vOut St.A (M.head (M.α e)) = Sum.inl (M.rowNext St.A g.1.1)
          have e1 : M.head (M.α e) = M.vert (M.rowNext St.A g.1.1) := by
            rw [St.hA.vert_rowNext hgA, h1]; simp [head]
          rw [e1, St.hA.vOut_vert (St.hA.rowNext_mem hgA)]
        · show g.1.2 + τ.ω g.1.1 = (h.1.2 - τ.ω (M.rowPrev St.A h.1.1)) +
            M.arcCls τ.ω ⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩
          simp only [arcCls, hsrc', nodeVolt, labVolt, τ.ω_α]
          rw [hz]
          abel
      obtain ⟨m₄, hm₄⟩ := Λc.right_closed hSc htc (hcross _ _) hRs harc'
      rw [St.gRow_next, hgr, ← zpow_natCast] at hm₄
      have e2 : (St.gNext ^ ((1 : ℤ) - m₃)) (Λc.sep (t + 1)) = St.gNext g := by
        rw [← hm₃, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
      exact fs_pow_eq_ne (hm₄.trans e2.symm) (by omega)

end Junction

end TorusCoords.TightSetup

end GNW.CMap
end Source_TorusFiveShortJunction
