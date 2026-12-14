import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CoarseEndpointBridges
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseAnalyticPremise
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDpAll
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge#L366-L611 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators ArithmeticFunction.Omega

private def coarseSharedMaxBin : Nat → Nat
  | 2 => 3212
  | 4 => 3208
  | 8 => 3208
  | 16 => 3208
  | 32 => 1808
  | _ => 0

private theorem coarseSharedGrids_maxBin_eq :
    ∀ gr ∈ coarseSharedGrids.grids, coarseSharedMaxBin gr.step = gr.maxBin := by
  intro gr hgr
  simp only [coarseSharedGrids, List.mem_cons, List.not_mem_nil, or_false] at hgr
  rcases hgr with rfl | rfl | rfl | rfl | rfl <;> rfl

private def checkCoarseCellExtra (c : CoarseCellCertDP) : Bool :=
  Nat.ble c.b 57600 &&
  Nat.ble 300 (c.zBin * c.step) &&
  Nat.ble (3 * c.b) (5 * coarseSharedMaxBin c.step * c.step) &&
  Nat.ble (3 * c.b) (5 * coarseSharedMaxBin c.dpStep * c.dpStep)

private theorem checkCoarseCellExtra_spec {c : CoarseCellCertDP}
    (hex : checkCoarseCellExtra c = true) :
    c.b ≤ 57600 ∧
    300 ≤ c.zBin * c.step ∧
    (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
      3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  unfold checkCoarseCellExtra at hex
  simp only [Bool.and_eq_true, Nat.ble_eq] at hex
  refine ⟨hex.1.1.1, hex.1.1.2, fun gr hgr hstep => ?_⟩
  have hmb := coarseSharedGrids_maxBin_eq gr hgr
  rw [← hmb]
  rcases hstep with hs | hs <;> rw [hs]
  · exact hex.1.2
  · exact hex.2

private theorem cc0_extra : coarseChunk_00.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc1_extra : coarseChunk_01.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc2_extra : coarseChunk_02.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc3_extra : coarseChunk_03.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc4_extra : coarseChunk_04.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc5_extra : coarseChunk_05.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc6_extra : coarseChunk_06.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem cc7_extra : coarseChunk_07.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem coarse3684To57600Chunks_extra :
    ∀ ch ∈ coarse3684To57600Chunks, ∀ c ∈ ch.cells,
      c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
        3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  intro ch hch c hc
  have hch_all : ch.cells.all checkCoarseCellExtra = true := by
    simp only [coarse3684To57600Chunks, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cc0_extra
    · exact cc1_extra
    · exact cc2_extra
    · exact cc3_extra
    · exact cc4_extra
    · exact cc5_extra
    · exact cc6_extra
    · exact cc7_extra
  exact checkCoarseCellExtra_spec (List.all_eq_true.mp hch_all c hc)

theorem coarse_cell_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP}
    (hRight : c.b ≤ 57600)
    (hZ300 : 300 ≤ c.zBin * c.step)
    (hGridMax : ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hok : checkCoarseCellDP gs trajs envTab c = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  obtain ⟨ha3684, _, _, _, hzy3, _, _, hnet_gt, g, gDp, traj, ordLo, swHi, hg, hgDp, htr, hcap, hord, hsw, hnet_eq⟩ :=
    checkCoarseCellDP_unpack hok
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by
      have : 0 < c.a := lt_of_lt_of_le (by decide : 0 < 3684) ha3684
      exact_mod_cast this
    linarith
  rcases hLin hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj ordLo swHi N
      hok hRight hZ300 hGridMax hg hgDp htr hcap hzy3 hEven hlo hhi hord hsw with
    ⟨volNorm, hvol, hscore⟩
  have hS := SCALE_real_pos
  have hmargin_pos : 0 < ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) := by
    rw [← sub_div]
    have hsub_cast : (ordLo : ℝ) - (swHi : ℝ) = (c.netMarginLo : ℝ) := by
      rw [hnet_eq]; push_cast; rfl
    rw [hsub_cast]
    have hpos : (0 : ℝ) < (c.netMarginLo : ℝ) := by exact_mod_cast hnet_gt
    exact div_pos hpos hS
  exact exists_chen_rep_of_linearGoodChenScore_pos hN_pos hvol (lt_of_lt_of_le hmargin_pos hscore)

private theorem coarse_loop_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {right : Nat} (prev : CoarseCellCertDP) (rest : List CoarseCellCertDP)
    (hextra : ∀ c ∈ prev :: rest, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseListDP.loop gs trajs envTab right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hcell, hbr⟩
    subst hbr
    obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
    exact coarse_cell_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hcell, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.b : ℝ)
    · obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
      exact coarse_cell_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.a : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun c hc => hextra c (List.mem_cons_of_mem prev hc)) htail hnxt_lo

theorem coarse_cover_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {ch : CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs ch.envTab ch.envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hchunk : checkCoarseChunkDP gs trajs ch = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (ch.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (ch.right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  unfold checkCoarseChunkDP at hchunk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchunk
  rcases hchunk with ⟨⟨hEnvSz, hEnvs⟩, hvalid⟩
  cases hcells : ch.cells with
  | nil => simp [hcells, checkCoarseListDP] at hvalid
  | cons c₀ rest =>
    rw [hcells] at hvalid hextra
    simp only [checkCoarseListDP, Bool.and_eq_true, beq_iff_eq] at hvalid
    rcases hvalid with ⟨hal, hloop⟩
    rw [← hal] at hlo
    exact coarse_loop_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs c₀ rest hextra hloop hEven hlo hhi

private theorem coarse_chunk_loop_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    {right : Nat} (prev : CoarseChunkBundleDP) (rest : List CoarseChunkBundleDP)
    (hextra : ∀ ch ∈ prev :: rest, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseChunkCoverDP.loop gs trajs right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hb, hbr⟩
    subst hbr
    exact coarse_cover_sound hGRH (hLin prev.envTab prev.envs) hGrids hTrajs
      (hextra prev (List.mem_cons_self ..)) hb hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hb, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.right : ℝ)
    · exact coarse_cover_sound hGRH (hLin prev.envTab prev.envs) hGrids hTrajs
        (hextra prev (List.mem_cons_self ..)) hb hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.left : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun ch hch => hextra ch (List.mem_cons_of_mem prev hch)) htail hnxt_lo

theorem coarse_chunk_cover_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {left right : Nat} {chunks : List CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ ch ∈ chunks, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hcover : checkCoarseChunkCoverDP gs trajs left right chunks = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  cases chunks with
  | nil => simp [checkCoarseChunkCoverDP] at hcover
  | cons ch₀ rest =>
    simp only [checkCoarseChunkCoverDP, Bool.and_eq_true, beq_iff_eq] at hcover
    rcases hcover with ⟨hal, hloop⟩
    subst hal
    exact coarse_chunk_loop_sound hGRH hLin hGrids hTrajs ch₀ rest hextra hloop hEven hlo hhi

theorem coarse_3684_to_57600_chen_representation
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise coarseSharedGrids coarseDpTrajs envTab envs)
    {N : ℕ} (hEven : Even N)
    (hlo : (3684 : ℝ) ≤ Real.log (N : ℝ)) (hhi : N ≤ 10 ^ 25000) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  coarse_chunk_cover_sound hGRH hLin coarse_shared_grids_valid coarseDpTrajs_valid
    coarse3684To57600Chunks_extra coarse_3684_to_57600_cover_valid hEven hlo
    (log_le_57600_of_le_1e25000 hhi)

theorem coarse_1e1600_to_1e25000_of_analytic
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise coarseSharedGrids coarseDpTrajs envTab envs)
    {N : ℕ} (hlo : 10 ^ 1600 ≤ N) (hhi : N ≤ 10 ^ 25000) (hEven : Even N) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  coarse_3684_to_57600_chen_representation hGRH hLin hEven (log_ge_3684_of_ge_1e1600 hlo) hhi

theorem coarse_1e1600_to_1e25000_pure_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 10 ^ 1600 ≤ N → N ≤ 10 ^ 25000 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  fun _ hlo hhi hEven =>
    coarse_1e1600_to_1e25000_of_analytic hGRH
      (fun envTab envs => coarseLinearAnalyticPremise_of_grh coarseSharedGrids coarseDpTrajs envTab envs)
      hlo hhi hEven

end BuchstabSwitchingK2.FiniteSlabs
