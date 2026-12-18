import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
import Conjectures.BenGreen.U4Transfer.U4Transfer
import Conjectures.BenGreen.U4Transfer.U4IntegrationBridge
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
import Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
import Conjectures.BenGreen.U4Transfer.TripleExactBridge

/-!
# Root Assembly for `Conjectures.BenGreen.U4Transfer`

Derives `InterCoverAndSchedule.SingleCoverHyp p` directly from `SubspaceSelect.DilationPFRHyp p`
(implementing U03-U04 via `SubspaceSelect.cond_on_sum_dilation_invariant`,
`SubspaceSelect.entropic_bsg_subspace`, `SubspaceSelect.subspace_cover_base_case`, and
`SubspaceSelect.subspace_cover_of_step`), then wires all completed bridges
(`U4IntegrationBridge`, `Steps1to3Bridge`, `TripleExactBridge`, `U4Steps1to4Bridge`) into the
exact `Conjectures.BenGreen.U4Transfer` statement.

Sole remaining hypothesis:
  `(hPFR : ∀ (p : ℕ) [Fact p.Prime], DilationPFRHyp p)`
matching `DilationPFR.dilation_invariant_pfr`.
-/

open scoped BigOperators
open Finset Classical PFRLogM

namespace Conjectures.BenGreen.U4TransferRoot

noncomputable section

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
open Conjectures.BenGreen.U4Transfer.U4IntegrationBridge
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.TripleExactBridge

/-! ## Helper: Coset Entropy Decomposition and Ruzsa Distance Bounds -/

private lemma uniformSubspace_p_sub_eq {p : ℕ} [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (W : Submodule (ZMod p) G) (x y : G) :
    (uniformSubspace W).p (x - y) = if W.mkQ x = W.mkQ y then (Fintype.card W : ℝ)⁻¹ else 0 := by
  have hmem : x - y ∈ W ↔ W.mkQ x = W.mkQ y := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hcard : (Finset.univ.filter (fun w : G => w ∈ W)).card = Fintype.card W := by
    simpa [Fintype.card_subtype] using (rfl :
      (Finset.univ.filter (fun w : G => w ∈ W)).card =
      (Finset.univ.filter (fun w : G => w ∈ W)).card)
  simp only [uniformSubspace, Dist.uniform_p, Finset.mem_filter, Finset.mem_univ, true_and, hmem,
    hcard, one_div]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma H_sub_uniformSubspace_eq {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (X : PFRLogM.Dist G) (W : Submodule (ZMod p) G) :
    H ((X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)) =
      Real.logb 2 (Fintype.card W : ℝ) + H (X.map W.mkQ) := by
  set S : PFRLogM.Dist G := (X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)
  have hS_p : ∀ y : G, S.p y = (X.map W.mkQ).p (W.mkQ y) * (Fintype.card W : ℝ)⁻¹ := by
    intro y
    simp only [S, Dist.map_p, Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ x : G, ∑ w : G,
        (if x - w = y then (X.prod (uniformSubspace W)).p (x, w) else 0) =
        X.p x * (uniformSubspace W).p (x - y) := by
      intro x
      rw [Finset.sum_eq_single (x - y)]
      · simp [Dist.prod_p]
      · intro w _ hne
        rw [if_neg]
        intro h; exact hne (eq_sub_of_add_eq (by rw [← h]; abel))
      · intro hm; exact absurd (Finset.mem_univ (x - y)) hm
    simp_rw [hinner, uniformSubspace_p_sub_eq, mul_ite, mul_zero, ← Finset.sum_filter]
    rw [← Finset.sum_mul]
  have hS_q : ∀ y : G, (S.map W.mkQ).p (W.mkQ y) = (X.map W.mkQ).p (W.mkQ y) := by
    intro y
    simp only [Dist.map_p, Finset.sum_filter]
    have hfiber : (Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y)).card = Fintype.card W := by
      have heq : (Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y)).card =
          (Finset.univ.filter (fun w : G => w ∈ W)).card := by
        refine Finset.card_bij (fun z _ => z - y) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hz, sub_self]
        · intro z1 _ z2 _ h; exact sub_left_injective h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨w + y, ?_, by abel⟩
          rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw, zero_add]
      simpa [Fintype.card_subtype] using heq
    rw [← Finset.sum_filter]
    have hconst : ∀ z ∈ Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y),
        S.p z = (X.map W.mkQ).p (W.mkQ y) * (Fintype.card W : ℝ)⁻¹ := by
      intro z hz
      rw [hS_p, (Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber]
    have hWpos : (Fintype.card W : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := W)).ne'
    field_simp [hWpos]
    simp only [Dist.map_p, Finset.sum_filter]
  have hS_map_eq : S.map W.mkQ = X.map W.mkQ := by
    apply PFRLogM.Dist.ext; intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective W q
    exact hS_q y
  -- Direct entropy sum expansion
  rw [H_eq_sum_negMulLog, H_eq_sum_negMulLog, Finset.sum_div, Finset.sum_div]
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have hsum_part : ∑ y : G, Real.negMulLog (S.p y) / Real.log 2 =
      ∑ q : G ⧸ W, ∑ y ∈ Finset.univ.filter (fun y : G => W.mkQ y = q),
        Real.negMulLog (S.p y) / Real.log 2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ (W.mkQ y)) _
  rw [hsum_part]
  have hq_term : ∀ q : G ⧸ W,
      ∑ y ∈ Finset.univ.filter (fun y : G => W.mkQ y = q),
        Real.negMulLog (S.p y) / Real.log 2 =
      (X.map W.mkQ).p q * Real.logb 2 (Fintype.card W : ℝ) +
        Real.negMulLog ((X.map W.mkQ).p q) / Real.log 2 := by
    intro q
    obtain ⟨y0, rfl⟩ := Submodule.mkQ_surjective W q
    have hfiber : (Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y0)).card = Fintype.card W := by
      have heq : (Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y0)).card =
          (Finset.univ.filter (fun w : G => w ∈ W)).card := by
        refine Finset.card_bij (fun z _ => z - y0) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hz, sub_self]
        · intro z1 _ z2 _ h; exact sub_left_injective h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨w + y0, ?_, by abel⟩
          rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw, zero_add]
      simpa [Fintype.card_subtype] using heq
    have hconst : ∀ z ∈ Finset.univ.filter (fun z : G => W.mkQ z = W.mkQ y0),
        Real.negMulLog (S.p z) / Real.log 2 =
        Real.negMulLog ((X.map W.mkQ).p (W.mkQ y0) * (Fintype.card W : ℝ)⁻¹) / Real.log 2 := by
      intro z hz; rw [hS_p, (Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber]
    set t : ℝ := (X.map W.mkQ).p (W.mkQ y0)
    by_cases ht : t = 0
    · simp [ht, Real.negMulLog_zero]
    · have htpos : 0 < t := lt_of_le_of_ne ((X.map W.mkQ).nonneg _) (Ne.symm ht)
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      simp only [Real.negMulLog, Real.logb]
      rw [Real.log_mul htpos.ne' (inv_pos.mpr hWpos).ne', Real.log_inv]
      field_simp [hlog2_ne, hWpos.ne']
      ring
  simp_rw [hq_term, Finset.sum_add_distrib, ← Finset.sum_mul, (X.map W.mkQ).sum_eq_one, one_mul]

private lemma Hp_sub_uniformSubspace_eq {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (X : PFRLogM.Dist G) (W : Submodule (ZMod p) G) :
    Hp p ((X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)) =
      (Module.finrank (ZMod p) W : ℝ) + Hp p (X.map W.mkQ) := by
  unfold Hp
  rw [H_sub_uniformSubspace_eq hp X W, add_div]
  congr 1
  have hcard : (Fintype.card W : ℝ) = (p : ℝ) ^ Module.finrank (ZMod p) W := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := W)
    rw [ZMod.card] at h
    exact_mod_cast h
  rw [hcard, logb2_pow, mul_div_cancel_right₀ _ (log2_p_pos hp).ne']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Hp_sub_uniformSubspace_ge_left {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (X : PFRLogM.Dist G) (W : Submodule (ZMod p) G) :
    Hp p X ≤ Hp p ((X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)) := by
  set μ : PFRLogM.Dist (G × G) := (X.prod (uniformSubspace W)).map (fun xy => (xy.1 - xy.2, xy.2))
  have hfst : μ.fst = (X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2) := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hsnd : μ.snd = uniformSubspace W := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact (Dist.map_snd_eq_snd _).trans (Dist.prod_snd _ _)
  have hdet : H_cond μ = H X := by
    have h := H_chain_rule μ
    rw [hsnd] at h
    have heq_joint : H μ = H (X.prod (uniformSubspace W)) := by
      let e : G × G ≃ G × G :=
        ⟨fun xy => (xy.1 - xy.2, xy.2), fun xy => (xy.1 + xy.2, xy.2),
          fun ⟨a, b⟩ => by ext <;> simp, fun ⟨a, b⟩ => by ext <;> simp⟩
      exact H_map_equiv (X.prod (uniformSubspace W)) e
    rw [heq_joint, H_prod] at h
    linarith
  have hle : H_cond μ ≤ H μ.fst := H_cond_le μ
  rw [hdet, hfst] at hle
  exact div_le_div_of_nonneg_right hle (log2_p_pos hp).le

private lemma ruzsaDistP_uniformSubspace_bounds {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (X : PFRLogM.Dist G) (W : Submodule (ZMod p) G) :
    Hp p (X.map W.mkQ) ≤ 2 * ruzsaDistP p X (uniformSubspace W) ∧
    (Module.finrank (ZMod p) W : ℝ) ≤ Hp p X + 2 * ruzsaDistP p X (uniformSubspace W) := by
  have heq := Hp_sub_uniformSubspace_eq hp X W
  have hge_X := Hp_sub_uniformSubspace_ge_left hp X W
  have hge_W : (Module.finrank (ZMod p) W : ℝ) ≤
      Hp p ((X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)) := by
    have hnn : 0 ≤ Hp p (X.map W.mkQ) := div_nonneg (H_nonneg _) (log2_p_pos hp).le
    linarith
  have hd : ruzsaDistP p X (uniformSubspace W) =
      Hp p ((X.prod (uniformSubspace W)).map (fun xy => xy.1 - xy.2)) -
        (Hp p X + (Module.finrank (ZMod p) W : ℝ)) / 2 := by
    unfold ruzsaDistP
    rw [Hp_uniformSubspace hp W]
  constructor <;> linarith

/-! ## Derivation of `SingleCoverHyp p` from `DilationPFRHyp p` (U03-U04) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma sample_law {p : ℕ} [Fact p.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    subspaceSample ν = Dist.mix ν uniformSubspace := by
  have h := congrArg (fun d : PFRLogM.Dist (G × G) => d.map Prod.fst)
    (show (subspacePairJoint ν).map Prod.snd =
       Dist.mix ν (fun V => (uniformSubspace V).prod (uniformSubspace V)) by
       rw [Dist.map_snd_eq_snd, subspacePairJoint, Dist.swap_snd, Dist.jointOfCond_fst])
  rw [Dist.map_comp, Dist.mix_map] at h
  simp only [Dist.map_fst_eq_fst, Dist.prod_fst] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Converts `DilationPFRHyp p` (matching `DilationPFR.dilation_invariant_pfr`) directly into
    `InterCoverAndSchedule.SingleCoverHyp p` (Eq. 7). -/
theorem single_cover_of_dilation_pfr {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hPFR : DilationPFRHyp p) : SingleCoverHyp p := by
  intro G _ _ _ ν
  refine subspace_cover_of_step hp (subspace_cover_base_case hp) ?_ ν
  intro G' _ _ _ ν0 hH_gt
  have hp2 : 2 ≤ p := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog2p_pos : 0 < Real.logb 2 (p : ℝ) := log2_p_pos hp2
  let μ := (subspacePairJoint ν0).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))
  let pairXY := (subspacePairJoint ν0).map (fun vxy => (vxy.2.1, vxy.2.2))
  have hpair_eq : pairXY = μ := (subspace_sum_pair_eq ν0).symm
  have hmix : μ = Dist.mix ν0 (fun V => (uniformSubspace V).prod (uniformSubspace V)) := by
    rw [← hpair_eq]
    change (subspacePairJoint ν0).map Prod.snd = _
    rw [Dist.map_snd_eq_snd, subspacePairJoint, Dist.swap_snd, Dist.jointOfCond_fst]
  have hfst : μ.fst = subspaceSample ν0 := by
    rw [← Dist.map_fst_eq_fst, hmix, Dist.mix_map, sample_law]
    simp only [Dist.map_fst_eq_fst, Dist.prod_fst]
  have hsnd : μ.snd = subspaceSample ν0 := by
    rw [← Dist.map_snd_eq_snd, hmix, Dist.mix_map, sample_law]
    simp only [Dist.map_snd_eq_snd, Dist.prod_snd]
  have hH_fst := congrArg (Hp p) hfst
  have hH_snd := congrArg (Hp p) hsnd
  set H0 : ℝ := Hp p (subspaceSample ν0)
  set I0 : ℝ := Ip_mut p pairXY
  have hI_nonneg : 0 ≤ I0 := div_nonneg (I_mut_nonneg pairXY) hlog2p_pos.le
  have hHcond_eq : Hp_cond p μ = H0 - I0 := by
    unfold Hp_cond I0 Ip_mut
    rw [hpair_eq]
    have hch := H_chain_rule μ
    have hI : I_mut μ = H μ.fst + H μ.snd - H μ := rfl
    rw [← hH_fst]
    unfold Hp
    have : H_cond μ = H μ.fst - I_mut μ := by linarith
    rw [this, sub_div]
  -- Choose Wz for each positive-mass z using hPFR
  have hW_exists : ∀ z : G', 0 < μ.snd.p z →
      ∃ Wz : Submodule (ZMod p) G',
        Hp p ((μ.condFst z).map Wz.mkQ) ≤ 2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z) ∧
        (Module.finrank (ZMod p) Wz : ℝ) ≤
          Hp p (μ.condFst z) + 2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z) := by
    intro z hz
    have hinv := cond_on_sum_dilation_invariant ν0 z hz
    obtain ⟨Wz, hWz⟩ := hPFR G' (μ.condFst z) hinv
    obtain ⟨hb1, hb2⟩ := ruzsaDistP_uniformSubspace_bounds hp2 (μ.condFst z) Wz
    exact ⟨Wz, by linarith, by linarith⟩
  let Wf : G' → Submodule (ZMod p) G' := fun z =>
    if hz : 0 < μ.snd.p z then Classical.choose (hW_exists z hz) else ⊥
  have hWf_spec : ∀ z : G', 0 < μ.snd.p z →
      Hp p ((μ.condFst z).map (Wf z).mkQ) ≤ 2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z) ∧
      (Module.finrank (ZMod p) (Wf z) : ℝ) ≤
        Hp p (μ.condFst z) + 2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z) := by
    intro z hz
    rw [show Wf z = Classical.choose (hW_exists z hz) from dif_pos hz]
    exact Classical.choose_spec (hW_exists z hz)
  have hbsg := entropic_bsg_subspace hp2 ν0
  have hB0_nn : 0 ≤ B0 := by unfold B0; positivity
  -- Expected quotient entropy and expected dimension
  set EF : ℝ := ∑ z : G', μ.snd.p z * Hp p ((μ.condFst z).map (Wf z).mkQ)
  set ED : ℝ := ∑ z : G', μ.snd.p z * (Module.finrank (ZMod p) (Wf z) : ℝ)
  have hEH_cond : ∑ z : G', μ.snd.p z * Hp p (μ.condFst z) = Hp_cond p μ := by
    unfold Hp Hp_cond H_cond
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  have hEF_le_6B0 : EF ≤ 6 * B0 * I0 := by
    calc EF
        ≤ ∑ z : G', μ.snd.p z * (2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z)) := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          by_cases hz : 0 < μ.snd.p z
          · exact mul_le_mul_of_nonneg_left (hWf_spec z hz).1 hz.le
          · have h0 : μ.snd.p z = 0 := le_antisymm (not_lt.mp hz) (μ.snd.nonneg z)
            simp [h0]
      _ = 2 * B0 * (∑ z : G', μ.snd.p z * ruzsaDistP p (μ.condFst z) (μ.condFst z)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
      _ ≤ 2 * B0 * (3 * I0) := mul_le_mul_of_nonneg_left hbsg (by positivity)
      _ = 6 * B0 * I0 := by ring
  have hEF_le_HI : EF ≤ H0 - I0 := by
    rw [← hHcond_eq, ← hEH_cond]
    refine Finset.sum_le_sum (fun z _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (H_map_le (μ.condFst z) (Wf z).mkQ) hlog2p_pos.le)
      (μ.snd.nonneg z)
  have hEF_le_blend : EF ≤ (1 - 1 / (1 + 6 * B0)) * H0 := by
    have hd_pos : 0 < 1 + 6 * B0 := by linarith
    have h1 : 1 * EF ≤ 1 * (6 * B0 * I0) := by linarith
    have h2 : (6 * B0) * EF ≤ (6 * B0) * (H0 - I0) := mul_le_mul_of_nonneg_left hEF_le_HI (by linarith)
    have hsum : (1 + 6 * B0) * EF ≤ 6 * B0 * H0 := by linarith
    have heq : (1 - 1 / (1 + 6 * B0)) * H0 = 6 * B0 * H0 / (1 + 6 * B0) := by
      field_simp [hd_pos.ne']; ring
    rw [heq, le_div_iff₀ hd_pos]
    linarith
  have hED_le : ED ≤ (1 + 6 * B0) * H0 := by
    calc ED
        ≤ ∑ z : G', μ.snd.p z * (Hp p (μ.condFst z) +
            2 * B0 * ruzsaDistP p (μ.condFst z) (μ.condFst z)) := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          by_cases hz : 0 < μ.snd.p z
          · exact mul_le_mul_of_nonneg_left (hWf_spec z hz).2 hz.le
          · have h0 : μ.snd.p z = 0 := le_antisymm (not_lt.mp hz) (μ.snd.nonneg z)
            simp [h0]
      _ = Hp_cond p μ + 2 * B0 * (∑ z : G', μ.snd.p z * ruzsaDistP p (μ.condFst z) (μ.condFst z)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, hEH_cond, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun z _ => by ring)
      _ ≤ (H0 - I0) + 6 * B0 * I0 := by linarith [hHcond_eq, mul_le_mul_of_nonneg_left hbsg (by positivity : 0 ≤ 2 * B0)]
      _ ≤ (1 + 6 * B0) * H0 := by
          have hI_le_H0 : I0 ≤ H0 := by
            have hnn : 0 ≤ Hp_cond p μ := div_nonneg (H_cond_nonneg μ) hlog2p_pos.le
            linarith [hHcond_eq]
          nlinarith
  have hEneglog : ∑ z : G', μ.snd.p z * (-logp p (μ.snd.p z)) = H0 := by
    rw [← hH_snd]
    unfold Hp H
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    unfold logp Real.logb
    by_cases hz : μ.snd.p z = 0
    · simp [hz]
    · field_simp [hlogp_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  -- Expectation of objective ≤ (1 - C0⁻¹) * H0
  have hC0_pos : 0 < C0 := by unfold C0; positivity
  have hlam_ineq : C0⁻¹ * (3 + 6 * B0) ≤ 1 / (1 + 6 * B0) := by
    unfold C0
    have hd1 : 0 < 1 + 6 * B0 := by linarith
    have hd2 : 0 < 2 * (2 + 6 * B0) ^ 2 := by positivity
    rw [inv_mul_eq_div, div_le_div_iff₀ hd2 hd1]
    nlinarith
  let obj : G' → ℝ := fun z =>
    Hp p ((μ.condFst z).map (Wf z).mkQ) +
      C0⁻¹ * ((Module.finrank (ZMod p) (Wf z) : ℝ) - logp p (μ.snd.p z))
  have hEobj : ∑ z : G', μ.snd.p z * obj z ≤ (1 - C0⁻¹) * H0 := by
    have hsplit : ∑ z : G', μ.snd.p z * obj z = EF + C0⁻¹ * (ED + H0) := by
      calc ∑ z : G', μ.snd.p z * obj z
          = (∑ z : G', μ.snd.p z * Hp p ((μ.condFst z).map (Wf z).mkQ)) +
            C0⁻¹ * ((∑ z : G', μ.snd.p z * (Module.finrank (ZMod p) (Wf z) : ℝ)) +
              (∑ z : G', μ.snd.p z * (-logp p (μ.snd.p z)))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun z _ => by unfold obj; ring)
        _ = EF + C0⁻¹ * (ED + H0) := by rw [hEneglog]
    rw [hsplit]
    have hH0_nn : 0 ≤ H0 := by linarith
    have hcomb : (1 - 1 / (1 + 6 * B0)) * H0 + C0⁻¹ * ((1 + 6 * B0) * H0 + H0) ≤
        (1 - C0⁻¹) * H0 := by
      have : C0⁻¹ * (3 + 6 * B0) * H0 ≤ 1 / (1 + 6 * B0) * H0 :=
        mul_le_mul_of_nonneg_right hlam_ineq hH0_nn
      linarith
    linarith [mul_le_mul_of_nonneg_left (add_le_add_right hED_le H0) (inv_nonneg.mpr hC0_pos.le)]
  -- Pick positive-weight z achieving obj z ≤ (1 - C0⁻¹) * H0
  have hz_ex : ∃ z : G', 0 < μ.snd.p z ∧ obj z ≤ (1 - C0⁻¹) * H0 := by
    by_contra hno
    push_neg at hno
    have hlt : (1 - C0⁻¹) * H0 < ∑ z : G', μ.snd.p z * obj z := by
      calc (1 - C0⁻¹) * H0
          = ∑ z : G', μ.snd.p z * ((1 - C0⁻¹) * H0) := by
            rw [← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
        _ < ∑ z : G', μ.snd.p z * obj z := by
            have hne : ∃ z : G', 0 < μ.snd.p z := by
              by_contra hall; push_neg at hall
              have : ∑ z : G', μ.snd.p z = 0 :=
                Finset.sum_eq_zero (fun z _ => le_antisymm (hall z) (μ.snd.nonneg z))
              linarith [μ.snd.sum_eq_one]
            obtain ⟨z0, hz0⟩ := hne
            exact Finset.sum_lt_sum
              (fun z _ => by
                by_cases hz : 0 < μ.snd.p z
                · exact mul_le_mul_of_nonneg_left (hno z hz).le hz.le
                · have h0 : μ.snd.p z = 0 := le_antisymm (not_lt.mp hz) (μ.snd.nonneg z)
                  simp [h0])
              ⟨z0, Finset.mem_univ z0, mul_lt_mul_of_pos_left (hno z0 hz0) hz0⟩
    linarith
  obtain ⟨z0, hz0_pos, hz0_le⟩ := hz_ex
  let W0 := Wf z0
  -- Define conditional distribution ν' of V.map W0.mkQ given Z = z0
  let pV : Submodule (ZMod p) G' → ℝ := fun V =>
    ν0.p V * (uniformSubspace V).p z0 / μ.snd.p z0
  have hμ_snd_eq : μ.snd.p z0 = ∑ V : Submodule (ZMod p) G', ν0.p V * (uniformSubspace V).p z0 := by
    rw [hsnd, sample_law, Dist.mix_p]
  let νV_cond : PFRLogM.Dist (Submodule (ZMod p) G') :=
    { p := pV
      nonneg := fun V => div_nonneg (mul_nonneg (ν0.nonneg V) ((uniformSubspace V).nonneg z0)) hz0_pos.le
      sum_eq_one := by
        simp only [pV, ← Finset.sum_div, ← hμ_snd_eq, div_self hz0_pos.ne'] }
  let ν' : PFRLogM.Dist (Submodule (ZMod p) (G' ⧸ W0)) := νV_cond.map (fun V => V.map W0.mkQ)
  -- Key: uniformSubspace V pushed forward by W0.mkQ equals uniformSubspace (V.map W0.mkQ)
  have hpush_unif : ∀ V : Submodule (ZMod p) G',
      (uniformSubspace V).map W0.mkQ = uniformSubspace (V.map W0.mkQ) := by
    intro V
    apply PFRLogM.Dist.ext; intro y
    simp only [Dist.map_p, uniformSubspace, Dist.uniform_p, Finset.sum_filter,
      Finset.mem_filter, Finset.mem_univ, true_and, one_div]
    by_cases hy : y ∈ V.map W0.mkQ
    · rw [if_pos hy]
      obtain ⟨v0, hv0, rfl⟩ := hy
      have hcard_V : (Finset.univ.filter (fun x : G' => x ∈ V)).card = Fintype.card V := by
        rw [Fintype.card_subtype]
      have hcard_img : (Finset.univ.filter (fun z : G' ⧸ W0 => z ∈ V.map W0.mkQ)).card =
          Fintype.card (V.map W0.mkQ) := by rw [Fintype.card_subtype]
      have hker_card : (Finset.univ.filter (fun x : G' => x ∈ V ∧ W0.mkQ x = W0.mkQ v0)).card =
          Fintype.card (LinearMap.ker (W0.mkQ.domRestrict V)) := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij (fun x hx => ⟨x - v0, V.sub_mem (Finset.mem_filter.mp hx).2.1 hv0⟩) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, LinearMap.domRestrict_apply, map_sub,
            (Finset.mem_filter.mp hx).2.2, sub_self]
        · intro x1 _ x2 _ h
          exact sub_left_injective (congr_arg Subtype.val h)
        · intro ⟨k, hk⟩ hker
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, LinearMap.domRestrict_apply] at hker
          refine ⟨k + v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.add_mem hk hv0, by
            rw [map_add, hker, zero_add]⟩, by ext; simp⟩
      have hsum_eq : ∑ x : G', (if W0.mkQ x = W0.mkQ v0 then
            if x ∈ V then ((Finset.univ.filter (fun x : G' => x ∈ V)).card : ℝ)⁻¹ else 0 else 0) =
          ((Finset.univ.filter (fun x : G' => x ∈ V ∧ W0.mkQ x = W0.mkQ v0)).card : ℝ) *
            ((Fintype.card V : ℝ))⁻¹ := by
        rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun x : G' => x ∈ V ∧ W0.mkQ x = W0.mkQ v0) =
            (Finset.univ.filter (fun x : G' => W0.mkQ x = W0.mkQ v0)).filter (fun x => x ∈ V) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_V]
      rw [hsum_eq, hker_card, hcard_img]
      have hmul_card : Fintype.card V =
          Fintype.card (V.map W0.mkQ) * Fintype.card (LinearMap.ker (W0.mkQ.domRestrict V)) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (W0.mkQ.domRestrict V)
        have hrng : LinearMap.range (W0.mkQ.domRestrict V) = V.map W0.mkQ := by
          ext y; constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        rw [hrng] at h1
        have cV := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
        have cI := Module.card_eq_pow_finrank (K := ZMod p) (V := V.map W0.mkQ)
        have cK := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (W0.mkQ.domRestrict V))
        rw [cV, cI, cK, ← pow_add, h1]
      have hcI : (Fintype.card (V.map W0.mkQ) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := V.map W0.mkQ)).ne'
      have hcK : (Fintype.card (LinearMap.ker (W0.mkQ.domRestrict V)) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := LinearMap.ker (W0.mkQ.domRestrict V))).ne'
      have hmul_r : (Fintype.card V : ℝ) =
          (Fintype.card (V.map W0.mkQ) : ℝ) * (Fintype.card (LinearMap.ker (W0.mkQ.domRestrict V)) : ℝ) := by
        exact_mod_cast hmul_card
      rw [hmul_r]
      field_simp [hcI, hcK]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      split_ifs with h1 h2
      · exfalso; exact hy ⟨x, h2, h1⟩
      · rfl
      · rfl
  have hsample_eq : subspaceSample ν' = (μ.condFst z0).map W0.mkQ := by
    have hc : μ.condFst z0 = Dist.mix νV_cond uniformSubspace := by
      apply PFRLogM.Dist.ext; intro x
      rw [Dist.condFst_p_of_pos hz0_pos, Dist.mix_p]
      have hx : μ.p (x,z0) = ∑ V, ν0.p V * ((uniformSubspace V).p x * (uniformSubspace V).p z0) := by
        rw [hmix, Dist.mix_p]
        rfl
      rw [hx, Finset.sum_div]
      exact Finset.sum_congr rfl fun V _ => by change _ = pV V * _; unfold pV; ring
    rw [hc, Dist.mix_map, sample_law]
    apply PFRLogM.Dist.ext; intro y
    rw [Dist.mix_p, Dist.mix_p]
    simp_rw [hpush_unif]
    exact Dist.sum_map νV_cond (fun V => V.map W0.mkQ) (fun U => (uniformSubspace U).p y)
  refine ⟨W0, μ.snd.p z0, ν', hz0_pos, ?_, ?_⟩
  · -- Pullback probability bound
    intro W'
    have hmap_sum : ∑ U' ∈ Finset.univ.filter (fun U' : Submodule (ZMod p) (G' ⧸ W0) => U' ≤ W'), ν'.p U' =
        ∑ V ∈ Finset.univ.filter (fun V : Submodule (ZMod p) G' => V ≤ W'.comap W0.mkQ), pV V := by
      have he := Dist.sum_map νV_cond (fun V => V.map W0.mkQ) (fun U => if U ≤ W' then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Submodule.map_le_iff_le_comap] at he
      exact he
    rw [hmap_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun V _ => ?_)
    have hle1 : (uniformSubspace V).p z0 ≤ 1 := by
      have := (uniformSubspace V).sum_eq_one
      have := Finset.single_le_sum (fun y _ => (uniformSubspace V).nonneg y) (Finset.mem_univ z0)
      linarith
    have hmul : μ.snd.p z0 * pV V = ν0.p V * (uniformSubspace V).p z0 := by
      simp only [pV]; field_simp [hz0_pos.ne']
    rw [hmul]
    exact mul_le_of_le_one_right (ν0.nonneg V) hle1
  · rw [hsample_eq]
    exact hz0_le

/-! ## Final Top-Level Assembly Theorems -/

/-- Root assembly wiring all completed bridges (`U4IntegrationBridge`, `Steps1to3Bridge`,
    `TripleExactBridge`, `U4Steps1to4Bridge`) into the exact `Conjectures.BenGreen.U4Transfer`
    statement, parameterized solely by `SingleCoverHyp`. -/
theorem u4_transfer_root_of_single_cover
    (hSingle : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SingleCoverHyp p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (A c : ℝ), 1 ≤ A → 0 < c → c ≤ 1 →
      (∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        let V := Fin n → ZMod p
        let N := (p : ℝ)^n
        let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
        δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
        ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
          c * δ^A ≤ ‖(((p : ℂ)^(n))⁻¹ : ℂ) * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      let V := Fin n → ZMod p
      let N := (p : ℝ)^n
      let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
      δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
        (p : ℝ)^(-(K * (A^2 + A * (Real.log (1/c) / Real.log (p : ℝ))))) * δ^(K * A^2) ≤
          ‖(((p : ℂ)^(n))⁻¹ : ℂ) * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ :=
  u4_transfer_assembly
    (u4_steps1to4_bridge hSingle
      (fun p _ hp => triple_exact_bridge hp)
      steps1to3_bridge)
    u4_integration_bridge

/-- Final top-level theorem closing `Conjectures.BenGreen.U4Transfer` from the single
    hypothesis `∀ (p : ℕ) [Fact p.Prime], DilationPFRHyp p`, matching
    `DilationPFR.dilation_invariant_pfr` character-for-character. -/
theorem u4_transfer_root_of_dilation_pfr
    (hPFR : ∀ (p : ℕ) [Fact p.Prime], DilationPFRHyp p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (A c : ℝ), 1 ≤ A → 0 < c → c ≤ 1 →
      (∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        let V := Fin n → ZMod p
        let N := (p : ℝ)^n
        let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
        δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
        ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
          c * δ^A ≤ ‖(((p : ℂ)^(n))⁻¹ : ℂ) * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      let V := Fin n → ZMod p
      let N := (p : ℝ)^n
      let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
      δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
        (p : ℝ)^(-(K * (A^2 + A * (Real.log (1/c) / Real.log (p : ℝ))))) * δ^(K * A^2) ≤
          ‖(((p : ℂ)^(n))⁻¹ : ℂ) * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ :=
  u4_transfer_root_of_single_cover (fun p _ hp => single_cover_of_dilation_pfr hp (hPFR p))

end

end Conjectures.BenGreen.U4TransferRoot
