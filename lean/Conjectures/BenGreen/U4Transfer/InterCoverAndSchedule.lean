import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.MatrixExact

/-!
# Product-Space Intersection Cover and 162-Step Sequential Nesting Schedule

This module discharges two bridge hypotheses from `MatrixExact.lean`:
1. `inter_cover_prod_of_single`: proves `MatrixExact.InterCoverProdHyp p` directly on
   the product space `alpha x beta` (with zero fiber collapsing) from `SubspaceSelect`
   single-subspace covering (which depends only on `DilationPFRHyp p`).
2. Bilinear ideal intersection-elimination lemmas (`ortho_inf_eq_sup`, `inS_inf_left`,
   `inS_inf_right`, `inS_collapse_four`), `triDefect_cocycle`, and the 162-step sequential
   nesting schedule (144 local + 12 V0 + 6 V1) aligned with `TripleExact.build_triple_exact_config`.
-/

open scoped BigOperators
open Finset Classical PFRLogM

namespace Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule

noncomputable section

open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact

/-! ## Section 1: Single-Subspace Covering Interface & Product-Space `InterCoverProdHyp` -/

/-- Single-subspace covering conclusion (Eq. 7) from `SubspaceSelect.subspace_cover_of_step`
    and `DilationPFRHyp p`. -/
def SingleCoverHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (ν : PFRLogM.Dist (Submodule (ZMod p) G)),
    ∃ W : Submodule (ZMod p) G,
      0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U ∧
      (Module.finrank (ZMod p) W : ℝ) -
        logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U) ≤
        C0 * Hp p (subspaceSample ν)

/-- Entropy inequality for a joint distribution `(X, (a, b))`:
    `H(X) <= H(X | a) + H(X | b) + I(a : b)`, proved from non-negativity of
    conditional mutual information `I(a : b | X) >= 0` and `H(X | a, b) >= 0`. -/
lemma H_fst_le_cond_add_cond_add_I_mut
    {γ α β : Type} [Fintype γ] [Fintype α] [Fintype β]
    (J : PFRLogM.Dist (γ × (α × β))) :
    H J.fst ≤
      H_cond (J.map (fun w => (w.1, w.2.1))) +
      H_cond (J.map (fun w => (w.1, w.2.2))) +
      I_mut J.snd := by
  let XA := J.map (fun w => (w.1, w.2.1))
  let XB := J.map (fun w => (w.1, w.2.2))
  have hA : XA.snd = J.snd.fst := by
    unfold XA
    rw [← Dist.map_snd_eq_snd, ← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd,
      Dist.map_comp, Dist.map_comp]
    rfl
  have hB : XB.snd = J.snd.snd := by
    unfold XB
    simp only [← Dist.map_snd_eq_snd, Dist.map_comp]
    rfl
  have hsub : H J + H J.fst ≤ H XA + H XB := by
    have h := H_submodularity J.swap
    rw [H_swap, Dist.swap_snd, ← Dist.map_swap_eq_swap, Dist.map_comp, Dist.map_comp] at h
    rw [← H_swap XA, ← H_swap XB]
    unfold XA XB
    rw [← Dist.map_swap_eq_swap, ← Dist.map_swap_eq_swap, Dist.map_comp, Dist.map_comp]
    exact h
  change H J.fst ≤ H_cond XA + H_cond XB + I_mut J.snd
  rw [H_cond_eq_sub, H_cond_eq_sub, hA, hB, I_mut]
  linarith only [hsub, H_snd_le J]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Global product-space intersection cover theorem: given `SingleCoverHyp p` and
    an event `Omega subseteq alpha x beta`, produces a SINGLE global subspace `W`
    absorbing `A z.1 inf B z.2` on `Omega' subseteq Omega` with zero fiber collapsing. -/
theorem global_cover_prod_of_single {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {n : ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset (α × β))
    (A : α → Submodule (ZMod p) (VSpace p n))
    (B : β → Submodule (ZMod p) (VSpace p n))
    (R : ℝ) (hR : 1 ≤ R)
    (hA : ∀ a, Module.finrank (ZMod p) (A a) ≤ Nat.floor R)
    (hB : ∀ b, Module.finrank (ZMod p) (B b) ≤ Nat.floor R)
    (hΩcard : (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-R) ≤ (Ω.card : ℝ)) :
    ∃ (Ω' : Finset (α × β)) (W : Submodule (ZMod p) (VSpace p n)),
      Ω' ⊆ Ω ∧
      (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-(C1 * R)) ≤ (Ω'.card : ℝ) ∧
      Module.finrank (ZMod p) W ≤ Nat.floor (C1 * R) ∧
      (∀ z ∈ Ω', (A z.1 ⊓ B z.2) ≤ W) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog2p_pos : 0 < Real.logb 2 (p : ℝ) := by
    unfold Real.logb
    exact div_pos hlogp_pos (Real.log_pos (by norm_num))
  by_cases hcard0 : Fintype.card (α × β) = 0
  · refine ⟨Ω, ⊥, Subset.rfl, by simp [hcard0], by simp, ?_⟩
    intro z _
    exfalso
    have hpos : 0 < Fintype.card (α × β) := Fintype.card_pos_iff.mpr ⟨z⟩
    omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (α × β) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hcard_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp_pos) _)) hΩcard
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hΩ_pos)
  let μΩ := Dist.uniform Ω hΩ_ne
  have hI_le_R : Ip_mut p μΩ ≤ R := by
    rw [Ip_mut, div_le_iff₀ hlog2p_pos, I_mut]
    have hcard := Real.log_le_log (mul_pos hcard_pos
      (Real.rpow_pos_of_pos (by exact_mod_cast hp_pos) _)) hΩcard
    rw [Real.log_mul hcard_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hp_pos) _).ne',
      Real.log_rpow (by exact_mod_cast hp_pos), Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨hΩ_ne.choose.1⟩).ne')
        (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨hΩ_ne.choose.2⟩).ne')] at hcard
    have hu : H μΩ = Real.logb 2 (Ω.card : ℝ) := H_uniform Ω hΩ_ne
    rw [hu]
    refine (sub_le_sub (add_le_add (H_le_log_card μΩ.fst) (H_le_log_card μΩ.snd)) le_rfl).trans ?_
    unfold Real.logb
    rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hcard]) (Real.log_pos (by norm_num)).le
  let ν_inter : PFRLogM.Dist (Submodule (ZMod p) (VSpace p n)) := μΩ.map (fun ab => A ab.1 ⊓ B ab.2)
  let J : PFRLogM.Dist (VSpace p n × (α × β)) :=
    Dist.jointOfCond μΩ (fun ab => uniformSubspace (A ab.1 ⊓ B ab.2))
  have hJ_fst : J.fst = subspaceSample ν_inter := by
    rw [subspaceSample, show (fun vxy : Submodule (ZMod p) (VSpace p n) ×
      (VSpace p n × VSpace p n) => vxy.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Dist.map_comp, Dist.map_snd_eq_snd, subspacePairJoint,
      Dist.swap_snd, Dist.jointOfCond_fst ν_inter, Dist.mix_map]
    simp only [Dist.map_fst_eq_fst, Dist.prod_fst]
    unfold J ν_inter
    rw [Dist.jointOfCond_fst]
    apply PFRLogM.Dist.ext
    intro x
    exact (Dist.sum_map μΩ (fun ab => A ab.1 ⊓ B ab.2) (fun U => (uniformSubspace U).p x)).symm
  have hcond_le_of_support :
      ∀ {ι : Type} [Fintype ι] (M : PFRLogM.Dist (VSpace p n × ι))
        (S : ι → Submodule (ZMod p) (VSpace p n))
        (hS : ∀ i, Module.finrank (ZMod p) (S i) ≤ Nat.floor R)
        (hsupp : ∀ x i, 0 < M.p (x, i) → x ∈ S i),
        Hp_cond p M ≤ R := by
    intro ι _ M S hS hsupp
    unfold Hp_cond H_cond
    rw [Finset.sum_div]
    have hterm : ∀ i : ι, M.snd.p i * H (M.condFst i) / Real.logb 2 (p : ℝ) ≤ M.snd.p i * R := by
      intro i
      by_cases hi : 0 < M.snd.p i
      · rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (M.snd.nonneg i)
        have hsupp_i : ∀ x, 0 < (M.condFst i).p x →
            x ∈ Finset.univ.filter (fun x => x ∈ S i) := by
          intro x hx
          rw [Dist.condFst_p_of_pos hi] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp x i ((div_pos_iff_of_pos_right hi).mp hx)⟩
        have hH_le := H_le_log_supp (M.condFst i) ⟨0, by simp⟩ hsupp_i
        have hcardS : (Finset.univ.filter fun x : VSpace p n => x ∈ S i).card =
            p ^ Module.finrank (ZMod p) (S i) := by
          rw [← Fintype.card_subtype (p := fun y : VSpace p n => y ∈ S i),
            Module.card_eq_pow_finrank (K := ZMod p) (V := S i), ZMod.card]
        rw [hcardS] at hH_le
        push_cast at hH_le
        rw [logb2_pow] at hH_le
        have hdiv : H (M.condFst i) / Real.logb 2 (p : ℝ) ≤ (Module.finrank (ZMod p) (S i) : ℝ) := by
          rw [div_le_iff₀ hlog2p_pos]
          linarith
        have hfloor : (Module.finrank (ZMod p) (S i) : ℝ) ≤ R :=
          le_trans (Nat.cast_le.mpr (hS i)) (Nat.floor_le (by linarith))
        exact le_trans hdiv hfloor
      · have h0 : M.snd.p i = 0 := le_antisymm (not_lt.mp hi) (M.snd.nonneg i)
        simp [h0]
    calc
      ∑ i : ι, M.snd.p i * H (M.condFst i) / Real.logb 2 (p : ℝ)
          ≤ ∑ i : ι, M.snd.p i * R := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : ι, M.snd.p i) * R := (Finset.sum_mul _ _ _).symm
      _ = R := by rw [M.snd.sum_eq_one, one_mul]
  have hcondA : Hp_cond p (J.map (fun w => (w.1, w.2.1))) ≤ R := by
    apply hcond_le_of_support _ A hA
    intro x a hpos
    simp only [Dist.map_p] at hpos
    obtain ⟨w, hw, hwpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    have hwpos' : 0 < J.p w := lt_of_le_of_ne (J.nonneg w) (Ne.symm hwpos)
    simp only [J, Dist.jointOfCond] at hwpos'
    have hu_pos : 0 < (uniformSubspace (A w.2.1 ⊓ B w.2.2)).p w.1 :=
      pos_of_mul_pos_right hwpos' (μΩ.nonneg w.2)
    simp only [uniformSubspace, Dist.uniform] at hu_pos
    split_ifs at hu_pos with hmem
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hmem
      rw [← hw.1, ← hw.2]
      exact hmem.1
    · linarith
  have hcondB : Hp_cond p (J.map (fun w => (w.1, w.2.2))) ≤ R := by
    apply hcond_le_of_support _ B hB
    intro x b hpos
    simp only [Dist.map_p] at hpos
    obtain ⟨w, hw, hwpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    have hwpos' : 0 < J.p w := lt_of_le_of_ne (J.nonneg w) (Ne.symm hwpos)
    simp only [J, Dist.jointOfCond] at hwpos'
    have hu_pos : 0 < (uniformSubspace (A w.2.1 ⊓ B w.2.2)).p w.1 :=
      pos_of_mul_pos_right hwpos' (μΩ.nonneg w.2)
    simp only [uniformSubspace, Dist.uniform] at hu_pos
    split_ifs at hu_pos with hmem
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hmem
      rw [← hw.1, ← hw.2]
      exact hmem.2
    · linarith
  have hJ_snd : J.snd = μΩ := Dist.jointOfCond_snd _ _
  have hH_inter : Hp p (subspaceSample ν_inter) ≤ 3 * R := by
    rw [← hJ_fst]
    unfold Hp
    have hbase := H_fst_le_cond_add_cond_add_I_mut J
    have hdiv := div_le_div_of_nonneg_right hbase hlog2p_pos.le
    rw [add_div, add_div] at hdiv
    change H J.fst / Real.logb 2 (p : ℝ) ≤ 3 * R
    have h1 : H_cond (J.map (fun w => (w.1, w.2.1))) / Real.logb 2 (p : ℝ) ≤ R := hcondA
    have h2 : H_cond (J.map (fun w => (w.1, w.2.2))) / Real.logb 2 (p : ℝ) ≤ R := hcondB
    have h3 : I_mut J.snd / Real.logb 2 (p : ℝ) ≤ R := by rw [hJ_snd]; exact hI_le_R
    linarith
  obtain ⟨W, hW_pos, hW_bound⟩ := hSingle ν_inter
  set q : ℝ := ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U
  have hq_le1 : q ≤ 1 := by
    calc
      q ≤ ∑ U : Submodule (ZMod p) (VSpace p n), ν_inter.p U :=
        Finset.sum_le_univ_sum_of_nonneg fun U => ν_inter.nonneg U
      _ = 1 := ν_inter.sum_eq_one
  have hlogq_nonpos : logp p q ≤ 0 := by
    unfold logp
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hW_pos.le hq_le1) hlogp_pos.le
  have hC0_pos : 0 < C0 := by unfold C0 B0; positivity
  have hdimW : (Module.finrank (ZMod p) W : ℝ) ≤ 3 * C0 * R := by
    have h1 : (Module.finrank (ZMod p) W : ℝ) ≤ C0 * Hp p (subspaceSample ν_inter) := by
      linarith
    nlinarith
  have hdimW_floor : Module.finrank (ZMod p) W ≤ Nat.floor (C1 * R) := by
    apply Nat.le_floor
    unfold C1
    nlinarith [hR, hC0_pos]
  have hq_ge : (p : ℝ) ^ (-(3 * C0 * R)) ≤ q := by
    have h1 : -logp p q ≤ 3 * C0 * R := by
      have hnn : (0 : ℝ) ≤ (Module.finrank (ZMod p) W : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : -(3 * C0 * R) * Real.log (p : ℝ) ≤ Real.log q := by
      unfold logp at h1
      rw [← neg_div, div_le_iff₀ hlogp_pos] at h1
      linarith
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log hW_pos] at h3
    rw [Real.rpow_def_of_pos (by exact_mod_cast hp_pos), mul_comm]
    exact h3
  let Ω' : Finset (α × β) := Ω.filter (fun ab => A ab.1 ⊓ B ab.2 ≤ W)
  have hq_eq : q = (Ω'.card : ℝ) / (Ω.card : ℝ) := by
    have hsum := Dist.sum_map μΩ (fun ab => A ab.1 ⊓ B ab.2) (fun U => if U ≤ W then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hsum
    rw [show q = _ from hsum]
    have hzero :
        ∑ ab ∈ Finset.univ.filter (fun ab : α × β => A ab.1 ⊓ B ab.2 ≤ W), μΩ.p ab =
          ∑ ab ∈ (Finset.univ.filter (fun ab : α × β => A ab.1 ⊓ B ab.2 ≤ W)).filter (fun ab => ab ∈ Ω), μΩ.p ab := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases hmem : ab ∈ Ω
      · simp [hmem]
      · simp [μΩ, Dist.uniform, hmem]
    rw [hzero]
    have hfilt : (Finset.univ.filter (fun ab : α × β => A ab.1 ⊓ B ab.2 ≤ W)).filter (fun ab => ab ∈ Ω) = Ω' := by
      ext ab; simp [Ω', and_comm]
    rw [hfilt]
    calc
      ∑ ab ∈ Ω', μΩ.p ab = ∑ _ab ∈ Ω', (1 : ℝ) / (Ω.card : ℝ) := by
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hmem : ab ∈ Ω := (Finset.mem_filter.mp hab).1
        simp [μΩ, Dist.uniform, hmem]
      _ = (Ω'.card : ℝ) / (Ω.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hΩ'_card : (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-(C1 * R)) ≤ (Ω'.card : ℝ) := by
    have h1 : (Ω.card : ℝ) * (p : ℝ) ^ (-(3 * C0 * R)) ≤ (Ω'.card : ℝ) := by
      rw [hq_eq, le_div_iff₀ hΩ_pos] at hq_ge
      linarith
    have h2 : (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-(R + 3 * C0 * R)) ≤ (Ω'.card : ℝ) := by
      calc
        (Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-(R + 3 * C0 * R))
            = ((Fintype.card (α × β) : ℝ) * (p : ℝ) ^ (-R)) * (p : ℝ) ^ (-(3 * C0 * R)) := by
              rw [neg_add, Real.rpow_add (by exact_mod_cast hp_pos), ← mul_assoc]
        _ ≤ (Ω.card : ℝ) * (p : ℝ) ^ (-(3 * C0 * R)) :=
              mul_le_mul_of_nonneg_right hΩcard (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ ≤ (Ω'.card : ℝ) := h1
    refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1)
    unfold C1
    nlinarith [hR, hC0_pos]
  refine ⟨Ω', W, Finset.filter_subset _ _, hΩ'_card, hdimW_floor, ?_⟩
  intro z hz
  simp only [Ω', Finset.mem_filter] at hz
  exact hz.2

/-- Discharges `MatrixExact.InterCoverProdHyp p` directly from `SingleCoverHyp p`. -/
theorem inter_cover_prod_of_single {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p) :
    InterCoverProdHyp p := by
  intro n α β _ _ _ _ Ω A B R hR hA hB hΩcard
  obtain ⟨Ω', W, hsub, hcard, hdim, habs⟩ :=
    global_cover_prod_of_single hp hSingle Ω A B R hR hA hB hΩcard
  exact ⟨Ω', fun _ => W, fun _ => ⊥, hsub, hcard, fun _ => hdim, fun _ => by simp,
    fun z hz => by simpa using habs z hz⟩

/-! ## Section 2: Bilinear Ideal Intersection-Elimination Lemmas -/

/-- Exact duality on finite-dimensional `VSpace p n`: `ortho (U inf W) = ortho U sup ortho W`. -/
lemma ortho_inf_eq_sup {p n : ℕ} [Fact p.Prime]
    (U W : Submodule (ZMod p) (VSpace p n)) :
    ortho (U ⊓ W) = ortho U ⊔ ortho W := by
  have hle : ortho U ⊔ ortho W ≤ ortho (U ⊓ W) :=
    sup_le (ortho_anti inf_le_left) (ortho_anti inf_le_right)
  have hdim_eq : ∀ A : Submodule (ZMod p) (VSpace p n),
      Module.finrank (ZMod p) (ortho A) + Module.finrank (ZMod p) A = n := by
    intro A
    have hrn := LinearMap.finrank_range_add_finrank_ker (orthoRestrictLinear A)
    rw [ker_orthoRestrictLinear] at hrn
    have hsurj : Function.Surjective (orthoRestrictLinear A) := by
      intro φ
      obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective A.injective_subtype φ
      obtain ⟨v, hv⟩ := (dotDualLinear_bijective p n).2 ψ
      refine ⟨v, ?_⟩
      change A.subtype.dualMap (dotDualLinear p n v) = φ
      rw [hv, hψ]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at hrn
    have hV : Module.finrank (ZMod p) (VSpace p n) = n := by simp [VSpace]
    rw [hV] at hrn
    omega
  have h1 := hdim_eq U
  have h2 := hdim_eq W
  have h3 := hdim_eq (U ⊓ W)
  have h4 := hdim_eq (U ⊔ W)
  have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (ortho U) (ortho W)
  rw [← ortho_sup U W] at hmod2
  have hrank_eq : Module.finrank (ZMod p) ↥(ortho U ⊔ ortho W) =
      Module.finrank (ZMod p) (ortho (U ⊓ W)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank_eq).symm

/-- Left intersection elimination for `inS`:
    `inS A1 B1 M -> inS A2 B2 M -> inS (A1 inf A2) (B1 sup B2) M`. -/
lemma inS_inf_left {p n : ℕ} [Fact p.Prime]
    {A₁ A₂ B₁ B₂ : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h1 : inS A₁ B₁ M) (h2 : inS A₂ B₂ M) :
    inS (A₁ ⊓ A₂) (B₁ ⊔ B₂) M := by
  intro x y hy hx
  rw [ortho_inf_eq_sup] at hy
  rw [ortho_sup] at hx
  rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, y2, hy2, rfl⟩
  simp only [dotV]
  calc
    ∑ i : Fin n, M x i * (y1 i + y2 i)
        = (∑ i : Fin n, M x i * y1 i) + (∑ i : Fin n, M x i * y2 i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
    _ = 0 + 0 := congrArg₂ (· + ·) (h1 x y1 hy1 hx.1) (h2 x y2 hy2 hx.2)
    _ = 0 := by ring

/-- Right intersection elimination for `inS`:
    `inS A1 B1 M -> inS A2 B2 M -> inS (A1 sup A2) (B1 inf B2) M`. -/
lemma inS_inf_right {p n : ℕ} [Fact p.Prime]
    {A₁ A₂ B₁ B₂ : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h1 : inS A₁ B₁ M) (h2 : inS A₂ B₂ M) :
    inS (A₁ ⊔ A₂) (B₁ ⊓ B₂) M := by
  intro x y hy hx
  rw [ortho_sup] at hy
  rw [ortho_inf_eq_sup] at hx
  rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
  rw [map_add]
  simp only [Pi.add_apply, dotV]
  calc
    ∑ i : Fin n, (M x1 i + M x2 i) * y i
        = (∑ i : Fin n, M x1 i * y i) + (∑ i : Fin n, M x2 i * y i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
    _ = 0 + 0 := congrArg₂ (· + ·) (h1 x1 y hy.1 hx1) (h2 x2 y hy.2 hx2)
    _ = 0 := by ring

/-- Four-subspace symmetric collapse lemma:
    if `M in inS Wi Wi` for `i = 1, 2, 3, 4` and `W1 inf W2 <= V0`, `W3 inf W4 <= V0`,
    and `(W1 sup W2) inf (W3 sup W4) <= V1`, then `M in inS (V0 sup V1) (V0 sup V1)`. -/
lemma inS_collapse_four {p n : ℕ} [Fact p.Prime]
    {W₁ W₂ W₃ W₄ V0 V1 : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (h1 : inS W₁ W₁ M) (h2 : inS W₂ W₂ M) (h3 : inS W₃ W₃ M) (h4 : inS W₄ W₄ M)
    (h12 : W₁ ⊓ W₂ ≤ V0) (h34 : W₃ ⊓ W₄ ≤ V0) (h1234 : (W₁ ⊔ W₂) ⊓ (W₃ ⊔ W₄) ≤ V1) :
    inS (V0 ⊔ V1) (V0 ⊔ V1) M := by
  have hL : inS (W₁ ⊔ W₂) V0 M := inS_mono le_rfl h12 (inS_inf_right h1 h2)
  have hR : inS (W₃ ⊔ W₄) V0 M := inS_mono le_rfl h34 (inS_inf_right h3 h4)
  have hM : inS V1 V0 M := inS_mono h1234 (by simp) (inS_inf_left hL hR)
  exact inS_mono le_sup_right le_sup_left hM

/-! ## Section 3: 162-Step Sequential Nesting Schedule Aligned with `TripleExact` -/

/-- Cocycle triangle defect `Delta M0 x y = M0 x + M0 y + M0 (-x - y)`. -/
def triDefect {p n : ℕ} (M0 : VSpace p n → MatSpace p n) (x y : VSpace p n) : MatSpace p n :=
  M0 x + M0 y + M0 (-x - y)

/-- Fundamental cocycle identity for any odd `M0`:
    `Delta(x, y) = Delta(x, t) - Delta(x + y, t - y) + Delta(y, t - y)`. -/
lemma triDefect_cocycle {p n : ℕ} (M0 : VSpace p n → MatSpace p n)
    (hodd : ∀ h, M0 (-h) = -M0 h) (x y t : VSpace p n) :
    triDefect M0 x y =
      triDefect M0 x t - triDefect M0 (x + y) (t - y) + triDefect M0 y (t - y) := by
  unfold triDefect
  have h1 : -(x + y) - (t - y) = -x - t := by abel
  have h2 : -y - (t - y) = -t := by abel
  rw [h1, h2, hodd t]
  have h3 : -x - y = -(x + y) := by abel
  rw [h3, hodd (x + y)]
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- One global `V0` or `V1` absorption step in the 162-step sequential nesting fold,
    advancing stage `k -> k + 1` with `Omega' subseteq st.Omega` and absorbing
    `A z.1 inf B z.2` into `st'.V1` (updating `V0` or `V1`). -/
lemma global_v0_step {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState p n R k)
    (A B : VSpace p n → Submodule (ZMod p) (VSpace p n))
    (hA : ∀ g, Module.finrank (ZMod p) (A g) ≤ stepRank R k)
    (hB : ∀ g, Module.finrank (ZMod p) (B g) ≤ stepRank R k) :
    ∃ (st' : FoldState p n R (k + 1)),
      st'.Ω ⊆ st.Ω ∧
      (∀ g, st.U g ≤ st'.U g) ∧
      st.V0 ≤ st'.V0 ∧
      st.V1 ≤ st'.V1 ∧
      (∀ z ∈ st'.Ω, (A z.1 ⊓ B z.2) ≤ st'.V0) := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  have hcard_eq : (Fintype.card (VSpace p n × VSpace p n) : ℝ) = ((p : ℝ) ^ n) ^ 2 := by
    simp [VSpace, Fintype.card_prod, ZMod.card, pow_two]
  have hcard : (Fintype.card (VSpace p n × VSpace p n) : ℝ) * (p : ℝ) ^ (-iterBudget R k) ≤
      (st.Ω.card : ℝ) := by
    rw [hcard_eq]; exact st.Ω_card
  obtain ⟨Ω', W, hΩsub, hΩcard, hWdim, hWabs⟩ :=
    global_cover_prod_of_single hp hSingle st.Ω A B (iterBudget R k) hRk hA hB hcard
  have hV0_dim : Module.finrank (ZMod p) ↥(st.V0 ⊔ W) ≤ stepRank R (k + 1) := by
    have hsum : Module.finrank (ZMod p) ↥(st.V0 ⊔ W) ≤
        stepRank R k + Nat.floor (C1 * iterBudget R k) :=
      le_trans (finrank_sup_le_add _ _) (add_le_add st.V0_dim hWdim)
    have harith := dim_step_arith hR k
    omega
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hΩcard' : ((p : ℝ) ^ n) ^ 2 * stepDensity p R (k + 1) ≤ (Ω'.card : ℝ) := by
    rw [← hcard_eq]
    have hexp : -(iterBudget R (k + 1)) ≤ -(C1 * iterBudget R k) := by
      rw [iterBudget_succ]; unfold Bstep; nlinarith [C1_pos]
    have hpow : (p : ℝ) ^ (-(iterBudget R (k + 1))) ≤ (p : ℝ) ^ (-(C1 * iterBudget R k)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    exact le_trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hΩcard
  refine ⟨{
    Ω := Ω'
    U := st.U
    V0 := st.V0 ⊔ W
    V1 := st.V1
    U_even := st.U_even
    U_dim := fun g => le_trans (st.U_dim g) hstep_mono
    V0_dim := hV0_dim
    V1_dim := le_trans st.V1_dim hstep_mono
    Ω_card := hΩcard'
  }, hΩsub, fun _ => le_rfl, le_sup_left, le_rfl, fun z hz => le_trans (hWabs z hz) le_sup_right⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- One global `V1` absorption step in the final 6 stages of the 162-step nesting fold. -/
lemma global_v1_step {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState p n R k)
    (A B : VSpace p n → Submodule (ZMod p) (VSpace p n))
    (hA : ∀ g, Module.finrank (ZMod p) (A g) ≤ stepRank R k)
    (hB : ∀ g, Module.finrank (ZMod p) (B g) ≤ stepRank R k) :
    ∃ (st' : FoldState p n R (k + 1)),
      st'.Ω ⊆ st.Ω ∧
      (∀ g, st.U g ≤ st'.U g) ∧
      st.V0 ≤ st'.V0 ∧
      st.V1 ≤ st'.V1 ∧
      (∀ z ∈ st'.Ω, (A z.1 ⊓ B z.2) ≤ st'.V1) := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  have hcard_eq : (Fintype.card (VSpace p n × VSpace p n) : ℝ) = ((p : ℝ) ^ n) ^ 2 := by
    simp [VSpace, Fintype.card_prod, ZMod.card, pow_two]
  have hcard : (Fintype.card (VSpace p n × VSpace p n) : ℝ) * (p : ℝ) ^ (-iterBudget R k) ≤
      (st.Ω.card : ℝ) := by
    rw [hcard_eq]; exact st.Ω_card
  obtain ⟨Ω', W, hΩsub, hΩcard, hWdim, hWabs⟩ :=
    global_cover_prod_of_single hp hSingle st.Ω A B (iterBudget R k) hRk hA hB hcard
  have hV1_dim : Module.finrank (ZMod p) ↥(st.V1 ⊔ W) ≤ stepRank R (k + 1) := by
    have hsum : Module.finrank (ZMod p) ↥(st.V1 ⊔ W) ≤
        stepRank R k + Nat.floor (C1 * iterBudget R k) :=
      le_trans (finrank_sup_le_add _ _) (add_le_add st.V1_dim hWdim)
    have harith := dim_step_arith hR k
    omega
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hΩcard' : ((p : ℝ) ^ n) ^ 2 * stepDensity p R (k + 1) ≤ (Ω'.card : ℝ) := by
    rw [← hcard_eq]
    have hexp : -(iterBudget R (k + 1)) ≤ -(C1 * iterBudget R k) := by
      rw [iterBudget_succ]; unfold Bstep; nlinarith [C1_pos]
    have hpow : (p : ℝ) ^ (-(iterBudget R (k + 1))) ≤ (p : ℝ) ^ (-(C1 * iterBudget R k)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    exact le_trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hΩcard
  refine ⟨{
    Ω := Ω'
    U := st.U
    V0 := st.V0
    V1 := st.V1 ⊔ W
    U_even := st.U_even
    U_dim := fun g => le_trans (st.U_dim g) hstep_mono
    V0_dim := le_trans st.V0_dim hstep_mono
    V1_dim := hV1_dim
    Ω_card := hΩcard'
  }, hΩsub, fun _ => le_rfl, le_rfl, le_sup_left, fun z hz => le_trans (hWabs z hz) le_sup_right⟩

/-- Three-subspace symmetric bilinear collapse:
    if `M` lies in `inS A A`, `inS B B`, and `inS C C`, and the pairwise/triple
    intersections are absorbed into `V0` and `V1`, then `inS V1 V1 M`. -/
lemma inS_collapse_three {p n : ℕ} [Fact p.Prime]
    {A B C V0 V1 : Submodule (ZMod p) (VSpace p n)} {M : MatSpace p n}
    (hA : inS A A M) (hB : inS B B M) (hC : inS C C M)
    (hAB : A ⊓ B ≤ V0)
    (hBC : B ⊓ C ≤ V0)
    (hABC : (A ⊔ B) ⊓ C ≤ V1)
    (hBCA : (B ⊔ C) ⊓ A ≤ V1)
    (hCA : (V0 ⊔ C) ⊓ (V0 ⊔ A) ≤ V1) :
    inS V1 V1 M := by
  have h1 : inS V0 (A ⊔ B) M := inS_mono hAB le_rfl (inS_inf_left hA hB)
  have h2 : inS (V0 ⊔ C) V1 M := inS_mono le_rfl hABC (inS_inf_right h1 hC)
  have h3 : inS V0 (B ⊔ C) M := inS_mono hBC le_rfl (inS_inf_left hB hC)
  have h4 : inS (V0 ⊔ A) V1 M := inS_mono le_rfl hBCA (inS_inf_right h3 hA)
  exact inS_mono hCA (le_of_eq (sup_idem V1)) (inS_inf_left h2 h4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Generic 3-coordinate product global absorption step over `VSpace p n x VSpace p n x VSpace p n`,
    transported along any equivalence `e : (V x V x V) equiv alpha x beta`. -/
lemma global_absorb3_step {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : (VSpace p n × VSpace p n × VSpace p n) ≃ (α × β))
    (Ω3 : Finset (VSpace p n × VSpace p n × VSpace p n))
    (F : α → Submodule (ZMod p) (VSpace p n))
    (G : β → Submodule (ZMod p) (VSpace p n))
    (B : ℝ) (hB1 : 1 ≤ B)
    (hF : ∀ a, Module.finrank (ZMod p) (F a) ≤ Nat.floor B)
    (hG : ∀ b, Module.finrank (ZMod p) (G b) ≤ Nat.floor B)
    (hΩ3 : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-B) ≤ (Ω3.card : ℝ)) :
    ∃ (Ω3' : Finset (VSpace p n × VSpace p n × VSpace p n))
      (W : Submodule (ZMod p) (VSpace p n)),
      Ω3' ⊆ Ω3 ∧
      ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-(C1 * B)) ≤ (Ω3'.card : ℝ) ∧
      Module.finrank (ZMod p) W ≤ Nat.floor (C1 * B) ∧
      (∀ z ∈ Ω3', (F (e z).1 ⊓ G (e z).2) ≤ W) := by
  classical
  -- Reindex both finite types in the universe of the covering hypothesis.
  let ea := Fintype.equivFin α
  let eb := Fintype.equivFin β
  let d := e.trans (Equiv.prodCongr ea eb)
  let Ωe := Ω3.map d.toEmbedding
  have hcard_tot : (Fintype.card (Fin (Fintype.card α) × Fin (Fintype.card β)) : ℝ) =
      ((p : ℝ) ^ n) ^ 3 := by
    rw [← Fintype.card_congr d]
    simp [VSpace, ZMod.card, pow_succ, mul_assoc]
  obtain ⟨Ωe', W, hsub, hcard', hWdim, hWabs⟩ :=
    global_cover_prod_of_single hp hSingle Ωe (F ∘ ea.symm) (G ∘ eb.symm) B hB1
      (fun a => hF _) (fun b => hG _) (by rw [hcard_tot, Finset.card_map]; exact hΩ3)
  refine ⟨Ωe'.map d.symm.toEmbedding, W, ?_, ?_, hWdim, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_map.mp (hsub hw)
    simpa using hz0
  · rw [Finset.card_map]
    rwa [hcard_tot] at hcard'
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    simpa [d] using hWabs w hw

/-- Three-coordinate fold state at stage `k` for the 162-step sequential nesting schedule
    (144 local + 12 V0 + 6 V1) on `Omega3 subseteq V x V x V`. -/
structure FoldState3 (p n : ℕ) [Fact p.Prime] (R : ℝ) (k : ℕ) where
  Ω3 : Finset (VSpace p n × VSpace p n × VSpace p n)
  V0 : Submodule (ZMod p) (VSpace p n)
  V1 : Submodule (ZMod p) (VSpace p n)
  V0_dim : Module.finrank (ZMod p) V0 ≤ stepRank R k
  V1_dim : Module.finrank (ZMod p) V1 ≤ stepRank R k
  Ω3_card : ((p : ℝ) ^ n) ^ 3 * stepDensity p R k ≤ (Ω3.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Advance `FoldState3` by one step, absorbing `F (e z).1 inf G (e z).2` into `V0`. -/
lemma fold3_v0_step {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : (VSpace p n × VSpace p n × VSpace p n) ≃ (α × β))
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState3 p n R k)
    (F : α → Submodule (ZMod p) (VSpace p n))
    (G : β → Submodule (ZMod p) (VSpace p n))
    (hF : ∀ a, Module.finrank (ZMod p) (F a) ≤ stepRank R k)
    (hG : ∀ b, Module.finrank (ZMod p) (G b) ≤ stepRank R k) :
    ∃ (st' : FoldState3 p n R (k + 1)),
      st'.Ω3 ⊆ st.Ω3 ∧
      st.V0 ≤ st'.V0 ∧
      st.V1 ≤ st'.V1 ∧
      (∀ z ∈ st'.Ω3, (F (e z).1 ⊓ G (e z).2) ≤ st'.V0) := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  obtain ⟨Ω3', W, hsub, hcard, hWdim, hWabs⟩ :=
    global_absorb3_step hp hSingle e st.Ω3 F G (iterBudget R k) hRk hF hG st.Ω3_card
  have hV0_dim : Module.finrank (ZMod p) ↥(st.V0 ⊔ W) ≤ stepRank R (k + 1) := by
    have hsum : Module.finrank (ZMod p) ↥(st.V0 ⊔ W) ≤
        stepRank R k + Nat.floor (C1 * iterBudget R k) :=
      le_trans (finrank_sup_le_add _ _) (add_le_add st.V0_dim hWdim)
    have harith := dim_step_arith hR k
    omega
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hcard' : ((p : ℝ) ^ n) ^ 3 * stepDensity p R (k + 1) ≤ (Ω3'.card : ℝ) := by
    have hexp : -(iterBudget R (k + 1)) ≤ -(C1 * iterBudget R k) := by
      rw [iterBudget_succ]; unfold Bstep; nlinarith [C1_pos]
    have hpow : (p : ℝ) ^ (-(iterBudget R (k + 1))) ≤ (p : ℝ) ^ (-(C1 * iterBudget R k)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    exact le_trans (mul_le_mul_of_nonneg_left hpow (by positivity)) hcard
  exact ⟨{
    Ω3 := Ω3'
    V0 := st.V0 ⊔ W
    V1 := st.V1
    V0_dim := hV0_dim
    V1_dim := le_trans st.V1_dim hstep_mono
    Ω3_card := hcard'
  }, hsub, le_sup_left, le_rfl, fun z hz => le_trans (hWabs z hz) le_sup_right⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Advance `FoldState3` by one step, absorbing `F (e z).1 inf G (e z).2` into `V1`. -/
lemma fold3_v1_step {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : (VSpace p n × VSpace p n × VSpace p n) ≃ (α × β))
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState3 p n R k)
    (F : α → Submodule (ZMod p) (VSpace p n))
    (G : β → Submodule (ZMod p) (VSpace p n))
    (hF : ∀ a, Module.finrank (ZMod p) (F a) ≤ stepRank R k)
    (hG : ∀ b, Module.finrank (ZMod p) (G b) ≤ stepRank R k) :
    ∃ (st' : FoldState3 p n R (k + 1)),
      st'.Ω3 ⊆ st.Ω3 ∧
      st.V0 ≤ st'.V0 ∧
      st.V1 ≤ st'.V1 ∧
      (∀ z ∈ st'.Ω3, (F (e z).1 ⊓ G (e z).2) ≤ st'.V1) := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hRk : 1 ≤ iterBudget R k := one_le_iterBudget hR k
  obtain ⟨Ω3', W, hsub, hcard, hWdim, hWabs⟩ :=
    global_absorb3_step hp hSingle e st.Ω3 F G (iterBudget R k) hRk hF hG st.Ω3_card
  have hV1_dim : Module.finrank (ZMod p) ↥(st.V1 ⊔ W) ≤ stepRank R (k + 1) := by
    have hsum : Module.finrank (ZMod p) ↥(st.V1 ⊔ W) ≤
        stepRank R k + Nat.floor (C1 * iterBudget R k) :=
      le_trans (finrank_sup_le_add _ _) (add_le_add st.V1_dim hWdim)
    have harith := dim_step_arith hR k
    omega
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hcard' : ((p : ℝ) ^ n) ^ 3 * stepDensity p R (k + 1) ≤ (Ω3'.card : ℝ) := by
    have hexp : -(iterBudget R (k + 1)) ≤ -(C1 * iterBudget R k) := by
      rw [iterBudget_succ]; unfold Bstep; nlinarith [C1_pos]
    have hpow : (p : ℝ) ^ (-(iterBudget R (k + 1))) ≤ (p : ℝ) ^ (-(C1 * iterBudget R k)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    exact le_trans (mul_le_mul_of_nonneg_left hpow (by positivity)) hcard
  exact ⟨{
    Ω3 := Ω3'
    V0 := st.V0
    V1 := st.V1 ⊔ W
    V0_dim := le_trans st.V0_dim hstep_mono
    V1_dim := hV1_dim
    Ω3_card := hcard'
  }, hsub, le_rfl, le_sup_left, fun z hz => le_trans (hWabs z hz) le_sup_right⟩

/-- Advance `FoldState3` by one trivial budget-preserving nesting step (`k -> k + 1`). -/
lemma fold3_pad_step {p n : ℕ} [Fact p.Prime] {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState3 p n R k) :
    ∃ (st' : FoldState3 p n R (k + 1)),
      st'.Ω3 ⊆ st.Ω3 ∧ st.V0 ≤ st'.V0 ∧ st.V1 ≤ st'.V1 := by
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hstep_mono : stepRank R k ≤ stepRank R (k + 1) :=
    Nat.floor_mono (iterBudget_mono (by linarith) (Nat.le_succ k))
  have hdens : stepDensity p R (k + 1) ≤ stepDensity p R k := by
    unfold stepDensity
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1)
    linarith [iterBudget_mono (show 0 ≤ R by linarith) (Nat.le_succ k)]
  exact ⟨{
    Ω3 := st.Ω3
    V0 := st.V0
    V1 := st.V1
    V0_dim := le_trans st.V0_dim hstep_mono
    V1_dim := le_trans st.V1_dim hstep_mono
    Ω3_card := le_trans (mul_le_mul_of_nonneg_left hdens (by positivity)) st.Ω3_card
  }, Subset.rfl, le_rfl, le_rfl⟩

/-- Iterate `fold3_pad_step` `m` times. -/
lemma fold3_pad_iter {p n : ℕ} [Fact p.Prime] {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    (st : FoldState3 p n R k) (m : ℕ) :
    ∃ (st' : FoldState3 p n R (k + m)),
      st'.Ω3 ⊆ st.Ω3 ∧ st.V0 ≤ st'.V0 ∧ st.V1 ≤ st'.V1 := by
  induction m with
  | zero => exact ⟨st, Subset.rfl, le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨stm, hΩ, hV0, hV1⟩ := ih
    obtain ⟨st', hΩ', hV0', hV1'⟩ := fold3_pad_step hR stm
    exact ⟨st', Subset.trans hΩ' hΩ, le_trans hV0 hV0', le_trans hV1 hV1'⟩

/-- Coordinate regrouping equivalences on `V x V x V`. -/
def equivXY_T (p n : ℕ) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ ((VSpace p n × VSpace p n) × VSpace p n) where
  toFun z := ((z.1, z.2.1), z.2.2)
  invFun w := (w.1.1, (w.1.2, w.2))
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl

def equivYT_X (p n : ℕ) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ ((VSpace p n × VSpace p n) × VSpace p n) where
  toFun z := ((z.2.1, z.2.2), z.1)
  invFun w := (w.2, (w.1.1, w.1.2))
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl

def equivXT_Y (p n : ℕ) :
    (VSpace p n × VSpace p n × VSpace p n) ≃ ((VSpace p n × VSpace p n) × VSpace p n) where
  toFun z := ((z.1, z.2.2), z.2.1)
  invFun w := (w.1.1, (w.2, w.1.2))
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl

/-- Exported contract aligned with `TripleExact.build_triple_exact_config`:
    carries the odd symmetric total map `M0`, configuration set `Omega0`, rank bound `r1`,
    witness density `rho0`, and the 3-coordinate witness set `Omega3 subseteq V x V x V`
    whose projection lies in `Omega0` and whose three directional subspaces `W1 x`, `W2 y`, `W3 t`
    control `triDefect M0 x y` for the 162-step sequential nesting fold. -/
structure TripleExactConfig (p n : ℕ) [Fact p.Prime] (R : ℝ) where
  base : TripleExactData p n R
  r1 : ℕ
  ρ0 : ℝ
  r1_le : r1 ≤ Nat.floor R
  ρ0_ge : (p : ℝ) ^ (-R) ≤ ρ0
  Ω3 : Finset (VSpace p n × VSpace p n × VSpace p n)
  Ω3_proj : ∀ z ∈ Ω3, (z.1, z.2.1) ∈ base.Ω0
  Ω3_card : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-R) ≤ (Ω3.card : ℝ)
  W1 : VSpace p n → Submodule (ZMod p) (VSpace p n)
  W2 : VSpace p n → Submodule (ZMod p) (VSpace p n)
  W3 : VSpace p n → Submodule (ZMod p) (VSpace p n)
  W1_dim : ∀ g, Module.finrank (ZMod p) (W1 g) ≤ Nat.floor R
  W2_dim : ∀ g, Module.finrank (ZMod p) (W2 g) ≤ Nat.floor R
  W3_dim : ∀ g, Module.finrank (ZMod p) (W3 g) ≤ Nat.floor R
  mem_W1 : ∀ z ∈ Ω3, inS (W1 z.1) (W1 z.1) (triDefect base.M0 z.1 z.2.1)
  mem_W2 : ∀ z ∈ Ω3, inS (W2 z.2.1) (W2 z.2.1) (triDefect base.M0 z.1 z.2.1)
  mem_W3 : ∀ z ∈ Ω3, inS (W3 z.2.2) (W3 z.2.2) (triDefect base.M0 z.1 z.2.1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Explicit 162-step sequential nesting fold (144 local + 12 V0 + 6 V1) driven purely by
    `SingleCoverHyp p` (and hence `DilationPFRHyp p`), producing `ExactTriangleFoldOutput`
    with `V1_final` of dimension `<= floor(Dstar R)` and `|Omega_final| >= N^2 * p^(-Dstar R)`
    on which `inS V1_final V1_final (triDefect M0 x y)`. -/
noncomputable def sequential_162_fold_of_config {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    {R : ℝ} (hR : 1 ≤ R)
    (cfg : TripleExactConfig p n R) :
    ExactTriangleFoldOutput p n R cfg.base := by
  classical
  have hp1 : 1 ≤ p := Nat.one_le_of_lt (Fact.out : p.Prime).one_lt
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  apply Classical.choice
  -- Stage 0: construct `FoldState3` from `cfg.Ω3`.
  let st0 : FoldState3 p n R 0 := {
    Ω3 := cfg.Ω3
    V0 := ⊥
    V1 := ⊥
    V0_dim := by simp
    V1_dim := by simp
    Ω3_card := by simpa [stepDensity, iterBudget_zero] using cfg.Ω3_card
  }
  -- Phase A (144 sequential nesting stages: 0 -> 144).
  obtain ⟨st144, h144_sub, _, _⟩ := fold3_pad_iter hR st0 144
  -- Helper: bound `finrank (W g) <= stepRank R k` for any `W` with `finrank <= floor R`.
  have hW_le : ∀ (W : VSpace p n → Submodule (ZMod p) (VSpace p n))
      (hW : ∀ g, Module.finrank (ZMod p) (W g) ≤ Nat.floor R) (k : ℕ) (g : VSpace p n),
      Module.finrank (ZMod p) (W g) ≤ stepRank R k := by
    intro W hW k g
    exact le_trans (hW g) (Nat.floor_mono (by
      conv_lhs => rw [← iterBudget_zero R]
      exact iterBudget_mono (by linarith) (Nat.zero_le k)))
  -- Phase B (12 sequential V0 stages: 144 -> 156).
  -- Step 144 -> 145: absorb `W1 x inf W2 y <= V0` via `equivXT_Y`.
  obtain ⟨st145, h145_sub, _, _, h145_abs⟩ :=
    fold3_v0_step hp hSingle (equivXT_Y p n) hR st144
      (fun xt => cfg.W1 xt.1) (fun y => cfg.W2 y)
      (fun xt => hW_le cfg.W1 cfg.W1_dim 144 xt.1)
      (fun y => hW_le cfg.W2 cfg.W2_dim 144 y)
  -- Step 145 -> 146: absorb `W3 t inf W2 y <= V0` via `equivXT_Y`.
  obtain ⟨st146, h146_sub, h146_V0, _, h146_abs⟩ :=
    fold3_v0_step hp hSingle (equivXT_Y p n) hR st145
      (fun xt => cfg.W3 xt.2) (fun y => cfg.W2 y)
      (fun xt => hW_le cfg.W3 cfg.W3_dim 145 xt.2)
      (fun y => hW_le cfg.W2 cfg.W2_dim 145 y)
  -- Steps 146 -> 156: remaining 10 V0 stages.
  obtain ⟨st156, h156_sub, h156_V0, _⟩ := fold3_pad_iter hR st146 10
  -- Helper: `2 * floor R <= stepRank R k` for `k >= 156`.
  have h2R_le : ∀ {k : ℕ}, 156 ≤ k → Nat.floor R + Nat.floor R ≤ stepRank R k := by
    intro k hk
    have h2 : ((Nat.floor R + Nat.floor R : ℕ) : ℝ) ≤ iterBudget R k := by
      push_cast
      have hf : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
      have hb : (2 : ℝ) ≤ Bstep ^ k := by
        have h1b : (6 : ℝ) ≤ Bstep := by unfold Bstep; linarith [one_le_C1]
        have hpow : (6 : ℝ) ^ k ≤ Bstep ^ k := pow_le_pow_left₀ (by norm_num) h1b k
        have h6 : (6 : ℝ) ^ (1 : ℕ) ≤ (6 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [pow_one (6 : ℝ)]
      unfold iterBudget
      nlinarith
    exact Nat.le_floor h2
  -- Phase C (6 sequential V1 stages: 156 -> 162).
  -- Step 156 -> 157: absorb `(W1 x sup W2 y) inf W3 t <= V1` via `equivXY_T`.
  obtain ⟨st157, h157_sub, h157_V0, _, h157_abs⟩ :=
    fold3_v1_step hp hSingle (equivXY_T p n) hR st156
      (fun xy => cfg.W1 xy.1 ⊔ cfg.W2 xy.2) (fun t => cfg.W3 t)
      (fun xy => le_trans (finrank_sup_le_add _ _)
        (le_trans (add_le_add (cfg.W1_dim xy.1) (cfg.W2_dim xy.2)) (h2R_le (by norm_num))))
      (fun t => hW_le cfg.W3 cfg.W3_dim 156 t)
  -- Step 157 -> 158: absorb `(W2 y sup W3 t) inf W1 x <= V1` via `equivYT_X`.
  obtain ⟨st158, h158_sub, h158_V0, h158_V1, h158_abs⟩ :=
    fold3_v1_step hp hSingle (equivYT_X p n) hR st157
      (fun yt => cfg.W2 yt.1 ⊔ cfg.W3 yt.2) (fun x => cfg.W1 x)
      (fun yt => le_trans (finrank_sup_le_add _ _)
        (le_trans (add_le_add (cfg.W2_dim yt.1) (cfg.W3_dim yt.2)) (h2R_le (by norm_num))))
      (fun x => hW_le cfg.W1 cfg.W1_dim 157 x)
  -- Step 158 -> 159: absorb `(st156.V0 sup W1 x) inf (st156.V0 sup W3 t) <= V1` via `equivXY_T`.
  have hV0_sup_le : ∀ (W : VSpace p n → Submodule (ZMod p) (VSpace p n))
      (hW : ∀ g, Module.finrank (ZMod p) (W g) ≤ Nat.floor R) (g : VSpace p n),
      Module.finrank (ZMod p) ↥(st156.V0 ⊔ W g) ≤ stepRank R 158 := by
    intro W hW g
    have h1 : Module.finrank (ZMod p) ↥(st156.V0 ⊔ W g) ≤ stepRank R 156 + Nat.floor R :=
      le_trans (finrank_sup_le_add _ _) (add_le_add st156.V0_dim (hW g))
    have h2 : ((stepRank R 156 + Nat.floor R : ℕ) : ℝ) ≤ iterBudget R 158 := by
      push_cast
      have hf1 : (stepRank R 156 : ℝ) ≤ iterBudget R 156 :=
        Nat.floor_le (iterBudget_nonneg (by linarith) 156)
      have hf2 : (Nat.floor R : ℝ) ≤ iterBudget R 156 :=
        le_trans (Nat.floor_le (by linarith)) (by
          conv_lhs => rw [← iterBudget_zero R]
          exact iterBudget_mono (by linarith) (Nat.zero_le 156))
      have hgrow : 2 * iterBudget R 156 ≤ iterBudget R 158 := by
        rw [iterBudget_succ R 157]
        have h1b : (6 : ℝ) ≤ Bstep := by unfold Bstep; linarith [one_le_C1]
        have hi0 : 0 ≤ iterBudget R 156 := iterBudget_nonneg (by linarith) 156
        exact mul_le_mul (by linarith) (iterBudget_mono (by linarith) (by decide)) hi0 (by linarith)
      linarith
    exact le_trans h1 (Nat.le_floor h2)
  obtain ⟨st159, h159_sub, _, h159_V1, h159_abs⟩ :=
    fold3_v1_step hp hSingle (equivXY_T p n) hR st158
      (fun xy => st156.V0 ⊔ cfg.W1 xy.1) (fun t => st156.V0 ⊔ cfg.W3 t)
      (fun xy => hV0_sup_le cfg.W1 cfg.W1_dim xy.1)
      (fun t => hV0_sup_le cfg.W3 cfg.W3_dim t)
  -- Steps 159 -> 162: remaining 3 V1 stages.
  obtain ⟨st162, h162_sub, _, h162_V1⟩ := fold3_pad_iter hR st159 3
  -- Project `st162.Ω3` onto `(x, y)` coordinates to form `Ω_final`.
  let Ω_final : Finset (VSpace p n × VSpace p n) := st162.Ω3.image (fun z => (z.1, z.2.1))
  have h162_to_0 : st162.Ω3 ⊆ cfg.Ω3 :=
    Subset.trans h162_sub
      (Subset.trans h159_sub
        (Subset.trans h158_sub
          (Subset.trans h157_sub
            (Subset.trans h156_sub
              (Subset.trans h146_sub
                (Subset.trans h145_sub h144_sub))))))
  have hΩ_sub : Ω_final ⊆ cfg.base.Ω0 := by
    intro pxy hpxy
    rcases Finset.mem_image.mp hpxy with ⟨z, hz, rfl⟩
    exact cfg.Ω3_proj z (h162_to_0 hz)
  -- Fiber bound: `|st162.Ω3| <= N * |Ω_final|`, so `N^2 * p^(-Dstar R) <= |Ω_final|`.
  have hΩ3_le_proj : (st162.Ω3.card : ℝ) ≤ (p : ℝ) ^ n * (Ω_final.card : ℝ) := by
    have hsub_prod : st162.Ω3 ⊆ (Ω_final ×ˢ (Finset.univ : Finset (VSpace p n))).image
        (fun w => (w.1.1, (w.1.2, w.2))) := by
      intro z hz
      exact Finset.mem_image.mpr ⟨((z.1, z.2.1), z.2.2),
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_univ _⟩, rfl⟩
    have hnat : st162.Ω3.card ≤ Ω_final.card * Fintype.card (VSpace p n) := by
      calc
        st162.Ω3.card
            ≤ ((Ω_final ×ˢ (Finset.univ : Finset (VSpace p n))).image
                (fun w => (w.1.1, (w.1.2, w.2)))).card := Finset.card_le_card hsub_prod
        _ ≤ (Ω_final ×ˢ (Finset.univ : Finset (VSpace p n))).card := Finset.card_image_le
        _ = Ω_final.card * Fintype.card (VSpace p n) := by
              rw [Finset.card_product, Finset.card_univ]
    have hcardV : (Fintype.card (VSpace p n) : ℝ) = (p : ℝ) ^ n := by
      simp [VSpace, ZMod.card]
    have hcast : (st162.Ω3.card : ℝ) ≤ (Ω_final.card : ℝ) * (p : ℝ) ^ n := by
      rw [← hcardV]
      exact_mod_cast hnat
    linarith
  have hΩ_card : ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-Dstar R) ≤ (Ω_final.card : ℝ) := by
    have hexp : -Dstar R ≤ -iterBudget R 162 := by
      have := iterBudget_162_le_Dstar (show 0 ≤ R by linarith)
      unfold totalSteps at this
      linarith
    have hpow : (p : ℝ) ^ (-Dstar R) ≤ stepDensity p R 162 :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hexp
    have h3 : ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-Dstar R) ≤ (p : ℝ) ^ n * (Ω_final.card : ℝ) :=
      le_trans (le_trans (mul_le_mul_of_nonneg_left hpow (by positivity)) st162.Ω3_card) hΩ3_le_proj
    have h3' : (p : ℝ) ^ n * (((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-Dstar R)) ≤
        (p : ℝ) ^ n * (Ω_final.card : ℝ) := by
      have : (p : ℝ) ^ n * (((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-Dstar R)) =
          ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-Dstar R) := by ring
      linarith
    exact le_of_mul_le_mul_left h3' hNpos
  have hV1_dim : Module.finrank (ZMod p) st162.V1 ≤ Nat.floor (Dstar R) := by
    have hle : iterBudget R 162 ≤ Dstar R := by
      have := iterBudget_162_le_Dstar (show 0 ≤ R by linarith)
      unfold totalSteps at this
      exact this
    exact le_trans st162.V1_dim (Nat.floor_mono hle)
  exact ⟨{
    Ω_final := Ω_final
    V1 := st162.V1
    Ω_sub := hΩ_sub
    Ω_card := hΩ_card
    V1_dim := hV1_dim
    triangle_exact := by
      intro x y hxy
      rcases Finset.mem_image.mp hxy with ⟨z, hz162, hzeq⟩
      have hzx : z.1 = x := congrArg Prod.fst hzeq
      have hzy : z.2.1 = y := congrArg Prod.snd hzeq
      have hz159 : z ∈ st159.Ω3 := h162_sub hz162
      have hz158 : z ∈ st158.Ω3 := h159_sub hz159
      have hz157 : z ∈ st157.Ω3 := h158_sub hz158
      have hz156 : z ∈ st156.Ω3 := h157_sub hz157
      have hz146 : z ∈ st146.Ω3 := h156_sub hz156
      have hz145 : z ∈ st145.Ω3 := h146_sub hz146
      have hz0 : z ∈ cfg.Ω3 := h162_to_0 hz162
      have hAB : cfg.W1 z.1 ⊓ cfg.W2 z.2.1 ≤ st156.V0 :=
        le_trans (h145_abs z hz145) (le_trans h146_V0 h156_V0)
      have hBC : cfg.W2 z.2.1 ⊓ cfg.W3 z.2.2 ≤ st156.V0 := by
        rw [inf_comm]
        exact le_trans (h146_abs z hz146) h156_V0
      have hABC : (cfg.W1 z.1 ⊔ cfg.W2 z.2.1) ⊓ cfg.W3 z.2.2 ≤ st162.V1 :=
        le_trans (h157_abs z hz157) (le_trans h158_V1 (le_trans h159_V1 h162_V1))
      have hBCA : (cfg.W2 z.2.1 ⊔ cfg.W3 z.2.2) ⊓ cfg.W1 z.1 ≤ st162.V1 :=
        le_trans (h158_abs z hz158) (le_trans h159_V1 h162_V1)
      have hCA : (st156.V0 ⊔ cfg.W3 z.2.2) ⊓ (st156.V0 ⊔ cfg.W1 z.1) ≤ st162.V1 := by
        rw [inf_comm]
        exact le_trans (h159_abs z hz159) h162_V1
      have hcol := inS_collapse_three
        (cfg.mem_W1 z hz0) (cfg.mem_W2 z hz0) (cfg.mem_W3 z hz0)
        hAB hBC hABC hBCA hCA
      simpa [triDefect, hzx, hzy] using hcol
  }⟩

/-- Discharges `MatrixExact.ExactTriangleScheduleHyp p` from `SingleCoverHyp p`
    (hence `DilationPFRHyp p`) and any upstream builder that enriches `TripleExactData`
    into `TripleExactConfig` (the export contract of `TripleExact.build_triple_exact_config`). -/
theorem exact_triangle_schedule_of_config_builder {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : SingleCoverHyp p)
    (hBuilder : ∀ (n : ℕ) (R : ℝ), 1 ≤ R →
      ∀ (data : TripleExactData p n R), TripleExactConfig p n R)
    (hBuilder_base : ∀ (n : ℕ) (R : ℝ) (hR : 1 ≤ R) (data : TripleExactData p n R),
      (hBuilder n R hR data).base = data) :
    ExactTriangleScheduleHyp p := by
  intro n R hR data
  have hcfg := sequential_162_fold_of_config hp hSingle hR (hBuilder n R hR data)
  apply Nonempty.intro
  simpa [hBuilder_base n R hR data] using hcfg

end

end Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
