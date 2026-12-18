import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy

/-!
Module: SubspaceSelect (Section 2B.2 / U01-U05, Eqs. (7)-(8) of gpt_lean_blueprint.md).
Reuses PFRLogM.Dist, PFRLogM.H, PFRLogM.H_cond, PFRLogM.I_mut, PFRLogM.DKL from
Conjectures.BenGreen.U4Quadratic.Entropy, rescaled to base p.
Takes DilationPFR.dilation_invariant_pfr as an explicit hypothesis parameter.
-/

namespace Conjectures.BenGreen.U4Transfer.SubspaceSelect

noncomputable section

open Classical PFRLogM
open scoped BigOperators

/-! ## Constants and Base-p Entropy Rescaling -/

def B0 : ℝ := (2 : ℝ) ^ 200
def C0 : ℝ := 2 * (2 + 6 * B0) ^ 2

/-- Base-p logarithm log_p(x). -/
def logp (p : ℕ) (x : ℝ) : ℝ := Real.log x / Real.log (p : ℝ)

lemma log2_p_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.logb 2 (p : ℝ) := by
  unfold Real.logb
  exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) (Real.log_pos (by norm_num))

/-- Base-p Shannon entropy H_p(X) = H_2(X) / log_2(p). -/
def Hp {α : Type*} [Fintype α] (p : ℕ) (X : PFRLogM.Dist α) : ℝ :=
  H X / Real.logb 2 (p : ℝ)

/-- Base-p conditional entropy H_p(X | Y). -/
def Hp_cond {α β : Type*} [Fintype α] [Fintype β] (p : ℕ) (μ : PFRLogM.Dist (α × β)) : ℝ :=
  H_cond μ / Real.logb 2 (p : ℝ)

/-- Base-p mutual information I_p(X : Y). -/
def Ip_mut {α β : Type*} [Fintype α] [Fintype β] (p : ℕ) (μ : PFRLogM.Dist (α × β)) : ℝ :=
  I_mut μ / Real.logb 2 (p : ℝ)

/-- Base-p KL divergence DKL_p(P ‖ Q). -/
def DKLp {α : Type*} [Fintype α] (p : ℕ) (P Q : PFRLogM.Dist α) : ℝ :=
  DKL P Q / Real.logb 2 (p : ℝ)

/-- Base-p entropic Ruzsa distance d_p(X, Y). -/
def ruzsaDistP {G : Type*} [AddCommGroup G] [Fintype G] (p : ℕ) (X Y : PFRLogM.Dist G) : ℝ :=
  Hp p ((X.prod Y).map (fun xy => xy.1 - xy.2)) - (Hp p X + Hp p Y) / 2

private lemma subspace_nonempty {p : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (W : Submodule (ZMod p) G) : (Finset.univ.filter (fun x : G => x ∈ W)).Nonempty :=
  ⟨0, by simp⟩

/-- Uniform distribution on a subspace W ≤ G. -/
def uniformSubspace {p : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (W : Submodule (ZMod p) G) : PFRLogM.Dist G :=
  Dist.uniform (Finset.univ.filter (fun x : G => x ∈ W)) (subspace_nonempty W)

lemma Hp_uniformSubspace {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (W : Submodule (ZMod p) G) :
    Hp p (uniformSubspace W) = (Module.finrank (ZMod p) W : ℝ) := by
  unfold Hp uniformSubspace
  rw [H_uniform]
  have hcard : (Finset.univ.filter (fun x : G => x ∈ W)).card = p ^ Module.finrank (ZMod p) W := by
    have h1 : (Finset.univ.filter (fun x : G => x ∈ W)).card = Fintype.card W := by
      rw [Fintype.card_subtype]
    rw [h1, Module.card_eq_pow_finrank (K := ZMod p) (V := W), ZMod.card]
  rw [hcard]
  push_cast
  rw [logb2_pow, mul_div_cancel_right₀ _ (log2_p_pos hp).ne']

/-- Explicit interface for Lemma I (Dilation-Invariant Entropic PFR) from DilationPFR.lean. -/
def DilationPFRHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (X0 : PFRLogM.Dist G),
    (∀ a : ZMod p, a ≠ 0 → X0.map (fun x => a • x) = X0) →
    ∃ W : Submodule (ZMod p) G,
      ruzsaDistP p X0 (uniformSubspace W) ≤ B0 * ruzsaDistP p X0 X0

/-! ## U01-U02: Random Subspace Mixture and Entropic BSG -/

section SubspaceMixture

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]

/-- Joint distribution of (V, (X1, X2)) where V ~ ν and X1, X2 are i.i.d. uniform on V. -/
def subspacePairJoint (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    PFRLogM.Dist (Submodule (ZMod p) G × (G × G)) :=
  (Dist.jointOfCond ν (fun V => (uniformSubspace V).prod (uniformSubspace V))).swap

/-- Marginal distribution of a single sample X1 from a random subspace V ~ ν. -/
def subspaceSample (ν : PFRLogM.Dist (Submodule (ZMod p) G)) : PFRLogM.Dist G :=
  (subspacePairJoint ν).map (fun vxy => vxy.2.1)

private lemma pair_mix (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.2)) =
    Dist.mix ν (fun V => (uniformSubspace V).prod (uniformSubspace V)) := by
  rw [show (fun vxy : Submodule (ZMod p) G × (G × G) => (vxy.2.1,vxy.2.2)) = Prod.snd from rfl,
      Dist.map_snd_eq_snd, subspacePairJoint, Dist.swap_snd, Dist.jointOfCond_fst]

private lemma sample_mix (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    subspaceSample ν = Dist.mix ν uniformSubspace := by
  have h := congrArg (fun d : PFRLogM.Dist (G × G) => d.map Prod.fst) (pair_mix ν)
  rw [Dist.map_comp, Dist.mix_map] at h
  simp only [Dist.map_fst_eq_fst,Dist.prod_fst] at h
  exact h

/-- U01: Sum distribution Z = X1 + X2 has the same joint law with X1 as (X1, X2). -/
lemma subspace_sum_pair_eq (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2)) =
      (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.2)) := by
  let e : G × G ≃ G × G :=
    ⟨fun u => (u.1,u.1+u.2), fun u => (u.1,u.2-u.1),
      fun u => by simp, fun u => by simp⟩
  rw [show (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2)) =
      ((subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.2))).map e by
        rw [Dist.map_comp]; rfl, pair_mix, Dist.mix_map]
  apply congrArg (Dist.mix ν)
  funext V
  apply PFRLogM.Dist.ext
  rintro ⟨x,z⟩
  rw [Dist.map_p_equiv]
  change (uniformSubspace V).p x * (uniformSubspace V).p (z - x) =
    (uniformSubspace V).p x * (uniformSubspace V).p z

  -- If x ∈ V then z - x ∈ V ↔ z ∈ V, so uniformSubspace V gives the same mass
  by_cases hx : x ∈ V
  · have hiff : z - x ∈ V ↔ z ∈ V := by
      constructor
      · intro h; have := V.add_mem h hx; rwa [sub_add_cancel] at this
      · intro h; exact V.sub_mem h hx
    simp only [uniformSubspace, Dist.uniform_p, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hz : z ∈ V
    · simp [hx, hz, hiff.mpr hz]
    · simp [hx, hz, mt hiff.mp hz]
  · simp [uniformSubspace, Dist.uniform_p, hx]

/-- U01: Conditioning (X1, Z) on Z = z produces a dilation-invariant distribution on G. -/
lemma cond_on_sum_dilation_invariant (ν : PFRLogM.Dist (Submodule (ZMod p) G)) (z : G)
    (hz : 0 < ((subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))).snd.p z)
    (a : ZMod p) (ha : a ≠ 0) :
    (((subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))).condFst z).map (fun x => a • x) =
      ((subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))).condFst z := by
  let μ := (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))
  let e : G ≃ G :=
    ⟨fun x => a • x, fun x => a⁻¹ • x,
      fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha, one_smul],
      fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha, one_smul]⟩
  apply PFRLogM.Dist.ext
  intro x
  change ((μ.condFst z).map e).p x = (μ.condFst z).p x
  rw [Dist.map_p_equiv, Dist.condFst_p_of_pos hz, Dist.condFst_p_of_pos hz]
  apply congrArg (fun t : ℝ => t / μ.snd.p z)
  have hμ : μ = Dist.mix ν (fun V => (uniformSubspace V).prod (uniformSubspace V)) :=
    (subspace_sum_pair_eq ν).trans (pair_mix ν)
  change μ.p (e.symm x,z) = μ.p (x,z)
  rw [hμ, Dist.mix_p, Dist.mix_p]
  refine Finset.sum_congr rfl (fun V _ => ?_)
  simp only [Dist.prod_p]

  simp only [e, Equiv.coe_fn_symm_mk, uniformSubspace, Dist.uniform_p, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hmem : a⁻¹ • x ∈ V ↔ x ∈ V := by
    constructor
    · intro hm; have := V.smul_mem a hm; rwa [smul_smul, mul_inv_cancel₀ ha, one_smul] at this
    · intro hm; exact V.smul_mem a⁻¹ hm
  by_cases hx : x ∈ V
  · simp [hx, hmem.mpr hx]
  · simp [hx, mt hmem.mp hx]

set_option maxHeartbeats 1200000 in
/-- U02: Finite entropic BSG for (X1, X2) with Z = X1 + X2:
    E_z d_p(X1 | Z=z, X1 | Z=z) ≤ 3 I_p(X1 : X2). -/
lemma entropic_bsg_subspace (hp : 2 ≤ p) (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    let μ := (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.1 + vxy.2.2))
    let pairXY := (subspacePairJoint ν).map (fun vxy => (vxy.2.1, vxy.2.2))
    ∑ z : G, μ.snd.p z * ruzsaDistP p (μ.condFst z) (μ.condFst z) ≤ 3 * Ip_mut p pairXY := by
  intro μ pairXY
  have hlogp_pos := log2_p_pos hp
  have he : μ = pairXY := subspace_sum_pair_eq ν
  have hH_Y : H pairXY.snd = H pairXY.fst := by
    have hs : pairXY.swap = pairXY := by
      unfold pairXY
      rw [pair_mix]
      apply PFRLogM.Dist.ext
      rintro ⟨x,y⟩
      simp only [Dist.swap_p,Dist.mix_p,Dist.prod_p,mul_comm]
    rw [← Dist.swap_fst, hs]
  have hH_Z : H μ.snd = H pairXY.fst := by rw [he,hH_Y]
  let kop := μ.condIndepCopy
  let d := fun w : (G × G) × G => w.1.1 - w.1.2
  let u := fun w : (G × G) × G => w.1
  let v := fun w : (G × G) × G => (w.2-w.1.2,w.2-w.1.1)
  have hsub := H_submodularity_map kop u v d
  have ht : H (kop.map (fun w => ((u w,v w),d w))) = H kop := by
    apply H_map_injective
    rintro ⟨x,z⟩ ⟨y,w⟩ h
    simp only [u,v,Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1, _⟩,_⟩ := h
    rw [sub_left_inj.mp h1]
  have hx : μ.map Prod.fst = pairXY.fst := by rw [he,Dist.map_fst_eq_fst]
  have hy : μ.map (fun x => x.2 - x.1) = pairXY.snd := by
    unfold μ pairXY
    rw [Dist.map_comp, ← Dist.map_snd_eq_snd,Dist.map_comp]
    simp [Function.comp_def]
  have hproj (i : G × G → G) (j : G × G → G)
      (hi : kop.map (fun w => (i w.1,w.2)) = μ) :
      kop.map (fun w => j (i w.1,w.2)) = μ.map j := by
    rw [← hi,Dist.map_comp]; rfl
  have bound (f : (G × G) × G → G × G) (X : PFRLogM.Dist G)
      (hX : H X = H pairXY.fst) (h1 : kop.map (fun w => (f w).1) = X)
      (h2 : kop.map (fun w => (f w).2) = X)
      (hd : ∀ w, d w = (f w).1 - (f w).2) :
      H (kop.map (fun w => (f w,d w))) ≤ 2 * H pairXY.fst := by
    have hm : kop.map (fun w => (f w,d w)) =
        (kop.map f).map (fun z => (z,z.1-z.2)) := by
      rw [Dist.map_comp]
      congr 1
      funext w
      exact Prod.ext rfl (hd w)
    rw [hm,H_map_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have h := H_le_fst_add_snd (kop.map f)
    have hf : (kop.map f).fst = X := by rw [← Dist.map_fst_eq_fst,Dist.map_comp]; exact h1
    have hg : (kop.map f).snd = X := by rw [← Dist.map_snd_eq_snd,Dist.map_comp]; exact h2
    rw [hf,hg,hX] at h
    linarith only [h]
  have hu := bound u _ rfl
    ((hproj Prod.fst Prod.fst (Dist.condIndepCopy_map_fst μ)).trans hx)
    ((hproj Prod.snd Prod.fst (Dist.condIndepCopy_map_snd μ)).trans hx) (fun _ => rfl)
  have hv := bound v _ hH_Y
    ((hproj Prod.snd (fun x => x.2-x.1) (Dist.condIndepCopy_map_snd μ)).trans hy)
    ((hproj Prod.fst (fun x => x.2-x.1) (Dist.condIndepCopy_map_fst μ)).trans hy)
    (by intro w; simp only [v,d]; abel)
  rw [ht,show H kop = 2 * H μ - H μ.snd from H_condIndepCopy μ,hH_Z] at hsub
  let Z := kop.map (fun w => (d w,w.2))
  have hD_le : H_cond Z ≤ 5 * H pairXY.fst - 2 * H μ := by
    have h := H_cond_le Z
    have hf : Z.fst = kop.map d := by unfold Z; rw [← Dist.map_fst_eq_fst,Dist.map_comp]; rfl
    rw [hf] at h
    linarith only [h,hsub,hu,hv]
  have hcond_eq : H_cond Z = ∑ z : G, μ.snd.p z *
      H (((μ.condFst z).prod (μ.condFst z)).map (fun xy => xy.1 - xy.2)) := by
    have hs : Z.snd = μ.snd := by
      unfold Z
      rw [← Dist.map_snd_eq_snd,Dist.map_comp]
      exact (Dist.map_snd_eq_snd kop).trans (Dist.condIndepCopy_snd μ)
    rw [H_cond,hs]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : 0 < μ.snd.p z
    · have hc : Z.condFst z = (kop.condFst z).map (fun xy => xy.1 - xy.2) :=
        Dist.condFst_map_left kop (fun xy => xy.1 - xy.2) z
      rw [hc,show kop.condFst z = _ from Dist.condIndepCopy_condFst_of_pos μ hz]
    · rw [le_antisymm (not_lt.mp hz) (μ.snd.nonneg z),zero_mul,zero_mul]

  -- Combine into base-2 inequality and divide by log_2(p) > 0
  have hI_eq : I_mut pairXY = 2 * H pairXY.fst - H μ := by
    unfold I_mut
    rw [hH_Y,he]
    ring
  have hbase2 : ∑ z : G, μ.snd.p z *
      (H (((μ.condFst z).prod (μ.condFst z)).map (fun xy => xy.1 - xy.2)) - H (μ.condFst z)) ≤
      3 * I_mut pairXY := by
    have hsum_sub : ∑ z : G, μ.snd.p z *
        (H (((μ.condFst z).prod (μ.condFst z)).map (fun xy => xy.1 - xy.2)) - H (μ.condFst z)) =
        H_cond Z - H_cond μ := by
      rw [hcond_eq, H_cond, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [hsum_sub,H_cond_eq_sub μ,hH_Z,hI_eq]
    linarith only [hD_le]

  have hrew : ∑ z : G, μ.snd.p z * ruzsaDistP p (μ.condFst z) (μ.condFst z) =
      (∑ z : G, μ.snd.p z *
        (H (((μ.condFst z).prod (μ.condFst z)).map (fun xy => xy.1 - xy.2)) - H (μ.condFst z))) /
        Real.logb 2 (p : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    unfold ruzsaDistP Hp
    ring
  rw [hrew, Ip_mut, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbase2 hlogp_pos.le

end SubspaceMixture

/-! ## U03-U05: Inductive Subspace Selection (Eq. 7) and Intersection Cover (Eq. 8) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- U03-U04 (Eq. 7): Clean threshold induction carrying strict probability positivity 0 < Pr(U ≤ W). -/
lemma subspace_cover_of_step {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hH_le_half : ∀ {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (ν : PFRLogM.Dist (Submodule (ZMod p) G)),
      Hp p (subspaceSample ν) ≤ 1 / 2 →
      ∃ W : Submodule (ZMod p) G,
        0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U ∧
        (Module.finrank (ZMod p) W : ℝ) -
          logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U) ≤
          C0 * Hp p (subspaceSample ν))
    (hStep : ∀ {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (ν : PFRLogM.Dist (Submodule (ZMod p) G)),
      1 / 2 < Hp p (subspaceSample ν) →
      ∃ (W₀ : Submodule (ZMod p) G) (qProb : ℝ)
        (ν' : PFRLogM.Dist (Submodule (ZMod p) (G ⧸ W₀))),
        0 < qProb ∧
        (∀ W' : Submodule (ZMod p) (G ⧸ W₀),
          qProb * (∑ U' ∈ Finset.univ.filter (fun U' => U' ≤ W'), ν'.p U') ≤
            ∑ U ∈ Finset.univ.filter (fun U => U ≤ W'.comap W₀.mkQ), ν.p U) ∧
        Hp p (subspaceSample ν') +
          C0⁻¹ * ((Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb) ≤
          (1 - C0⁻¹) * Hp p (subspaceSample ν))
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (ν : PFRLogM.Dist (Submodule (ZMod p) G)) :
    ∃ W : Submodule (ZMod p) G,
      0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U ∧
      (Module.finrank (ZMod p) W : ℝ) -
        logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U) ≤
        C0 * Hp p (subspaceSample ν) := by
  have hC0_pos : 0 < C0 := by unfold C0 B0; positivity
  have hC0_gt1 : 1 < C0 := by
    have h200 : (1 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ) := one_le_pow₀ (by norm_num)
    unfold C0 B0
    nlinarith
  have h1m_pos : 0 < 1 - C0⁻¹ := by
    have : C0⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC0_gt1
    linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hind : ∀ (k : ℕ) {G' : Type} [AddCommGroup G'] [Module (ZMod p) G'] [Fintype G']
      (ν₀ : PFRLogM.Dist (Submodule (ZMod p) G')),
      Hp p (subspaceSample ν₀) ≤ (1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-(k : ℤ)) →
      ∃ W : Submodule (ZMod p) G',
        0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν₀.p U ∧
        (Module.finrank (ZMod p) W : ℝ) -
          logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν₀.p U) ≤
          C0 * Hp p (subspaceSample ν₀) := by
    intro k
    induction k with
    | zero =>
      intro G' _ _ _ ν₀ hH
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hH
      exact hH_le_half ν₀ hH
    | succ k ih =>
      intro G' _ _ _ ν₀ hH
      by_cases hbase : Hp p (subspaceSample ν₀) ≤ 1 / 2
      · exact hH_le_half ν₀ hbase
      · push Not at hbase
        obtain ⟨W₀, qProb, ν', hq_pos, hpull, hdec⟩ := hStep ν₀ hbase
        have htop := hpull ⊤
        have h1 : ∑ U' ∈ Finset.univ.filter (fun U' : Submodule (ZMod p) (G' ⧸ W₀) => U' ≤ ⊤), ν'.p U' = 1 := by
          simp [ν'.sum_eq_one]
        have h2 : ∑ U ∈ Finset.univ.filter (fun U : Submodule (ZMod p) G' => U ≤ (⊤ : Submodule (ZMod p) (G' ⧸ W₀)).comap W₀.mkQ), ν₀.p U = 1 := by
          simp [ν₀.sum_eq_one]
        rw [h1, h2, mul_one] at htop
        have hterm_nonneg : 0 ≤ (Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb := by
          have hlog_le : logp p qProb ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq_pos.le htop) hlogp_pos.le
          have hdim_nn : (0 : ℝ) ≤ (Module.finrank (ZMod p) W₀ : ℝ) := Nat.cast_nonneg _
          linarith
        have hH'_le : Hp p (subspaceSample ν') ≤ (1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-(k : ℤ)) := by
          have hstep1 : Hp p (subspaceSample ν') ≤ (1 - C0⁻¹) * Hp p (subspaceSample ν₀) := by
            have : 0 ≤ C0⁻¹ * ((Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb) :=
              mul_nonneg (inv_nonneg.mpr hC0_pos.le) hterm_nonneg
            linarith
          have hstep2 : (1 - C0⁻¹) * Hp p (subspaceSample ν₀) ≤
              (1 - C0⁻¹) * ((1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-((k + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hH h1m_pos.le
          have hpow : (1 - C0⁻¹) * ((1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-((k + 1 : ℕ) : ℤ))) =
              (1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-(k : ℤ)) := by
            have heq : (1 - C0⁻¹) * (1 - C0⁻¹) ^ (-((k + 1 : ℕ) : ℤ)) = (1 - C0⁻¹) ^ (-(k : ℤ)) := by
              rw [← zpow_one_add₀ h1m_pos.ne']
              congr 1; push_cast; omega
            linarith
          linarith
        obtain ⟨W', hW'_pos, hW'_bound⟩ := ih ν' hH'_le
        refine ⟨W'.comap W₀.mkQ, ?_, ?_⟩
        · exact lt_of_lt_of_le (mul_pos hq_pos hW'_pos) (hpull W')
        · have hdim_pull : (Module.finrank (ZMod p) (W'.comap W₀.mkQ) : ℝ) =
              (Module.finrank (ZMod p) W₀ : ℝ) + (Module.finrank (ZMod p) W' : ℝ) := by
            have hker : LinearMap.ker (W₀.mkQ.domRestrict (W'.comap W₀.mkQ)) =
                W₀.comap (W'.comap W₀.mkQ).subtype := by
              ext ⟨x, hx⟩; simp [Submodule.mkQ_apply]
            have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (W₀.mkQ.domRestrict (W'.comap W₀.mkQ))) =
                Module.finrank (ZMod p) W₀ := by
              rw [hker]
              have hle : W₀ ≤ W'.comap W₀.mkQ := by
                intro x hx
                have hh : W₀.mkQ x = 0 := by rwa [← LinearMap.mem_ker,Submodule.ker_mkQ]
                exact show W₀.mkQ x ∈ W' by rw [hh]; exact W'.zero_mem
              rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq_of_le]
              simpa using hle
            have hrng : LinearMap.range (W₀.mkQ.domRestrict (W'.comap W₀.mkQ)) = W' := by
              ext y
              constructor
              · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
              · intro hy
                obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W₀ y
                exact ⟨⟨x, hy⟩, rfl⟩
            have hrk := LinearMap.finrank_range_add_finrank_ker (W₀.mkQ.domRestrict (W'.comap W₀.mkQ))
            rw [hrng, hker_dim] at hrk
            exact_mod_cast (by omega : Module.finrank (ZMod p) (W'.comap W₀.mkQ) =
              Module.finrank (ZMod p) W₀ + Module.finrank (ZMod p) W')
          have hlog_pull : logp p qProb + logp p (∑ U' ∈ Finset.univ.filter (fun U' => U' ≤ W'), ν'.p U') ≤
              logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W'.comap W₀.mkQ), ν₀.p U) := by
            unfold logp
            rw [← add_div, ← Real.log_mul hq_pos.ne' hW'_pos.ne']
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (mul_pos hq_pos hW'_pos) (hpull W')) hlogp_pos.le
          have hmulC : C0 * Hp p (subspaceSample ν') +
              ((Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb) ≤
              (C0 - 1) * Hp p (subspaceSample ν₀) := by
            have := mul_le_mul_of_nonneg_left hdec hC0_pos.le
            have hsimp1 : C0 * (C0⁻¹ * ((Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb)) =
                (Module.finrank (ZMod p) W₀ : ℝ) - logp p qProb := by field_simp [hC0_pos.ne']
            have hsimp2 : C0 * (1 - C0⁻¹) = C0 - 1 := by field_simp [hC0_pos.ne']
            rw [mul_add,hsimp1,← mul_assoc,hsimp2] at this
            exact this
          have hH0_nn : 0 ≤ Hp p (subspaceSample ν₀) := div_nonneg (H_nonneg _) (log2_p_pos (by omega)).le
          linarith
  -- Choose k large enough by Bernoulli inequality so (1/2) * (1 - C0⁻¹)^(-k) ≥ Hp(subspaceSample ν)
  have h_inv_gt1 : 1 < (1 - C0⁻¹)⁻¹ := one_lt_inv_iff₀.mpr ⟨h1m_pos, by linarith [inv_pos.mpr hC0_pos]⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Hp p (subspaceSample ν)) h_inv_gt1
  have hbound : Hp p (subspaceSample ν) ≤ (1 / 2 : ℝ) * (1 - C0⁻¹) ^ (-(k : ℤ)) := by
    rw [zpow_neg,zpow_natCast,← inv_pow]
    linarith only [hk]

  exact hind k ν hbound

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- U04 base case: When H_p(X) ≤ 1/2, take W = ⊥ (zero subspace). -/
lemma subspace_cover_base_case {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (ν : PFRLogM.Dist (Submodule (ZMod p) G))
    (hH : Hp p (subspaceSample ν) ≤ 1 / 2) :
    ∃ W : Submodule (ZMod p) G,
      0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U ∧
      (Module.finrank (ZMod p) W : ℝ) -
        logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U) ≤
        C0 * Hp p (subspaceSample ν) := by
  use (⊥ : Submodule (ZMod p) G)
  -- Expected dimension E[dim V] = H_p(X | V) ≤ H_p(X) ≤ 1/2, so Pr(V = ⊥) ≥ 1 - H_p(X) ≥ 1/2 > 0
  have hEdim : ∑ V : Submodule (ZMod p) G, ν.p V * (Module.finrank (ZMod p) V : ℝ) ≤
      Hp p (subspaceSample ν) := by
    rw [sample_mix]
    have hl := H_mix_ge ν uniformSubspace
    apply le_trans _ (div_le_div_of_nonneg_right hl (log2_p_pos (p := p) (by omega)).le)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun V _ => le_of_eq ?_)
    rw [← Hp_uniformSubspace (by omega) V, Hp, mul_div_assoc]

  have hbot_prob : 1 - Hp p (subspaceSample ν) ≤ ∑ U ∈ Finset.univ.filter (fun U => U ≤ (⊥ : Submodule (ZMod p) G)), ν.p U := by
    have hfilt : Finset.univ.filter (fun U : Submodule (ZMod p) G => U ≤ ⊥) = {⊥} := by
      ext U; simp [le_bot_iff]
    rw [hfilt, Finset.sum_singleton]
    have hcomp : 1 - ν.p ⊥ = ∑ V ∈ Finset.univ.erase (⊥ : Submodule (ZMod p) G), ν.p V := by
      have := Finset.add_sum_erase Finset.univ ν.p (Finset.mem_univ (⊥ : Submodule (ZMod p) G))
      linarith [ν.sum_eq_one]
    have hle_dim : ∑ V ∈ Finset.univ.erase (⊥ : Submodule (ZMod p) G), ν.p V ≤
        ∑ V : Submodule (ZMod p) G, ν.p V * (Module.finrank (ZMod p) V : ℝ) := by
      calc ∑ V ∈ Finset.univ.erase (⊥ : Submodule (ZMod p) G), ν.p V
          ≤ ∑ V ∈ Finset.univ.erase (⊥ : Submodule (ZMod p) G), ν.p V * (Module.finrank (ZMod p) V : ℝ) := by
            refine Finset.sum_le_sum (fun V hV => ?_)
            have hne : V ≠ ⊥ := (Finset.mem_erase.mp hV).1
            have hdim1 : (1 : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) := by
              have hpos : 0 < Module.finrank (ZMod p) V := by
                by_contra h0
                have hzero : Module.finrank (ZMod p) V = 0 := Nat.eq_zero_of_not_pos h0
                exact hne (Submodule.finrank_eq_zero.mp hzero)
              exact_mod_cast (show 1 ≤ Module.finrank (ZMod p) V by omega)
            nlinarith [ν.nonneg V]
        _ ≤ ∑ V : Submodule (ZMod p) G, ν.p V * (Module.finrank (ZMod p) V : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun V _ _ => mul_nonneg (ν.nonneg V) (Nat.cast_nonneg _))
    linarith
  constructor
  · linarith
  · have hbot_dim : (Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) G) : ℝ) = 0 := by simp
    rw [hbot_dim, zero_sub]
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have h1m_pos : 0 < 1 - Hp p (subspaceSample ν) := by linarith
    -- For 0 ≤ t ≤ 1/2: -log(1 - t) ≤ 2 t, and log p ≥ log 5 > 1, so -log_p(1 - t) ≤ 2 t ≤ C0 * t
    have hlog_neg : -Real.log (1 - Hp p (subspaceSample ν)) ≤ 2 * Hp p (subspaceSample ν) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - Hp p (subspaceSample ν))⁻¹ - 1 ≤ 2 * Hp p (subspaceSample ν) := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1m_pos]
        have hnn : 0 ≤ Hp p (subspaceSample ν) := div_nonneg (H_nonneg _) (log2_p_pos (by omega)).le
        nlinarith
      linarith
    have hlogp_gt1 : 1 ≤ Real.log (p : ℝ) := by
      have h3 : Real.exp 1 ≤ (p : ℝ) := by
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hp5 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hmono : -logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ (⊥ : Submodule (ZMod p) G)), ν.p U) ≤
        -logp p (1 - Hp p (subspaceSample ν)) := by
      unfold logp
      rw [← neg_div, ← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h1m_pos hbot_prob)) hlogp_pos.le
    have hdiv_le : -logp p (1 - Hp p (subspaceSample ν)) ≤ 2 * Hp p (subspaceSample ν) := by
      unfold logp
      rw [← neg_div, div_le_iff₀ hlogp_pos]
      have hnn : 0 ≤ Hp p (subspaceSample ν) := div_nonneg (H_nonneg _) (log2_p_pos (by omega)).le
      nlinarith
    have hC0_ge2 : (2 : ℝ) ≤ C0 := by
      have h200 : (1 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ) := one_le_pow₀ (by norm_num)
      unfold C0 B0
      nlinarith
    have hnn : 0 ≤ Hp p (subspaceSample ν) := div_nonneg (H_nonneg _) (log2_p_pos (by omega)).le
    nlinarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- U05 (Eq. 8): Conditioning an independent pair (U, V) on an event E of probability ρ = p^(-d)
    yields a subspace W of dim ≤ C0(r + s + d) covering U ∩ V with mass ≥ ρ * p^(-C0(r + s + d)). -/
theorem subspace_inter_cover_of_single {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hSingle : ∀ {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (ν : PFRLogM.Dist (Submodule (ZMod p) G)),
      ∃ W : Submodule (ZMod p) G,
        0 < ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U ∧
        (Module.finrank (ZMod p) W : ℝ) -
          logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν.p U) ≤
          C0 * Hp p (subspaceSample ν))
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (νU νV : PFRLogM.Dist (Submodule (ZMod p) G))
    (r s : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hr : ∀ U, 0 < νU.p U → Module.finrank (ZMod p) U ≤ r)
    (hs : ∀ V, 0 < νV.p V → Module.finrank (ZMod p) V ≤ s)
    (E : Finset (Submodule (ZMod p) G × Submodule (ZMod p) G))
    (hE_prob : (p : ℝ) ^ (-d) ≤ ∑ uv ∈ E, (νU.prod νV).p uv) :
    ∃ W : Submodule (ZMod p) G,
      (Module.finrank (ZMod p) W : ℝ) ≤ C0 * ((r : ℝ) + (s : ℝ) + d) ∧
      (∑ uv ∈ E, (νU.prod νV).p uv) * (p : ℝ) ^ (-(C0 * ((r : ℝ) + (s : ℝ) + d))) ≤
        ∑ uv ∈ E.filter (fun uv => uv.1 ⊓ uv.2 ≤ W), (νU.prod νV).p uv := by
  set ρ : ℝ := ∑ uv ∈ E, (νU.prod νV).p uv
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hE_prob
  -- Define conditional distribution μE of (U, V) given E
  let μE : PFRLogM.Dist (Submodule (ZMod p) G × Submodule (ZMod p) G) :=
    { p := fun uv => if uv ∈ E then (νU.prod νV).p uv / ρ else 0
      nonneg := fun uv => by
        split_ifs
        · exact div_nonneg ((νU.prod νV).nonneg uv) hρ_pos.le
        · exact le_rfl
      sum_eq_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hρ_pos.ne'] }
  -- Bound I_p(U : V | E) ≤ DKL_p(μE ‖ νU ⊗ νV) ≤ -log_p(ρ) ≤ d
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog2p_pos : 0 < Real.logb 2 (p : ℝ) := log2_p_pos (by omega)
  have hI_le_d : Ip_mut p μE ≤ d := by
    by_cases hzero : Ip_mut p μE ≤ 0
    · exact hzero.trans hd
    have hac : AbsCont μE (νU.prod νV) := by
      intro uv huv
      simp only [μE] at huv
      split_ifs at huv with hmem
      · exact (div_pos_iff_of_pos_right hρ_pos).mp huv
      · linarith
    have hDKL_le : DKLp p μE (νU.prod νV) ≤ d := by
      unfold DKLp DKL
      have hterm : ∀ uv : Submodule (ZMod p) G × Submodule (ZMod p) G,
          μE.p uv * Real.logb 2 (μE.p uv / (νU.prod νV).p uv) =
          μE.p uv * Real.logb 2 (1 / ρ) := by
        intro uv
        by_cases huv : 0 < μE.p uv
        · have hmem : uv ∈ E := by
            by_contra hnot; simp [μE, hnot] at huv
          have hpos2 : 0 < (νU.prod νV).p uv := hac uv huv
          have hratio : μE.p uv / (νU.prod νV).p uv = 1 / ρ := by
            simp only [μE, hmem, ↓reduceIte]
            field_simp [hpos2.ne', hρ_pos.ne']
          rw [hratio]
        · have h0 : μE.p uv = 0 := le_antisymm (not_lt.mp huv) (μE.nonneg uv)
          simp [h0]
      simp_rw [hterm, ← Finset.sum_mul, μE.sum_eq_one, one_mul]
      have hlog_eq : Real.logb 2 (1 / ρ) / Real.logb 2 (p : ℝ) = -logp p ρ := by
        unfold Real.logb logp
        rw [Real.log_div one_ne_zero hρ_pos.ne', Real.log_one, zero_sub]
        have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        field_simp [hl2, hlogp_pos.ne']
      rw [hlog_eq]
      have hle_log : -d ≤ logp p ρ := by
        unfold logp
        rw [le_div_iff₀ hlogp_pos]
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hE_prob
        rw [Real.log_rpow (by exact_mod_cast (Fact.out : p.Prime).pos)] at h1
        linarith
      linarith
    -- I_mut μE ≤ DKL μE (νU.prod νV) since DKL(μE ‖ νU ⊗ νV) = I_mut μE + DKL(μE.fst ‖ νU) + DKL(μE.snd ‖ νV)
    have hI_le_DKL : I_mut μE ≤ DKL μE (νU.prod νV) := by
      have hac1 : AbsCont μE.fst νU := by
        intro U hU
        by_contra h0
        have hU0 : νU.p U = 0 := le_antisymm (not_lt.mp h0) (νU.nonneg U)
        have hsum0 : ∑ V : Submodule (ZMod p) G, μE.p (U, V) = 0 := by
          refine Finset.sum_eq_zero (fun V _ => ?_)
          by_cases hpos : 0 < μE.p (U, V)
          · have := hac (U, V) hpos; simp [Dist.prod_p, hU0] at this
          · exact le_antisymm (not_lt.mp hpos) (μE.nonneg (U, V))
        rw [Dist.fst_p] at hU; linarith
      have hac2 : AbsCont μE.snd νV := by
        intro V hV
        by_contra h0
        have hV0 : νV.p V = 0 := le_antisymm (not_lt.mp h0) (νV.nonneg V)
        have hsum0 : ∑ U : Submodule (ZMod p) G, μE.p (U, V) = 0 := by
          refine Finset.sum_eq_zero (fun U _ => ?_)
          by_cases hpos : 0 < μE.p (U, V)
          · have := hac (U, V) hpos; simp [Dist.prod_p, hV0] at this
          · exact le_antisymm (not_lt.mp hpos) (μE.nonneg (U, V))
        rw [Dist.snd_p] at hV; linarith
      have hdecomp : DKL μE (νU.prod νV) = I_mut μE + DKL μE.fst νU + DKL μE.snd νV := by
        rw [I_mut_eq_DKL]
        unfold DKL
        have h1 : ∑ U : Submodule (ZMod p) G, μE.fst.p U * Real.logb 2 (μE.fst.p U / νU.p U) =
            ∑ uv : Submodule (ZMod p) G × Submodule (ZMod p) G, μE.p uv * Real.logb 2 (μE.fst.p uv.1 / νU.p uv.1) := by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul]; rfl
        have h2 : ∑ V : Submodule (ZMod p) G, μE.snd.p V * Real.logb 2 (μE.snd.p V / νV.p V) =
            ∑ uv : Submodule (ZMod p) G × Submodule (ZMod p) G, μE.p uv * Real.logb 2 (μE.snd.p uv.2 / νV.p uv.2) := by
          rw [Fintype.sum_prod_type_right]; simp_rw [← Finset.sum_mul]; rfl
        rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun uv _ => ?_)
        by_cases hpos : 0 < μE.p uv
        · have hf : 0 < μE.fst.p uv.1 := lt_of_lt_of_le hpos (μE.p_le_fst uv.1 uv.2)
          have hs' : 0 < μE.snd.p uv.2 := lt_of_lt_of_le hpos (μE.p_le_snd uv.1 uv.2)
          have hU : 0 < νU.p uv.1 := hac1 uv.1 hf
          have hV : 0 < νV.p uv.2 := hac2 uv.2 hs'
          rw [Dist.prod_p, Dist.prod_p,
            logb2_div hpos.ne' (mul_pos hU hV).ne', logb2_mul hU.ne' hV.ne',
            logb2_div hpos.ne' (mul_pos hf hs').ne', logb2_mul hf.ne' hs'.ne',
            logb2_div hf.ne' hU.ne', logb2_div hs'.ne' hV.ne']
          ring
        · have h0 : μE.p uv = 0 := le_antisymm (not_lt.mp hpos) (μE.nonneg uv)
          simp [h0]
      linarith [hdecomp, DKL_nonneg hac1, DKL_nonneg hac2]
    exact (div_le_div_of_nonneg_right hI_le_DKL hlog2p_pos.le).trans hDKL_le
  -- Let ν_inter := μE.map (fun uv => uv.1 ⊓ uv.2); bound Hp(subspaceSample ν_inter) ≤ r + s + d
  let ν_inter : PFRLogM.Dist (Submodule (ZMod p) G) := μE.map (fun uv => uv.1 ⊓ uv.2)
  have hH_inter : Hp p (subspaceSample ν_inter) ≤ (r : ℝ) + (s : ℝ) + d := by
    -- Build joint distribution of (X, (U, V)) where (U, V) ~ μE and X ~ U_{U ∩ V}
    let J := Dist.jointOfCond μE (fun uv => uniformSubspace (uv.1 ⊓ uv.2))
    have hX_eq : J.fst = subspaceSample ν_inter := by
      rw [sample_mix]
      unfold J ν_inter
      rw [Dist.jointOfCond_fst]
      apply PFRLogM.Dist.ext
      intro x
      exact (Dist.sum_map μE (fun uv => uv.1 ⊓ uv.2) (fun U => (uniformSubspace U).p x)).symm

    -- Submodularity: H(X) ≤ H(X | U) + H(X | V) + I(U : V) ≤ r + s + I(U : V)
    have hsub := H_submodularity_map J (fun w => w.2.1) (fun w => w.2.2) (fun w => w.1)
    -- Rewrite H(X) ≤ H(X, U) + H(X, V) - H(X, U, V) ≤ H(X | U) + H(X | V) + I(U : V)
    have hJ_snd : J.snd = μE := Dist.jointOfCond_snd μE _
    have hHU : H_cond (J.map (fun w => (w.1, w.2.1))) ≤ (r : ℝ) * Real.logb 2 (p : ℝ) := by
      unfold H_cond
      have hle_r : ∀ U : Submodule (ZMod p) G,
          (J.map (fun w => (w.1, w.2.1))).snd.p U * H ((J.map (fun w => (w.1, w.2.1))).condFst U) ≤
          (J.map (fun w => (w.1, w.2.1))).snd.p U * ((r : ℝ) * Real.logb 2 (p : ℝ)) := by
        intro U
        by_cases hU : 0 < (J.map (fun w => (w.1, w.2.1))).snd.p U
        · refine mul_le_mul_of_nonneg_left ?_ hU.le
          -- Support of (X | U) is contained in U, and 0 < νU.p U so dim U ≤ r
          have hμU_pos : 0 < μE.fst.p U := by
            have hs : (J.map (fun w => (w.1, w.2.1))).snd = μE.fst := by
              rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_fst_eq_fst, ← hJ_snd,
                ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
            rwa [← hs]
          have hνU_pos : 0 < νU.p U := by
            by_contra h0
            have hU0 : νU.p U = 0 := le_antisymm (not_lt.mp h0) (νU.nonneg U)
            have hs0 : μE.fst.p U = 0 := by
              rw [Dist.fst_p]; refine Finset.sum_eq_zero (fun V _ => ?_)
              simp [μE, Dist.prod_p, hU0]
            linarith
          have hdim_le : Module.finrank (ZMod p) U ≤ r := hr U hνU_pos
          have hsupp : ∀ x : G, 0 < ((J.map (fun w => (w.1, w.2.1))).condFst U).p x →
              x ∈ Finset.univ.filter (fun y : G => y ∈ U) := by
            intro x hx
            rw [Dist.condFst_p_of_pos hU] at hx
            have hnum : 0 < (J.map (fun w => (w.1, w.2.1))).p (x, U) := (div_pos_iff_of_pos_right hU).mp hx
            by_contra hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hzero : (J.map (fun w => (w.1, w.2.1))).p (x, U) = 0 := by
              simp only [Dist.map_p, J, Dist.jointOfCond]
              refine Finset.sum_eq_zero (fun w hw => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩
              have hxnot : w.1 ∉ w.2.1 ⊓ w.2.2 := fun hm => hnot hm.1
              simp only [uniformSubspace,Dist.uniform_p,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right hxnot,mul_zero]
            linarith
          have hH_le := H_le_log_supp ((J.map (fun w => (w.1, w.2.1))).condFst U) ⟨0, by simp⟩ hsupp
          have hcard : (Finset.univ.filter (fun y : G => y ∈ U)).card = p ^ Module.finrank (ZMod p) U := by
            rw [Fintype.card_subtype (p := fun y : G => y ∈ U) |>.symm,
              Module.card_eq_pow_finrank (K := ZMod p) (V := U), ZMod.card]
          rw [hcard] at hH_le
          push_cast at hH_le
          rw [logb2_pow] at hH_le
          exact hH_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim_le) hlog2p_pos.le)
        · have h0 : (J.map (fun w => (w.1, w.2.1))).snd.p U = 0 :=
            le_antisymm (not_lt.mp hU) ((J.map (fun w => (w.1, w.2.1))).snd.nonneg U)
          simp [h0]
      calc ∑ U : Submodule (ZMod p) G, (J.map (fun w => (w.1, w.2.1))).snd.p U * H ((J.map (fun w => (w.1, w.2.1))).condFst U)
          ≤ ∑ U : Submodule (ZMod p) G, (J.map (fun w => (w.1, w.2.1))).snd.p U * ((r : ℝ) * Real.logb 2 (p : ℝ)) :=
            Finset.sum_le_sum (fun U _ => hle_r U)
        _ = (r : ℝ) * Real.logb 2 (p : ℝ) := by
            rw [← Finset.sum_mul, (J.map (fun w => (w.1, w.2.1))).snd.sum_eq_one, one_mul]
    have hHV : H_cond (J.map (fun w => (w.1, w.2.2))) ≤ (s : ℝ) * Real.logb 2 (p : ℝ) := by
      unfold H_cond
      have hle_s : ∀ V : Submodule (ZMod p) G,
          (J.map (fun w => (w.1, w.2.2))).snd.p V * H ((J.map (fun w => (w.1, w.2.2))).condFst V) ≤
          (J.map (fun w => (w.1, w.2.2))).snd.p V * ((s : ℝ) * Real.logb 2 (p : ℝ)) := by
        intro V
        by_cases hV : 0 < (J.map (fun w => (w.1, w.2.2))).snd.p V
        · refine mul_le_mul_of_nonneg_left ?_ hV.le
          have hμV_pos : 0 < μE.snd.p V := by
            have hs' : (J.map (fun w => (w.1, w.2.2))).snd = μE.snd := by
              rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, ← hJ_snd,
                ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
            rwa [← hs']
          have hνV_pos : 0 < νV.p V := by
            by_contra h0
            have hV0 : νV.p V = 0 := le_antisymm (not_lt.mp h0) (νV.nonneg V)
            have hs0 : μE.snd.p V = 0 := by
              rw [Dist.snd_p]; refine Finset.sum_eq_zero (fun U _ => ?_)
              simp [μE, Dist.prod_p, hV0]
            linarith
          have hdim_le : Module.finrank (ZMod p) V ≤ s := hs V hνV_pos
          have hsupp : ∀ x : G, 0 < ((J.map (fun w => (w.1, w.2.2))).condFst V).p x →
              x ∈ Finset.univ.filter (fun y : G => y ∈ V) := by
            intro x hx
            rw [Dist.condFst_p_of_pos hV] at hx
            have hnum : 0 < (J.map (fun w => (w.1, w.2.2))).p (x, V) := (div_pos_iff_of_pos_right hV).mp hx
            by_contra hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hzero : (J.map (fun w => (w.1, w.2.2))).p (x, V) = 0 := by
              simp only [Dist.map_p, J, Dist.jointOfCond]
              refine Finset.sum_eq_zero (fun w hw => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩
              have hxnot : w.1 ∉ w.2.1 ⊓ w.2.2 := fun hm => hnot hm.2
              simp only [uniformSubspace,Dist.uniform_p,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right hxnot,mul_zero]
            linarith
          have hH_le := H_le_log_supp ((J.map (fun w => (w.1, w.2.2))).condFst V) ⟨0, by simp⟩ hsupp
          have hcard : (Finset.univ.filter (fun y : G => y ∈ V)).card = p ^ Module.finrank (ZMod p) V := by
            rw [Fintype.card_subtype (p := fun y : G => y ∈ V) |>.symm,
              Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]
          rw [hcard] at hH_le
          push_cast at hH_le
          rw [logb2_pow] at hH_le
          exact hH_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim_le) hlog2p_pos.le)
        · have h0 : (J.map (fun w => (w.1, w.2.2))).snd.p V = 0 :=
            le_antisymm (not_lt.mp hV) ((J.map (fun w => (w.1, w.2.2))).snd.nonneg V)
          simp [h0]
      calc ∑ V : Submodule (ZMod p) G, (J.map (fun w => (w.1, w.2.2))).snd.p V * H ((J.map (fun w => (w.1, w.2.2))).condFst V)
          ≤ ∑ V : Submodule (ZMod p) G, (J.map (fun w => (w.1, w.2.2))).snd.p V * ((s : ℝ) * Real.logb 2 (p : ℝ)) :=
            Finset.sum_le_sum (fun V _ => hle_s V)
        _ = (s : ℝ) * Real.logb 2 (p : ℝ) := by
            rw [← Finset.sum_mul, (J.map (fun w => (w.1, w.2.2))).snd.sum_eq_one, one_mul]
    -- Combine hsub with H_cond_eq_sub and H_snd_le
    have hHX_le : H J.fst ≤ H_cond (J.map (fun w => (w.1, w.2.1))) +
        H_cond (J.map (fun w => (w.1, w.2.2))) + I_mut μE := by
      have h1 : H (J.map (fun w => w.1)) = H J.fst := by rw [Dist.map_fst_eq_fst]
      have h2 : H (J.map (fun w => ((w.2.1, w.2.2), w.1))) = H J :=
        H_map_equiv J (Equiv.prodComm G (Submodule (ZMod p) G × Submodule (ZMod p) G))
      have h3 : H (J.map (fun w => (w.2.1, w.1))) = H (J.map (fun w => (w.1, w.2.1))) := by
        have hm : J.map (fun w => (w.2.1, w.1)) = (J.map (fun w => (w.1, w.2.1))).swap := by
          rw [← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
        rw [hm, H_swap]
      have h4 : H (J.map (fun w => (w.2.2, w.1))) = H (J.map (fun w => (w.1, w.2.2))) := by
        have hm : J.map (fun w => (w.2.2, w.1)) = (J.map (fun w => (w.1, w.2.2))).swap := by
          rw [← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
        rw [hm, H_swap]
      have hs1 : (J.map (fun w => (w.1, w.2.1))).snd = μE.fst := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_fst_eq_fst, ← hJ_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      have hs2 : (J.map (fun w => (w.1, w.2.2))).snd = μE.snd := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, ← hJ_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [h1, h2, h3, h4] at hsub
      rw [H_cond_eq_sub, H_cond_eq_sub, hs1, hs2]
      unfold I_mut
      have hJ_ge : H μE ≤ H J := by rw [← hJ_snd]; exact H_snd_le J
      linarith
    rw [← hX_eq]
    unfold Hp
    rw [div_le_iff₀ hlog2p_pos]
    unfold Ip_mut at hI_le_d
    have hI2 : I_mut μE ≤ d * Real.logb 2 (p : ℝ) := (div_le_iff₀ hlog2p_pos).mp hI_le_d
    linarith only [hHX_le, hHU, hHV, hI2]
  -- Apply hSingle to ν_inter
  obtain ⟨W, hW_pos, hW_bound⟩ := hSingle ν_inter
  have hC0_pos : 0 < C0 := by unfold C0 B0; positivity
  have hW_tot : (Module.finrank (ZMod p) W : ℝ) -
      logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U) ≤
      C0 * ((r : ℝ) + (s : ℝ) + d) :=
    hW_bound.trans (mul_le_mul_of_nonneg_left hH_inter hC0_pos.le)
  have hsum_le1 : ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U ≤ 1 := by
    calc ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U
        ≤ ∑ U : Submodule (ZMod p) G, ν_inter.p U :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ν_inter.nonneg _)
      _ = 1 := ν_inter.sum_eq_one
  have hlog_nonpos : logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hW_pos.le hsum_le1) hlogp_pos.le
  refine ⟨W, by linarith, ?_⟩
  -- Unpack ∑_{U ≤ W} ν_inter.p U = (∑_{uv ∈ E, uv.1 ⊓ uv.2 ≤ W} (νU ⊗ νV).p uv) / ρ
  have hprob_eq : ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U =
      (∑ uv ∈ E.filter (fun uv => uv.1 ⊓ uv.2 ≤ W), (νU.prod νV).p uv) / ρ := by
    have hm := Dist.sum_map μE (fun uv => uv.1 ⊓ uv.2)
      (fun U => if U ≤ W then (1 : ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter] at hm
    apply hm.trans
    rw [Finset.sum_div]
    symm
    trans ∑ uv ∈ E.filter (fun uv => uv.1 ⊓ uv.2 ≤ W), μE.p uv
    · refine Finset.sum_congr rfl (fun uv huv => ?_)
      simp [μE,(Finset.mem_filter.mp huv).1]
    · exact Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ E))
        (fun uv hu hn => by
          have hh : uv ∉ E := fun he => hn (Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp hu).2⟩)
          simp [μE,hh])

  have hneg_log : -logp p (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U) ≤
      C0 * ((r : ℝ) + (s : ℝ) + d) := by
    have hdim_nn : (0 : ℝ) ≤ (Module.finrank (ZMod p) W : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow_le : (p : ℝ) ^ (-(C0 * ((r : ℝ) + (s : ℝ) + d))) ≤
      ∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U := by
    have h1 : -(C0 * ((r : ℝ) + (s : ℝ) + d)) * Real.log (p : ℝ) ≤
        Real.log (∑ U ∈ Finset.univ.filter (fun U => U ≤ W), ν_inter.p U) := by
      unfold logp at hneg_log
      rw [← neg_div, div_le_iff₀ hlogp_pos] at hneg_log
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hW_pos] at h2
    have h3 : Real.exp (-(C0 * ((r : ℝ) + (s : ℝ) + d)) * Real.log (p : ℝ)) =
        (p : ℝ) ^ (-(C0 * ((r : ℝ) + (s : ℝ) + d))) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos), mul_comm]
    rwa [h3] at h2
  rw [hprob_eq, le_div_iff₀ hρ_pos, mul_comm] at hpow_le
  exact hpow_le

end

end Conjectures.BenGreen.U4Transfer.SubspaceSelect
