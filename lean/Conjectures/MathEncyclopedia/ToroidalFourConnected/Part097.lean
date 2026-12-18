import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part041
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part042
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part046
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part095
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part096
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveRedBlueFact2
open Equiv Function


namespace GNW.CMap.TorusCoords

open GNW.TorusMirrorAux

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

 
def rbmΨ : Perm (D × ℤ × ℤ) := Equiv.prodCongr (Equiv.refl D) Lattice.mirror.toEquiv

@[simp] lemma rbmΨ_apply (p : D × ℤ × ℤ) : (rbmΨ p : D × ℤ × ℤ) = (p.1, Lattice.mirror p.2) := rfl

lemma rbmΨ_rbmΨ (p : D × ℤ × ℤ) : rbmΨ (rbmΨ p) = p := by
  rcases p with ⟨d, z⟩
  simp

variable (τ : M.TorusCoords)

 
def rbmE : Perm (D × ℤ × ℤ) := τ.cover.α * rbmΨ

lemma rbmE_apply (p : D × ℤ × ℤ) : τ.rbmE p = τ.cover.α (p.1, Lattice.mirror p.2) := rfl

lemma rbmΨ_α (p : D × ℤ × ℤ) : rbmΨ (τ.mirror.cover.α p) = τ.cover.α (rbmΨ p) := by
  rcases p with ⟨d, z⟩
  simp only [rbmΨ_apply, cover_α_apply, reverse_α, mirror_ω, map_add, lmirror_mirror]

lemma rbm_cover_φ_key (p : D × ℤ × ℤ) :
    τ.cover.φ (τ.rbmE (τ.mirror.cover.φ p)) = τ.rbmE p := by
  rcases p with ⟨d, z⟩
  simp only [rbmE_apply, cover_φ_apply, cover_α_apply, cover_σ_apply, φ_apply, reverse_σ,
    reverse_α, mirror_ω, map_add, lmirror_mirror, α_α', perm_apply_inv, τ.ω_α]
  refine Prod.ext rfl ?_
  simp only
  abel

lemma rbm_cover_φ : τ.mirror.cover.φ = τ.rbmE⁻¹ * τ.cover.φ⁻¹ * τ.rbmE⁻¹⁻¹ := by
  rw [inv_inv]
  refine Equiv.ext fun p => ?_
  apply τ.rbmE.injective
  rw [Perm.mul_apply, Perm.mul_apply, perm_apply_inv, Perm.eq_inv_iff_eq]
  exact τ.rbm_cover_φ_key p

 
def rbmF₁ : τ.mirror.cover.Face ≃ τ.cover.Face :=
  Quotient.congr τ.rbmE fun a b => by
    show τ.mirror.cover.φ.SameCycle a b ↔ τ.cover.φ.SameCycle (τ.rbmE a) (τ.rbmE b)
    rw [τ.rbm_cover_φ, Perm.sameCycle_conj, inv_inv, Perm.sameCycle_inv]

lemma rbmF₁_face (p : D × ℤ × ℤ) :
    τ.rbmF₁ (τ.mirror.cover.face p) = τ.cover.face (τ.rbmE p) := rfl

 

variable {n : ℕ} (S : M.VFCurve n)

lemma rbm_cut_σ (hS : S.IsSimple) : S.reverse.cut.σ = S.cut.σ⁻¹ := by
  have hS' : S.reverse.IsSimple := (VFCurve.reverse_isSimple_iff S).2 hS
  refine Equiv.ext fun x => ?_
  rw [Perm.eq_inv_iff_eq]
  by_cases hx : ∃ i, x = M.σ (S.inC i) ∨ x = M.σ (S.outC i)
  · obtain ⟨i, hi | hi⟩ := hx
    · have h := VFCurve.cut_σ_inC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_outC hS i]
    · have h := VFCurve.cut_σ_outC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_inC hS i]
  · push_neg at hx
    have h1 : S.reverse.cut.σ x = M.σ⁻¹ x := by
      rw [VFCurve.cut_σ_of_ne (S := S.reverse) fun i => ⟨(hx i).1, (hx i).2⟩]
      rfl
    have h2 : S.cut.σ (M.σ⁻¹ x) = M.σ (M.σ⁻¹ x) := by
      refine VFCurve.cut_σ_of_ne fun i => ⟨fun h => (hx i).1 ?_, fun h => (hx i).2 ?_⟩
      · rw [← h, perm_apply_inv]
      · rw [← h, perm_apply_inv]
    rw [h1, h2, perm_apply_inv]

lemma rbm_cut_φ (hS : S.IsSimple) : S.reverse.cut.φ = M.α * S.cut.φ⁻¹ * M.α⁻¹ := by
  refine Equiv.ext fun x => ?_
  show S.reverse.cut.σ (M.α x) = M.α ((S.cut.σ * M.α)⁻¹ (M.α⁻¹ x))
  rw [rbm_cut_σ S hS, mul_inv_rev, Perm.mul_apply, α_inv_apply, α_inv_apply, α_α']

 
def rbmF₂ (hS : S.IsSimple) : S.reverse.cut.Face ≃ S.cut.Face :=
  Quotient.congr M.α fun a b => by
    show S.reverse.cut.φ.SameCycle a b ↔ S.cut.φ.SameCycle (M.α a) (M.α b)
    rw [rbm_cut_φ S hS, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]

lemma rbmF₂_face (hS : S.IsSimple) (d : D) :
    rbmF₂ S hS (S.reverse.cut.face d) = S.cut.face (M.α d) := rfl

 

 
def rbmΦ (hS : S.IsSimple) : τ.mirror.SFace S.reverse ≃ τ.SFace S :=
  Equiv.prodCongr τ.rbmF₁ (rbmF₂ S hS)

lemma rbmΦ_sface (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse p) = τ.sface S (τ.cover.α (rbmΨ p)) := rfl

lemma rbmΦ_sface_α (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse (τ.mirror.cover.α p)) = τ.sface S (rbmΨ p) := by
  rw [rbmΦ_sface, rbmΨ_α, τ.cover.α_α']

lemma rbm_sAt (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) (p : D × ℤ × ℤ) :
    τ.SAt S (τ.rbmΦ S hS X) (rbmΨ p) ↔ τ.mirror.SAt S.reverse X p := by
  unfold SAt
  rw [← rbmΦ_sface_α τ S hS, ← rbmΦ_sface τ S hS, (τ.rbmΦ S hS).injective.eq_iff,
    (τ.rbmΦ S hS).injective.eq_iff, or_comm]

lemma rbm_sameSV (hS : S.IsSimple) (p q : D × ℤ × ℤ) :
    SameSV S (rbmΨ p) (rbmΨ q) ↔ SameSV S.reverse p q := by
  unfold SameSV
  rw [rbm_cut_σ S hS, Perm.sameCycle_inv]
  simp only [rbmΨ_apply, Lattice.mirror.injective.eq_iff]

 
def rbmIso (hS : S.IsSimple) : τ.mirror.stripGraph S.reverse ≃g τ.stripGraph S where
  toEquiv := τ.rbmΦ S hS
  map_rel_iff' := by
    intro X Y
    show τ.SAdj S (τ.rbmΦ S hS X) (τ.rbmΦ S hS Y) ↔ τ.mirror.SAdj S.reverse X Y
    constructor
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      refine ⟨fun h => hne (by rw [h]), rbmΨ p, rbmΨ q, ?_, ?_, ?_⟩
      · rw [← rbm_sameSV S hS, rbmΨ_rbmΨ, rbmΨ_rbmΨ]; exact hpq
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hX
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hY
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      exact ⟨fun h => hne ((τ.rbmΦ S hS).injective h), rbmΨ p, rbmΨ q,
        (rbm_sameSV S hS p q).2 hpq, (rbm_sAt τ S hS X p).2 hX, (rbm_sAt τ S hS Y q).2 hY⟩

lemma rbmIso_apply (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) :
    τ.rbmIso S hS X = τ.rbmΦ S hS X := rfl

 

lemma rbm_segDisp (i : Fin (n + 1)) :
    τ.mirror.segDisp S.reverse i = Lattice.mirror (τ.segDisp S i) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [sr_segDisp_eq (τ := τ.mirror) (S := S.reverse) hG' i, sr_segDisp_eq (τ := τ) (S := S) hG i,
    hG'def, hG'def]
  simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, map_sub]

lemma rbm_sPos (k : ℤ) : τ.mirror.sPos S.reverse k = Lattice.mirror (τ.sPos S k) := by
  unfold sPos
  rw [τ.mirror_curveCls S, map_add, map_zsmul, map_sum]
  simp only [rbm_segDisp]

lemma rbm_sface_add (p : D × ℤ × ℤ) (w : ℤ × ℤ) :
    τ.sface S (p.1, p.2 + w) = τ.sshift S w (τ.sface S p) := rfl

 
lemma rbm_lGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.lGap S.reverse k) = τ.sshift S (-T) (τ.rGap S T k) := by
  unfold lGap rGap
  rw [rbmΦ_sface_α, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, rbm_sPos, lmirror_mirror, add_neg_cancel_right]

 
lemma rbm_rGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.rGap S.reverse (Lattice.mirror (-T)) k) =
      τ.sshift S (-T) (τ.lGap S k) := by
  unfold lGap rGap
  rw [rbmΦ_sface, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, rbm_sPos, map_add,
    lmirror_mirror, cover_α_apply]
  congr 2
  abel

 

variable {τ S}

lemma rbm_sshift_neg' (T : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S T (τ.sshift S (-T) X) = X := by
  have h := strip_sshift_neg (τ := τ) (S := S) (-T) X
  rwa [neg_neg] at h

 
def sshiftIso (w : ℤ × ℤ) : τ.stripGraph S ≃g τ.stripGraph S where
  toFun := τ.sshift S w
  invFun := τ.sshift S (-w)
  left_inv X := strip_sshift_neg w X
  right_inv X := rbm_sshift_neg' w X
  map_rel_iff' := stripGraph_adj_sshift w

lemma rbm_walk_len {G₁ : Type*} {G₂ : Type*} {H₁ : SimpleGraph G₁} {H₂ : SimpleGraph G₂}
    (e : H₁ ≃g H₂) {x y : G₁} {x' y' : G₂} (hx : e x = x') (hy : e y = y') (p : H₁.Walk x y) :
    ∃ q : H₂.Walk x' y', q.length = p.length :=
  ⟨(p.map e.toHom).copy hx hy, by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]⟩

lemma rbm_det_B {A B : Finset D} (hB : M.IsFamily B) (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) = -det (τ.cls A) T - 1 := by
  rw [mirror_cls, cls_reverse hB]
  have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
  rw [hB']
  unfold det at hTΓ ⊢
  simp only [Lattice.mirror_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  linear_combination -hTΓ

 
theorem rbm_red_blue (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.IsRedG A T S u v) :
    τ.mirror.IsBlueG (B.image M.α) (Lattice.mirror (-T)) S.reverse
      (u - det (τ.cls A) T) (v - det (τ.cls A) T) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [rbm_det_B hB hd hTΓ,
    show u - det (τ.cls A) T - 1 - (-det (τ.cls A) T - 1) = u by ring]
  
  obtain ⟨p₀, hp₀⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) (-T)) rfl rfl p
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS).symm
    ((Equiv.symm_apply_eq _).2 (rbm_rGap τ S hS T u).symm)
    ((Equiv.symm_apply_eq _).2 (rbm_lGap τ S hS T (v - det (τ.cls A) T)).symm) p₀
  refine ⟨q.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq, hp₀]
  linarith

 
theorem rbm_red_blue' (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.mirror.IsRedG (B.image M.α) (Lattice.mirror (-T)) S.reverse u v) :
    τ.IsBlueG A T S (u + det (τ.cls A) T + 1) (v + det (τ.cls A) T + 1) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : v - det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) =
      v + det (τ.cls A) T + 1 := by rw [rbm_det_B hB hd hTΓ]; ring
  rw [show u + det (τ.cls A) T + 1 - 1 - det (τ.cls A) T = u by ring]
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS) (rbm_lGap τ S hS T u)
    (y' := τ.sshift S (-T) (τ.lGap S (v + det (τ.cls A) T + 1)))
    (by rw [rbmIso_apply, e1]; exact rbm_rGap τ S hS T (v + det (τ.cls A) T + 1)) p
  obtain ⟨q₁, hq₁⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) T) (rbm_sshift_neg' T _)
    (rbm_sshift_neg' T _) q
  refine ⟨q₁.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq₁, hq]
  linarith

 

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 

theorem fact2_of_mirror {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    (h1 : τ.mirror.Fact1 (F.B.image ρ.toCMap.α) (Lattice.mirror (-F.T)) S0.reverse F.ℓ) :
    ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧
        TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hd : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  intro y u v hr hy hv
  have hb := rbm_red_blue hS0 F.hB hd hT ((F.isRed_iff S0 u v).1 hr)
  obtain ⟨u', v', hr', j, hj1, hj2⟩ :=
    h1 (y - det (τ.cls F.A) F.T - 1) _ _ hb (by linarith) (by linarith)
  refine ⟨u' + det (τ.cls F.A) F.T + 1, v' + det (τ.cls F.A) F.T + 1,
    (F.isBlue_iff S0 _ _).2 (rbm_red_blue' hS0 F.hB hd hT hr'), j, ?_, ?_⟩
  · linarith
  · linarith

 

theorem mirror_hyps {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ρ.reverse.toCMap.IsTorus ∧ τ.mirror.IsGood ∧ τ.mirror.ZeroClassBd ∧
    ρ.reverse.toCMap.IsFamily (F.B.image ρ.toCMap.α) ∧
    ρ.reverse.toCMap.IsFamily (F.A.image ρ.toCMap.α) ∧
    (∀ C ∈ ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-F.b)) ∧
    (ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α)).card = F.ℓ ∧
    S0.reverse.IsSimple ∧
    ((n0 + 1 : ℕ) : ℤ) = det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    det (τ.mirror.cls (F.A.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) =
      det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    τ.mirror.cls (F.B.image ρ.toCMap.α) - τ.mirror.cls (F.A.image ρ.toCMap.α) =
      τ.mirror.curveCls S0.reverse ∧
    det (Lattice.mirror (-F.T)) (τ.mirror.curveCls S0.reverse) = 1 := by
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hclsA : τ.mirror.cls (F.A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.A) := by
    rw [τ.mirror_cls, cls_reverse F.hA]
  have hclsB : τ.mirror.cls (F.B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.B) := by
    rw [τ.mirror_cls, cls_reverse F.hB]
  have hcS := τ.mirror_curveCls S0
  refine ⟨?_, F.hτ.mirror, ZeroClassBd.mirror F.hZ, ?_, ?_, ?_, ?_, (VFCurve.reverse_isSimple_iff S0).2 hS0,
    ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 F.hT
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hB.reverse
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hA.reverse
  · intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (F.hB.mem_famCycles hC0).1.isFamily, F.hcB C0 hC0]
  · rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), F.hℓ]
  · rw [hclsB, hcS, hdm, hS0Γ, F.hSB]; exact hS0N
  · rw [hclsA, hclsB, hcS, hdm, hdm, hS0Γ, F.hSB]
  · rw [hclsA, hclsB, hcS, ← map_sub, hS0Γ, ← F.hd]
    congr 1
    abel
  · rw [hcS, hdm, hS0Γ]; exact F.hTΓ

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveRedBlueFact2

section Source_TorusFiveRedBlueFact1
open Equiv Function


namespace GNW.CMap.TorusCoords

section Height

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
theorem exists_height_norm (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    {S : M.VFCurve n} (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight A ψ ∧ ∀ k, ψ (τ.lGap S k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ A hA.balanced
  have hH : τ.IsHeight A h := ⟨hrot, hsh⟩
  have hpos : PosCross S A := fun i => sixa_sum_sector_flow_of_tight hτ hA S hSA i
  have hL : ∀ k : ℤ, h (τ.lGap S k).1 = h (τ.lGap S 0).1 + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hH.lGap_succ hS hpos, ih]; ring
    | pred i ih =>
      have h1 := hH.lGap_succ hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h1
      linarith
  refine ⟨fun F => h F + -h (τ.lGap S 0).1, hH.add_const _, fun k => ?_⟩
  show h (τ.lGap S k).1 + -h (τ.lGap S 0).1 = k
  rw [hL k]; ring

end Height

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
theorem fact1_general (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (hH : ¬ G.IsHamiltonian) (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    τ.Fact1 A T S k := by
  classical
  intro x a' b' hblue hxa hbx
  obtain ⟨hab, hlen, p, hp⟩ := hblue
  have hMs := (GNW.CMap.toCMap_isSimple ρ)
  have hZc : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  have hAB : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd, sub_sub_cancel]
    rw [hB', det_sub_right, det_self, ← hSA]
    push_cast
    omega
  
  have hkN : (k : ℤ) ≤ n + 1 := by
    have h1 : ((n + 1 : ℕ) : ℤ) = (k : ℤ) * det a (τ.curveCls S) := by
      rw [hSA, cls_eq_card_smul hA hcyc, hk]
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    push_cast at h1
    have hk0 : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    have hpos : 0 < det a (τ.curveCls S) := by
      by_contra hc
      push_neg at hc
      nlinarith
    nlinarith
  
  obtain ⟨ψ, hψ, hψL⟩ := exists_height_norm hτ hA hS hSA
  obtain ⟨BA⟩ := exists_blueArc hτ hZ hA hB.balanced hAB S hS hSA hTΓ hψ hψL
    (u := b') (v := a' - 1) (by omega) (by omega) p (by omega)
  obtain ⟨CD⟩ := BA.CA.exists_cylDisc hS
  have hKk := BA.Kk_eq CD hS
  have h1 := BA.v_le_c
  have h2 := BA.c_le_v0
  have h3 := BA.v0_le_u0
  have h4' := BA.u0_le
  have h5 := BA.le_u
  
  by_contra hno
  push_neg at hno
  apply hH
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = x + (n + 1) - BA.v0 :=
    ⟨(x + (n + 1) - BA.v0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < s + k - 1 →
      ∀ q : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i))
        (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)), (j : ℤ) - i + 2 ≤ q.length := by
    intro i j hsi hij hje q
    by_contra hlt
    push_neg at hlt
    have hj' : (j : ℤ) ≤ s + k - 2 := by
      have : j + 1 ≤ s + k - 1 := hje
      omega
    have hR : τ.IsRedG A T S (BA.v0 + i) (BA.v0 + j) := by
      refine ⟨by push_cast; omega, by push_cast; omega, q, by push_cast; omega⟩
    refine hno _ _ hR ⟨-1, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA BA.CA BA.apos CD hZc
    (s := s) (e := s + k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (BA.hdist CD hS hMs hZc (by omega) (by omega) hred)

end GNW.CMap.TorusCoords
end Source_TorusFiveRedBlueFact1

section Source_TorusFiveRedBlueMain
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace FiveData

variable {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
theorem redBlue_main (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0 : S0.IsSimple) (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  have h1 := fact1_general F.h4 F.hnp hH ρ F.hT F.hτ F.hZ F.hA F.hB F.hcA F.hk F.hk2 S0 hS0 hSN
    hSB0 hd0 hT0
  obtain ⟨hT', hτ', hZ', hB', hA', hcyc', hk', hSr, hSA', hSB', hd', hTΓ'⟩ :=
    F.mirror_hyps S0 hS0 hS0N hS0Γ
  have h1' := fact1_general F.h4 F.hnp hH ρ.reverse hT' (τ := τ.mirror) hτ' hZ' hB' hA' hcyc' hk'
    F.hℓ2 S0.reverse hSr hSA' hSB' hd' hTΓ'
  refine F.redBlue_of_facts S0 hS0N ?_ (F.fact2_of_mirror S0 hS0 hS0Γ h1')
    (F.red0 hH S0 hS0 hS0N hS0Γ)
  intro x a b hb hx hb'
  obtain ⟨u, v, hr, hin⟩ := h1 x a b ((F.isBlue_iff S0 a b).1 hb) hx hb'
  exact ⟨u, v, (F.isRed_iff S0 u v).2 hr, hin⟩

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveRedBlueMain
